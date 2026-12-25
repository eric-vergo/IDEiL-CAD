/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Lean
import Lean.Server.FileWorker.RequestHandling
import Ideil.Engine.Types
import Ideil.Engine.Embedded.Requests
import Ideil.Engine.Embedded.Goals
import Ideil.Engine.Embedded.GoTo
import Ideil.Engine.Embedded.GoalHover
import Ideil.Engine.Embedded.CodeActions
import Ideil.Engine.Embedded.Tokens
import Ideil.Engine.Embedded.Completion
import Ideil.Engine.Embedded.Status
import Ideil.Engine.Embedded.Plugins
import Ideil.Engine.Embedded.CadHost
import Ideil.Engine.SrcPath
import Ideil.Rt.Interp.Env
import Ideil.Rt.Interp.Value
import Ideil.Rt.Interp.Eval
import Ideil.Rt.Permit
import Ideil.Core.JsonDepth
import Ideil.Core.Path
import Ideil.Kernel.Verify
import Std.Time

/-!
# Embedded engine

This engine elaborates in this process with `Lean.Language.Lean.process`, wrapped in
`Lean.Language.mkIncrementalProcessor`. Thus, `update`s use the unchanged prefixes again, and an
unchanged header (that is, the imported environment). After a change of the header, `process`
imports again from the start by itself.

Each version gets a *reporter*. This is a dedicated background task that walks the snapshot tree in
preorder and waits on each child task. It converts messages with the same toolchain code that the
language server uses (`Widget.msgToInteractiveDiagnostic` + `InteractiveDiagnostic.toDiagnostic`).
`diagnostics` and `status` only read refs that the reporter fills.

The goal lookup uses `Lean.Server.FileWorker.findGoalsAt?` on a synthetic `EditableDocument`, and
prints goals exactly as `$/lean/plainGoal` does. The editor requests are in the
`Ideil.Engine.Embedded.*` modules: hover, structured goals, definition, references, rename, outline,
tokens, completion, declaration status and code actions. Each new version cancels the requests that
are in progress.

## Main definitions

* `create`: the embedded engine.
* `startRun`, `reportTree`: the elaboration of one version, and its reporter.
* `interpDiags`: the `#eval` display through the IR interpreter of IDEiL.
* `headerAgain`: the messages of the header again, when the processor of Lean used the header again.
* `evalScratch`: the scratchpad.
* `importCount`: how often this process imported a header.
* `takeImportTurn`: one import of the process at a time.

## Implementation notes

The imports come directly from the header (`setupImports`), without `lake setup-file`. The editor
resolves the search path of the project itself before it creates the engine. The search path is
global to the process, so the last `create` wins.

An import that reaches the CAD library is the exception. A number of the library depends on every
module below it, and each of them can be out of date. So the engine asks before each such import if
Lake takes the modules as up to date (`create`'s `confirm`), about exactly the header that it
imports. It imports nothing that Lake refused, or that is another file than Lake named. The files
are compared again after the import (`CadHost.Session.changedImport?`).

The process never frees imported environments. Thus, each change of the header keeps its memory. The
editor counts imports (`importCount`) and changes engines past a limit. The supervised engine does
not have this problem, because it replaces its worker.

## References

* `docs/design/engine-worker.md`: imports from the header only.
* `docs/design/project-settings.md`: the question to Lake before an import of the CAD library.
* `docs/design/engine-worker.md`: memory of repeated imports.
* `docs/design/engine-worker.md`: the `#eval` display.
* `docs/design/engine-worker.md`: what a cancellation cannot stop.
-/

namespace Ideil.Engine.Embedded

open Lean Lean.Language Lean.Server

-- `DocState`, `ReportState`, `State` and `toEditableDocument` are in
-- `Ideil.Engine.Embedded.Requests` (shared with the request modules).

/-- The elaboration options, built as the language server builds those of a file worker
(`Lean.Server.FileWorker.setupImports`):

* the options of the project from Lake (`project`, the `leanOptions` of the lakefile that
  `lake setup-file` reports);
* `Elab.async` on, unless the project options set it;
* `Elab.inServer`, always.

`IDEIL_ELAB_ASYNC=0` turns asynchronous elaboration off (one thread, with the message order of
synchronous elaboration). The kernel of Lean checks each declaration when it is elaborated, as in
the language server. If a file sets `debug.skipKernelTC` itself, its declarations do not go through
the kernel. Only the re-check after a save finds this. -/
def elabOpts (project : LeanOptions := {}) : IO Options := do
  let opts := project.toOptions
  let opts := if (← IO.getEnv "IDEIL_ELAB_ASYNC") == some "0" then Elab.async.set opts false
    else Elab.async.setIfNotSet opts true
  -- Same as the language server: affects `#eval`, initializers, etc.
  let opts := Elab.inServer.set opts true
  return opts

/-- The number of times that this process imported a header. The process never frees imported
environments (the language server restarts its worker on a change of the header instead). Thus, each
new import keeps its memory, about 0.4 GB for `Init` alone. `Ideil.UI.EngineBridge` changes to the
external engine past `IDEIL_EMBEDDED_MAX_IMPORTS`. -/
builtin_initialize importCount : IO.Ref Nat ← IO.mkRef 0

-- Ends with the import of this process that took its turn last (`takeImportTurn`).
private builtin_initialize importTurn : IO.Ref (Task Unit) ← IO.mkRef (.pure ())

/-- Waits until every import of this process that took its turn earlier has ended. The turn is then
the caller's, and the result ends it. A turn also ends when nothing can end it any more.

`Lean.importModules` needs a flag of the process (`Lean.enableInitializersExecution`), and the end
of each import clears that flag. So an import must not start while another one goes on, also when
they are of two engines. That occurs, because Lean cannot stop an import: when an engine is closed,
by a restart or by a switch to another file, its import goes on beside the next engine. -/
def takeImportTurn : BaseIO (BaseIO Unit) := do
  let turn ← IO.Promise.new
  let before ← importTurn.swap (turn.resultD ())
  IO.wait before
  return turn.resolve ()

/-- The real path of `p` (its symbolic links and `..` components resolved), or `none` when it
cannot be resolved (a file that is not there, a folder that cannot be read). -/
private def realPath? (p : System.FilePath) : IO (Option System.FilePath) :=
  try return some (← IO.FS.realPath p) catch _ => return none

-- A compacted module owns even the strings in its import names. Copy every component
-- before releasing the mapping. No object from the mapping escapes this function.
@[noinline] private def copyImports (data : ModuleData) : Array Name :=
  data.imports.foldl (init := #[]) fun acc i => acc.push (copy i.module)
where
  copy : Name → Name
    | .anonymous => .anonymous
    | .str p s => .str (copy p) (String.ofList s.toList)
    | .num .. => .anonymous -- not a module name

-- Read the public part, which contains the imports even for split modules. Do not
-- initialize the environment, extensions or any native code of the project. The second
-- result says if the module is a `module` file.
private def moduleImports (file : System.FilePath) : IO (Array Name × Bool) := do
  let (data, region) ← readModuleData file
  let imports := copyImports data
  let isModule := data.isModule
  unsafe region.free
  return (imports, isModule)

/-- The start of the message of a header whose import of the CAD library needs another setup than
the engine has (`Ideil.Engine.ImportAnswer.moved`), or for which Lake never confirmed one. The
reason follows. A new engine for the file can have the right setup, so the editor makes one. -/
def cadSetupNeeded := "CadView needs this file's confirmed Lake settings"

/-- The start of the message of a header whose import of the CAD library Lake does not confirm: a
module behind it is not built, or out of date, or Lake did not answer. The reason follows. -/
def cadRefused := "CadView cannot measure over this file's imports"

/-- The message of a header behind which the CAD library is imported, and also the module `m` that
Lake does not list among the file's imports. Nobody checks then whether `m` is up to date. -/
def cadUntracked (m : Name) : String :=
  s!"CadView cannot verify untracked import {m}. Check its declaration in Lake and rebuild."

/-- True if the message `m` is that of an import of the CAD library that was not made:
`cadSetupNeeded`, `cadRefused` or `cadUntracked`. -/
def isCadRefusal (m : String) : Bool :=
  m.startsWith cadSetupNeeded || m.startsWith cadRefused ||
    m.startsWith "CadView cannot verify untracked import "

/-- The reason in the re-check's verdict (an error, never an acceptance) for a re-check that a later
one, or a version of another text, superseded: its elaboration was cancelled or describes a text
that is no longer the one to check. -/
def supersededReason : String :=
  "superseded by a later save or edit; the re-check of the newer text decides"

/-- The build products of `SetupResult.importArts` as the import takes them: for each module, Lake's
two groups of files (`[[olean, olean.server?, olean.private?], [ir.sig, ir?]]`). -/
def importArtsOf (xs : Array (String × Array (Array System.FilePath))) :
    NameMap ImportArtifacts :=
  xs.foldl (init := {}) fun m (mod, groups) => m.insert mod.toName (.ofArrays groups)

/-- The `.olean` of module `m` when `arts` gives it a file at the module's path in a build folder,
and not one of Lake's artifact cache. Lake writes such a file again at each build. -/
def builtFile? (arts : NameMap ImportArtifacts) (m : Name) : Option System.FilePath := do
  let olean ← (← arts.find? m).olean?
  guard (SrcPath.atModulePath m olean)
  return olean

/-- The files that an import of a module reads, from the `.olean` file `olean` that the search path
leads to (`Lean.importModules` in Lean 4.36: `readModuleDataPartsOfMod` and `readIRPartsOfMod` of
`Lean.Environment`):

* the `.olean` file itself;
* for a `module` file (`isModule`, which the `.olean` records), the parts of the other levels
  (`Lean.OLeanLevel.adjustFileName`): `.olean.server` and `.olean.private`, read with it whenever
  the module is one. For any other file the import reads the `.olean` alone, so they are not
  listed: a rebuild as a `module` file changes the `.olean` itself;
* the compiled code: `.ir.sig`, and `.ir` when `.ir.sig` is there (for any file: the import looks
  for `.ir.sig` by its existence).

The `.olean` file comes first, the compiled code last. A part that is not there is not read, and
its arrival is a change. -/
def importParts (olean : System.FilePath) (isModule : Bool := true) : Array System.FilePath :=
  if isModule then
    #[olean, OLeanLevel.server.adjustFileName olean, OLeanLevel.private.adjustFileName olean,
      olean.withExtension "ir.sig", olean.withExtension "ir"]
  else #[olean, olean.withExtension "ir.sig", olean.withExtension "ir"]

/-- What a header leads to, read from the compiled files that the import will read
(`pluginImports`). -/
private structure Reached where
  /-- The modules that the header names, and those of the app's libraries that the modules of the
  project import. They decide which plugins the import loads (`pluginsFor`). -/
  roots : Array Name
  /-- The modules of the project, each with its `.olean` as the import finds it, and if it is a
  `module` file. -/
  modules : Array (Name × System.FilePath × Bool) := #[]
  /-- The `.olean` files of the project as they were before their imports were read, also those
  that are not there. -/
  files : Array InputFile := #[]
  /-- The first module whose file was not found or not read. What it imports is not known. -/
  gap? : Option Name := none

-- Resolve wrapper imports from the same compiled artifacts that Lean will open.
-- The toolchain's own files cannot import a bundled library. A similarly named
-- project file can, so skip by physical location only. Without `whole`, the walk
-- ends at the first import of the CAD library.
private def pluginImports (arts : NameMap ImportArtifacts) (imports : Array Name) (whole : Bool) :
    IO Reached := do
  if !whole && imports.any (·.getRoot == `CadView) then return { roots := imports }
  let lib ← realPath? ((← Ideil.Rt.sysroot) / "lib" / "lean")
  let mut seen : NameSet := imports.foldl (·.insert ·) {}
  let mut todo := imports
  let mut index := 0
  let mut out : Reached := { roots := imports }
  while index < todo.size do
    let mod := todo[index]!
    index := index + 1
    if mod.isAnonymous then continue
    if mod.getRoot == `CadView then continue
    if mod.getRoot == `LeanKernel then
      out := { out with roots := out.roots.push mod }
      continue
    let path ← match arts.find? mod with
      | some files => pure files.olean?
      | none => pure (← (findOLean mod).toBaseIO).toOption
    let some path := path | do
      out := { out with gap? := out.gap? <|> some mod }
      continue
    let real? ← realPath? path
    if real?.any (fun file => lib.any (Ideil.Core.Path.within ·.toString file.toString)) then
      continue
    -- (before the file is read: a build that writes it from here on is a change)
    out := { out with files := out.files.push (← InputFile.at mod.toString path) }
    let read : IO (Option (Array Name × Bool)) := do
      let st ← Ideil.Rt.IO.stat path
      if st.kind != .file || st.size > 512 * 1024 * 1024 then return none
      return some (← moduleImports path)
    let .ok (some (deps, isModule)) ← read.toBaseIO | do
      out := { out with gap? := out.gap? <|> some mod }
      continue
    out := { out with modules := out.modules.push (mod, path, isModule) }
    for dep in deps do
      if dep.getRoot == `CadView then
        unless out.roots.contains dep do out := { out with roots := out.roots.push dep }
        if !whole then return out
        continue
      unless seen.contains dep do
        seen := seen.insert dep
        todo := todo.push dep
  return out

/-- What an engine gives each of its imports (`setupImports`). The fields are those of `create`,
unless their docstring says something else. -/
structure ImportContext where
  /-- The options of the project from Lake, with the scope of the setup (`SetupScope.addTo`). -/
  options : LeanOptions := {}
  /-- The plugin libraries of the project (the `plugins` of Lake). -/
  plugins : Array System.FilePath := #[]
  /-- The other shared libraries of the project, which the engine loads one time. -/
  dynlibs : Array System.FilePath := #[]
  /-- The plugins that an import gets only for a header that leads to one of their roots. -/
  rooted : Array RootedPlugin := #[]
  /-- The build products of the modules in Lake's artifact cache. -/
  importArts : NameMap ImportArtifacts := {}
  /-- Runs when an import starts, before a file of the project is read. An error of it ends the
  import. -/
  onImport : RunCall → IO Unit := fun _ => pure ()
  /-- Runs with the modules and the plugins of an import, before the plugins load
  (`CadHost.Session.admit`). -/
  admit : Array Name → Array System.FilePath → IO Unit := fun _ _ => pure ()
  /-- Gets the files of the project behind an import, as they were before Lake is asked: those that
  the import reads (`CadHost.Session.expect`), and those that change when Lake builds one of the
  modules (`State.reached`). Both are empty for an import that is not asked about. -/
  expect : Array InputFile → Array InputFile → IO Unit := fun _ _ => pure ()
  /-- The question about an import that reaches the CAD library. -/
  confirm : ImportRequest → IO ImportAnswer :=
    fun _ => pure (.refused "this engine has no way to ask Lake")
  /-- The path that the document was opened at. -/
  path : System.FilePath := ""

-- The files of `r` that the import reads, and those that change when Lake builds one of its
-- modules: Lake writes the record `M.trace` with each build of `M`. The native libraries of the
-- import count as read too. One that this process loaded earlier counts as it was then.
private def ImportContext.inputs (c : ImportContext) (r : Reached) :
    IO (Array InputFile × Array InputFile) := do
  let finder ← SrcPath.Finder.of (← Lean.searchPathRef.get).toArray
  let name (lib : System.FilePath) : String := lib.fileName.getD lib.toString
  let loaded ← loadedLibs.get
  let mut reads := loaded.map fun (lib, stamp?) =>
    let (mtimeNs, size) := stamp?.getD (0, 0)
    { module := name lib, path := lib, mtimeNs, size, absent := stamp?.isNone }
  for lib in c.dynlibs ++ pluginsFor c.plugins c.rooted r.roots do
    unless loaded.any (·.1 == lib) do reads := reads.push (← InputFile.at (name lib) lib)
  reads := reads ++ r.files
  let mut records := r.files
  for (m, path, isModule) in r.modules do
    let cached? := if (builtFile? c.importArts m).isSome then none else c.importArts.find? m
    let parts := match cached? with
      | some a => a.toArrays.flatten
      | none => importParts path isModule
    for part in parts do
      unless part == path do reads := reads.push (← InputFile.at m.toString part)
    -- (which folder has the module's own record is not asked: a change of each of them counts)
    let own ← if cached?.isSome then finder.files m "trace"
      else pure #[path.withExtension "trace"]
    for record in own do records := records.push (← InputFile.at m.toString record)
  return (reads, records)

-- Why the import of `r` is not the one that Lake confirmed with `now`, as the message of the
-- header. The setup of the engine is compared as a whole, by physical paths, and without an order
-- where the order means nothing. Then each module of the project must come from the file that Lake
-- names now.
private def ImportContext.differs? (c : ImportContext) (r : Reached) (now : ImportSetup) :
    IO (Option String) := do
  let needs (what : String) : Option String := some s!"{cadSetupNeeded}: Lake gives {what} now"
  let same (ps qs : Array System.FilePath) : IO Bool := do
    let real (ps : Array System.FilePath) : IO (Array String) :=
      ps.mapM fun p => return (← Ideil.Rt.IO.physicalPath p).toString
    let (ps, qs) := (← real ps, ← real qs)
    return ps.all qs.contains && qs.all ps.contains
  let own : LeanOptions := ⟨c.options.values.erase SetupScope.key⟩
  if toJson own != toJson now.options then return needs "this file other options"
  unless ← same c.dynlibs now.dynlibs do return needs "this file other shared libraries"
  if ← hostsPlugins then
    unless ← same c.plugins now.plugins do return needs "this file other plugins"
  let arts := importArtsOf now.importArts
  let paths : NameMap System.FilePath :=
    now.pathModules.foldl (init := {}) fun m (name, p) => m.insert name.toName p
  for (m, path, _) in r.modules do
    let sameFile (p : System.FilePath) : IO (Option Bool) :=
      if p == path then return some true else some <$> same #[p] #[path]
    -- (a file of a build folder is the same one in `arts` as on the search path)
    let same? ← match arts.find? m, paths.find? m with
      | some a, _ => match builtFile? arts m, c.importArts.find? m with
        | some p, _ => sameFile p
        | none, some b => pure (some (a.toArrays == b.toArrays))
        | none, none => pure (some false)
      | none, some p => sameFile p
      | none, none => pure none
    match same? with
    | none => return some (cadUntracked m)
    | some false =>
      return some s!"{cadSetupNeeded}: the import finds {m} at {path}, and Lake gives another file"
    | some true => pure ()
  let some m := r.gap? | return none
  -- (a module that Lake found and this engine did not: its search path is not that of the file)
  if arts.contains m || paths.contains m then
    return some s!"{cadSetupNeeded}: Lake gives a file for {m} that the import does not find"
  return some (cadUntracked m)

-- Why the header `stx` cannot import the CAD library now, which it reaches through `r`. The files
-- of the project are listed before the question, and the question runs beside the threads of the
-- elaboration, because Lake can take long to answer.
private def ImportContext.problem? (c : ImportContext) (call : RunCall) (scope : SetupScope)
    (r : Reached) (stx : Elab.HeaderSyntax) : IO (Option String) := do
  if scope != .loose then
    let (reads, records) ← c.inputs r
    c.expect reads records
  let request := { scope, path := c.path, header := stx.toModuleHeader, over? := call.over? }
  let asked ← IO.asTask (prio := .dedicated) (c.confirm request)
  match ← IO.wait asked with
  | .ok .loose => return if scope == .loose then none else some cadSetupNeeded
  | .ok (.moved why) => return some s!"{cadSetupNeeded}: {why}"
  | .ok (.refused why) => return some s!"{cadRefused}: {why}"
  | .ok (.current now) => c.differs? r now
  | .error e => return some s!"{cadRefused}: {e}"

/-- `Lean.findOLean` keeps the folder of each package that it found, as long as the search path is
the same. A module can have moved to another folder since then. This makes it look again: an answer
for another search path takes the place of what it kept. The path that it adds for this holds no
module, and a search path that another engine sets meanwhile stays. -/
private def forgetFolders : IO Unit := do
  let none : System.FilePath := "/dev/null"
  Lean.searchPathRef.modify (· ++ [none])
  try discard <| Lean.findOLean `Init
  finally Lean.searchPathRef.modify fun sp => if sp.getLast? == some none then sp.dropLast else sp

/-- The header callback. It imports directly from the header, without `lake setup-file`. It runs
`ImportContext.onImport` (the engine records when the import started: `inputs`), and counts the
import in `importCount` when it does not refuse the header. The import loads the plugins of the
project, and those of the roots that the header leads to directly or through a compiled wrapper
(`pluginsFor`), as the language server does. It loads each one time, when this process can host them
(`Ideil.Engine.Embedded.Plugins`).

A header that leads to `CadView` is imported only when the setup of the engine is that of the
document, and Lake takes everything behind the header as up to date (`ImportContext.confirm`). It is
asked at each such import, about this header, so a source, a build product or a setting that changed
since the last one is seen. The options tell where the setup holds (`SetupScope.of?`). An engine
that no lookup of a project made has no scope, and is not asked. The message of a refused header is
one of `isCadRefusal`. An elaboration beside the current run (`RunCall.beside`) never makes such an
import, because only the import of the current run is compared with its files.

Before anything of the project loads, the import takes its turn (`takeImportTurn`). `turn` gets the
action that ends it, which the caller runs when Lean has the import, or the refusal. A header that
nobody waits for any more when its turn comes is refused (`RunCall.over?`). -/
def setupImports (mod : Name) (opts : Options) (c : ImportContext) (call : RunCall)
    (turn : BaseIO Unit → BaseIO Unit) (stx : Elab.HeaderSyntax) :
    ProcessingT IO (Except Lean.Language.Lean.HeaderProcessedSnapshot
      Lean.Language.Lean.SetupImportsResult) := do
  c.onImport call
  let refuse (why : String) := return .error {
    diagnostics := ← Language.diagnosticsOfHeaderError why, result? := none, metaSnap := default }
  let scope? := SetupScope.of? opts
  forgetFolders
  let reached ← pluginImports c.importArts (stx.imports.map (·.module))
    (whole := scope?.any (· != .loose))
  let imports := reached.roots
  let cad := imports.any (·.getRoot == `CadView)
  if cad && call.beside then return ← refuse supersededReason
  unless call.beside do c.expect #[] #[]
  -- Project metadata travels with the worker's options. Consume it before any
  -- project initializer, or a local set_option could undo the refusal.
  if let some scope := scope? then
    if cad then
      if let some why ← c.problem? call scope reached stx then return ← refuse why
  let opts := opts.erase SetupScope.key
  let opts := if cad then CadHost.documentOption.set opts call.document else opts
  let plugins := pluginsFor c.plugins c.rooted imports
  turn (← takeImportTurn)
  if let some why ← call.over? then return ← refuse why
  if let some why ← pluginClash? plugins then return ← refuse why
  c.admit imports plugins
  -- (a refused header is not imported, and keeps no memory)
  importCount.modify (· + 1)
  -- (another import can have looked since the first time)
  forgetFolders
  -- `importModules` (via `withImporting`) resets the initializer flag when it
  -- finishes, so a second import in this process (header change, restart)
  -- needs it set again, as `Lean.Elab.runFrontend` sets it.
  unsafe Lean.enableInitializersExecution
  let plugins ← takePlugins plugins
  return .ok {
    mainModuleName := mod
    isModule := stx.isModule
    imports := stx.imports
    opts
    plugins := plugins.map Lean.Plugin.ofFilePath
    importArts := c.importArts
  }

/-- A new incremental processor for the main module `mod`, whose imports get `c`
(`setupImports`). -/
def mkProcessor (mod : Name) (c : ImportContext := {}) : IO Proc := do
  let opts ← elabOpts c.options
  let process (call : RunCall) (old? : Option Lean.InitialSnapshot) :
      ProcessingM Lean.InitialSnapshot := do
    let turn ← IO.mkRef (pure () : BaseIO Unit)
    let snap ← Language.Lean.process (setupImports mod opts c call turn.set) old?
    if let some header := snap.result? then
      -- (a header that this run took from the run before it has no turn)
      BaseIO.chainTask (sync := true) header.processedSnap.task fun _ => do (← turn.get)
    return snap
  return { process, old := ← IO.mkRef none }

/-- One run of processor `p` on `ictx` from the snapshot of its last run, as
`Language.mkIncrementalProcessor` runs it. That snapshot is first changed by `cut`. Cut back to its
header (`Language.Lean.truncateToHeader`), the run takes the header's import when the header is
unchanged and elaborates every command afresh. -/
def Proc.run (p : Proc) (ictx : Parser.InputContext)
    (cut : Lean.InitialSnapshot → Lean.InitialSnapshot := id) (call : RunCall := {}) :
    BaseIO Lean.InitialSnapshot := do
  let old := (← p.old.get).map cut
  let snap ← p.process call old { ictx with }
  p.old.set (some snap)
  return snap

/-- The finished run `snap` without the command that has the byte `start` and those after it, and
the byte at which the first of them starts to be read. The next run of the same text takes the
import and the commands before, and elaborates the others afresh. It is `none` when no command has
the byte. -/
partial def cutFrom? (snap : Lean.InitialSnapshot) (start : Nat) :
    Option (Lean.InitialSnapshot × Nat) := do
  let parsed ← snap.result?
  let processed := parsed.processedSnap.get
  let header ← processed.result?
  -- the end is a command without syntax, as in `truncateToHeader`: no command equals it
  let rec go (c : Language.Lean.CommandParsedSnapshot) (cmdState : Elab.Command.State)
      (from' : Nat) : Option (Language.Lean.CommandParsedSnapshot × Nat) := do
    if start < c.parserState.pos.byteIdx then
      return ({
        diagnostics := .empty, stx := .missing, parserState := default, nextCmdSnap? := none
        elabSnap := {
          diagnostics := .empty
          elabSnap := default
          resultSnap := .finished none { diagnostics := .empty, cmdState }
          infoTreeSnap := .finished none { diagnostics := .empty }
          reportSnap := default } }, from')
    let next ← c.nextCmdSnap?
    let (rest, first) ← go next.get c.elabSnap.resultSnap.get.cmdState c.parserState.pos.byteIdx
    return ({ c with nextCmdSnap? := some (.finished none rest) }, first)
  let (cmds, first) ← go header.firstCmdSnap.get header.cmdState parsed.parserState.pos.byteIdx
  let header := { header with firstCmdSnap := .finished none cmds }
  return ({ snap with result? := some { parsed with
    processedSnap := .finished none { processed with result? := some header } } }, first)

-- `tagOf` and `convertMessages` (visible + tagged silent diagnostics) are in
-- `Ideil.Engine.Embedded.Status`, which `declStatus` shares.

/-- The 0-based line where the report range of a snapshot starts, if it has one. -/
def rangeLine (text : FileMap) : SnapshotTask.ReportingRange → Option Nat
  | .some r => some (text.toPosition r.start).line.pred
  | _ => none

/-- Walks the tree in preorder, and waits on each child. It stops when a newer version replaces it.
-/
partial def reportTree (st : State) (gen : Nat) (text : FileMap) (t : SnapshotTree) : IO Unit := do
  if (← st.report.get).gen != gen then return
  let (ds, silent) ← convertMessages text t.element.diagnostics.msgLog
  unless ds.isEmpty && silent.isEmpty do
    st.report.modify fun r =>
      if r.gen == gen then { r with diags := r.diags ++ ds, silent := r.silent ++ silent } else r
  for c in t.children do
    if (← st.report.get).gen != gen then return
    unless ← IO.hasFinished c.task do
      if let some l := rangeLine text c.reportingRange then
        st.report.modify fun r => if r.gen == gen then { r with progressLine := some l } else r
    let child ← IO.wait c.task
    reportTree st gen text child

/-- The messages of the header again, for a version whose header did not change.

The incremental processor of Lean gives such a version the old header snapshots without their
messages. (It copies the empty log of the outer snapshot into the new leaf, not the log of the old
leaf.) Thus, the warning of a deprecated import disappears at the first edit after the header.

A leaf that the processor made new has an info tree, and a leaf that it used again has none. The
function keeps the messages of a new leaf with the text of the header. A leaf used again with the
same text gets those messages added to the report of this generation. The function waits until the
header is processed (the reporter also waits for it first). -/
def headerAgain (st : State) (gen : Nat) (text : FileMap) (snap : Lean.InitialSnapshot) :
    IO Unit := do
  let some ok := snap.result? | return
  let hdr := match snap.stx.getTailPos? with
    | some p => String.Pos.Raw.extract text.source 0 p
    | none => ""
  unless ← IO.hasFinished ok.processedSnap.task do
    st.report.modify fun r => if r.gen == gen then { r with progressLine := some 0 } else r
  let processed ← IO.wait ok.processedSnap.task
  if processed.result?.isNone then return
  let leaf ← IO.wait processed.metaSnap.task
  if leaf.infoTree?.isSome then
    let (ds, silent) ← convertMessages text leaf.diagnostics.msgLog
    st.headerDiags.set (hdr, ds, silent)
  else
    let (h, ds, silent) ← st.headerDiags.get
    if h == hdr && !(ds.isEmpty && silent.isEmpty) then
      st.report.modify fun r =>
        if r.gen == gen then { r with diags := r.diags ++ ds, silent := r.silent ++ silent }
        else r

/-! ### `#eval` through `Ideil.Rt.Interp`

After a version is fully reported, each `#eval t` is elaborated again as `def _ideil_interp_eval :
String := Std.Format.pretty (repr (t))` (or `toString (t)` when `t` has no `Repr`). This occurs in
the command state *before* the `#eval`, so `open`s and namespaces apply. `Ideil.Rt.Interp` runs the
IR of that declaration with a fuel limit.

* When Lean's own output on that line is the same text, the message of Lean is replaced by
  `interp: <value>`.
* If not, an `interp: <value>` info diagnostic is added on the `#eval` keyword.
* All that the interpreter does not support (IO, unknown externs, out of fuel), and all that does
  not elaborate, is skipped silently.

It is off unless the editor turned it on (`interpDisplay`, set by `Ideil.UI.EngineBridge`). Thus,
the output of `ideil-engine --diags` stays Lean's own output. `IDEIL_INTERP=off` also turns it
off in the editor. -/

/-- The switch for the `#eval` display, global to the process. The editor sets it. -/
builtin_initialize interpDisplay : IO.Ref Bool ← IO.mkRef false

/-- True if the `#eval` display is on: the editor turned it on and `IDEIL_INTERP` is not `off`. -/
def interpEnabled : IO Bool := do
  return (← interpDisplay.get) && (← IO.getEnv "IDEIL_INTERP") != some "off"

/-- Elaborates `src` after the command state `st`. Returns the environment if there are no errors.
-/
def elabAux (st : Elab.Command.State) (src : String) : IO (Option Environment) := do
  let inputCtx := Parser.mkInputContext src "<ideil-interp>"
  let st := { st with
    messages := {}
    scopes := st.scopes.map fun sc => { sc with opts := Elab.async.set sc.opts false } }
  let s ← Elab.IO.processCommands inputCtx {} st
  if (← IO.getEnv "IDEIL_INTERP_DEBUG").isSome then
    for m in s.commandState.messages.toList do IO.eprintln s!"interp elab: {← m.toString}"
  if s.commandState.messages.hasErrors then return none
  return some s.commandState.env

/-- Our interpreter's rendering of `#eval t`, if it fully supports it. -/
def interpEval (st : Elab.Command.State) (term : String) : IO (Option String) := do
  let n := `_ideil_interp_eval
  for wrap in [s!"Std.Format.pretty (repr ({term}))", s!"toString ({term})"] do
    if let some env ← elabAux st s!"def {n} : String := {wrap}\n" then
      return match Ideil.Rt.Interp.evalString env n { fuel := 2_000_000, maxDepth := 2000 } with
        | .ok v => some v
        | .error _ => none
  return none

/-- The `interp:` diagnostics for every `#eval` of a fully elaborated snapshot. -/
def interpDiags (snap : Lean.InitialSnapshot) (text : FileMap) (ds : Array Diagnostic) :
    IO (Array Diagnostic) := do
  let some parsed := snap.result? | return ds
  let some hps := parsed.processedSnap.get.result? | return ds
  let mut prev := hps.cmdState
  let mut cur := hps.firstCmdSnap.get
  let mut ds := ds
  repeat
    let stx := cur.stx
    if stx.getKind == ``Lean.Parser.Command.eval then
      if let (some p, some tp, some q) := (stx.getPos?, stx[1].getPos?, stx[1].getTailPos?) then
        let term := String.Pos.Raw.extract text.source tp q
        if let some v ← interpEval prev term then
          let pos := text.toPosition p
          let line := pos.line - 1
          let lean? := ds.findIdx? fun d =>
            d.severity == .info && d.range.start.line == line &&
              d.message.trimAscii.toString == v.trimAscii.toString
          match lean? with
          | some i => ds := ds.modify i fun d => { d with message := s!"interp: {v}" }
          | none =>
            let col := pos.column
            ds := ds.push { range := { start := ⟨line, col⟩, stop := ⟨line, col + 5⟩ },
                            severity := .info, message := s!"interp: {v}" }
    prev := cur.elabSnap.resultSnap.get.cmdState
    match cur.nextCmdSnap? with
    | some n => cur := n.get
    | none => break
  return ds

/-- How a version is handed to the embedded engine's processor (`create`). -/
inductive RunMode where
  /-- A new processor (an open, a restart): nothing of an earlier run, the import included. -/
  | start
  /-- The processor's next run: it takes from the run before what it can. -/
  | update
  /-- The processor's next run with every command afresh, the header's import kept when the header
  is unchanged (`Engine.refresh`). -/
  | refresh
  /-- The processor's next run of the same text, after the run before has ended: the command that
  has the byte `start` and those after it are elaborated afresh (`cutFrom?`). -/
  | resume (start : Nat)
  deriving DecidableEq

/-- Starts the elaboration of `text` as `version` of `path`. The function makes a new generation and
cancels the requests that are in progress. Then, after the previous run returned, it starts the
processor and a reporter task. With `cut`, every command is elaborated afresh (`Proc.run`), and
with `from?` the one that has this byte and those after it (`cutFrom?`, for the text of the run
before, which has ended). It returns at once. `st.report.done` is set when the reporter finished.

The run takes the processor when it is queued. An open or a restart queued after it replaces the
processor, and a run of theirs must not start from this run's snapshots (nor this run from theirs):
a run reading the processor when it starts, behind an import, took the snapshots of the run queued
before it into the new processor.

`noteInputs` runs with the document when the import is over, and before the next one of this engine
starts.

The run belongs to the epoch that `st.epoch` has now. A question of its import ends when that
number changes. The run says to `cad?` when its import ended, before the next one can start.

`first?` is the first byte at which the run can differ from the run before it whose import it takes
(`changedFrom?`), and `none` when it makes an import of its own. `cad?` gets it with the text. -/
def startRun (st : State) (path : System.FilePath) (version : Nat) (text : String)
    (cut : Bool := false) (cad? : Option CadHost.Session := none) (first? : Option Nat := none)
    (from? : Option Nat := none)
    (noteInputs : DocState → BaseIO Unit := fun _ => pure ()) : IO Unit := do
  let gen ← st.genCounter.modifyGet fun g => (g + 1, g + 1)
  st.report.set { gen, done := false }
  -- superseded requests end with `requestCancelled` instead of burning CPU
  cancelInflight st
  let text := text.crlfToLf
  let uri ← pathToUri path
  let mod ← moduleFromDocumentUri uri
  let dm : DocumentMeta := {
    uri, mod, version, text := text.toFileMap, dependencyBuildMode := .never }
  -- (after a cut no command of the run before is kept)
  let first? := if cut then first?.map fun _ => 0 else first?
  let document ← if let some cad := cad? then
      cad.beginRun dm.mkInputContext.fileName dm.text.source first?
    else pure 0
  let prev ← st.lastRun.get
  let prevImport ← st.lastImport.get
  let proc ← st.processor.get
  let epoch ← st.epoch.get
  let call : RunCall := {
    over? := return if (← st.epoch.get) == epoch then none else some supersededReason
    document }
  let ended : BaseIO Unit := if let some cad := cad? then cad.importEnded else pure ()
  -- Run the processor after the previous invocation returned (it is cheap:
  -- it only fast-forwards over reusable snapshots and spawns tasks) and after the previous
  -- run's import ended: `cad?` has the files of one import, that of the last run.
  let run ← IO.mapTask (t := prev) (prio := .dedicated) fun _ => do
    let _ ← IO.wait prevImport
    try
      let cut (old : Lean.InitialSnapshot) : Lean.InitialSnapshot :=
        if cut then Language.Lean.truncateToHeader old
        else ((from?.bind (cutFrom? old)).map (·.1)).getD old
      let snap ← proc.run dm.mkInputContext cut call
      st.doc.set (some { path, dmeta := dm, snap, gen, proc })
      let _ ← IO.asTask (prio := .dedicated) do
        try
          headerAgain st gen dm.text snap
          reportTree st gen dm.text (toSnapshotTree snap)
        catch e =>
          st.lastError.set (some s!"reporter: {e}")
        if (← st.report.get).gen == gen && (← interpEnabled) then
          try
            let ds ← interpDiags snap dm.text (← st.report.get).diags
            st.report.modify fun r => if r.gen == gen then { r with diags := ds } else r
          catch e =>
            if (← IO.getEnv "IDEIL_INTERP_DEBUG").isSome then IO.eprintln s!"interp hook: {e}"
        -- the engine's statement that this version is checked: only here, at the end of a
        -- reporter that walked the whole tree
        let failed := (← st.lastError.get).isSome
        st.report.modify fun r =>
          if r.gen == gen then
            { r with done := true, finished := !failed, progressLine := none,
                     diags := sortDiagnostics r.diags }
          else r
      let some header := snap.result? | do
        ended
        return none
      return some (← BaseIO.mapTask (prio := .dedicated) (t := header.processedSnap.task)
        fun _ => do
          ended
          noteInputs { path, dmeta := dm, snap, gen, proc })
    catch e =>
      st.lastError.set (some s!"processor: {e}")
      st.report.modify fun r => if r.gen == gen then { r with done := true } else r
      return none
  st.lastRun.set (run.map fun _ => ())
  st.lastImport.set (run.bind fun
    | .ok (some header) => header
    | _ => .pure ())

/-- Mirrors `FileWorker.getInteractiveGoals` + `handlePlainGoal` (minus goal diffs). -/
def tacticGoals (d : DocState) (hoverPos : String.Pos.Raw) (timeoutMs : Nat) :
    IO (Option (Option Goals)) := do
  let doc ← toEditableDocument d
  let some rs? ← waitTimeout (FileWorker.findGoalsAt? doc hoverPos).task timeoutMs
    | return none
  let some rs := rs? | return some none
  let mut out := #[]
  for { ctxInfo := ci, tacticInfo := ti, useAfter, .. } in rs do
    let ci :=
      if useAfter then { ci with mctx := ti.mctxAfter } else { ci with mctx := ti.mctxBefore }
    let gs := List.toArray <| if useAfter then ti.goalsAfter else ti.goalsBefore
    let strs ← ci.runMetaM {} do
      gs.mapM fun g => return toString (← Widget.goalToInteractive g).pretty
    out := out ++ strs
  return some (some { goals := out })

/-- Mirrors `FileWorker.getInteractiveTermGoal`. -/
def termGoal (d : DocState) (hoverPos : String.Pos.Raw) (timeoutMs : Nat) :
    IO (Option Goals) := do
  let t := Language.Lean.findInfoTreeAtPos d.snap d.dmeta.text hoverPos (includeStop := true)
  let some (some infoTree) ← waitTimeout t timeoutMs | return none
  let some { ctx := ci, info := i@(Elab.Info.ofTermInfo ti), .. } := infoTree.termGoalAt? hoverPos
    | return none
  let ty ← ci.runMetaM i.lctx do
    instantiateMVars <| ti.expectedType?.getD (← Meta.inferType ti.expr)
  let lctx' := if ti.isBinder then i.lctx.pop else i.lctx
  let g ← ci.runMetaM lctx' do
    Widget.goalToInteractive (← Meta.mkFreshExprMVar ty).mvarId!
  return some { goals := #[toString g.pretty], isTermGoal := true }

/-- `Engine.goalsAt`: the tactic goals at `pos`, or else the expected type of the term there. Each
step waits up to the goal timeout. -/
def goalsAt (st : State) (pos : Pos) : IO (Option Goals) := do
  -- make sure the latest `update` has reached the processor
  let _ ← waitTimeout (← st.lastRun.get) st.goalTimeoutMs
  let some d ← st.doc.get | return none
  let hoverPos := pos.toUtf8 d.dmeta.text
  try
    match ← tacticGoals d hoverPos st.goalTimeoutMs with
    | some (some g) => return some g
    | some none => termGoal d hoverPos st.goalTimeoutMs
    | none => return none
  catch e =>
    st.lastError.set (some s!"goalsAt: {e}")
    return none

/-- `Engine.waitIdle`: polls every 5 ms until the current version is fully reported. -/
def waitIdle (st : State) (timeoutMs : Nat) : IO Bool := do
  let deadline := (← IO.monoMsNow) + timeoutMs
  repeat
    if (← st.report.get).done then return true
    if (← IO.monoMsNow) ≥ deadline then return false
    IO.sleep 5
  return false

/-- The header environment and the environment of each command of document `d`, whose snapshot
tasks are all finished. -/
def elabResultOfDoc (d : DocState) : IO (Option Kernel.ElabResult) := do
  let some parsed := d.snap.result? | return none
  let some hps := parsed.processedSnap.get.result? | return none
  let mut cmds : Array Kernel.CommandEnv := #[]
  let mut cur := hps.firstCmdSnap.get
  repeat
    let line := match cur.stx.getPos? with
      | some p => (d.dmeta.text.toPosition p).line - 1
      | none => 0
    cmds := cmds.push
      { line, env := cur.elabSnap.resultSnap.get.cmdState.env,
        tree? := cur.elabSnap.infoTreeSnap.get.infoTree? }
    match cur.nextCmdSnap? with
    | some n => cur := n.get
    | none => break
  return some { headerEnv := hps.cmdState.env, commands := cmds }

/-- `elabResultOfDoc` of document `d`, after its version is the version that is fully reported.
(All snapshot tasks are finished by then.) -/
def elabResultOf (st : State) (d : DocState) : IO (Option Kernel.ElabResult) := do
  let r ← st.report.get
  unless r.done && r.gen == d.gen do return none
  elabResultOfDoc d

/-- `elabResultOf` the current document. -/
def elabResult (st : State) : IO (Option Kernel.ElabResult) := do
  let some d ← st.doc.get | return none
  elabResultOf st d

/-! ### The fresh elaboration beside the current run

The re-check judges an elaboration of exactly the saved text that takes nothing from an earlier run
of a command (`Engine.verify`). An incremental run takes the results of the commands before the
first change from the run before it; a command whose result depends on text after it (one that
reads the whole file) then keeps a result that the text no longer gives. The fresh elaboration runs
beside the current run, in Lean's processor of the current document (`Proc.process`), from the
current run's snapshot cut back to its header (`Language.Lean.truncateToHeader`, the mechanism of
`lean --incr-header-load`). The header's import is shared when the saved text's header is unchanged
(the imported environment is immutable); another header imports again, unless it leads to the CAD
library (`setupImports`). The current run is not touched: it goes on serving goals, diagnostics and
the gutter. -/

/-- The diagnostics of the finished run `d` (every snapshot task finished), as the reporter makes
them: the messages of its tree in preorder, the header's messages again when the processor took
the header (`headerAgain`), and the `#eval` display when it is on. -/
partial def docDiagnostics (st : State) (d : DocState) : IO (Array Diagnostic) := do
  let text := d.dmeta.text
  let rec walk (t : SnapshotTree) : IO (Array Diagnostic) := do
    let (ds, _) ← convertMessages text t.element.diagnostics.msgLog
    let mut out := ds
    for c in t.children do
      out := out ++ (← walk (← IO.wait c.task))
    return out
  let mut ds ← walk (toSnapshotTree d.snap)
  -- a header the processor took has no messages of its own (`headerAgain`)
  if let some ok := d.snap.result? then
    let processed ← IO.wait ok.processedSnap.task
    if processed.result?.isSome then
      let leaf ← IO.wait processed.metaSnap.task
      if leaf.infoTree?.isNone then
        let hdr := match d.snap.stx.getTailPos? with
          | some p => String.Pos.Raw.extract text.source 0 p
          | none => ""
        let (h, hds, _) ← st.headerDiags.get
        if h == hdr then ds := hds ++ ds
  if ← interpEnabled then
    try ds ← interpDiags d.snap text ds catch _ => pure ()
  return sortDiagnostics ds

/-- A fresh elaboration of `text` as the file of document `d`, beside `d`'s run: the processor of
`d`'s run (`DocState.proc`) from `d`'s snapshot cut back to its header. It waits until `d`'s header
is processed. The result is the new run's document (generation 0); its tasks run in the
background. -/
def sideRun (d : DocState) (text : String) : IO DocState := do
  let dm : DocumentMeta := { d.dmeta with text := text.toFileMap }
  let old := Language.Lean.truncateToHeader d.snap
  let snap ← d.proc.process { beside := true } (some old) { dm.mkInputContext with }
  return { d with dmeta := dm, snap, gen := 0 }

/-- Roots for a separate export of the declarations independent of placeholders. Only an
unambiguous, complete and axiom-free declaration can supply roots. For each local constant
keep the reverse dependency edges from both type and body. Removing a constant removes its
whole declaration and all users, including indirect ones. Imports are part of the export's
dependency closure, never local roots. Unattributed local helpers fail closed. -/
def independentRoots (env : Environment) (ds : DeclStatuses) (conflicts : NameSet) :
    Array Name := Id.run do
  unless ds.complete do return #[]
  -- Public and private declarations compete for the same user name. Preserve namespace,
  -- structure and macro scopes. The constants handed to the checker retain their exact names.
  let mut seen : NameSet := {}
  let mut duplicate := conflicts
  for d in ds.decls do
    for n in d.constants do
      let id := privateToUserName n
      if seen.contains id then duplicate := duplicate.insert id
      seen := seen.insert id
  let mut users : NameMap (List Name) := {}
  let mut roots : NameSet := {}
  for d in ds.decls do
    unless d.canCheckPart do continue
    let some first := d.constants[0]? | continue
    let eligible := d.constants.all fun n =>
      !duplicate.contains (privateToUserName n) && (env.getModuleIdxFor? n).isNone &&
        (env.find? n).any fun ci => !Kernel.Verify.notJudged ci && !ci.isAxiom
    unless eligible do continue
    for n in d.constants do
      let some ci := env.find? n | continue
      roots := roots.insert n
      -- All constants of a declaration stand or fall together.
      users := users.insert n (first :: (users.find? n).getD [])
      users := users.insert first (n :: (users.find? first).getD [])
      for dep in ci.getUsedConstantsAsSet do
        if (env.getModuleIdxFor? dep).isNone then
          users := users.insert dep (n :: (users.find? dep).getD [])
  let mut queue := users.toList.filterMap fun (n, _) =>
    if roots.contains n then none else some n
  while let n :: rest := queue do
    queue := rest
    for u in (users.find? n).getD [] do
      if roots.contains u then
        roots := roots.erase u
        queue := u :: queue
  return roots.toArray

/-- The judgement of the finished run `d` of the current document by `checker`, with what the
export leaves out of it (`scopeOf`; on a state with its own cache of command data, so the current
run's cache stays). -/
def judgeDoc (st : State) (d : DocState) (checker : Kernel.Verify.Checker) (timeoutMs : Nat)
    (watch : Kernel.Verify.Watch := {}) : IO Checked := do
  let some r ← elabResultOfDoc d
    | return { outcome := .error, checker, reason := "the elaboration of the saved text failed" }
  let v ← Ideil.Kernel.Verify.check checker r.finalEnv timeoutMs watch
  -- what the export left out of this same version (no acceptance without knowing it)
  let localState := { st with statusCache := ← IO.mkRef {} }
  let (decls, coveredThroughLine, complete) ← declsOfDoc localState d
  let missing : Checked :=
    { outcome := .error, checker, reason := "the scope of the re-check is not known" }
  unless complete do return missing
  let some (judgedDecls, unjudged, conflicts) ← scopeOf localState d | return missing
  let statuses := { decls, coveredThroughLine, complete, version := d.dmeta.version : DeclStatuses }
  let mut part? := none
  -- (the time that the checker used of its own limit, which is longer for a large export)
  let limit := Kernel.Verify.checkerTime timeoutMs v.exportBytes
  let used := v.ms - v.exportMs
  if v.canCheckPart && used < limit then
    let roots := independentRoots r.finalEnv statuses conflicts
    unless roots.isEmpty do
      let part ← Kernel.Verify.checkRoots checker r.finalEnv roots
        (min timeoutMs (limit - used)) watch
      part? := some (part, roots)
  return { toVerdict := { v with judgedDecls, unjudged }, statuses? := some statuses, part? }

/-! ### Scratchpad

`evalScratch` elaborates the scratch text with `Elab.IO.processCommands` (as `elabAux` does for the
`#eval` display). It does this in the command state after the last command of the current version.
Thus, the `open`s, namespaces, variables and definitions of the file are in scope. When the file has
no command, it uses the header state. The messages of Lean are converted exactly as those of the
file (`convertMessages`), with positions in the scratch text.

`#eval` runs in this process (the worker when supervised). Two goal timeouts limit the run. After
them, the engine answers `scratchTimeoutMsg`, and the task continues to run until the engine
restarts (the stuck rule of the supervised watchdog, Ctrl-R). -/

/-- The command state after the last command of the current version that is fully reported (the
header state when the file has no command). The result is `none` during the elaboration, or without
a document. -/
def lastCmdState (st : State) : IO (Option Elab.Command.State) := do
  let some d ← st.doc.get | return none
  let r ← st.report.get
  unless r.done && r.gen == d.gen do return none
  let some parsed := d.snap.result? | return none
  let some hps := parsed.processedSnap.get.result? | return none
  let mut cs := hps.cmdState
  let mut cur := hps.firstCmdSnap.get
  repeat
    cs := cur.elabSnap.resultSnap.get.cmdState
    match cur.nextCmdSnap? with
    | some n => cur := n.get
    | none => break
  return some cs

/-- `Engine.evalScratch` (see the section above). -/
def evalScratch (st : State) (text : String) : IO (Array Diagnostic) := do
  -- the latest `update` reaches the processor, then the version finishes (one goal timeout)
  let _ ← waitTimeout (← st.lastRun.get) st.goalTimeoutMs
  let deadline := (← IO.monoMsNow) + st.goalTimeoutMs
  let mut cs? ← lastCmdState st
  while cs?.isNone && (← IO.monoMsNow) < deadline do
    IO.sleep 20
    cs? ← lastCmdState st
  let some cs := cs? | return #[scratchError scratchNotReadyMsg]
  let text := text.crlfToLf
  let inputCtx := Parser.mkInputContext text "<scratch>"
  let cs := { cs with
    messages := {}
    scopes := cs.scopes.map fun sc => { sc with opts := Elab.async.set sc.opts false } }
  let budget := 2 * st.goalTimeoutMs
  let task ← IO.asTask (prio := .dedicated) do
    let s ← Elab.IO.processCommands inputCtx {} cs
    let (ds, _) ← convertMessages text.toFileMap s.commandState.messages
    pure ds
  match ← waitTimeout task budget with
  | some (.ok ds) => return sortDiagnostics ds
  | some (.error e) => return #[scratchError s!"scratch: {e}"]
  | none => return #[scratchError (scratchTimeoutMsg budget)]

/-- The current time in ns after the Unix epoch (the clock that file modification times use). -/
def nowNs : IO Nat :=
  return (← Std.Time.Timestamp.now).toNanosecondsSinceUnixEpoch.val.toNat

/-- The library of the toolchain as `inToolchainLib` compares a file with it: the folder in each of
its spellings, and its real path (its symbolic links and `..` components resolved). -/
structure ToolchainLib where
  /-- The spellings of the folder that a path to one of its files can start with. -/
  spellings : Array String
  /-- Its real path, or `none` when it cannot be resolved. -/
  real? : Option String

/-- The library of the toolchain at `sysLib` (`<sysroot>/lib/lean`), with its real path resolved
one time. Lake names the folder by its real path, also when a link leads to the toolchain, so that
is a spelling of it too. No other folder is: a build folder of a project that is a link into the
toolchain stays a folder of the project. -/
def ToolchainLib.of (sysLib : String) : IO ToolchainLib := do
  let real? := (← realPath? sysLib).map (·.toString)
  return { spellings := #[sysLib] ++ real?.toArray, real? }

/-- True if the file `p` is in the library of the toolchain `lib` or below it. Both tests must
pass, each by whole path components (`<sysroot>/lib/lean-x/F` is not in `<sysroot>/lib/lean`):

* `p` as it is spelled is under the folder in one of its spellings. Only such a path is examined
  further, so the files of a project cost no system call here;
* the real path of `p`, with its symbolic links and `..` components resolved, is under the real
  path of the folder. So a spelling such as `<sysroot>/lib/lean/../../../x/M.olean`, or a link in
  the folder to a folder outside it, does not make a file the toolchain's.

The answer is `false` when a real path cannot be resolved (a file that is not there, a folder that
cannot be read): such a file is listed and looked at again, never left out. -/
def inToolchainLib (lib : ToolchainLib) (p : System.FilePath) : IO Bool := do
  if !lib.spellings.any (Ideil.Core.Path.within · p.toString) then return false
  let some real := lib.real? | return false
  let some rp ← realPath? p | return false
  return Ideil.Core.Path.within real rp.toString

/-- What the folder at `dir` is, whatever its name: its device and its inode. The result is `none`
when it is not there. -/
def folderId (dir : System.FilePath) : IO (Option (Nat × Nat)) := do
  try let s ← Ideil.Rt.IO.stat dir; return some (s.dev, s.ino) catch _ => return none

/-- True if the build product `f` is of the part `InputsScope.packages` for the document whose
path is spelled in each of the ways `docs` (as written, as its real path): `f` is under
`A/.lake/packages/` for a folder `A` that holds the document in one of those spellings, and the
document is under `A/.lake/packages/` in none of them. The paths are compared by whole components,
as they are written. A path that is not absolute, or that names its folders in another way than
every spelling of the document's path, is of the part `own`, which is asked more often. Thus a
misread path is looked at more often, never less. -/
def inPackagesOfAny (docs : Array System.FilePath) (f : System.FilePath) : Bool := Id.run do
  if !f.toString.startsWith "/" then return false
  let fs := (f.toString.splitOn "/").toArray
  let dss := (docs.filter (·.toString.startsWith "/")).map fun d =>
    (d.toString.splitOn "/").toArray
  for h : i in [0:fs.size] do
    if fs[i] == ".lake" && fs[i + 1]? == some "packages" && i + 2 < fs.size then
      -- the spellings in which the folder `A` (the first `i` components) holds the document
      let holds := dss.filter fun ds => i < ds.size && fs.extract 0 i == ds.extract 0 i
      -- ... and in none of which the document is in the packages of `A`
      if !holds.isEmpty &&
          !holds.any (fun ds => ds[i]? == some ".lake" && ds[i + 1]? == some "packages") then
        return true
  return false

/-- `inPackagesOfAny` for the document's path in the one spelling `doc`: `f` is under
`A/.lake/packages/` for a folder `A` that holds the document, and the document is not under
`A/.lake/packages/`. -/
def inPackagesOf (doc f : System.FilePath) : Bool := inPackagesOfAny #[doc] f

/-- The `.olean` files that the messages of a header name when its imports did not load
("object file 'F' of module M does not exist"), as (module, file). -/
def missingObjects (msgs : List String) : Array (String × System.FilePath) := Id.run do
  let mut out := #[]
  for m in msgs do
    for part in (m.splitOn "object file '").drop 1 do
      match part.splitOn "' of module " with
      | file :: rest :: _ =>
        let mod := ((rest.splitOn " does not exist").headD "").trimAscii.toString
        out := out.push (mod, (file : System.FilePath))
      | _ => pure ()
  return out

/-- The test of the part of a listed file for the document at `doc` (`inPackagesOfAny`), against
the document's path as written and as its real path. A document opened through a link of its folder
still finds the packages of its workspace. A file is of the part `packages` only when the document
is under that `.lake/packages` folder in neither spelling: a document of a package opened through
`A/.lake/packages/dep`, a link to a folder outside it, keeps the build products of its own package
in the part `own`. -/
def packagesTest (doc : System.FilePath) : IO (System.FilePath → Bool) := do
  return inPackagesOfAny #[doc, (← realPath? doc).getD doc]

/-- What a header whose imports did not load looked for, outside the library of the toolchain
(`lib`). A file is the toolchain's by the folder it is in, spelled and real (`inToolchainLib`),
never by the name of its module: a project may name its own modules under `Lean` or `Std`.

* for each module that the header names, its `.olean` as the search path finds it now. It has its
  time and size when it exists, or else it is an absent file;
* when no entry of the search path holds its package, the file that it is expected to be in, for
  each entry;
* the files that the messages of the header name as not there (`missingObjects`);
* the files behind the header that are in `reached` (`State.reached`): for an import of the CAD
  library that was refused, those that a build of a module behind it writes.

Each absent file counts as changed when it comes into existence. Thus, the next question about the
inputs finds a build that finishes after the failed import. -/
def listLookedFor (d : DocState) (msgs : List String) (lib : ToolchainLib) (importAt : Nat)
    (reached : Array InputFile := #[]) : IO InputsBase := do
  let sp ← Lean.searchPathRef.get
  let inPkgs ← packagesTest d.path
  let mut files : Array InputFile := #[]
  let mut tainted? : Option String := none
  let absent (m : String) (path : System.FilePath) : InputFile :=
    { module := m, path, mtimeNs := 0, size := 0, absent := true, inPackages := inPkgs path }
  let named := (Lean.Elab.HeaderSyntax.imports ⟨d.snap.stx⟩ (includeInit := false)).map (·.module)
  for m in named do
    match ← sp.findWithExt "olean" m with
    | some path =>
      if ← inToolchainLib lib path then continue
      match ← fileTimes path with
      | some (mtimeNs, size, ctimeNs) =>
        if writtenSince importAt mtimeNs ctimeNs && tainted?.isNone then
          tainted? := some (toString m)
        files := files.push { module := toString m, path, mtimeNs, size,
                              inPackages := inPkgs path }
      | none => files := files.push (absent (toString m) path)
    | none =>
      for e in sp do
        if !(← inToolchainLib lib e) then
          files := files.push (absent (toString m) (Lean.modToFilePath e m "olean"))
  for (m, path) in missingObjects msgs do
    if !(← inToolchainLib lib path) && (← fileStamp path).isNone then
      files := files.push (absent m path)
  -- (listed before the import was refused, so they count as they were then)
  files := files ++ reached.map fun f => { f with inPackages := inPkgs f.path }
  return { importAt, files, tainted? }

/-- Why the inputs of a check are not all listed when its header was not read. -/
def headerNotReadWhy : String := "its engine did not read the file's header"

/-- Why the inputs of a check are not all listed when the search path does not lead to the build
product of module `m`, which the import read. In Lean 4.36 this does not occur after an import that
loaded: `Lean.findOLean` answers from the folder of the module's package that it found for the
import, without a look at the file, so the reason is a defense. -/
def notFoundWhy (m : Name) : String := s!"no build product of {m} on the search path"

/-- Why the inputs of a check are not all listed when module `m` was imported from the files that
Lake names in its artifact cache and the search path leads to no record of Lake's build of it
(`<root>/M.trace`): a new build of `m` names other files, and nothing would tell. -/
def noTraceWhy (m : Name) : String := s!"no record of Lake's build of {m} on the search path"

/-- Why the inputs of a check are not all known when module `m` was imported from the files that
Lake names in its artifact cache, and two folders of the search path hold a record of a build of
`m`, and the folder of the source does not tell which one is the module's (`SrcPath.ownFolder?`).
Lake leaves the old record when a module moves to another package. -/
def twoTracesWhy (m : Name) : String :=
  s!"two build folders hold a record of Lake's build of {m}, and its source does not tell which \
    one is its own"

/-- Why the check of a file is never confirmed as current when Lake's record of the build of `m`,
which it took from its artifact cache, cannot be read or does not name its files. -/
def badTraceWhy (m : Name) : String := s!"Lake's record of its build of {m} does not name its files"

/-- Why the check of a file is not confirmed as current when two folders of the search path hold an
`.olean` of module `m`, and no answer of Lake for this header tells which is the module's. Lake
leaves the old file when a module moves to another package. -/
def twoFilesWhy (m : Name) : String :=
  s!"two build folders hold a compiled file of {m}, and Lake was not asked which one is its own"

/-- Why the check of a file is not confirmed as current when the search path leads to an `.olean` of
module `m` and no source folder of the project holds `m`. The source was taken away and Lake left
the compiled file, or the file was compiled without Lake. Nothing tells the two apart, and nothing
can say that the file is current. -/
def noSourceWhy (m : Name) : String :=
  s!"no folder of the project holds the source of {m}, so its compiled file can be an old one"

/-- True if the files `arts` of module `m`, which is in Lake's artifact cache, are those of the last
build, whose record is the text `record` (`M.trace`). Its `outputs` name each file by its content:
the `.olean` and its parts (`o`), and the compiled code (`rs`, `ir.sig`; `r`, `ir`). Lake can give
an import fewer parts than there are: a `module` file does not read the private part. Compiled code
that Lake builds apart is not in the record. Lake writes it to its place in the build folder, under
the name of the module, so its own stamp shows a change. The result is `none` for a text that is not
such a record. -/
def recordNames? (record : String) (m : Name) (arts : ImportArtifacts) : Option Bool := do
  guard (Ideil.Core.JsonDepth.textWithin record)
  let outputs ← ((Json.parse record).toOption.bind (·.getObjVal? "outputs" |>.toOption))
  let names (key : String) : Option (Array String) :=
    match outputs.getObjVal? key with
    | .ok (.arr xs) => xs.mapM fun | .str s => some s | _ => none
    | .ok (.str s) => some #[s]
    | _ => none
  let oleans ← names "o"
  let files (group : Nat) : Array String :=
    (arts.toArrays[group]?.getD #[]).filterMap (·.fileName)
  let code := files 1
  let same (file? : Option String) (key : String) : Bool :=
    file?.all fun file => match names key with
      | some ns => ns.contains file
      | none => file.startsWith s!"{m.getString!}."
  return !(files 0).isEmpty && (files 0).isPrefixOf oleans && same code[0]? "rs" &&
    same code[1]? "r"

/-- The most bytes that are read of Lake's record of the build of one module. It holds the messages
of the build. -/
def recordMax : Nat := 64 * 1024 * 1024

/-- Why a check is not confirmed as current when the native library `p` of the project (a
`dynlib` or a plugin of Lake) changed after this process loaded it. A process loads a library one
time, so its code stays what was loaded until the process ends. -/
def libChangedWhy (p : System.FilePath) : String :=
  s!"{p.fileName.getD p.toString} changed after its engine loaded it"

/-- The build products that the finished header of `d` imported, outside the library of the
toolchain. For each module, these are the files that its import reads (`importParts`: the
`.olean`, the private and server parts of a `module` file, the compiled code, `.ir` only when
`.ir.sig` is there) as the search path finds them now, each with its modification time and size,
or as absent. A file is the toolchain's by the folder that it is in (the `lib/lean` of the
sysroot, spelled and real: `inToolchainLib`), never by the name of its module: a project may name
its own modules under `Lean`, `Std` or the name of a package that it depends on. A file modified
at or after `importAt` (the start of the import) taints the list, because it is possible that the
import read either version. A header whose imports did not load lists what it looked for, with the
files of `reached` (`listLookedFor`).

A module of `arts` (Lake's artifact cache, `State.importArts`) was imported from the files that
Lake names, so those are listed, each present (a file of the cache is named by its content, so it
is not rewritten). Beside them is Lake's record of its build, `M.trace`: Lake writes it again with
every build of the module, which names other files in the cache. Its change is a change of the
inputs, so a new build is found although the files that were read stay as they were. The record is
also read (`recordNames?`), because the build can be newer than the answer of Lake that the engine
was created with, and older than the import. When it names other files than those of `arts`, the
import read an earlier build, and the list is tainted.

Lake leaves the record of a module that moved to another package, so more than one folder can hold
one. The order of the search path does not tell which of them is the module's. The folder of its
source does (`SrcPath.ownFolder?`, with `sources?`), and that one is read. All of them are listed.
When the source does not tell, the list is not complete (`twoTracesWhy`).

A module of `arts` in a build folder (`builtFile?`) is one of which the search path could lead to
another file. Lake named its file, so that is the one that was imported, and it is listed as any
other file of a build folder.

A header can be edited after Lake's answer. The import of a module that Lake did not name reads what
the search path leads to, and that can be an old file: `finder` tells if another folder holds a file
of the module too (`twoFilesWhy`), and `sources?`, the source folders of the project when Lake gave
them, if its source is gone (`noSourceWhy`). The list is not complete then. The libraries that come
with the app have no source in the project: `offered` are their folders.

A module of the build folder can also have older files than the import read. Lake puts a file of
its cache back as a link, with the modification time of its first build. Lake writes the record of
the module then, so a record from `importAt` or later taints the list too. The record of a module of
the part `own` is listed also: Lake writes it after the files of the module, so an engine that
imports between the two, and asks Lake then, is asked again when the build of the module is over.

A file that was written before the import can take the place of the one that was read. So the list
is made as soon as the import is over. A file that was put into its folder during the import has a
new change time (`fileTimes`), and one that came with its folder is seen by the folder: a folder of
the search path that is another than before the import (`State.folders`) taints the list. The
modules of the list, with the `.olean` of each, are `InputsBase.loaded`, for the comparison with
Lake's answer.

Each file is marked with its part (`InputFile.inPackages`, `inPackagesOf`): the files under the
`.lake/packages` folder of the workspace, and the files of the cache of a module whose record is
there, are of the part `packages`; every other file is of the part `own`.

The list says why it is not complete (`InputsBase.gap?`) when the header was not read, when the
search path does not lead to the build product of a module that the import read, or, for a module
of the cache, to the record of its build (`noTraceWhy`, `twoTracesWhy`) or to one that tells its
files (`badTraceWhy`). -/
def listInputs (d : DocState) (st : State) (importAt : Nat) : IO InputsBase := do
  let (arts, sources?) := (st.importArts, st.sources?)
  let some parsed := d.snap.result?
    | return { importAt, gap? := some headerNotReadWhy, loaded := { importAt } }
  let sp ← Lean.searchPathRef.get
  let lib ← ToolchainLib.of ((← Ideil.Rt.sysroot) / "lib" / "lean").toString
  let processed := parsed.processedSnap.get
  let some hps := processed.result? | do
    let msgs ← processed.diagnostics.msgLog.toList.mapM (·.data.toString)
    listLookedFor d msgs lib importAt (← st.reached.get)
  let mut files : Array InputFile := #[]
  let mut tainted? : Option String := none
  let mut gap? : Option String := none
  let header := hps.cmdState.env.header
  let inPkgs ← packagesTest d.path
  let finder ← SrcPath.Finder.of (sp.toArray.filter (!lib.spellings.contains ·.toString))
  let sources? ← sources?.mapM SrcPath.Finder.of
  let offered ← st.offered.mapM Ideil.Rt.IO.physicalPath
  let mut folders : Std.HashMap String (Array String) := {}
  let mut loaded : LoadedModules := { importAt, imported := true }
  for h : i in [0:header.moduleNames.size] do
    let m := header.moduleNames[i]
    if let some path := (arts.find? m).bind (·.olean?) then
      if SrcPath.atModulePath m path then
        folders := folders.alter (SrcPath.oleanRoot m path).toString fun ms? =>
          some ((ms?.getD #[]).push (toString m))
      else loaded := { loaded with files := loaded.files.push (toString m, path) }
    -- a module of Lake's artifact cache: the files the import read, and the record of the build
    let built? := builtFile? arts m
    if let some a := if built?.isSome then none else arts.find? m then
      let records ← finder.files m "trace"
      let record? ← if records.size ≤ 1 then pure records[0]?
        else match ← sources?.mapM (SrcPath.ownFolder? · finder m) with
          | some (some dir) => pure (records.find? (· == Lean.modToFilePath dir m "trace"))
          | _ => pure none
      if record?.isNone && gap?.isNone then
        gap? := some (if records.isEmpty then noTraceWhy m else twoTracesWhy m)
      -- (the files of the cache are of the part of the module's record)
      let inPackages := match record? with
        | some record => inPkgs record
        | none => !records.isEmpty && records.all inPkgs
      -- (the stamp first: a build that writes the record from here on is a change)
      let mut parts := a.toArrays.flatten
      for record in records do
        if let some (mtimeNs, size, ctimeNs) ← fileTimes record then
          files := files.push { module := toString m, path := record, mtimeNs, size,
                                inPackages := inPkgs record }
          if writtenSince importAt mtimeNs ctimeNs && tainted?.isNone then
            tainted? := some (toString m)
        else parts := parts.push record
      if let some record := record? then
        let text ← Ideil.Rt.IO.readControlText record recordMax
        match recordNames? text m a with
        | some true => pure ()
        | some false => if tainted?.isNone then tainted? := some (toString m)
        | none => if gap?.isNone then gap? := some (badTraceWhy m)
      for part in parts do
        match ← fileTimes part with
        | some (mtimeNs, size, ctimeNs) =>
          if writtenSince importAt mtimeNs ctimeNs && tainted?.isNone then
            tainted? := some (toString m)
          files := files.push { module := toString m, path := part, mtimeNs, size, inPackages }
        -- (a file the import read that is gone)
        | none => if tainted?.isNone then tainted? := some (toString m)
      continue
    let path? ← match built? with
      | some path => pure (some path)
      | none => try some <$> Lean.findOLean m catch _ => pure none
    let some path := path? | do
      if gap?.isNone then gap? := some (notFoundWhy m)
      loaded := { loaded with files := loaded.files.push (toString m, "") }
      continue
    if ← inToolchainLib lib path then continue
    let folder ← finder.physical (SrcPath.oleanRoot m path)
    let own ← if offered.contains folder then
        pure (Ideil.Core.Path.within folder.toString (← Ideil.Rt.IO.physicalPath path).toString)
      else pure false
    if own then loaded := { loaded with app := loaded.app.push (toString m, path) }
    else if (arts.find? m).isNone then
      folders := folders.alter (SrcPath.oleanRoot m path).toString fun ms? =>
        some ((ms?.getD #[]).push (toString m))
    if built?.isNone && gap?.isNone then
      let dir := SrcPath.oleanRoot m path
      if ← finder.another m dir then gap? := some (twoFilesWhy m)
      else if let some sources := sources? then
        unless own || (← sources.hasSource m) do
          gap? := some (noSourceWhy m)
    -- (the `.olean` the import read records whether the module is a `module` file)
    let parts := importParts path ((header.moduleData[i]?.map (·.isModule)).getD true)
    let inPackages := inPkgs path
    let mut irSig := true
    for h : k in [0:parts.size] do
      let part := parts[k]
      -- (`.ir` is read only when `.ir.sig` is there, whose arrival is watched)
      if k + 1 == parts.size && !irSig then continue
      match ← fileTimes part with
      | some (mtimeNs, size, ctimeNs) =>
        if writtenSince importAt mtimeNs ctimeNs && tainted?.isNone then
          tainted? := some (toString m)
        files := files.push { module := toString m, path := part, mtimeNs, size, inPackages }
      -- a part the module does not have is watched for its arrival; the `.olean` itself was
      -- read, so without it the list is of files no longer there
      | none =>
        if k + 2 == parts.size then irSig := false
        if k != 0 then
          files := files.push { module := toString m, path := part, mtimeNs := 0, size := 0,
                                absent := true, inPackages }
        else if tainted?.isNone then tainted? := some (toString m)
    -- (after its files: Lake writes the record before it puts a file back)
    let record := path.withExtension "trace"
    let times? ← fileTimes record
    let (mtimeNs, size, ctimeNs) := times?.getD (0, 0, 0)
    if times?.isSome && writtenSince importAt mtimeNs ctimeNs && tainted?.isNone then
      tainted? := some (toString m)
    if !inPackages then
      files := files.push { module := toString m, path := record, mtimeNs, size,
                            absent := times?.isNone, inPackages }
  -- (another folder in the place of one that the import looked in: its files can be of any time)
  for (dir, before) in ← st.folders.get do
    if (← folderId dir) != before && tainted?.isNone then tainted? := some s!"(all of {dir})"
  loaded := { loaded with
    folders := folders.toArray.map fun (dir, ms) => ((dir : System.FilePath), ms) }
  return { importAt, files, tainted?, gap?, loaded }

/-- The files of the part `scope` of `base` (`InputFile.inPackages`) looked at again: the module of
the first that is not as it was listed (a file listed as absent that is there now, or a file whose
modification time or size differs, or that is gone), or `none`. -/
def changedIn (base : InputsBase) (scope : InputsScope) : IO (Option String) := do
  for f in base.files do
    let asked := match scope with
      | .all => true
      | .own => !f.inPackages
      | .packages => f.inPackages
    if !asked then continue
    let now ← fileStamp f.path
    -- (a file the import looked for and did not find counts as changed once it is there)
    if f.absent then
      if now.isSome then return some f.module
    else if now != some (f.mtimeNs, f.size) then return some f.module
  return none

/-- The answer of `base` about the part `scope` (`changedIn`): the module of a change, which the
list then keeps (`InputsBase.changed?`), so that a later question about either part answers it too;
or `none` when the part is as it was listed and no change was found before. -/
def InputsBase.check (base : InputsBase) (scope : InputsScope) :
    IO (InputsBase × Option String) := do
  if let some m := base.tainted? <|> base.changed? then return (base, some m)
  match ← changedIn base scope with
  | some m => return ({ base with changed? := some m }, some m)
  | none => return (base, none)

/-- The list of the inputs of the import that the engine has (`listInputs`). It is made one time for
each import, when the import is over (`startRun`), so the files are those that the import read,
and not files that took their place during the check. The result is `none` while the import runs. -/
def inputsOf (st : State) : IO (Option InputsBase) := do
  unless ← IO.hasFinished (← st.lastImport.get) do return none
  let some base ← st.inputsBase.get | return none
  return if base.importAt == (← st.importAt.get) then some base else none

/-- Makes the list of the inputs of the import of `d`, unless there is one: a run whose header is
that of the run before takes the import of that run (`startRun`). -/
def noteInputs (st : State) (d : DocState) : BaseIO Unit := do
  let importAt ← st.importAt.get
  if (← st.inputsBase.get).any (·.importAt == importAt) then return
  let base ← match ← (listInputs d st importAt).toBaseIO with
    | .ok base => pure { base with loaded := { base.loaded with stamp := base.stamp } }
    -- (a list made later can have other files than the import read)
    | .error e =>
      let gap? := some s!"the imported files could not be listed: {e}"
      pure { importAt, gap?, loaded := { importAt } }
  st.inputsBase.set (some base)

/-- The list of the inputs of the import of `d`, whose check is finished. A check can be over while
its import still makes the list (`startRun`), and the function waits for it. It makes no list of its
own, because a list made later can have other files than the import read. The result is `none` when
the engine has another document or another import by then. -/
def awaitInputs (st : State) (d : DocState) : IO (Option InputsBase) := do
  repeat
    let ended? ← waitTimeout (← st.lastImport.get) 100
    unless (← st.report.get).gen == d.gen do return none
    if ended?.isNone then continue
    if let some base ← inputsOf st then return some base
    -- (a header that did not read has no import, so nothing made a list)
    if d.snap.result?.isNone then
      let importAt ← st.importAt.get
      return some { importAt, gap? := some headerNotReadWhy, loaded := { importAt } }
    return none
  return none

/-- `Engine.inputs`: the build products that the current, finished check imported are still the
files on disk (`InputsState`). The list is made one time for each import, at its end (`listInputs`,
`startRun`), with the stamp of every file of both parts. Each call is one `stat` for each listed
file of the part `scope` (`changedIn`) and for each native library of the project that the process
loaded (`State.libs`, `loadedLibs`). A file that the import looked for and did not find is listed as
absent, and its arrival is a change. (This occurs for a part that a module does not have, and for a
header whose imports did not load.) A change of a listed file is `changed`, and it is kept with the
list (`InputsBase.check`): a later question about the other part alone answers `changed` too. A
library that changed after the load is `incomplete` (`libChangedWhy`): the process keeps the code
that it loaded, so a new check in it does not help. Else a list that is not complete is
`incomplete` with the reason (`InputsBase.gap?`), never `unchanged`. Thus `unchanged` says that the
part asked is as it was listed now, and that the other part was so when it was last looked at (by
the list or by a question). The count of `unchanged` is the number of listed files that are there.
The result is `untracked` during the elaboration, or without a document. A check can be over before
its list is made, and the function waits for the list (`awaitInputs`).

`changedImport?` names a module of which a file changed between the question to Lake and the end of
the import (`CadHost.Session.changedImport?`). It counts as a change of the list. -/
def inputs (st : State) (scope : InputsScope)
    (changedImport? : BaseIO (Option String) := pure none) : IO InputsState := do
  let some d ← st.doc.get | return .untracked
  let r ← st.report.get
  unless r.finished && r.gen == d.gen do return .untracked
  let some base ← awaitInputs st d | return .untracked
  let base := { base with tainted? := base.tainted? <|> (← changedImport?) }
  let (base, changed?) ← base.check scope
  -- (the list of another import that ended meanwhile stays)
  st.inputsBase.modify fun now? =>
    if now?.any (·.importAt != base.importAt) then now? else some base
  if let some m := changed? then return .changed m
  let loaded ← loadedLibs.get
  for p in st.libs do
    -- (a library that the process did not load, a plugin it cannot host, is no input)
    let some (_, before) := loaded.find? (·.1 == p) | continue
    if (← fileStamp p) != before then return .incomplete (libChangedWhy p)
  if let some why := base.gap? then return .incomplete why
  return .unchanged (base.files.filter (!·.absent)).size

/-- `Engine.loadedModules`: the modules of the list of the inputs (`InputsBase.loaded`). Nothing is
loaded when the header did not parse or an import failed, and the document has the error then. A
run that started since the check was over can still have to find out that it keeps the import, so
the function waits for it. When the run makes an import that takes longer, the answer is one of no
import (`importAt` 0). -/
def loadedModules (st : State) : IO LoadedModules := do
  discard <| waitTimeout (← st.lastImport.get) 1000
  return ((← inputsOf st).map (·.loaded)).getD { importAt := 0 }

/-- Cancels all elaboration of `d` that is not finished (in the background: `cancelRec` walks the
tree). The cancellation is cooperative. It stops the elaboration at its next `checkInterrupted`, but
it does not stop interpreted `#eval` code that never goes back to the elaborator. -/
def cancelDoc (d : DocState) : IO Unit := do
  let _ ← IO.asTask (prio := .dedicated) do
    for t in (toSnapshotTree d.snap).children do t.cancelRec

private builtin_initialize initDone : IO.Ref Bool ← IO.mkRef false

/-- One-time process setup: search path and initializer execution. -/
def initProcess : IO Unit := do
  if ← initDone.get then return
  -- the root first: when it is not found the next engine start asks again
  Lean.initSearchPath (← Ideil.Rt.sysroot)
  if ← initDone.modifyGet (fun b => (b, true)) then return
  unsafe Lean.enableInitializersExecution

/-- The arguments are these:

* `searchPath`: more `.olean` roots (those of a Lake project, from `Ideil.Project.searchPath`), put
  before `LEAN_PATH` and the sysroot. The search path is global to the process, so the last `create`
  wins.
* `dynlibs`: loaded one time (the precompiled modules of the project).
* `srcRoots`: the source directories of the project for go-to-definition
  (`Ideil.Engine.SrcPath.projectRoots`). `LEAN_SRC_PATH` and the `src/lean{/lake,}` of the sysroot
  are added around them.
* `options`: the options of the project from Lake (`elabOpts`), with the scope in which they and
  the search path hold (`SetupScope.addTo`).
* `confirm`: what Lake says now about an import of the document. The engine asks it before each
  import that leads to `CadView`, on a thread of its own, with the path as `openDoc` got it,
  because the project of a file is found from that path (`setupImports`). The default confirms
  nothing.
* `plugins`: its plugin libraries (`setupImports`).
* `rooted`: the plugins that an import gets only when its header imports one of their roots (the
  libraries that come with the app, `pluginsFor`).
* `importArts`: the build products that Lake names for modules that the search path does not surely
  lead to (its artifact cache, a second file in another build folder; `importArtsOf`).
* `lakeSources`: `srcRoots` are those of Lake's answer, so a module of the project whose source is
  in none of them has none (`listInputs`).
* `offered`: the folders of `searchPath` that have the libraries that come with the app.
* `permit`: the proof that workspace trust permits an engine for the folder whose files this engine
  elaborates (`Ideil.Rt.Permit.ask .engine`). An elaboration runs the code of the file in this
  process and loads the native code of the project into it. Thus, no embedded engine exists without
  the permit. -/
def create (permit : Ideil.Rt.Permit .engine) (goalTimeoutMs : Nat := 5000)
    (searchPath : Array System.FilePath := #[]) (dynlibs : Array System.FilePath := #[])
    (srcRoots : Array System.FilePath := #[]) (options : LeanOptions := {})
    (plugins : Array System.FilePath := #[]) (importArts : NameMap ImportArtifacts := {})
    (rooted : Array RootedPlugin := #[]) (lakeSources : Bool := false)
    (offered : Array System.FilePath := #[])
    (confirm : ImportRequest → IO ImportAnswer := ({} : ImportContext).confirm) :
    IO Engine := do
  initProcess
  unless searchPath.isEmpty do
    Lean.initSearchPath (← Ideil.Rt.sysroot) searchPath.toList
  let cad ← CadHost.create permit
  let pending ← IO.mkRef dynlibs
  let admit (imports : Array Name) (ps : Array System.FilePath) : IO Unit := do
    cad.admit importArts imports ps (← pending.swap #[])
  let importAt ← IO.mkRef 0
  let reached ← IO.mkRef #[]
  let folders ← IO.mkRef #[]
  -- what each import of the document at `path` gets
  let context (path : System.FilePath) : ImportContext := {
    options, plugins, dynlibs, rooted, importArts, admit, confirm, path
    onImport := fun call => do
      unless ← cad.allowed do throw (IO.userError "workspace permission expired")
      -- (the inputs of the current run stay those of its own import)
      unless call.beside do
        importAt.set (← nowNs)
        folders.set (← (← Lean.searchPathRef.get).toArray.mapM fun dir =>
          return (dir, ← folderId dir))
    expect := fun reads records => do
      cad.expect reads
      reached.set records }
  -- set by `shutdown`: a stopped engine never states a finished check
  let down ← IO.mkRef false
  let st : State := {
    processor := ← IO.mkRef (← mkProcessor `_root_ (context ""))
    importAt
    epoch := ← IO.mkRef 0
    inputsBase := ← IO.mkRef none
    reached
    doc := ← IO.mkRef none
    report := ← IO.mkRef {}
    genCounter := ← IO.mkRef 0
    lastRun := ← IO.mkRef (.pure ())
    lastImport := ← IO.mkRef (.pure ())
    lastError := ← IO.mkRef none
    goalTimeoutMs
    inflight := ← IO.mkRef {}
    nextReq := ← IO.mkRef 0
    srcRoots := ← Ideil.Engine.SrcPath.roots srcRoots
    sources? := if lakeSources then some srcRoots else none
    offered
    folders
    statusCache := ← IO.mkRef {}
    headerDiags := ← IO.mkRef ("", #[], #[])
    libs := dynlibs ++ plugins ++ rooted.map (·.path)
    importArts
  }
  let current : IO.Ref (Option (System.FilePath × Nat × String)) ← IO.mkRef none
  -- the generation of the current version's run when it took nothing from an earlier run of a
  -- command (an open, a restart, a refresh): `verify` judges such a run of its text as it is
  let freshGen : IO.Ref (Option Nat) ← IO.mkRef none
  -- the re-check in progress (its number) and its elaboration beside the current run, which a
  -- later re-check or a run that makes it void (`sideEra`) cancels
  let sideTicket : IO.Ref Nat ← IO.mkRef 0
  let sideDoc : IO.Ref (Option (Nat × DocState)) ← IO.mkRef none
  -- a re-check judges one text over one import, and this is the number of the present ones: a run
  -- raises it that starts every command afresh, or gives the document another text or another
  -- import. A re-check takes the number when it starts, and its diagnostics count only while it is
  -- the present one (they are compared when they are read, so it does not matter when a re-check
  -- of an earlier import writes them)
  let sideEra : IO.Ref Nat ← IO.mkRef 0
  -- the text of the re-check that started last
  let sideText : IO.Ref (Option String) ← IO.mkRef none
  -- the last fresh elaboration that a re-check finished: its number (`sideEra`), its path and
  -- text, and its diagnostics, which are the engine's diagnostics while the current version is that
  -- text
  let sideResult : IO.Ref (Option (Nat × System.FilePath × String × Array Diagnostic)) ←
    IO.mkRef none
  -- what the re-check that started last does now
  let checking : IO.Ref (Option Kernel.Verify.Stage) ← IO.mkRef none
  -- supersedes the re-check in progress (its verdict is then never an acceptance)
  let supersede : IO Unit := do
    sideTicket.modify (· + 1)
    if let some (_, d) ← sideDoc.swap none then cancelDoc d
    checking.set none
  -- the same, and nothing that a re-check found or still finds counts any more
  let voidSide : IO Unit := do
    sideEra.modify (· + 1)
    supersede
    sideResult.set none
  -- the runs start one after the other: the engine starts some itself (`resumeAfter`)
  let turn : Std.Mutex Unit ← Std.Mutex.new ()
  -- the re-checks in progress
  let verifying : IO.Ref Nat ← IO.mkRef 0
  -- the bytes from which the engine itself elaborated the present text again, one for each run
  let resumed : IO.Ref (Array Nat) ← IO.mkRef #[]
  -- the diagnostics that stay until a run that the engine started itself has ended, with the
  -- generation of that run: it is a run of the same text
  let staying : IO.Ref (Option (Nat × Array Diagnostic)) ← IO.mkRef none
  -- the diagnostics of the fresh elaboration of a re-check, when they count now
  let ofSide : BaseIO (Option (Array Diagnostic)) := do
    match ← sideResult.get, ← current.get with
    | some (era, p, t, ds), some (cp, _, ct) =>
      return if era == (← sideEra.get) && p == cp && t == ct.crlfToLf then some ds else none
    | _, _ => return none
  let present : BaseIO (Array Diagnostic) := do
    if let some ds ← ofSide then return ds
    let r ← st.report.get
    if let some (gen, ds) ← staying.get then
      if gen == r.gen && !r.done then return ds
    return r.diags
  let run (path : System.FilePath) (version : Nat) (text : String) (mode : RunMode) :
      IO Unit := do
    -- an update that hands again exactly the text of the fresh run before it (the supervised
    -- worker's replay: the open, then the version) takes its results from a run of that text
    let again ← match ← current.get, ← freshGen.get with
      | some (_, _, t), some g => pure (mode == .update && g == (← st.genCounter.get) && t == text)
      | _, _ => pure false
    -- a refresh of exactly the text whose current run is fresh redoes nothing
    let fresh ← match ← current.get, ← freshGen.get with
      | some (_, _, t), some g => pure (g == (← st.genCounter.get) && t == text)
      | _, _ => pure false
    let mode := if mode == .refresh && fresh then .update else mode
    -- where the text changed since the run before, when this run takes the import of that run
    let old? := (← current.get).map (·.2.2)
    unless mode matches .resume _ || (mode == .update && old? == some text) do resumed.set #[]
    let first? ← match mode, old? with
      | .start, _ | _, none => pure none
      | .resume start, _ => pure ((← st.doc.get).bind (cutFrom? ·.snap start) |>.map (·.2))
      | _, some old => changedFrom? path.toString old.crlfToLf text.crlfToLf
    -- a re-check goes on counting for the same text again, and for exactly its own text after an
    -- edit that did not change the header. For another text, or over another import, it decides
    -- nothing, and a run afresh is the truth of its text (against the imports it reads now).
    let counts := mode == .update &&
      (old? == some text || (first?.isSome && (← sideText.get) == some text.crlfToLf))
    unless counts do voidSide
    -- nobody waits any more for an import of a header that this run does not take
    if first?.isNone then st.epoch.modify (· + 1)
    match mode with
    | .start =>
      -- a fresh processor does not know the old snapshots: cancel them
      if let some d ← st.doc.get then cancelDoc d
      let mod ← moduleFromDocumentUri (← pathToUri path)
      st.processor.set (← mkProcessor mod (context path))
    | .refresh =>
      -- every command afresh: the old commands' elaboration is not needed
      if let some d ← st.doc.get then cancelDoc d
    | .update | .resume _ => pure ()
    current.set (some (path, version, text))
    startRun st path version text (cut := mode == .refresh) (cad? := some cad) (first? := first?)
      (from? := if let .resume start := mode then some start else none)
      (noteInputs := noteInputs st)
    -- (again: a re-check that started meanwhile has the new number, but it did not wait for this
    -- run, so it can have the document of the run before)
    unless counts do voidSide
    -- (`startRun` takes the run's generation before it returns)
    let gen ← st.genCounter.get
    -- (a run from a command on is as fresh as the run before it, whose text it has)
    freshGen.set <| match mode with
      | .update => if again then some gen else none
      | .resume _ => if fresh then some gen else none
      | .start | .refresh => some gen
  -- the CAD command `late` did not wait to the end, and its computation has ended: when the check
  -- of the text and each re-check have ended, the text is elaborated again from the highest such
  -- command. So its number comes by the way of every other one, from the elaboration of the present
  -- text over the present import. An edit, an import or a restart before that ends its lease, and
  -- then nothing is left to do. A command can have several computations that end one after the
  -- other, so the engine does it up to `CadHost.resumesMax` times for a command and a text: a
  -- computation that starts anew in each run ends there.
  let resumeAfter (late : CadHost.Late) : IO Unit := do
    let ready : BaseIO Bool := do
      let r ← st.report.get
      return r.finished && r.gen == (← st.genCounter.get) &&
        (← st.doc.get).any (·.gen == r.gen) && (← verifying.get) == 0
    repeat
      if (← down.get) || !(← late.holds) then return
      if ← ready then
        let over ← turn.atomically (m := IO) do
          if (← down.get) || !(← ready) then return false
          let some start ← cad.lateFrom? | return true
          let some (path, version, text) ← current.get | return true
          if (← resumed.get).count start ≥ CadHost.resumesMax then return true
          let ds ← present
          -- (what a re-check found of every command afresh is not mixed with an earlier run)
          let mode := if (← ofSide).isSome && (← freshGen.get) != some (← st.genCounter.get) then
            RunMode.refresh else .resume start
          let before ← resumed.get
          -- (before the run: nobody reads an empty list with the finished check of the run before)
          staying.set (some ((← st.genCounter.get) + 1, ds))
          run path version text mode
          resumed.set (before.push start)
          return true
        if over then return
      IO.sleep 50
  cad.hear fun late =>
    discard <| BaseIO.mapTask (t := late.ended) (prio := .dedicated) fun _ =>
      discard (resumeAfter late).toBaseIO
  -- a finished fresh elaboration of `text` (normalized) of the current document: the current run
  -- when it is one and has finished (no diagnostics returned), else a run beside it (`sideRun`)
  -- with its diagnostics; `ticket` none for one that no later re-check supersedes (the audit)
  let freshDoc (text : String) (ticket : Option Nat) :
      IO (Option (DocState × Option (Array Diagnostic))) := do
    -- (the newest version's own import first: a run beside it shares it, and makes none of the CAD
    -- library)
    let _ ← IO.wait (← st.lastRun.get)
    let some d ← st.doc.get | return none
    let r ← st.report.get
    if (← freshGen.get) == some d.gen && d.dmeta.text.source == text && r.done &&
        r.gen == d.gen && r.finished then
      return some (d, none)
    let side ← IO.asTask (prio := .dedicated) do
      let sd ← sideRun d text
      if let some t := ticket then
        if (← sideTicket.get) == t then sideDoc.set (some (t, sd)) else cancelDoc sd
      -- (every task of the run finished, a cancelled one too)
      let ds ← docDiagnostics st sd
      return (sd, ds)
    let (sd, ds) ← IO.ofExcept (← IO.wait side)
    if let some t := ticket then
      sideDoc.modify fun x => if x.any (·.1 == t) then none else x
    return some (sd, some ds)
  return {
    openDoc := fun path text => turn.atomically (m := IO) (run path 0 text .start)
    update := fun version text => turn.atomically (m := IO) do
      let some (path, _, _) ← current.get
        | throw <| .userError "Engine.update before openDoc"
      run path version text .update
    refresh := fun version text => turn.atomically (m := IO) do
      let some (path, _, _) ← current.get
        | throw <| .userError "Engine.refresh before openDoc"
      run path version text .refresh
    status := do
      -- (read before and after `finished`: a check is stated only with its own import)
      let importAt ← st.importAt.get
      let r ← st.report.get
      let lastError ← st.lastError.get
      -- finished: the reporter of the current document's generation said so, and nothing failed
      let finished ← match ← st.doc.get, ← current.get with
        | some d, some (_, version, _) =>
          pure (if r.finished && r.gen == d.gen && lastError.isNone && !(← down.get) then
            some version else none)
        | _, _ => pure none
      let finished := if (← st.importAt.get) == importAt then finished else none
      return { busy := !r.done, progressLine := r.progressLine, lastError, label := "embedded",
               finished, imported? := finished.map fun _ => importAt,
               computing := ← cad.computing, checking? := ← checking.get }
    inputs := fun scope => inputs st scope cad.changedImport?
    loadedLibs := return (← Ideil.Engine.Embedded.loadedLibs.get).map (·.1)
    loadedModules := some <$> loadedModules st
    -- the current run's, or the fresh elaboration's of exactly the current text when a re-check
    -- finished one; and why the CAD library measured nothing, when a file changed during the import
    diagnostics := do
      if (← down.get) || !(← cad.allowed) then return #[]
      let ds ← present
      let changed := (← cad.foundChange?).toArray.map fun m =>
        { range := { start := ⟨0, 0⟩, stop := ⟨0, 0⟩ }, severity := .error,
          message := s!"{cadRefused}: the compiled file of {m} changed meanwhile" }
      return sortDiagnostics (ds ++ changed)
    goalsAt := goalsAt st
    waitIdle := waitIdle st
    restart := turn.atomically (m := IO) do
      st.lastError.set none
      if let some (path, version, text) ← current.get then
        run path version text .start
    shutdown := turn.atomically (m := IO) do
      down.set true
      st.epoch.modify (· + 1)
      cad.close
      supersede
      if let some d ← st.doc.get then cancelDoc d
      st.genCounter.modify (· + 1)
      st.report.modify fun r => { r with gen := r.gen + 1000000, done := true }
    elabResult := elabResult st
    hoverAt := hoverAt st
    goalsStructuredAt := fun pos width spans => goalsStructuredAt st pos width spans
    definitionAt := definitionAt st
    referencesAt := referencesAt st
    renameAt := renameAt st
    symbols := symbols st
    semanticTokens := semanticTokens st
    completionsAt := fun pos maxItems resolveTop => completionsAt st pos maxItems resolveTop
    declStatus := declStatus st
    auditDecls := fun text? => do
      match text? with
      | none => auditDecls st
      | some text =>
        let some (d, ds?) ← freshDoc text.crlfToLf none | return none
        let ds ← match ds? with
          | some ds => pure ds
          | none => docDiagnostics st d
        let errors := (ds.filter (·.severity == .error)).size
        return (← auditOf st d).map (·, errors)
    -- the re-check of the saved text: a fresh elaboration of exactly it, judged
    verify := fun text checker timeoutMs => do
      verifying.modify (· + 1)
      try
        let text := text.crlfToLf
        let era ← sideEra.get
        supersede
        let ticket ← sideTicket.get
        checking.set none
        -- (before the wait of `freshDoc` for the import, in which the text can change)
        sideText.set (some text)
        let some (d, ds?) ← freshDoc text (some ticket) | return none
        let superseded : Checked :=
          { outcome := .error, checker, reason := supersededReason }
        if (← sideTicket.get) != ticket then return some superseded
        if let some ds := ds? then
          -- (a run beside the current one makes no import of the CAD library (`setupImports`), so
          -- it says nothing of `text`, also when the document gets that text again)
          if ds.any (·.message.startsWith supersededReason) then return some superseded
          sideResult.set (some (era, d.path, text, ds))
        -- (one that is superseded says nothing more, and its export and its checker stop)
        let over : IO Bool := return (← sideTicket.get) != ticket
        let watch : Kernel.Verify.Watch :=
          { say := fun s => do unless ← over do checking.set (some s), over }
        let v ← judgeDoc st d checker timeoutMs watch
        if ← over then return some superseded
        return some v
      finally
        if (← verifying.modifyGet fun n => (n - 1, n - 1)) == 0 then checking.set none
    hoverGoalTerm := fun pos g part line col width => hoverGoalTerm st pos g part line col width
    codeActionsAt := codeActionsAt st
    evalScratch := evalScratch st
  }

end Ideil.Engine.Embedded
