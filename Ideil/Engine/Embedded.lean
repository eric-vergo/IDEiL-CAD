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

## Implementation notes

The imports come directly from the header (`setupImports`), without `lake setup-file`. The editor
resolves the search path of the project itself before it creates the engine. The search path is
global to the process, so the last `create` wins.

The process never frees imported environments. Thus, each change of the header keeps its memory. The
editor counts imports (`importCount`) and changes engines past a limit. The supervised engine does
not have this problem, because it replaces its worker.

## References

* `docs/design/engine-worker.md`: imports from the header only.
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
-- initialize the environment, extensions or any native code of the project.
private def moduleImports (file : System.FilePath) : IO (Array Name) := do
  let (data, region) ← readModuleData file
  let result := copyImports data
  unsafe region.free
  return result

/-- A project engine may have started on another file's options or a provisional path.
The editor retries a withheld import after the file's own lookup succeeds. -/
def cadSetupNeeded := "CadView needs this file's confirmed Lake settings"

-- Resolve wrapper imports from the same compiled artifacts that Lean will open.
-- The toolchain's own files cannot import a bundled library. A similarly named
-- project file can, so skip by physical location only.
private def pluginImports (arts : NameMap ImportArtifacts) (imports : Array Name)
    (covered? : Option (NameMap System.FilePath)) : IO (Array Name × Option Name) := do
  if covered?.isNone && imports.any (·.getRoot == `CadView) then return (imports, none)
  let lib ← realPath? ((← Ideil.Rt.sysroot) / "lib" / "lean")
  let mut seen : NameSet := imports.foldl (·.insert ·) {}
  let mut todo := imports
  let mut index := 0
  let mut roots := imports
  let mut gap : Option Name := none
  while index < todo.size do
    let mod := todo[index]!
    index := index + 1
    if mod.isAnonymous then continue
    if mod.getRoot == `CadView then continue
    if mod.getRoot == `LeanKernel then
      roots := roots.push mod
      continue
    let path ← match arts.find? mod with
      | some files => pure files.olean?
      | none => pure (← (findOLean mod).toBaseIO).toOption
    let some path := path | do
      gap := gap <|> some mod
      continue
    let some file ← realPath? path | do
      gap := gap <|> some mod
      continue
    let system := lib.any (fun d => Ideil.Core.Path.within d.toString file.toString)
    if let some covered := covered? then
      if let some expected := covered.find? mod then
        if expected != path && (← realPath? expected) != some file then gap := gap <|> some mod
      else if !system then gap := gap <|> some mod
    if system then continue
    let read : IO (Option (Array Name)) := do
      let st ← Ideil.Rt.IO.stat file
      if st.kind != .file || st.size > 512 * 1024 * 1024 then return none
      return some (← moduleImports file)
    let .ok (some deps) ← read.toBaseIO | do
      gap := gap <|> some mod
      continue
    for dep in deps do
      if dep.getRoot == `CadView then
        if covered?.isNone then return (roots.push dep, none)
        unless roots.contains dep do roots := roots.push dep
        continue
      unless seen.contains dep do
        seen := seen.insert dep
        todo := todo.push dep
  return (roots, gap)

-- Why a setup that belongs to `doc` does not let the open document import CadView. `serves` tells
-- if it is the setup of the open document now. A loose file has no Lake answer that could list its
-- imports.
private def cadImportProblem? (doc : SetupDoc) (gap : Option Name) (serves : SetupDoc → IO Bool) :
    IO (Option String) := do
  unless doc != .unconfirmed && (← serves doc) do return some cadSetupNeeded
  if doc == .loose then return none
  return gap.map fun name =>
    s!"CadView cannot verify untracked import {name}. Check its declaration in Lake and rebuild."

/-- The header callback. It imports directly from the header, without `lake setup-file`. It counts
the import in `importCount` and runs `onImport` (the engine records when the import started:
`inputs`). `plugins` are the plugin libraries of the project (the `plugins` of Lake), and
`rooted` the plugins of the roots imported directly or through a compiled wrapper (`pluginsFor`).
The import loads them as the language server does when this process can host them, each one time
(`Ideil.Engine.Embedded.Plugins`).

An import of `CadView` needs the document's own Lake settings. The options tell which document the
setup of the engine belongs to (`SetupDoc.of?`), and `serves` tells if that is the document that
is open now. It is asked at each import, so settings that changed meanwhile are refused too
(`cadSetupNeeded`). -/
def setupImports (mod : Name) (opts : Options) (plugins : Array System.FilePath)
    (rooted : Array RootedPlugin) (importArts : NameMap ImportArtifacts) (onImport : IO Unit)
    (admit : Array Name → Array System.FilePath → IO Unit)
    (serves : SetupDoc → IO Bool) (covered : NameMap System.FilePath)
    (stx : Elab.HeaderSyntax) :
    ProcessingT IO (Except Lean.Language.Lean.HeaderProcessedSnapshot
      Lean.Language.Lean.SetupImportsResult) := do
  -- `importModules` (via `withImporting`) resets the initializer flag when it
  -- finishes, so a second import in this process (header change, restart)
  -- needs it set again, as `Lean.Elab.runFrontend` sets it.
  importCount.modify (· + 1)
  onImport
  let doc? := SetupDoc.of? opts
  let (imports, gap) ← pluginImports importArts (stx.imports.map (·.module))
    (if doc?.all (· == .loose) then none else some covered)
  -- Project metadata travels with the worker's options. Consume it before any
  -- project initializer, or a local set_option could undo the refusal.
  if let some doc := doc? then
    if imports.any (·.getRoot == `CadView) then
      if let some why ← cadImportProblem? doc gap serves then
        return .error { diagnostics := ← Language.diagnosticsOfHeaderError why,
                        result? := none, metaSnap := default }
  let opts := opts.erase SetupDoc.key
  let plugins := pluginsFor plugins rooted imports
  if let some why ← pluginClash? plugins then
    return .error { diagnostics := ← Language.diagnosticsOfHeaderError why, result? := none,
                    metaSnap := default }
  admit imports plugins
  unsafe Lean.enableInitializersExecution
  let plugins ← takePlugins plugins
  return .ok {
    mainModuleName := mod
    isModule := stx.isModule
    imports := stx.imports
    opts
    plugins := plugins.map Lean.Plugin.ofFilePath
    importArts
  }

/-- A new incremental processor for the main module `mod`, with the options, plugins and build
products in Lake's artifact cache of the project (`create`). `onImport` runs when each import
starts, and `serves` tells if the setup of the engine is that of the document (`setupImports`). -/
def mkProcessor (mod : Name) (project : LeanOptions := {})
    (plugins : Array System.FilePath := #[]) (importArts : NameMap ImportArtifacts := {})
    (onImport : IO Unit := pure ()) (rooted : Array RootedPlugin := #[])
    (admit : Array Name → Array System.FilePath → IO Unit := fun _ _ => pure ())
    (serves : SetupDoc → IO Bool := fun _ => pure false)
    (covered : NameMap System.FilePath := {}) : IO Proc := do
  let opts ← elabOpts project
  let setup := setupImports mod opts plugins rooted importArts onImport admit serves covered
  return { process := Language.Lean.process setup
           old := ← IO.mkRef none }

/-- One run of processor `p` on `ictx` from the snapshot of its last run, as
`Language.mkIncrementalProcessor` runs it. With `cut`, that snapshot is first cut back to its header
(`Language.Lean.truncateToHeader`): the run takes the header's import when the header is unchanged
and elaborates every command afresh. -/
def Proc.run (p : Proc) (ictx : Parser.InputContext) (cut : Bool := false) :
    BaseIO Lean.InitialSnapshot := do
  let old ← p.old.get
  let old := if cut then old.map Language.Lean.truncateToHeader else old
  let snap ← p.process old { ictx with }
  p.old.set (some snap)
  return snap

/-- The build products of `SetupResult.importArts` as the import takes them: for each module, Lake's
two groups of files (`[[olean, olean.server?, olean.private?], [ir.sig, ir?]]`). -/
def importArtsOf (xs : Array (String × Array (Array System.FilePath))) :
    NameMap ImportArtifacts :=
  xs.foldl (init := {}) fun m (mod, groups) => m.insert mod.toName (.ofArrays groups)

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
  deriving DecidableEq

/-- Starts the elaboration of `text` as `version` of `path`. The function makes a new generation and
cancels the requests that are in progress. Then, after the previous run returned, it starts the
processor and a reporter task. With `cut`, every command is elaborated afresh (`Proc.run`). It
returns at once. `st.report.done` is set when the reporter finished.

The run takes the processor when it is queued. An open or a restart queued after it replaces the
processor, and a run of theirs must not start from this run's snapshots (nor this run from theirs):
a run reading the processor when it starts, behind an import, took the snapshots of the run queued
before it into the new processor. -/
def startRun (st : State) (path : System.FilePath) (version : Nat) (text : String)
    (cut : Bool := false) (cad? : Option CadHost.Session := none) : IO Unit := do
  let gen ← st.genCounter.modifyGet fun g => (g + 1, g + 1)
  st.report.set { gen, done := false }
  -- superseded requests end with `requestCancelled` instead of burning CPU
  cancelInflight st
  let text := text.crlfToLf
  let uri ← pathToUri path
  let mod ← moduleFromDocumentUri uri
  let dm : DocumentMeta := {
    uri, mod, version, text := text.toFileMap, dependencyBuildMode := .never }
  if let some cad := cad? then cad.beginRun dm.mkInputContext.fileName dm.text.source
  let prev ← st.lastRun.get
  let prevImport ← st.lastImport.get
  let proc ← st.processor.get
  -- Run the processor after the previous invocation returned (it is cheap:
  -- it only fast-forwards over reusable snapshots and spawns tasks) and after the previous
  -- run's import ended: a tab switch during an import must not start a second one.
  let run ← IO.mapTask (t := prev) (prio := .dedicated) fun _ => do
    let _ ← IO.wait prevImport
    try
      let snap ← proc.run dm.mkInputContext cut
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
      return snap.result?.map (·.processedSnap.task.map fun _ => ())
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
    cmds := cmds.push { line, env := cur.elabSnap.resultSnap.get.cmdState.env }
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
(the imported environment is immutable); another header imports again. The current run is not
touched: it goes on serving goals, diagnostics and the gutter. -/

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
  let snap ← d.proc.process (some old) { dm.mkInputContext with }
  return { d with dmeta := dm, snap, gen := 0 }

/-- The reason in the re-check's verdict (an error, never an acceptance) for a re-check that a later
one, or a version of another text, superseded: its elaboration was cancelled or describes a text
that is no longer the one to check. -/
def supersededReason : String :=
  "superseded by a later save or edit; the re-check of the newer text decides"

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
def judgeDoc (st : State) (d : DocState) (checker : Kernel.Verify.Checker) (timeoutMs : Nat) :
    IO Checked := do
  let some r ← elabResultOfDoc d
    | return { outcome := .error, checker, reason := "the elaboration of the saved text failed" }
  let v ← Ideil.Kernel.Verify.check checker r.finalEnv timeoutMs
  -- what the export left out of this same version (no acceptance without knowing it)
  let localState := { st with statusCache := ← IO.mkRef {} }
  let (decls, coveredThroughLine, complete) ← declsOfDoc localState d
  let missing : Checked :=
    { outcome := .error, checker, reason := "the scope of the re-check is not known" }
  unless complete do return missing
  let some (judgedDecls, unjudged, conflicts) ← scopeOf localState d | return missing
  let statuses := { decls, coveredThroughLine, complete, version := d.dmeta.version : DeclStatuses }
  let mut part? := none
  if v.canCheckPart && v.ms < timeoutMs then
    let roots := independentRoots r.finalEnv statuses conflicts
    unless roots.isEmpty do
      let part ← Kernel.Verify.checkRoots checker r.finalEnv roots (timeoutMs - v.ms)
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

/-- The library of the toolchain as `inToolchainLib` compares a file with it: the folder as the
search path spells it, and its real path (its symbolic links and `..` components resolved). -/
structure ToolchainLib where
  /-- The folder as the search path spells it (`<sysroot>/lib/lean`). -/
  spelled : String
  /-- Its real path, or `none` when it cannot be resolved. -/
  real? : Option String

/-- The library of the toolchain at `sysLib` (`<sysroot>/lib/lean`), with its real path resolved
one time. -/
def ToolchainLib.of (sysLib : String) : IO ToolchainLib := do
  return { spelled := sysLib, real? := (← realPath? sysLib).map (·.toString) }

/-- True if the file `p` is in the library of the toolchain `lib` or below it. Both tests must
pass, each by whole path components (`<sysroot>/lib/lean-x/F` is not in `<sysroot>/lib/lean`):

* `p` as it is spelled is under the folder as the search path spells it. Only such a path is
  examined further, so the files of a project cost no system call here;
* the real path of `p`, with its symbolic links and `..` components resolved, is under the real
  path of the folder. So a spelling such as `<sysroot>/lib/lean/../../../x/M.olean`, or a link in
  the folder to a folder outside it, does not make a file the toolchain's.

The answer is `false` when a real path cannot be resolved (a file that is not there, a folder that
cannot be read): such a file is listed and looked at again, never left out. -/
def inToolchainLib (lib : ToolchainLib) (p : System.FilePath) : IO Bool := do
  if !Ideil.Core.Path.within lib.spelled p.toString then return false
  let some real := lib.real? | return false
  let some rp ← realPath? p | return false
  return Ideil.Core.Path.within real rp.toString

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
* the files that the messages of the header name as not there (`missingObjects`).

Each absent file counts as changed when it comes into existence. Thus, the next question about the
inputs finds a build that finishes after the failed import. -/
def listLookedFor (d : DocState) (msgs : List String) (lib : ToolchainLib) (importAt : Nat) :
    IO InputsBase := do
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
      match ← fileStamp path with
      | some (mtimeNs, size) =>
        if mtimeNs ≥ importAt && tainted?.isNone then tainted? := some (toString m)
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
import read either version. A header whose imports did not load lists what it looked for
(`listLookedFor`).

A module of `arts` (Lake's artifact cache, `State.importArts`) was imported from the files that
Lake names, so those are listed, each present (a file of the cache is named by its content, so it
is not rewritten). Beside them is Lake's record of its build, `M.trace`, as the search path finds
it: Lake writes it again with every build of the module, which names other files in the cache. Its
change is a change of the inputs, so a new build is found although the files that were read stay
as they were.

Each file is marked with its part (`InputFile.inPackages`, `inPackagesOf`): the files under the
`.lake/packages` folder of the workspace, and the files of the cache of a module whose record is
there, are of the part `packages`; every other file is of the part `own`.

The list says why it is not complete (`InputsBase.gap?`) when the header was not read, when the
search path does not lead to the build product of a module that the import read, or, for a module
of the cache, to the record of its build (`noTraceWhy`). -/
def listInputs (d : DocState) (importAt : Nat) (arts : NameMap ImportArtifacts := {}) :
    IO InputsBase := do
  let some parsed := d.snap.result? | return { importAt, gap? := some headerNotReadWhy }
  let lib ← ToolchainLib.of ((← Ideil.Rt.sysroot) / "lib" / "lean").toString
  let processed := parsed.processedSnap.get
  let some hps := processed.result? | do
    let msgs ← processed.diagnostics.msgLog.toList.mapM (·.data.toString)
    listLookedFor d msgs lib importAt
  let mut files : Array InputFile := #[]
  let mut tainted? : Option String := none
  let mut gap? : Option String := none
  let header := hps.cmdState.env.header
  let sp ← Lean.searchPathRef.get
  let inPkgs ← packagesTest d.path
  for h : i in [0:header.moduleNames.size] do
    let m := header.moduleNames[i]
    -- a module of Lake's artifact cache: the files the import read, and the record of the build
    if let some a := arts.find? m then
      let record? ← sp.findModuleWithExt "trace" m
      if record?.isNone && gap?.isNone then gap? := some (noTraceWhy m)
      -- (the files of the cache are of the part of the module's record)
      let inPackages := record?.any inPkgs
      for part in a.toArrays.flatten ++ record?.toArray do
        match ← fileStamp part with
        | some (mtimeNs, size) =>
          if mtimeNs ≥ importAt && tainted?.isNone then tainted? := some (toString m)
          files := files.push { module := toString m, path := part, mtimeNs, size, inPackages }
        -- (a file the import read that is gone)
        | none => if tainted?.isNone then tainted? := some (toString m)
      continue
    let path? ← try some <$> Lean.findOLean m catch _ => pure none
    let some path := path? | do
      if gap?.isNone then gap? := some (notFoundWhy m)
      continue
    if ← inToolchainLib lib path then continue
    -- (the `.olean` the import read records whether the module is a `module` file)
    let parts := importParts path ((header.moduleData[i]?.map (·.isModule)).getD true)
    let inPackages := inPkgs path
    let mut irSig := true
    for h : k in [0:parts.size] do
      let part := parts[k]
      -- (`.ir` is read only when `.ir.sig` is there, whose arrival is watched)
      if k + 1 == parts.size && !irSig then continue
      match ← fileStamp part with
      | some (mtimeNs, size) =>
        if mtimeNs ≥ importAt && tainted?.isNone then tainted? := some (toString m)
        files := files.push { module := toString m, path := part, mtimeNs, size, inPackages }
      -- a part the module does not have is watched for its arrival; the `.olean` itself was
      -- read, so without it the list is of files no longer there
      | none =>
        if k + 2 == parts.size then irSig := false
        if k != 0 then
          files := files.push { module := toString m, path := part, mtimeNs := 0, size := 0,
                                absent := true, inPackages }
        else if tainted?.isNone then tainted? := some (toString m)
  return { importAt, files, tainted?, gap? }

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

/-- `Engine.inputs`: the build products that the current, finished check imported are still the
files on disk (`InputsState`). The function makes the list one time for each import (`listInputs`),
which reads the stamp of every file of both parts. Each later call is one `stat` for each listed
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
The result is `untracked` during the elaboration, or without a document. -/
def inputs (st : State) (scope : InputsScope) : IO InputsState := do
  let some d ← st.doc.get | return .untracked
  let r ← st.report.get
  unless r.finished && r.gen == d.gen do return .untracked
  let importAt ← st.importAt.get
  let base ← match ← st.inputsBase.get with
    | some b => if b.importAt == importAt then pure b else listInputs d importAt st.importArts
    | none => listInputs d importAt st.importArts
  let (base, changed?) ← base.check scope
  st.inputsBase.set (some base)
  if let some m := changed? then return .changed m
  let loaded ← loadedLibs.get
  for p in st.libs do
    -- (a library that the process did not load, a plugin it cannot host, is no input)
    let some (_, before) := loaded.find? (·.1 == p) | continue
    if (← fileStamp p) != before then return .incomplete (libChangedWhy p)
  if let some why := base.gap? then return .incomplete why
  return .unchanged (base.files.filter (!·.absent)).size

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
* `options`: the options of the project from Lake (`elabOpts`), with the document that they and the
  search path belong to (`SetupDoc.addTo`).
* `serves`: tells if the setup of that document is the setup of the one that was opened at a path,
  now. The engine asks it at each import of `CadView`, with the path as `openDoc` got it, because
  the project of a file is found from that path. The default confirms nothing.
* `plugins`: its plugin libraries (`setupImports`).
* `rooted`: the plugins that an import gets only when its header imports one of their roots (the
  libraries that come with the app, `pluginsFor`).
* `importArts`: the build products that Lake names for modules outside the search path (its
  artifact cache, `importArtsOf`). An empty first group in a project records a module
  which Lean should find on its ordinary search path at the path in the second group.
* `permit`: the proof that workspace trust permits an engine for the folder whose files this engine
  elaborates (`Ideil.Rt.Permit.ask .engine`). An elaboration runs the code of the file in this
  process and loads the native code of the project into it. Thus, no embedded engine exists without
  the permit. -/
def create (permit : Ideil.Rt.Permit .engine) (goalTimeoutMs : Nat := 5000)
    (searchPath : Array System.FilePath := #[]) (dynlibs : Array System.FilePath := #[])
    (srcRoots : Array System.FilePath := #[]) (options : LeanOptions := {})
    (plugins : Array System.FilePath := #[]) (importArts : NameMap ImportArtifacts := {})
    (rooted : Array RootedPlugin := #[])
    (serves : SetupDoc → System.FilePath → IO Bool := fun _ _ => pure false) :
    IO Engine := do
  initProcess
  unless searchPath.isEmpty do
    Lean.initSearchPath (← Ideil.Rt.sysroot) searchPath.toList
  let cad ← CadHost.create permit
  -- An entry without an artifact override records Lake's expected path.
  -- Compare it with the effective resolution without changing Lean's lookup.
  let covered := importArts.foldl (init := ({} : NameMap System.FilePath)) fun s m a =>
    match a.olean? <|> a.toArrays[1]?.bind (·[0]?) with
    | some p => s.insert m p
    | none => s
  let importArts := if options.values.contains SetupDoc.key then
      importArts.filter fun _ a => a.olean?.isSome
    else importArts
  let pending ← IO.mkRef dynlibs
  let admit (imports : Array Name) (ps : Array System.FilePath) : IO Unit := do
    cad.admit importArts imports ps (← pending.swap #[])
  let importAt ← IO.mkRef 0
  let noteImport : IO Unit := do
    unless ← cad.allowed do throw (IO.userError "workspace permission expired")
    importAt.set (← nowNs)
  -- set by `shutdown`: a stopped engine never states a finished check
  let down ← IO.mkRef false
  let st : State := {
    processor := ← IO.mkRef
      (← mkProcessor `_root_ options plugins importArts noteImport rooted admit
        (covered := covered))
    importAt
    inputsBase := ← IO.mkRef none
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
  -- later re-check or a version of another text cancels
  let sideTicket : IO.Ref Nat ← IO.mkRef 0
  let sideDoc : IO.Ref (Option (Nat × String × DocState)) ← IO.mkRef none
  -- the path and text of the last fresh elaboration that a re-check finished, with its
  -- diagnostics: they are the engine's diagnostics while the current version is that text
  let sideResult : IO.Ref (Option (System.FilePath × String × Array Diagnostic)) ← IO.mkRef none
  -- supersedes the re-check in progress (its verdict is then never an acceptance)
  let supersede : IO Unit := do
    sideTicket.modify (· + 1)
    if let some (_, _, d) ← sideDoc.swap none then cancelDoc d
  let run (path : System.FilePath) (version : Nat) (text : String) (mode : RunMode) :
      IO Unit := do
    -- an update that hands again exactly the text of the fresh run before it (the supervised
    -- worker's replay: the open, then the version) takes its results from a run of that text
    let again ← match ← current.get, ← freshGen.get with
      | some (_, _, t), some g => pure (mode == .update && g == (← st.genCounter.get) && t == text)
      | _, _ => pure false
    -- a re-check of another text in progress no longer decides anything
    if let some (_, t, _) ← sideDoc.get then
      if t != text.crlfToLf then supersede
    -- a refresh of exactly the text whose current run is fresh redoes nothing
    let fresh ← match ← current.get, ← freshGen.get with
      | some (_, _, t), some g => pure (g == (← st.genCounter.get) && t == text)
      | _, _ => pure false
    let mode := if mode == .refresh && fresh then .update else mode
    -- a run afresh is the truth of its text (against the imports it reads now)
    if mode != .update then sideResult.set none
    else if let some (p, t, _) ← sideResult.get then
      if p != path || t != text.crlfToLf then sideResult.set none
    match mode with
    | .start =>
      -- a fresh processor does not know the old snapshots: cancel them
      if let some d ← st.doc.get then cancelDoc d
      let mod ← moduleFromDocumentUri (← pathToUri path)
      st.processor.set
        (← mkProcessor mod options plugins importArts noteImport rooted admit (serves · path)
          covered)
    | .refresh =>
      -- every command afresh: the old commands' elaboration is not needed
      if let some d ← st.doc.get then cancelDoc d
    | .update => pure ()
    current.set (some (path, version, text))
    startRun st path version text (cut := mode == .refresh) (cad? := some cad)
    -- (`startRun` takes the run's generation before it returns)
    let gen ← st.genCounter.get
    freshGen.set (if mode != .update || again then some gen else none)
  -- a finished fresh elaboration of `text` (normalized) of the current document: the current run
  -- when it is one and has finished (no diagnostics returned), else a run beside it (`sideRun`)
  -- with its diagnostics; `ticket` none for one that no later re-check supersedes (the audit)
  let freshDoc (text : String) (ticket : Option Nat) :
      IO (Option (DocState × Option (Array Diagnostic))) := do
    let some d ← st.doc.get | return none
    let r ← st.report.get
    if (← freshGen.get) == some d.gen && d.dmeta.text.source == text && r.done &&
        r.gen == d.gen && r.finished then
      return some (d, none)
    let side ← IO.asTask (prio := .dedicated) do
      let sd ← sideRun d text
      if let some t := ticket then
        if (← sideTicket.get) == t then sideDoc.set (some (t, text, sd)) else cancelDoc sd
      -- (every task of the run finished, a cancelled one too)
      let ds ← docDiagnostics st sd
      return (sd, ds)
    let (sd, ds) ← IO.ofExcept (← IO.wait side)
    if let some t := ticket then
      sideDoc.modify fun x => if x.any (·.1 == t) then none else x
    return some (sd, some ds)
  return {
    openDoc := fun path text => run path 0 text .start
    update := fun version text => do
      let some (path, _, _) ← current.get
        | throw <| .userError "Engine.update before openDoc"
      run path version text .update
    refresh := fun version text => do
      let some (path, _, _) ← current.get
        | throw <| .userError "Engine.refresh before openDoc"
      run path version text .refresh
    status := do
      let r ← st.report.get
      let lastError ← st.lastError.get
      -- finished: the reporter of the current document's generation said so, and nothing failed
      let finished ← match ← st.doc.get, ← current.get with
        | some d, some (_, version, _) =>
          pure (if r.finished && r.gen == d.gen && lastError.isNone && !(← down.get) then
            some version else none)
        | _, _ => pure none
      return { busy := !r.done, progressLine := r.progressLine, lastError, label := "embedded",
               finished }
    inputs := inputs st
    loadedLibs := return (← Ideil.Engine.Embedded.loadedLibs.get).map (·.1)
    -- the current run's, or the fresh elaboration's of exactly the current text when a re-check
    -- finished one
    diagnostics := do
      if (← down.get) || !(← cad.allowed) then return #[]
      match ← sideResult.get, ← current.get with
      | some (p, t, ds), some (cp, _, ct) =>
        if p == cp && t == ct.crlfToLf then return ds
        return sortDiagnostics (← st.report.get).diags
      | _, _ => return sortDiagnostics (← st.report.get).diags
    goalsAt := goalsAt st
    waitIdle := waitIdle st
    restart := do
      st.lastError.set none
      if let some (path, version, text) ← current.get then
        run path version text .start
    shutdown := do
      down.set true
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
      let text := text.crlfToLf
      supersede
      let ticket ← sideTicket.get
      let some (d, ds?) ← freshDoc text (some ticket) | return none
      let superseded : Checked :=
        { outcome := .error, checker, reason := supersededReason }
      if (← sideTicket.get) != ticket then return some superseded
      if let some ds := ds? then sideResult.set (some (d.path, text, ds))
      let v ← judgeDoc st d checker timeoutMs
      if (← sideTicket.get) != ticket then return some superseded
      return some v
    hoverGoalTerm := fun pos g part line col width => hoverGoalTerm st pos g part line col width
    codeActionsAt := codeActionsAt st
    evalScratch := evalScratch st
  }

end Ideil.Engine.Embedded
