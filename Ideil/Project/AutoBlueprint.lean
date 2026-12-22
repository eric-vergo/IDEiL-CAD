/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Project.AutoBlueprintCore
import Ideil.Project.AutoBlueprintCache
import Ideil.Project.Ilean
import Ideil.Project.ImportKeys
import Ideil.Project.Trust
import Ideil.Engine.Supervised
import Ideil.Engine.Worker
import Ideil.Engine.SharedRuntime
import Ideil.Project.Setup
import Ideil.Project.JsonCap
import Ideil.Project.ComparatorLayout
import Ideil.Project.BlueprintCache

/-!
# Auto-blueprint: a project's declarations and their dependencies, from its build

The data of a generated blueprint for any built Lake project. The project does not have to contain a
blueprint, and this module writes nothing into it. For each module, the data has these parts:

* its declarations (`AutoBlueprintCore.Node`: kind, range, signature, docstring, status, axioms,
  the declarations that it uses and the external constants);
* the uses of those declarations that the `.ilean` file of the module records.

`run` gives this answer for a project root:

1. **Trust.** To read the modules, Lean imports them, and this runs the `initialize` code of the
   project. Thus nothing occurs unless the workspace can run its code (`Trust.forWorkspace`
   permits `Effect.blueprint`). In restricted mode, `run` answers `Summary.refused` and starts
   nothing.
2. **The modules** (`plan`) are the built modules of the root package and of its path packages
   (`lake-manifest.json` entries of type `path`). These rules apply:
   * A module that imports Verso (`Verso*`), directly or through another such module, is a
     document, not code. It is not included.
   * Two modules that declare the same name cannot be imported together. Of the two, the later
     one is skipped, together with the modules that import it.
   * There is one exception. A Comparator challenge of the project is always the one that is
     skipped (`ComparatorLayout.challenges`, the module `Comparator.<Name>.Challenge` of each
     folder `Comparator/<Name>/`). Its proofs are `sorry` by design, and its solution declares
     the same names.
   * A challenge is also skipped when its own solution module, `Comparator.<Name>.Solution`, is
     one of the modules of the project. Then the `.ilean` file lists no theorem proved by `sorry`.
   * A compiled module under `Comparator` whose source file is gone is not included, and the
     result names it. These are the files that an earlier build left when a challenge moved into
     its folder.
   * The result reports source modules without build output (`Ilean.unbuilt`).
3. **The cache** (`dir`, `IDEIL_AUTOBP`) has one JSON file for each module under
   `<cache>/<hash of the root's real path>/modules/`, and an `index.json`. The key of each file
   (`keysOf`) covers all that its data depends on:
   * the compiled files of the module and of each module that it imports, directly or through
     others, in the project and in its packages (`ImportKeys`). The status and the axioms of a
     theorem depend on the proofs of the theorems that it uses. They can change when the files of
     its own module do not.
   * which of these modules are read as the project's own (their declarations are nodes);
   * the toolchain: its name and its compiled modules (`ImportKeys.toolchainStamp`);
   * the formats of the data (`moduleTag`, `AutoBlueprintCore.formatTag`).

   IDEiL reads again only the modules whose key changed. If no key changed, no process starts. A
   module without a key (`ImportKeys`: something that it imports is not known) is read again each
   time. The keys are taken before and after the extraction. If a build changed one of them in the
   meantime, the data is kept without a key, thus it is not used again.
4. **The extraction** of the changed modules uses one of two routes:
   * For a project on the toolchain of IDEiL, a worker starts for this request only and stops
     after it. Thus the imported environment never stays in the worker of a document.
   * For a different toolchain, the source of the extractor (`coreSource`) runs under the
     `lean --run` of that toolchain, at utility class.

   The worker is the one that a supervised engine starts (`SharedRuntime.workerCommand`). This
   is the shared-runtime worker, which checks the runtime libraries of the toolchain. Thus the
   import gets the plugins of Lake (`pluginsFor`), and the code of precompiled packages runs
   natively, as in the server of Lean. `pluginsFor` gives what `lake --no-build setup-file` lists
   for a header that imports the modules. IDEiL asks for this only when a lakefile of the project
   precompiles. The built-in engine runs instead in two cases:
   * when the check fails (with its one-time message);
   * when the shared runtime does not load (exit `launchFailedCode` before an answer). Then the
     extraction runs again on the built-in engine.

The rules for the cache directory (`IDEIL_AUTOBP`, `IDEIL_HOME`, `IDEIL_CONFIG`, the cache folder
of the platform) are in `Ideil.Project.AutoBlueprintCache`. The test executables set `disabled`,
and the pty harness sets `IDEIL_AUTOBP=off`.

## Main definitions

* `run`: the full request. `Summary` is its answer, and `Entry` is the data of one module.
* `projectRoot`: the project that a folder belongs to (the root of the enclosing Lake workspace).
* `plan`: the modules, the documents, the skipped modules and the modules that are not built.
* `coreSource`: the text of the extractor, for the script route.
-/

namespace Ideil.Project.AutoBlueprint

open Lean System Ideil.Rt.IO Ideil.Engine.Protocol
open Ideil.Project.AutoBlueprintCore (Node ModuleOut Result Request formatTag)

/-- The extractor's source, compiled into IDEiL: the script route runs it, with a `main`
appended, under the project's toolchain. -/
def coreSource : String := include_str "AutoBlueprintCore.lean"

/-- The script route's file: `coreSource` and a `main` that calls `scriptMain`. -/
def scriptText : String :=
  coreSource ++ "\nunsafe def main (args : List String) : IO UInt32 :=\n" ++
    "  Ideil.Project.AutoBlueprintCore.scriptMain args\n"

/-- The format tag of `index.json`. -/
def indexTag : String := "ideil-autobp-index-1"

/-- The format tag of a module's file. It is also the start of each key (`keysOf`). Thus a file
whose key was made by other rules is never taken for a current one. -/
def moduleTag : String := "ideil-autobp-module-2"

/-! ### The modules -/

/-- A package whose code is the project's: the root package (`""`) or a path package. -/
structure Package where
  /-- `""` for the root package, else the name in `lake-manifest.json`. -/
  name : String
  /-- Its directory. -/
  dir : FilePath
  deriving Inhabited, Repr, BEq

/-- The path packages of `lake-manifest.json`'s text (`type` `path`), directories relative to
`root`. -/
def pathPackages (root : FilePath) (manifest : String) : Array Package := Id.run do
  let some j := (JsonCap.parse manifest).toOption | return #[]
  let some ps := (j.getObjValAs? (Array Json) "packages").toOption | return #[]
  let mut out := #[]
  for p in ps do
    if (p.getObjValAs? String "type").toOption != some "path" then continue
    let (some name, some d) := ((p.getObjValAs? String "name").toOption,
        (p.getObjValAs? String "dir").toOption) | continue
    let d : FilePath := if d.startsWith "./" then (d.drop 2).toString else d
    out := out.push { name, dir := if (d : FilePath).isAbsolute then d else root / d }
  return out

/-- A built module of the project, with what its `.ilean` file says. -/
structure Mod where
  /-- The module's files. -/
  file : Ilean.ModuleFile
  /-- The package it belongs to (`""`: the root package). -/
  package : String
  /-- Its direct imports. -/
  imports : Array Name
  /-- The names it declares. -/
  declared : Array String
  /-- Its `.ilean` data. -/
  ilean : Option Server.Ilean
  deriving Inhabited

/-- What `plan` found. -/
structure Plan where
  /-- The modules to read, in order: the root package's, then each path package's. -/
  code : Array Mod
  /-- Modules that are not included because they are documents (they import Verso). -/
  documents : Array Name
  /-- Modules that are not included, with the reason. -/
  skipped : Array (Name × String)
  /-- Source modules without build output. -/
  unbuilt : Array Name
  /-- The `.olean` directories of the root, its packages and its path packages. -/
  searchPath : Array FilePath
  deriving Inhabited

/-- True if a module name belongs to Verso (a document genre: Verso, VersoManual, VersoBlueprint,
…). -/
def isVersoModule (m : Name) : Bool := (m.getRoot.toString (escape := false)).startsWith "Verso"

/-- The modules whose imports reach a module that `seed` holds, through `mods`, and also the
modules of `seed`. This is a fixpoint over the direct imports. Each pass adds a module or ends
the calculation, thus `mods.size + 1` passes reach the fixpoint. -/
def closeOver (mods : Array Mod) (seed : Name → Bool) : NameSet := Id.run do
  let mut out : NameSet := {}
  for _ in [0:mods.size + 1] do
    let mut changed := false
    for m in mods do
      let n := m.file.module
      if out.contains n then continue
      if seed n || m.imports.any fun i => out.contains i || seed i then
        out := out.insert n
        changed := true
    if !changed then break
  return out

/-- The modules of the project at `root` (see the module docstring). -/
def plan (root : FilePath) : IO Plan := do
  let manifest := (← ConfigDir.readText? (root / "lake-manifest.json")).getD ""
  let pkgs := #[{ name := "", dir := root : Package }] ++ pathPackages root manifest
  let mut mods : Array Mod := #[]
  for p in pkgs do
    for f in ← Ilean.packageModules p.name p.dir do
      let i? ← try some <$> Ilean.load f catch _ => pure none
      let imports := match i? with
        | some i => i.directImports.map fun ii => ii.module.toName
        | none => #[]
      let declared := match i? with
        | some i => i.decls.foldl (init := #[]) fun acc n _ => acc.push n
        | none => #[]
      mods := mods.push { file := f, package := p.name, imports, declared, ilean := i? }
  -- a compiled module under `Comparator` whose source is gone (a challenge moved into its folder
  -- `Comparator/<Name>/` leaves the old build's files behind) is not the project's code; when the
  -- lakefile's source folders are not known, no module is taken for one whose source is gone
  let srcDirs? ← match ← ConfigDir.readText? (root / "lakefile.toml") with
    | some text => pure (BlueprintCache.srcDirs text true)
    | none => pure (BlueprintCache.srcDirs
        ((← ConfigDir.readText? (root / "lakefile.lean")).getD "") false)
  let dirs := #["."] ++ srcDirs?.getD #[]
  let mut orphans : Array Name := #[]
  for m in mods do
    if srcDirs?.isSome && (`Comparator).isPrefixOf m.file.module then
      let found ← dirs.anyM fun d =>
        (modToFilePath (if d == "." then m.file.pkgDir else m.file.pkgDir / d) m.file.module
          "lean").pathExists
      unless found do orphans := orphans.push m.file.module
  mods := mods.filter fun m => !orphans.contains m.file.module
  -- documents: modules that import Verso, directly or through another document
  let docs := closeOver mods fun n => isVersoModule n
  let code := mods.filter fun m => !docs.contains m.file.module
  -- two modules that declare one name cannot be imported together: the later one is skipped,
  -- and the Comparator challenges always come last (each solution declares its challenge's
  -- names); the `.ilean` file lists no theorem proved by `sorry`, so a challenge whose solution
  -- module is there is left out even when no other name it declares is listed twice
  let challenges ← ComparatorLayout.challenges root
  let solutionOf (m : Name) : Option Name :=
    (challenges.find? (·.challengeModule == m)).map (·.solutionModule) |>.filter fun s =>
      code.any (·.file.module == s)
  let isChallenge (m : Mod) : Bool := challenges.any (·.challengeModule == m.file.module)
  let mut seen : Std.HashMap String Name := {}
  let mut clash : Array (Name × String) := #[]
  for m in code.filter (!isChallenge ·) ++ code.filter isChallenge do
    let byDesign := "a Comparator challenge, sorry by design"
    match m.declared.findSome? fun d => (seen.get? d).map (d, ·),
        if isChallenge m then solutionOf m.file.module else none with
    | some (d, other), _ =>
      let why := s!"declares {d} as {other} does"
      clash := clash.push (m.file.module, if isChallenge m then s!"{byDesign}: {why}" else why)
    | none, some s => clash := clash.push (m.file.module, s!"{byDesign}: {s} states its theorems")
    | none, none => for d in m.declared do seen := seen.insert d m.file.module
  let clashSet : NameSet := clash.foldl (·.insert ·.1) {}
  let dropped := closeOver code fun n => clashSet.contains n
  let skipped := clash ++ (code.filter fun m =>
      dropped.contains m.file.module && !clashSet.contains m.file.module).map fun m =>
    (m.file.module, "imports a skipped module")
  let code := code.filter fun m => !dropped.contains m.file.module
  let mut unbuilt := #[]
  for p in pkgs do
    let built := (mods.filter fun m => m.package == p.name && !docs.contains m.file.module).map
      fun m => { m.file with package := "" }
    unbuilt := unbuilt ++ (← Ilean.unbuilt p.dir built)
  let mut searchPath := #[]
  for (_, d) in ← Ilean.packages root do searchPath := searchPath.push (Ilean.libDir d)
  for p in pkgs do
    unless p.name.isEmpty do searchPath := searchPath.push (Ilean.libDir p.dir)
  let skipped := skipped ++ orphans.map fun m =>
    (m, "a compiled Comparator module whose source file is gone")
  return { code, documents := (mods.filter fun m => docs.contains m.file.module).map
             (·.file.module),
           skipped, unbuilt, searchPath }

/-! ### The keys -/

/-- The toolchain that reads the modules of the project at `root`: that of its Lake workspace, or
that of IDEiL when it names none. The second part is the folder of the toolchain's compiled
modules, or `none` when the toolchain is not installed. -/
def toolchainOf (ws? : Option Workspace) : IO (String × Option FilePath) := do
  let name := ((ws?.bind (·.toolchain?)).getD ideilToolchain).trimAscii.toString
  let sysroot? ← if name == ideilToolchain then pure (← Ideil.Rt.findSysroot).toOption
    else match ws? with
      | some ws => pure ((← toolchainBin? ws).bind (·.parent))
      | none => pure none
  return (name, sysroot?.map (· / "lib" / "lean"))

/-- The key of each module of `p.code`, for `toolchain` (`toolchainOf`). Data read from a module is
current as long as its key is the same. See the module docstring, point 3, for what the key covers.
A module without a key is not in the result. No data about it can be shown to be current. No module
is loaded. -/
def keysOf (toolchain : String × Option FilePath) (p : Plan) :
    IO (Std.HashMap Name String) := do
  let (name, some lib) := toolchain | return {}
  let some stamp ← ImportKeys.toolchainStamp lib | return {}
  let own : NameSet := p.code.foldl (·.insert ·.file.module) {}
  let keys ← ImportKeys.keys p.searchPath lib (p.code.map (·.file.module))
    fun m => if own.contains m then "own" else ""
  return keys.fold (init := {}) fun out m d =>
    out.insert m s!"{moduleTag};{formatTag};{name};{hex stamp};{hex d}"

/-! ### One module's data -/

/-- A use of a declaration in a module, from its `.ilean` file. -/
structure Ref where
  /-- The declaration used. -/
  name : String
  /-- Where (LSP: 0-based lines, UTF-16 columns). -/
  range : Lsp.Range
  /-- The declaration the use is in. -/
  parent : Option String := none
  deriving ToJson, FromJson, Inhabited, BEq, Repr

/-- One module's data: what `run` returns and what a module's file in the cache holds. -/
structure Entry where
  /-- `moduleTag`. -/
  format : String := moduleTag
  /-- The cache key (`keysOf`), or `""` when the data must not be used again. -/
  key : String
  /-- The module. -/
  module : Name
  /-- Its package (`""`: the root package). -/
  package : String
  /-- Its source file, relative to the root (`""` when not found). -/
  source : String
  /-- Its declarations. -/
  data : ModuleOut
  /-- The uses of the project's declarations in the module, by position. -/
  refs : Array Ref
  deriving ToJson, FromJson, Inhabited

/-- The uses of the declarations `names` that module `m`'s `.ilean` file records. -/
def refsOf (m : Mod) (names : Std.HashSet String) : Array Ref := Id.run do
  let some i := m.ilean | return #[]
  let mut out := #[]
  for (id, info) in i.references do
    let .const _ n := id | continue
    unless names.contains n do continue
    for l in info.usages do
      out := out.push { name := n, range := l.range, parent := l.parentDecl? }
  let pos (r : Ref) : Nat × Nat := (r.range.start.line, r.range.start.character)
  return out.qsort fun a b =>
    (pos a).1 < (pos b).1 || ((pos a).1 == (pos b).1 && (pos a).2 < (pos b).2)

/-- `p` relative to `root` (`p` itself when it is not below). -/
def relTo (root p : FilePath) : String :=
  let r := root.toString ++ "/"
  if p.toString.startsWith r then (p.toString.drop r.length).toString else p.toString

/-! ### Running the extractor -/

/-- The maximum time of an extraction before IDEiL stops its process (`IDEIL_AUTOBP_TIMEOUT_MS`).
The default is ten minutes, the time of a cold import of a closure the size of Mathlib. -/
def timeoutMs : IO Nat := do
  return ((← IO.getEnv "IDEIL_AUTOBP_TIMEOUT_MS").bind String.toNat?).getD 600000

/-- The lines of `fd` into `tail` (the last 20), until it ends. -/
def drain (fd : Fd) (tail : IO.Ref (Array String)) : IO Unit := do
  let rd ← LineReader.new fd
  repeat
    let some l ← rd.next | break
    tail.modify fun t => (if t.size ≥ 20 then t.extract 1 t.size else t).push l
  fd.close

/-- Waits for `t` for at most `ms`. The result is `none` on a timeout. -/
def waitFor {α : Type} (t : Task (Except IO.Error α)) (ms : Nat) : IO (Option α) := do
  let deadline := (← IO.monoMsNow) + ms
  repeat
    if ← IO.hasFinished t then return some (← IO.ofExcept t.get)
    if (← IO.monoMsNow) ≥ deadline then return none
    IO.sleep 50
  return none

/-- How one worker run ended: its answer, or the error text and, when it ended without an
answer, its exit status. -/
structure WorkerRun where
  /-- `.ok` when the worker answered the request. -/
  result : Except String Unit
  /-- The exit status of a worker that ended without an answer. -/
  exit? : Option UInt32 := none
  /-- Its last lines of output. -/
  tail : String := ""

/-- One extraction in `exe pre… <worker arguments>`. It sends `Req.autoBlueprint` to the worker
that serves with `args`, started with the environment overrides `env` (`WorkerCmd.env`). The
worker stops after the answer. On a timeout, IDEiL kills it. -/
def runWorker {e : Ideil.Rt.Permit.For} (permit : Ideil.Rt.Permit e)
    (exe : System.FilePath) (pre : Array String) (args : Ideil.Engine.Worker.Args)
    (req : Request) (env : Array (String × Option String) := #[]) : IO WorkerRun := do
  let child ← permit.spawn { cmd := exe.toString, args := pre ++ args.toList, stdin := .piped,
                             stdout := .piped, stderr := .piped, env }
  let (some stdin, some stdout, some stderr) := (child.stdin?, child.stdout?, child.stderr?)
    | child.kill; return { result := .error "worker spawn: missing pipe" }
  let tail ← IO.mkRef #[]
  let _ ← IO.asTask (prio := .dedicated) (drain stderr tail)
  let reader ← IO.asTask (prio := .dedicated) do
    let rd ← LineReader.new stdout (maxLine := 1024 * 1024)
    let mut answer : Option Resp := none
    repeat
      let some l ← rd.next | break
      match decodeLine (α := Msg) l with
      | .ok (.resp 1 r) => answer := some r; break
      | _ => pure ()
    return answer
  let send (id : Nat) (r : Req) : IO Unit :=
    try stdin.writeAll (encodeLine ({ id, req := r } : ReqMsg) ++ "\n").toUTF8 catch _ => pure ()
  send 1 (.autoBlueprint req.modules req.own req.out req.compat)
  let answer ← waitFor reader (← timeoutMs)
  send 2 .shutdown
  stdin.close
  let finished ← waitFor (← IO.asTask child.wait) 3000
  if finished.isNone then child.kill
  let why := "\n".intercalate (← tail.get).toList
  match answer with
  | some (some (.autoBlueprint ..)) => return { result := .ok () }
  | some (some (.error e)) => return { result := .error e }
  | some _ =>
    return { result := .error s!"the worker ended without an answer{if why.isEmpty then "" else
        ": " ++ why}", exit? := finished, tail := why }
  | none =>
    child.kill
    return { result := .error s!"no answer within {(← timeoutMs) / 1000} s" }

/-- The plugins that an import of `modules` of the workspace `ws` gets, as the server of Lean gives
them to a file that imports them. They are what `lake --no-build setup-file` lists under `plugins`
for a header in `work` that imports the modules. IDEiL asks only when a lakefile of the project
precompiles (`workspacePrecompiles`). In other cases, and when Lake gives no usable answer, the
result is `#[]`. -/
def pluginsFor {e : Ideil.Rt.Permit.For} (permit : Ideil.Rt.Permit e)
    (ws : Workspace) (modules : Array Name) (work : FilePath) :
    IO (Array FilePath) := do
  unless ← workspacePrecompiles ws do return #[]
  let header := work / "AutoBlueprintPlugins.lean"
  writeFile header (String.join (modules.toList.map fun m => s!"import {m}\n"))
  -- a toolchain that cannot be used runs no Lake (`lakeFor` refuses): no plugins
  let some lake ← (try some <$> lakeFor ws catch _ => pure none) | return #[]
  let r ← runSetupFile permit ws lake header (← timeoutMs) (qos := .utility)
  return r.plugins

/-- The extraction in a worker that starts for it (see the module docstring, point 4). The search
path of the worker is the `.olean` directories of the project, and `plugins` goes to the
shared-runtime worker. Returns the error text on failure, the route, and the fallback message to
show one time. -/
def viaWorker {e : Ideil.Rt.Permit.For} (permit : Ideil.Rt.Permit e)
    (searchPath : Array FilePath) (req : Request)
    (plugins : Array FilePath := #[]) :
    IO (Except String Unit × String × Option String) := do
  let cmd ← Ideil.Engine.SharedRuntime.workerCommand
  let args : Ideil.Engine.Worker.Args :=
    { searchPath, plugins := if cmd.shared then plugins else #[] }
  let route := if cmd.shared then s!"worker (shared runtime, {args.plugins.size} plugins)"
    else "worker (built-in)"
  let r ← runWorker permit cmd.exe cmd.pre args req cmd.env
  -- the shared runtime did not load: once more on the built-in engine, without plugins
  if let (some fb, some c) := (cmd.fallback?, r.exit?) then
    if c == Ideil.Engine.SharedRuntime.launchFailedCode then
      let note ← Ideil.Engine.SharedRuntime.noteLaunchFailure r.tail
      let r2 ← runWorker permit fb #[] { searchPath } req
      return (r2.result, "worker (built-in)", some note)
  return (r.result, route, cmd.note?)

/-- The extraction under another toolchain: `scriptText` under `bin/lean --run` with `LEAN_PATH`
the project's `.olean` directories, at utility class. `work` holds the script and the request.
Returns the error text on failure. -/
def viaScript {e : Ideil.Rt.Permit.For} (permit : Ideil.Rt.Permit e)
    (bin : FilePath) (searchPath : Array FilePath) (req : Request) (work : FilePath) :
    IO (Except String Unit) := do
  let script := work / "AutoBlueprintScript.lean"
  let reqFile := work / "request.json"
  writeFile script scriptText
  writeFile reqFile (toJson req).compress
  let sysroot := (bin.parent.map (·.toString)).getD ""
  let child ← permit.spawn {
    cmd := (bin / "lean").toString, args := #["--run", script.toString, reqFile.toString]
    cwd := some work, stdin := .null, stdout := .piped, stderr := .piped, qos := .utility
    env := #[("LEAN_PATH", some (":".intercalate (searchPath.map (·.toString)).toList)),
             ("LEAN_SYSROOT", some sysroot)] }
  let (some stdout, some stderr) := (child.stdout?, child.stderr?)
    | child.kill; return .error "lean --run: missing pipe"
  let out ← IO.mkRef #[]
  let err ← IO.mkRef #[]
  let _ ← IO.asTask (prio := .dedicated) (drain stdout out)
  let _ ← IO.asTask (prio := .dedicated) (drain stderr err)
  match ← waitFor (← IO.asTask child.wait) (← timeoutMs) with
  | some 0 => return .ok ()
  | some c =>
    let why := "\n".intercalate ((← err.get) ++ (← out.get)).toList
    return .error s!"lean --run exited with code {c}: {why}"
  | none =>
    child.kill
    return .error s!"no answer within {(← timeoutMs) / 1000} s"

/-! ### The request -/

/-- Options of `run`. -/
structure Options where
  /-- Read every module again, whatever the cache holds. -/
  force : Bool := false
  /-- Add the research experiment's view (`AutoBlueprintCore.Compat`) to each module read. -/
  compat : Bool := false
  deriving Inhabited, Repr

/-- The answer to `run`. -/
structure Summary where
  /-- True if the data is complete for the modules listed. -/
  ok : Bool
  /-- True if workspace trust refused the request (restricted mode). -/
  refused : Bool := false
  /-- One line for the message line. -/
  message : String
  /-- The project's root. -/
  root : FilePath
  /-- Where the data was written (`none`: memory only). -/
  dir : Option FilePath := none
  /-- `worker (shared runtime, <n> plugins)`, `worker (built-in)`, `lean --run <toolchain>` or
  `cache`. -/
  route : String := ""
  /-- The message of a fallback to the built-in engine, shown one time for each run. -/
  note? : Option String := none
  /-- Modules read in this run. -/
  extracted : Nat := 0
  /-- Modules taken from the cache. -/
  cached : Nat := 0
  /-- Modules that are not included because they are documents. -/
  documents : Array Name := #[]
  /-- Modules that are not included, with the reason. -/
  skipped : Array (Name × String) := #[]
  /-- Source modules without build output. -/
  unbuilt : Array Name := #[]
  /-- Declarations of all modules. -/
  declarations : Nat := 0
  /-- Statement edges. -/
  statementEdges : Nat := 0
  /-- Proof edges. -/
  proofEdges : Nat := 0
  /-- Declarations with a `sorry` of their own. -/
  sorryHere : Nat := 0
  /-- Declarations that depend on a `sorry` elsewhere. -/
  dependsOnSorry : Nat := 0
  /-- Time to import, in ms (0 from the cache). -/
  importMs : Nat := 0
  /-- Time to extract, in ms (0 from the cache). -/
  extractMs : Nat := 0
  /-- The whole request (ms). -/
  totalMs : Nat := 0
  deriving Inhabited, Repr

/-- `s` with the totals of `entries`. -/
def Summary.withTotals (s : Summary) (entries : Array Entry) : Summary := Id.run do
  let mut s := { s with declarations := 0, statementEdges := 0, proofEdges := 0, sorryHere := 0,
                        dependsOnSorry := 0 }
  for e in entries do
    for n in e.data.nodes do
      s := { s with
        declarations := s.declarations + 1
        statementEdges := s.statementEdges + (n.uses.filter (·.kind == "statement")).size
        proofEdges := s.proofEdges + (n.uses.filter (·.kind == "proof")).size
        sorryHere := s.sorryHere + (if n.status == "sorry-here" then 1 else 0)
        dependsOnSorry := s.dependsOnSorry + (if n.status == "depends-on-sorry" then 1 else 0) }
  return s

/-- The index of a project's data (`index.json`). -/
def indexJson (canon : String) (toolchain : String) (s : Summary) (entries : Array Entry) : Json :=
  Json.mkObj [
    ("format", indexTag), ("root", canon), ("toolchain", toolchain),
    ("modules", toJson (entries.map fun e => Json.mkObj [
      ("module", toJson e.module), ("package", e.package), ("source", e.source),
      ("file", "modules/" ++ moduleFileName e.module),
      ("declarations", e.data.nodes.size)])),
    ("documents", toJson s.documents),
    ("skipped", toJson (s.skipped.map fun (m, why) =>
      Json.mkObj [("module", toJson m), ("reason", why)])),
    ("unbuilt", toJson s.unbuilt),
    ("declarations", s.declarations), ("statementEdges", s.statementEdges),
    ("proofEdges", s.proofEdges), ("sorryHere", s.sorryHere),
    ("dependsOnSorry", s.dependsOnSorry)]

/-- The message line's text for a finished run. -/
def Summary.line (s : Summary) : String :=
  let unbuilt := if s.unbuilt.isEmpty then "" else
    s!"; {s.unbuilt.size} module{if s.unbuilt.size == 1 then "" else "s"} not built"
  s!"Auto-blueprint: {s.declarations} declarations, {s.statementEdges + s.proofEdges} \
    dependencies in {s.extracted + s.cached} modules{unbuilt}"

/-- The project that a folder belongs to. This is the root of the Lake workspace whose code runs for
the folder (`engineWorkspace?`). A path package with its own lakefile in a workspace belongs to
that workspace. If there is no such workspace, the result is the folder itself, as an absolute
path. Answers about the data of a project, its generated site and the site's freshness use this
root and the cache folder named after it. -/
def projectRoot (root : FilePath) : IO FilePath := do
  match ← (try engineWorkspace? root catch _ => pure none) with
  | some ws => return ws.root
  | none => absolutize root

/-- The auto-blueprint data of the project at `root` (see the module docstring). `projectRoot` finds
the root from `root`. The result is the summary and one `Entry` for each module. `cacheDir?`
replaces `dir` (`some none` keeps the data in memory only). -/
def run (root : FilePath) (opts : Options := {}) (cacheDir? : Option (Option FilePath) := none) :
    IO (Summary × Array Entry) := do
  let t0 ← IO.monoMsNow
  let root ← projectRoot root
  let base : Summary := { ok := false, message := "", root }
  -- the proof that workspace trust allows the extraction (it runs the project's Lean and, through
  -- Lake's lookup, its lakefile): every start below takes it
  let some permit ← (try some <$> Ideil.Rt.Permit.ask .blueprint root catch _ => pure none)
    | return ({ base with refused := true, message := Ideil.UI.Trust.refusal .blueprint }, #[])
  let ws? : Option Workspace ← (try find? root catch _ => pure none)
  let tc ← toolchainOf ws?
  let toolchain := tc.1
  let p ← plan root
  let base := { base with documents := p.documents, skipped := p.skipped, unbuilt := p.unbuilt }
  if p.code.isEmpty then
    return ({ base with message := "Auto-blueprint: no built module of this project; build it \
      first" }, #[])
  let canon ← ConfigDir.canonical root.toString
  let cache? := (← match cacheDir? with
    | some d => pure d
    | none => dir).map (projectDir · canon)
  -- the modules whose cached data is current
  let keys ← keysOf tc p
  let mut entries : Std.HashMap Name Entry := {}
  for m in p.code do
    if opts.force then break
    let some k := keys.get? m.file.module | continue
    let some d := cache? | continue
    let some text ← ConfigDir.readText? (d / "modules" / moduleFileName m.file.module) | continue
    if let .ok e := (JsonCap.parse text >>= fromJson? : Except String Entry) then
      if e.format == moduleTag && e.key == k then entries := entries.insert m.file.module e
  let todo := p.code.filter fun m => !entries.contains m.file.module
  let own := p.code.map (·.file.module)
  let mut s := { base with cached := p.code.size - todo.size, extracted := todo.size,
                           route := "cache" }
  if !todo.isEmpty then
    -- the request, the extractor's source and its answer live in a work folder removed on every
    -- path out, an exception from a spawn or a read included
    let work ← createTempDir
    let res ← try
        let out := work / "result.json"
        let req : Request := { modules := todo.map (·.file.module), own, out := out.toString,
                               compat := opts.compat }
        let foreign := toolchain != ideilToolchain
        let bin? ← match ws? with
          | some ws => toolchainBin? ws
          | none => pure none
        let r ← if foreign then
            match bin? with
            | some bin => do
              s := { s with route := s!"lean --run ({toolchain})" }
              viaScript permit bin p.searchPath req work
            | none => pure (.error s!"the project's toolchain {toolchain} is not installed")
          else do
            let plugins ← match ws? with
              | some ws => pluginsFor permit ws req.modules work
              | none => pure #[]
            let (r, route, note?) ← viaWorker permit p.searchPath req plugins
            s := { s with route, note? }
            pure r
        match r with
        | .ok () => do
          let text ← readFile out
          pure (JsonCap.parse text >>= fromJson? : Except String Result)
        | .error e => pure (.error e)
      finally
        try removeAll work catch _ => pure ()
    match res with
    | .error e =>
      let ms := (← IO.monoMsNow) - t0
      return ({ s with message := s!"Auto-blueprint failed: {e}", totalMs := ms }, #[])
    | .ok r =>
      s := { s with importMs := r.importMs, extractMs := r.extractMs }
      for mo in r.modules do
        let some m := p.code.find? (·.file.module == mo.module) | continue
        let src ← m.file.findSource
        entries := entries.insert mo.module {
          key := "", module := mo.module, package := m.package,
          source := if src.toString.isEmpty then "" else relTo root src, data := mo, refs := #[] }
    -- the uses recorded in the `.ilean` files, for the modules read now. A build can have written
    -- files since `keys` was taken. Thus the `.ilean` is read here, and the data gets its key only
    -- when the key is still the same
    let names : Std.HashSet String := entries.fold (init := {}) fun acc _ e =>
      e.data.nodes.foldl (fun a n => a.insert n.name.toString) acc
    let read ← todo.filterMapM fun m => do
      let some e := entries.get? m.file.module | return none
      let ilean ← try some <$> Ilean.load m.file catch _ => pure none
      return some { e with refs := refsOf { m with ilean } names }
    let after ← keysOf tc p
    for e in read do
      let key := match keys.get? e.module, after.get? e.module with
        | some k, some k' => if k == k' then k else ""
        | _, _ => ""
      entries := entries.insert e.module { e with key }
  let ordered := p.code.filterMap fun m => entries.get? m.file.module
  let fin := { s.withTotals ordered with ok := ordered.size == p.code.size, dir := cache?,
                                         totalMs := (← IO.monoMsNow) - t0 }
  let fin := { fin with message := if fin.ok then fin.line else
    s!"Auto-blueprint: {p.code.size - ordered.size} modules without data" }
  if let some d := cache? then
    for e in ordered do
      if todo.any (·.file.module == e.module) then
        discard <| ConfigDir.writeText (d / "modules" / moduleFileName e.module)
          (toJson e).compress
    discard <| ConfigDir.writeText (d / "index.json")
      (indexJson canon toolchain fin ordered).compress
  return (fin, ordered)

end Ideil.Project.AutoBlueprint
