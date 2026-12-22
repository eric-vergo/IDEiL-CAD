/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.Engine.Types
import Ideil.Engine.Worker
import Ideil.Engine.Client
import Ideil.Engine.Supervised
import Ideil.Engine.Embedded
import Ideil.Engine.External
import Ideil.Project.Setup
import Ideil.Engine.SrcPath
import Ideil.Engine.Beam
import Ideil.Engine.External.Nav
import Ideil.Engine.SharedRuntime
import Ideil.Project.Bundled
import Ideil.Project.Links

/-!
# Project-aware engine creation

The UI (`Ideil.UI.EngineBridge.createEngine`) and the `ideil-engine` CLI share this module. Thus
both resolve the imports of a Lake package in the same way:

* **external**: the language server of Lean over LSP (`Ideil.Engine.External`), with `cwd :=` the
  workspace root. The *route* of the workspace (`route`, from its `lean-toolchain`) decides which
  server runs:

  * the 4.36.0 of IDEiL (`own`): the `lean --server` of IDEiL itself, by full path (`ownLean`).
    The engines of IDEiL are the default here.
  * a different toolchain of 4.36 or newer with the plugin of Beam (`beam`): the `lean --server`
    of that toolchain, with the plugin of lean-beam. This is a release candidate of 4.36.0, a
    later release, or a nightly.
  * any other installed toolchain (`plain`): the `lean --server` of that toolchain;
  * a toolchain named by the `lean-toolchain` of the project but not installed, or a
    `lean-toolchain` that is empty, malformed or not read (`missing`). Then IDEiL runs its own
    `lean` where there is no lakefile (`/`), with a warning (`Limits.notInstalled`,
    `Limits.outsideProject`). The file is checked, its imports from the project report
    themselves, and Lake does not run.
  * no `lean-toolchain`, and elan names no toolchain for the folder, or one that is not installed
    (`unresolved`): nothing is started (`Limits.noToolchain`, `Limits.elanNotInstalled`).

  **Lake never runs under a toolchain other than that of the project.** The file worker of Lean
  runs `lake setup-file` with the `lake` next to it when a lakefile is in the working directory of
  the server. Thus the server runs in the root only on its own toolchain (`own`, `beam`, `plain`).
  It also runs there only when no dependency is missing, because else `lake setup-file` downloads
  it. Each server gets the environment of its toolchain (`toolchainEnv`). `LEAN_SYSROOT` is the
  root of that toolchain. The environment has none of the variables through which an inherited
  environment can start the worker or `lake` of a different toolchain (`LEAN_WORKER_PATH`, `LAKE`,
  …). No program on the engine path is found through `PATH`.

  A workspace without `lean-toolchain` takes the toolchain that elan picks for its folder
  (`Workspace.origin`, `Ideil.Project.ElanToolchain`). Thus its route is the same as for a project
  that names that toolchain.

  On the `beam` and `plain` routes, the server gets the search paths of Lake (`LEAN_PATH`,
  `LEAN_SRC_PATH`), from one `lake env printenv` (`lakeEnv`). This is how `lake serve` gives them
  to the server under VS Code. On `own`, IDEiL needs this command only to create a missing
  manifest or wait for its writer. Its file workers run `lake setup-file` themselves. On each route,
  the engine answers the navigation requests that the server of Lean has
  (`Ideil.Engine.External.Nav`). On `beam`, it also answers those of lean-beam
  (`Ideil.Engine.Beam.extend`).
* **embedded**: `Ideil.Project.startSetup` (a Lake subprocess, cached) gives the `.olean` roots,
  given as `Embedded.create (searchPath := …)`. The sysroot stays on the path. The
  `LEAN_SRC_PATH` of Lake (or the root and `.lake/packages/*`) becomes `srcRoots` for
  go-to-definition (`Ideil.Engine.SrcPath`). The `options` and `plugins` of Lake for the file also
  go to the engine (`--options`, `--plugin` for the supervised worker). The engine elaborates with
  the options, and loads the plugins when it can (`ProjectInfo.hostsPlugins`).

The guards of the editor (`Ideil.UI.EngineBridge.guardEngine`) give the external engine to a
project on any toolchain other than that of IDEiL. Thus its route decides between Beam and the
plain server. A project on the toolchain of IDEiL keeps the engines of IDEiL.

A later file of a project starts from the project record (`startSetup`). Its own `setup-file` runs
behind the engine (`ProjectInfo.check?`), and the bridge acts on its verdict
(`ProjectInfo.lateVerdict?`). `ProjectInfo.recheck` starts the same check when an engine that runs
moves to a different file of its project.

The workspace is that of `engineWorkspace?` (a path package of an enclosing workspace uses that
workspace). A workspace whose dependencies are not downloaded runs no Lake. The warning says so,
and Build gets the dependencies.

A file outside any workspace gets the plain behavior:

* external: the directory of the file, and the `lean` of the toolchain of IDEiL by full path
  (`Ideil.Rt.findSysroot`), never the default channel of elan;
* embedded: the sysroot only.

## Main definitions

* `Route`, `routeOf`, `route`, `noEngineWhy?`: which server the toolchain of a workspace gets.
* `ownLean`, `serverCwd`, `serverEnv`: the program, working directory and environment of the server
  on each route.
* `createExternal`, `createEmbedded`, `createSupervised`: the three engine kinds, each with the
  `ProjectInfo` that the UI shows.
* `ProjectInfo.recheck`, `ProjectInfo.lateVerdict?`: the Lake answer for the file itself, behind an
  engine that started without it.
-/

namespace Ideil.Project

/-- Which server the external engine runs for a workspace (`route`). The module docstring has the
list. -/
inductive Route where
  /-- The toolchain of IDEiL (4.36.0, or none named) gets the engines of IDEiL. The external engine
  runs the `lean` of IDEiL by full path (`ownLean`). -/
  | own
  /-- A toolchain other than that of IDEiL, of 4.36 or newer, that carries the plugin of Beam. The
  server is its `lean --server` with the plugin. `bin` is the `bin/` of the toolchain, and
  `plugin` is the path of the plugin. -/
  | beam (bin plugin : System.FilePath)
  /-- Any other installed toolchain: its plain `lean --server`. -/
  | plain (bin : System.FilePath)
  /-- A toolchain that is not installed (`toolchain`), or a `lean-toolchain` that names none or is
  not read. The server is the `lean` of IDEiL, outside the project, with a warning. -/
  | missing (toolchain : String)
  /-- No `lean-toolchain`, and elan names no toolchain for the folder, or one that is not
  installed: nothing runs (`why` is the message). -/
  | unresolved (why : String)
  deriving BEq, Repr, Inhabited

/-- The route's name, as the engine CLI prints it: `own`, `beam`, `plain`, `missing`,
`unresolved`. -/
def Route.name : Route → String
  | .own => "own"
  | .beam .. => "beam"
  | .plain _ => "plain"
  | .missing _ => "missing"
  | .unresolved _ => "unresolved"

/-- The route of a workspace whose toolchain is `toolchain?`, from `origin`, when that toolchain's
`bin/` is `bin?` (`none`: not installed) and its Beam plugin `plugin?`. -/
def routeOf (toolchain? : Option String) (bin? plugin? : Option System.FilePath)
    (origin : ToolchainOrigin := .file) : Route :=
  match origin, toolchain? with
  | .unresolved why, _ => .unresolved (Engine.External.Limits.noToolchain why)
  | .notRead, _ => .unresolved "the project's toolchain was not looked up"
  | .unreadable _, _ => .missing ""
  | _, none => .own
  | _, some t =>
    if t == ideilToolchain then .own
    -- empty or malformed: no toolchain of the project to run Lake with
    else if (toolchainDir? t).isNone then .missing t
    else match bin?, plugin? with
      | none, _ => match origin with
        | .elan r => .unresolved (Engine.External.Limits.elanNotInstalled t r)
        | _ => .missing t
      | some bin, some p => if Engine.Beam.wants t then .beam bin p else .plain bin
      | some bin, none => .plain bin

/-- The route of workspace `ws` (`routeOf` over its toolchain, where it comes from, and its
installed toolchain and plugin). -/
def route (ws : Workspace) : IO Route := do
  let bin? ← toolchainBin? ws
  let plugin? ← match bin? with
    | some b => Engine.Beam.pluginPath b
    | none => pure none
  return routeOf ws.toolchain? bin? plugin? ws.origin

/-- Why no engine can start for the workspace. An installed foreign server works without
the toolchain of IDEiL. Both the own route and the fallback need that toolchain. -/
def noEngineWhy? (ws : Workspace) : IO (Option String) := do
  let route ← route ws
  match route with
  | .unresolved why => return some why
  | .plain .. | .beam .. => return none
  | .own | .missing _ =>
    let .error why ← Ideil.Rt.findSysroot | return none
    let project ← match route with
      | .missing _ => ws.toolchainProblem?
      | _ => pure none
    return some ((project.map (· ++ ". ")).getD "" ++ Ideil.Rt.sysrootMissing why)

/-- What the UI shows about the project (status bar / message line). -/
structure ProjectInfo where
  /-- The workspace of the file (`none` for a file outside any Lake project). -/
  ws? : Option Workspace := none
  /-- Toolchain tag for the status bar when it is not IDEiL's, e.g. `v4.36.0`. -/
  toolchainTag? : Option String := none
  /-- One-line problem for the message line (not built, setup failed, …). -/
  warning? : Option String := none
  /-- The search path and libraries the engine started with (embedded and supervised engines in a
  project). -/
  setup? : Option SetupResult := none
  /-- The `setup-file` of the file itself, which runs behind an engine that started without it
  (`checkFile`). It is `none` after the bridge read its verdict. -/
  check? : Option (Task (Except IO.Error SetupResult)) := none
  /-- The file `check?` is for (absolute). -/
  checkFile? : Option System.FilePath := none
  /-- A file-specific import may need the confirmed lookup even if its options match. -/
  provisional : Bool := false
  /-- The route of the external engine (`route`). It is `none` for the other engines and loose
  files. -/
  route? : Option Route := none
  /-- True if the engine can load the plugins of Lake (`Engine.Embedded.hostsPlugins`). When it
  cannot, the plugins of a late answer do not count. -/
  hostsPlugins : Bool := true
  /-- The libraries of the app that the engine offers to the file's imports, and those it does not
  offer with the reason (`Bundled.offerFor`). They are not part of `setup?`, which is Lake's
  answer only. -/
  bundled : Bundled.Offer := {}
  deriving Inhabited

/-- The state of the settings files `fs`: the stamp and the hash of the text of each file, in the
order of the scan. The paths are left out, because they repeat the spelling of the workspace's
folder. That folder and the texts determine them (`settingsScan`). -/
private def settingsState (fs : Array SettingsFile) : Array (FileStamp × UInt64) :=
  fs.map fun f => (f.stamp, f.text)

/-- Why a project result must not be published after a long check or worker request.
Compare the settings used at setup, then check the engine's imported build products
against the start of the import. Rebuilding a module need not change any settings.
The project and its settings are the same for each spelling of `file`. -/
def ProjectInfo.settingsWarning? (info : ProjectInfo) (file : System.FilePath)
    (engine? : Option Engine.Engine := none) :
    IO (Option String) := do
  let now ← engineWorkspace? file
  if now != info.ws? then
    let tc := (now.bind (·.toolchain?)).getD "no toolchain"
    return some s!"the project or its toolchain changed during the check ({tc})"
  let some ws := now | return none
  if let some why ← ws.toolchainProblem? then return some why
  let scan ← settingsScan ws.root
  if let some why := scan.gap? then return some s!"cannot confirm the settings ({why})"
  unless info.setup?.any (settingsState ·.stamp == settingsState scan.files) do
    return some "the project settings changed during the check"
  let miss ← missingDeps ws
  if !miss.isEmpty then return some (missingDepsMessage ws miss)
  if let some why := info.warning? then return some why
  let some eng := engine? | return none
  match ← (eng.inputs .all).toBaseIO with
  | .ok (.unchanged _) => return none
  | .ok (.changed m) => return some s!"the imported module {m} changed during the check"
  | .ok (.incomplete why) => return some s!"cannot confirm imported modules ({why})"
  | .ok .untracked | .error _ => return some "cannot confirm imported modules"

/-- The directory of `file`, made absolute. It is the current directory when `file` has no parent.
-/
def fileDir (file : System.FilePath) : IO System.FilePath := do
  let abs ← absolutize file
  return abs.parent.getD (← IO.currentDir)

/-- Prepare the manifest before the server can launch its own `lake setup-file`. On `own`, the
server needs no search paths, so skip `lake env printenv` when the manifest is ready. Otherwise
run it through the same guard as a file lookup. Other project routes also use its `LEAN_PATH`
and `LEAN_SRC_PATH`. -/
def lakeServerEnv {e : Ideil.Rt.Permit.For} (permit : Ideil.Rt.Permit e)
    (ws : Workspace) (timeoutMs : Nat := 30000) (own : Bool := false) :
    IO (Array (String × Option String)) := do
  let lake ← lakeFor ws
  let paths ← lakeEnv permit ws lake timeoutMs (server := true) (own := own)
  let join (ps : Array System.FilePath) : String :=
    System.SearchPath.separator.toString.intercalate (ps.map (·.toString)).toList
  match paths with
  | some (lp, sp) => return #[("LEAN_PATH", some (join lp)), ("LEAN_SRC_PATH", some (join sp))]
  | none => return #[]

/-- The `lean` of IDEiL by full path (`Ideil.Rt.sysroot`). Throws `Ideil.Rt.sysrootMissing` when
that toolchain is not found. The server runs by absolute path. -/
def ownLean : IO System.FilePath := do
  return (← Ideil.Rt.sysroot) / "bin" / "lean"

/-- The working directory of the server on route `r` for workspace `ws`, whose missing dependencies
are `miss` (`missingDeps`). It is the root only when Lake can run there: the toolchain of the
project itself, with nothing to download. Else it is `/`, where there is no lakefile. -/
def serverCwd (ws : Workspace) (r : Route) (miss : Array String) : System.FilePath :=
  match r with
  | .own | .beam .. | .plain _ => if miss.isEmpty then ws.root else "/"
  | .missing _ | .unresolved _ => "/"

/-- The environment of a server run by `lean` (`<root>/bin/lean`): its toolchain's
(`toolchainEnvFor`), then `lake`'s search paths (`lakeServerEnv`) when there are any. -/
def serverEnv (lean : System.FilePath) (lake : Array (String × Option String)) :
    Array (String × Option String) :=
  toolchainEnvFor lean ++ lake

/-- The warning of route `.missing t` for `ws`. Either the toolchain is not installed
(`Limits.notInstalled`), or the `lean-toolchain` names none or is not read
(`Limits.outsideProject`, with the reason from `Workspace.toolchainProblem?`). -/
def missingWarning (ws : Workspace) (t : String) : IO String := do
  if (toolchainDir? t).isSome then
    return Engine.External.Limits.notInstalled (Workspace.shortToolchain t)
  let why := (← ws.toolchainProblem?).getD s!"the toolchain of {ws.root} cannot be used"
  return Engine.External.Limits.outsideProject why

/-- An engine that runs the language server of Lean for `file` in its project, with the information
of the project. It uses the `route` of the workspace (see the list in the module docstring).
`goalTimeoutMs` is the time bound of one goal request, in milliseconds. IDEiL asks `gate` before
each start of the server (`External.Config.gate`). -/
def createExternal (permit : Ideil.Rt.Permit .engine) (file : System.FilePath)
    (goalTimeoutMs : Nat := 5000) (gate : IO (Ideil.Rt.Permit .engine) := pure permit) :
    IO (Engine.Engine × ProjectInfo) := do
  match ← engineWorkspace? file with
  | none =>
    -- a loose file: IDEiL's own toolchain by full path, never elan's default channel (which
    -- can mean the network)
    let lean ← ownLean
    let st ← Engine.External.start
      { cwd := some (← fileDir file), goalTimeoutMs, leanCmd := lean.toString, gate,
        env := serverEnv lean #[] }
    let bundled ← Bundled.offerFor none (all? := some .external)
    let eng := Engine.External.Nav.extend st (Engine.External.engineOf st)
    return (Bundled.withNotes bundled.refused eng, { bundled })
  | some ws =>
    let r ← route ws
    let tag := ws.foreignToolchain?.map Workspace.shortToolchain
    let miss ← missingDeps ws
    let cwd := serverCwd ws r miss
    let (lean, args, label, warning?) ← match r with
      | .own => pure (← ownLean, #[], "lean --server", none)
      | .beam bin plugin =>
        pure (bin / "lean", Engine.Beam.serverArgs plugin, Engine.Beam.label, none)
      | .plain bin => pure (bin / "lean", #[], "lean --server", none)
      | .missing t => pure (← ownLean, #[], "lean --server", some (← missingWarning ws t))
      | .unresolved why => throw (IO.userError why)
    -- a missing toolchain says so first: it decides more than the missing dependencies
    let warning? := match r, miss.isEmpty with
      | .missing _, _ | _, true => warning?
      | _, false => some (missingDepsMessage ws miss)
    -- Lake's search paths, as `lake serve` gives them to the server (the project's own toolchain)
    let lakeEnv ← if cwd == ws.root && miss.isEmpty then
        match r with
        | .own => lakeServerEnv permit ws (own := true)
        | .beam .. | .plain _ => lakeServerEnv permit ws
        | _ => pure #[]
      else pure #[]
    -- the messages about the server and its workers name the Lean that runs: IDEiL's own on
    -- route `missing` (the status bar's tag still names the project's toolchain)
    let serverTc := match r with
      | .missing _ => ""
      | _ => tag.getD ""
    let st ← Engine.External.start { leanCmd := lean.toString, serverArgs := args,
                                     cwd := some cwd, env := serverEnv lean lakeEnv,
                                     goalTimeoutMs, label, toolchain := serverTc, gate }
    let eng := Engine.External.Nav.extend st (Engine.External.engineOf st)
    let eng := match r with
      | .beam .. => Engine.Beam.extend st eng
      | _ => eng
    -- the libraries of the app: none for the external engine, and the reason on a failed import
    let refusal : Bundled.Refusal := match r with
      | .own => .external
      | _ => .toolchain (ws.toolchain?.getD "")
    let bundled ← Bundled.offerFor (some ws) (all? := some refusal)
    return (← withLinkNote (Bundled.withNotes bundled.refused eng) file,
      { ws? := some ws, toolchainTag? := tag, warning?, route? := some r, bundled })

/-- `info` with `file`'s own check started behind its engine (`checkFile` on a dedicated task)
when `fast` (the engine started from the project record). -/
def withCheck {e : Ideil.Rt.Permit.For} (permit : Ideil.Rt.Permit e)
    (info : ProjectInfo) (ws : Workspace)
    (file : System.FilePath) (fast : Bool) : IO ProjectInfo := do
  if !fast then return info
  let file ← absolutize file
  let t ← IO.asTask (prio := .dedicated) (checkFile permit ws file)
  return { info with check? := some t, checkFile? := some file, provisional := true }

/-- `info` after its engine moved to `file`, a different file of the same workspace. The answer of
`file` itself is judged against the setup of the engine. This occurs immediately when the answer is
cached, else through `checkFile` behind the engine. IDEiL does not change an engine without a
setup (external, outside a project). It also does not change a workspace whose dependencies are
missing (no Lake runs there). -/
def ProjectInfo.recheck {e : Ideil.Rt.Permit.For} (permit : Ideil.Rt.Permit e) (info : ProjectInfo)
    (file : System.FilePath) : IO ProjectInfo := do
  let (some ws, some _) := (info.ws?, info.setup?) | return info
  let file ← absolutize file
  let info := { info with provisional := true }
  if let some r ← cached? ws file then
    return { info with check? := some (Task.pure (.ok r)), checkFile? := some file }
  if !(← missingDeps ws).isEmpty then return { info with check? := none, checkFile? := none }
  withCheck permit info ws file true

/-- True if `doc` is the file `file` in the workspace of `info`: the same path, or another spelling
that leads to the same file (`Ideil.Rt.IO.physicalPath`) from the same workspace. -/
private def ProjectInfo.isFile (info : ProjectInfo) (file doc : System.FilePath) : IO Bool := do
  if doc == file then return true
  return (← Ideil.Rt.IO.physicalPath doc) == (← Ideil.Rt.IO.physicalPath file) &&
    (← engineWorkspace? doc) == info.ws?

/-- The verdict of the finished check of `info` for the document `doc?` of the engine (`judge`
against `info.setup?`). The result is `none` in these cases:

* when the check runs;
* when there is no check;
* when the engine moved on to a different file (the answer is cached for the next start of that
  file).

A check that threw counts as a warning. -/
def ProjectInfo.lateVerdict? (info : ProjectInfo) (doc? : Option System.FilePath) :
    IO (Option LateVerdict) := do
  let (some t, some f, some started) := (info.check?, info.checkFile?, info.setup?) | return none
  if !(← IO.hasFinished t) then return none
  let some doc := doc? | return none
  unless ← info.isFile f doc do return none
  match t.get with
  | .ok late =>
    return some (← judge started (if info.hostsPlugins then late else { late with plugins := #[] }))
  | .error e => return some (.warn s!"lake setup-file: {e}")

/-- The libraries of the app for a file of `ws` whose project gives it the setup `r`
(`Bundled.offerFor`): none on a toolchain other than IDEiL's (the project's own toolchain, or the
one elan picks for it), else each library that the project does not provide itself. -/
def bundledFor (ws : Workspace) (r : SetupResult) : IO Bundled.Offer :=
  match ws.foreignToolchain? with
  | some t => Bundled.offerFor (some ws) (all? := some (.toolchain t))
  | none => Bundled.offerFor (some ws) r.searchPath

/-- The document that a setup belongs to when Lake gives it for the file with the physical path
`doc` in `ws`, and the settings files are `fs`. The toolchain counts too: without a
`lean-toolchain`, no settings file names it. -/
private def setupDocIn (ws : Workspace) (doc : System.FilePath) (fs : Array SettingsFile) :
    Engine.SetupDoc :=
  .file ws.realRoot.toString doc.toString (hash (ws.toolchain?, settingsState fs))

/-- The document that a setup belongs to when Lake gives it now for the file that is opened at
`path` (`Engine.SetupDoc`). The workspace is found from the physical folder that holds the file
(`engineWorkspace?`), as for the engine itself and for workspace trust. Only a symbolic link to a
file is not followed: it is a document of the project that holds the link. The function throws when
a lookup fails, also that of the workspace. A failed search does not make a file loose. -/
def setupDoc (path : System.FilePath) : IO Engine.SetupDoc := do
  let some ws ← engineWorkspace? path
    -- (`engineWorkspace?` gives `none` for a failed search too, and `find?` throws)
    | if (← find? path (toolchain := false)).isNone then return .loose
      throw (IO.userError s!"no workspace found for {path}")
  return setupDocIn ws (← Ideil.Rt.IO.physicalPath path) (← stampOf ws.root)

/-- True if the setup that belongs to `doc` is the setup of the document that is opened at `path`,
now: the same file in the same project, with the settings files and the toolchain that Lake read, or
a loose file that is still outside each project. When a lookup fails, the result is `false`, so an
import that asks is refused. The engines ask it at each import that depends on the settings
(`Engine.Embedded.create`, `Engine.Worker.serve`). -/
def setupServes (doc : Engine.SetupDoc) (path : System.FilePath) : IO Bool := do
  let .ok now ← (setupDoc path).toBaseIO | return false
  return now == doc

-- A record or a path fallback is useful for ordinary diagnostics. Neither can
-- supply the evaluation and cost settings of another file. Keep the restriction
-- across worker restarts and pass only a confirmed document to the import callback.
private def projectOptions (ws : Workspace) (doc : System.FilePath) (r : SetupResult)
    (confirmed : Bool) : IO Lean.LeanOptions := do
  let opts : Lean.LeanOptions ← IO.ofExcept (Lean.Json.parse r.options >>= Lean.fromJson?)
  if confirmed && r.source == "setup-file" then return (setupDocIn ws doc r.stamp).addTo opts
  return Engine.SetupDoc.unconfirmed.addTo (Engine.CadAnswer.workerOptions opts)

-- An editor may keep the embedded engine while moving to another file. Require
-- the new file's complete setup before importing the command on its behalf.
private def embeddedServes (permit : Ideil.Rt.Permit .engine) (ws : Workspace) (r : SetupResult)
    (doc : Engine.SetupDoc) (path : System.FilePath) : IO Bool := do
  let .ok now ← (setupDoc path).toBaseIO | return false
  if now == doc then return true
  let (.file root _ settings, .file root' _ settings') := (doc, now) | return false
  unless root' == root && settings' == settings do return false
  let ask : IO Bool := do
    -- (Lake is asked in the folder `ws.root`: a link there must still lead to the project)
    unless (← Ideil.Rt.IO.physicalPath ws.root) == ws.realRoot do return false
    let next ← runSetupFile permit ws (← lakeFor ws) (← absolutize path) 30000
    return next.warning?.isNone && next.stamp == r.stamp && next.pathModules == r.pathModules &&
      (← judge r next) == .same
  return (← ask.toBaseIO).toOption.getD false

-- The existing stdin preamble carries the imports covered by Lake without a
-- command-line length limit. An empty first group marks an ordinary search
-- path module. The following group contains the expected resolved path.
private def importPreamble (r : SetupResult) :
    Array (String × Array (Array System.FilePath)) :=
  r.importArts ++ r.pathModules.map fun (m, p) => (m, #[#[], #[p]])

/-- An engine that runs Lean inside this process for `file`, with the project's `.olean` roots on
its search path, and the project's info. `goalTimeoutMs` as in `createExternal`. -/
def createEmbedded (permit : Ideil.Rt.Permit .engine) (file : System.FilePath)
    (goalTimeoutMs : Nat := 5000) :
    IO (Engine.Engine × ProjectInfo) := do
  match ← engineWorkspace? file with
  | none =>
    let bundled ← Bundled.offerFor none
    let eng ← Engine.Embedded.create permit goalTimeoutMs
      (searchPath := bundled.searchPathAfter #[]) (rooted := bundled.plugins)
      (options := Engine.SetupDoc.loose.addTo {}) (serves := setupServes)
    return (Bundled.withNotes bundled.refused eng, { bundled })
  | some ws =>
    -- (before the lookup: a link that is moved during it gives a setup that serves no document)
    let doc ← Ideil.Rt.IO.physicalPath file
    let hostsPlugins ← Engine.Embedded.hostsPlugins
    let (r, fast) ← startSetup permit ws file (servePrecompiled := !hostsPlugins)
    let tag := ws.foreignToolchain?.map Workspace.shortToolchain
    -- oleans of another toolchain cannot be imported by this process
    let warning? := match ws.foreignToolchain? with
      | some t =>
        some s!"project toolchain {t} differs from {ideilToolchain}: use --engine external"
      | none => r.warning?
    -- go-to-definition sources: Lake's `LEAN_SRC_PATH`, else root + `.lake/packages/*`
    let srcRoots ← Engine.SrcPath.projectRoots ws.root r.srcPath
    let bundled ← bundledFor ws r
    let eng ← Engine.Embedded.create permit goalTimeoutMs
      (searchPath := bundled.searchPathAfter r.searchPath)
      (dynlibs := r.dynlibs) (srcRoots := srcRoots) (plugins := r.plugins)
      (rooted := bundled.plugins)
      (options := ← projectOptions ws doc r (!fast && warning?.isNone))
      (serves := embeddedServes permit ws r)
      (importArts := Engine.Embedded.importArtsOf (importPreamble r))
    let info : ProjectInfo :=
      { ws? := some ws, toolchainTag? := tag, warning?, setup? := some r, hostsPlugins, bundled,
        provisional := r.source == "cached" }
    return (← withLinkNote (Bundled.withNotes bundled.refused eng) file,
      ← withCheck permit info ws file fast)

/-- The supervised engine for worker `cmd` (`SharedRuntime.workerCommand`), with the command line
`args` of the worker itself, with its `Engine.Supervised.Handle`. The arguments of the launcher come
first. The built-in engine is the
fallback of a shared-runtime worker whose start fails (`SharedRuntime.noteLaunchFailure` gives its
message). IDEiL asks `gate` before each start of a worker (`Supervised.State.gate`), and writes
`preamble` to its standard input before any request (`Supervised.State.preamble`), and ends a
worker that does not read a message within `writeDeadlineMs?` (`Supervised.State.writeDeadlineMs?`).
-/
def startWorker (cmd : Engine.SharedRuntime.WorkerCmd) (args : Array String)
    (goalTimeoutMs : Nat) (gate : IO (Ideil.Rt.Permit .engine))
    (preamble : Array String := #[]) (writeDeadlineMs? : Option Nat := none) :
    IO (Engine.Engine × Engine.Supervised.Handle) :=
  let fallback? := cmd.fallback?.map fun exe =>
    { code := Engine.SharedRuntime.launchFailedCode, exe := exe.toString, args
      onSwitch := fun tail => some <$> Engine.SharedRuntime.noteLaunchFailure tail }
  Engine.Supervised.createWith cmd.exe (cmd.pre ++ args) goalTimeoutMs (env := cmd.env)
    (fallback? := fallback?) (note? := cmd.note?) (gate := gate) (preamble := preamble)
    (writeDeadlineMs? := writeDeadlineMs?)

/-- The embedded engine in a worker process (`Engine.Supervised`). This is the shared-runtime
worker, which loads the plugins of Lake, or the built-in `ideil-engine --serve`
(`Engine.SharedRuntime.workerCommand`). The project is resolved here as in `createEmbedded`. The
worker gets the result as arguments, so it never runs Lake itself.

* `interp`: the worker shows `#eval` results through `Ideil.Rt.Interp` (the setting of the editor,
  or `false` from the CLI).
* `servePrecompiled?`: a later file of a project with precompiled libraries can start from the
  project record. The default is true only for a worker that cannot load plugins (see
  `startSetup`).
* `worker?`: the worker to run instead of the choice of `workerCommand`.
* `gate`: IDEiL asks it before each start of a worker (`Supervised.State.gate`).
* `cad`: a CAD worker (`Engine.Worker.Args.cad`).
* `writeDeadlineMs?`: the worker is ended when a message waits longer for it to read it
  (`Supervised.State.writeDeadlineMs?`).

The result has the worker's handle (`Engine.Supervised.Handle`). Throws when the worker executable
is missing (`Supervised.findWorker`). -/
def createSupervisedWith (permit : Ideil.Rt.Permit .engine) (file : System.FilePath)
    (goalTimeoutMs : Nat := 5000) (interp : Bool := true)
    (servePrecompiled? : Option Bool := none)
    (worker? : Option Engine.SharedRuntime.WorkerCmd := none)
    (gate : IO (Ideil.Rt.Permit .engine) := pure permit) (cad : Bool := false)
    (writeDeadlineMs? : Option Nat := none) :
    IO (Engine.Engine × Engine.Supervised.Handle × ProjectInfo) := do
  let cmd ← match worker? with
    | some w => pure w
    | none => Engine.SharedRuntime.workerCommand
  let base : Engine.Worker.Args := { interp, goalTimeoutMs, cad }
  match ← engineWorkspace? file with
  | none =>
    let bundled ← Bundled.offerFor none
    let args := { base with searchPath := bundled.searchPathAfter #[], rooted := bundled.plugins,
                            options := (Lean.toJson (Engine.SetupDoc.loose.addTo {})).compress }
    let (eng, h) ← startWorker cmd args.toList goalTimeoutMs gate
      (writeDeadlineMs? := writeDeadlineMs?)
    return (Bundled.withNotes bundled.refused eng, h, { bundled })
  | some ws =>
    -- (before the lookup, as in `createEmbedded`)
    let doc ← Ideil.Rt.IO.physicalPath file
    let hostsPlugins := cmd.shared
    let (r, fast) ← if cad then do
        let r ← computeSearchPath permit ws file
        if let some why := r.warning? then throw (IO.userError why)
        pure (r, false)
      else startSetup permit ws file (servePrecompiled := servePrecompiled?.getD !hostsPlugins)
    let tag := ws.foreignToolchain?.map Workspace.shortToolchain
    let warning? := match ws.foreignToolchain? with
      | some t =>
        some s!"project toolchain {t} differs from {ideilToolchain}: use --engine external"
      | none => r.warning?
    let srcRoots ← Engine.SrcPath.projectRoots ws.root r.srcPath
    -- (the build products in Lake's artifact cache go to the worker's stdin, not its command line)
    let arts := Engine.Worker.importArtsLines (importPreamble r)
    let bundled ← bundledFor ws r
    let options := (Lean.toJson (← projectOptions ws doc r (!fast && warning?.isNone))).compress
    let args : Engine.Worker.Args :=
      { base with searchPath := bundled.searchPathAfter r.searchPath, dynlibs := r.dynlibs,
                  srcRoots, plugins := r.plugins, rooted := bundled.plugins, options,
                  importArts := arts.size }
    let (eng, h) ← startWorker cmd args.toList goalTimeoutMs gate (preamble := arts)
      (writeDeadlineMs? := writeDeadlineMs?)
    let info : ProjectInfo :=
      { ws? := some ws, toolchainTag? := tag, warning?, setup? := some r, hostsPlugins, bundled,
        provisional := r.source == "cached" }
    return (← withLinkNote (Bundled.withNotes bundled.refused eng) file, h,
      ← withCheck permit info ws file fast)

/-- `createSupervisedWith` without the handle of the worker. -/
def createSupervised (permit : Ideil.Rt.Permit .engine) (file : System.FilePath)
    (goalTimeoutMs : Nat := 5000) (interp : Bool := true)
    (servePrecompiled? : Option Bool := none)
    (worker? : Option Engine.SharedRuntime.WorkerCmd := none)
    (gate : IO (Ideil.Rt.Permit .engine) := pure permit) : IO (Engine.Engine × ProjectInfo) := do
  let (eng, _, info) ← createSupervisedWith permit file goalTimeoutMs interp servePrecompiled?
    worker? gate
  return (eng, info)

/-- The CAD worker of `file`: `createSupervisedWith` with `cad` (`Engine.Worker.Args.cad`) and no
`#eval` display, with its handle. IDEiL asks `gate` before each start of the worker, and ends the
worker when a message waits longer than `writeDeadlineMs` for it to read it. -/
def createCadWorker (permit : Ideil.Rt.Permit .engine) (file : System.FilePath)
    (goalTimeoutMs : Nat) (gate : IO (Ideil.Rt.Permit .engine)) (writeDeadlineMs : Nat) :
    IO (Engine.Engine × Engine.Supervised.Handle × ProjectInfo) :=
  createSupervisedWith permit file goalTimeoutMs (interp := false) (gate := gate) (cad := true)
    (writeDeadlineMs? := some writeDeadlineMs)

end Ideil.Project
