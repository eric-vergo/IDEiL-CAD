/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.Rt.Permit
import Ideil.Project.Setup
import Ideil.Rt.IO
import Ideil.Project.BlueprintCache
import Ideil.Project.BuildLake

/-!
# `lake build` runner

Runs the `lake` of the workspace toolchain in the project root as a background process, or the
app's private Lake when a module of a plain build needs it (`Ideil.Project.buildLake`). It
collects the output for the Build panel and the blueprint commands. A `Run` is a handle on one such
process. The UI thread reads it with `Run.snapshot` from `Hooks.poll`, which only reads refs and
never blocks.

## Main definitions

* `start`, `startWith`: start `lake build` (or any `lake <sub>`) and return immediately. Two
  background tasks add stdout and stderr lines to one ref when they arrive. A third task waits for
  the exit code.
* `Run.cancel`: ends a run and its descendants.
* `parseLocation`, `parseOutput`: the `file:line:col` diagnostics of the output.
* `startBlueprint`: a blueprint build, one-shot or through a resident session.
* `finishedSummary`, `lastErrorLine?`: the status line of a finished run. A failure without a
  parsed error quotes its last error line.

## Implementation notes

`parseLocation` recognizes two forms:

* `error: Path/File.lean:6:8: msg` (the log prefix of Lake);
* `Path/File.lean:6:8: error: msg` (plain `lean`).

`BuildKind.blueprint` is `lake exe vbp build --verbose`. `.blueprintServe` is the same with
`--serve`. The embedded preview server prints `Preview URL: http://127.0.0.1:<port>/`, which IDEiL
keeps in `Run.url`. `Run.cancel` ends a run and its descendants with SIGTERM, then SIGKILL 300 ms
later. The exit code is 130, and the last line is `cancelled`.

## References

* `docs/design/blueprint.md`: the idle timeout of the resident session.
-/

namespace Ideil.Project

/-- A `file:line:col` diagnostic found in build output. -/
structure BuildError where
  /-- Path as printed (relative to the workspace root unless absolute). -/
  file : String
  /-- 1-based line, as printed. -/
  line : Nat
  /-- 1-based column, as printed. -/
  col : Nat
  /-- `true` for an `error`, `false` for a `warning`. -/
  isError : Bool
  /-- The text after the severity and the location. -/
  message : String
  /-- Index of the output line it came from. -/
  outLine : Nat
  deriving Repr, Inhabited, BEq

private def natPrefix (s : String) : Option (Nat × String) :=
  let ds := s.takeWhile Char.isDigit |>.toString
  if ds.isEmpty then none else some (ds.toNat!, (s.drop ds.length).toString)

/-- `PATH.lean:L:C: REST` at the start of `s`. -/
private def locPrefix (s : String) : Option (String × Nat × Nat × String) := do
  -- the path ends at the first ".lean:" followed by digits
  let parts := s.splitOn ".lean:"
  guard (parts.length ≥ 2)
  let file := parts[0]! ++ ".lean"
  let rest := ".lean:".intercalate (parts.drop 1)
  let (line, rest) ← natPrefix rest
  guard (rest.startsWith ":")
  let (col, rest) ← natPrefix (rest.drop 1).toString
  guard (rest.startsWith ":")
  guard (!file.contains ' ')
  return (file, line, col, (rest.drop 1).trimAscii.toString)

/-- Recognizes one line of build output. -/
def parseLocation (outLine : Nat) (l : String) : Option BuildError := do
  let l := l.trimAscii.toString
  for (pfx, isError) in [("error: ", true), ("warning: ", false)] do
    if l.startsWith pfx then
      if let some (file, line, col, msg) := locPrefix (l.drop pfx.length).toString then
        return { file, line, col, isError, message := msg, outLine }
  let (file, line, col, rest) ← locPrefix l
  if rest.startsWith "error:" then
    return { file, line, col, isError := true, message := (rest.drop 6).trimAscii.toString,
             outLine }
  if rest.startsWith "warning:" then
    return { file, line, col, isError := false, message := (rest.drop 8).trimAscii.toString,
             outLine }
  none

/-- The diagnostics (`parseLocation`) of an output, in order. `outLine` is the 0-based index of the
line that each diagnostic came from. -/
def parseOutput (lines : Array String) : Array BuildError := Id.run do
  let mut out := #[]
  for h : i in [0:lines.size] do
    if let some e := parseLocation i lines[i] then out := out.push e
  return out

/-- Strip ANSI escape sequences and carriage-return progress redraws. -/
def cleanLine (s : String) : String := Id.run do
  let s := match (s.splitOn "\r").getLast? with | some t => t | none => s
  let mut out := ""
  let mut esc := false
  for c in s.toList do
    if esc then
      if c.isAlpha then esc := false
    else if c == '\x1b' then esc := true
    else if c == '\t' then out := out ++ "  "
    else if c.toNat ≥ 0x20 then out := out.push c
  return out

/-! ## Build kinds and the blueprint's output -/

/-- What a `Run` runs: `lake build`, `lake exe vbp build --verbose`, or the same with `--serve`. -/
inductive BuildKind
  /-- `lake build`. -/
  | lake
  /-- `lake exe vbp build --verbose`. -/
  | blueprint
  /-- `lake exe vbp build --verbose --serve`: the build, then the preview server. -/
  | blueprintServe
  deriving Repr, BEq, Inhabited

/-- The `lake` arguments of a kind. -/
def vbpArgs : BuildKind → Array String
  | .lake => #["build", "--no-ansi"]
  | .blueprint => #["exe", "vbp", "build", "--verbose"]
  | .blueprintServe => #["exe", "vbp", "build", "--verbose", "--serve"]

/-- `Preview URL: http://127.0.0.1:8123/` → the URL (trimmed, and all text after a space dropped).
-/
def parsePreviewUrl? (line : String) : Option String :=
  let l := (cleanLine line).trimAscii.toString
  let key := "Preview URL:"
  if !l.startsWith key then none else
  let rest := ((l.drop key.length).trimAscii.toString.splitOn " ").headD ""
  if rest.startsWith "http://" || rest.startsWith "https://" then some rest else none

/-- The port of a preview URL (`http://127.0.0.1:8123/` → `8123`). -/
def previewPort? (url : String) : Option Nat :=
  match url.splitOn "://" with
  | [_, rest] =>
    let host := (rest.splitOn "/").headD ""
    match host.splitOn ":" with
    | [_, p] => p.toNat?
    | _ => none
  | _ => none

/-- True if `line` is a `vbp build --verbose` progress line: `Blueprint: starting …` / `Blueprint:
finished … in Nms` (shown dimmed in the Build panel). -/
def isBlueprintProgress (line : String) : Bool :=
  let l := line.trimAscii.toString
  l.startsWith "Blueprint: starting" || l.startsWith "Blueprint: finished" ||
    l.startsWith "Blueprint: building" || l.startsWith "Blueprint: writing" ||
    l.startsWith "Blueprint: skipping" || l.startsWith "vbp resident:"

/-- `parseOutput` for a run of `kind`: a blueprint run's progress lines
(`isBlueprintProgress`) are never diagnostics, whatever they mention. -/
def parseOutputFor (kind : BuildKind) (lines : Array String) : Array BuildError :=
  if kind == .lake then parseOutput lines
  else (parseOutput lines).filter fun e => !isBlueprintProgress (lines.getD e.outLine "")

/-! ## The status line -/

/-- The longest error line `finishedSummary` quotes (longer ones are cut with `…`). -/
def summaryLineMax : Nat := 120

/-- The end of the line that tells why the app's private Lake runs a build. -/
def appLakeNote : String := "so IDEiL's own Lake runs this build"

/-- The line that the summary of a failed run quotes when its output has no parsed error. The rules
are these, in order:

* the last line that starts with `error:` (the form of Lake and `lean`);
* the closing `error: build failed` of Lake, only when there is no other such line;
* else the last line that is not empty, not the command (`$ …`) or the reason for it (`appLakeNote`)
  and not a blueprint progress line.

The line is cut to `summaryLineMax` characters. -/
def lastErrorLine? (lines : Array String) : Option String := Id.run do
  let ls : Array String := lines.map (fun l => (cleanLine l).trimAscii.toString)
  let errs := ls.filter (·.startsWith "error:")
  let pick : Option String := match (errs.filter (· != "error: build failed")).back? with
    | some l => some l
    | none => errs.back?.orElse fun _ =>
      (ls.filter fun (l : String) => !l.isEmpty && !l.startsWith "$ " && !l.endsWith appLakeNote &&
        !isBlueprintProgress l).back?
  return pick.map fun (l : String) =>
    if l.length ≤ summaryLineMax then l else (l.take (summaryLineMax - 1)).toString ++ "…"

/-- The summary of a finished run (the header of the Build panel, and the message line when the run
ends): `exit 0 in 2.1 s, 0 errors`. If the output of a failed run has no parsed error, the summary
quotes its last error line (`lastErrorLine?`) instead of `0 errors`:
`exit 1 in 0.4 s: error: unknown executable vbp`. -/
def finishedSummary (exit : UInt32) (secs : String) (nErr : Nat) (lines : Array String) :
    String :=
  let head := s!"exit {exit} in {secs}"
  if exit != 0 && nErr == 0 then
    match lastErrorLine? lines with
    | some l => s!"{head}: {l}"
    | none => s!"{head}, 0 errors"
  else s!"{head}, {if nErr == 1 then "1 error" else s!"{nErr} errors"}"

/-- The state of a `Run` at one moment, as `Run.snapshot` reads it. -/
structure Snapshot where
  /-- The output lines so far (ANSI sequences removed), stdout and stderr interleaved. -/
  lines : Array String
  /-- The exit code after the run is finished (`none` when it runs). -/
  exitCode? : Option UInt32
  /-- Milliseconds after the start. After the run is finished, this is its duration. -/
  elapsedMs : Nat
  /-- The preview URL after the server printed it (`.blueprintServe`). -/
  url? : Option String := none
  deriving Inhabited

/-- A `lake` run in a workspace root: the refs its background tasks fill and the UI reads. -/
structure Run where
  /-- The workspace root the run's process works in. -/
  root : System.FilePath
  /-- What runs. -/
  kind : BuildKind := .lake
  /-- The output lines until now. The pump tasks add to them. -/
  lines : IO.Ref (Array String)
  /-- The exit code, `none` when the run continues. The waiter task sets it one time. -/
  exitCode : IO.Ref (Option UInt32)
  /-- `Rt.IO.monoMs` at the start. -/
  startMs : Nat
  /-- `Rt.IO.monoMs` at the end (0 until the run has finished). -/
  endMs : IO.Ref Nat
  /-- The immediate `lake` child. A queued build keeps its child in `deferred?`. -/
  child? : Option Ideil.Rt.IO.Child := none
  /-- For a build that starts later, off the UI thread (it chooses its Lake first, or waits behind
  manifest creation), the child to cancel once it starts. -/
  deferred? : Option (IO.Ref (Option Ideil.Rt.IO.Child)) := none
  /-- The `Preview URL` after it is printed. -/
  url : IO.Ref (Option String)
  /-- True if `cancel` was called (the waiter reports exit 130 and `cancelled`). -/
  cancelled : IO.Ref Bool

namespace Run

/-- The current `Snapshot` of the run. It only reads refs, so the UI thread can call it. -/
def snapshot (r : Run) : IO Snapshot := do
  let code ← r.exitCode.get
  let now ← Ideil.Rt.IO.monoMs
  let stop ← if code.isSome then r.endMs.get else pure now
  return { lines := ← r.lines.get, exitCode? := code, elapsedMs := stop - r.startMs,
           url? := ← r.url.get }

/-- True if the run is not finished (no exit code). -/
def running (r : Run) : IO Bool := return (← r.exitCode.get).isNone

/-- A finished synthetic run that only shows `lines` (no process). -/
def message (root : System.FilePath) (lines : Array String) (kind : BuildKind := .lake)
    (code : UInt32 := 1) : IO Run := do
  let now ← Ideil.Rt.IO.monoMs
  return { root, kind, lines := ← IO.mkRef lines, exitCode := ← IO.mkRef (some code),
           startMs := now, endMs := ← IO.mkRef now, url := ← IO.mkRef none,
           cancelled := ← IO.mkRef false }

/-- SIGSTOP / SIGCONT numbers (macOS 17 / 19, Linux 19 / 18). -/
private def sigStop : UInt32 := if System.Platform.isOSX then 17 else 19
private def sigCont : UInt32 := if System.Platform.isOSX then 19 else 18

/-- Ends the run, in a task (the UI thread never waits). These are the steps:

1. The child is stopped first (SIGSTOP), so that it cannot fork when IDEiL lists its tree.
2. Its descendants (`lake` → `vbp` → the preview server, `Rt.IO.descendants`) and the child get
   SIGTERM, then SIGCONT, so that the child handles it.
3. 300 ms later, each process that is still alive gets SIGKILL.

The waiter task then reports exit 130 and adds `cancelled`. -/
def cancel (r : Run) : IO Unit := do
  if (← r.exitCode.get).isSome then return
  r.cancelled.set true
  -- Take a deferred child only once, even if cancellation races with its publication.
  let child? ← match r.deferred? with
    | some slot => slot.modifyGet fun c => (c, none)
    | none => pure r.child?
  let some c := child? | return
  try c.kill sigStop catch _ => pure ()
  let kids ← try Ideil.Rt.IO.descendants c.pid.toNat catch _ => pure #[]
  if (← IO.getEnv "IDEIL_BUILD_TRACE").isSome then  -- what the cancel found (stderr)
    IO.eprintln s!"build cancel: child {c.pid} descendants {kids} at {← Ideil.Rt.IO.monoMs}"
  Ideil.Rt.IO.killAll kids 15
  try c.kill 15 catch _ => pure ()
  try c.kill sigCont catch _ => pure ()
  let _ ← IO.asTask (prio := .dedicated) do
    IO.sleep 300
    if (← r.exitCode.get).isNone then
      Ideil.Rt.IO.killAll kids 9
      try c.kill 9 catch _ => pure ()

end Run

private partial def pump (r : Ideil.Rt.IO.LineReader) (lines : IO.Ref (Array String))
    (url : IO.Ref (Option String)) : IO Unit := do
  let some l ← r.next | return
  let l := cleanLine (l.trimAsciiEnd.toString)
  if let some u := parsePreviewUrl? l then url.set (some u)
  lines.modify (·.push l)
  pump r lines url

/-- Pump a pipe into `lines` until EOF, then close it. -/
private def pumpFd (fd? : Option Ideil.Rt.IO.Fd) (lines : IO.Ref (Array String))
    (url : IO.Ref (Option String)) : IO Unit := do
  let some fd := fd? | return
  try pump (← Ideil.Rt.IO.LineReader.new fd) lines url finally fd.close

/-- The class at which a build runs, with all the processes that it starts. A build that IDEiL
starts by itself (`byHand` false: a rebuild on save) is clamped at utility. Thus the worker of the
active file and the editor keep the performance cores, and the build fills the others
(`Ideil.Rt.Qos`). A build that the user started (`byHand`: the Build commands, F7) runs at the
normal priority, as a build typed in a terminal does. -/
def buildQos (byHand : Bool) : Ideil.Rt.IO.SpawnQos := if byHand then .inherit else .utility

/-- The generator's variable for the file that records the exports a kernel replay accepted. -/
def replayRecordVar : String := "VERSO_BLUEPRINT_KERNEL_REPLAY_RECORD"

/-- The file name of the record of exports both of a kernel replay's checkers accepted (the
generator's own name for it, `kernel-replay-checkers.json`). -/
def replayRecordName : String := "kernel-replay-checkers.json"

/-- The generator's variables that name the programs its kernel replay runs as `con-leche` and
`con-ron`, and its switch of the replay (`off`). -/
def replayCheckerVars : Array String :=
  #["VERSO_BLUEPRINT_CON_LECHE", "VERSO_BLUEPRINT_CON_RON", "VERSO_BLUEPRINT_KERNEL_CHECKER"]

/-- The values of `replayCheckerVars` that a generator started by IDEiL gets. In the product, IDEiL
removes each variable from the environment that the generator inherits. Thus the environment that
IDEiL started with cannot choose the checkers behind the "proved" of a site. The generator runs
those of the Lean installation of the project (the `bin` of `LEAN_SYSROOT`). In the test build,
each variable takes the value of its test hook (`siteConLeche`, `siteConRon`,
`siteKernelChecker`). IDEiL removes it when the hook is unset. These are the stand-in checkers of
the replay flows. -/
def replayCheckerEnv : IO (Array (String × Option String)) := do
  let hooks := #[Ideil.Rt.TestHooks.Hook.siteConLeche, .siteConRon, .siteKernelChecker]
  (replayCheckerVars.zip hooks).mapM fun (var, h) => return (var, ← Ideil.Rt.TestHooks.get h)

/-- The environment that a blueprint build adds. The record of the kernel replay of the generator is
kept in the blueprint cache of IDEiL (`BlueprintCache.dir`, `replayRecordName`). When that cache
is off, the record is kept nowhere (an empty value: no record). Thus a build that IDEiL starts
writes no file of the generator into the cache folder of the user. It also reads no record that
the environment names. The checker variables are those of `replayCheckerEnv`. -/
def replayRecordEnv : IO (Array (String × Option String)) := do
  let file := (← BlueprintCache.dir).map (· / replayRecordName)
  return #[(replayRecordVar, some ((file.map (·.toString)).getD ""))] ++ (← replayCheckerEnv)

/-- End `r` with `code` (and `line`, if any) unless it already ended. -/
private def finishRun (r : Run) (code : UInt32) (line? : Option String := none) : IO Unit := do
  if (← r.exitCode.get).isSome then return
  if let some l := line? then r.lines.modify (·.push l)
  let cancelled ← r.cancelled.get
  if cancelled then r.lines.modify (·.push "cancelled")
  r.endMs.set (← Ideil.Rt.IO.monoMs)
  r.exitCode.set (some (if cancelled then 130 else code))

/-- Start a build with permission to use the manifest, and release it when Lake exits. `lake` is the
Lake of the project's toolchain, which `cfg` runs, or for which it runs the app's. -/
private def launchBuild {e : Ideil.Rt.Permit.For} (permit : Ideil.Rt.Permit e)
    (ws : Workspace) (r : Run) (lake : System.FilePath) (cfg : Ideil.Rt.IO.SpawnArgs)
    (release : IO Unit) : IO Run := do
  if r.kind == .lake then
    if let some why ← lakeRequestProblem? permit ws lake (build := true) then
      release
      finishRun r 1 (some why)
      return r
    if ← r.cancelled.get then
      release
      finishRun r 130
      return r
  let child ← try permit.spawn cfg catch err =>
    release
    finishRun r 127 (some s!"cannot run {cfg.cmd}: {err}")
    return r
  if let some slot := r.deferred? then
    slot.set (some child)
    if ← r.cancelled.get then r.cancel
  let outT ← IO.asTask (prio := .dedicated) (pumpFd child.stdout? r.lines r.url)
  let errT ← IO.asTask (prio := .dedicated) (pumpFd child.stderr? r.lines r.url)
  let _ ← IO.asTask (prio := .dedicated) do
    let code ← try child.wait catch _ => pure 255
    release
    -- Drain the pipes before reporting the end.
    let _ ← IO.wait outT
    let _ ← IO.wait errT
    if r.kind == .lake && code == 0 then
      if let some why ← lakeRequestProblem? permit ws lake (build := true) then
        return ← finishRun r 1 (some why)
    finishRun r code
  return { r with child? := some child }

/-- `cfg`, which runs `lake build` with the Lake of the project's toolchain at `lake`, with the Lake
that the build needs (`buildLake`). The output of `r` gets the reason and the command of the app's
private Lake, or why that one cannot run. -/
private def withBuildLake (ws : Workspace) (r : Run) (lake : System.FilePath)
    (cfg : Ideil.Rt.IO.SpawnArgs) : IO Ideil.Rt.IO.SpawnArgs := do
  let targets := (cfg.args.extract 1 cfg.args.size).filter (!·.startsWith "-")
  match ← buildLake ws lake targets with
  | .toolchain => return cfg
  | .short why =>
    r.lines.modify (·.push why)
    return cfg
  | .app driver tool why =>
    let args := #["--lake", tool.toString] ++ cfg.args
    r.lines.modify (· ++ #[s!"{why}, {appLakeNote}",
      s!"$ {" ".intercalate (driver.toString :: args.toList)}"])
    return { cfg with cmd := driver.toString, args }

/-- Start a build off the UI thread. With `choose`, find out first which Lake it needs
(`withBuildLake`). Wait while another Lake command creates the first manifest. The user can cancel
the request or remove trust before it starts. -/
private def queuedBuild {e : Ideil.Rt.Permit.For} (permit : Ideil.Rt.Permit e)
    (ws : Workspace) (r : Run) (lake : System.FilePath) (cfg : Ideil.Rt.IO.SpawnArgs)
    (choose : Bool) : IO Unit := do
  try
    let cfg ← if choose then withBuildLake ws r lake cfg else pure cfg
    repeat
      if ← r.cancelled.get then return ← finishRun r 130
      if let some why ← permit.stillHeld then return ← finishRun r 1 (some why)
      if let some release ← tryLakeStart ws (probe := true) then
        discard <| launchBuild permit ws r lake cfg release
        return
      IO.sleep 20
  catch err =>
    finishRun r 1 (some (toString err))

/-- Start `<binDir>/lake <sub>` in the workspace root as a run of `kind`, at `buildQos byHand`, in
a process group that ends with the editor (`Ideil.Rt.IO.SpawnArgs.ownGroup`). The environment
selects the project toolchain. A blueprint build also gets `replayRecordEnv`. In an installed app
with libraries, a `lake build` runs the app's private Lake when it needs it (`buildLake`). -/
def startWith {e : Ideil.Rt.Permit.For} (permit : Ideil.Rt.Permit e)
    (ws : Workspace) (kind : BuildKind) (sub : Array String) (byHand : Bool := true) :
    IO Run := do
  -- a malformed or missing toolchain: the reason, and no build with another toolchain
  if let some why ← ws.toolchainProblem? then
    return ← Run.message ws.root #[s!"$ lake {" ".intercalate sub.toList}".trimAscii.toString, why]
      kind
  let lake := (← binDir (some ws)) / "lake"
  let lines ← IO.mkRef #[s!"$ lake {" ".intercalate sub.toList}".trimAscii.toString]
  let exitCode ← IO.mkRef none
  let endMs ← IO.mkRef 0
  let url ← IO.mkRef none
  let cancelled ← IO.mkRef false
  let startMs ← Ideil.Rt.IO.monoMs
  let extra ← if kind == .lake then pure #[] else replayRecordEnv
  let env := toolchainEnvFor lake ++ extra
  let r : Run := { root := ws.root, kind, lines, exitCode, startMs, endMs, url, cancelled }
  let cfg : Ideil.Rt.IO.SpawnArgs :=
    { cmd := lake.toString, args := sub, cwd := some ws.root, env
      stdin := .null, stdout := .piped, stderr := .piped, qos := buildQos byHand,
      ownGroup := true }
  if kind != .lake then return ← launchBuild permit ws r lake cfg (pure ())
  let choose ← canPrepareLake
  unless choose do
    let release? ← try tryLakeStart ws catch err =>
      finishRun r 1 (some (toString err))
      return r
    if let some release := release? then return ← launchBuild permit ws r lake cfg release
  let r := { r with deferred? := some (← IO.mkRef none) }
  let _ ← IO.asTask (prio := .dedicated) (queuedBuild permit ws r lake cfg choose)
  return r

/-- Start `lake build` (extra `args` appended: the names of targets, or options that begin with `-`)
in the workspace root, at the normal priority (`byHand`, the default: F7) or clamped at utility. -/
def start {e : Ideil.Rt.Permit.For} (permit : Ideil.Rt.Permit e)
    (ws : Workspace) (args : Array String := #[]) (byHand : Bool := true) : IO Run :=
  startWith permit ws .lake (vbpArgs .lake ++ args) byHand

/-! ## Resident blueprint builds

A project whose VersoBlueprint has `vbp build --resident` (`BlueprintCache.residentAvailable`)
builds through one long-lived `lake exe vbp build --verbose [flags] --resident` for each
workspace. The session builds one time when it starts. Then it builds one time for each request
line written to its stdin (`build`, or `build --full` for Rebuild (force)). Each build that it
serves ends with a line `vbp resident: done exit=<n> mode=<full|chapters|unchanged> ms=<t>
chapters=<…>`. When only included chapters changed, the session elaborates them in its process.
This takes seconds, instead of a full Lake rebuild. All other changes go through Lake. Its output
is byte-identical to `vbp build` (the MANUAL of verso-blueprint, "Resident builds").

`startBlueprint` keeps the interface of a one-shot run. It returns a `Run` that collects the lines
of that one request and ends at its `done` line. Thus the bridge (freshness, page reloads, cancel)
is the same for both. A session can end because of a cancel, a crash, or `vbp resident: restart`
after a lakefile change. Then the next request starts it again. Only one session runs at a time.
A request for a different workspace ends the previous session. When IDEiL quits, it closes the
stdin of the session, which ends the session. -/

/-- The `done` line of a resident build. -/
structure ResidentDone where
  /-- The exit code of the build. -/
  exit : UInt32
  /-- How the session built. The values are these:
  * `full`: a Lake build and a reload;
  * `chapters`: the changed chapters elaborated in the session;
  * `unchanged`: nothing changed, and the generator ran again;
  * `prepare`: the reply to a `prepare` hint, which builds nothing. -/
  mode : String
  /-- The build time the session reports, in milliseconds. -/
  ms : Nat
  /-- The chapter modules that it elaborated again (for `prepare`, the one that it prepared). The
  list is empty when it names none. -/
  chapters : Array String
  deriving Repr, BEq, Inhabited

/-- `vbp resident: done exit=0 mode=chapters ms=2230 chapters=A.B,C` → its fields. -/
def parseResidentDone? (line : String) : Option ResidentDone := do
  let l := (cleanLine line).trimAscii.toString
  let key := "vbp resident: done "
  guard (l.startsWith key)
  let fields := ((l.drop key.length).toString.splitOn " ").filterMap fun f =>
    match f.splitOn "=" with
    | k :: v => some (k, "=".intercalate v)
    | [] => none
  let get (k : String) : Option String := (fields.find? (·.1 == k)).map (·.2)
  let exit ← (← get "exit").toNat?
  return { exit := exit.toUInt32, mode := (get "mode").getD "",
           ms := ((get "ms").bind String.toNat?).getD 0,
           chapters := ((get "chapters").getD "").splitOn "," |>.filter (!·.isEmpty) |>.toArray }

/-- True if `line` is `vbp resident: restart (…)`: the session ended because the workspace
configuration changed. -/
def isResidentRestart (line : String) : Bool :=
  (cleanLine line).trimAscii.toString.startsWith "vbp resident: restart"

/-- The `lake` arguments that start a session. -/
def residentArgs (flags : Array String) : Array String :=
  vbpArgs .blueprint ++ flags ++ #["--resident"]

/-- The request line for one build (`full`: Lake builds the generator's imports first). -/
def residentRequest (full : Bool) : String :=
  if full then "build --full" else "build"

/-- A session that runs. -/
structure ResidentSession where
  /-- The workspace root the session builds. -/
  root : System.FilePath
  /-- The `lake` arguments it was started with. -/
  args : Array String
  /-- The `lake` executable it runs. -/
  lake : System.FilePath
  /-- The process. The session owns it (`stopResident` and the idle watchdog kill it). -/
  child : Ideil.Rt.IO.Child
  /-- The request that the session serves now. Its run receives the lines of the session until its
`done` line. -/
  current : IO.Ref (Option Run)
  /-- True if the session printed `vbp resident: restart`. -/
  restarting : IO.Ref Bool
  /-- True if the process still runs. -/
  alive : IO.Ref Bool
  /-- When the session last served a request or a hint (`monoMs`): the idle timeout's clock. -/
  lastUse : IO.Ref Nat
  /-- This session's number (the idle watchdog stops only its own session). -/
  id : Nat
  /-- True if its stdin was closed. IDEiL closes it only one time. A second `close` of the number
  can hit the pipe of the next session, which uses the same number again. -/
  inClosed : IO.Ref Bool
  /-- The class it was started at (`buildQos`): the normal priority when a build the user started
  spawned it. -/
  qos : Ideil.Rt.IO.SpawnQos := .utility

/-- The session (at most one). -/
initialize residentSession : IO.Ref (Option ResidentSession) ← IO.mkRef none

/-- Sessions started so far (`ResidentSession.id`). -/
initialize residentCount : IO.Ref Nat ← IO.mkRef 0

/-- Tests: the idle timeout in ms (`some none`: none), instead of that of the environment. -/
initialize residentIdleTest : IO.Ref (Option (Option Nat)) ← IO.mkRef none

/-- The time (ms) that an idle session lives: `IDEIL_BLUEPRINT_RESIDENT_IDLE=<minutes>` (default
20). `off` keeps it until IDEiL quits or builds a different workspace. A session holds the
generator and the environments of its chapters (about 6.5 GB on Rokicki). Thus it ends when
nothing asked it anything for that time. The next build starts a new session. -/
def residentIdleMs : IO (Option Nat) := do
  if let some t ← residentIdleTest.get then return t
  match (← IO.getEnv "IDEIL_BLUEPRINT_RESIDENT_IDLE").map (·.trimAscii.toString) with
  | some "off" => return none
  | some v => return some ((v.toNat?.getD 20) * 60_000)
  | none => return some (20 * 60_000)

/-- A fresh run for one request (no process of its own: the session's child, for `cancel`). -/
private def requestRun (root : System.FilePath) (first : String)
    (child? : Option Ideil.Rt.IO.Child) : IO Run := do
  return { root, kind := .blueprint, lines := ← IO.mkRef #[first], exitCode := ← IO.mkRef none,
           startMs := ← Ideil.Rt.IO.monoMs, endMs := ← IO.mkRef 0, child?, url := ← IO.mkRef none,
           cancelled := ← IO.mkRef false }

/-- One line of the output of the session goes to the current run. A `done` line ends that run. -/
private def residentLine (s : ResidentSession) (raw : String) : IO Unit := do
  let l := cleanLine raw.trimAsciiEnd.toString
  if isResidentRestart l then s.restarting.set true
  -- a `prepare` hint's reply is not a build's end
  if (parseResidentDone? l).any (·.mode == "prepare") then return
  let some r ← s.current.get | return
  r.lines.modify (·.push l)
  if let some d := parseResidentDone? l then
    s.current.set none
    s.lastUse.set (← Ideil.Rt.IO.monoMs)
    finishRun r d.exit

private partial def residentPump (s : ResidentSession) (rd : Ideil.Rt.IO.LineReader) :
    IO Unit := do
  let some l ← rd.next | return
  residentLine s l
  residentPump s rd

/-- Closes the stdin of session `s`, one time. -/
private def closeIn (s : ResidentSession) : IO Unit := do
  if ← s.inClosed.modifyGet fun c => (c, true) then return
  if let some stdin := s.child.stdin? then try stdin.close catch _ => pure ()

/-- Examines session `s` every 10 s (or a quarter of `idle`, if that is shorter) until it ends. If
the session was idle for `idle` ms (no request runs, none sent), it is stopped. This occurs only if
it is still the current session. -/
private partial def residentWatch (s : ResidentSession) (idle : Nat) : IO Unit := do
  IO.sleep (min 10_000 (max 100 (idle / 4))).toUInt32
  if !(← s.alive.get) then return
  let now ← Ideil.Rt.IO.monoMs
  if (← s.current.get).isNone && now ≥ (← s.lastUse.get) + idle then
    let cur ← residentSession.get
    if cur.any (·.id == s.id) then
      -- the session is taken off first, before its process ends: a build asked for in between
      -- then starts a new session instead of being sent to one that is ending. The old process
      -- is idle (no request runs), and a replaced session (`stopResident`) ends the same way
      residentSession.set none
      closeIn s
      try s.child.kill 15 catch _ => pure ()
    return
  residentWatch s idle

/-- Start a session whose first build is `r`'s, at `qos`, in a process group that ends with the
editor (`Ideil.Rt.IO.SpawnArgs.ownGroup`). -/
partial def spawnResident {e : Ideil.Rt.Permit.For} (permit : Ideil.Rt.Permit e)
    (root lake : System.FilePath) (args : Array String) (r : Run)
    (qos : Ideil.Rt.IO.SpawnQos := buildQos false) : IO (Option ResidentSession) := do
  let env := toolchainEnvFor lake ++ (← replayRecordEnv)
  let child ← try
      some <$> permit.spawn {
        cmd := lake.toString, args, cwd := some root, env
        stdin := .piped, stdout := .piped, stderr := .piped, qos, ownGroup := true }
    catch e =>
      finishRun r 127 s!"cannot run {lake}: {e}"
      pure none
  let some child := child | return none
  let current ← IO.mkRef (some { r with child? := some child })
  let restarting ← IO.mkRef false
  let alive ← IO.mkRef true
  let lastUse ← IO.mkRef (← Ideil.Rt.IO.monoMs)
  let id ← residentCount.modifyGet fun n => (n + 1, n + 1)
  let inClosed ← IO.mkRef false
  let s : ResidentSession :=
    { root, args, lake, child, current, restarting, alive, lastUse, id, inClosed, qos }
  residentSession.set (some s)
  -- the idle timeout: a watchdog that ends this session after `residentIdleMs` without a request
  if let some idle ← residentIdleMs then
    let _ ← IO.asTask (prio := .dedicated) (residentWatch s idle)
  let pumpOf (fd? : Option Ideil.Rt.IO.Fd) : IO Unit := do
    let some fd := fd? | return
    try residentPump s (← Ideil.Rt.IO.LineReader.new fd) finally fd.close
  let outT ← IO.asTask (prio := .dedicated) (pumpOf child.stdout?)
  let errT ← IO.asTask (prio := .dedicated) (pumpOf child.stderr?)
  let _ ← IO.asTask (prio := .dedicated) do
    let code ← try child.wait catch _ => pure 255
    let _ ← IO.wait outT
    let _ ← IO.wait errT
    s.alive.set false
    closeIn s
    let pending ← s.current.get
    s.current.set none
    if let some p := pending then
      if (← s.restarting.get) && !(← p.cancelled.get) then
        -- the workspace configuration changed: a new session builds this request
        p.lines.modify (·.push s!"$ lake {" ".intercalate args.toList}")
        discard <| spawnResident permit root lake args p qos
      else
        finishRun p (if code == 0 then 1 else code) "the resident blueprint build ended"
  return some s

/-- Ends the session (if there is one) and all the processes that it started, as the cancel of a
build does (`Ideil.Rt.IO.termTree`). The tree is stopped, each member gets SIGTERM, and SIGKILL
300 ms later. This occurs in a task, so the caller never waits. The children of a replaced session
(a `lake build`, its `lean` processes) do not continue to run. -/
def stopResident : IO Unit := do
  let some s ← residentSession.get | return
  residentSession.set none
  closeIn s
  let pid := s.child.pid.toNat
  discard <| IO.asTask (prio := .dedicated) (Ideil.Rt.IO.termTree pid)

/-- A request to the session of `root`, started as `lake <args>`. IDEiL starts a new session when
there is none, when it ended, or when it belongs to a different workspace. A build that the user
started (`byHand`) must have a session at the normal priority. Thus IDEiL replaces a session that
an automatic build started at utility, because a session cannot be raised after its start
(`Ideil.Rt.Qos`). An automatic build uses the session that is live. -/
def startResidentBuild {e : Ideil.Rt.Permit.For} (permit : Ideil.Rt.Permit e)
    (root lake : System.FilePath) (args : Array String) (full : Bool)
    (byHand : Bool := true) : IO (Run × String) := do
  let qos := buildQos byHand
  let live ← match ← residentSession.get with
    | some s => do
      if s.root == root && s.args == args && (← s.alive.get) && (← s.current.get).isNone &&
          (!byHand || s.qos == qos) then
        pure (some s)
      else
        stopResident
        pure none
    | none => pure none
  match live with
  | some s =>
    let r ← requestRun root s!"$ vbp resident ‹{residentRequest full}›" (some s.child)
    s.current.set (some r)
    s.lastUse.set (← Ideil.Rt.IO.monoMs)
    let sent ← match s.child.stdin? with
      | some stdin => try stdin.writeAll (residentRequest full ++ "\n").toUTF8; pure true
                      catch _ => pure false
      | none => pure false
    if sent then return (r, "resident")
    s.current.set none
    stopResident
    spawnRequest root lake args qos
  | none => spawnRequest root lake args qos
where
  /-- A new session at `qos` whose first build is this request. -/
  spawnRequest (root lake : System.FilePath) (args : Array String) (qos : Ideil.Rt.IO.SpawnQos) :
      IO (Run × String) := do
    let r ← requestRun root s!"$ lake {" ".intercalate args.toList}" none
    match ← spawnResident permit root lake args r qos with
    | some s => return ({ r with child? := some s.child }, "resident (new session)")
    | none => return (r, "resident (failed)")

/-- Asks the session of `root` (if one runs and is idle) to elaborate `path` now
(`prepare <path relative to root>`). Thus the first rebuild of that chapter uses its imports
again. The result is true if the hint was sent. The session ignores a file that is not one of its
chapters. -/
def prepareResident (root : System.FilePath) (path : String) : IO Bool := do
  let some s ← residentSession.get | return false
  if s.root != root || !(← s.alive.get) || (← s.current.get).isSome then return false
  let rootStr := root.toString ++ "/"
  let rel := if path.startsWith rootStr then (path.drop rootStr.length).toString else path
  let some stdin := s.child.stdin? | return false
  s.lastUse.set (← Ideil.Rt.IO.monoMs)
  try stdin.writeAll s!"prepare {rel}\n".toUTF8; return true catch _ => return false

/-- Starts a blueprint build. With `resident` (the VersoBlueprint of the project has `--resident`),
the build is a request to the resident session of the workspace, started on first use. Else (or
when that session cannot be used), `lake exe vbp build --verbose <flags>` runs one time. `full`
asks the session for a Lake build first (Rebuild (force)). `byHand` is a build that the user
started (`buildQos`). The result has the mode for the trace: `one-shot`, `resident (new session)`
or `resident`. -/
def startBlueprint {e : Ideil.Rt.Permit.For} (permit : Ideil.Rt.Permit e)
    (ws : Workspace) (flags : Array String) (resident full : Bool)
    (byHand : Bool := true) : IO (Run × String) := do
  if !resident || (← ws.toolchainProblem?).isSome then
    return (← startWith permit ws .blueprint (vbpArgs .blueprint ++ flags) byHand, "one-shot")
  startResidentBuild permit ws.root ((← binDir (some ws)) / "lake") (residentArgs flags) full
    byHand

end Ideil.Project
