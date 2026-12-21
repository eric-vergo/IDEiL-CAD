/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.Rt.SharedRuntime
import Ideil.Rt.Sysroot
import Ideil.Engine.RuntimePins
import Ideil.Engine.CadPins
import Ideil.Engine.Supervised
import Ideil.Engine.Embedded.Plugins

/-!
# The shared-runtime worker: which worker a supervised engine runs

Lake lists the shared libraries of the precompiled imports of a file (those of a Verso document or a
blueprint) under `plugins`. The server of Lean loads them, so that the elaborators of those packages
run natively. A process can host them only when it runs on the shared runtime of the toolchain
(`libleanshared.dylib` and the libraries that go with it). The statically linked `ideil-engine` does
not (`docs/design/engine-worker.md`, section 3). Thus, the default worker is the engine library of
IDEiL on the shared runtime of the installed toolchain:

    ideil-engine-rt <toolchain>/lib/lean <dir>/libideil_engine.dylib --serve …

`ideil-engine-rt` (`c/ideil_engine_rt.c`) loads the runtime libraries of the toolchain by the
absolute paths given here, then the engine library, and runs the engine. Its plugins later bind to
the same copies. The launcher starts without the `DYLD_` variables of the dynamic loader
(`loaderEnv`). These variables can make it load a library of the same name from a different folder.
It refuses to run when one is set. Thus, it loads exactly the files that the check below saw.
`workerCommand` selects the worker:

1. The `workerExe` hook of the test build is set (`IDEIL_WORKER_EXE`, `Ideil.Rt.TestHooks`, which
   the product does not read): that program (tests, wrappers). It hosts plugins when it links the
   shared runtime itself (`Embedded.linksSharedLean`).
2. `IDEIL_WORKER_RUNTIME=builtin`: the built-in engine, `ideil-engine` (with no message, because the
   user selected it).
3. Not macOS, or the build recorded no runtime pins: the built-in engine.
4. The shared-runtime worker, if two conditions are true. The launcher and the engine library are
   next to this program (`findShared`). The runtime libraries of the installed toolchain are the
   libraries that IDEiL was built with (`check`). The built-in engine stays as its fallback for a
   launch that fails.
5. In all other cases: the built-in engine, with a message one time for each run of the app
   (`fallbackMessage`). The message tells which toolchain, what was wrong, and what the user loses.

## The check

Each of `libNames` in the `lib/lean` of the toolchain must exist. It must have the size and the
sha256 that the IDEiL build recorded (`buildPins`, a constant compiled into the program). The check
compares the sizes first. It calculates the hashes (about 0.1 s for all five, `Ideil.Rt.sha256File`)
only when all the sizes match. The process keeps the verdict, with the path, size and modification
time of each file (`FileState`). A later engine does a stat of the five files and uses the verdict
again when they did not change. Thus, the check runs one time for each run of the app and each state
of the libraries.

The built-in engine replaces a worker that the launcher did not start (`noteLaunchFailure`), with
the same kind of message. This applies to that file and to the rest of the run. (Such a worker gives
exit status `launchFailedCode` before it said `hello`. The cause is a library that passed the check
but does not load.)

## Main definitions

* `Verdict`, `verify`, `check`: the comparison of the installed libraries with those of the build.
* `findShared`: where the launcher and the engine library are.
* `WorkerCmd`, `workerCommand`, `loaderEnv`: the worker that a supervised engine starts, and the
  environment that it starts with.

## References

* `docs/design/engine-worker.md`: the design, the alternatives, the entitlements that a notarized
  build needs, and the measurements.
-/

namespace Ideil.Engine.SharedRuntime

/-- What the check of the installed runtime libraries found. -/
inductive Verdict where
  /-- Every library is there with the build's size and sha256. -/
  | ok
  /-- `lib` is not in the toolchain's `lib/lean`. -/
  | missing (lib : String)
  /-- `lib` is there but differs from the build's (`what`: its size or its sha256). -/
  | mismatch (lib what : String)
  deriving BEq, Repr, Inhabited

/-- A library file's path, size and modification time (seconds, nanoseconds): the key under which
a verdict is kept. -/
structure FileState where
  /-- The file's path. -/
  path : String
  /-- Its size in bytes. -/
  bytes : Nat
  /-- Its modification time (seconds after the epoch, nanoseconds). -/
  mtime : Int × Nat
  deriving BEq, Repr, Inhabited

/-- The state of the file at `p`. The result is `none` when the file is not there or cannot be read.
-/
def fileState? (p : System.FilePath) : IO (Option FileState) := do
  try
    let m ← p.metadata
    return some { path := p.toString, bytes := m.byteSize.toNat,
                  mtime := (m.modified.sec, m.modified.nsec.toNat) }
  catch _ => return none

/-- The verdict on libraries with the sizes `sizes` (`none` means not there), in the order of
`pins`, before a hash. The result is the first library that is not there, or else the first whose
size is different, or else `none` (hash them). -/
def judgeSizes (pins : Array Pin) (sizes : Array (Option Nat)) : Option Verdict := Id.run do
  for (p, s?) in pins.zip sizes do
    if s?.isNone then return some (.missing p.name)
  for (p, s?) in pins.zip sizes do
    if let some s := s? then
      if s != p.bytes then
        return some (.mismatch p.name s!"{s} bytes, IDEiL's build had {p.bytes}")
  return none

/-- The verdict on the libraries of `pins` in `dir`: `judgeSizes`, then each sha256 (`hash`,
default `Ideil.Rt.sha256File`) against the pin's. -/
def verify (dir : System.FilePath) (pins : Array Pin)
    (hash : String → IO String := Ideil.Rt.sha256File) : IO Verdict := do
  let states ← pins.mapM fun p => fileState? (dir / p.name)
  if let some v := judgeSizes pins (states.map (·.map (·.bytes))) then return v
  for p in pins do
    let h ← try hash (dir / p.name).toString catch _ => pure ""
    if h.isEmpty then return .missing p.name
    if h != p.sha256 then return .mismatch p.name "its sha256 differs from IDEiL's build"
  return .ok

/-- The last check: the files' states it was made on, and its verdict. -/
builtin_initialize lastCheck : IO.Ref (Option (Array (Option FileState) × Verdict)) ←
  IO.mkRef none

/-- How many times `check` hashed the libraries in this process (tests and the measurement). -/
builtin_initialize hashRuns : IO.Ref Nat ← IO.mkRef 0

/-- The verdict on the runtime libraries in `dir` against `pins` (by default those of the build).
Also a flag that is true if this call calculated it. The verdict is the last verdict when each file
keeps its path, size and modification time. If not, it is `verify` (which is kept as the new last
verdict). -/
def check (dir : System.FilePath) (pins : Array Pin := buildPins) : IO (Verdict × Bool) := do
  let states ← pins.mapM fun p => fileState? (dir / p.name)
  if let some (s, v) ← lastCheck.get then
    if s == states then return (v, false)
  let v ← verify dir pins
  hashRuns.modify (· + 1)
  lastCheck.set (some (states, v))
  return (v, true)

/-- The one-line message when IDEiL uses the built-in engine because of `why`, about the toolchain
`toolchain` at `dir`. It tells what was wrong and what the user loses. -/
def fallbackMessage (toolchain : String) (dir : System.FilePath) (why : String) : String :=
  s!"{toolchain} ({dir}): {why}; using IDEiL's built-in engine: Lake's plugins are not \
  loaded, so files that import precompiled packages (Verso documents, blueprints) check slower"

/-- What `v` means for the message (`none` for `.ok`). -/
def Verdict.why? : Verdict → Option String
  | .ok => none
  | .missing lib => some s!"the runtime library {lib} is missing"
  | .mismatch lib what => some s!"the runtime library {lib} is not the one IDEiL was built \
      with ({what})"

/-- The exit status of `ideil-engine-rt` when a library or the engine cannot be loaded. -/
def launchFailedCode : UInt32 := 70

/-- The launcher and the engine library for a program in `dir`. The launcher is
`dir/ideil-engine-rt`, and `libideil_engine.dylib` is in `dir/../Frameworks` (the app bundle),
`dir/../lib` (the build folder of Lake) or `dir`. The result is `none` when one of them is not
there. -/
def findShared (dir : System.FilePath) : IO (Option (System.FilePath × System.FilePath)) := do
  let launcher := dir / "ideil-engine-rt"
  unless ← Ideil.Rt.IO.fileExists launcher do return none
  let lib := "libideil_engine.dylib"
  let up := dir.parent.getD dir
  for p in #[up / "Frameworks" / lib, up / "lib" / lib, dir / lib] do
    if ← Ideil.Rt.IO.fileExists p then return some (launcher, p)
  return none

/-- The worker a supervised engine starts. -/
structure WorkerCmd where
  /-- The program. -/
  exe : System.FilePath
  /-- Its arguments before the worker's own (`Worker.Args.toList`): the launcher's two paths. -/
  pre : Array String := #[]
  /-- True if the worker runs on the shared runtime and loads Lake's plugins. -/
  shared : Bool := false
  /-- The built-in engine to switch to when the launcher fails (`launchFailedCode`). -/
  fallback? : Option System.FilePath := none
  /-- The one-time message (the first engine that falls back in this process shows it). -/
  note? : Option String := none
  /-- The environment overrides the worker starts with (`loaderEnv` for the shared-runtime
  worker). -/
  env : Array (String × Option String) := #[]
  deriving Inhabited

/-- The overrides that unset each `DYLD_` variable of the environment of this process. If not, the
dynamic loader first looks for a library loaded by path by its name in `DYLD_LIBRARY_PATH` (and
similar variables). The shared-runtime worker then runs on a library that the check never saw. -/
def loaderEnv : IO (Array (String × Option String)) := do
  return (← Ideil.Rt.IO.environ).filterMap fun (k, _) =>
    if k.startsWith "DYLD_" then some (k, none) else none

/-- The reason the shared-runtime worker was given up on in this process (`noteLaunchFailure`). -/
builtin_initialize broken : IO.Ref (Option String) ← IO.mkRef none

/-- This process showed the fallback message. -/
builtin_initialize noted : IO.Ref Bool ← IO.mkRef false

/-- `msg` the first time this process falls back with a message, `none` after. -/
def noteOnce (msg : String) : IO (Option String) := do
  if ← noted.swap true then return none
  return some msg

/-- The reason in the stderr tail `tail` of the launcher, short enough for a message. From the
`cannot load dlopen(<path>, …): tried: '<path>' (<reason>)` of the dynamic loader, it is the file
name of the library and the reason in the last parentheses. (The paths can push the reason past any
cut.) If not, it is the last line that is not empty, at most 240 characters. -/
def launchReason (tail : String) : String :=
  let lines := (tail.splitOn "\n").map (·.trimAscii.toString) |>.filter (!·.isEmpty)
  let line := ((lines.reverse.find? (fun l => (l.splitOn "cannot load").length > 1)).orElse
    fun _ => lines.getLast?).getD ""
  let parts := line.splitOn "("
  let reason := if line.endsWith ")" && parts.length > 2 then
      ((parts.getLastD "").dropEnd 1).toString else ""
  let lib := match (line.splitOn "dlopen(").drop 1 with
    | rest :: _ => (((rest.splitOn ",").headD "").splitOn "/").getLastD ""
    | [] => ""
  if !reason.isEmpty && !lib.isEmpty then s!"{lib}: {reason}"
  else if line.length ≤ 240 then line else (line.take 239).toString ++ "…"

/-- The shared-runtime worker did not start (the stderr tail of the launcher is `tail`). No engine
of this process uses it again. The result is the message for the engine that changes to the built-in
engine. -/
def noteLaunchFailure (tail : String) : IO String := do
  let dir := (← Ideil.Rt.sysroot) / "lib" / "lean"
  let why := s!"the shared runtime did not load ({launchReason tail})"
  broken.set (some why)
  noted.set true
  return fallbackMessage Ideil.Rt.ownToolchain dir why

/-- The worker for the next supervised engine (by the rules of the module docstring). `static` finds
the built-in engine (by default `Supervised.findWorker`). `libDir?` is the folder of the runtime
libraries of the toolchain (by default the `lib/lean` of the toolchain of IDEiL,
`Ideil.Rt.sysroot`). -/
def workerCommand (static : IO String := Supervised.findWorker)
    (libDir? : Option System.FilePath := none) : IO WorkerCmd := do
  if let some e ← Ideil.Rt.TestHooks.get .workerExe then
    if !e.isEmpty then return { exe := e, shared := ← Embedded.linksSharedLean ⟨e⟩ }
  let builtin (note? : Option String) : IO WorkerCmd := do
    return { exe := ← static, note? }
  if (← IO.getEnv "IDEIL_WORKER_RUNTIME") == some "builtin" then return ← builtin none
  if !System.Platform.isOSX || buildPins.isEmpty then return ← builtin none
  let some dir := (← IO.appPath).parent | builtin none
  let libDir ← match libDir? with
    | some d => pure d
    | none => try pure ((← Ideil.Rt.sysroot) / "lib" / "lean") catch _ => return ← builtin none
  let msg (why : String) := fallbackMessage Ideil.Rt.ownToolchain libDir why
  if let some why ← broken.get then return ← builtin (← noteOnce (msg why))
  let some (launcher, lib) ← findShared dir
    | builtin (← noteOnce (msg s!"IDEiL's shared engine (ideil-engine-rt, \
        libideil_engine.dylib) is not installed beside {dir}"))
  let (v, _) ← check libDir
  if let some why := v.why? then return ← builtin (← noteOnce (msg why))
  return { exe := launcher, pre := #[libDir.toString, lib.toString], shared := true,
           fallback? := some (← static), env := ← loaderEnv }

end Ideil.Engine.SharedRuntime
