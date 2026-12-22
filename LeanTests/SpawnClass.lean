/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Engine.Supervised
import Ideil.Engine.Worker
import Ideil.Project.Build
import LeanTests.LakeReuse
import LeanTests.Support.Check
import LeanTests.Support.TempDir
import LeanTests.Support.Permits

/-!
# The scheduling classes of IDEiL's children and threads

Run from `LeanTests/Engine.lean`'s `main` (`ideil-engine-test`):

1. **A build** (`behaviour`): a blueprint build IDEiL starts by itself (a rebuild on save) runs
   its resident session (here a stand-in `lake` that sleeps) clamped at utility, priority 20,
   whatever class the thread that started it had; so does everything it starts. A build the user
   starts replaces that session with one at the normal priority (the default class's, 31), and a
   later automatic build reuses it.
2. **A parked worker** (`behaviour`): after `Engine.setParked true` every thread of the supervised
   worker runs at utility's priority or below, except the process's main thread and the reader
   thread it waits for, which stay at the default class's (`Ideil.Rt.Qos`); after
   `setParked false` the threads are above the default class's again (user-initiated's, 37), and
   a worker started while parked is parked from its `hello`.
3. **Spawn and thread classes** (`afterFix`): `SpawnArgs.qos` at `utility` and `background`
   clamps a child, `inherit` leaves it alone; `Qos.setSelf` and `Qos.current` agree; the park
   signals' numbers.
4. **Lake behind an engine** (`lakeChecks`): the question that the marks of a file wait for runs at
   the normal priority, the early one that only finds that another setup is needed at utility.

Priorities are read with `ps -M` (each thread's current priority: at most its base priority,
lower for a thread that used CPU), so the checks compare against bounds between the classes'
priorities (background 4, utility 20, default 31, user-initiated 37) rather than exact values.
The bounds hold only for a run at nice 0: started at a raised level (a shell's background job)
the module checks that first and fails that one check, with the reason, instead of reading
priorities that are off by a different amount per class (`niceLevel`).
Parts 1 and 2 use only APIs that existed before the classes (`Build.startResidentBuild`,
`Supervised.create`, the engine's status label) apart from `setParked`, which the parent commit
did not have; part 1 fails there.
-/

namespace LeanTests.SpawnClass

open LeanTests.Support (Check withTempDir)

/-- The current priority of every thread of `pid`, from `ps -M` (`#[]` when it is gone). -/
def priorities (pid : Nat) : IO (Array Nat) := do
  let some o ← Ideil.Rt.IO.runUngated { cmd := "/bin/ps", args := #["-M", "-p", toString pid] }
    | return #[]
  let rows := (o.stdout.splitOn "\n").drop 1
  return rows.toArray.filterMap fun l =>
    -- the PRI column is the one number with a scheduling-policy letter after it (`31T`)
    (l.splitOn " ").findSome? fun t =>
      if t.length ≥ 2 && (t.back.isUpper) && (t.dropEnd 1).all Char.isDigit then
        (t.dropEnd 1).toString.toNat?
      else none

/-- This process's nice level (`ps -o nice=`; 0 when it cannot be read). A shell's background job
runs at 5 under zsh's `BG_NICE`, and a raised level lowers the readings of some classes and not of
others (user-initiated's 37 reads 32 at nice 5, the default class's 31 stays), so no offset
corrects it. -/
def niceLevel : IO Nat := do
  let some o ← Ideil.Rt.IO.runUngated
    { cmd := "/bin/ps", args := #["-o", "nice=", "-p",
      toString (← IO.Process.getPID)] } | return 0
  return o.stdout.trimAscii.toString.toNat?.getD 0

/-- Poll `priorities pid` every 50 ms for up to `ms` until `ok` holds for them; the last
reading. -/
def waitFor (pid : Nat) (ok : Array Nat → Bool) (ms : Nat := 3000) : IO (Array Nat) := do
  let last ← IO.mkRef (← priorities pid)
  LeanTests.Support.waitUntil (stepMs := 50) (limitMs := ms) do
    let p ← last.get
    if ok p && !p.isEmpty then return true
    last.set (← priorities pid)
    return false
  last.get

/-- The pid in an engine status label (`… (pid N)`). -/
def pidOf (label : String) : Option Nat :=
  match label.splitOn " (pid " with
  | _ :: rest :: _ => ((rest.splitOn ")").headD "").toNat?
  | _ => none

/-- A parked worker's priorities: at most two threads (the main thread and the reader) above
utility's priority, none above the default class's. -/
def isParked (p : Array Nat) : Bool :=
  p.size ≥ 3 && p.all (· ≤ 31) && (p.filter (· > 22)).size ≤ 2

/-- Part 1: the resident blueprint session of a stand-in `lake` runs at utility (≤ 22) for an
automatic build, at the normal priority (≥ 24) for a build the user started. -/
def buildChecks (check : Check) : IO Unit := withTempDir fun tmp => do
  let lake := tmp / "lake"
  -- a session that ends its first build and each requested one with the protocol's `done` line
  let done := "echo 'vbp resident: done exit=0 mode=chapters ms=1'"
  IO.FS.writeFile lake
    s!"#!/bin/sh\n{done}\nwhile read l; do {done}; done\nexec /bin/sleep 30\n"
  discard <| Ideil.Rt.IO.runUngated { cmd := "chmod", args := #["+x", lake.toString] }
  check "SpawnClass: builds by hand inherit, automatic builds are clamped at utility"
    (Ideil.Project.buildQos true == .inherit && Ideil.Project.buildQos false == .utility) ""
  let lakePermit ← LeanTests.Support.permit .lake
  let (run, _) ← Ideil.Project.startResidentBuild lakePermit tmp lake #["exe", "vbp"] false
    (byHand := false)
  let some c := run.child?
    | check "SpawnClass: the stand-in build started" false ""; return
  let p ← waitFor c.pid.toNat (fun p => p.all (· ≤ 22))
  check "SpawnClass: an automatic blueprint build runs at utility" (!p.isEmpty && p.all (· ≤ 22))
    s!"{p}"
  -- the first request ends (the stand-in's `done`), so the session is idle for the next one
  let _ ← waitExit run
  let (run2, mode2) ← Ideil.Project.startResidentBuild lakePermit tmp lake #["exe", "vbp"] false
  let some c2 := run2.child?
    | check "SpawnClass: the build by hand started" false mode2; return
  let p2 ← waitFor c2.pid.toNat (fun p => p.all (· ≥ 24))
  check "SpawnClass: a blueprint build the user starts replaces the utility session with one at \
    the normal priority" (c2.pid != c.pid && !p2.isEmpty && p2.all (· ≥ 24))
    s!"{mode2} {c.pid} → {c2.pid}: {p2}"
  let _ ← waitExit run2
  let (run3, mode3) ← Ideil.Project.startResidentBuild lakePermit tmp lake #["exe", "vbp"] false
    (byHand := false)
  check "SpawnClass: a later automatic build reuses the session at the normal priority"
    (mode3 == "resident" && (run3.child?.map (·.pid)) == some c2.pid) mode3
  Ideil.Project.stopResident
where
  /-- Wait up to 3 s for `r`'s exit code. -/
  waitExit (r : Ideil.Project.Run) : IO (Option UInt32) := do
    for _ in [0:60] do
      if let some e ← r.exitCode.get then return some e
      IO.sleep 50
    return none

/-- Part 2: a parked supervised worker at utility's priority, active again above the default;
a worker started while parked is parked. -/
def workerChecks (check : Check) : IO Unit := do
  let exe? ← try some <$> Ideil.Engine.Supervised.findWorker catch _ => pure none
  let some exe := exe? | check "SpawnClass: the worker executable found" false ""; return
  let eng ← Ideil.Engine.Supervised.create exe
    ({ goalTimeoutMs := 5000 } : Ideil.Engine.Worker.Args).toList 5000
    (gate := LeanTests.Support.permit .engine)
  try
    eng.openDoc "/tmp/ideil-spawn-class.lean" "def two := 2\n"
    -- (a wait that ended at its limit fails the checks after it)
    let idle ← eng.waitIdle 60000
    let some pid := pidOf (← eng.status).label
      | check "SpawnClass: the worker's pid in the label" false (← eng.status).label
    eng.setParked true
    let p ← waitFor pid isParked
    check "SpawnClass: a parked worker runs at utility's priority" (idle && isParked p) s!"{p}"
    eng.setParked false
    let p ← waitFor pid (·.any (· ≥ 33))
    check "SpawnClass: an active worker runs above the default class" (idle && p.any (· ≥ 33))
      s!"{p}"
    eng.setParked true
    eng.restart
    let idle2 ← eng.waitIdle 60000
    let some pid2 := pidOf (← eng.status).label
      | check "SpawnClass: the new worker's pid" false (← eng.status).label
    let p ← waitFor pid2 isParked
    check "SpawnClass: a worker started while parked is parked"
      (idle2 && pid2 != pid && isParked p) s!"{pid} → {pid2}: {p}"
  finally
    eng.shutdown

/-- Parts 1 and 2. -/
def behaviour (check : Check) : IO Unit := do
  buildChecks check
  workerChecks check

/-- Part 3. -/
def afterFix (check : Check) : IO Unit := do
  let cases : List (Ideil.Rt.IO.SpawnQos × (Nat → Bool) × String) :=
    [(.utility, (decide <| · ≤ 22), "utility"), (.background, (decide <| · ≤ 6), "background"),
     (.inherit, (decide <| · ≥ 24), "inherited")]
  for (q, ok, what) in cases do
    let c ← Ideil.Rt.IO.spawnUngated
      { cmd := "/bin/sleep", args := #["30"], stdout := .null,
                                stderr := .null, qos := q }
    let p ← waitFor c.pid.toNat (·.all ok)
    check s!"SpawnClass: a child spawned {what}" (!p.isEmpty && p.all ok) s!"{p}"
    c.kill
    discard <| c.wait
  -- on a thread of its own, so that the test's own threads keep their class
  let t ← IO.asTask (prio := .dedicated) do
    let ok ← Ideil.Rt.Qos.setSelf .userInteractive
    return (ok, ← Ideil.Rt.Qos.current)
  match t.get with
  | .ok (ok, cur) =>
    check "SpawnClass: setSelf and current agree" (ok && cur == some .userInteractive)
      s!"{ok} {repr cur}"
  | .error e => check "SpawnClass: setSelf and current agree" false (toString e)
  check "SpawnClass: the park signals are SIGUSR1 and SIGUSR2 (macOS)"
    (Ideil.Rt.Qos.parkSignal true == 30 && Ideil.Rt.Qos.parkSignal false == 31) ""

/-- Part 4: `ProjectInfo.recheck` with a stand-in `lake` that writes its pid and waits for a
file. -/
def lakeChecks (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let root := tmp / "proj"
  LakeReuse.project root #[("A.lean", "")]
  IO.FS.writeFile (root / "lake-manifest.json") "{\"packages\": []}\n"
  let lake := tmp / "lake"
  IO.FS.writeFile lake s!"#!/bin/sh
echo $$ > '{tmp}/pid.new'; mv '{tmp}/pid.new' '{tmp}/pid'
i=0; while [ ! -e '{tmp}/go' ] && [ $i -lt 200 ]; do /bin/sleep 0.05; i=$((i+1)); done
echo '\{\"importArts\": \{}, \"dynlibs\": []}'\n"
  discard <| Ideil.Rt.IO.runUngated { cmd := "chmod", args := #["+x", lake.toString] }
  let info : Ideil.Project.ProjectInfo :=
    { ws? := some (LakeReuse.wsAt root), setup? := some {} }
  LakeReuse.withLake lake do
    for (waits, ok, what) in [(true, (fun (n : Nat) => decide (n ≥ 24)),
          "that the marks wait for runs at the normal priority"),
        (false, (decide <| · ≤ 22), "that only finds another setup runs at utility")] do
      let asked ← info.recheck (← LeanTests.Support.permit .engine) (root / "A.lean")
        (waits := waits)
      LeanTests.Support.waitUntil (limitMs := 20000) (tmp / "pid").pathExists
      let pid := (← try IO.FS.readFile (tmp / "pid") catch _ => pure "").trimAscii.toString.toNat?
      let p ← waitFor (pid.getD 0) (·.all ok)
      check s!"SpawnClass: the question to Lake {what}" (pid.isSome && !p.isEmpty && p.all ok)
        s!"{pid} {p}"
      IO.FS.writeFile (tmp / "go") ""
      if let some t := asked.check? then discard <| IO.wait t
      for f in ["go", "pid"] do try IO.FS.removeFile (tmp / f) catch _ => pure ()

/-- Every check of the module; at a raised nice level only the check that says so. -/
def run (check : Check) : IO Unit := do
  let n ← niceLevel
  check "SpawnClass: the checks run at nice 0" (n == 0)
    s!"this run is at nice {n} (a shell's background job: zsh's BG_NICE), at which the priorities \
      read are off; run it in the foreground or after `setopt no_bg_nice`"
  if n != 0 then return
  behaviour check
  afterFix check
  lakeChecks check

end LeanTests.SpawnClass
