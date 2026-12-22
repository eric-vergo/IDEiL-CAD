/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Rt.IO
import LeanTests.Support.Check

/-!
# What a spawned child gets, and what a failed spawn leaves behind

Checks of `Ideil.Rt.IO.spawnUngated` that need a process of their own: the unit suite runs itself
again as a *probe* (`IDEIL_SPAWN_PROBE` set; `probe?` runs it and the suite's `main` returns
its exit code), started through `/bin/sh` so that the probe begins with a descriptor or a limit
the check chose:

* **inherited descriptor**: the probe holds descriptor 9 without close-on-exec (the shell's
  `exec 9<`), as a process does for a system library's files (Metal's shader cache in the GUI) or a
  `dup` of its terminal; a child it spawns must not have descriptor 9.
* **streams inherited as themselves**: a child given `.inherit` for 0, 1 and 2 reads the probe's
  standard input and writes to its standard output and error.
* **a pipe that cannot be made** (`ulimit -n` low, the descriptor table filled to `k` free
  places): with `k = 3` the second pipe fails, with `k = 5` the third; after the error the probe
  has `k` free places again.
* **own group**: a child spawned with `ownGroup` (and the two `sleep` processes it starts) is in
  the group led by its stopped placeholder; when the probe is killed with `SIGKILL`, no process
  of that group is left a second later. The leader is created stopped (macOS).

In this process: a child given `.null` for its standard output or error writes there and ends
normally (`/dev/null` opened to write for those streams); a child with `ownGroup` that exits, and
one that is killed, leave no placeholder behind.
-/

namespace LeanTests.SpawnHygiene

open Ideil.Rt.IO
open LeanTests.Support (Result count Span Stamp waitUntil loadBoundTime)

/-- One check; a failure prints `FAIL: <name>` and the detail. -/
private def check (r : IO.Ref Result) (name : String) (ok : Bool) (detail : String) : IO Unit :=
  count r name ok fun _ => s!"FAIL: {name}: {detail}"

/-- The pids, as text, of the processes in process group `g` (`ps`; empty when none is left). -/
def groupPids (g : Nat) : IO (Option (Array String)) := do
  let some o ← runUngated { cmd := "/bin/ps", args := #["-A", "-o", "pid=,pgid="] } (some 5000)
    | return none
  return some <| (o.stdout.splitOn "\n").toArray.filterMap fun l =>
    match (l.splitOn " ").filter (!·.isEmpty) with
    | [p, pg] => if pg.toNat? == some g then some p else none
    | _ => none

/-- `ps -o <field>= -p <pid>`, trimmed (`some ""` when the process is gone); `none` when `ps` did
not answer within its 5 s limit, which no check reads as a gone process. -/
def psField (field : String) (pid : Nat) : IO (Option String) := do
  let some o ← runUngated { cmd := "/bin/ps", args := #["-o", s!"{field}=", "-p", toString pid] }
      (some 5000) | return none
  return some o.stdout.trimAscii.toString

/-- Open `/dev/null` until the table is full; the descriptors opened. -/
private partial def fill (acc : Array Fd := #[]) : IO (Array Fd) := do
  match ← (try some <$> Fd.openRead "/dev/null" catch _ => pure none) with
  | some f => fill (acc.push f)
  | none => return acc

/-- The probe's part: what `IDEIL_SPAWN_PROBE` names, printed on stdout; its exit code. -/
def probe (what : String) : IO UInt32 := do
  match what with
  | "inherited" =>
    -- descriptor 9 is open here without close-on-exec; the child must not have it
    let open9 ← try discard <| sysFstat 9; pure true catch _ => pure false
    let o ← runUngated
      { cmd := "/bin/sh", args := #["-c", "[ -e /dev/fd/9 ] && echo leak || echo none"] }
    let child := (o.map (·.stdout.trimAscii.toString)).getD "?"
    IO.println s!"fd9 {if open9 then "open" else "closed"} child {child}"
  | "streams" =>
    let c ← spawnUngated
      { cmd := "/bin/sh", args := #["-c", "read x; echo \"out $x\"; echo err >&2"],
                    stdin := .inherit, stdout := .inherit, stderr := .inherit }
    discard c.wait
  | "group" =>
    let c ← spawnUngated
      { cmd := "/bin/sh", args := #["-c", "/bin/sleep 30 & /bin/sleep 31 & wait"],
                    stdout := .null, stderr := .null, ownGroup := true }
    IO.println s!"guard {c.guard?.getD 0} child {c.pid}"
    (← IO.getStdout).flush
    IO.sleep 60000
  | w =>
    let some k := (w.dropPrefix "leak:").toString.toNat?
      | IO.println s!"unknown probe {w}"; return 2
    let held ← fill
    for f in held.extract 0 k do f.close
    let err ← try
        discard <| spawnUngated
          { cmd := "/bin/true", stdin := .piped, stdout := .piped, stderr := .piped }
        pure "spawned"
      catch e => pure (toString e)
    let after ← fill
    IO.println s!"free {after.size} of {k}: {err}"
    for f in after ++ held.extract k held.size do f.close
  return 0

/-- The probe this process is, when `IDEIL_SPAWN_PROBE` is set: its exit code. -/
def probe? : IO (Option UInt32) := do
  let some w ← IO.getEnv "IDEIL_SPAWN_PROBE" | return none
  return some (← probe w)

/-- Run this executable as the probe `what` through `/bin/sh -c "<pre>; exec \"$0\""`, with
`input` on its standard input; what it printed on stdout and stderr. -/
private def runProbe (what pre : String) (input : String := "") : IO (String × String) := do
  let self ← IO.appPath
  let c ← spawnUngated
    { cmd := "/bin/sh", args := #["-c", s!"{pre}; exec \"$0\"", self.toString],
                  env := #[("IDEIL_SPAWN_PROBE", some what), ("IDEIL_TEST_SHARD", none),
                           ("IDEIL_TEST_UNITS", none)],
                  stdin := .piped }
  if let some f := c.stdin? then
    try f.writeAll input.toUTF8 catch _ => pure ()
    f.close
  let outT ← drainTask c.stdout?
  let errT ← drainTask c.stderr?
  discard c.wait
  let out := match ← IO.wait outT with | .ok s => s | .error _ => ""
  let err := match ← IO.wait errT with | .ok s => s | .error _ => ""
  return (out, err)

/-- Kill every process left in group `g` (the check's own placeholder's group). -/
private def killGroup (g : Nat) : IO Unit := do
  for p in (← groupPids g).getD #[] do
    if let some n := p.toNat? then try discard <| sysKill n.toUInt64 9 catch _ => pure ()

/-- The checks. -/
def run (r : IO.Ref Result) : IO Unit := do
  -- a descriptor without close-on-exec does not reach the child
  let (o, e) ← runProbe "inherited" "exec 9</dev/null"
  check r "spawn: a descriptor without close-on-exec stays out of the child"
    (o.trimAscii.toString == "fd9 open child none") s!"{repr o} {repr e}"
  -- streams handed on as themselves
  let (o, e) ← runProbe "streams" "true" "in\n"
  check r "spawn: .inherit hands the parent's own 0, 1 and 2 to the child"
    (o == "out in\n" && e == "err\n") s!"{repr o} {repr e}"
  -- a pipe that cannot be made leaves nothing open
  for k in [3, 5] do
    let (o, e) ← runProbe s!"leak:{k}" "ulimit -n 64"
    check r s!"spawn: a failed pipe with {k} free descriptors leaks none"
      (o.startsWith s!"free {k} of {k}: " && !o.contains "spawned") s!"{repr o} {repr e}"
  -- a stream given as `.null` takes writes: a child that writes to it ends normally
  let c ← spawnUngated
    { cmd := "/bin/sh", args := #["-c", "echo x >&2 && echo ok"], stdout := .piped,
      stderr := .null }
  let outT ← drainTask c.stdout?
  let code ← c.wait
  let out := match ← IO.wait outT with | .ok s => s | .error _ => ""
  check r "spawn: a child writes to a null stderr and goes on (exit 0, its output after it)"
    (code == 0 && out.trimAscii.toString == "ok") s!"code {code} out {repr out}"
  let c ← spawnUngated
    { cmd := "/bin/sh", args := #["-c", "echo x"], stdout := .null, stderr := .null }
  let code ← c.wait
  check r "spawn: a child writes to a null stdout and ends normally (exit 0)" (code == 0)
    s!"code {code}"
  -- own group: the placeholder leads it, and the group ends with the process that spawned it
  let self ← IO.appPath
  let p ← spawnUngated
    { cmd := self.toString, env := #[("IDEIL_SPAWN_PROBE", some "group"),
                    ("IDEIL_TEST_SHARD", none), ("IDEIL_TEST_UNITS", none)], stderr := .null }
  let lr ← LineReader.new p.stdout?.get!
  let line ← lr.next
  let nums := ((line.getD "").splitOn " ").filterMap String.toNat?
  match nums with
  | [g, c] =>
    let pgid ← psField "pgid" c
    let gstat ← psField "stat" g
    let seen ← IO.mkRef (← groupPids g)
    waitUntil (do
      let m ← groupPids g
      seen.set m
      return (m.map (·.size)).getD 0 ≥ 4) 3000 (stepMs := 50)
    let members ← seen.get
    check r "spawn ownGroup: the child, its children and the stopped placeholder share a group"
      (pgid == some (toString g) && gstat.any (·.startsWith "T") &&
        members.map (·.size) == some 4)
      s!"pgid {pgid} guard {g} stat {gstat} members {members} (none: ps did not answer)"
    p.kill 9
    discard p.wait
    let t0 ← Stamp.now
    let rest ← IO.mkRef (← groupPids g)
    waitUntil (do
      let l ← groupPids g
      rest.set l
      return l == some #[]) 10000 (stepMs := 20)
    let took ← t0.elapsed
    let left ← rest.get
    check r "spawn ownGroup: SIGKILL of the parent ends the whole group"
      (left == some #[]) s!"left: {left} (none: ps did not answer)"
    loadBoundTime (check r) "spawn ownGroup: SIGKILL of the parent ends the whole group within 1 s"
      took (Span.ofMs 1000)
    killGroup g
  | _ =>
    check r "spawn ownGroup: the probe named its placeholder" false s!"{repr line}"
    p.kill 9
    discard p.wait
  p.stdout?.get!.close
  -- the leader of a new group is created stopped (macOS): no signal is sent to it here, so a
  -- parent that is killed directly after the start leaves nothing that runs
  if System.Platform.isOSX then
    let null ← Fd.openRead "/dev/null"
    let n := null.fd.toUInt32
    let g ← sysSpawn #["/bin/sleep", "30"] #[] "" n n n 0 1
    null.close
    let stat ← psField "stat" g.toNat
    discard <| sysKill g 9
    discard <| sysWait g false
    check r "spawn ownGroup: the leader of a new group is created stopped"
      (stat.any (·.startsWith "T")) s!"{stat}"
  -- in this process: the placeholder goes when the child is reaped
  let c ← spawnUngated
    { cmd := "/bin/sh", args := #["-c", "exit 3"], stdout := .null, stderr := .null,
                  ownGroup := true }
  let code ← c.wait
  let g := (c.guard?.getD 0).toNat
  check r "spawn ownGroup: an exited child's placeholder is gone"
    (code == 3 && g != 0 && (← psField "pid" g) == some "") s!"code {code} guard {g}"
  let c ← spawnUngated
    { cmd := "/bin/sleep", args := #["30"], stdout := .null, stderr := .null,
                  ownGroup := true }
  c.kill
  let code ← c.wait
  let g := (c.guard?.getD 0).toNat
  check r "spawn ownGroup: a killed child's placeholder is gone"
    (code == 137 && (← psField "pid" g) == some "") s!"code {code} guard {g}"

end LeanTests.SpawnHygiene
