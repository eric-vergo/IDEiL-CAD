/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.Project.Setup
import Ideil.Project.Trust
import Ideil.UI.EngineBridge
import LeanTests.Support.Check
import LeanTests.Support.Permits
import LeanTests.Support.TempDir

/-!
# A running Lake lookup and the permit it started under

A Lake lookup outlives its start, so it asks while it runs whether its permit still stands
(`Ideil.Project.runWithTimeout`, `Ideil.Rt.Permit.stillHeld`). The checks, on a real child
process (`/bin/sleep`) in a folder with its own trust file:

* a permit of the trust decision: the child runs to its end while the folder stays trusted, and
  is ended, with the refusal as the reason, soon after the record is removed (Stop Trusting);
* a permit of the process's own invocation (the `ideil-engine` command line, a worker) in a
  folder no record covers: the child runs to its end, because the trust store was never what
  allowed it. A re-check that asked the store here ended every lookup longer than a quarter of
  a second and reported it as a timeout;
* the deadline is the only thing reported as a timeout, and the texts of the two endings differ
  (`lookupTimeoutMessage`, `lookupStoppedMessage`).
-/

namespace LeanTests.LookupPermit

open LeanTests.Support (Check withTempDir Span timeOf floorCheck loadBoundTime)
open Ideil.Project

/-- `sleep secs` in `dir` under `p`, with deadline `timeoutMs`: how it ended and how long it
took, as a measured time (`LeanTests.Support.timeOf`), compared through the support module only. -/
def sleepUnder {e : Ideil.Rt.Permit.For} (p : Ideil.Rt.Permit e) (dir : System.FilePath)
    (secs : String) (timeoutMs : Nat) : IO (RunEnd × Span) :=
  timeOf <| runWithTimeout p { cmd := "/bin/sleep", args := #[secs], cwd := some dir } timeoutMs

/-- The checks (see the module docstring). -/
def run (check : Check) : IO Unit :=
  withTempDir fun dir => do
    let old ← Trust.override.get
    let store := dir / "trust-store"
    let proj := dir / "proj"
    IO.FS.createDirAll proj
    let record := (← Trust.canonical proj) ++ "\n"
    try
      Trust.override.set (some (.store (some store)))
      -- a permit of the trust decision, the folder trusted throughout
      IO.FS.writeFile store record
      let asked ← Ideil.Rt.Permit.ask .engine proj
      let (r1, ms1) ← sleepUnder asked proj "0.8" 20000
      check "lookup permit: under a permit of the trust decision the child runs to its end \
          while the folder stays trusted"
        (r1 == .exited 0 "" "") s!"{repr r1}"
      floorCheck check "lookup permit: that child ran its whole sleep" ms1 (Span.ofMs 700)
      check "lookup permit: that permit still stands" ((← asked.stillHeld) == none) ""
      -- trust taken back while the child runs
      let revoke ← IO.asTask (prio := .dedicated) do
        IO.sleep 400
        IO.FS.writeFile store ""
      let (r2, ms2) ← sleepUnder asked proj "20" 30000
      discard <| IO.wait revoke
      let refusal := Ideil.UI.Trust.refusal .engine
      check "lookup permit: trust taken back while the child runs ends it, with the refusal as \
          the reason, and not as a timeout"
        (r2 == .stopped refusal) s!"{repr r2}"
      loadBoundTime check "lookup permit: trust taken back ends the child well before its \
          20 s sleep" ms2 (Span.ofMs 5000) (strict := true)
      check "lookup permit: that permit no longer stands, and says the refusal"
        ((← asked.stillHeld) == some refusal) s!"{← asked.stillHeld}"
      -- An in-progress first write blocks another Lake start. A command that slips through
      -- would get bad output from echo, distinguishable from both a refusal and a timeout.
      let ws : Workspace :=
        { root := proj, name := "test", lakefile := proj / "lakefile.toml", toolchain? := none }
      let some release ← tryLakeStart ws | throw (IO.userError "cannot start first lookup")
      try
        IO.FS.writeFile ws.manifest ""
        let file := proj / "Main.lean"
        let denied ← runSetupFile asked ws "/bin/echo" file 1000
        check "lookup permit: a queued lookup respects revoked trust"
          (denied.warning? == some (lookupStoppedMessage refusal)) s!"{denied.warning?}"
        let t ← runSetupFile (← LeanTests.Support.permit .engine) ws "/bin/echo" file 100
        check "lookup permit: the manifest wait counts against the deadline"
          (t.warning? == some (lookupTimeoutMessage 100)) s!"{t.warning?}"
        IO.FS.writeFile ws.manifest "{\"packages\": []}"
        let ready ← tryLakeStart ws (probe := true)
        check "lookup permit: a complete object lets a lookup pass a running build"
          ready.isSome ""
        if let some done := ready then done
      finally release
      -- a permit of the process's own invocation, in a folder no record covers
      let own ← Ideil.Rt.Permit.ofInvocation .engine "a file named on the command line"
      let (r3, ms3) ← sleepUnder own proj "0.8" 20000
      check "lookup permit: under a permit of the process's own invocation the child runs to \
          its end in a folder the trust store does not list"
        (r3 == .exited 0 "" "") s!"{repr r3}"
      floorCheck check "lookup permit: that child ran its whole sleep too" ms3 (Span.ofMs 700)
      check "lookup permit: a permit of the invocation stands whatever the store says"
        ((← own.stillHeld) == none) ""
      -- the deadline, under either permit
      let (r4, ms4) ← sleepUnder own proj "20" 500
      IO.FS.writeFile store record
      let (r5, _) ← sleepUnder (← Ideil.Rt.Permit.ask .engine proj) proj "20" 500
      check "lookup permit: only the deadline is a timeout"
        (r4 == .timedOut && r5 == .timedOut) s!"{repr r4} {repr r5}"
      loadBoundTime check "lookup permit: the deadline of 500 ms ends the child well before its \
          20 s sleep" ms4 (Span.ofMs 5000) (strict := true)
    finally Trust.override.set old
    -- the two endings never share a text, and neither is mistaken for the other
    let t := lookupTimeoutMessage 30000
    let s := lookupStoppedMessage (Ideil.UI.Trust.refusal .engine)
    check "lookup permit: a stopped lookup's warning says stopped and why, never the limit"
      (isLookupStopped s && !isLookupTimeout s && isLookupTimeout t && !isLookupStopped t &&
        (s.splitOn "longer than").length == 1 &&
        s == "Lake's lookup of this file (lake setup-file) was stopped before it answered: " ++
          Ideil.UI.Trust.refusal .engine) s
    let m := Ideil.UI.EngineBridge.projectWarningMessage s "Ctrl-R"
    check "lookup permit: the message line shows the stopped lookup as it is, with no retry \
        offered" (m == s!"project: {s}") m

end LeanTests.LookupPermit
