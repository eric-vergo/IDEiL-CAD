/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanTests.GoalTiming
import LeanTests.Support.TempDir

/-!
# The engine item after a tab switch

The status bar's engine item belongs to the active tab. After a switch it must not show the left
tab's state for a frame: the engine poll runs in the tick of the switch (`App.runCmds`, then
`afterTick`), even when it ran just before. Through the shared loop (`App.applyEvents`,
`afterTick`) with the engine bridge on the stub engine of `GoalTiming`, no engine is started:

1. **To a tab without an engine** (a Markdown file): the item says `engine: -` in the tick of the
   switch, not the Lean tab's `supervised idle`.
2. **To a Lean file that has no worker yet**, while the left file's engine is busy with an op:
   `supervised ⟳` in the tick of the switch.
3. **A long re-check**: the check item says what it waits for as the engine says it (the export,
   then the checker with the size). The answer then takes its place, here that of a file over the
   limit, which has no tick.
-/

namespace LeanTests.EngineItemSwitch

open Ideil.Core Ideil.UI Ideil.UI.EngineBridge LeanTests.GoalTiming
open LeanTests.Support (Check withRtTempDir)

/-- A tab on `path` with `text`, its language from the extension. -/
def tab (path : System.FilePath) (text : String) : EditorDoc :=
  ({ buf := Buffer.ofString text, doc := { path } } : EditorDoc).withLang

/-- A shell on `s` whose engine poll has just run (not due again for `pollMs`), the disk
compared just now. -/
def freshShell (s : State) (now : Nat) : Shell :=
  { st := s, lastPoll := now, diskCheckFor := (s.active, s.doc.path.toString), diskCheckAt := now }

/-- A bridge following `path` on the stub engine `st`, idle (as after a finished check). -/
def idleBridge (st : Stub) (path : System.FilePath) : IO Bridge := do
  let br ← EngineBridge.new { kind := .supervised } path
  br.sh.engine.set (some (stubEngine st))
  br.loc.modify fun l =>
    { l with noEngine := false, wasBusy := false, elaborating := false, autoShow? := some false }
  return br

/-- The Lean tab `lean` active with the bridge's first poll done (the stub engine idle, so its item
reads `supervised idle`), `other` open beside it; then Next Tab, through the shared loop, in the
tick the poll last ran (`busy`: with an op of the engine in flight meanwhile, so no engine starts
for `other`): the engine item before and after, and the active path after. -/
def switchFrom (br : Bridge) (lean other : EditorDoc) (busy := false) :
    IO (String × String × System.FilePath) := do
  let s := (State.ofDoc other 160 40).openDoc lean
  let hooks := EngineBridge.hooks br
  let mut sh0 ← afterTick hooks {} (freshShell s 0) (pollMs := 100)
  -- the document is reported checked once the engine has stated it and confirmed its inputs
  -- (asked in a task of the first polls): a bounded number of further polls
  for _ in [0:200] do
    if sh0.st.engineLabel.startsWith "supervised idle" then break
    IO.sleep 20
    sh0 ← afterTick hooks {} (freshShell sh0.st 0) (pollMs := 100)
  let sh := sh0
  let before := sh.st.engineLabel
  if busy then br.sh.opBusy.set true
  let sh ← applyEvents hooks {} (freshShell sh.st (← IO.monoMsNow)) #[.app (.command .nextTab)]
  let sh ← afterTick hooks {} sh (pollMs := 100)
  br.sh.opBusy.set false
  return (before, sh.st.engineLabel, sh.st.doc.path)

/-- A long re-check on the Lean file `path`: the check items shown while the stub engine says each
stage, the item as the bar shows it at the last one, and the item after the answer `v`. -/
def longCheck (path : System.FilePath) (v : Ideil.Kernel.Verify.Verdict) :
    IO (Array String × String × String) := do
  let stage ← IO.mkRef (none : Option Ideil.Kernel.Verify.Stage)
  let answer ← IO.mkRef false
  let st ← Stub.new
  let br ← idleBridge st path
  let eng := stubEngine st
  br.sh.engine.set (some { eng with
    status := return { ← eng.status with checking? := ← stage.get }
    verify := fun _ _ _ => do
      -- (held until the test lets it answer, 20 s at most)
      for _ in [0:4000] do
        if ← answer.get then break
        IO.sleep 5
      return some { toVerdict := v } })
  let hooks := EngineBridge.hooks br
  let mut sh := freshShell (State.ofDoc (tab path "-- a\n") 160 40) 0
  let wait (sh : Shell) (p : State → Bool) : IO Shell := do
    let mut sh := sh
    for _ in [0:200] do
      sh ← afterTick hooks {} { sh with lastPoll := 0 } (pollMs := 0)
      if p sh.st then break
      IO.sleep 10
    return sh
  sh ← wait sh (·.checkLabel == "check: running")
  let mut seen := #[sh.st.checkLabel]
  for s in [Ideil.Kernel.Verify.Stage.exporting, .checking 596000000] do
    stage.set (some s)
    sh ← wait sh (·.checkLabel == s.label)
    seen := seen.push sh.st.checkLabel
  let bar := checkShown sh.st
  answer.set true
  sh ← wait sh fun s => !s.checkLabel.startsWith "check: running"
  return (seen, bar, sh.st.checkLabel)

/-- The checks (see the module docstring). -/
def run (check : Check) : IO Unit := withRtTempDir fun dir => do
  let a := dir / "A.lean"
  let c := dir / "C.lean"
  IO.FS.writeFile a "-- a\n"
  IO.FS.writeFile c "-- c\n"
  let st ← Stub.new
  -- 1. to a Markdown tab
  let (b1, a1, _) ← switchFrom (← idleBridge st a) (tab a "-- a\n") (tab (dir / "B.md") "# b\n")
  check "engine item: the Lean tab's item is the checked one before the switch"
    (b1.startsWith "supervised idle") b1
  check "engine item: a switch to a tab without an engine says so in the tick of the switch"
    (a1 == "engine: -") a1
  -- 2. to a Lean file without a worker, the left file's op still in flight
  let (b2, a2, p2) ←
    switchFrom (← idleBridge st a) (tab a "-- a\n") (tab c "-- c\n") (busy := true)
  check "engine item: a switch to a Lean file without a worker shows it starting in the tick of \
    the switch, not the left file's check mark"
    (b2.startsWith "supervised idle" && p2 == c && a2.startsWith "supervised ⟳")
    s!"{b2} → {a2} ({p2})"
  -- 3. a long re-check
  let why := Ideil.Kernel.Verify.tooLargeReason Ideil.Kernel.Verify.exportMax
  let (seen, bar, after) ← longCheck a { outcome := .tooLarge, reason := why }
  check "check item: a long re-check says what it waits for"
    (seen == #["check: running", "check: running: writing the declarations for con-leche",
        "check: running: con-leche checks 596 MB"] && bar == seen[2]!) s!"{seen} {bar}"
  check "check item: a file over the limit says so in a sentence, with no tick"
    (after == s!"check: too large: {why}" && !hasTick after) after

end LeanTests.EngineItemSwitch
