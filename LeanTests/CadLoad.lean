/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanTests.CadView

/-!
# A coarse scene, then the settled one

Run from `LeanTests/StubUnits.lean` (alone: `IDEIL_TEST_UNITS=LeanTests.CadLoad.run`). A user opens
the CAD view of the sample plate. The stand-in worker of `LeanTests.CadView` answers here with a
scene of its own for each resolution, or refuses one:

* the coarse scene is on the screen first and the settled one replaces it, with the camera that the
  user chose between the two;
* an edit between the two: the settled scene of the text before is never taken, and the new text
  gets its own two scenes;
* a settled scene that is refused: the coarse one stays, current, with the reason beside it;
* a solid with no scene at any resolution: no drawing, and the reason;
* a worker whose import takes longer than the bound of the elaboration: the view says what loads and
  for how long, and shows the solid at the end when the import moves on; an import that stands still
  ends with the reason, and so does one that takes longer than the bound of an import.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace LeanTests.CadLoad

open Ideil.Core Ideil.Term Ideil.UI
open Ideil.Engine.Protocol
open LeanTests.CadView (Worker opener pane? settle frame shows edgeLines start sampleText samplePath
  blockScene answerFile withSceneFolder)
open LeanTests.Support (Check cmd evs)

/-- Why the stand-in refuses a scene. -/
def refusal : String := "this scene is over its budget"

/-- The opener of the stand-in `w`: each request for a scene is noted in `asked` with its version
and divisions. It is refused when the divisions are in `refused`, and else answered with the block
and a message that names the divisions. -/
def openerOf (w : Worker) (asked : IO.Ref (Array (Nat × Nat))) (refused : Array Nat) :
    App.CadOpener := fun src v text readAt? => do
  let s ← opener w false {} src v text readAt?
  return { s with start := fun p => do
    let (eng, h) ← s.start p
    let call (req : Req) (ms : Nat) : IO (Except String Resp) := do
      let .cadScene v _ dir n .. := req | h.call req ms
      asked.modify (·.push (v, n))
      if refused.contains n then return .error refusal
      let sc := { blockScene .approximate with message := s!"at {n} divisions" }
      answerFile w dir v "scene" (CadView.Scene.encode sc) #[]
    return (eng, { h with call }) }

/-- The shell's ticks until `stop` holds for the view. -/
def pumpTo (sh : Shell) (stop : Cad.Pane → Bool) : IO Shell := do
  let mut sh := sh
  for _ in [0:3000] do
    if (pane? sh.st).any stop then break
    sh ← App.Cad.sync sh
    let jobs := sh.jobs
    sh := { sh with jobs := #[] }
    for t in jobs do
      if let .ok e ← IO.wait t then sh := { sh with st := settle (update sh.st e).1 }
    if jobs.isEmpty then IO.sleep 2
  return sh

/-- True if the view waits for nothing. -/
def idle (p : Cad.Pane) : Bool := p.listed == some p.version && p.asking.isNone && p.next?.isNone

/-- The version and the divisions of the scene shown. -/
def shown? (s : State) : Option (Nat × Nat) :=
  ((pane? s).bind (·.shownScene?)).map fun sc => (sc.version, sc.divisions)

/-- True if the view has a row for the worker's words, and they hold the refusal (a long text goes
over several rows). -/
def tells (s : State) : Bool :=
  shows (frame s) "CAD worker: " &&
    ((pane? s).bind RunCad.workerText?).any fun t => (t.splitOn refusal).length > 1

/-- The view opened on the sample, with the requests for scenes. -/
def opened (refused : Array Nat := #[]) : IO (Shell × IO.Ref (Array (Nat × Nat))) := do
  let asked ← IO.mkRef #[]
  let s := settle (cmd (start (← sampleText)) .cadViewSide).1
  return ({ st := s, cadOpen? := some (openerOf (← Worker.new) asked refused) }, asked)

/-- The divisions that a view asks for, in order. -/
def steps : Array Nat := #[Cad.coarseDivisions, Cad.settledDivisions]

/-- The coarse scene, a turn of the camera, the settled scene. -/
def refined (check : Check) : IO Unit := do
  let (sh, asked) ← opened
  let sh ← pumpTo sh (·.shownScene?.isSome)
  check "cad load: the coarse scene is shown first, current, and the features are asked for next"
    (shown? sh.st == some (1, Cad.coarseDivisions) &&
      ((pane? sh.st).any fun p => !p.outOfDate && p.next? matches some (.features 1)) &&
      (edgeLines (frame sh.st)).size == 12)
    s!"{shown? sh.st}, {(edgeLines (frame sh.st)).size} lines, \
      next {repr ((pane? sh.st).bind (·.next?))}"
  let before := (pane? sh.st).map (·.camera)
  let sh := { sh with st := settle (cmd sh.st .cadTop).1 }
  let turned := (pane? sh.st).map (·.camera)
  let sh ← pumpTo sh idle
  check "cad load: the settled scene replaces the coarse one, and each is asked for once"
    (shown? sh.st == some (1, Cad.settledDivisions) && (← asked.get) == steps.map (1, ·))
    s!"{shown? sh.st} {← asked.get}"
  check "cad load: the settled scene leaves the camera as the user turned it"
    (turned != before && (pane? sh.st).map (·.camera) == turned) ""
  App.Cad.closeAll sh

/-- An edit after the coarse scene and before the settled one. -/
def edited (check : Check) : IO Unit := do
  let (sh, asked) ← opened
  let sh ← pumpTo sh (·.shownScene?.isSome)
  let some p := pane? sh.st | check "cad load: edited: a view" false ""
  let some old := p.shownScene? | check "cad load: edited: a scene" false ""
  let text := (← sampleText) ++ "\n-- an edit\n"
  let s := sh.st.swapped.modifyDoc (·.withText (Buffer.ofString text)) |>.swapped
  let s := settle (evs s [.tick 1000, .tick 1400]).1
  -- the settled scene of the text before comes only now
  let late := s.modifyCad samplePath fun p => { p with asking := some 100 }
  let msg : Cad.SceneMsg := { scene := old.scene, divisions := Cad.settledDivisions }
  let got := (evs late [.app (.cadSceneRead samplePath p.sid 100 1 old.decl msg)]).1
  check "cad load: a settled scene of the text before the edit is not taken"
    (shown? got == some (1, Cad.coarseDivisions) && (pane? got).any (·.outOfDate)) s!"{shown? got}"
  let sh ← pumpTo { sh with st := s } idle
  check "cad load: the text after the edit gets its own coarse and settled scenes"
    (shown? sh.st == some (2, Cad.settledDivisions) && !(pane? sh.st).any (·.outOfDate) &&
      (← asked.get) == #[(1, Cad.coarseDivisions)] ++ steps.map (2, ·))
    s!"{shown? sh.st} {← asked.get}"
  App.Cad.closeAll sh

/-- A settled scene that is refused, and a solid without any scene. -/
def refusedScenes (check : Check) : IO Unit := do
  let (sh, asked) ← opened #[Cad.settledDivisions]
  let sh ← pumpTo sh idle
  check "cad load: when the settled scene is refused the coarse one stays, with the reason"
    (shown? sh.st == some (1, Cad.coarseDivisions) && !(pane? sh.st).any (·.outOfDate) &&
      (edgeLines (frame sh.st)).size == 12 && tells sh.st &&
      (← asked.get) == steps.map (1, ·))
    s!"{shown? sh.st} {← asked.get} {(pane? sh.st).bind RunCad.workerText?}"
  App.Cad.closeAll sh
  let (sh, _) ← opened steps
  let sh ← pumpTo sh idle
  check "cad load: a solid without a scene at any resolution shows the reason and no edges"
    ((shown? sh.st).isNone && (edgeLines (frame sh.st)).isEmpty && tells sh.st)
    s!"{shown? sh.st} {(pane? sh.st).bind RunCad.workerText?}"
  App.Cad.closeAll sh

/-- The opener of the stand-in `w`, whose import goes on until `ready` holds, in the process `pid`,
and is of 6291 modules with those of Mathlib. -/
def importing (w : Worker) (ready : IO Bool) (pid : Nat) (cfg : Ideil.Project.CadWorker.Config) :
    App.CadOpener := fun src v text readAt? => do
  let s ← opener w false cfg src v text readAt?
  return { s with
    importPlan := pure (6291, true)
    start := fun p => do
      let (eng, h) ← s.start p
      let status := do
        let st ← eng.status
        if ← ready then return st
        return { st with busy := true, finished := none, progressLine := some 0 }
      return ({ eng with status }, { h with pid? := pure (some pid) }) }

/-- The view opened on the sample with the stand-in of `importing`, and what it says until it waits
for nothing or `ms` milliseconds are over. -/
def importRun (ready : IO Bool) (pid ms : Nat) (cfg : Ideil.Project.CadWorker.Config) :
    IO (Shell × Array String) := do
  let s := settle (cmd (start (← sampleText)) .cadViewSide).1
  let mut sh : Shell := { st := s, cadOpen? := some (importing (← Worker.new) ready pid cfg) }
  let mut said := #[]
  let t0 ← IO.monoMsNow
  while (← IO.monoMsNow) - t0 < ms do
    sh ← App.Cad.sync sh
    let jobs := sh.jobs
    sh := { sh with jobs := #[] }
    for t in jobs do
      unless ← IO.hasFinished t do
        sh := { sh with jobs := sh.jobs.push t }
        continue
      if let .ok e ← IO.wait t then sh := { sh with st := settle (update sh.st e).1 }
    if let some p := pane? sh.st then
      let t := RunCad.statusText p
      if said.back? != some t then said := said.push t
      if idle p || !p.failed.isEmpty then break
    IO.sleep 5
  return (sh, said)

/-- The words of a wait for the import, and what ends it. -/
def imports (check : Check) : IO Unit := do
  check "cad load: a short wait for the imports has no words of its own"
    ((Cad.Pane.loadingText? 1999 (some 6291) true).isNone) ""
  check "cad load: the words name the wait, Mathlib when it loads, and the time"
    (Cad.Pane.loadingText? 45300 (some 6291) true == some "loading Mathlib and the other imports \
        (6291 modules)… 45 s. The first time this can take minutes." &&
      Cad.Pane.loadingText? 3000 (some 0) false ==
        some "loading the imports… 3 s. The first time this can take minutes." &&
      Cad.Pane.loadingText? 13000 none false == some "asking Lake about the imports… 13 s") ""
  let cfg : Ideil.Project.CadWorker.Config := { elabMs := 600, lookMs := 100 }
  -- the import goes on in this process, which works all the time
  let stop ← IO.mkRef false
  let work ← IO.asTask (prio := .dedicated) do
    while !(← stop.get) do discard <| IO.sleep 0
  let t0 ← IO.monoMsNow
  let (sh, said) ← importRun (return (← IO.monoMsNow) > t0 + 3500) (← IO.Process.getPID).toNat
    60000 cfg
  check "cad load: an import that moves on is waited for past the bound of the elaboration"
    ((shown? sh.st).isSome && (pane? sh.st).any (·.failed.isEmpty)) s!"{said}"
  check "cad load: the view says that Mathlib loads, and for how long"
    (said.any fun t =>
      (t.splitOn "loading Mathlib and the other imports (6291 modules)… 2 s").length > 1)
    s!"{said}"
  check "cad load: the words go when the import is over"
    ((pane? sh.st).any (·.loading.isNone)) ""
  App.Cad.closeAll sh
  let (sh, said) ← importRun (pure false) (← IO.Process.getPID).toNat 60000
    { cfg with importMs := 1500 }
  check "cad load: an import that never ends is stopped at its own bound, with the reason"
    ((pane? sh.st).any fun p => p.failed.any fun (_, why) =>
      why == Ideil.Project.CadWorker.longImportText 1500) s!"{said}"
  App.Cad.closeAll sh
  stop.set true
  discard <| IO.wait work
  -- the import stands still: its process sleeps
  let child ← IO.Process.spawn { cmd := "/bin/sleep", args := #["60"], stdin := .null }
  let (sh, said) ← importRun (pure false) child.pid.toNat 60000 cfg
  check "cad load: an import that stands still ends with the reason"
    ((pane? sh.st).any fun p => p.failed.any fun (_, why) =>
      why == Ideil.Project.CadWorker.stillText 600) s!"{said}"
  App.Cad.closeAll sh
  child.kill
  discard child.wait

/-- Runs the checks of this module, reporting each through `check`. -/
def run (check : Check) : IO Unit := withSceneFolder check do
  refined check
  edited check
  refusedScenes check
  imports check

end LeanTests.CadLoad
