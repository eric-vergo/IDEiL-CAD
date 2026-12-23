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
* a solid with no scene at any resolution: no drawing, and the reason.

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
      let .cadScene v _ dir n := req | h.call req ms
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
  check "cad load: the coarse scene is shown first, current, and the settled one is asked for next"
    (shown? sh.st == some (1, Cad.coarseDivisions) &&
      ((pane? sh.st).any fun p => !p.outOfDate && p.next?.any fun
        | .scene _ _ n => n == Cad.settledDivisions
        | _ => false) &&
      (edgeLines (frame sh.st)).size == 12) s!"{shown? sh.st}"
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

/-- Runs the checks of this module, reporting each through `check`. -/
def run (check : Check) : IO Unit := withSceneFolder check do
  refined check
  edited check
  refusedScenes check

end LeanTests.CadLoad
