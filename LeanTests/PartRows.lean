/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanTests.LoftMode

/-!
# The states of a part, the part up to a feature, and the linked selection

Run from `LeanTests/StubUnits.lean` (alone:
`IDEIL_TEST_UNITS=LeanTests.PartRows.gestures,LeanTests.PartRows.run`). The first part, `gestures`,
elaborates the text of files (`LeanTests.Support.inHeader`), in the window of `LeanTests.LoftMode`:
it opens a document with its CAD view, runs the commands of the palette, and gives the view the
answers of the worker's handlers. What it checks is the solid shown, the words and the selection.
The second part checks in compiled code that a state never outlives its text.
-/

namespace LeanTests.PartRows

open Lean
open Ideil Ideil.Core Ideil.Term Ideil.UI
open Ideil.Core.Cad (Built)
open LeanTests.Support (Check)
open LeanTests.LoftMode (T src pane rest command within has)

/-- A part of three features, a function, a refused feature and one that rests on `sorry`. -/
def part : String := "open LeanKernel Solid

/-- The plate. -/
def base : Res Solid := .ok (block (vec 0 0 0) (vec 4 2 1))

-- one bore
def drilled : Res Solid := do return (← base) \\ block (vec 1 1 (-1)) (vec 2 3 2)

def bar (w : Rat) : Solid := block (vec 0 0 0) (vec w 1 1)

def big : Res Solid := do (← drilled).filleted (fun _ => true) 7

def hole : Solid := sorry

#cad drilled
"

/-- Runs a command of the text with the cursor on the line `l`. -/
def atLine (l : Nat) (c : UI.Command) : T Unit := do
  modify fun w =>
    let (s, _) := w.st.switchTab 0
    let s := s.modifyDoc fun d => { d with buf := d.buf.setCursor ⟨l, 4⟩ }
    { w with st := (update s (.app (.command c))).1 }
  let i := ((← get).st.docs.findIdx? (·.kind.isCad)).getD 1
  modify fun w => { w with st := LeanTests.CadView.settle (w.st.switchTab i).1 }

/-- The part of the box of the solid shown, as whole numbers. -/
def box : T (Option (Int × Int × Int)) := do
  let some sc := (← pane).shownScene? | return none
  let hi := sc.scene.box.hi
  return some (hi.x.round.toInt64.toInt, hi.y.round.toInt64.toInt, hi.z.round.toInt64.toInt)

/-- How many faces the solid shown has. -/
def faces : T Nat := return ((← pane).shownScene?.map (·.scene.faces.size)).getD 0

/-- True for a feature that is built, with any mark: the environment of these tests is not the one
of a document, so what it loads counts against the word "exact". -/
def isBuilt (b : Built) : Bool := b matches .built ..

/-- The failures of the gestures. -/
def failures (env : Environment) : IO (Array String) := do
  let out ← IO.mkRef #[]
  let check (name : String) (ok : Bool) : T Unit := do
    let p ← pane
    LeanTests.Support.tried name ok
    unless ok do out.modify (·.push s!"{name}: {(← get).st.message}; up to {p.parts.upTo?}, pick \
      {p.pick}, {← faces} faces, box {← box}, selected {repr p.sel.picked}; \
      {p.failed.map (·.2.take 60)}; \
      {p.parts.states.map fun k => (k.decl, k.version, k.built.word)}")
  within (draws := true) (links := true) env part do
    let whole := (← pane).pick
    let n ← faces
    check "the view knows the features and draws the solid of the command"
      (((← get).st.cadFeaturesNow? src).any (·.features.size == 5) && n > 6)
    let camera := (← pane).camera
    atLine 3 .cadShowUpTo
    rest
    check "the part up to the first feature: a block" ((← faces) == 6 &&
      (← pane).pick == some `base && (← box) == some (4, 2, 1))
    check "the camera stays" ((← pane).camera.half == camera.half)
    check "its state is asked for by itself"
      (isBuilt ((← pane).featureState `base))
    check "the state of another is not" ((← pane).featureState `drilled == .notChecked)
    -- an edit below keeps the feature shown
    modify fun w =>
      let (s, _) := w.st.switchTab 0
      let (s, _) := s.editRanges #[⟨⟨3, 52⟩, ⟨3, 53⟩, "5"⟩] none
      { w with st := (s.switchTab 1).1 }
    check "an edit makes the state out of date at once"
      ((← get).st.cadFeatureState src `base == .outOfDate)
    rest
    check "after an edit the part up to the same feature is shown"
      ((← pane).parts.upTo? == some `base && (← box) == some (5, 2, 1) &&
        isBuilt ((← pane).featureState `base))
    command .cadShowWhole
    rest
    check "the whole part again" ((← pane).pick == whole && (← faces) == n &&
      (← pane).parts.upTo?.isNone)
    -- what has no shape says why
    for (l, words) in [(8, "function"), (0, "no feature")] do
      atLine l .cadShowUpTo
      check s!"no part up to line {l + 1}, with the reason"
        (has (← get).st.message words && (← pane).pick == whole)
    for (l, decl, words) in [(10, `big, "radius 7"), (12, `hole, "sorry")] do
      atLine l .cadShowUpTo
      rest
      let p ← pane
      let b := p.featureState decl
      check s!"{decl} has no picture, and its row the reason" (p.shownScene?.isNone && (match b with
        | .refused why .. | .notEvaluated why => has why words
        | _ => false))
    command .cadShowWhole
    rest
    -- the states of the rows on the screen
    modify fun w => { w with st := w.st.cadWantStates src #[`base, `bar, `drilled] }
    rest
    check "the states that the rows ask for" ((← pane).parts.nextState? (← pane).version == none &&
      isBuilt ((← pane).featureState `drilled) &&
      (← pane).featureState `bar == .notChecked)
    let p ← pane
    let parts := { p.parts with states := #[], first := #[] }
    check "a request for a state that failed does not hold back the next ones"
      (parts.nextState? p.version == some `base &&
        parts.nextState? p.version (· == `base) == some `drilled)
    -- row to picture, picture to row
    match (← get).st.cadSelectFeature src `base with
    | .error e => check s!"a row selects its faces: {e}" false
    | .ok s => modify fun w => { w with st := s }
    let ofBase := (← pane).sel.picked.size
    check "a row selects the faces that its text made" (ofBase ≥ 4 && ofBase < n)
    check "a face names its feature" ((← get).st.cadFeatureOfSelection? src == some 0)
    atLine 6 .cadSelectFeature
    let ofDrilled := (← pane).sel.picked.size
    check "the text at the cursor selects the faces of its feature" (ofDrilled > 0 &&
      ofDrilled + ofBase == n && (← get).st.cadFeatureOfSelection? src == some 1)
    command .cadShowUpTo
    rest
    check "the part up to the feature of the selected face" ((← pane).parts.upTo? == some `drilled)
    -- the feature shown is deleted
    modify fun w =>
      let (s, _) := w.st.switchTab 0
      let (s, _) := s.editRanges #[⟨⟨6, 0⟩, ⟨6, 80⟩, ""⟩, ⟨⟨14, 5⟩, ⟨14, 12⟩, "base"⟩] none
      { w with st := (s.switchTab 1).1 }
    rest
    check "without its feature the view shows the solid of the command"
      ((← pane).parts.upTo?.isNone && (← faces) == 6)
  -- a document without a `#cad` command still shows its features
  within (draws := true) env "open LeanKernel Solid\n\ndef one := ball (vec 0 0 0) 1\n" do
    atLine 2 .cadShowUpTo
    rest
    check "a feature without a #cad command" ((← pane).shownScene?.isSome)
  out.get

/-- The gestures in a document that Lean elaborates, with the answers of the worker. -/
def gestures (check : Check) : IO Unit :=
  LeanTests.Support.inHeader check "part rows, gestures" failures

/-! ## The states -/

/-- The checks of the states. -/
def run (check : Check) : IO Unit := do
  -- states never outlive their text
  let a : Ideil.Core.Cad.Feature :=
    { decl := `a, name := "a", kind := .solid, span := ⟨⟨0, 0⟩, ⟨0, 10⟩⟩ }
  let p : Cad.Parts := { list? := some { version := 1, features := #[a] } }
  let p := p.withState 1 `a (.built .exact #[])
  check "part rows: a state is of one version"
    (p.stateOf 1 `a == .built .exact #[] && p.stateOf 2 `a == .outOfDate &&
      p.stateOf 1 `b == .notChecked) ""
  check "part rows: no state says that a thing is proved"
    ([Built.notChecked, .built .exact #[], .built .rounded #[], .built .approximate #[],
      .refused "" "" none, .broken, .notEvaluated "", .outOfDate].all fun b =>
        !has b.word "prove" && !has b.word "verif") ""

end LeanTests.PartRows
