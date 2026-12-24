/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanTests.LoftMode

/-!
# The rows of a part, the part up to a feature, and the linked selection

Run from `LeanTests/StubUnits.lean` (alone: `IDEIL_TEST_UNITS=LeanTests.PartRows.run`). The first
part runs while this module is elaborated, in the window of `LeanTests.LoftMode`: it opens a
document with its CAD view, runs the commands of the palette, and gives the view the answers of the
worker's handlers. What it checks is the solid shown, the words and the selection. The second part
checks in compiled code that each line of a text is in exactly one row, whatever the text is.
-/

namespace LeanTests.PartRows

open Lean
open Ideil Ideil.Core Ideil.Term Ideil.UI
open Ideil.Core.Cad (Built CommandKind)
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

run_cmd do
  let bad ← failures (← getEnv)
  unless bad.isEmpty do throwError String.intercalate "\n" bad.toList

/-! ## The rows -/

/-- Texts that a file can have while it is written. -/
def texts : List String := [part, "", "\n\n", "def", "/- open", "/-- open\ndef a := 1",
  "  x\n\ndef a",
  "import CadView\nimport Std\n\n/-!\n# Title\n\ntext\n-/\n\n-- alone\n\n\
    -- of a\n@[simp]\ndef a := 1\n\
    \n  where b := 2\n\ntheorem t : a = 1 := by\n  rfl\n\n#cad a\nset_option x true in\n#cad a\n",
  "def s := \"\ndef no := 1\n\"\ndef b := 2\n/- /- x -/\ndef no2 := 1\n-/ def c := 3\n",
  "mutual\ndef a := 1\nend\n)) junk\nmore\n\n\ndef z := 1 -- end"]

/-- True when `rs` give each of `n` lines to exactly one row, in order. -/
def whole (rs : Array Cad.Row) (n : Nat) : Bool :=
  (rs.foldl (fun (ok, at_) r => (ok && r.first == at_ && at_ < r.stop, r.stop)) (true, 0)) ==
    (true, n)

/-- The checks of the rows. -/
def run (check : Check) : IO Unit := do
  for (t, i) in texts.zipIdx do
    let all := (t.splitOn "\n").toArray
    -- every beginning of the text, as it is while someone writes it
    let bad := (Array.range (all.size + 1)).filter fun n =>
      !whole (Cad.rows (all.extract 0 n) none) n
    check s!"part rows: each line of text {i} is in one row" bad.isEmpty
      s!"{bad}: {repr (Cad.rows all none)}"
  let names (t : String) : Array (String × CommandKind × Nat × Nat) :=
    (Cad.rows (t.splitOn "\n").toArray none).map fun r => (r.name, r.kind, r.first, r.stop)
  let got := names (texts[7]!)
  check "part rows: the rows of a text that nobody has elaborated" (got == #[
    ("import", .header, 0, 3), ("", .note, 3, 9), ("", .note, 9, 11), ("a", .definition, 11, 17),
    ("t", .statement, 17, 20), ("#cad", .shown, 20, 21), ("set_option", .setting, 21, 22),
    ("#cad", .shown, 22, 24)]) s!"{repr got}"
  let got := names (texts[8]!)
  check "part rows: a word in a string or a comment starts no row"
    (got.map (·.1) == #["s", "b", ""]) s!"{repr got}"
  -- the worker's commands, with a comment and a piece that it does not have
  let lines := #["def a := 1", "", "-- of b", "def b := a", "junk", "", "def c := 1"]
  let span (a b n : Nat) : Ideil.Core.Cad.Span := ⟨⟨a, 0⟩, ⟨b, n⟩⟩
  let f : Ideil.Core.Cad.Features :=
    { version := 1
      commands := #[{ span := span 0 0 10, kind := .feature, name := "a", features := #[0] },
        { span := span 3 3 10, kind := .feature, name := "b", features := #[1] }] }
  let rs := Cad.rows lines (some f)
  check "part rows: the worker's commands, and the text where it has none"
    (rs.map (fun r => (r.name, r.kind, r.first, r.stop, r.features)) == #[
      ("a", .feature, 0, 2, #[0]), ("b", .feature, 2, 4, #[1]), ("", .note, 4, 6, #[]),
      ("c", .definition, 6, 7, #[])] && Cad.rowAt? rs 5 == some 2) s!"{repr rs}"
  let old : Ideil.Core.Cad.Features :=
    { f with commands := #[{ span := span 0 99 1, kind := .code }] }
  check "part rows: commands of a longer text are not used"
    (Cad.rows lines (some old) == Cad.rows lines none) ""
  -- states never outlive their text
  let a : Ideil.Core.Cad.Feature := { decl := `a, name := "a", kind := .solid, span := span 0 0 10 }
  let p : Cad.Parts := { list? := some { f with features := #[a] } }
  let p := p.withState 1 `a (.built .exact #[])
  check "part rows: a state is of one version"
    (p.stateOf 1 `a == .built .exact #[] && p.stateOf 2 `a == .outOfDate &&
      p.stateOf 1 `b == .notChecked) ""
  check "part rows: no state says that a thing is proved"
    ([Built.notChecked, .built .exact #[], .built .rounded #[], .built .approximate #[],
      .refused "" "" none, .broken, .notEvaluated "", .outOfDate].all fun b =>
        !has b.word "prove" && !has b.word "verif") ""

end LeanTests.PartRows
