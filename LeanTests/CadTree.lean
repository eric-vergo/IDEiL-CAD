/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.RunCadTree
import LeanTests.CodeFolding
import LeanTests.LoftMode

/-!
# The rows of the CAD layout and its picture, as a user meets them

Run from `LeanTests/StubUnits.lean` (alone: `IDEIL_TEST_UNITS=LeanTests.CadTree.run`). The first
part runs while this module is elaborated, in the window of `LeanTests.LoftMode`: it opens a part in
the CAD layout, presses rows and the picture, edits, and gives the view the answers of the worker's
handlers. What it checks is what the rows say and which feature is selected. The second part checks
the words of a header in compiled code.
-/

namespace LeanTests.CadTree

open Lean
open Ideil Ideil.Core Ideil.Term Ideil.UI
open Ideil.Core.Cad (Built Call Feature)
open LeanTests.Support (Check)
open LeanTests.LoftMode (T src pane rest command within has)

/-- A part of three features, a function, a refused feature and one that rests on `sorry`. -/
def part : String := "open LeanKernel Solid

/-- The plate. -/
def base : Res Solid := .ok (block (vec 0 0 0) (vec 4 2 1))

def drilled : Res Solid := do return (← base) \\ cylinder (vec 1 1 (-1)) (vec 0 0 3) (1/4)

def bar (w : Rat) : Solid := block (vec 0 0 0) (vec w 1 1)

def big : Res Solid := do (← drilled).filleted (fun _ => true) 7

def hole : Solid := sorry

#cad drilled
"

/-- The rows on screen in the text column. -/
def rows : T (Array RowView) := do
  let s := (← get).st
  let t := if s.cur.kind == .text then s else s.swapped
  return t.rowsShown t.editorRows

/-- What the row `name` says after its name: the words and the state. -/
def says (name : String) : T (String × String) := do
  match (← rows).find? (·.header.name == name) with
  | some v => return (v.header.detail, v.header.state)
  | none => return ("no row", "")

/-- The name of the selected row, and whether it is open. -/
def selected : T (String × Bool) := do
  match (← rows).find? (·.selected) with
  | some v => return (v.header.name, v.row.isOpen)
  | none => return ("", false)

/-- A left click at a window point, and the time after which it is no double click any more. -/
def clickAt (x y : Nat) : T Unit := do
  let m := PaneScroll.at_ (← get).st .press x y
  LoftMode.send (.mouse m)
  LoftMode.send (.mouse { m with kind := .release })
  LoftMode.send (.tick ((← get).st.nowMs + multiClickMs))

/-- A left click on the header of the row `name`, near its name. -/
def clickRow (name : String) : T Unit := do
  let some (_, r) := (PxTargets.targets (← get).st).find? (·.1 == s!"row:{name}")
    | throw (IO.userError s!"no row {name}: {(PxTargets.targets (← get).st).map (·.1)} \
        {(← rows).map (·.header.name)} {(← get).st.message}")
  clickAt (r.x + r.w / 2) (r.y + r.h / 2)

/-- The feature of the faces selected in the picture. -/
def lit : T (Option Nat) := return (← get).st.cadFeatureOfSelection? src

/-- The failures of the gestures. -/
def failures (env : Environment) : IO (Array String) := do
  let out ← IO.mkRef #[]
  let check (name : String) (ok : Bool) : T Unit := do
    let p ← pane
    unless ok do out.modify (·.push s!"{name}: {(← get).st.message}; row {← selected}; \
      {(← rows).map fun v => (v.header.name, v.header.detail, v.header.state)}; \
      selected {repr p.sel.picked} of {← lit}; {p.failed.map (·.2.take 60)}")
  within (draws := true) (links := true) env part do
    modify fun w => { w with st := (w.st.switchTab 0).1 }
    command .cadLayout
    rest
    check "the text is shown as rows, all of them closed" ((← rows).size ≥ 6 &&
      (← rows).all (!·.row.isOpen))
    check "a row says what its feature is" ((← says "base").1 == "block 4 × 2 × 1" &&
      has (← says "drilled").1 "cylinder" && has (← says "drilled").1 "1/4" &&
      (← says "bar").1 == "function: block")
    check "a row says what the worker found" (((← says "base").2 == "built" ||
      (← says "base").2 == "approximate") && (← says "big").2 == "refused" &&
      (← says "hole").2 == "not evaluated" && (← says "bar").2 == "")
    check "a refused row has the reason under it"
      ((← rows).any fun v => v.header.name == "big" && v.notes.any (has · "radius 7"))
    -- row to picture
    clickRow "base"
    check "a click opens the code of the row" ((← selected) == ("base", true))
    rest
    check "and selects the faces of its feature" ((← lit) == some 0)
    let ofBase := (← pane).sel.picked.size
    clickRow "drilled"
    rest
    check "another row selects its own faces" ((← selected) == ("drilled", true) &&
      (← lit) == some 1 && (← pane).sel.picked.size != ofBase)
    clickRow "bar"
    rest
    check "a row without faces selects none" ((← selected).1 == "bar" && (← lit).isNone)
    -- picture to row
    command .foldAll
    rest
    let some (x, y, w, h) := (← get).st.swapped.ringView? | throw (IO.userError "no picture")
    clickAt (x + w / 2).toNat (y + h * 11 / 20).toNat
    rest
    let hit ← lit
    check "a click in the picture selects a face" hit.isSome
    let name := match hit with | some 0 => "base" | some 1 => "drilled" | _ => "?"
    check "its row is selected and stays closed" ((← selected) == (name, false))
    check "the picture keeps the face alone" ((← pane).sel.picked.size == 1)
    -- an edit
    clickRow "base"
    rest
    modify fun w =>
      let s := if w.st.cur.kind == .text then w.st else w.st.swapped
      { w with st := (s.editRanges #[⟨⟨3, 52⟩, ⟨3, 53⟩, "6"⟩] none).1 }
    LoftMode.send (.tick (← get).st.nowMs)
    check "an edit makes every state out of date at once"
      ((← says "base").2 == "out of date" && (← says "big").2 == "out of date")
    rest
    check "the states come back"
      ((← says "base").2 != "out of date" && (← says "big").2 == "refused")
    check "the feature of the row stays selected in the new solid" ((← lit) == some 0)
    -- the plain text
    command .cadLeanText
    check "Lean Text shows the text without rows" ((← rows).isEmpty)
    command .toggleRows
    check "and the switch of the rows leads back" (!(← rows).isEmpty &&
      !(← get).st.cadLayout.leanText)
    command .cadLayout
    check "without the layout the text is plain, as before" ((← rows).isEmpty)
  out.get

run_cmd do
  let bad ← failures (← getEnv)
  unless bad.isEmpty do throwError String.intercalate "\n" bad.toList

/-- The checks of the words. -/
def run (check : Check) : IO Unit := do
  let f : Feature := { decl := `a, name := "a", kind := .solid, span := ⟨⟨0, 0⟩, ⟨0, 9⟩⟩ }
  let states : List Built := [.notChecked, .built .exact #[], .built .rounded #[],
    .built .approximate #[], .refused "why" "" none, .broken, .notEvaluated "why", .outOfDate]
  let heads := states.map (RunCadTree.header toString f)
  check "cad tree: no state of a feature says that a thing is proved"
    (heads.all fun h => !has h.state "prove" && !has h.state "verif" && h.tone != .proved)
    s!"{heads.map (·.state)}"
  check "cad tree: only an exact solid is called built without a word more"
    ((heads.filter (·.state == "built")).length == 1) s!"{heads.map (·.state)}"
  check "cad tree: brackets go only where they are one pair round the whole"
    (["(1/4)", "(a) + (b)", "((1/2))", "x"].map RunCadTree.bare ==
      ["1/4", "(a) + (b)", "(1/2)", "x"]) ""
  check "cad tree: a theorem has the mark of its part beside it, and no word of proof"
    (states.all fun b => let (w, t) := RunCadTree.markOfPart f b
      !has w "prove" && t != .proved &&
        (!(b matches .built .approximate _) || w == "a: approximate")) ""
  let off := { f with suppressed := true }
  check "cad tree: a suppressed feature is struck, and a refusal in it still shows"
    ((RunCadTree.header toString off (.built .exact #[])).state == "suppressed" &&
      (RunCadTree.header toString off (.refused "why" "" none)).state == "refused") ""
  let r := RowView.resultParts? "volume 8 - 1/16·π ≈ 7.8, exact, not proved\narea 3"
  check "cad tree: the label of a volume is the state of its row, whole"
    (r == some ("volume 8 - 1/16·π ≈ 7.8", "exact, not proved")) s!"{repr r}"
  let r := RowView.resultParts? "Not confirmed now: volume about 2, approximate (at compilation)"
  check "cad tree: the words before a result and after its label stay"
    (r == some ("Not confirmed now: volume about 2", "approximate (at compilation)")) s!"{repr r}"

end LeanTests.CadTree
