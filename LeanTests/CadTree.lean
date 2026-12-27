/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.RunCadTree
import LeanTests.CodeFolding
import LeanTests.LoftMode

/-!
# The rows of the CAD layout and its picture, as a user meets them

Run from `LeanTests/StubUnits.lean` (alone:
`IDEIL_TEST_UNITS=LeanTests.CadTree.gestures,LeanTests.CadTree.run`). The first part, `gestures`,
elaborates the text of files (`LeanTests.Support.inHeader`), in the window of `LeanTests.LoftMode`:
it opens a part in the CAD layout, presses rows and the picture, edits, and gives the view the
answers of the worker's handlers. What it checks is what the rows say and which feature is selected.
The second part checks the words of a header in compiled code.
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

/-- A left click at a window point. -/
def clickAt (x y : Nat) : T Unit := do
  let m := PaneScroll.at_ (← get).st .press x y
  LoftMode.send (.mouse m)
  LoftMode.send (.mouse { m with kind := .release })

/-- A left click on the header of the row `name`, near its name. -/
def clickRow (name : String) : T Unit := do
  let some (_, r) := (PxTargets.targets (← get).st).find? (·.1 == s!"row:{name}")
    | throw (IO.userError s!"no row {name}: {(PxTargets.targets (← get).st).map (·.1)} \
        {(← rows).map (·.header.name)} {(← get).st.message}")
  clickAt (r.x + r.w / 2) (r.y + r.h / 2)

/-- The feature of the faces selected in the picture. -/
def lit : T (Option Nat) := return (← get).st.cadFeatureOfSelection? src

/-- Lets the worker answer until the view asks for nothing more. The first `times` requests for the
state of `decl` fail with `why`. The result says how often that state was asked for. -/
def restLosing (decl : Lean.Name) (why : String) (times : Nat) : T Nat := do
  let mut asked := 0
  for i in [0:80] do
    LoftMode.send (.tick ((← get).st.nowMs + 400))
    match (← pane).next? with
    | some a@(.state _ d) =>
      if d == decl then asked := asked + 1
      if d == decl && asked ≤ times then
        modify fun w => { w with
          asks := w.asks + 1
          st := w.st.modifyCad src fun p => { p with asking := some (w.asks + 1) } }
        LoftMode.send (.app (.cadFailed src 1 (← get).asks a why false))
      else discard LoftMode.serveOne
    | some _ => discard LoftMode.serveOne
    | none => if i > 5 then break
  return asked

/-- The digit of the text that gives the width of the plate, changed to `t`. -/
def widen (t : String) : T Unit := do
  modify fun w =>
    let s := if w.st.cur.kind == .text then w.st else w.st.swapped
    { w with st := (s.editRanges #[⟨⟨3, 52⟩, ⟨3, 53⟩, t⟩] none).1 }

/-- The failures of the gestures. -/
def failures (env : Environment) : IO (Array String) := do
  let out ← IO.mkRef #[]
  let check (name : String) (ok : Bool) : T Unit := do
    let p ← pane
    LeanTests.Support.tried name ok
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
    let read := (← pane).version
    for _ in [0:20] do
      let p ← pane
      if p.version != read && (p.parts.of? p.version).isSome then break
      LoftMode.send (.tick ((← get).st.nowMs + 400))
      discard LoftMode.serveOne
    check "the text is read: the rows wait for their states"
      ((← says "base").2 == "checking…" && (← says "big").2 == "checking…" &&
        (← rows).any fun v => v.header.name == "base" && v.header.tone == .muted)
    rest
    check "the states come back"
      ((← says "base").2 != "out of date" && (← says "big").2 == "refused")
    check "the feature of the row stays selected in the new solid" ((← lit) == some 0)
    -- a state whose answer does not come
    widen "7"
    let asked ← restLosing `drilled "the CAD worker ended without an answer" 1
    check s!"a state that was lost is asked for again ({asked})" (asked == 2 &&
      ((← says "drilled").2 == "built" || (← says "drilled").2 == "approximate"))
    widen "8"
    let asked ← restLosing `drilled "the CAD worker ended without an answer" 99
    check s!"one that is lost twice is not asked for without an end, and its row says so ({asked})"
      (asked == 2 && (← says "drilled").2 == "not measured" &&
        (← says "base").2 != "out of date" && (← says "big").2 == "refused")
    widen "9"
    let asked ← restLosing `drilled Cad.Pane.lateState 99
    check s!"one that took too long is not asked for again, and its row says so ({asked})"
      (asked == 1 && (← says "drilled").2 == "not measured in time" &&
        (← rows).any fun v => v.header.name == "drilled" && v.header.tone == .muted &&
          v.header.why.any (has · "Refresh View"))
    modify fun w => { w with st := (w.st.modifyCad src fun p => { p with failed := #[] }) }
    rest
    check "a state that is asked for again after that is shown"
      ((← says "drilled").2 == "built" || (← says "drilled").2 == "approximate")
    -- a header without room for all its words
    let s := (← get).st
    if let some v := (← rows)[0]? then
      let long := "approximate (bounds on it are being computed)"
      let with_ (state : String) := { v with
        warnings := 4, header := { v.header with name := "#cad bodies1", detail := "", state } }
      let texts (state : String) := (PxRows.headerOps s (with_ state) 407 30).filterMap fun
        | .text _ _ t .. => some t
        | _ => none
      check "a long state gives way to the name of its row" ((texts long).contains "#cad bodies1" &&
        (texts long).contains "approximate")
      check "and the pointer shows it whole"
        ((PxRows.cutWords? s (with_ long) 407).any (has · long))
      check "a label that would say more without its end is not cut so"
        (!(texts "exact, not proved (at compilation of this file)").contains "exact, not proved")
    -- the plain text
    command .cadLeanText
    check "Lean Text shows the text without rows" ((← rows).isEmpty)
    command .toggleRows
    check "and the switch of the rows leads back" (!(← rows).isEmpty &&
      !(← get).st.cadLayout.leanText)
    command .cadLayout
    check "without the layout the text is plain, as before" ((← rows).isEmpty)
  out.get

/-- The gestures in a document that Lean elaborates, with the answers of the worker. -/
def gestures (check : Check) : IO Unit :=
  LeanTests.Support.inHeader check "cad tree, gestures" failures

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
        (!(b matches .built .approximate ..) || w == "a: approximate")) ""
  let off := { f with suppressed := true }
  check "cad tree: a suppressed feature is struck, and a refusal in it still shows"
    ((RunCadTree.header toString off (.built .exact #[])).state == "suppressed" &&
      (RunCadTree.header toString off (.refused "why" "" none)).state == "refused") ""
  -- bodies that overlap: a warning on the last feature, words in the open row of an earlier one
  let pair : Built := .built .exact #["a", "b"] (.overlap #[("ball", "split1.up")])
  let last := { f with decl := `b, name := "b", uses := #[0] }
  let rows := RunCadTree.facts { features := #[f, last] } (fun _ => pair) 1
  let row (i : Nat) := (rows[i]?.map (·.header)).getD {}
  let told := "ball and split1.up overlap."
  check "cad tree: bodies that overlap are a warning where no later feature makes room"
    ((row 1).said.contains told && (row 1).tone == .warn && (row 1).state == "built" &&
      (row 0).said.isEmpty && (row 0).notes.contains told && (row 0).tone == .plain) s!"{repr rows}"
  let seems : Built := .built .approximate #["a", "b"] (.overlap #[("a", "b")] true)
  let rows := RunCadTree.facts { features := #[f] } (fun _ => seems) 1
  check "cad tree: with recipes that are not exact, bodies only seem to overlap"
    (rows.any (·.header.said.contains "a and b seem to overlap.")) s!"{repr rows}"
  -- what a row says of a solid, and the way back into its form
  let of (callee : String) (args : List (String × String)) : Feature :=
    let args := args.map fun (name, text) => { name, text, kind := .number : Cad.Arg }
    { f with calls := #[{ operation := "x", callee, span := f.span, args := args.toArray }] }
  let cone := of "LeanKernel.Solid.frustum"
    [("p", "(vec 0 0 0)"), ("q", "(vec 0 0 10)"), ("r", "5"), ("s", "0")]
  let says := #[cone,
    of "LeanKernel.Solid.cylinder"
      [("p", "(vec 1 0 (-2))"), ("q", "(vec 1 0 (1/2))"), ("r", "(1/4)")],
    of "LeanKernel.Solid.cylinder" [("p", "(vec 0 0 0)"), ("q", "(vec 3 4 0)"), ("r", "w")],
    of "LeanKernel.Solid.ring"
      [("c", "(vec 0 0 0)"), ("a", "(vec 0 0 1)"), ("R", "10"), ("r", "2")],
    of "LeanKernel.Solid.ball" [("c", "(vec 0 0 0)"), ("r", "5")],
    of "LeanKernel.Gear.spur" [("module", "2"), ("teeth", "20"), ("width", "10")]].map
        (RunCadTree.looks · |>.2)
  check "cad tree: a solid says the numbers that matter first"
    (says == #["cone 5 → 0, height 10", "cylinder, radius 1/4, height 5/2", "cylinder, radius w",
      "ring, radius 10, tube 2", "ball, radius 5", "gear, module 2, 20 teeth"]) s!"{says}"
  let row (w : Nat) := PxRows.cutWords? (LeanTests.CadView.start "")
    { idx := 0, row := default, from_ := 0, to := 1, cut := 0, goesOn := false, selected := false
      header := { (RunCadTree.header toString cone .notChecked) with name := "tip" }
      notes := #[], errors := 0, warnings := 0, hasSorry := false } w
  check "cad tree: a header without room for its words has them whole for its tooltip"
    (row 120 == some "tip: cone 5 → 0, height 10" && (row 600).isNone) s!"{row 120} {row 600}"
  let fs : Cad.Features := { features := #[{ f with name := "plate" }] }
  let read (g : Feature) := (FormEdit.read fs g).map fun r =>
    (r.op.id, r.values.map fun (id, v) => (id, toString (repr v)))
  let solid : Cad.Arg := { name := "s", text := "(← plate)", kind := .solid, feature? := some 0 }
  let withInput (g : Feature) : Feature :=
    { g with calls := g.calls.map fun c => { c with args := #[solid] ++ c.args } }
  let round := withInput <| of "LeanKernel.Solid.filletedOn"
    [("edges", "[.edge \"plate.top\" \"plate.left\"]"), ("r", "1")]
  let edges := (FormEdit.read fs round).toOption.bind fun r => do
    let d ← r.op.fields.find? (·.kind == .edges)
    let (_, v) ← r.values.find? (·.1 == d.id)
    return v == .text "[.edge \"plate.top\" \"plate.left\"]"
  check "cad tree: the edges of a round come back as the text has them" (edges == some true)
    s!"{repr (read round)}"
  let raised := of "Sketch.extrude" [("sk", "plan"), ("lo", "0"), ("hi", "5")]
  let raised := { raised with calls := raised.calls.map fun c =>
    { c with args := c.args.map fun a =>
        if a.name == "sk" then { a with kind := .sketch } else a } }
  let sketch := (FormEdit.read fs raised).toOption.bind fun r =>
    (r.values.find? (·.1 == "sketch")).map (·.2 == .text "plan")
  check "cad tree: an extrusion comes back with its sketch" (sketch == some true)
    s!"{repr (read raised)}"
  -- a second gear begins in mesh with the first
  let gear := { of "LeanKernel.Gear.spur" [("module", "2"), ("teeth", "20"), ("width", "10"),
    ("bore", "5"), ("backlash", "0.1")] with name := "wheel" }
  let beside := { of "LeanKernel.Gear.spur" [("module", "2"), ("teeth", "40"), ("width", "10"),
    ("beside", "20")] with name := "second" }
  let formOf (g : Feature) : Array String := Id.run do
    let some o := Cad.Ops.find? "gear" | return #[]
    let (spec, first, taken) := RunFeatureOps.newForm { features := #[g] } o (some 0)
    let vs := (Form.start spec "" first none none taken).values
    return #["result", "stands"].map vs.choice ++ (vs.picks "input").map (·.label) ++
      #["module", "teeth", "bore", "backlash", "beside"].map vs.text
  check "cad tree: a form for a gear begins in mesh with the gear of the row"
    (formOf gear == #["body", "mesh", "wheel", "2", "12", "0", "0.1", "20"]) s!"{formOf gear}"
  check "cad tree: a gear away from the axis has none beside it"
    ((formOf beside).take 3 == #["body", "axis", "second"]) s!"{formOf beside}"
  let sizes (l : List (String × String)) : List String :=
    ["teeth", "beside"].map (Form.gearText · (l.toArray.map fun (id, t) => (id, .text t)))
  let told := sizes [("module", "2"), ("teeth", "20"), ("beside", "40")] ++
    sizes [("module", "2.5"), ("teeth", "17"), ("beside", "w")] ++
    sizes [("module", "1"), ("teeth", "40")]
  check "cad tree: the form of a gear tells its diameters and the distance of the axes"
    (told == ["Pitch diameter 40, tip 44, root 35.", "Distance of the axes: 60.",
      "Pitch diameter 42.5, tip 47.5, root 36.25.", "",
      "Pitch diameter 40, tip 42, root 37.5. So many teeth take a minute or more.", ""]) s!"{told}"
  let r := RowView.resultParts? "volume 8 - 1/16·π ≈ 7.8, exact, not proved\narea 3"
  check "cad tree: the label of a volume is the state of its row, whole"
    (r == some ("volume 8 - 1/16·π ≈ 7.8", "exact, not proved")) s!"{repr r}"
  let r := RowView.resultParts?
    "4 bodies, volume about 9.7, approximate (9.74 ± 0.01, computed bounds, not confirmed)"
  check "cad tree: the bounds of a volume go with it, and the row keeps its name and its label"
    (r == some ("4 bodies, volume about 9.7 (9.74 ± 0.01, computed bounds, not confirmed)",
      "approximate")) s!"{repr r}"
  let r := RowView.resultParts? "Not confirmed now: volume about 2, approximate (at compilation)"
  check "cad tree: the words before a result and after its label stay"
    (r == some ("Not confirmed now: volume about 2", "approximate (at compilation)")) s!"{repr r}"
  let r := RowView.withResult { name := "bodies1" }
    (some ("2 bodies, no volume for all of them together: a and b overlap\n" ++
      "  a: 8, exact, not proved"))
  check "cad tree: a part without a volume for all of its bodies says why in its row"
    (r.detail == "2 bodies, no volume for all of them together: a and b overlap" && r.state == "")
    s!"{r.detail}; {r.state}"

end LeanTests.CadTree
