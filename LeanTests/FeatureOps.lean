/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.RunFeatureOps
import LeanTests.CadTree
import Sketch

/-!
# A part made by clicks alone: the ribbon, the forms, the rows and the undo

Run from `LeanTests/StubUnits.lean` (alone: `IDEIL_TEST_UNITS=LeanTests.FeatureOps.run`). The first
part runs while this module is elaborated, in the window of `LeanTests.LoftMode` with the CAD layout
on. It begins with a part without a solid, presses buttons and rows, answers forms by the keys, and
gives the view the answers of the worker's handlers. What it checks is the text of the document, the
row that is selected and the picture. The second part checks keys, menus and first values in
compiled code.
-/

namespace LeanTests.FeatureOps

open Lean
open Ideil Ideil.Core Ideil.Term Ideil.UI
open LeanTests.Support (Check)
open LeanTests.LoftMode (T pane text rest command within has send src)
open LeanTests.CadTree (rows selected says clickAt clickRow)

/-- A part without a solid. -/
def empty : String := "/-!
# A part
-/

open LeanKernel Solid
"

/-- A press of the named target. -/
def press (name : String) (clicks : Nat := 1) : T Unit := do
  let some (_, r) := (PxTargets.targets (← get).st).find? (·.1 == name)
    | throw (IO.userError s!"no {name}: {(PxTargets.targets (← get).st).map (·.1)} \
        {(← get).st.message}")
  let (x, y) := (r.x + r.w / 2, r.y + r.h / 2)
  -- (the shell runs the command of a button of the ribbon or of the empty picture)
  if let some (.cmd c) := (VM.Hit.Map.of (← get).st).actionAt? x y then return ← command c
  let m := PaneScroll.at_ (← get).st .press x y
  for k in [1:clicks + 1] do
    send (.mouse { m with clicks := k })
    send (.mouse { m with kind := .release, clicks := k })

/-- The open form. -/
def form : T Form := do
  let some f := (← get).st.form? | throw (IO.userError s!"no form: {(← get).st.message}")
  return f

/-- The text of the field `id` of the open form. -/
def field (id : String) : T String := do
  match (← form).values.get? id with
  | some (.text t) | some (.choice t) => return t
  | some (.vector ts) => return " ".intercalate ts.toList
  | some (.picks ps) => return " ".intercalate (ps.map (·.label)).toList
  | _ => return "?"

/-- The value `v` in the field `id` of the open form. -/
def fill (id : String) (v : Form.Value) : T Unit := do
  discard form
  modify fun w => { w with st := w.st.modifyForm fun f =>
    let entries := f.entries.mapIdx fun i e =>
      if f.spec.fields[i]?.any (·.id == id) then Form.Entry.of v else e
    { f with entries }.changed }

/-- OK in the open form, then the worker's answers. -/
def ok : T Unit := do
  press "form.ok"
  rest

/-- The document's text as the focused column. -/
def onText : T Unit := do
  if (← get).st.cur.kind != .text then
    modify fun w => { w with st := w.st.swapped }

/-- The failures of the gestures. -/
def failures (env : Environment) : IO (Array String) := do
  let out ← IO.mkRef #[]
  let check (name : String) (ok : Bool) : T Unit := do
    unless ok do out.modify (·.push s!"{name}: {(← get).st.message}; row {← selected}; form \
      {(← get).st.form?.map fun f => (f.spec.title, f.note, f.values.map (·.1))}\n{← text}")
  within (draws := true) (links := true) env empty do
    modify fun w => { w with st := (w.st.switchTab 0).1 }
    command .cadLayout
    rest
    -- the first solid, from the button in the empty picture
    press "begin.cadBlock"
    check "the button opens the form of a block, with a free name"
      ((← form).spec.title == "Block" && (← field "name") == "block1" &&
        (← field "result") == "new")
    check "and writes nothing" ((← text) == empty)
    press "form.cancel"
    check "nor does Cancel" ((← text) == empty && (← get).st.form?.isNone)
    press "begin.cadBlock"
    fill "name" (.text "base")
    ok
    let one ← text
    check "OK writes the solid and shows it" (has one "def base : Res Solid := " &&
      has one "#cad base" && (← get).st.form?.isNone)
    check "its row is selected and closed" ((← selected) == ("base", false))
    check "the row above, open while it was the only one, is closed"
      ((← get).st.cur.fold.rows.all (!·.isOpen))
    check "the picture follows" ((← pane).shownScene?.isSome)
    -- more features from the ribbon
    let mut texts := #[empty, one]
    for (id, name) in [("cylinder", "pin"), ("ball", "knob"), ("cone", "tip"), ("ring", "rim")] do
      command (.cadOperation id)
      check s!"the selected feature is the one to join to: {id}"
        ((← field "result") == "join" && (← field "input") == (← selected).1)
      if id == "cylinder" then fill "result" (.choice "cut")
      fill "name" (.text name)
      ok
      check s!"written, its row selected and closed: {id}"
        (has (← text) s!"def {name} : Res Solid" &&
        (← selected) == (name, false) && (← get).st.form?.isNone)
      let p ← pane
      check s!"the whole part is in the picture: {id}" (p.shownScene?.any fun sc =>
        p.camera.fit sc.scene.box == p.camera)
      texts := texts.push (← text)
    check "the command shows the last one" (has (← text) "#cad rim")
    -- a form with an Apply button stays, for one more
    command (.cadOperation "ball")
    modify fun w => { w with st := w.st.modifyForm fun f =>
      { f with spec := { f.spec with apply := true } } }
    fill "name" (.text "eye")
    press "form.apply"
    rest
    check "Apply writes and keeps the form, with a free name and the new feature to join to"
      (has (← text) "def eye : Res Solid" && (← field "name") == "ball1" &&
        (← field "input") == "eye")
    press "form.cancel"
    onText
    command .undo
    rest
    check "and is one undo too" ((← text) == texts.back!)
    if (← selected).2 then clickRow "rim"
    clickRow "rim"
    check "a click opens its row at once" ((← selected) == ("rim", true))
    clickRow "rim"
    check "and another click closes it" ((← selected) == ("rim", false))
    -- a dimension, by a double click on the row
    press "row:base" 2
    check "a double click opens the form with the values of the text"
      ((← form).spec.title == "Block base" && (← form).target? == some "base")
    check "and leaves the row closed" ((← selected) == ("base", false))
    let s := (← get).st
    check "the form is as wide as its card" ((s.formPlace?).any fun p =>
      (PxTargets.targets s).any fun (n, r) => n == "row:base" && p.w + 12 == r.w)
    let some (id, _) := (← form).values.find? fun (_, v) => (v matches .vector _)
      | throw (IO.userError "no point in the form")
    fill id (.vector #["50", "20", "10"])
    ok
    check "OK changes the one dimension" (has (← text) "50" && (← text) != texts.back! &&
      (← selected) == ("base", false))
    texts := texts.push (← text)
    -- a new name, by the key of the closed row
    send (.key (.fn 2))
    check "F2 asks for the name of the feature" (match (← get).st.overlay with
      | some (.quickPick q) => q.title == RunFeatureOps.newNamePrompt
      | _ => false)
    modify fun w => { w with st := { w.st with overlay := none, pickAccepted? := some "plate" } }
    command .cadFeatureRename
    rest
    check "every use has the new name" (has (← text) "def plate" && !has (← text) "base" &&
      (← selected) == ("plate", false))
    texts := texts.push (← text)
    -- a name in use
    modify fun w => { w with st := { w.st with pickAccepted? := some "pin" } }
    command .cadFeatureRename
    check "a name in use is refused, at the row" ((← text) == texts.back! &&
      (← rows).any fun v => v.header.name == "plate" && !v.header.said.isEmpty)
    -- a refusal of the writer: the leancad of the build may not be able to switch a feature off
    command .cadFeatureSuppress
    rest
    if (← text) == texts.back! then
      check "a refusal of the writer stands in the row, and nothing is written"
        ((← rows).any fun v => v.header.name == "plate" && v.header.said.any fun t =>
          has t "switch" || has t "nothing would be left")
    else
      command .undo
      rest
    -- a feature that others use
    onText
    clickRow "knob"
    clickRow "knob"
    send (.key .delete)
    check "Delete lists who uses the feature" (match (← get).st.overlay with
      | some (.prompt d) => d.body.any (has · "used by tip")
      | _ => false)
    send (.key .enter)
    rest
    check "and gives them its input" (!has (← text) "knob" && has (← text) "def tip")
    texts := texts.push (← text)
    -- the end of the part
    clickRow "pin"
    clickRow "pin"
    command .cadShowUpTo
    rest
    check "the picture shows the part up to a row, and the row says so"
      ((← pane).parts.upTo? == some `pin &&
        (← rows).any fun v => v.header.name == "pin" && !v.header.said.isEmpty)
    command .cadShowUpTo
    rest
    check "again: the whole part" ((← pane).parts.upTo?.isNone && (← text) == texts.back!)
    -- everything back, one undo a feature
    for t in texts.pop.reverse do
      onText
      command .undo
      check "one undo takes one change back" ((← text) == t)
    check "to the empty part, byte for byte" ((← text) == empty)
  out.get

/-- A block and two sketches: a circle beside the Y axis, and an open line. -/
def sketched : String := "import SketchView
open LeanKernel Solid

def base : Res Solid := feature do return block (vec (-15) (-15) (-15)) (vec 15 15 15)

def round : Sketch := open Sketch.Build in sketch do
  let c ← point \"C\"
  let k ← circle \"ring\" c
  fix c 5 0
  radius k 2

def edge : Sketch := open Sketch.Build in sketch do
  let a ← point \"A\"
  let b ← point \"B\"
  let _ ← segment \"s1\" a b
  fix a 0 5
  fix b 20 5

#cad base
"

/-- The failures of the forms that take a sketch. -/
def sketchFailures (env : Environment) : IO (Array String) := do
  let out ← IO.mkRef #[]
  let check (name : String) (ok : Bool) : T Unit := do
    unless ok do out.modify (·.push s!"{name}: {(← get).st.message}; row {← selected}; form \
      {(← get).st.form?.map fun f => (f.spec.title, f.note, reprStr f.values)}\n{← text}")
  let change (row : String) (vs : Array (String × Form.Value)) : T Unit := do
    press s!"row:{row}" 2
    for (id, v) in vs do fill id v
    ok
  let picked (k : Form.PickKind) (names : Array String) : Form.Value :=
    .picks (names.map (Form.named k))
  within (links := true) env sketched do
    modify fun w => { w with st := (w.st.switchTab 0).1 }
    command .cadLayout
    rest
    onText
    clickRow "round"
    clickRow "round"
    command (.cadOperation "extrude")
    check "extrude begins with the sketch of the row, joined to the part"
      ((← field "sketch") == "round" && (← field "result") == "join" && (← field "input") == "base")
    fill "extent" (.choice "through")
    press "form.ok"
    check "through all is refused for a join" ((← get).st.form?.isSome && (← text) == sketched)
    fill "result" (.choice "cut")
    ok
    check "a cut through all" (has (← text) "def extrude1 : Res Solid := " &&
      has (← text) "(← base) \\ (← round.extrudeThrough (← base).extent)")
    let through ← text
    press "row:extrude1" 2
    check "a double click reads it back" ((← field "extent") == "through" &&
      (← field "result") == "cut" && (← field "sketch") == "round" && (← field "input") == "base")
    fill "extent" (.choice "even")
    fill "d" (.text "8")
    ok
    check "another extent is another function" (has (← text)
      "(← base) \\ (← round.extrude (-8 / 2) (8 / 2))" ||
      has (← text) "(← base) \\ (← round.extrude (-(8) / 2) (8 / 2))")
    press "row:extrude1" 2
    check "and its form has the one distance again"
      ((← field "d") == "8" && (← field "extent") == "even")
    press "form.cancel"
    onText
    command .undo
    check "one undo" ((← text) == through)
    rest
    change "extrude1" #[("result", .choice "new"), ("extent", .choice "one")]
    check "a new part has no earlier feature" (has (← text) "round.extrude 0 8" ||
      has (← text) "round.extrude 0 10")
    onText
    command .undo
    rest
    -- turned
    clickRow "round"
    clickRow "round"
    command (.cadOperation "revolve")
    check "revolve begins with the Y axis" ((← field "axis") == "Y" || (← field "axis") == "y")
    fill "result" (.choice "new")
    ok
    check "a whole turn writes no angle" (has (← text) "round.revolve .y\n")
    change "revolve1" #[("turn", .choice "angle"), ("degrees", .text "90")]
    check "an angle has its name" (has (← text) "round.revolve .y (degrees := 90)")
    -- split
    clickRow "extrude1"
    clickRow "extrude1"
    command (.cadOperation "split")
    check "a split begins with the sketch that nothing uses" ((← field "sketch") == "edge" &&
      (← field "by") == "turned" && (← field "input") == "extrude1")
    fill "name" (.text "top")
    ok
    check "a split gives bodies" (has (← text) "def top : Res Bodies := " &&
      has (← text) "(← extrude1).split (← edge.revolveCutter .y)")
    change "top" #[("swap", .flag true), ("plane", .choice "up")]
    check "the sides are swapped in the text" (has (← text)
      "edge.revolveCutter .y (plane := .xz) (swap := true)")
    press "row:top" 2
    check "and read back" ((← field "plane") == "up" && (← form).values.get? "swap"
      matches some (.flag true))
    press "form.cancel"
    command (.cadOperation "split")
    fill "name" (.text "bottom")
    fill "plane" (.choice "down")
    ok
    check "a second split takes all bodies" (has (← text)
      "(← top).split (← edge.revolveCutter .y (plane := .turned .xz 2))")
    change "bottom" #[("only", picked .body #["top.outside"])]
    check "or one of them" (has (← text) "(only := [\"top.outside\"])")
    -- a solid and bodies
    command (.cadOperation "ball")
    fill "result" (.choice "body")
    ok
    check "a new body beside the others" (has (← text) "(← bottom).withBody (ball ")
    -- a hole
    command (.cadOperation "hole")
    fill "input" (picked .feature #["base"])
    fill "at" (.choice "sketch")
    fill "sketch" (picked .sketch #["round"])
    fill "head" (.choice "bore")
    ok
    check "a hole at the points of a sketch" (has (← text)
      "(← base).drilledBy round (.through 2 (head := .counterbore 4 1))")
    change "hole1" #[("head", .choice "plain"), ("goes", .choice "blind")]
    check "to a depth, with a plain mouth" (has (← text) "(← base).drilledBy round (.blind 2 5)")
  out.get

run_cmd do
  let bad ← failures (← getEnv)
  unless bad.isEmpty do throwError String.intercalate "\n" bad.toList

run_cmd do
  let bad ← sketchFailures (← getEnv)
  unless bad.isEmpty do throwError String.intercalate "\n" bad.toList

/-- The checks of keys, menus and first values. -/
def run (check : Check) : IO Unit := do
  let ops := Core.Cad.Ops.table.map fun o => Command.cadOperation o.id
  check "feature ops: every operation of the table is in the palette and in the Part menu"
    (ops.all fun c => Command.all.contains c &&
      (MenuTree.items true "Part").any fun i => i.action == .command c) ""
  check "feature ops: the terminal has no Part menu"
    (!(MenuTree.topItems false).any (·.title == "Part")) ""
  check "feature ops: the keys of a closed row are not those of a text"
    (KeyMap.lookupRow (.key .delete {}) == some .cadFeatureDelete &&
      KeyMap.lookup .editor (.key .delete {}) != some .cadFeatureDelete &&
      (KeyMap.guiBindingFor .cadFeatureDelete).isNone) ""

end LeanTests.FeatureOps
