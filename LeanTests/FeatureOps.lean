/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.RunFeatureOps
import LeanTests.CadTree
import Sketch
import SketchView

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

/-- OK in the open form; by Enter when a long form has the button out of sight. -/
def accept : T Unit := do
  if (PxTargets.targets (← get).st).any (·.1 == "form.ok") then press "form.ok" else
    send (.key .enter)

/-- OK in the open form, then the worker's answers. -/
def ok : T Unit := do
  accept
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
    -- a part that stands alone, far larger than the one in the picture
    command (.cadOperation "ball")
    fill "result" (.choice "new")
    fill "r" (.text "500")
    fill "name" (.text "globe")
    ok
    let p ← pane
    check "a new part that stands alone is seen whole" (p.shownScene?.any fun sc =>
      sc.decl.toString == "globe" && p.camera.fit sc.scene.box == p.camera)
    onText
    command .undo
    rest
    modify fun w => { w with st := w.st.setAllRows false }
    clickRow "rim"
    clickRow "rim"
    check "the last row again" ((← text) == texts.back! && (← selected) == ("rim", false))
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
    -- (an undo opens the row where the text changed)
    modify fun w => { w with st := w.st.setAllRows false }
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
    change "bottom" #[("plane", .choice "six"), ("only", picked .body #[])]
    check "or all six directions in one feature" (has (← text)
      "(← top).splitEach (← edge.revolveCutters .y)")
    press "row:bottom" 2
    check "which is read back" ((← field "plane") == "six" && (← field "by") == "turned")
    press "form.cancel"
    onText
    command .undo
    rest
    -- a solid and bodies
    command (.cadOperation "ball")
    fill "result" (.choice "body")
    ok
    check "a new body beside the others" (has (← text) "(← bottom).withBody (ball ")
    command (.cadOperation "keep")
    fill "only" (picked .body #["top.inside"])
    fill "mode" (.choice "delete")
    ok
    check "bodies are taken away" (has (← text) ").without [\"top.inside\"]")
    command (.cadOperation "keep")
    fill "only" (picked .body #["top.outside.bottom.inside"])
    ok
    check "or kept" (has (← text) ").keep [\"top.outside.bottom.inside\"]")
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

/-- A plate with an upright. -/
def bracket : String := "open LeanKernel Solid

/-- The plate. -/
def base : Res Solid := feature do
  return block (vec 0 0 0) (vec 60 40 10)

/-- The upright. -/
def wall : Res Solid := feature do
  return (← base) ∪ block (vec 0 0 10) (vec 10 40 40)

#cad wall
"

/-- A click in the picture where the point `(x, y, z)` of the solid is seen. -/
def clickSolid (x y z : Float) : T Unit := do
  let s := (← get).st
  let s := if s.cur.kind.isCad then s else s.swapped
  let some g := RunCad.geom? (layout s) s.cur.cad | throw (IO.userError "no picture")
  let (u, v) := s.cur.cad.camera.project ⟨x, y, z⟩
  let (a, b) := g.ofView u v
  clickAt (LeanTests.CadView.rnd a) (LeanTests.CadView.rnd b)

/-- The failures of the forms that take edges and faces, with leancad's own scenes, picks and
refusals. -/
def dressFailures (env : Environment) : IO (Array String) := do
  let out ← IO.mkRef #[]
  let check (name : String) (ok : Bool) : T Unit := do
    unless ok do out.modify (·.push s!"{name}: {(← get).st.message}; row {← selected}; form \
      {repr ((← get).st.form?.map fun f => (f.spec.title, f.note, f.status.say, f.values))}\n\
      {(← pane).failed.map (·.2.take 200)} {(← pane).facts?.isSome} {(← pane).outOfDate}\n\
      {← text}")
  let picks (id : String) : T (Array Form.Picked) := return (← form).values.picks id
  let shot : T Nat := return ((← pane).sel.shown).size
  -- (by the Tab key: a long form can have the field out of sight)
  let liveAt (id : String) : T Unit := do
    for _ in [0:40] do
      let f ← form
      if f.live.any fun i => f.spec.fields[i]?.any (·.id == id) then return
      send (.key .tab)
    throw (IO.userError s!"no field {id} by the Tab key")
  let begin (id input : String) : T Unit := do
    clickRow input
    rest
    command (.cadOperation id)
    rest
  -- a control that is not there ends the run; what failed before it is told too
  let within (text : String) (t : T Unit) : IO Unit := do
    try within (draws := true) (links := true) (tries := true) env text t
    catch e => out.modify (·.push (toString e))
  within bracket do
    modify fun w => { w with st := (w.st.switchTab 0).1 }
    command .cadLayout
    rest
    -- (from a corner, where no two of the edges clicked lie behind each other)
    command .cadIso
    rest
    begin "round" "wall"
    -- edges, one after the other
    clickSolid 60 0 5
    clickSolid 60 40 5
    check "two clicks take two edges, each marked" ((← picks "edges").size == 2 && (← shot) == 2)
    check "a line says between which faces the edge is"
      ((← picks "edges").all fun p => has p.label "right" && has p.label "base")
    clickSolid 60 40 5
    check "a second click takes the edge out" ((← picks "edges").size == 1 && (← shot) == 1)
    press "form.offer:edges.0"
    check "a button takes all edges of the plate alone" ((← picks "edges").size > 2)
    press "form.clear:edges"
    clickSolid 60 0 5
    clickSolid 60 40 5
    -- a radius that does not fit
    fill "r" (.text "30")
    rest
    check "leancad's largest radius is offered while the form is open" ((← form).fixNow?.isSome &&
      !(← form).status.ok)
    press "form.fix"
    rest
    check "and it is not refused" ((← form).fixNow?.isNone && (← form).status.ok)
    fill "r" (.text "4")
    fill "name" (.text "soft")
    ok
    let one ← text
    check "a round on edges clicked in the picture" (has one "def soft : Res Solid :=" &&
      has one ".filletedOn [.edge \"base." && has one "] 4" && has one "#cad soft")
    -- read back, with a second radius
    press "row:soft" 2
    rest
    check "a double click reads the edges back and marks them"
      ((← picks "edges").size == 2 && (← shot) == 2 && (← field "r") == "4")
    check "the picture shows the feature that is rounded"
      ((← pane).parts.upTo?.any (·.toString == "wall"))
    fill "sets" (.choice "two")
    liveAt "edges2"
    clickSolid 5 0 40
    fill "r2" (.text "2")
    ok
    check "two radii in one feature" (has (← text) ".filletedOnEach [([.edge " &&
      has (← text) "], 4), ([.edge " && has (← text) "], 2)]")
    check "and the picture shows the part again" ((← pane).parts.upTo?.isNone)
    onText
    command .undo
    check "one undo" ((← text) == one)
    rest
    -- a chamfer with two sizes: the first faces come by themselves
    begin "chamfer" "soft"
    fill "how" (.choice "two")
    clickSolid 5 0 40
    rest
    check "the form chooses a first face for the edge" ((← picks "first").size == 1)
    fill "e" (.text "2")
    ok
    check "a chamfer with two sizes" (has (← text) ".chamferedOn [.edge " &&
      has (← text) "(.two 1 2) (first := [.face ")
    onText
    command .undo
    rest
    -- a shell that a round stands before; the faces that its row lights up are not picked
    begin "shell" "soft"
    check "the faces of the selected row are not taken over" ((← picks "faces").isEmpty)
    clickSolid 60 20 5
    rest
    check "the row that stands in the way is named, with a button"
      (has (← form).status.say "soft" && (← form).fixNow?.any (·.label == "Put it before soft"))
    press "form.fix"
    rest
    check "and before that row it is not refused" ((← form).status.ok && (← form).fixNow?.isNone)
    ok
    let order ← text
    check "the shell stands before the round" (has order "(← wall).shelledOn [" &&
      has order "(← shell1).filletedOn [")
    onText
    command .undo
    rest
    -- a shell open at a face
    begin "shell" "wall"
    clickSolid 60 20 5
    fill "t" (.text "40")
    rest
    check "a wall that is too thick, with one that fits" (← form).fixNow?.isSome
    fill "t" (.text "2")
    ok
    check "a shell open at a face" (has (← text) ".shelledOn [.face \"base.right\"] 2")
    onText
    command .undo
    rest
    -- a draft along a face that is clicked
    begin "draft" "wall"
    clickSolid 60 20 5
    liveAt "pull"
    clickSolid 30 20 10
    check "a click on a flat face gives the direction and the level"
      ((← field "pull") == "0 0 1" && (← field "level") == "10")
    ok
    check "a draft along a face" (has (← text)
      ".draftedOn [.face \"base.right\"] (vec 0 0 1) 10 ")
  -- a part of two bodies: the body of the edge clicked is the one that changes
  let halves := bracket.replace "#cad wall" "def halves : Res Bodies := feature do
  return (← base).split (halfSpace (vec 0 1 0) 20)

#cad halves"
  within halves do
    modify fun w => { w with st := (w.st.switchTab 0).1 }
    command .cadLayout
    rest
    -- (from a corner, where no two of the edges clicked lie behind each other)
    command .cadIso
    rest
    begin "round" "halves"
    clickSolid 60 0 5
    let bodies := (← picks "bodies").map (·.label)
    check "the body of the edge is filled in" (bodies.size == 1)
    clickSolid 60 40 5
    check "an edge of another body is not taken, with the reason"
      ((← picks "edges").size == 1 && has (← form).note "one body at a time")
    ok
    check "the round is of that body" (has (← text) s!"(← halves).on \"{bodies[0]?.getD ""}\"")
  out.get

/-- A flange with a drill beside it, and two outlines at two heights. -/
def flange : String := "import SketchView
open LeanKernel Solid

def disc : Res Solid := feature do return cylinder (vec 0 0 0) (vec 0 0 8) 40

def drill : Res Solid := feature do return cylinder (vec 30 0 (-1)) (vec 30 0 9) 4

def foot : Sketch := open Sketch.Build in sketch do
  let c ← point \"C\"
  let k ← circle \"ring\" c
  fix c 0 0
  radius k 20

def mouth : Sketch := open Sketch.Build in sketch (plane := .offset .xy 30) do
  let c ← point \"C\"
  let k ← circle \"ring\" c
  fix c 0 0
  radius k 10

#cad disc
"

/-- The failures of the forms for copies, lofts and approximate shapes, and of moved features. -/
def copyFailures (env : Environment) : IO (Array String) := do
  let out ← IO.mkRef #[]
  let check (name : String) (ok : Bool) : T Unit := do
    unless ok do out.modify (·.push s!"{name}: {(← get).st.message}; row {← selected}; form \
      {(← get).st.form?.map fun f =>
        (f.spec.title, f.note, f.troubles.map (·.say), f.status.say)}\n{← text}")
  let picked (k : Form.PickKind) (names : Array String) : Form.Value :=
    .picks (names.map (Form.named k))
  let undone (what before : String) : T Unit := do
    onText
    command .undo
    check s!"one undo takes it back: {what}" ((← text) == before)
    rest
  let refused (what word : String) : T Unit := do
    let before ← text
    accept
    check s!"refused in the form: {what}" ((← get).st.form?.isSome && (← text) == before &&
      (← form).troubles.any fun t => has t.say word)
  -- a control that is not there ends the run; what failed before it is told too
  let within (text : String) (t : T Unit) : IO Unit := do
    try within (links := true) env text t catch e => out.modify (·.push (toString e))
  -- a file that shows only a sketch: the picture leaves it for the preview, and shows the part
  within (flange.replace "#cad disc" "#sketch mouth") do
    modify fun w => { w with st := (w.st.switchTab 0).1 }
    command .cadLayout
    rest
    let sketch : T Bool := return (← LeanTests.LoftMode.pane).picksSketch
    let before ← sketch
    command (.cadOperation "loft")
    check "a form leaves the sketch that a command shows" (before && !(← sketch))
    fill "result" (.choice "new")
    ok
    check "and the picture shows the loft"
      (!(← sketch) && (← LeanTests.LoftMode.pane).pick.isSome)
  within flange do
    modify fun w => { w with st := (w.st.switchTab 0).1 }
    command .cadLayout
    rest
    -- a bolt circle
    clickRow "disc"
    clickRow "disc"
    command (.cadOperation "pattern")
    check "a pattern begins with the solid beside the part as its tool"
      ((← field "what") == "cut" && (← field "tool") == "drill" && (← field "input") == "disc")
    fill "layout" (.choice "round")
    fill "count" (.text "1/2")
    refused "half a copy" "whole number"
    fill "count" (.text "201")
    refused "too many copies" "most 200"
    fill "count" (.text "8")
    fill "without" (.text "3")
    ok
    let bolted ← text
    check "a bolt circle with one hole left out" (has bolted
      "(← disc).cutAround (← drill) .z 8 (without := [\"3\"])")
    press "row:pattern1" 2
    check "a double click reads it back" ((← field "layout") == "round" &&
      (← field "count") == "8" && (← field "without") == "3" && (← field "tool") == "drill")
    fill "count" (.text "12")
    ok
    check "another count, and the same copy left out" (has (← text) ".z 12 (without := [\"3\"])")
    undone "a count" bolted
    -- the same as a grid
    press "row:pattern1" 2
    fill "layout" (.choice "grid")
    fill "count" (.text "20")
    fill "count2" (.text "11")
    refused "too many in all" "in all"
    fill "count2" (.text "3")
    fill "without" (.text "")
    ok
    check "another layout is another function" (has (← text) "(← disc).cutAlong (← drill) " &&
      has (← text) "(count2 := 3)" && !has (← text) "cutAround")
    undone "a layout" bolted
    -- the mirror
    clickRow "pattern1"
    clickRow "pattern1"
    command (.cadOperation "mirror")
    check "a mirror begins with the row" ((← field "input") == "pattern1")
    fill "where" (.choice "off")
    fill "offset" (.text "-50")
    ok
    check "a mirror in a plane beside YZ"
      (has (← text) "(← pattern1).mirrored (.offset .yz (-50))")
    let mirrored ← text
    press "row:mirror1" 2
    check "and read back" ((← field "where") == "off" && (← field "offset") == "-50" &&
      (← field "keeps") == "joined")
    fill "keeps" (.choice "image")
    ok
    check "only the image" (has (← text) "(keep := false)")
    undone "the result" mirrored
    press "row:mirror1" 2
    fill "keeps" (.choice "apart")
    ok
    check "as bodies" (has (← text) "def mirror1 : Res Bodies := " &&
      has (← text) ".mirroredApart (.offset .yz (-50))")
    undone "bodies" mirrored
    -- a loft
    command (.cadOperation "loft")
    check "a loft begins with the sketches that nothing uses"
      ((← field "from") == "sketch" && (← field "sketches") == "foot mouth")
    fill "result" (.choice "new")
    fill "skin" (.choice "straight")
    fill "below" (.choice "square")
    refused "a straight skin with a square end" "straight skin"
    fill "skin" (.choice "smooth")
    fill "above" (.choice "lean")
    ok
    let lofted ← text
    check "a loft through two sketches" (has lofted "Sketch.loft [foot, mouth]" &&
      has lofted "(below := .square)" && has lofted "(above := .leaning 15)")
    press "row:loft1" 2
    check "and read back" ((← field "sketches") == "foot mouth" && (← field "above") == "lean" &&
      (← field "aboveLean") == "15")
    fill "matching" (.choice "inOrder")
    ok
    check "another matching" (has (← text) "(matching := .inOrder)")
    undone "a matching" lofted
  -- approximate shapes say so before OK
  within flange do
    modify fun w => { w with st := (w.st.switchTab 0).1 }
    command .cadLayout
    rest
    clickRow "disc"
    clickRow "disc"
    for id in ["thread", "pipe", "smooth"] do
      command (.cadOperation id)
      check s!"the form says approximate: {id}" (has (← form).spec.title Form.approximateWord &&
        (← form).spec.approximate)
      if id == "thread" then
        fill "result" (.choice "new")
        fill "way" (.choice "into")
        ok
        check "a thread into the part" (has (← text) "Approx.thread 10 (3/2) 20" ||
          has (← text) "Approx.thread 10 (3 / 2) 20")
        check "the plane is turned over" (has (← text) "(plane := .over .xy)")
        press "row:thread1" 2
        check "and read back" ((← field "way") == "into" && (← field "plane") == "XY")
      press "form.cancel"
  -- in the middle of the part, and moved
  within flange do
    modify fun w => { w with st := (w.st.switchTab 0).1 }
    command .cadLayout
    rest
    let order : T (List String) := return (← rows).toList.map (·.header.name)
    clickRow "disc"
    clickRow "disc"
    command (.cadOperation "ball")
    fill "result" (.choice "new")
    ok
    let inserted ← text
    check "a new feature stands below the selected row"
      (((inserted.splitOn "def ball1")[0]!.splitOn "def drill").length == 1)
    command .cadFeatureUp
    rest
    check "Move Up puts it above the row before" ((← text) != inserted &&
      (((← text).splitOn "def disc")[0]!.splitOn "def ball1").length == 2 &&
      (← selected).1 == "ball1")
    let up ← text
    command .cadFeatureUp
    rest
    check "the first row goes no further up" ((← text) == up && !(← get).st.message.isEmpty)
    command .cadFeatureDown
    rest
    check "Move Down puts it back" ((← text) == inserted)
    undone "a move" up
    undone "the move before" inserted
    -- dragged
    let place (row : String) : T (Nat × Nat) := do
      let some (_, r) := (PxTargets.targets (← get).st).find? (·.1 == s!"row:{row}")
        | throw (IO.userError s!"no row {row}: {← order}")
      return (r.x + r.w / 2, r.y + r.h / 2)
    let drag (row to : String) (letGo : Bool := true) : T Unit := do
      let (x, y) ← place row
      let (u, v) ← place to
      let m := PaneScroll.at_ (← get).st .press x y
      let n := { PaneScroll.at_ (← get).st .drag u v with button := .left }
      send (.mouse m)
      send (.mouse n)
      if letGo then send (.mouse { n with kind := .release })
      rest
    if (← selected).2 then clickRow "ball1"
    drag "ball1" "drill" (letGo := false)
    check "the place where the row lands is marked and said" ((← get).st.rowDrag?.any
      (·.over? == some ("drill", true)) && has (← get).st.message "ball1 goes below drill")
    send (.key .esc)
    check "Escape leaves it" ((← text) == inserted && (← get).st.rowDrag?.isNone)
    let (u, v) ← place "drill"
    send (.mouse { PaneScroll.at_ (← get).st .press u v with kind := .release })
    check "and letting go then moves nothing" ((← text) == inserted)
    drag "ball1" "drill"
    check "let go below another row" ((← text) != inserted &&
      (((← text).splitOn "def ball1")[0]!.splitOn "def drill").length == 2 &&
      (← get).st.rowDrag?.isNone)
    check "a row that was dragged is as closed as before" ((← selected) == ("ball1", false))
    undone "a drag" inserted
    -- a round of the ball stands on it
    clickRow "ball1"
    clickRow "ball1"
    command (.cadOperation "cylinder")
    fill "input" (picked .feature #["ball1"])
    ok
    let joined ← text
    check "a feature that uses the one above" (has joined "(← ball1) ∪ cylinder")
    drag "cylinder1" "disc"
    check "a row does not land above what it uses" ((← text) == joined &&
      (← rows).any fun v => v.header.name == "cylinder1" &&
        v.header.said.any (has · "would come after it"))
    clickRow "ball1"
    clickRow "ball1"
    command .cadFeatureDown
    rest
    check "nor below what uses it" ((← text) == joined &&
      (← rows).any fun v => v.header.name == "ball1" &&
        v.header.said.any (has · "would come before"))
  out.get

run_cmd do
  let bad ← failures (← getEnv)
  unless bad.isEmpty do throwError String.intercalate "\n" bad.toList

run_cmd do
  let bad ← sketchFailures (← getEnv)
  unless bad.isEmpty do throwError String.intercalate "\n" bad.toList

run_cmd do
  let bad ← dressFailures (← getEnv)
  unless bad.isEmpty do throwError String.intercalate "\n" bad.toList

run_cmd do
  let bad ← copyFailures (← getEnv)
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
      KeyMap.lookupRow (.key .up { alt := true }) == some .cadFeatureUp &&
      KeyMap.lookupRow (.key .down { alt := true }) == some .cadFeatureDown &&
      (KeyMap.guiBindingFor .cadFeatureDelete).isNone) ""

end LeanTests.FeatureOps
