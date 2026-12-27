/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.RunFeatureOps
import LeanTests.CadTree
import Sketch
import SketchView

/-!
# A part made by clicks alone: the checks with Lean's environment

The units of the modules `LeanTests.FeatureOps.*` beside this one run the checks, in the window of
`LeanTests.LoftMode` with the CAD layout on. A check begins with a part without a solid, presses
buttons and rows, answers forms by the keys, and gives the view the answers of the worker's
handlers. What it checks is the text of the document, the row that is selected and the picture.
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

/-- The key of the row that has the open form below it. -/
def formRow : T String := do
  let s := (← get).st
  let some d := Ribbon.text? s | return "no text"
  return ((d.fold.rows.find? (·.blockRows > 0)).map (·.key)).getD "no row"

/-- What the open form says at its foot. -/
def told : T String := return ((← get).st.form?.map (·.status.say)).getD "no form"

/-- How the preview of the open form came to its word. -/
def tale : T String := do
  let some t := (← get).st.trial? | return "no preview"
  return s!"{← told} / {t.stepsText} / {repr t.judge?} {repr t.judged?} / \
    {repr (t.shown?.map (·.same))} {repr t.why?}"

/-- The first `old` in the text of the document becomes `new`, as a user would type it. -/
def swap (old new : String) : T Unit := do
  let ls := ((← text).splitOn "\n").toArray
  let some i := ls.findIdx? (has · old) | throw (IO.userError s!"no {old} in the text")
  let col := (((ls[i]!).splitOn old).headD "").length
  let at_ : Pos := ⟨i, col⟩
  let g : Cad.Gesture := #[{ start := at_, stop := ⟨i, col + old.length⟩, newText := new }]
  modify fun w => { w with st := (w.st.writeSource src g).1 }
  rest

/-- The document's text as the focused column. -/
def onText : T Unit := do
  if (← get).st.cur.kind != .text then
    modify fun w => { w with st := w.st.swapped }

/-- A part with steps that do nothing beside steps that do little. -/
def idleSteps : String := "/-!
# Steps
-/

open LeanKernel Solid

def base : Res Solid := .ok (block (vec 0 0 0) (vec 10 10 10))

def missed : Res Solid := do return (← base) \\ block (vec 20 20 20) (vec 30 30 30)

def inside : Res Solid := do return (← base) ∪ block (vec 2 2 0) (vec 4 4 4)

def larger : Res Solid := do return (← base) ∩ block (vec 0 0 0) (vec 20 20 20)

def shallow : Res Solid := do return (← base) \\ block (vec 2 2 (9999 / 1000)) (vec 4 4 11)

def drilled : Res Solid := do return (← base) \\ cylinder (vec 5 5 (-1)) (vec 5 5 11) 3

def crossed : Res Solid := do return (← drilled) \\ cylinder (vec 5 (-1) 5) (vec 5 11 5) 2

def after : Res Solid := do return (← crossed) \\ block (vec 20 20 20) (vec 30 30 30)

#cad after
"

/-- The failures of the state words of `idleSteps`. -/
def idleFailures (env : Environment) : IO (Array String) := do
  let out ← IO.mkRef #[]
  within env idleSteps do
    modify fun w => { w with st := (w.st.switchTab 0).1 }
    command .cadLayout
    rest
    let states := (← rows).map fun v => (v.header.name, v.header.state)
    for (name, want) in [("missed", "removes nothing"), ("inside", "adds nothing"),
        ("larger", "takes nothing away"), ("after", "removes nothing")] do
      LeanTests.Support.tried s!"the row of {name} says {want}" (states.contains (name, want))
      unless states.contains (name, want) do
        out.modify (·.push s!"the row of {name} does not say {want}: {states}")
    for name in ["shallow", "drilled", "crossed"] do
      let ok := states.any fun (n, w) => n == name && !w.isEmpty && !has w "nothing"
      LeanTests.Support.tried s!"the row of {name} does not say that it does nothing" ok
      unless ok do
        out.modify (·.push s!"the row of {name} says that it does nothing: {states}")
  out.get

/-- The failures of the gestures. -/
def failures (env : Environment) : IO (Array String) := do
  let out ← IO.mkRef #[]
  let check (name : String) (ok : Bool) : T Unit := do
    LeanTests.Support.tried name ok
    unless ok do out.modify (·.push s!"{name}: {← tale}; {(← get).st.message}; row {← selected}; \
      form {(← get).st.form?.map fun f => (f.spec.title, f.note, f.values.map (·.1))}\n{← text}")
  let steps : IO Unit := within (draws := true) (links := true) (tries := true) env empty do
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
      check s!"the end of the part is what it is joined to: {id}"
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
    -- a new feature goes to the end of the part, whatever row is selected
    onText
    modify fun w => { w with st := w.st.setAllRows false }
    clickRow "base"
    command (.cadOperation "cylinder")
    check "the part is what a new feature changes, not the row selected"
      ((← field "input") == "rim" && (← formRow) == "rim")
    -- a cut that misses the part
    fill "result" (.choice "cut")
    fill "name" (.text "window")
    fill "p" (.vector #["100", "100", "0"])
    fill "q" (.vector #["100", "100", "10"])
    ok
    check "a cut that misses the part says so before it is written"
      ((← text) == texts.back! && has (← told) "misses the part")
    if (← get).st.form?.isSome then ok
    check "once more: it is written, at the end" (has (← text) "#cad window" &&
      (← get).st.form?.isNone)
    check "and its row does not only say that it is built" ((← rows).any fun v =>
      v.header.name == "window" && v.header.state == "removes nothing" &&
        v.header.said.any (has · "misses the part"))
    onText
    command .undo
    rest
    check "gone again" ((← text) == texts.back!)
    -- values that leancad refuses
    command (.cadOperation "block")
    fill "hi" (.vector #["10", "0", "10"])
    ok
    check "a feature that is refused is not written: the form stays with the reason"
      ((← text) == texts.back! && has (← told) "Refused" && !(← form).status.ok)
    fill "hi" (.vector #["ten", "10", "10"])
    ok
    check "a word that is no number is told in plain words" ((← text) == texts.back! &&
      has (← told) "High corner" && has (← told) "is no number that Lean can read")
    -- a second form, while this one has values
    onText
    press "row:base" 2
    check "the first form asks for its values" ((← form).spec.title == "Block" &&
      match (← get).st.overlay with
      | some (.prompt d) => d.body.any (has · "not written")
      | _ => false)
    send (.key .enter)
    check "kept" ((← form).spec.title == "Block" && (← get).st.overlay.isNone)
    press "row:base" 2
    send (.key .right)
    send (.key .enter)
    rest
    check "dropped, the second form opens in its own row"
      ((← form).spec.title == "Block base" && (← formRow) == "base" && (← text) == texts.back!)
    press "form.cancel"
    -- a step that is refused later on
    swap "ball (vec 0 0 0) 5" "ball (vec 0 0 0) (-5)"
    let p ← pane
    check "the picture shows the part up to the last step that is built"
      (p.parts.upTo? == some `pin && p.shownScene?.any (·.version == p.version))
    check "and says so, in the picture and at the row"
      (has (RunCad.stoppedText p) "knob is refused" && has (RunCad.stoppedText p) "pin" &&
        (← rows).any fun v => v.header.name == "pin" && v.header.said.any (has · "knob"))
    swap "ball (vec 0 0 0) (-5)" "ball (vec 0 0 0) 5"
    let p ← pane
    check "repaired: the whole part again" (p.parts.upTo?.isNone && (← text) == texts.back! &&
      p.shownScene?.any (·.version == p.version) && RunCad.stoppedText p == "")
    onText
    command .undo
    command .undo
    rest
    modify fun w => { w with st := w.st.setAllRows false }
    clickRow "rim"
    clickRow "rim"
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
    fill "c" (.vector #["20", "0", "0"])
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
    -- the keys in the picture are for the selected row, whose faces are selected
    rest
    modify fun w => { w with st := w.st.swapped }
    send (.key (.fn 2))
    check "F2 in the picture is about the selected row" ((← get).st.cur.kind.isCad &&
      match (← get).st.overlay with
      | some (.quickPick q) => q.query == "rim"
      | _ => false)
    modify fun w => { w with st := { w.st with overlay := none } }
    onText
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
    fill "hi" (.vector #["50", "20", "10"])
    ok
    check "OK changes the one dimension" (has (← text) "50" && (← text) != texts.back! &&
      (← selected) == ("base", false))
    let p ← pane
    check "a part that has grown is whole in the picture" ((p.shownScene?).any fun sc =>
      sc.version == p.version && sc.scene.box.hi.x == 50 && p.camera.shows sc.scene.box)
    texts := texts.push (← text)
    -- a new name, by the key of the closed row
    send (.key (.fn 2))
    check "F2 asks for the name of the feature" (match (← get).st.overlay with
      | some (.quickPick q) => q.title == RunFeatureOps.newNamePrompt
      | _ => false)
    -- the same key at an open row, after one click, and Cmd-A and letters there
    modify fun w => { w with st := { w.st with overlay := none } }
    press "row:base"
    check "one click opens the row, and the keyboard is with its header"
      ((← selected) == ("base", true) && (← get).st.atHeader)
    for e in [Event.key (.ctrl 'a') {}, .key (.char 'x') {}, .key (.paste "lid") {}] do send e
    check "Cmd-A, a letter and a paste there change nothing" ((← text) == texts.back!)
    send (.key (.fn 2))
    check "F2 at an open row asks for the name too" (match (← get).st.overlay with
      | some (.quickPick q) => q.title == RunFeatureOps.newNamePrompt
      | _ => false)
    modify fun w => { w with st := { w.st with overlay := none } }
    -- a second form goes to the card of its own row
    press "row:pin" 2
    press "row:base" 2
    let s := (← get).st
    check "the form of another row is in that row" (s.blockRow?.any fun i =>
      (s.cur.fold.rows[i]?.map (·.key)) == some "base")
    press "form.cancel"
    clickRow "base"
    modify fun w => { w with st := { w.st with pickAccepted? := some "plate" } }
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
    check "the row is open" ((← selected) == ("knob", true))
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
  -- (a step that cannot go on does not hide the failures before it)
  try steps catch e => out.modify (·.push s!"stopped: {e}")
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

/-- The place in the window of the point `(x, y, z)` of space in the picture. -/
def seen (x y z : Float) : T (Nat × Nat) := do
  let s := (← get).st
  let s := if s.cur.kind.isCad then s else s.swapped
  unless s.cur.kind.isCad do throw (IO.userError "the CAD view is behind another tab")
  let some g := RunCad.geom? (layout s) s.cur.cad | throw (IO.userError "no picture")
  let (u, v) := s.cur.cad.camera.project ⟨x, y, z⟩
  let (a, b) := g.ofView u v
  return (LeanTests.CadView.rnd a, LeanTests.CadView.rnd b)

/-- The failures of the forms that take a sketch. -/
def sketchFailures (env : Environment) : IO (Array String) := do
  let out ← IO.mkRef #[]
  let check (name : String) (ok : Bool) : T Unit := do
    LeanTests.Support.tried name ok
    unless ok do out.modify (·.push s!"{name}: {(← get).st.message}; row {← selected}; form \
      {(← get).st.form?.map fun f => (f.spec.title, f.note, reprStr f.values)}\n{← text}")
  let change (row : String) (vs : Array (String × Form.Value)) : T Unit := do
    press s!"row:{row}" 2
    for (id, v) in vs do fill id v
    ok
  let picked (k : Form.PickKind) (names : Array String) : Form.Value :=
    .picks (names.map (Form.named k))
  -- the axes of the sketch by clicks in the picture, for `op`, whose field begins with the Y axis
  let axes (op : String) : T Unit := do
    let lit : T (Option String) := return (← pane).sketch.axisAt?
    let point (x y : Float) : T Unit := do
      let (a, b) ← seen x y 0
      send (.mouse (PaneScroll.at_ (← get).st .drag a b))
    let click (x y : Float) : T Unit := do
      let (a, b) ← seen x y 0
      clickAt a b
    press "form.pick:axis"
    rest
    check s!"{op}: the field for the axis shows the sketch" (← pane).picksSketch
    check s!"{op}: the origin is in view, also when the sketch lies beside it"
      ((← pane).viewBox?.any (·.lo.x ≤ 0))
    point 1.5 0
    check s!"{op}: the X axis lights up under the pointer" ((← lit) == some "X")
    point 1.5 1.5
    check s!"{op}: and goes out beside it" ((← lit) == none)
    point 0 0
    check s!"{op}: the origin is on both, so on none" ((← lit) == none)
    click 1.5 1.5
    check s!"{op}: a click beside the axes picks nothing" ((← field "axis") == "Y" &&
      has (← form).note "Nothing is there")
    click 1.5 0
    rest
    check s!"{op}: a click picks the X axis, and the part comes back"
      ((← field "axis") == "X" && !(← pane).picksSketch && (← lit) == none)
    -- (the sketch comes again when the keys come back to the field)
    press "form.field:name"
    press "form.pick:axis"
    rest
    click 0 (-3)
    rest
    check s!"{op}: and the Y axis" ((← field "axis") == "Y" && !(← pane).picksSketch)
    -- (the sketch comes again when the keys come back to the field)
    press "form.field:name"
    press "form.pick:axis"
    rest
    click 0 (-3)
    rest
    check s!"{op}: the axis that the field has stays, and the part comes back"
      ((← field "axis") == "Y" && !(← pane).picksSketch)
  let steps : T Unit := do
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
    axes "revolve"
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
    axes "split"
    for _ in [0:2] do
      press "form.field:name"
      press "form.pick:axis"
      rest
      let (a, b) ← seen 12 5 0
      clickAt a b
      rest
      check "a line of the sketch, which stays when it is clicked again"
        ((← field "axis") == "edge.s1" && !(← pane).picksSketch)
    fill "axis" (.picks #[{ Form.named .axis "Y" with decl := "" }])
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
    -- the cut faces set back
    command (.cadOperation "setback")
    check "a set-back begins with the splits of the part" ((← field "which") == "made" &&
      ((← form).values.picks "makers").map (·.label) == #["top", "bottom"])
    fill "t" (.text "0.1")
    let f ← form
    let told := String.join (f.spec.fields.map (·.tells f.values)).toList
    check "the gap stands beside the amount" (told == "Gap between two split bodies: 0.2.")
    fill "name" (.text "gap")
    ok
    let one ← text
    check "the cut faces of both splits are set back"
      (has one ").setback [\"top\", \"bottom\"] 0.1")
    change "gap" #[("t", .text "0.15")]
    check "another amount changes nothing else"
      ((← text) == one.replace "\"bottom\"] 0.1" "\"bottom\"] 0.15")
    onText
    command .undo
    check "and one undo takes it back" ((← text) == one)
    rest
    change "gap" #[("only", picked .body #["top.outside.bottom.inside"])]
    check "only the bodies picked"
      (has (← text) "0.1 (only := [\"top.outside.bottom.inside\"])")
    change "gap" #[("t", .text "0.2")]
    check "another amount leaves the bodies picked"
      (has (← text) "0.2 (only := [\"top.outside.bottom.inside\"])")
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
    -- a hole in a part of several bodies: the field shows, and nothing picked means all of them
    command (.cadOperation "hole")
    fill "input" (picked .feature #["bottom"])
    fill "at" (.choice "sketch")
    fill "sketch" (picked .sketch #["round"])
    let shows : T Bool := do
      let f ← form
      return f.spec.fields.any fun d => d.id == "bodies" && d.shown f.values
    check "the form of a hole asks for the bodies" (← shows)
    fill "input" (picked .feature #["base"])
    check "but not for a part of one body" (!(← shows))
    fill "input" (picked .feature #["bottom"])
    fill "name" (.text "bore")
    ok
    check "none picked: every body gets the holes that meet it"
      (has (← text) "(← bottom).drilledBy round (.through 2)")
    change "bore" #[("d", .text "3")]
    check "another diameter changes nothing else"
      (has (← text) "(← bottom).drilledBy round (.through 3)")
    change "bore" #[("bodies", picked .body #["top.inside"])]
    check "or only the bodies picked"
      (has (← text) "(← bottom).on \"top.inside\" fun s => s.drilledBy round (.through 3)")
    change "bore" #[("bodies", picked .body #[])]
    check "and all of them again" (has (← text) "(← bottom).drilledBy round (.through 3)")
  -- (a step that cannot go on does not hide the failures before it)
  within (links := true) env sketched do
    try steps catch e => out.modify (·.push s!"stopped: {e}")
  -- a number with a name in the file
  within env (sketched.replace "def round" "def size : Surd := 8\n\ndef round") do
    modify fun w => { w with st := (w.st.switchTab 0).1 }
    command .cadLayout
    rest
    onText
    clickRow "round"
    clickRow "round"
    command (.cadOperation "extrude")
    for (id, v) in #[("result", .choice "new"), ("extent", .choice "one"), ("d", .text "size")] do
      fill id v
    ok
    check "an extrusion by a number with a name"
      ((← get).st.form?.isNone && has (← text) "round.extrude 0 size")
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
  modify fun w => { w with st := s }
  let (a, b) ← seen x y z
  clickAt a b

/-- The failures of the forms that take edges and faces, with leancad's own scenes, picks and
refusals. -/
def dressFailures (env : Environment) : IO (Array String) := do
  let out ← IO.mkRef #[]
  let check (name : String) (ok : Bool) : T Unit := do
    LeanTests.Support.tried name ok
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
  -- (the form of a feature that stands below `input`, not at the end of the part)
  let below (id input : String) : T Unit := do
    clickRow input
    command .cadInsertAfter
    for c in ((Cad.Ops.find? id).elim id (·.title)).toList do send (.key (.char c))
    send (.key .enter)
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
    below "shell" "wall"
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
    below "draft" "wall"
    clickSolid 60 20 5
    liveAt "pull"
    clickSolid 30 20 10
    check "a click on a flat face gives the direction and the level"
      ((← field "pull") == "0 0 1" && (← field "level") == "10")
    ok
    check "a draft along a face" (has (← text)
      ".draftedOn [.face \"base.right\"] (vec 0 0 1) 10 ")
    onText
    command .undo
    rest
    -- a face set back
    below "setback" "wall"
    check "a part without a split takes picked faces" ((← field "which") == "picked")
    fill "which" (.choice "made")
    fill "makers" (.picks #[Form.named .feature "base"])
    rest
    let seen := String.join ((← form).spec.fields.map (·.seen)).toList
    check "the form counts the faces that a feature made" (seen.endsWith " faces made by base.")
    fill "which" (.choice "picked")
    -- a click that waited while the finer scene came
    let hits := match (← pane).facts? with
      | none => #[]
      | some sc => (Array.range sc.shape.faces.size).filterMap fun i =>
        if (sc.shape.faces.getD i {}).names.contains "base.right" then
          some (Cad.Part.face 1000, sc.refOf (.face i)) else none
    let waits (hits : Array (Cad.Part × Option Cad.PartRef)) (back : Nat) : T Unit := do
      let some field := (← form).spec.fields.findIdx? (·.id == "faces")
        | throw (IO.userError "no field for faces")
      let version := (← pane).version - back
      let some decl := (← pane).shownScene?.map (·.decl) | throw (IO.userError "no scene")
      let held : Array Form.HeldClick := #[{ scene := 0, version, decl, field, hits }]
      modify fun w => { w with st := w.st.modifyForm ({ · with held }) }
      rest
    waits hits 1
    check "a click on an earlier text is not taken, though its face is there"
      ((← pane).version > 0 && hits.size == 1 && (← picks "faces").isEmpty &&
        has (← form).missed "The picture has changed. Click there again.")
    waits hits 0
    check "a click that waited is taken in the scene that came" ((← picks "faces").size == 1)
    press "form.drop:faces.0"
    waits #[(.face 1000, none)] 0
    check "one that fits nothing any more says so" ((← picks "faces").isEmpty &&
      has (← form).missed "Click there again")
    -- the face in front is gone, and the one behind it is found
    let gone := hits.map fun (q, ref?) => (q, ref?.map fun
      | .face r => .face { r with tags := #["base.gone"], home := "" }
      | r => r)
    waits (gone ++ hits) 0
    check "a face behind the one that was clicked is not taken in its place"
      (gone.size == 1 && (← picks "faces").isEmpty &&
        has (← form).missed "The picture has changed. Click there again.")
    liveAt "faces"
    clickSolid 60 20 5
    check "a click takes the face" ((← picks "faces").size == 1 && (← shot) == 1)
    fill "t" (.text "80")
    rest
    check "an amount that fits is offered" ((← form).fixNow?.isSome && !(← form).status.ok &&
      has (← form).status.say "fits")
    press "form.fix"
    rest
    check "and it is not refused" ((← form).fixNow?.isNone && (← form).status.ok)
    fill "t" (.text "4")
    ok
    check "a face that is set back" (has (← text) ".setbackOn [.face \"base.right\"] 4\n")
    press "row:setback1" 2
    rest
    check "a double click reads it back" ((← picks "faces").size == 1 && (← field "t") == "4" &&
      (← field "which") == "picked")
    fill "t" (.text "5")
    ok
    check "with another amount" (has (← text) ".setbackOn [.face \"base.right\"] 5\n")
  -- the text changes while a click waits for the names: the form is built anew without the click
  -- (a hole is offered where the file knows sketches)
  within ("import SketchView\n" ++ bracket) do
    modify fun w => { w with st := (w.st.switchTab 0).1 }
    command .cadLayout
    rest
    command .cadIso
    rest
    let early (x y z : Float) : T Unit := do
      modify fun w => { w with st := w.st.modifyCad src ({ · with picks := none }) }
      clickSolid x y z
    -- (what a form gets more of moves the rows: features come on screen whose states are not known)
    begin "hole" "wall"
    fill "at" (.choice "typed")
    modify fun w => { w with st := w.st.modifyCad src fun p =>
      { p with parts := { p.parts with states := #[] } } }
    early 5 20 40
    fill "d" (.text "3.4")
    fill "head" (.choice "bore")
    fill "wide" (.text "6.2")
    fill "deep" (.text "12")
    modify fun w => { w with st := w.st.cadWantStates src #[`base, `wall] }
    check "the names come before the states of the rows while a click waits for them"
      ((← form).held.size == 1 && (← pane).next? matches some (.picks ..))
    rest
    check "a click outlasts sizes and a counterbore chosen before the names came"
      ((← picks "face").size == 1 && (← form).held.isEmpty && (← field "head") == "bore" &&
        (← field "d") == "3.4" && (← field "wide") == "6.2" && (← field "deep") == "12")
    press "form.cancel"
    rest
    begin "round" "wall"
    early 60 0 5
    check "a click before the names waits" ((← picks "edges").isEmpty &&
      (← form).held.size == 1 && has (← told) "Reading the names")
    -- (the name that the form has is given to another feature, so the form takes a new one)
    let name ← field "name"
    swap "/-- The upright. -/" ("/-- Another block. -/\ndef " ++ name ++ " : Res Solid := " ++
      "feature do\n  return block (vec 80 0 0) (vec 90 9 9)\n\n/-- The upright. -/")
    let again : T Bool := do
      let said ← told
      return (← form).held.isEmpty && has said "The picture has changed. Click there again."
    check "a click that waited is not taken after a change of the text, and the form says so"
      ((← field "name") != name && (← picks "edges").isEmpty && (← again))
    early 60 0 5
    rest
    check "the same click made again is taken" ((← picks "edges").size == 1 && !(← again))
    fill "r" (.text "4")
    fill "name" (.text "soft")
    ok
    press "row:soft" 2
    rest
    early 60 40 5
    check "a click waits in the form of a feature that is there" ((← picks "edges").size == 1 &&
      (← form).held.size == 1)
    modify fun w => { w with st := w.st.modifyForm ({ · with waiting? := some false }) }
    swap "The plate." "The plate below."
    check "and is given up in the same way" ((← picks "edges").size == 1 && (← again))
    check "and so is an OK that waited, which the form says too"
      ((← form).waiting?.isNone && has (← told) "Press OK once more.")
    early 60 40 5
    rest
    check "made again it is taken there too" ((← picks "edges").size == 2 && !(← again))
    -- what the form says of a click that gave nothing stays too
    modify fun w => { w with st := w.st.modifyForm ({ · with missed := "Not taken." }) }
    swap "The plate below." "The plate."
    check "the reason of a click that gave nothing outlasts a change of the text"
      ((← form).missed == "Not taken." && has (← told) "Not taken.")
  -- another solid of the same text is shown before the names come, with a face of the same name
  within (bracket ++ "\n#cad base\n") do
    modify fun w => { w with st := (w.st.switchTab 0).1 }
    command .cadLayout
    rest
    -- (the solids are those of the commands: the first shows `wall`, the second `base`)
    let shows (i : Nat) : T Unit := do
      modify fun w =>
        let s := if w.st.cur.kind.isCad then w.st else w.st.swapped
        { w with st := (s.cadPick i).1 }
      rest
    begin "setback" "wall"
    shows 0
    liveAt "faces"
    modify fun w => { w with st := w.st.modifyCad src ({ · with picks := none }) }
    clickSolid 60 20 5
    check "a click on a flat face waits for the names"
      ((← form).held.size == 1 && (← pane).shownScene?.isSome)
    let clicked := (← pane).shownScene?.map (·.decl)
    shows 1
    check "it is not taken on another solid, and the form says so"
      ((← pane).shownScene?.any (some ·.decl != clicked) &&
        ((← pane).facts?.any fun sc => sc.shape.faces.any (·.names.contains "base.right")) &&
        (← picks "faces").isEmpty && (← form).held.isEmpty &&
        has (← told) "The picture has changed. Click there again.")
  -- a part of two bodies: the body of the edge clicked is the one that changes
  let halves := bracket.replace "#cad wall" "def halves : Res Bodies := feature do
  (← base).split (halfSpace (vec 0 1 0) 20)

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
    let before ← text
    let r ← (do press "row:round1" 2; field "r")
    check "and its form opens again" ((← picks "bodies").map (·.label) == bodies)
    fill "r" (.text "3/2")
    ok
    check "which changes the radius and nothing else" ((← text) != before &&
      (← text) == before.replace s!"] {r}" "] (3/2)")
  -- a split of one of the bodies: its form offers those of the part that is split
  within (halves.replace "#cad halves" "def again : Res Bodies := feature do
  (← halves).split (halfSpace (vec 1 0 0) 30) (only := [\"halves.inside\"])

#cad again") do
    modify fun w => { w with st := (w.st.switchTab 0).1 }
    command .cadLayout
    rest
    press "row:again" 2
    rest
    let offers := (← form).spec.fields.flatMap fun d => match d.kind with
      | .pick .body _ _ offers => offers.map (·.label)
      | _ => #[]
    check s!"the bodies of the part before the split are offered, not {offers}"
      (offers.qsort (· < ·) == #["halves.inside", "halves.outside"])
  out.get

/-- A wedge inside two cones with one tip, between two balls about it: the cones meet along an edge
that runs straight out from the tip. -/
def crescent : String := "open LeanKernel Solid

def up : Res Solid := feature do
  return frustum (vec 0 0 0) (vec 0 0 6) 0 8

def side : Res Solid := feature do
  return (← up) ∩ frustum (vec 0 0 0) (vec 6 0 0) 0 8

def ended : Res Solid := feature do
  return (← side) ∩ ball (vec 0 0 0) (7 / 2)

def hollow : Res Solid := feature do
  return (← ended) \\ ball (vec 0 0 0) 1

def crescent : Res Solid := feature do
  return (← hollow) ∩ block (vec (-9) (-9) (-9)) (vec 9 0 9)

#cad crescent
"

/-- A ball with a hole through it: its two rims lie between the same two faces. -/
def bored : String := "open LeanKernel Solid

def globe : Res Solid := feature do
  return ball (vec 0 0 0) 20

def bored : Res Solid := feature do
  return (← globe) \\ cylinder (vec 0 0 (-30)) (vec 0 0 30) 8

#cad bored
"

/-- The failures of the form of a round along the edge of two cones, whose radius grows from their
tip. -/
def tipFailures (env : Environment) : IO (Array String) := do
  let out ← IO.mkRef #[]
  let check (name : String) (ok : Bool) : T Unit := do
    LeanTests.Support.tried name ok
    unless ok do out.modify (·.push s!"{name}: {(← get).st.message}; row {← selected}; form \
      {repr ((← get).st.form?.map fun f => (f.spec.title, f.note, f.status.say, f.values))}\n\
      {(← pane).failed.map (·.2.take 200)} {(← pane).facts?.isSome}\n{← text}")
  let offered : T Bool := return (← form).spec.fields.any fun d => d.id == "sets" &&
    match d.kind with | .choice os => os.any (·.1 == "tip") | _ => false
  -- the view begins again and has its first picture; the finer one and the names are to come
  let firstPicture : T Unit := do
    command .cadRefresh
    for _ in [0:40] do
      let p ← pane
      if p.shownScene?.any (·.version == p.version) then break
      send (.tick ((← get).st.nowMs + 400))
      discard LeanTests.LoftMode.serveOne
  let begin : T Unit := do
    clickRow "crescent"
    rest
    command (.cadOperation "round")
    rest
  try within (draws := true) (links := true) (tries := true) env crescent do
    modify fun w => { w with st := (w.st.switchTab 0).1 }
    command .cadLayout
    rest
    -- (from the front: the isometric view looks along the edge)
    command .cadFront
    rest
    begin
    check "without an edge the radius that grows is not offered" (!(← offered))
    -- the edge of the two cones, at the middle of its length
    clickSolid 1.35 (-1.1906) 1.35
    rest
    check "the edge of two cones is taken" (((← form).values.picks "edges").size == 1)
    check "and the radius that grows is offered" (← offered)
    check "one radius is refused, and the button puts in the other way"
      ((← form).fixNow?.any (·.label == "Let the radius grow") &&
        has (← form).status.say "Radius grows from the tip" && !(← form).status.ok)
    fill "r" (.text "0.4")
    rest
    press "form.fix"
    rest
    check "the button keeps the number" ((← form).values.choice "sets" == "tip" &&
      (← field "far") == "0.4" && (← form).status.ok)
    fill "far" (.text "9")
    rest
    check "a radius that is too large is refused in words, and no function is named"
      (!(← form).status.ok && has (← form).status.say "smaller radius" &&
        !has (← form).status.say "eased")
    fill "far" (.text "0.4")
    rest
    ok
    let one ← text
    check "what is written has the names and one number" (has one ".easedOn [.edge \"" &&
      has one "#cad round1")
    press "row:round1" 2
    rest
    check "it opens again with the same number and the same way" ((← field "far") == "0.4" &&
      (← form).values.choice "sets" == "tip" && (← offered) &&
      ((← form).values.picks "edges").size == 1 && (← pane).sel.shown.size == 1)
    fill "far" (.text "0.3")
    rest
    ok
    check "another number changes nothing else" ((← text) != one && has (← text) ".easedOn [.edge")
    onText
    command .undo
    check "one undo" ((← text) == one)
    command .undo
    rest
    -- beside an edge of another kind it is not offered: the rim of the cone on the ball
    begin
    clickSolid 1.35 (-1.1906) 1.35
    clickSolid 2.5 (-1.261) 2.1
    rest
    check "with an edge of another kind it is not offered, and the form says what to do"
      (((← form).values.picks "edges").size == 2 && !(← offered) &&
        has (← form).status.say "round of its own")
  catch e => out.modify (·.push (toString e))
  -- a click on the first picture, before the names are there and before the finer picture
  try within (draws := true) (links := true) (tries := true) env crescent do
    modify fun w => { w with st := (w.st.switchTab 0).1 }
    command .cadLayout
    rest
    command .cadFront
    rest
    firstPicture
    let coarse := (← pane).shownScene?.map (·.id)
    clickRow "crescent"
    command (.cadOperation "round")
    clickSolid 1.35 (-1.1906) 1.35
    check "the click waits for the names" ((← form).held.size == 1)
    rest
    check "a finer picture came in between" ((← pane).shownScene?.map (·.id) != coarse)
    check "and the click is not lost" (((← form).values.picks "edges").size == 1 &&
      (← form).held.isEmpty)
  catch e => out.modify (·.push (toString e))
  -- the same on an edge that cannot be picked alone: the offer for both is there
  try within (draws := true) (links := true) (tries := true) env bored do
    modify fun w => { w with st := (w.st.switchTab 0).1 }
    command .cadLayout
    rest
    command .cadIso
    rest
    firstPicture
    clickRow "bored"
    command (.cadOperation "round")
    clickSolid 8 0 (Float.sqrt 336)
    check "the click on a rim waits" ((← form).held.size == 1)
    rest
    check "it is refused with the reason, and a button takes both rims"
      (((← form).values.picks "edges").isEmpty && has (← told) "This edge cannot be picked")
    press "form.offer:edges.0"
    check "both rims" (((← form).values.picks "edges").size == 1 && (← pane).sel.shown.size == 2)
  catch e => out.modify (·.push (toString e))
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

/-- A ball with six flats and a hole in the one on top. -/
private def drilledCore : String := "open LeanKernel Solid

def core : Res Solid := feature do
  return ball (vec 0 0 0) 13 ∩ block (vec (-12) (-12) (-12)) (vec 12 12 12)

def hole : Res Solid := feature do
  (← core).drilledOn (.face \"core.piece2.top\") [(0, 0)] (.blind 2 8)

#cad hole
"

/-- The failures of the forms for copies, lofts and approximate shapes, and of moved features. -/
def copyFailures (env : Environment) : IO (Array String) := do
  let out ← IO.mkRef #[]
  let check (name : String) (ok : Bool) : T Unit := do
    LeanTests.Support.tried name ok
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
  -- a hole that is repeated
  within drilledCore do
    modify fun w => { w with st := (w.st.switchTab 0).1 }
    command .cadLayout
    rest
    clickRow "hole"
    command (.cadOperation "pattern")
    let holes := return ((← form).values.picks "holes").map (·.label)
    check "a pattern begins with the hole of the row" ((← field "what") == "hole" &&
      (← holes) == #["hole"] && (← field "input") == "hole")
    fill "what" (.choice "part")
    fill "layout" (.choice "six")
    refused "a whole part in six directions" "six directions"
    fill "what" (.choice "hole")
    ok
    let six ← text
    check "a hole in all six directions" (has six "(← hole).repeatedSixWays [\"hole\"]\n")
    press "row:pattern1" 2
    check "a double click reads it back" ((← field "what") == "hole" && (← holes) == #["hole"] &&
      (← field "layout") == "six")
    fill "layout" (.choice "round")
    fill "count" (.text "3")
    ok
    check "and it goes round an axis" (has (← text) "(← hole).repeatedAround [\"hole\"] .z 3")
    undone "a layout of holes" six
    clickRow "hole"
    modify fun w => { w with st := { w.st with pickAccepted? := some "bore" } }
    command .cadFeatureRename
    rest
    check "another name of the hole is written in the pattern"
      (has (← text) "(← bore).repeatedSixWays [\"bore\"]")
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
    let before ← text
    command (.cadOperation "ball")
    fill "result" (.choice "new")
    ok
    check "a new feature goes to the end, whatever row is selected"
      ((((← text).splitOn "def ball1")[0]!.splitOn "def drill").length == 2)
    undone "a feature at the end" before
    clickRow "disc"
    clickRow "disc"
    command .cadInsertAfter
    let q? := match (← get).st.overlay with
      | some (.quickPick q) => some q
      | _ => none
    check "Insert After This Step asks for the operation"
      (q?.any fun q => q.titleOverride? == some "Insert after disc" &&
        q.symbols.size == Core.Cad.Ops.table.size)
    for c in "Ball".toList do send (.key (.char c))
    send (.key .enter)
    rest
    check "the form begins with the step" ((← form).spec.op == "ball" &&
      (← form).values.text FormEdit.afterId == "disc")
    fill "result" (.choice "new")
    ok
    let inserted ← text
    check "an inserted feature stands below its step"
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
    if (← get).st.cur.fold.rows.any (fun r => r.key == "ball1" && r.isOpen) then clickRow "ball1"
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
    drag "ball1" "cylinder1"
    check "nor below what uses it" ((← text) == joined &&
      (← rows).any fun v => v.header.name == "ball1" &&
        v.header.said.any (has · "would come before"))
  -- two features with one short name: a drag cannot say which of them it means
  let twins := "open LeanKernel Solid

def base : Res Solid := feature do return ball (vec 0 0 0) 9

namespace M
def a : Res Solid := feature do return ball (vec 0 0 0) 3
end M

namespace N
def a : Res Solid := feature do return ball (vec 0 0 0) 4
end N

#cad base
"
  within twins do
    modify fun w => { w with st := (w.st.switchTab 0).1 }
    command .cadLayout
    rest
    let some (_, r) := (PxTargets.targets (← get).st).find? (·.1 == "row:a")
      | throw (IO.userError "no row a")
    let some (_, to) := (PxTargets.targets (← get).st).find? (·.1 == "row:base")
      | throw (IO.userError "no row base")
    send (.mouse (PaneScroll.at_ (← get).st .press (r.x + r.w / 2) (r.y + r.h / 2)))
    let m := { PaneScroll.at_ (← get).st .drag (to.x + to.w / 2) (to.y + to.h / 2) with
      button := .left }
    send (.mouse m)
    send (.mouse { m with kind := .release })
    check "a drag of one of two features with one name moves none"
      ((← text) == twins && has (← get).st.message "several features")
  out.get

end LeanTests.FeatureOps
