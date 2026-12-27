/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.App.Cad
import LeanTests.CadView
import LeanTests.SketchFile

/-!
# Sketch mode as a user has it: clicks and keys in the view, and the text of the document

Run from `LeanTests/StubUnits.lean` (alone:
`IDEIL_TEST_UNITS=LeanTests.SketchMode.gestures,LeanTests.SketchMode.run`). The first part,
`gestures`, elaborates the text of files (`LeanTests.Support.inHeader`). It opens a document and its
CAD view in the reducer, sends the mouse and the keys at the places of the sketch, elaborates each
new text, and gives the view the answers of the worker's handler (`Ideil.Engine.SketchAnswer`). What
it checks is the text of the document, as a user reads it. The second part draws the frame of a
sketch in compiled code.
-/

namespace LeanTests.SketchMode

open Lean
open Ideil Ideil.Core Ideil.Term Ideil.UI
open Ideil.Engine Ideil.Engine.Protocol
open LeanTests.Support (Check cmd)

/-- The document of the tests. -/
def src : System.FilePath := LeanTests.CadView.samplePath

/-- The window, the clock and the CAD worker of a test. -/
structure World where
  /-- The state of the app. -/
  st : State
  /-- The environment of the header. -/
  env : Environment
  /-- The document at the version that the worker has. -/
  doc : SketchFile.Elaborated
  /-- The version of `doc`. -/
  version : Nat := 0
  /-- What the worker keeps between requests. -/
  kept : SketchAnswer.Kept
  /-- Requests so far. -/
  asks : Nat := 0

/-- A test: the world and the failures. -/
abbrev T := StateT World IO

/-- The view. -/
def pane : T Cad.Pane := return ((LeanTests.CadView.pane? (← get).st)).getD {}

/-- The text of the document. -/
def text : T String := do
  let some d := (← get).st.allDocs.find? (·.kind == .text) | return ""
  return "\n".intercalate d.buf.lines.toList

/-- An event through the reducer. -/
def send (e : Event) : T Unit :=
  modify fun w => { w with st := LeanTests.CadView.settle (update w.st e).1 }

/-- The worker's answer, on its way to the view, when the view waits for nothing and asks for
something. -/
def answered? : T (Option AppMsg) := do
  let p ← pane
  let some a := p.next? | return none
  let w ← get
  let n := w.asks + 1
  set { w with asks := n, st := w.st.modifyCad src fun p => { p with sid := 1, asking := some n } }
  if p.version != w.version then
    let doc ← SketchFile.elaborate w.env p.text (Options.empty.setBool `sketch.evaluate false)
    modify fun w => { w with doc := { doc with text := p.text }, version := p.version }
  let w ← get
  let eng := SketchFile.engineOf w.doc
  let eng := { eng with status := return { ← eng.status with finished := some w.version } }
  let ask (r : Req) : IO Resp := do
    let doc := return (w.version, w.doc.text)
    if let some r := SketchAnswer.answer w.kept eng doc r then return ← r
    if let some r := CadAnswer.answer (← IO.mkRef none) eng doc r then return ← r
    return .error "no answer"
  let fail (why : String) : AppMsg := .cadFailed src 1 n a why false
  let v := p.version
  let m ← match a with
    | .list _ => match ← ask (.cadSolids v) with
      | .cadSolids _ ss => pure (.cadListed src 1 n v (ss.map App.Cad.solidOf))
      | .error e => pure (fail e)
      | _ => pure (fail "another answer")
    | .sketch _ d => match ← ask (.cadSketch v d) with
      | .cadSketch d => match Ideil.Project.CadWorker.checkSketch w.doc.text d with
        | .ok d => pure (.cadSketched src 1 n (App.Cad.sketchOf d))
        | .error e => pure (fail e)
      | .error e => pure (fail e)
      | _ => pure (fail "another answer")
    | .drag _ d drag serial point x y => match ← ask (.cadDrag v d drag serial point x y) with
      | .cadDrag serial xs note => pure (.cadDragged src 1 n v d serial xs note)
      | .error e => pure (fail e)
      | _ => pure (fail "another answer")
    | _ => pure (fail "not asked in these tests")
  return some m

/-- One answer of the worker, when the view waits for nothing and asks for something. -/
def serveOne : T Bool := do
  let some m ← answered? | return false
  send (.app m)
  return true

/-- Time passes and the worker answers until the view waits for nothing. -/
def rest : T Unit := do
  for _ in [0:40] do
    send (.tick ((← get).st.nowMs + 400))
    unless ← serveOne do
      if (← pane).dueAt.isNone then return

/-- The worker answers what is asked now, and the clock stands. -/
def answer : T Unit := discard serveOne

/-- The window point of a place of the sketch. -/
def at_ (x y : Float) : T (Nat × Nat) := do
  let p ← pane
  let some g := RunCad.geom? (layout (← get).st) p | throw (IO.userError "no geometry")
  let frame := ((p.sketch.data?.map (·.frame)).getD {})
  let (a, b) := Cad.screenOf frame p.camera g (x, y)
  return ((Cad.roundInt a).toNat, (Cad.roundInt b).toNat)

/-- A mouse event at a place of the sketch. -/
def mouse (kind : MouseKind) (x y : Float) (button : MouseButton := .left) (clicks := 1)
    (shift := false) : T Unit := do
  let pt ← at_ x y
  let l := (layout (← get).st).text
  send (.mouse { kind, button, clicks, col := l.x + 4, row := l.y + 4, pt := some pt,
                 mods := { shift } })

/-- A click at a place of the sketch. -/
def click (x y : Float) (clicks := 1) (shift := false) : T Unit := do
  mouse .press x y (clicks := clicks) (shift := shift)
  mouse .release x y (shift := shift)

/-- A command. -/
def command (c : UI.Command) : T Unit := send (.app (.command c))

/-- A key. -/
def key (k : Key) : T Unit := send (.key k)

/-- A mouse event at a window point. -/
def mousePt (kind : MouseKind) (pt : Nat × Nat) (button : MouseButton := .left) : T Unit := do
  let l := (layout (← get).st).text
  send (.mouse { kind, button, clicks := 1, col := l.x + 4, row := l.y + 4, pt := some pt })

/-- The buttons of the row of tools with the middle of each. -/
def bar : T (Array ((Nat × Nat) × SketchBar.Button)) := do
  let p ← pane
  let some r := RunCad.picturePt? (layout (← get).st) p | return #[]
  let some d := p.sketch.data? | return #[]
  return (SketchBar.places r (SketchBar.buttons d p.sketch)).map fun (x, y, b) =>
    ((x + SketchBar.size / 2, y + SketchBar.size / 2), b)

/-- A click on the button of the command `c` in the row of tools. -/
def tap (c : UI.Command) : T Unit := do
  let some (pt, _) := (← bar).find? (·.2.command == c)
    | throw (IO.userError s!"no button for {c.title}")
  mousePt .drag pt .none
  mousePt .press pt
  mousePt .release pt

/-- A click on the point `i` of the sketch, where it is now. -/
def clickPoint (i : Nat) : T Unit := do
  let some (x, y) := (← pane).sketch.data?.bind (·.at? i) | throw (IO.userError "no such point")
  click x y

/-- A quick stroke of the right button from the window point `pt` by `(dx, dy)`. -/
def stroke (pt : Nat × Nat) (dx dy : Int) : T Unit := do
  let to := ((pt.1 + dx).toNat, (pt.2 + dy).toNat)
  mousePt .drag pt .none
  mousePt .press pt .right
  mousePt .drag to .right
  mousePt .release to .right

/-- Typed text and Return. -/
def enter (t : String) : T Unit := do
  for c in t.toList do key (.char c)
  key .enter

/-- A file of a user's after its imports: `body` in a sketch `s`. -/
def file (body : List String) (eol := "\n") : String :=
  eol.intercalate (["open LeanKernel Sketch.Build", "", "def s : Sketch := sketch do"] ++ body ++
    ["", "#sketch s", ""])

/-- `t` in a new world, in sketch mode on the document `text`. -/
def within (env : Environment) (text : String) (t : T Unit) : IO Unit := do
  let doc ← SketchFile.elaborate env "" {}
  let st := (LeanTests.CadView.start text).openCadView false |>.1
  let go : T Unit := do
    rest
    command .cadSketchMode
    rest
    t
  discard <| go.run
    { st := LeanTests.CadView.settle st, env, doc, kept := ← SketchAnswer.Kept.new }

/-- `f` on the document's tab, as a command of the user there. -/
def inText (f : State → State) : T Unit := modify fun w =>
  let active := w.st.active
  { w with st := { f { w.st with active := 0 } with active } }

/-- The pointer goes on to a place that has no whole window point, and the worker answers. -/
def dragTo (x y : Float) : T Unit := do
  mouse .drag x y
  modify fun w => { w with st := w.st.modifyCad src fun p =>
    { p with sketch := { p.sketch with dragAt := (x, y) } } }
  answer

/-- The number of times that `part` is in `t`. -/
def count (t part : String) : Nat := (t.splitOn part).length - 1

/-- A triangle as a user has it: a corner fixed, the others placed. -/
def triangle : List String := [
  "  let a ← point \"A\"",
  "  let b ← point \"B\"",
  "  let c ← point \"C\"",
  "  let ab ← segment \"AB\" a b",
  "  let bc ← segment \"BC\" b c",
  "  let _ ← segment \"CA\" c a",
  "  fix a 0 0",
  "  horizontal ab",
  "  place b 4 0",
  "  place c 1 3"]

/-- The middle of the target `name` of the picture (`PxSketch.targets`). -/
def target (name : String) : T (Nat × Nat) := do
  let s := (← get).st
  let some (_, r) := (PxSketch.targets s (layout s)).find? (·.1 == name)
    | throw (IO.userError s!"no target {name}: {(PxSketch.targets s (layout s)).map (·.1)}")
  return (r.x + r.w / 2, r.y + r.h / 2)

/-- `n` clicks on the target `name`, one after the other. -/
def clickOn (name : String) (n := 1) : T Unit := do
  let pt ← target name
  let l := (layout (← get).st).text
  mousePt .drag pt .none
  for k in [0:n] do
    for kind in [MouseKind.press, .release] do
      send (.mouse { kind, button := .left, clicks := k + 1, col := l.x + 4, row := l.y + 4,
                     pt := some pt })

/-- The title and the text of the field that is open. -/
def field? : T (Option (String × String)) := return match (← get).st.overlay with
  | some (.quickPick q) => some (q.title, q.query)
  | _ => none

/-- One constraint is selected and deleted by clicks, and nothing goes with it. -/
def constraintFailures (env : Environment) (check : String → Bool → T Unit) : IO Unit := do
  let lines := triangle ++ ["  distance a b 4"]
  let undo : T Unit := do
    let active := (← get).st.active
    modify fun w => { w with st := (w.st.switchTab 0).1 }
    command .undo
    modify fun w => { w with st := (w.st.switchTab active).1 }
  within env (file lines) do
    let before ← text
    let without (l : String) : String := before.replace (l ++ "\n") ""
    -- by its row in the list: the constraints are fix, horizontal, distance
    clickOn "sketch.row:2"
    check "a click on a row selects the constraint and no entity, and stays in the view"
      ((← pane).sketch.rule? == some 1 && (← pane).sketch.picked.isEmpty &&
        (← get).st.cur.kind.isCad && (← text) == before)
    check "the status names it"
      ((← pane).sketchText?.any fun t => count t "horizontal\" selected" == 1)
    key .delete
    check "Delete takes this constraint and nothing else" ((← text) == without "  horizontal ab")
    check "and the message names it" (count (← pane).sketch.note "Deleted the constraint" == 1 &&
      count (← pane).sketch.note "nothing else" == 1 && (← pane).sketch.rule?.isNone)
    undo
    rest
    check "one undo brings it back" ((← text) == before)
    -- with the button of the row of tools
    clickOn "sketch.row:1"
    tap .cadSketchDelete
    check "the button deletes the constraint alone, also one of the origin"
      ((← text) == without "  fix a 0 0")
    undo
    rest
    -- with the ring, which is about what is under the pointer
    let pt ← target "sketch.row:2"
    mousePt .drag pt .none
    check "the ring over a row is about the constraint" (
      let p := ((LeanTests.CadView.pane? (State.ringSelect (← get).st)).getD {}).sketch
      p.rule? == some 1 && p.picked.isEmpty)
    -- by its number in the picture
    key .esc
    clickOn "sketch.number:3"
    check "a click on a number selects its constraint"
      ((← pane).sketch.rule? == some 2 && (← pane).sketch.picked.isEmpty)
    key .delete
    check "and Delete takes it alone" ((← text) == without "  distance a b 4")
    undo
    rest
    clickOn "sketch.number:3" 2
    check "a double click on a number opens the field with it" ((← field?).any (·.2 == "4"))
    enter "5"
    check "and changes it" ((← text) == before.replace "distance a b 4" "distance a b 5")
    undo
    rest
    -- an entity after a constraint: the constraint is not selected any more
    clickOn "sketch.row:2"
    clickPoint 2
    check "a click on a point takes the selection over"
      ((← pane).sketch.rule?.isNone && (← pane).sketch.picked == #[2])
    key .delete
    check "a point goes with what depends on it, and the message says that undo brings all back"
      (count (← text) "point \"C\"" == 0 && count (← pane).sketch.note "Undo brings all of it" == 1)
    undo
    rest
    check "in one step" ((← text) == before)
    -- a selection that another text makes old is given up
    clickOn "sketch.row:2"
    modify fun w =>
      let active := w.st.active
      let s := { w.st with active := 0 }
      let row := (before.splitOn "\n").idxOf "  fix a 0 0"
      let (s, _) := s.editRanges #[⟨⟨row, 0⟩, ⟨row + 1, 0⟩, ""⟩] none
      { w with st := { s with active } }
    rest
    check "a constraint selected by its place is not another one after an edit"
      ((← pane).sketch.rule?.isNone)
    -- a row leads to its statement
    clickOn "sketch.row:1" 2
    let some d := (← get).st.allDocs.find? (·.kind == .text) | return
    check "a double click on a row goes to its statement"
      ((d.buf.lines.getD d.buf.cur.line "") == "  horizontal ab")

/-- The button for a dimension makes the obvious one, and an angle is one that a person sees. -/
def dimensionFailures (env : Environment) (check : String → Bool → T Unit) : IO Unit := do
  within env (file triangle) do
    check "Dimension is dim before a selection"
      (!(← bar).any fun (_, b) => b.command == .cadSketchDimension && b.able)
    tap .cadSketchDimension
    check "and says what to select" (count (← pane).sketch.note "Select a line" == 1)
    click 2 0
    tap .cadSketchDimension
    check "a line without a number: the field opens with its length" ((← field?).any (·.2 == "4"))
    enter "4.5"
    check "and the length is written" (count (← text) "distance a b 4.5" == 1)
    rest
    tap .cadSketchDimension
    check "a line with a number: the field has that number" ((← field?).any (·.2 == "4.5"))
    let same ← text
    enter "4.5"
    check "the same number again changes nothing, and the view goes on" ((← text) == same &&
      ((← get).st.sketchFresh? src).toOption.isSome && !(← pane).sketch.settling)
    tap .cadSketchDimension
    enter "4"
    check "which is changed, and none is added"
      (count (← text) "distance a b 4\n" == 1 && count (← text) "distance" == 1)
    rest
    key .esc
    click 1.25 0
    tap .cadSketchDimension
    key .esc
    let before ← text
    clickPoint 2
    clickPoint 1
    key .esc
    clickPoint 1
    let some (x, y) := (← pane).sketch.data?.bind (·.at? 2) | return
    click x y (shift := true)
    tap .cadSketchDimension
    check "two points: their distance" ((← field?).any fun (t, _) => count t "Distance" == 1)
    key .esc
    check "a field that is given up writes nothing" ((← text) == before)
  within env (file ["  let a ← point \"A\"", "  let k ← circle \"K\" a", "  fix a 0 0",
      "  let b ← point \"B\"", "  let c ← point \"C\"", "  let l ← segment \"L\" b c",
      "  let d ← point \"D\"", "  let e ← point \"E\"", "  let m ← segment \"M\" d e",
      "  radius k 1", "  fix b 2 0", "  fix c 6 0", "  place d 2 3", "  place e 6 3",
      "  parallel l m"]) do
    click 1 0
    tap .cadSketchDimension
    check "a circle: its radius" ((← field?).any (·.2 == "1"))
    key .esc
    click 4 0
    tap .cadSketchDimension
    check "a line that the constraints fix: the view says so"
      ((← field?).isNone && count (← pane).sketch.note "fix this already" == 1)
    click 4 3 (shift := true)
    tap .cadSketchDimension
    check "two parallel lines: their distance" ((← field?).any (·.2 == "3"))
    enter "3.5"
    rest
    check "is written as one of a point and a line, and the lines are that far apart"
      (count (← text) "distanceTo " == 1 && (← pane).sketch.data?.any fun d =>
        (d.at? 5).any fun (_, y) => (y - 3.5).abs < 1e-6)
  -- an angle, on either side of the first line
  for up in [true, false] do
    let side := if up then "above" else "below"
    let doc := if up then triangle else triangle.map (·.replace "place c 1 3" "place c 1 (-3)")
    within env (file doc) do
      let h : Float := if up then 1.5 else -1.5
      let before ← text
      click 3 0
      click 0.5 h (shift := true)
      tap .cadSketchDimension
      check s!"the angle offered has no sign, {side}"
        ((← field?).any fun (t, q) => count t "Angle" == 1 && q.startsWith "71.")
      enter "72.1"
      check s!"72.1° is refused in the field, with the way out, {side}"
        ((← field?).any (fun (t, q) => count t "Use two lengths: 5.2 along" == 1 &&
          t.endsWith "16.1 square to it" && t.length ≤ 85 && q == "72.1") && (← text) == before)
      key .esc
      check s!"and the sketch is as it was, {side}" ((← text) == before)
      tap .cadSketchDimension
      enter "72"
      rest
      let still : T Bool := do
        let some (x, y) := (← pane).sketch.data?.bind (·.at? 2) | return false
        return x > 0 && (if up then y > 0 else y < 0)
      check s!"72 is taken from the side of the line, {side}"
        (count (← text) (if up then " 72\n" else " (-72)\n") == 1 && (← still))
      check s!"the picture shows it without a sign, {side}" (
        let s := (← get).st
        (PxSketch.ops s (layout s)).any fun | .text _ _ t .. => t == "72°" | _ => false)
      tap .cadSketchDimension
      check s!"a change offers what the picture shows, {side}" ((← field?).any (·.2 == "72"))
      enter "72.1"
      check s!"a change to 72.1 is refused in the field too, {side}"
        ((← field?).any fun (t, _) => count t "two lengths" == 1)
      key .esc
      tap .cadSketchDimension
      enter "60"
      rest
      check s!"a change keeps the side, {side}"
        (count (← text) (if up then " 60\n" else " (-60)\n") == 1 && (← still))

/-- The failures of the gestures. -/
def failures (env : Environment) : IO (Array String) := do
  let out ← IO.mkRef #[]
  let check (name : String) (ok : Bool) : T Unit := do
    let seen := s!"{(← pane).sketch.note}; {(← pane).sketchText?.getD "no sketch"}\n{← text}"
    LeanTests.Support.tried name ok
    unless ok do out.modify (·.push s!"{name}: {seen}")
  -- a triangle by three clicks and a close, in a sketch of one point
  within env (file ["  let o ← point \"O\"", "  fix o 0 0", "  place o 0 0"]) do
    let before ← text
    tap (.cadSketchTool .run)
    check "a press on the row of tools takes the tool" ((← pane).sketch.tool == .run)
    let p ← pane
    let r := p.camera.half * 0.5
    click 0 0
    click r 0
    click 0 r
    check "nothing is written before a run of segments ends" ((← text) == before)
    click 0 0
    let t ← text
    check "a triangle: two new points and three segments"
      (count t "← point" == 3 && count t "← segment" == 3 && count t "place p" == 2)
    rest
    check "the view reads the new text" ((← pane).sketch.data?.any (·.entities.size == 6))
    check "nothing is refused after it" ((← pane).sketch.note.isEmpty)
    key .esc
    modify fun w => { w with st := (w.st.switchTab 0).1 }
    command .undo
    check "one undo takes the triangle back" ((← text) == before)
  -- constraints with and without a number
  within env (file triangle) do
    check "the sketch is shown from above" ((← pane).picksSketch &&
      (← pane).sketch.data?.any (·.freedom == 3))
    click 2 0
    click 2.5 1.5 (shift := true)
    check "two segments are selected" ((← pane).sketch.picked == #[3, 4])
    command (.cadConstrain .equalLength)
    check "equal sides" (count (← text) "equalLength ab bc" == 1)
    rest
    check "one degree of freedom less" ((← pane).sketch.data?.any (·.freedom == 2))
    key .esc
    click 2 0
    command (.cadConstrain .distance)
    enter "√2 + 5"
    check "a length typed with a root sign" (count (← text) "distance a b (root 2 + 5)" == 1)
    rest
    check "the length is solved" ((← pane).sketch.data?.any (·.freedom == 1))
    command (.cadConstrain .distance)
    enter "9"
    rest
    check "a second length is a conflict, in words" ((← pane).sketch.data?.any (·.refusal != "") &&
      ((← pane).sketchText?.any fun t => count t "conflict" > 0))
    click 2 0
    command .cadSketchDimension
    check "two numbers about one segment: the view asks which" ((← pane).sketch.note != "")
    command .undo
  constraintFailures env check
  dimensionFailures env check
  -- an edge taken from a part gets its name when something is said about it
  let statement := some ((0, 2), (0, 30))
  let edge : Cad.SketchData := { decl := `s, entities := #[
    { kind := .point, name := "e1.start", taken := true, range? := statement },
    { kind := .point, name := "e1.stop", taken := true, range? := statement },
    { kind := .segment, name := "e1", taken := true, range? := statement }] }
  let named := (Cad.namesOf edge #["  let _ ← edgeOf \"e1\" pick"] #[1, 2]).toOption.any
    fun (vs, g, _) => vs == #["e2.stop", "e2.line"] && g.map (·.newText) == #["e2"]
  LeanTests.Support.tried "the end and the line of an edge taken get one name" named
  unless named do
    out.modify (·.push "the end and the line of an edge taken have one name")
  -- a length leaves two positions for a corner: its place says which one is meant
  within env (file (triangle.map fun l =>
      (l.replace "place b 4 0" "place b (-4) 0").replace "place c" "fix c")) do
    click (-2) 0
    modify fun w => { w with st := { w.st with pickAccepted? := some "5" } }
    command (.cadConstrain .distance)
    rest
    check "a length keeps the corner on its side"
      (count (← text) "distance a b 5" == 1 && count (← text) "place b (-4) 0" == 1 &&
        (← pane).sketch.data?.any (fun d => d.at? 1 |>.any fun (x, _) => (x + 5).abs < 0.001))
  -- the row of tools: what fits the selection, and what the buttons do
  within env (file triangle) do
    let constraints := return (← bar).filterMap fun (_, b) => match b.command with
      | .cadConstrain k => some k
      | _ => none
    let able (c : UI.Command) := return (← bar).any fun (_, b) => b.command == c && b.able
    check "the row has the tools, and no constraint before a selection"
      ((← bar).size == 15 && (← constraints).isEmpty && !(← able .cadSketchDelete))
    let t := (← get).st
    check "the icons of the row are drawn, and their masks are asked for"
      (let ops := PxSketch.ops t (layout t)
       let keys := (PxSketch.masks t (layout t)).map (·.key)
       let drawn := ops.filterMap fun | .bitmap k .. => some k | _ => none
       !drawn.isEmpty && drawn.all keys.contains)
    click 2 0
    click 2.5 1.5 (shift := true)
    check "two segments offer angle, parallel, perpendicular and equal length"
      ((← constraints) == #[.angle, .parallel, .perpendicular, .equalLength])
    mouse .drag 2.5 1.5 (button := .none)
    check "the words name them, also with the pointer on a selected part"
      ((← pane).sketchText?.any fun t => count t "Constraints that fit: Angle" == 1)
    let some (pt, _) := (← bar).find? (·.2.command == .cadConstrain .equalLength) | return
    mousePt .drag pt .none
    let t := (← get).st
    check "the name of a button is shown under it"
      ((PxSketch.ops t (layout t)).any fun | .text _ _ n .. => n == "Equal Length" | _ => false)
    tap (.cadConstrain .equalLength)
    rest
    check "a press on a constraint writes it" (count (← text) "equalLength ab bc" == 1)
    key .esc
    clickPoint 2
    click 2 0 (shift := true)
    check "a point and a segment offer the distance and the point on the line"
      ((← constraints) == #[.distanceTo, .onLine])
    key .esc
    clickPoint 2
    tap .cadSketchDelete
    check "a press on Delete deletes" (count (← text) "point \"C\"" == 0)
  -- Escape: the tool, the selection, then nothing
  within env (file triangle) do
    let before ← text
    let tabs := (← get).st.allDocs.size
    click 1 3
    tap (.cadSketchTool (.draw .segment))
    let r := (← pane).camera.half * 0.25
    click r (r * 0.5)
    key .esc
    check "Escape gives up the points of the tool" ((← pane).sketch.draft.isEmpty &&
      (← pane).sketch.tool == .draw .segment)
    key .esc
    check "then the tool" ((← pane).sketch.tool == .select && (← pane).sketch.picked == #[2])
    key .esc
    check "then the selection" (← pane).sketch.picked.isEmpty
    for _ in [0:3] do key .esc
    check "then it does nothing, and the view stays open" ((← text) == before &&
      (← get).st.allDocs.size == tabs && (← get).st.cur.kind.isCad)
    tap (.cadSketchTool (.draw .segment))
    click r (r * 0.5)
    click r r
    check "a segment ends with its second click" (count (← text) "← segment" == 4 &&
      (← pane).sketch.draft.isEmpty)
  -- a line, an arc and a line in one chain, which stays open; Finish
  let origin := ["  let o ← point \"O\"", "  fix o 0 0"]
  within env (file origin) do
    let r := (← pane).camera.half * 0.4
    tap (.cadSketchTool .run)
    click (-r) (-r)
    click (-r) 0
    tap (.cadSketchTool .arc3)
    check "another tool writes the run and goes on from its end"
      (count (← text) "← segment" == 1 && (← pane).sketch.chain?.isSome)
    rest
    click r 0
    click 0 r
    check "an arc from the end of the run through three points: two clicks more"
      (count (← text) "← arc" == 1 && count (← text) "← point" == 5)
    rest
    tap (.cadSketchTool .run)
    click r (-r)
    key .esc
    check "Escape writes what is drawn of a run" (count (← text) "← segment" == 2)
    rest
    check "the three are one open chain, which is said and is no error"
      ((← pane).sketch.data?.any (fun d => d.opens.size == 1 && d.outlines.isEmpty &&
        d.crossed.isEmpty) && (← pane).sketchText?.any fun t => count t "1 open chain" == 1)
    key .esc
    key .esc
    check "Escape has given up the chain and the tool"
      ((← pane).sketch.tool == .select && (← pane).sketch.chain?.isNone)
    let undo : T Unit := do
      modify fun w => { w with st := (w.st.switchTab 0).1 }
      command .undo
      modify fun w => { w with st := (w.st.switchTab 1).1 }
    -- the first edge gives the sides of a cut, and the arc after it is drawn against it
    click (-r) (r * (-0.5))
    tap .cadSketchDelete
    check "the first edge of an open chain goes: the message says that the sides change places"
      (count (← text) "← segment" == 1 && count (← pane).sketch.note "change places" == 1)
    undo
    rest
    check "one undo brings the first edge back" (count (← text) "← segment" == 2)
    click r (r * (-0.5))
    tap .cadSketchDelete
    check "the last one goes: nothing is said of the sides" (count (← text) "← segment" == 1 &&
      count (← pane).sketch.note "change places" == 0)
    undo
    rest
    let before ← text
    tap .cadSketchFinish
    check "Finish leaves the sketch and writes nothing"
      (!(← pane).picksSketch && (← text) == before)
  -- a run that is not written yet is not lost by Finish
  within env (file origin) do
    let r := (← pane).camera.half * 0.4
    tap (.cadSketchTool .run)
    click (-r) (-r)
    click (-r) 0
    tap .cadSketchFinish
    check "Finish writes a run that is being drawn" (count (← text) "← segment" == 1)
  -- a rectangle with two circles in it
  within env (file origin) do
    let r := (← pane).camera.half * 0.6
    tap (.cadSketchTool .rectangle)
    click (-r) (-r)
    click r r
    let t ← text
    check "a rectangle: four sides with their directions" (count t "← segment" == 4 &&
      count t "horizontal" == 2 && count t "vertical" == 2 && count t "← point" == 5)
    rest
    tap (.cadSketchTool (.draw .circle))
    for x in [-r * 0.5, r * 0.5] do
      click x (r * 0.4)
      click (x + r * 0.2) (r * 0.4)
      rest
    check "a rectangle and two circles are three outlines"
      ((← pane).sketch.data?.any fun d => d.outlines.size == 3 && d.opens.isEmpty)
  -- a rectangle from its centre, with its size typed
  let answered (typed : String) : T Unit := do
    modify fun w =>
      { w with st := { w.st with overlay := none, pickAccepted? := some typed } }
    command (.cadSketchTool .centreRectangle)
  within env (file origin) do
    let r := (← pane).camera.half * 0.5
    let before ← text
    tap (.cadSketchTool .centreRectangle)
    click 0 0
    click (-r) (r * 0.7)
    check "the corner asks for the size, and nothing is written yet"
      ((← get).st.overlay.isSome && (← text) == before)
    key .esc
    key .enter
    let drawn ← text
    check "Enter takes the rectangle as it is drawn, about the origin"
      (count drawn "across o [" == 2 && count drawn "← point" == 5 && count drawn "← segment" == 4)
    rest
    check "it is fully defined" ((← pane).sketch.data?.any fun d =>
      d.freedom == 0 && d.refusal.isEmpty && d.outlines.size == 1)
  let sizes := ["57x40", "57 × 40", "57, 40", "5.5", "√2 + 1", "x1 x 3", "0", "-4 x 3", "3 x 4 x 5"]
  within env (file origin) do
    check "the sizes that a person types" (sizes.map (fun t => (Cad.sizesOf t).toOption) ==
      [("57", some "40"), ("57", some "40"), ("57", some "40"), ("5.5", none), ("√2 + 1", none),
        ("x1", some "3")].map some ++ [none, none, none])
  -- by the name of a number of the file
  within env ("def size : LeanKernel.Surd := 57\n\n" ++ file origin) do
    let r := (← pane).camera.half * 0.3
    tap (.cadSketchTool .centreRectangle)
    click 0 0
    click r r
    answered "size"
    rest
    check "a square whose size has a name in the file" (count (← text) "s4] (size)" == 1 &&
      ((← pane).sketch.data?.any fun d => d.freedom == 0 && d.outlines.size == 1 &&
        d.constraints.any (·.text == "57 across s1, s2, s3, s4 about O")))
  -- about a place that is no point yet, which stays free
  within env (file origin) do
    let r := (← pane).camera.half * 0.3
    tap (.cadSketchTool .centreRectangle)
    click r r
    click (2 * r) (1.5 * r)
    answered "√2 + 1"
    rest
    check "a square about a free centre: the centre is free and the size is not"
      ((← pane).sketch.data?.any fun d => d.freedom == 2 && d.outlines.size == 1 &&
        d.constraints.all (·.state != .conflict))
  within env (file origin) do
    let r := (← pane).camera.half * 0.5
    tap (.cadSketchTool .centreRectangle)
    click 0 0
    click r r
    answered "57 x"
    check "what is no size is asked again" ((← get).st.overlay.isSome)
    answered "57 x 40"
    let t ← text
    check "a width and a height are one number each" (count t "57" == 1 && count t " 40" == 1)
    rest
    let some d := (← pane).sketch.data? | return
    check "the rectangle has the size, with the origin in its middle"
      (d.freedom == 0 && d.refusal.isEmpty && (d.box?.any fun b =>
        b.lo.x == -28.5 && b.hi.x == 28.5 && b.lo.y == -20 && b.hi.y == 20))
    check "each number is one constraint of the list" ((d.constraints.filter fun c =>
      c.dimension?.isSome).map (·.text) ==
        #["57 across s4, s2 about O", "40 across s1, s3 about O"])
    check "a side's number is its length" ((d.entities.findIdx? (·.name == "s1")).any fun i =>
      (d.numbersOf #[i]).map (d.constraints[·]!.text) == #["57 across s4, s2 about O"])
  within env (file origin) do
    let r := (← pane).camera.half * 0.5
    let before ← text
    tap (.cadSketchTool .centreRectangle)
    click 0 0
    click r (-r)
    answered "57"
    let t ← text
    check "a square is one number" (count t "57" == 1 && count t "across" == 1)
    rest
    tap (.cadSketchTool .select)
    click 0 (-28.5)
    modify fun w => { w with st := { w.st with pickAccepted? := some "56" } }
    command .cadSketchDimension
    rest
    check "the number of a side changes the square about its centre" (count (← text) "56" == 1 &&
      count (← text) "57" == 0 && (← pane).sketch.data?.any fun d => d.box?.any fun b =>
        b.lo.x == -28 && b.hi.x == 28 && b.lo.y == -28 && b.hi.y == 28)
    let active := (← get).st.active
    modify fun w => { w with st := (w.st.switchTab 0).1 }
    command .undo
    command .undo
    modify fun w => { w with st := (w.st.switchTab active).1 }
    check "two steps of undo, one for each change" ((← text) == before)
  -- construction by a button
  within env (file triangle) do
    let before ← text
    click 2 0
    tap .cadSketchMark
    check "the button marks a segment as construction" (count (← text) "construction ab" == 1)
    rest
    check "what is left is an open chain" ((← pane).sketch.data?.any (·.opens.size == 1))
    tap .cadSketchMark
    check "and clears the mark" ((← text) == before)
    rest
    click 1 1
    check "a press on nothing clears the selection" (← pane).sketch.picked.isEmpty
  -- a sketch in another plane
  within env ((file triangle).replace ":= sketch do" ":= sketch (plane := .offset .xz 2) do") do
    check "a sketch in XZ is seen square to its plane, from the side of the normal"
      ((← pane).sketch.data?.any fun d => d.frame == (Cad.BasePlane.frame .xz).offset 2)
    mouse .press 1 3
    mouse .drag 1.5 3.25
    answer
    mouse .release 1.5 3.25
    check "a drag goes to the place under the pointer" (count (← text) "place c 1.5" == 1)
  -- the rings carry the same commands for the selection
  within env (file triangle) do
    click 2 0
    click 2.5 1.5 (shift := true)
    stroke (← at_ 2 0) 0 (-60)
    check "a stroke up in the ring of the right button asks for the angle"
      ((← get).st.overlay.isSome)
    key .esc
    let slots := return ((← get).st.ringPress (.user 2) 0 0 0).1.slots.toArray.filterMap id
    let context := return ((← get).st.ringPress .context 0 0 0).1.slots.toArray.filterMap id
    check "the third ring has the commands of the ring of the right button"
      ((← slots).map (·.command) == (← context).map (·.command) && (← slots).size == 7)
    stroke (← at_ 2 0) 60 0
    rest
    check "a stroke to the right makes the sides perpendicular"
      (count (← text) "perpendicular ab bc" == 1)
    key .esc
    let some (x, y) := (← pane).sketch.data?.bind (·.at? 2) | return
    stroke (← at_ x y) 0 (-60)
    check "a ring over a point that is not selected is about that point"
      ((← pane).sketch.picked == #[2] && count (← text) "fix c" == 1)
  -- the camera over a sketch
  within env (file triangle) do
    let c := (← pane).camera
    key (.char '+')
    check "the plus key comes nearer to a sketch" ((← pane).camera.half < c.half)
    mousePt .wheelDown (← at_ 1 1)
    mousePt .wheelDown (← at_ 1 1)
    check "a wheel goes away from it" ((← pane).camera.half > c.half)
    mouse .press 1 3
    mouse .drag 1.5 3.25
    answer
    mouse .release 1.5 3.25
    rest
    check "a drag after a zoom goes to the place under the pointer"
      (count (← text) "place c 1.5" + count (← text) "place c 1.4" == 1)
    key (.char 'f')
    check "f frames the sketch" (((← pane).camera.half - c.half).abs < c.half * 0.2)
  -- a drag changes the text while the pointer moves, and is one undo step
  within env (file triangle) do
    let before ← text
    mouse .press 1 3
    mouse .drag 1.5 3.25
    answer
    let one ← text
    check "a move writes the numbers" (one != before && count one "place c 1.5" == 1)
    mouse .drag 1.75 3.5
    mouse .drag 2 3.5
    answer
    let two ← text
    check "a second move writes the last place" (two != one && count two "place c 2" == 1 &&
      count two "place" == 2)
    check "a drag is said to be approximate"
      ((← pane).sketchText?.any fun t => count t "pproximate" > 0)
    mouse .release 2 3.5
    rest
    check "the release keeps the text" ((← text) == two && (← pane).sketch.hold?.isNone &&
      (← pane).sketch.drag?.isNone)
    check "the sketch is read again" ((← pane).sketch.data?.any (·.version == (← pane).version))
    modify fun w => { w with st := (w.st.switchTab 0).1 }
    command .undo
    check "one undo takes the drag back" ((← text) == before)
  -- Escape during a drag
  within env (file triangle) do
    let before ← text
    mouse .press 1 3
    for k in [1:6] do
      mouse .drag (1 + 0.25 * k.toFloat) 3
      answer
    check "five moves changed the text" ((← text) != before)
    key .esc
    check "Escape puts the text back" ((← text) == before && (← pane).sketch.hold?.isNone)
    mouse .release 2 3
    rest
    check "and the sketch as it was" ((← text) == before &&
      (← pane).sketch.data?.any (·.at? 2 == some (1, 3)))
  -- what the user did before a drag stays, with its undo and its redo
  let theirs (t : T Unit) : IO Unit := within env (file triangle) do
    inText fun s => (s.editRanges #[⟨⟨1, 0⟩, ⟨1, 0⟩, "-- one"⟩] none).1
    inText fun s => (s.editRanges #[⟨⟨1, 6⟩, ⟨1, 6⟩, " -- two"⟩] none).1
    rest
    t
  let one := (file triangle).replace "\n\ndef" "\n-- one\ndef"
  let two := (file triangle).replace "\n\ndef" "\n-- one -- two\ndef"
  let steps (what : String) : T Unit := do
    check s!"{what}: the text of the press, not saved" ((← text) == two &&
      (← get).st.allDocs.any fun d => d.kind == .text && d.doc.dirty)
    inText (·.doUndo.1)
    check s!"{what}: undo takes back the user's last step" ((← text) == one)
    inText (·.doUndo.1)
    check s!"{what}: and then the one before it" ((← text) == file triangle)
    inText (·.doRedo.1)
    inText (·.doRedo.1)
    check s!"{what}: redo makes both again" ((← text) == two)
  let away : T Unit := do
    mouse .press 1 3
    dragTo 1.5 3.25
    check "the move is in the text" (count (← text) "place c 1.5" == 1)
  let usable (what : String) : T Unit := do
    rest
    check s!"{what}: the sketch can be changed after it"
      ((← get).st.sketchFresh? src).toOption.isSome
  -- to exactly the start, and to places that have the same digits in the text
  for (how, x, y) in #[("a return", 1.0, 3.0), ("a near return", 1.0001, 3.0),
      ("another near return", 1.0, 2.9999)] do
    theirs do
      away
      dragTo x y
      check s!"{how}: the text is that of the press" ((← text) == two)
      key .esc
      mouse .release 1 3
      usable s!"{how}, then Escape"
      steps s!"{how}, then Escape"
    theirs do
      away
      dragTo x y
      mouse .release 1 3
      usable s!"{how}, then the release"
      steps s!"{how}, then the release"
    theirs do
      away
      dragTo x y
      dragTo 2 3.5
      let moved ← text
      check s!"{how}, then on: the move is all that changed" (moved != two &&
        count moved "-- one -- two" == 1 && count moved "place c 2" == 1)
      mouse .release 2 3.5
      usable s!"{how}, then on"
      inText (·.doUndo.1)
      check s!"{how}, then on: the drag is one undo step" ((← text) == two)
      inText (·.doRedo.1)
      check s!"{how}, then on: and one redo step" ((← text) == moved)
      inText (·.doUndo.1)
      steps s!"{how}, then on and undone"
    theirs do
      away
      dragTo x y
      dragTo 2 3.5
      dragTo x y
      dragTo x y
      dragTo 1.5 3.25
      key .esc
      mouse .release 1.5 3.25
      usable s!"{how} twice, then on and Escape"
      steps s!"{how} twice, then on and Escape"
    theirs do
      mouse .press 1 3
      mouse .drag 1.5 3.25
      dragTo x y
      check s!"{how} before the first answer writes nothing" ((← text) == two)
      mouse .release 1 3
      usable s!"{how} before the first answer"
      steps s!"{how} before the first answer"
  -- what the user took back before a drag can be made again when the drag is given up
  for back in [false, true] do
    theirs do
      inText (·.doUndo.1)
      rest
      away
      if back then dragTo 1 3
      key .esc
      mouse .release 1.5 3.25
      check "a drag given up leaves the text" ((← text) == one)
      inText (·.doRedo.1)
      check "and redo makes the user's step again" ((← text) == two)
  -- the document in two tabs: each has its own steps
  theirs do
    modify fun w =>
      let second := { w.st.docs[0]! with uid := 1000000 }
      { w with st := { w.st with docs := w.st.docs.push second } }
    away
    dragTo 1 3
    key .esc
    mouse .release 1 3
    let texts := (← get).st.allDocs.filter (·.kind == .text)
    check "both tabs have the text of the press and the user's steps" (texts.size == 2 &&
      texts.all fun d => "\n".intercalate d.buf.lines.toList == two && d.undo.past.length == 2)
  -- the view shows the numbers of the text after a drag that ended without writing its own
  let older : T Unit := do
    mouse .press 4 0
    mouse .drag 4.5 0
    inText fun s => (s.editRanges #[⟨⟨1, 0⟩, ⟨1, 0⟩, "-- two"⟩] none).1
    mouse .release 4.5 0
  let near : T Unit := do
    mouse .press 4 0
    mouse .drag 4.5 0
    dragTo 3.9998 0
    mouse .release 4 0
  for (how, place, ended) in #[
      ("an edit before the answer to a move", "place b (8/2) 0", older),
      ("a first move that has the digits of the press", "place b 4 0", near)] do
    let file := (file triangle).replace "place b 4 0" place
    let shown : T Unit := do
      check s!"{how}: the text keeps its place" (count (← text) place == 1)
      check s!"{how}: the view shows the place of the text"
        ((← pane).sketch.data?.any (·.at? 1 == some (4, 0)))
      check s!"{how}: the sketch can be changed after it"
        ((← get).st.sketchFresh? src).toOption.isSome
    within env file do
      ended
      -- until the sketch is read again, no command takes the numbers of the move
      for _ in [0:40] do
        let place? := (← pane).sketch.data?.bind (·.at? 1)
        check s!"{how}: no gesture from a place that is not in the text"
          (place? == some (4, 0) || ((← get).st.sketchFresh? src).toOption.isNone)
        send (.tick ((← get).st.nowMs + 400))
        discard serveOne
      shown
      click 2 0
      tap .cadSketchDimension
      check s!"{how}: Dimension offers the length of the text" ((← field?).any (·.2 == "4"))
      enter ""
      check s!"{how}: and writes it" (count (← text) "distance a b 4\n" == 1)
    within env file do
      ended
      rest
      mouse .press 1 3
      mouse .drag 1.5 3.25
      answer
      mouse .release 1.5 3.25
      rest
      check s!"{how}: a drag of another corner writes that corner alone"
        (count (← text) place == 1 && count (← text) "place c 1.5" == 1)
  -- Both the first press and a press after cancellation take a fresh count and history.
  theirs do
    for _ in [0:2] do
      let old ← pane
      mouse .press 1 3
      let started ← pane
      check "the point press opens its own drag and retires older moves"
        (started.moves == old.moves.begin && started.sketch.drag?.isNone &&
          started.sketch.hold?.any fun h => !h.released && h.point == 2 && !h.bases.isEmpty)
      mouse .drag 1.5 3.25
      check "the first move has the next number"
        ((← pane).moves == old.moves.begin.next && (← pane).moves.waits)
      key .esc
      mouse .release 1.5 3.25
    steps "two presses and cancellations"
  -- A refused list or sketch ends the released drag without rolling back its first edit.
  for list in [true, false] do
    theirs do
      away
      let edited ← text
      mouse .drag 2 3.5
      let some request := (← pane).next? | throw (IO.userError "no request for the last move")
      let some _ ← answered? | throw (IO.userError "no answer to the last move")
      let n := (← get).asks
      mouse .release 2 3.5
      send (.tick ((← get).st.nowMs + RunCad.debounceMs + 1))
      send (.app (.cadFailed src 1 n request "old version" false))
      if !list then answer
      let some retry := (← pane).next? | throw (IO.userError "no request to reread the text")
      let which := if list then "list" else "sketch"
      check s!"the {which} is requested for the new version"
        (if list then retry matches .list .. else retry matches .sketch ..)
      let some _ ← answered? | throw (IO.userError "missing reading")
      send (.app (.cadFailed src 1 (← get).asks retry "reread failed" false))
      let p ← pane
      check s!"a failed {which} releases the hold and explains how to retry"
        (p.asking.isNone && p.sketch.hold?.isNone && p.sketch.drag?.isNone &&
          count p.sketch.note "Refresh View" == 1 && count p.sketch.note "reread failed" == 1)
      check s!"the failed {which} leaves the previous move in the text" ((← text) == edited)
      command .cadRefresh
      usable s!"after a refused {which} and Refresh View"
      inText (·.doUndo.1)
      steps s!"the move before a refused {which}, undone"
  -- A failed request for a different sketch cannot prevent a drag of this one.
  theirs do
    modify fun w => { w with st := w.st.modifyCad src fun p =>
      { p with failed := p.failed.push (.sketch p.version `another, "cannot read another") } }
    away
    mouse .release 1.5 3.25
    usable "after a failure on a different sketch"
    inText (·.doUndo.1)
    steps "the move on the working sketch undone"
  -- another press before the last answer of the drag
  theirs do
    mouse .press 1 3
    mouse .drag 1.5 3.25
    let delayed? ← answered?
    mouse .release 1.5 3.25
    mouse .press 4 0
    check "a quick second press explains why it cannot start yet"
      ((← pane).sketch.hold?.any (·.released) && !(← pane).sketch.note.isEmpty)
    mouse .drag 4.5 0
    mouse .release 4.5 0
    if let some m := delayed? then send (.app m)
    check "the delayed move reaches the document and ends its drag"
      (delayed?.isSome && (← pane).sketch.hold?.isNone &&
        count (← text) "place c 1.5" == 1 && count (← text) "place b 4 0" == 1)
    usable "after the delayed move"
    inText (·.doUndo.1)
    steps "the delayed move undone"
  -- The view takes the first edit while the final request is in flight.
  for cancel in [false, true] do
    theirs do
      away
      mouse .drag 2 3.5
      let old ← pane
      let some request := old.next? | throw (IO.userError "no request for the last move")
      let some _ ← answered? | throw (IO.userError "no answer to the last move")
      let n := (← get).asks
      mouse .release 2 3.5
      send (.tick ((← get).st.nowMs + RunCad.debounceMs + 1))
      check "the view takes the first edit while awaiting the last"
        ((← pane).version > old.version && (← pane).asking == some n)
      send (.app (.cadFailed src 1 n request "old version" false))
      let pending ← pane
      check "the obsolete failure frees the worker and keeps the target"
        (pending.asking.isNone && pending.moves == old.moves && pending.moves.waits &&
          pending.sketch.hold?.any (·.released) && pending.sketch.dragAt == old.sketch.dragAt &&
          pending.sketch.drag? == old.sketch.drag? && count (← text) "place c 1.5" == 1)
      if cancel then
        key .esc
        usable "Escape before a retry"
        steps "Escape before a retry"
      else
        modify fun w => { w with st := w.st.modifyCad src fun p =>
          { p with failed := p.failed.push (.sketch p.version `other, "background failure") } }
        send (.tick (← get).st.nowMs)
        check "a failed background sketch leaves the released move waiting"
          ((← pane).sketch.hold?.any (·.released) && (← pane).moves == pending.moves)
        answer
        answer
        check "after the list and sketch the same move is asked again"
          ((← pane).next?.any fun a => match a with
            | .drag v _ _ k .. => v == pending.version && k == old.moves.given
            | _ => false)
        answer
        check "the last move wins and finishes the released drag"
          (count (← text) "place c 2" == 1 && (← pane).sketch.hold?.isNone)
        usable "after a retry"
        inText (·.doUndo.1)
        steps "the retried move undone"
  -- An intervening edit may leave no sketch for the view to retry.
  theirs do
    away
    mouse .drag 2 3.5
    let some request := (← pane).next? | throw (IO.userError "no request for the last move")
    let some _ ← answered? | throw (IO.userError "no answer to the last move")
    let n := (← get).asks
    mouse .release 2 3.5
    inText fun s =>
      let stop : Ideil.Core.Pos := ⟨s.buf.lines.size - 1, s.buf.lines.back!.length⟩
      (s.editRanges #[⟨⟨2, 0⟩, stop, "-- sketch removed"⟩] none).1
    let edited ← text
    send (.tick (← get).st.nowMs)
    send (.tick ((← get).st.nowMs + RunCad.debounceMs + 1))
    send (.app (.cadFailed src 1 n request "old version" false))
    check "the changed text ends a released drag before another sketch is needed"
      ((← pane).sketch.hold?.isNone && (← pane).sketch.drag?.isNone &&
        count edited "-- sketch removed" == 1 && count edited "#sketch" == 0 && (← text) == edited)
    answer
    check "the new list has no sketch and the old hold cannot keep the view busy"
      (!(← pane).picksSketch && (← pane).sketch.hold?.isNone && (← text) == edited)
  -- the answer to a move of a drag that was given up comes during the next drag
  within env (file triangle) do
    let before ← text
    mouse .press 1 3
    mouse .drag 2 3.5
    let late? ← answered?
    key .esc
    mouse .release 2 3.5
    mouse .press 4 0
    mouse .drag 4.5 0
    if let some m := late? then send (.app m)
    check "the answer to an older drag is not taken for this one"
      (late?.isSome && (← text) == before)
    answer
    mouse .release 4.5 0
    rest
    check "and this drag moves its own point"
      (count (← text) "place b 4.5" == 1 && count (← text) "place c 1 3" == 1)
  -- a release that went to another window
  within env (file triangle) do
    mouse .press 1 3
    mouse .drag 1.5 3.25
    answer
    let moved ← text
    mouse .drag 2.5 2 (button := .none)
    rest
    check "a drag whose release never came ends where it was" ((← text) == moved &&
      (← pane).sketch.hold?.isNone)
  -- an edit from elsewhere during a drag, and a fixed point
  within env (file triangle) do
    mouse .press 1 3
    mouse .drag 1.5 3.25
    answer
    modify fun w =>
      let active := w.st.active
      let s := { w.st with active := 0 }
      let (s, _) := s.editRanges #[⟨⟨0, 0⟩, ⟨0, 0⟩, "-- x\n"⟩] none
      { w with st := { s with active } }
    let edited ← text
    mouse .drag 2 3.5
    answer
    check "an edit from elsewhere ends the drag and stays" ((← text) == edited &&
      (← pane).sketch.hold?.isNone && (← pane).sketch.note == RunSketch.elsewhereText)
    mouse .release 2 3.5
    rest
    mouse .press 0 0
    mouse .drag 1 1
    check "a fixed point stays, and says why" ((← text) == edited &&
      count (← pane).sketch.note "fixed" == 1)
    mouse .release 1 1
  -- a deletion takes what depends on it
  within env (file triangle) do
    click 1 3
    key .delete
    let t ← text
    check "a point goes with its segments" (count t "point \"C\"" == 0 &&
      count t "BC" == 0 && count t "CA" == 0 && count t "place c" == 0 && count t "segment" == 1)
    check "and says so" ((← pane).sketch.note != "")
    rest
    check "the rest is a sketch" ((← pane).sketch.data?.any (·.entities.size == 3))
    command (.cadSketchTool (.draw .circle))
    click 1 1
    click 1.5 1
    check "a circle has its centre and its radius" (count (← text) "← circle" == 1 &&
      count (← text) "radius" == 1)
  -- a mark of construction goes with what it is about, and stays with another entity
  within env (file (triangle ++ ["  construction ab", "  construction bc"])) do
    check "construction is read from the text"
      ((← pane).sketch.data?.any fun d => d.entities.map (·.construction) ==
        #[false, false, false, true, true, false])
    click 1 3
    key .delete
    check "a mark of construction goes with its segment"
      (count (← text) "construction bc" == 0 && count (← text) "construction ab" == 1)
  -- every constraint, on what it takes
  let shapes := ["  let a ← point \"A\"", "  let b ← point \"B\"", "  let c ← point \"C\"",
    "  let _ ← segment \"AB\" a b", "  let _ ← line \"BC\" b c", "  let k ← circle \"K\" a",
    "  let _ ← circle \"L\" c", "  radius k 1", "  place a 0 0", "  place b 6 1", "  place c 2 5"]
  for k in Cad.ConstraintKind.all do
    let picked : Array Nat := match k with
      | .fix => #[0]
      | .coincident | .distance => #[0, 2]
      | .distanceTo | .onLine => #[0, 4]
      | .radius => #[6]
      | .angle | .parallel | .perpendicular | .equalLength => #[3, 4]
      | .horizontal | .vertical => #[3]
      | .equalRadius | .touches => #[5, 6]
      | .onCircle => #[5, 1]
      | .tangent => #[3, 5]
    within env (file shapes) do
      let before := ((← pane).sketch.data?.map (·.constraints.size)).getD 0
      modify fun w => { w with st := w.st.modifyCad src fun p =>
        { p with sketch := { p.sketch with picked } } }
      check s!"a constraint is offered where it fits: {k.word}"
        ((← pane).sketch.data?.any fun d => (d.fitting picked).contains k)
      command (.cadConstrain k)
      if k.asks then enter (if k == .angle then "30" else "7/2")
      rest
      let p ← pane
      check s!"a constraint is one statement more, and Lean reads it: {k.word}"
        (p.sketch.data?.any fun d => d.version == p.version &&
          d.constraints.size == before + 1)
  -- every tool
  for (kind, places) in #[(Cad.EntityKind.point, #[(1.0, 2.0)]), (.line, #[(1, 2), (3, 2.5)]),
      (.circle, #[(1, 2), (2, 2)]), (.arc, #[(1, 2), (2, 2), (1, 3)])] do
    within env (file ["  let a ← point \"A\"", "  let b ← point \"B\"", "  place a 0 0",
        "  place b 4 4"]) do
      command (.cadSketchTool (.draw kind))
      for (x, y) in places do click x y
      rest
      let p ← pane
      check s!"a drawn entity is read by Lean: {kind.word}" (p.sketch.data?.any fun d =>
        d.version == p.version && d.entities.any (·.kind == kind) && d.entities.size > 2)
  -- a gesture on a text that changed is refused
  within env (file triangle) do
    modify fun w =>
      let active := w.st.active
      let s := { w.st with active := 0 }
      let (s, _) := s.editRanges #[⟨⟨0, 0⟩, ⟨0, 0⟩, "-- ∀é\n"⟩] none
      { w with st := { s with active } }
    let edited ← text
    click 1 3
    key .delete
    check "a gesture on an old picture changes nothing" ((← text) == edited &&
      (← pane).sketch.note == RunSketch.readingText)
    rest
    key .delete
    check "and goes on when the text is read" (count (← text) "point \"C\"" == 0)
  -- CRLF, characters outside ASCII, a deeper indentation
  within env (file (triangle.map ("   " ++ ·) ++ ["     -- ångström ∀"]) "\r\n") do
    mouse .press 1 3
    mouse .drag 2 3.5
    answer
    mouse .release 2 3.5
    rest
    check "a drag in a CRLF file with a deep indentation"
      (count (← text) "\n     place c 2 " == 1 && count (← text) "ångström ∀" == 1)
    check "and its sketch is solved again" ((← pane).sketch.data?.any (·.freedom == 3))
  -- a sketch that is no block
  let made := "open LeanKernel Sketch.Build

def f (k : Bool) : Sketch := sketch do
  let a ← point \"A\"
  fix a (if k then 1 else 2) 0

#sketch f true
"
  within env made do
    let before ← text
    check "a sketch from a function is shown" ((← pane).sketch.data?.any (·.entities.size == 1))
    command (.cadSketchTool (.draw .point))
    click 0.5 0.5
    check "the row's buttons are dim, but for those that change no text of it"
      ((← bar).all fun (_, b) => !b.able || b.command == .cadSketchTool .select ||
        b.command == .cadSketchPlane || b.command == .cadSketchFinish)
    check "it is not changed, and the view says why" ((← text) == before &&
      (← pane).sketch.note != "")
  out.get

/-- The gestures in a document that Lean elaborates, with the answers of the worker. -/
def gestures (check : Check) : IO Unit :=
  LeanTests.Support.inHeader check "sketch mode, gestures" failures

/-! ## The frame -/

/-- A view that shows the sketch `d`, the state of the app after the worker's answers. -/
def shown (d : Cad.SketchData) : State :=
  let st := (LeanTests.CadView.start (file triangle)).openCadView false |>.1
  let st := st.modifyCad src fun p =>
    { p with sid := 1, solids := #[{ decl := d.decl, sketch := true }], pick := some d.decl,
             listed := some p.version,
             sketch := { p.sketch with data? := some { d with version := p.version } } }
  LeanTests.CadView.settle (st.sketchShown src)

/-- A sketch with an entity in each state. -/
def sample : Cad.SketchData :=
  { decl := `s
    entities := #[{ kind := .point, name := "A", state := .fixed },
      { kind := .point, name := "B", state := .free },
      { kind := .segment, name := "AB", points := #[0, 1], state := .free },
      { kind := .circle, name := "K", points := #[0], state := .conflict }]
    constraints := #[{ text := "radius K 5", entities := #[3], state := .conflict }]
    values := ⟨#[0, 0, 4, 3, 5]⟩, freedom := 1, refusal := "in conflict" }

/-- A square of side 10 with a round hole of radius 3 in its middle, and a construction circle. -/
def holed : Cad.SketchData :=
  let at_ (x : String) : Cad.SketchEntity := { name := x, state := .fixed }
  let edge (a b : Nat) : Cad.SketchEntity :=
    { kind := .segment, points := #[a, b], state := .fixed }
  { decl := `s
    entities := #[at_ "A", at_ "B", at_ "C", at_ "D", at_ "O", edge 0 1, edge 2 1, edge 2 3,
      edge 3 0, { kind := .circle, points := #[4], state := .fixed },
      { kind := .circle, points := #[4], state := .conflict, construction := true }]
    values := ⟨#[0, 0, 10, 0, 10, 10, 0, 10, 5, 5, 3, 4]⟩, exact := true
    outlines := #[#[(5, true), (6, false), (7, true), (8, true)], #[(9, true)]] }

/-- The checks of the fill of a profile and of the dashes of construction. -/
def filled (check : Check) : IO Unit := do
  let s := shown holed
  let ops := PxSketch.ops s (layout s)
  let rules := ops.filterMap fun | .rule x y w h .. => some (x, y, w, h) | _ => none
  let some g := RunCad.geom? (layout s) s.cur.cad | check "sketch mode: a view" false ""
  let place := fun (x y : Float) =>
    let (a, b) := Cad.screenOf {} s.cur.cad.camera g (x, y)
    (Cad.roundInt (a * 100), Cad.roundInt (b * 100))
  let covered := fun (x y : Float) =>
    let (a, b) := place x y
    rules.any fun (x, y, w, h) => x ≤ a && a < x + w && y ≤ b && b < y + h
  check "sketch mode: the region of the profile is filled, and its hole is not"
    (covered 1 1 && covered 9 9 && covered 5 1 && covered 1.5 5 && !covered 5 5 &&
      !covered 5 7.5 && !covered 7.5 5 && !covered (-0.5) 5 && !covered 10.5 5)
    s!"{rules.size} lines"
  let unit := ((place 1 0).1 - (place 0 0).1).toNat.toFloat
  let area := rules.foldl (fun n (_, _, w, h) => n + w.toFloat * h.toFloat) 0 / (unit * unit)
  check "sketch mode: the fill has the area of the region" ((area - 71.726).abs < 1) s!"{area}"
  let strokes := fun (state : Cad.SketchState) => (ops.filterMap fun
    | .seg a b c d color .. => if color == state.color then
        some (((Float.ofInt (c - a)) ^ 2 + (Float.ofInt (d - b)) ^ 2).sqrt) else none
    | _ => none).foldl (· + ·) 0
  let whole := 6.283185 * 4 * unit
  check "sketch mode: construction is drawn in dashes"
    (strokes .conflict > 0.45 * whole && strokes .conflict < 0.75 * whole)
    s!"{strokes .conflict} of {whole}"
  let plain := shown { holed with outlines := #[] }
  check "sketch mode: a sketch without outlines has no fill"
    ((PxSketch.ops plain (layout plain)).all fun | .rule .. => false | _ => true) ""

/-- A circle is drawn round, at the first size and enlarged: the middle of each straight piece and
its ends are nowhere further than 0.15 points from the circle. -/
def roundCurves (check : Check) : IO Unit := do
  let round : Cad.SketchData :=
    { decl := `D, entities := #[{ kind := .point }, { kind := .circle, points := #[0] }],
      values := ⟨#[0, 0, 4]⟩, exact := true }
  for zoom in [1.0, 6.0, 40.0] do
    let s := shown round
    let s := { s with docs := s.docs.modify s.active fun d =>
      let c := d.cad.camera
      -- (enlarged about the right end of the circle)
      { d with cad := { d.cad with camera :=
          { c with half := c.half / zoom, target := if zoom > 1 then ⟨4, 0, 0⟩ else c.target } } } }
    let some g := RunCad.geom? (layout s) s.cur.cad | check "sketch mode: a view" false ""
    let at_ := Cad.screenOf {} s.cur.cad.camera g
    let (cx, cy) := at_ (0, 0)
    let r := (at_ (4, 0)).1 - cx
    let off (x y : Float) : Float := (((x - cx) ^ 2 + (y - cy) ^ 2).sqrt - r).abs
    let pieces := (PxSketch.ops s (layout s)).filterMap fun
      | .seg a b c d color .. => if color == Cad.SketchState.free.color then
          some (Float.ofInt a / 100, Float.ofInt b / 100, Float.ofInt c / 100, Float.ofInt d / 100)
        else none
      | _ => none
    let far := pieces.foldl (init := 0) fun m (a, b, c, d) =>
      max m (max (off a b) (max (off c d) (off ((a + c) / 2) ((b + d) / 2))))
    check s!"sketch mode: a circle {r.round} points in radius is drawn round"
      (pieces.size > 0 && far < 0.15) s!"{pieces.size} pieces, {far} points off"

/-- The frame of a sketch: its colours, its list and its words. -/
def run (check : Check) : IO Unit := do
  filled check
  roundCurves check
  -- a new edge that took the name would be what the pick finds
  let picked := #["  fix p1 0 0", "  (← pad).filletedOn [.edge \"pad.s1.top\" \"pad.s1.s2\"] 1"]
  check "sketch mode: a new edge has no name that a pick of the file has"
    (Cad.fresh (Cad.wordsOf picked) "s" == "s3" && Cad.fresh (Cad.wordsOf picked) "p" == "p2")
    s!"{Cad.wordsOf picked}"
  -- every selection of up to three kinds has room in a ring beside what works on all
  let kinds := Cad.EntityKind.all.toList
  let some_ := kinds.map ([·]) ++ kinds.flatMap (fun a => kinds.map ([a, ·]))
  check "sketch mode: no selection offers more than five constraints"
    (some_.all fun ks =>
      let entities := ks.toArray.map fun k => ({ kind := k, points := #[0, 1] } : Cad.SketchEntity)
      (({ entities } : Cad.SketchData).fitting (Array.range entities.size)).size ≤ 5) ""
  let s := shown sample
  let ops := PxSketch.ops s (layout s)
  let has (state : Cad.SketchState) : Bool := ops.any fun
    | .seg _ _ _ _ c .. => c == state.color
    | .rect _ _ _ _ c .. => c == state.color
    | _ => false
  check "sketch mode: fixed, free and conflicting parts are drawn in their colours"
    (has .fixed && has .free && has .conflict) s!"{ops.size} operations"
  check "sketch mode: the constraints are listed with their state in words"
    (ops.any fun | .text _ _ t .. => t == "radius K 5 (in conflict)" | _ => false) ""
  check "sketch mode: the status says the state in words"
    ((RunCad.statusText s.cur.cad).splitOn "1 constraint in conflict" |>.length |> (· == 2))
    (RunCad.statusText s.cur.cad)
  check "sketch mode: the label says approximate and never proved"
    ((RunCad.labelText s.cur.cad).startsWith "Approximate" &&
      ((RunCad.labelText s.cur.cad).splitOn "proved").length == 1) ""

end LeanTests.SketchMode
