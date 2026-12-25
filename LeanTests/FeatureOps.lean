/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.RunFeatureOps
import LeanTests.CadTree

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
      unless states.contains (name, want) do
        out.modify (·.push s!"the row of {name} does not say {want}: {states}")
    for name in ["shallow", "drilled", "crossed"] do
      unless states.any (fun (n, w) => n == name && !w.isEmpty && !has w "nothing") do
        out.modify (·.push s!"the row of {name} says that it does nothing: {states}")
  out.get

/-- The failures of the gestures. -/
def failures (env : Environment) : IO (Array String) := do
  let out ← IO.mkRef #[]
  let check (name : String) (ok : Bool) : T Unit := do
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

run_cmd do
  let bad := (← failures (← getEnv)) ++ (← idleFailures (← getEnv))
  unless bad.isEmpty do throwError String.intercalate "\n" bad.toList

/-- The checks of keys, menus and first values. -/
def run (check : Check) : IO Unit := do
  let ops := Core.Cad.Ops.table.map fun o => Command.cadOperation o.id
  check "feature ops: every operation of the table is in the palette and in the Part menu"
    (ops.all fun c => Command.all.contains c &&
      (MenuTree.items true "Part").any fun i => i.action == .command c) ""
  check "feature ops: the terminal has no Part menu"
    (!(MenuTree.topItems false).any (·.title == "Part")) ""
  check "feature ops: an OK that waits for the check is not kept waiting"
    (Cad.Trial.okWaitMs ≤ 3000) ""
  check "feature ops: what a number field takes is said in plain words"
    (has ((Form.numberProblem? ".5").getD "") "0.5" &&
      Form.isLeanWords "Function expected at\n  65\nbut this term has type\n  ?m.30" &&
      !Form.isLeanWords "leancad does not know this radius") ""
  check "feature ops: the keys of a closed row are not those of a text"
    (KeyMap.lookupRow (.key .delete {}) == some .cadFeatureDelete &&
      KeyMap.lookup .editor (.key .delete {}) != some .cadFeatureDelete &&
      (KeyMap.guiBindingFor .cadFeatureDelete).isNone) ""

end LeanTests.FeatureOps
