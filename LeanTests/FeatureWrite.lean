/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanTests.LoftMode
import SketchView

/-!
# The features of a part as a user changes them: the text, and the undo

Run from `LeanTests/StubUnits.lean` (alone: `IDEIL_TEST_UNITS=LeanTests.FeatureWrite.run`). The
first part runs while this module is elaborated. It opens a document with its CAD view in the
reducer, asks for changes of the features with the operations of the table
(`Ideil.Core.Cad.Ops.table`), and gives the view the answers of the worker's handler
(`Ideil.Engine.WriteAnswer`). What it checks is the text of the document: after each change, after
each undo, and after a long random sequence of changes that is undone to its start. The second part
is about the table and the checks of edits, in compiled code.
-/

namespace LeanTests.FeatureWrite

open Lean
open Ideil Ideil.Core Ideil.Core.Cad Ideil.UI
open LeanTests.Support (Check)
open LeanTests.LoftMode (T World pane text src has elaborate answerTo)

/-- The document. -/
def part : String := "/-! ∀ part -/

open LeanKernel Solid

/-- The base. -/
def base : Res Solid := .ok (block (vec 0 0 0) (vec 40 20 10)) -- « the base »

-- the hole
def drilled : Res Solid := do return (← base) \\ cylinder (vec 10 10 (-1)) (vec 10 10 11) (5 / 2)

#cad drilled
"

/-- What a form gives for the operation `id`: its defaults with the values `vs`. -/
def make (id : String) (vs : Array (String × Value) := #[]) : IO Make := do
  let some op := Ops.find? id | throw (IO.userError s!"no operation {id}")
  let rest := vs.filter fun (k, _) => !op.defaults.any (·.1 == k)
  let vs := op.defaults.map (fun (k, v) => (vs.find? (·.1 == k)).getD (k, v)) ++ rest
  match op.make vs with
  | .ok m => return m
  | .error e => throw (IO.userError s!"{id}: {e}")

/-- The commands of `text` after the header `env`; `#cad` evaluates nothing, as in the CAD
worker. -/
def read (env : Environment) (text : String) : IO Elab.Command.State := do
  let st := Elab.Command.mkState env {} (({} : Options).setBool `cad.evaluate false)
  let input := Parser.mkInputContext text.crlfToLf "part.lean"
  return (← Elab.IO.processCommands input {} { st with infoState.enabled := true }).commandState

/-- The number of errors in the document `text`. -/
def errors (env : Environment) (text : String) : IO Nat := do
  return ((← read env text).messages.toList.filter (·.severity == .error)).length

/-- Asks for the change `e`. -/
def ask (e : FeatureEdit) (use : UI.Cad.EditUse := .write) : T Unit :=
  modify fun w => { w with st := (w.st.writeFeature src e use).1 }

/-- The view takes the text, and the worker answers for the change that waits. The window is not
laid out and the shapes are not asked for: this code is interpreted. -/
def rest : T Unit := do
  let take : T Unit := modify fun w =>
    { w with st := { w.st with nowMs := w.st.nowMs + 1000 }.refreshCadViews }
  take
  if let some (a@(.edit ..)) := (← pane).next? then
    let p ← pane
    let st ← read (← get).env p.text
    let doc : Ideil.Kernel.ElabResult :=
      { headerEnv := (← get).env
        commands := st.infoState.trees.toArray.map fun t =>
          { line := 0, env := st.env, tree? := some t } }
    modify fun w => { w with doc := (doc, p.text), version := p.version }
    let m ← answerTo a
    modify fun w => { w with st := (update w.st (.app m)).1 }
  take

/-- One undo or redo in the document's tab. -/
def step (c : UI.Command) : T Unit :=
  modify fun w =>
    let s := (update (w.st.switchTab 0).1 (.app (.command c))).1
    { w with st := (s.switchTab 1).1 }

/-- `t` in a new world, in the CAD view of the document `text`. -/
def inView (env : Environment) (text : String) (t : T Unit) : IO Unit := do
  let go : T Unit := do rest; t
  discard <| go.run
    { st := ((LeanTests.CadView.start text).openCadView false).1, env
      doc := (← elaborate env "", ""), draws := false, scenes := ← IO.mkRef none }

/-- The failures of the changes. -/
def failures (env : Environment) : IO (Array String) := do
  let out ← IO.mkRef #[]
  let check (name : String) (ok : Bool) : T Unit := do
    unless ok do out.modify (·.push s!"{name}: {(← get).st.message}\n{← text}")
  let block := make "block" #[("result", .chosen "join"), ("input", .names #["drilled"])]
  inView env part do
    -- one change is one undo step, and one redo
    ask (.insert (← block) "" "" .one)
    check "nothing is written before the worker answers" ((← text) == part)
    rest
    let made ← text
    check "a new feature at the end" (has made "def block1 : Res Solid := " &&
      has made "#cad block1" && made != part)
    check "the end is told" ((← pane).written?.any fun w => w.result matches .ok _)
    step .undo
    check "one undo takes the feature back" ((← text) == part)
    step .redo
    check "one redo makes it again" ((← text) == made)
    step .undo
    rest
    -- a refusal changes nothing and is said
    ask (.delete "base" false)
    rest
    check "a feature in use stays" ((← text) == part && has (← get).st.message "used by drilled")
    -- a preview writes nothing
    ask (.rename "base" "plate") .keep
    rest
    check "a preview leaves the document" ((← text) == part)
    check "a preview has the text" (((← get).st.tentative? src).any fun t =>
      has t "def plate" && !has t "base :")
    -- typed after the question: nothing is written into the other text
    ask (.rename "base" "plate")
    modify fun w =>
      let active := w.st.active
      let (s, _) := { w.st with active := 0 }.editRanges #[⟨⟨0, 0⟩, ⟨0, 0⟩, "-- é\n"⟩] none
      { w with st := { s with active } }
    rest
    check "a change is not made in another text" ((← text) == "-- é\n" ++ part &&
      (← get).st.message == RunCad.changeDroppedText)
    ask (.rename "base" "plate")
    rest
    check "and is made when it is asked again" (has (← text) "(← plate)")
    step .undo
    check "with one undo" ((← text) == "-- é\n" ++ part)
  -- the answer to an older question comes after an edit
  inView env part do
    ask (.rename "base" "plate")
    let p ← pane
    let n := 77
    modify fun w =>
      let active := w.st.active
      let s := w.st.modifyCad src fun p => { p with asking := some n }
      let (s, _) := { s with active := 0 }.editRanges #[⟨⟨0, 0⟩, ⟨0, 0⟩, " "⟩] none
      { w with st := { s with active } }
    let late : FeatureEdits := { version := p.version, select := "", title := "late", note := ""
                                 edits := #[⟨⟨5, 4⟩, ⟨5, 8⟩, "base", "plate"⟩] }
    modify fun w => { w with st := (w.st.featureEdits src p.sid n p.writings late).1 }
    check "a late answer is not written" ((← text) == " " ++ part)
  -- CRLF, and no line break at the end
  let crlf := ((part.trimAsciiEnd.toString).replace "\n" "\r\n")
  inView env crlf do
    let before ← text
    let cut ← make "block" #[("result", .chosen "cut"), ("input", .names #["base"])]
    ask (.insert cut "" "base" .none)
    rest
    let made ← text
    check "a new feature in a CRLF file" (has made "def block1" && !has made "\r\r")
    ask (.delete "block1" false)
    rest
    check "deleted again, the text is the one before" ((← text) == before)
  -- every operation of the table writes text that Lean accepts
  for op in Ops.table do
    inView env part do
      let picks := #[("input", Value.names #["base"]), ("other", .names #["drilled"]),
        ("plane", .text ".xz")]
      ask (.insert (← make op.id picks) "" "" .none)
      rest
      let t ← text
      check s!"{op.id}: the defaults of the form are written" (t != part &&
        (← errors env t) == 0)
  -- a sketch on a face, its plane changed, its new name everywhere
  inView env part do
    let plane (t offset turn : String) := make "sketch"
      #[("plane", .text t), ("offset", .text offset), ("turn", .chosen turn)]
    ask (.insert (← plane ".face base (.face \"base.top\")" "0" "0") "plan" "base" .none)
    rest
    let on ← text
    check "a sketch on a face stands below the part" (has on
      "def plan : Sketch := open Sketch.Build in sketch (plane := .face base (.face \"base.top\")) do"
      && (← errors env on) == 0)
    let m ← answerTo (.features (← pane).version)
    modify fun w => { w with st := (update w.st (.app m)).1 }
    let p ← pane
    let faces : Array Form.Picked := Option.getD (dflt := #[]) do
      let fs ← p.parts.of? p.version
      let f ← fs.features.find? fun (f : Feature) => f.name == "plan"
      let (_, vs) ← (RunFeatureOps.editForm fs f).toOption
      return Form.Values.picks vs "plane"
    check "its form has the face" (faces.map (·.names) == #[#[#["base.top"]]] &&
      faces.map (·.decl) == #["base"])
    ask (.change "plan" (← plane ".xz" "3" "1"))
    rest
    let moved ← text
    check "its plane is changed, and nothing else" (has moved
      "sketch (plane := .turned (.offset .xz 3) 1) do" && (← errors env moved) == 0)
    ask (.rename "plan" "outline")
    rest
    check "it is renamed" (has (← text) "def outline : Sketch" && !has (← text) "def plan ")
    for _ in [0:3] do step .undo
    check "three undos" ((← text) == part)
  -- random changes, then the undo steps back to the start
  for seed in [1, 2, 3] do
    inView env part do
      let gen ← IO.mkRef (mkStdGen (seed * 104729))
      let pick (k : Nat) : T Nat := do
        let (x, g) := randNat (← gen.get) 0 (k - 1)
        gen.set g
        return x
      let mut texts := #[part]
      for n in [0:9] do
        let names := ((← text).splitOn "def ").drop 1 |>.map (fun t => (t.splitOn " ").headD "")
        let any : T String := return (names[← pick names.length]?).getD ""
        let id := (Ops.table[← pick 5]?).map (·.id) |>.getD "block"
        let result := (#["join", "cut", "common"][← pick 3]?).getD "join"
        let on ← any
        let m ← make id #[("result", .chosen result), ("input", .names #[on])]
        let e ← match ← pick 4 with
          | 0 | 1 => pure (FeatureEdit.insert m "" on .all)
          | 2 => pure (.rename on s!"r{n}")
          | _ => pure (.delete on true)
        ask e
        rest
        let t ← text
        if t != texts.back! then
          check s!"seed {seed}: {repr e} gives a text that Lean accepts" ((← errors env t) == 0)
          texts := texts.push t
      check s!"seed {seed}: changes were made" (texts.size ≥ 4)
      for t in texts.reverse.toList.drop 1 do
        step .undo
        check s!"seed {seed}: one undo is one change" ((← text) == t)
      check s!"seed {seed}: the start, byte for byte" ((← text) == part)
      step .undo
      check s!"seed {seed}: nothing more to undo" ((← text) == part)
  out.get

run_cmd do
  let bad ← failures (← getEnv)
  unless bad.isEmpty do throwError String.intercalate "\n" bad.toList

/-! ## The table and the checks of edits in compiled code -/

/-- The table of the operations, and what an answer of the worker must hold to. -/
def run (check : Check) : IO Unit := do
  let ids := (Ops.table.map (·.id)).toList
  check "features: each operation has a name of its own" (ids.eraseDups.length == ids.length) ""
  for op in Ops.table do
    let fields := op.fields.map (·.id)
    check s!"features: {op.id}: each argument has a field"
      (op.args.all fun a => fields.contains a.field) ""
    check s!"features: {op.id}: the choice that shows a field is a field"
      (op.fields.all fun f => f.when?.all fun (o, _) => fields.contains o) ""
  let lines := #["def é := 1", "x"]
  let bad (what : String) (es : Array SourceEdit) : IO Unit :=
    check s!"features: edits are refused: {what}" (editsRefusal? lines es).isSome ""
  check "features: edits that fit" (editsRefusal? lines #[⟨⟨0, 4⟩, ⟨0, 5⟩, "é", "b"⟩]).isNone ""
  bad "another text stands there" #[⟨⟨0, 4⟩, ⟨0, 5⟩, "e", "b"⟩]
  bad "outside the text" #[⟨⟨2, 0⟩, ⟨2, 0⟩, "", "b"⟩]
  bad "outside a line" #[⟨⟨1, 1⟩, ⟨1, 9⟩, "", "b"⟩]
  bad "backwards" #[⟨⟨0, 5⟩, ⟨0, 4⟩, "", "b"⟩]
  bad "one over another" #[⟨⟨0, 0⟩, ⟨0, 3⟩, "def", "a"⟩, ⟨⟨0, 2⟩, ⟨0, 3⟩, "f", "b"⟩]
  bad "two insertions at one place" #[⟨⟨1, 1⟩, ⟨1, 1⟩, "", "a"⟩, ⟨⟨1, 1⟩, ⟨1, 1⟩, "", "b"⟩]
  check "features: the text after the edits"
    (applyEdits lines #[⟨⟨0, 4⟩, ⟨0, 5⟩, "é", "b\nc"⟩, ⟨⟨1, 0⟩, ⟨1, 1⟩, "x", ""⟩] ==
      "def b\nc := 1\n") ""

end LeanTests.FeatureWrite
