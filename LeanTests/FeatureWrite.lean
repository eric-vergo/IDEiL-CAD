/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanTests.LoftMode
import SketchView

/-!
# The features of a part as a user changes them: the text, and the undo

Run from `LeanTests/StubUnits.lean` (alone:
`IDEIL_TEST_UNITS=LeanTests.FeatureWrite.changes,LeanTests.FeatureWrite.run`). The first part,
`changes`, elaborates the text of files (`LeanTests.Support.inHeader`). It opens a document with its
CAD view in the reducer, asks for changes of the features with the operations of the table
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

/-- `vs` with the value `v` of the field `id`. -/
def set (vs : Array (String × Value)) (id : String) (v : Value) : Array (String × Value) :=
  (vs.filter (·.1 != id)).push (id, v)

/-- The form of `o` as a user fills it in: its defaults, with something picked where it has none. -/
def filled (o : Op) : Array (String × Value) := o.fields.filterMap fun f =>
  (f.default?.orElse fun _ => match f.kind with
    | .feature _ => some (.names #[if f.id == "input" then "base" else "drilled"])
    | .body _ => some (.names #["top.inside", "top.outside"])
    | .edges => some (.text "[.edge \"base.top\" \"base.left\"]")
    | .faces | .face => some (.text "[.face \"base.top\"]")
    | .plane => some (.text ".xz")
    | .sketch => some (.text "plan")
    | .sketches => some (.names #["foot", "mouth"])
    | .makers => some (.names #["top"])
    | .texts | .copies => some (.text "3, 2-2")
    | _ => none).map (f.id, ·)

/-- The form of `o` with every choice, with the boxes ticked and not, with a face as a plane, and
without each field that can stay empty. A field that a choice hides keeps its first value. What the
form refuses to go together is left out. -/
def variants (o : Op) : Array (Array (String × Value)) := Id.run do
  let mut out := #[filled o]
  let (choices, rest) := o.fields.partition fun f => f.kind matches .choice _
  for f in choices ++ rest do
    -- each form with each of the values in the field, where it is shown
    let each (values : Array Value) := out.flatMap fun vs =>
      if f.shown vs then values.map (set vs f.id) else #[vs]
    let too (texts : Array String) := out ++ (out.filter f.shown).flatMap fun vs =>
      texts.map fun t => set vs f.id (.text t)
    match f.kind with
    | .choice os => out := each (os.map (.chosen ·.id))
    | .check => out := each #[.flag true, .flag false]
    | .plane => out := too #["← (← slab).faceFrame (.face \"slab.top\")"]
    | .axis | .direction | .frame =>
      let edge := "(← slab).edge" ++ (if f.kind == .frame then "Frame" else "Axis") ++
        " (.edge \"slab.top\" \"slab.left\")"
      let face := if f.kind == .axis then "faceAxis" else "faceFrame"
      out := too #[s!"← {edge}", s!"← (← slab).{face} (.face \"slab.top\")"]
    | _ => if f.check == .optional then
        if let some vs := out[0]? then out := out.push (vs.filter (·.1 != f.id))
  let bound := o.fields.filterMap fun f => match f.check with
    | .only _ _ _ why => some why
    | _ => none
  return out.filter fun vs => !(o.refusals vs).any fun (_, why) => bound.any (has why ·)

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
    LeanTests.Support.tried name ok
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
  -- every operation of the table whose functions are there writes text that Lean accepts; those
  -- with a sketch or on bodies are in the fixture tests/fixtures/cad/FeatureWrite.lean
  let known := Ops.table.filter fun op =>
    (op.decl.isEmpty || (#[op.decl] ++ op.others.map (·.decl)).all (env.contains ·.toName)) &&
      !op.fields.any (·.kind matches .sketch | .sketches) && !has op.decl "Kernel.Bodies."
  LeanTests.Support.tried "the operations on solids are there" (known.size ≥ 9)
  if known.size < 9 then out.modify (·.push "the operations on solids are not there")
  for op in known do
    inView env part do
      -- (the part is one solid, so it has no bodies to pick)
      let bodies := (op.fields.filter (·.kind matches .body _)).map (·.id)
      let typed := (filled op).filterMap fun (k, v) => if bodies.contains k then none else
        some (k, if k == "from" then .chosen "typed" else v)
      ask (.insert (← make op.id typed) "" "" .none)
      rest
      let t ← text
      let bad ← errors env t
      let several := has (← get).st.message "base is one solid, and this works on several"
      check s!"{op.id}: the defaults of the form are written, or the feature is of the wrong kind"
        (if several then t == part else t != part && bad == 0)
  -- a sketch on a face, its plane changed, its new name everywhere
  inView env part do
    let plane (t offset turn : String) := make "sketch"
      #[("plane", .text t), ("offset", .text offset), ("turn", .chosen turn)]
    ask (.insert (← plane ".face base (.face \"base.top\")" "0" "0") "plan" "base" .none)
    rest
    let on ← text
    check "a sketch on a face stands below the part" (has on
      ("def plan : Sketch := open Sketch.Build in " ++
        "sketch (plane := .face base (.face \"base.top\")) do")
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

/-- The changes of the features and their undo, with the answers of the worker. -/
def changes (check : Check) : IO Unit :=
  LeanTests.Support.inHeader check "feature write, changes" failures

/-! ## The table and the checks of edits in compiled code -/

/-- The table of the operations, and what an answer of the worker must hold to. -/
def run (check : Check) : IO Unit := do
  let ids := (Ops.table.map (·.id)).toList
  check "features: a word of the sketches is no name for a feature"
    ((UI.Form.nameProblem? #[] "angle").isSome && (UI.Form.nameProblem? #[] "corner").isNone) ""
  check "features: each operation has a name of its own" (ids.eraseDups.length == ids.length) ""
  for op in Ops.table do
    let fields := op.fields.map (·.id)
    check s!"features: {op.id}: each argument has a field"
      (op.args.all fun a => fields.contains a.field) ""
    check s!"features: {op.id}: the choice that shows a field is a field"
      (op.fields.all fun f => #[f.when?, f.also?].all (·.all fun (o, _) => fields.contains o)) ""
  -- what the forms write is read back as it was
  let number (t : String) : Bool := (plainNumber? t).isSome
  let texts (m : Make) : Array (String × String) :=
    m.args.map fun a => (a.param, if a.dflt then "" else a.text)
  for op in Ops.table do
    for vs in variants op do
      let m ← make op.id vs
      match op.read (texts m) number m.decl with
      | .error e => check s!"features: {op.id} is read back" false s!"{e}: {texts m}"
      | .ok (ws, terms) =>
        -- (what the call alone does not say is as it was)
        let rest := vs.filter fun (id, _) => id == "result" || !ws.any (·.1 == id) &&
          ["input", "other", "sketch", "bodies"].contains id
        let again := op.make (ws.filter (·.1 != "result") ++ rest)
        check s!"features: {op.id} is read back" (terms.isEmpty &&
          (again.toOption.map fun k => (k.decl, texts k)) == some (m.decl, texts m))
          s!"{m.decl} {texts m}: {repr ws}"
  -- what stands in the text is not taken for a word of the form that is spelled the same
  let argument (t : String) : String := (inBrackets? t).getD t.trimAscii.toString
  for op in Ops.table do
    let mut others : Array String := #[]
    for vs in variants op do
      let m ← make op.id vs
      for a in m.args do
        for word in ["X", "Y", "Z", "XY", "XZ", "YZ", "new", "join", "all", "whole", "one", "even",
            "true", "false", "vec", "skips", "a.b", "X + Y", "(X) + (Y)", "f X", "(f X).axis",
            "[\" 3\"]", "[\"3\", \"2-2\"]",
            "N.X"] do
          -- (a face is one pick, and the form has it as a list with one member)
          if a.param == "face" && word.startsWith "[" then continue
          -- (also inside a call that several fields give)
          let own := [".y", ".xy", ".xz", "10"].filter fun t =>
            (a.text.splitOn " ").contains t
          for text in word :: own.map (a.text.replace · (asArgument word)) do
            let before := (texts m).map fun (p, t) => (p, if p == a.param then text else t)
            let .ok (ws, terms) := op.read before number m.decl | continue
            let rest := vs.filter fun (id, _) => !ws.any (·.1 == id) &&
              ["input", "other", "sketch", "result", "bodies"].contains id
            -- (a form shows a term in a field for terms, or in the field of the table)
            let fields := op.fields.map fun f =>
              if terms.contains f.id then { f with kind := .term, check := .given } else f
            let shown := { op with fields }
            for o in [op, shown] do
              let .ok again := o.make (ws ++ rest) | continue
              let after := (again.args.find? (·.param == a.param)).map (·.text)
              unless after.map argument == some (argument text) do
                others := others.push s!"{a.param}: {text}: {after}, {repr ws}"
    check s!"features: {op.id}: what stands in the text stays what it is" others.isEmpty
      ("\n".intercalate (others.toList.take 5))
  let counted := (Ops.find? "pattern").bind fun op => do
    let number (t : String) : Bool := (plainNumber? t).isSome
    let (vs, _) ← (op.read #[("tool", "tool"), ("axis", "Z"), ("count", "6")] number
      "LeanKernel.Solid.cutAround").toOption
    (op.make (set vs "count" (.text "8") ++ #[("input", .names #["base"])])).toOption
  check "features: another count leaves an axis of the document as it is"
    (counted.map (fun m => (texts m).filter (!·.2.isEmpty)) ==
      some #[("tool", "tool"), ("axis", "Z"), ("count", "8")]) (repr counted).pretty
  let written (id : String) (vs : Array (String × Value)) (param : String) : IO String := do
    let some op := Ops.find? id | throw (IO.userError id)
    let m ← make id (vs.foldl (fun out (k, v) => set out k v) (filled op))
    return ((m.args.find? (·.param == param)).map (·.text)).getD "none"
  let reads (id : String) (args : Array (String × String)) : String :=
    match Ops.find? id with
    | none => "no operation"
    | some op => match op.read args number with
      | .ok (vs, terms) => s!"{(vs.find? (·.1 == "how")).map (repr ·.2)} {terms}"
      | .error e => e
  for (id, vs, param, want) in [
      ("chamfer", #[("how", .chosen "two"), ("e", .text "W / 2")], "b", ".two 1 (W / 2)"),
      ("chamfer", #[("how", .chosen "angle")], "b", ".angled 1 (.ofDegrees 45)"),
      ("draft", #[("a", .text "-5")], "a", ".ofDegrees (-5)"),
      ("split", #[("by", .chosen "point")], "tool", "Cutter.plane (vec 0 0 0) (vec 0 0 1)"),
      ("split", #[("by", .chosen "plane"), ("offset", .text "3"), ("swap", .flag true)], "tool",
        "(← Sketch.Plane.cutter .xy (offset := 3) (swap := true))"),
      ("split", #[], "tool", "(← plan.revolveCutter .y)"),
      ("split", #[("plane", .chosen "down"), ("axis", .text ".line \"s1\"")], "tool",
        "(← plan.revolveCutter (.line \"s1\") (plane := .turned .xz 2))"),
      ("split", #[("plane", .chosen "six"), ("swap", .flag true)], "tools",
        "(← plan.revolveCutters .y (swap := true))"),
      ("split", #[("by", .chosen "sketch"), ("stand", .chosen "right")], "tool",
        "(← plan.extrudeCutter (plane := .turned .xz 3))"),
      ("keep", #[("only", .names #["a.inside"])], "l", "[\"a.inside\"]"),
      ("split", #[("by", .chosen "sketch"), ("swap", .flag true)], "tool",
        "(← plan.extrudeCutter (swap := true))"),
      ("setback", #[], "features", "[\"top\"]"),
      ("setback", #[("t", .text "-1/4")], "t", "-1/4"),
      ("setback", #[("which", .chosen "both")], "madeBy", "[\"top\"]"),
      ("setback", #[("which", .chosen "both")], "faces", "[.face \"base.top\"]"),
      ("setback", #[("which", .chosen "picked")], "madeBy", ""),
      ("extrude", #[], "lo", "0"),
      ("extrude", #[("extent", .chosen "even"), ("d", .text "W")], "lo", "-W / 2"),
      ("extrude", #[("extent", .chosen "both"), ("back", .text "a + 1")], "lo", "-(a + 1)"),
      ("extrude", #[("extent", .chosen "through"), ("result", .chosen "cut")], "reach",
        "(← base).extent"),
      ("revolve", #[], "degrees", ""),
      ("revolve", #[("turn", .chosen "angle")], "degrees", "90"),
      ("hole", #[], "h", ".through 2"),
      ("hole", #[("goes", .chosen "blind"), ("head", .chosen "bore")], "h",
        ".blind 2 5 (head := .counterbore 4 1)"),
      ("hole", #[("head", .chosen "sink"), ("d", .text "W / 2")], "h",
        ".through (W / 2) (head := .countersink 4 90)"),
      ("hole", #[("at", .chosen "typed"), ("places", .text "5 5, 15 -5")], "places",
        "[(5, 5), (15, -5)]"),
      ("hole", #[("at", .chosen "typed")], "face", ".face \"base.top\""),
      ("pattern", #[("without", .text " 3 ,2-2,")], "without", "[\"3\", \"2-2\"]"),
      ("pattern", #[("layout", .chosen "round"), ("axis", .text "X")], "axis", ".x"),
      ("pattern", #[("layout", .chosen "round"), ("axis", .text "(X)")], "axis", "X"),
      ("pattern", #[("without", .text "(skips)")], "without", "skips"),
      ("pattern", #[("dir", .text "Z")], "dir", "vec 0 0 1"),
      ("pattern", #[("dir", .text "← (← base).faceFrame (.face \"base.top\")")], "dir",
        "(← (← base).faceFrame (.face \"base.top\")).k"),
      ("pattern", #[("dir", .text "← (← base).edgeAxis (.edge \"base.top\" \"base.left\")")], "dir",
        "(← (← base).edgeAxis (.edge \"base.top\" \"base.left\")).dir"),
      ("pattern", #[("layout", .chosen "round"), ("by", .chosen "typed"),
        ("axisAt", .triple "1" "W" "0")], "axis", "⟨(vec 1 W 0), (vec 0 0 1)⟩"),
      ("pattern", #[("what", .chosen "bodies"), ("only", .names #["a.\"b"])], "only",
        "[\"a.\\\"b\"]"),
      ("mirror", #[], "plane", ".yz"),
      ("mirror",
        #[("plane", .text "XY"), ("where", .chosen "off"), ("offset", .text "-3")], "plane",
        ".offset .xy (-3)"),
      ("mirror", #[("plane", .text "← (← base).faceFrame (.face \"base.top\")"),
        ("where", .chosen "off")], "plane",
        ".offset (← (← base).faceFrame (.face \"base.top\")) 10"),
      ("mirror", #[("keeps", .chosen "image")], "keep", "false"),
      ("thread", #[("way", .chosen "into")], "plane", ".over .xy"),
      ("gear", #[("stands", .chosen "mesh"), ("beside", .text "17")], "beside", "17"),
      ("gear", #[], "beside", ""),
      ("pipe", #[], "bend", "8"),
      ("loft", #[], "l", "[foot, mouth]"),
      ("loft", #[("matching", .chosen "starting")], "matching", ".starting [0, 0]"),
      ("loft", #[("above", .chosen "lean")], "above", ".leaning 15")] do
    let got ← written id vs param
    check s!"features: {id} writes {param}" (got == want) s!"{got}"
  let edges := ("edges", "[.edge \"a.b\" \"a.c\"]")
  let two := reads "chamfer" #[edges, ("b", ".two 1 1"), ("first", "[.face \"a.b\"]")]
  check "features: even sizes with a first face are two sizes" (has two "two") two
  let own := reads "chamfer" #[edges, ("b", "slant")]
  check "features: a value of its own has no form" (has own "has no form: size") own
  let refused (id : String) (vs : Array (String × Value)) (field : String) : IO Unit := do
    let some op := Ops.find? id | throw (IO.userError id)
    check s!"features: {id}: a value of {field} is refused"
      ((op.refusals (vs.foldl (fun out (k, v) => set out k v) (filled op))).any (·.1 == field)) ""
  refused "extrude" #[("extent", .chosen "through"), ("result", .chosen "new")] "extent"
  refused "extrude" #[("d", .text "0")] "d"
  refused "hole" #[("at", .chosen "typed"), ("places", .text "5 5, 15")] "places"
  refused "hole" #[("d", .text "-2")] "d"
  refused "setback" #[("t", .text "0")] "t"
  refused "setback" #[("makers", .names #[])] "makers"
  for (n, want) in [("0.1", "Gap: 0.2."), ("1/3", "Gap: 2/3."), ("-1", ""),
      ("w / 2", "Gap: twice this."), ("", "")] do
    let got := UI.Form.twiceText "Gap" n
    check s!"features: twice {n} in words" (got == want) got
  for (field, v) in [("count", Value.text "2.5"), ("count", .text "0"), ("count", .text "201"),
      ("tool", .names #["base"])] do
    refused "pattern" #[(field, v)] field
  let grid (n : String) :=
    #[("layout", Value.chosen "grid"), ("count2", .text "20"), ("count", .text n)]
  refused "pattern" (grid "11") "count"
  refused "mirror" #[("what", .chosen "bodies")] "keeps"
  refused "pattern" #[("layout", .chosen "round"),
    ("axis", .text "← (← base).faceFrame (.face \"base.top\")")] "axis"
  if let some op := Ops.find? "pattern" then
    check "features: two hundred copies are taken, and a hidden second count is not counted"
      ((op.refusals ((grid "10").foldl (fun out (k, v) => set out k v) (filled op))).isEmpty &&
        (op.refusals (set (set (filled op) "count" (.text "200")) "count2" (.text "9"))).isEmpty) ""
  -- which function is called
  for (id, vs, decl) in [("mirror", #[], "Solid.mirrored"),
      ("setback", #[], "Solid.setback"),
      ("setback", #[("which", Value.chosen "picked")], "Solid.setbackOn"),
      ("setback", #[("which", Value.chosen "both")], "Solid.setbackOn"),
      ("mirror", #[("keeps", Value.chosen "apart")], "Solid.mirroredApart"),
      ("mirror", #[("what", .chosen "bodies"), ("keeps", .chosen "image")], "Bodies.mirrored"),
      ("pattern", #[], "Solid.cutAlong"),
      ("pattern", #[("layout", .chosen "six")], "Solid.cutSixWays"),
      ("pattern", #[("what", .chosen "hole"), ("layout", .chosen "six")], "Solid.repeatedSixWays"),
      ("pattern", #[("what", .chosen "hole")], "Solid.repeatedAlong"),
      ("pattern", #[("what", .chosen "join"), ("layout", .chosen "angle")], "Solid.joinAround"),
      ("pattern", #[("what", .chosen "bodies"), ("layout", .chosen "grid")],
        "Bodies.copiedAlong"),
      ("pipe", #[("from", .chosen "typed")], "Approx.pipe"),
      ("loft", #[("from", .chosen "typed")], "Loft.body")] do
    let some op := Ops.find? id | throw (IO.userError id)
    let m ← make id (vs.foldl (fun out (k, v) => set out k v) (filled op))
    check s!"features: {id} calls {decl}" (m.decl == "LeanKernel." ++ decl) m.decl
  check "features: the form of a loft has each kind that has a command"
    (UI.Cad.LoftKind.all.all fun k =>
    match k.id.splitOn "." with
    | [field, c] => (Ops.find? "loft").any (·.fields.any fun f => f.id == field &&
        match f.kind with | .choice os => os.any (·.id == c) | _ => false)
    | _ => false) ""
  let some round := Ops.find? "round" | throw (IO.userError "round")
  check "features: a round without an edge is refused"
    ((round.refusals (set (filled round) "edges" (.text "[]"))).any (·.1 == "edges")) ""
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
