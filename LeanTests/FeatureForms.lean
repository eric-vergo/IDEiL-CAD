/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanTests.FeatureWrite
import Ideil.Engine.FeatureAnswer
import Ideil.UI.App.Cad

/-!
# A form changes what was changed in it and nothing else

Run from `LeanTests/StubUnits.lean` (alone: `IDEIL_TEST_UNITS=LeanTests.FeatureForms.run`). Every
operation of the table writes a feature with its choices. To each call one of the arguments that it
can have is added by hand, with its name and in its place. Then the form of the feature is opened
from the text, by the worker's reading. OK without a change, and OK with one number or one box
changed, must leave the argument in the text as it was written. A call that a form cannot show whole
has no form, or its form refuses.

The second part has cases by hand: a split of some of the bodies of a part, operations on one body,
and an extrusion as far as another feature.
-/

namespace LeanTests.FeatureForms

open Lean Elab
open Ideil.UI Ideil.UI.FormEdit
open Ideil.Core
open Ideil.Core.Cad (Features Make Value)
open LeanTests.FeatureWrite (variants set)
open LeanTests.LoftMode (has)
open CadView.Cad

/-- What stands above the feature that is tried. -/
def before : String := "open LeanKernel Solid

def picks : List EdgePick := [.edge \"base.top\" \"base.left\"]

def some_ : List String := [\"top.inside\"]

def plan : Sketch := open Sketch.Build in sketch do
  let o ← point \"O\"
  fix o 0 0

def foot : Sketch := open Sketch.Build in sketch do
  let o ← point \"O\"
  fix o 0 0

def mouth : Sketch := open Sketch.Build in sketch do
  let o ← point \"O\"
  fix o 0 0

def base : Res Solid := feature do return block (vec 0 0 0) (vec 4 2 1)

def drilled : Res Solid := feature do return cylinder (vec 0 0 0) (vec 4 2 1) 1

def top : Res Bodies := feature do (← base).split (← drilled)

"

/-- `text` from the byte `start` on, read by Lean in the state `first`, without the evaluation of a
`#cad`. -/
private def readFrom (first : Command.State) (start : Nat) (text : String) : IO Command.State := do
  let input := Parser.mkInputContext text "part.lean"
  let pos : Parser.ModuleParserState ← if start == 0 then
      return (← IO.processCommands input (← Parser.parseHeader input).2.1 first).commandState
    else pure { pos := ⟨start⟩ }
  let st := (← IO.processCommands input pos first).commandState
  return { st with infoState.trees := first.infoState.trees ++ st.infoState.trees }

/-- The file `text` after Lean has read it. `known` is `before` when Lean has read it, which is not
read again. -/
def process (known : Command.State) (text : String) : IO Command.State :=
  if text.startsWith before then readFrom known before.utf8ByteSize text
  else throw (IO.userError s!"not a file with the features above: {text}")

/-- `before` after Lean has read it. -/
def known (env : Environment) : IO Command.State :=
  readFrom { Command.mkState env {} (({} : Options).setBool `cad.evaluate false) with
    infoState.enabled := true } 0 before

/-- True when Lean accepts the file. -/
def accepted (st : Command.State) : Bool := !st.messages.hasErrors

/-- The features of the file, as the app gets them from the worker. -/
def featuresOf (st : Command.State) : IO (Except String Features) := do
  match ← Feature.list st.env {} (st.infoState.trees.toArray.map some) with
  | .error e => return .error e
  | .ok j => return (Ideil.Engine.FeatureAnswer.readFeatures 1 j).map Ideil.UI.App.Cad.featuresOf

/-- The text after the change `e`, by the writer of the worker. -/
def written (st : Command.State) (text : String) (e : Ideil.Core.Cad.FeatureEdit) :
    IO (Except String String) := do
  let .ok (e : Write.FeatureEdit) := fromJson? (toJson e) | return .error "no such change"
  let .ok f ← Write.fileOf st.env {} st.infoState.trees.toArray | return .error "not read"
  match ← ((Write.answer e).run f).run with
  | .error why => return .error why
  | .ok a => return .ok (Write.applied text a.edits 0 text.utf8ByteSize)

/-- What a form of the feature `t` makes of `text`: with no change, and with the first number, the
first vector and the first box that it shows changed. `.error` when there is no form. The fields of
the parameter `param` are left alone. -/
def byForm (st : Command.State) (text param : String) :
    IO (Except String (Array (String × Except String String))) := do
  let .ok fs ← featuresOf st | return .error "the features are not read"
  let some f := fs.features.find? (·.name == "t") | return .error "there is no feature t"
  match RunFeatureOps.editForm fs f with
  | .error why => return .error why
  | .ok (spec, values) =>
    let form := Form.start spec "part.lean" values none (some "t") (FormEdit.taken fs)
    let some o := Cad.Ops.find? spec.op | return .error "there is no operation"
    let go (vs : Form.Values) : IO (Except String String) := do
      match FormEdit.edit fs o (some "t") vs with
      | .error why => return .error why
      | .ok e => written st text e
    let own := (o.args.filter (·.param == param)).map (·.field)
    let mut out := #[("no change", ← go form.values)]
    let mut kinds : Array Nat := #[]
    for h : i in [0:spec.fields.size] do
      let d := spec.fields[i]
      if !form.isShown i || own.contains d.id then continue
      let new? : Option (Nat × Form.Value) := match form.values.get? d.id, d.kind with
        | some (.text _), .number .. => some (0, .text "7/8")
        | some (.vector v), _ => some (1, .vector (v.set! 0 "7/8"))
        | some (.flag b), _ => some (2, .flag !b)
        | _, _ => none
      let some (k, new) := new? | continue
      if kinds.contains k then continue
      kinds := kinds.push k
      out := out.push (d.id, ← go (form.values.map fun (id, v) =>
        if id == d.id then (id, new) else (id, v)))
    return .ok out

/-- The parameters that a call of the constant `c` can leave out, each with values for it. -/
def optionals (env : Environment) (c : Name) : Array (String × Array String) := Id.run do
  let some info := env.find? c | return #[]
  let mut out := #[]
  let mut e := info.type
  while true do
    match e.consumeMData with
    | .forallE n t b bi =>
      if bi.isExplicit && (t.isOptParam || t.isAutoParam) then
        let ty := t.cleanupAnnotations
        let values := match ty.getAppFn.constName? with
          | some ``String => #["\"other\""]
          | some ``List => #["[\"top.inside\"]", "some_"]
          | some ``Bool => #["true", "false"]
          | some ``Nat => #["2"]
          | some n => match n.getString! with
            | "Surd" => #["(1 / 2)"]
            | "V3" | "P3" => #["(vec 0 1 0)"]
            | "FaceFrame" => #[".xz"]
            | _ => #[]
          | none => #[".xz"]
        out := out.push (n.toString, values)
      e := b
    | _ => break
  return out

/-- What tells the calls of an operation apart here: the function, the features, whether one or
several bodies are named, and which arguments are written. The numbers do not matter. -/
def shape (m : Make) : String :=
  let args := m.args.map fun a => (a.param, a.dflt, a.text.isEmpty)
  s!"{m.decl} {m.sign} {m.method} {m.input} {m.other} {min m.bodies.size 2} {m.on.isEmpty} {args}"

/-- The definitions of the feature `t` by the operation `o` with its choices, each with its call at
the end of the text. The writer has Lean check each one, which takes nearly all of the time here, so
there is one of each `shape`, and the file is taken apart once. -/
def bodies (known : Command.State) (o : Ideil.Core.Cad.Op) : IO (Array String) := do
  let .ok f ← Write.fileOf known.env {} known.infoState.trees.toArray
    | throw (IO.userError "the features above are not read")
  let mut out := #[]
  let mut made : Array String := #[]
  for vs in variants o do
    for input in ["base", "top"] do
      let named := set vs "input" (.names #[input])
      -- (also with no bodies picked, so that there is room for the argument that names them)
      for vs in [named, set named "bodies" (.names #["top.inside"]),
          set named "only" (.names #[])] do
        let .ok (m : Make) := o.make vs | continue
        if made.contains (shape m) then continue
        made := made.push (shape m)
        let .ok (m : Write.Make) := fromJson? (toJson m) | continue
        let .ok a ← ((Write.insert m "t" "" .none).run f).run | continue
        let text := Write.applied before a.edits 0 before.utf8ByteSize
        -- (a new part is shown at once; the call has to be the last of the text)
        let text := (text.splitOn "\n#cad").headD text
        if !out.contains text then out := out.push text
  return out

/-- The failures of the arguments added by hand, and the numbers of the calls tried and of those
that have a form. -/
def added (known : Command.State) : IO (Array String × Array (String × String)) := do
  let mut bad := #[]
  let mut shown := #[]
  for o in Cad.Ops.table do
    if o.id == "sketch" then continue
    let mut seen : Array String := #[]
    for text in ← bodies known o do
      let st ← process known text
      if !accepted st then continue
      let some info := st.env.find? `t | continue
      let some value := info.value? (allowOpaque := true) | continue
      for c in value.getUsedConstants do
        if ![`LeanKernel, `Sketch].contains c.getRoot then continue
        for (p, values) in optionals known.env c do
          for v in values do
            for piece in [s!" ({p} := {v})", s!" {v}"] do
              -- (each argument once for each function of an operation, and none twice in a call)
              let key := s!"{c} {piece} {has text "top)"}"
              if seen.contains key || has text s!"({p} := " then continue
              let text := text.trimAsciiEnd.toString ++ piece ++ "\n"
              let st ← process known text
              if !accepted st then continue
              seen := seen.push key
              match ← byForm st text p with
              | .error _ => pure ()
              | .ok results =>
                shown := shown.push (c.toString, p)
                let before' := bad.size
                for (what, new) in results do
                  let .ok new := new | continue
                  if !has new piece.trimAscii.toString then
                    bad := bad.push s!"{o.id}, {what}: {piece} is lost: {text.drop before.length} \
                      became {new.drop before.length}"
                LeanTests.Support.tried s!"{key} stays as it was written" (bad.size == before')
  return (bad, shown)

/-- The failures of the operations on a solid when they are written for one body or for two, inside
`on` and `onEach`, and the operations tried so. OK has to leave the names of the bodies. -/
def inBodies (known : Command.State) : IO (Array String × Array String) := do
  let mut bad := #[]
  let mut tried := #[]
  for o in Cad.Ops.table do
    if o.id == "sketch" || !(o.shape matches .changes) then continue
    for text in ← bodies known o do
      let own := (text.drop before.length).toString
      if (own.splitOn "(← base).").length != 2 then continue
      for (f, names) in [("on", "\"top.inside\""),
          ("onEach", "[\"top.inside\", \"top.outside\"]")] do
        let own := (own.replace "Res Solid" "Res Bodies").replace "(← base)."
          s!"(← top).{f} {names} fun s => s."
        let text := before ++ own.trimAsciiEnd.toString ++ "\n"
        let st ← process known text
        if !accepted st then continue
        -- a step that is switched off inside: OK would switch it on
        let off := text.replace "fun s => s." "fun s => suppressed (.ok s) <| s."
        let st' ← process known off
        if !accepted st' then bad := bad.push s!"Lean does not accept {off.drop before.length}"
        else if let .ok fs ← featuresOf st' then
          if let some t := fs.features.find? (·.name == "t") then
            if (RunFeatureOps.editForm fs t).toOption.isSome then
              bad := bad.push s!"a form for {off.drop before.length}"
        if !tried.contains s!"{o.id} {f}" then tried := tried.push s!"{o.id} {f}"
        let .ok results ← byForm st text "" | continue
        let before' := bad.size
        for (what, new) in results do
          let .ok new := new | continue
          if !has new names || what == "no change" && new != text then
            bad := bad.push s!"{o.id}, {what}: {own} became {new.drop before.length}"
        LeanTests.Support.tried s!"{o.id}: {own.trimAscii} keeps its bodies" (bad.size == before')
  return (bad, tried)

/-- Features written by hand. Each has what its form shows for a field, or a part of the sentence
that says why it has no form. -/
def cases : List (String × Except String (String × String)) :=
  let only (l : List String) := Except.ok ("only", s!"{l}")
  let on (l : List String) := Except.ok ("bodies", s!"{l}")
  [("(← top).split (← drilled) (only := [\"top.inside\"])", only ["top.inside"]),
    ("(← top).split (← drilled) [\"top.inside\"]", only ["top.inside"]),
    ("(← top).split (only := [\"top.inside\", \"top.outside\"]) (← drilled)",
      only ["top.inside", "top.outside"]),
    ("(← top).split (Cutter.plane (vec 0 0 0) (vec 0 0 1)) (only := [\"top.inside\"])",
      only ["top.inside"]),
    ("(← top).split (← plan.extrudeCutter) (only := [\"top.inside\"])", only ["top.inside"]),
    ("(← top).split (← Sketch.Plane.cutter .xz (offset := 1 / 2)) (only := [\"top.inside\"])",
      only ["top.inside"]),
    ("(← top).splitEach (← plan.revolveCutters .x) (only := [\"top.inside\"])",
      only ["top.inside"]),
    ("(← top).split (← drilled) (only := some_)", .error "bodies are given by code"),
    ("(← top).mirrored .yz (only := [\"top.inside\"])", only ["top.inside"]),
    ("(← top).mirrored .yz [\"top.inside\"] false", only ["top.inside"]),
    ("(← top).on \"top.inside\" fun s => s.filletedOn picks 1", on ["top.inside"]),
    ("(← top).onEach [\"top.inside\", \"top.outside\"] fun s => s.filletedOn picks 1",
      on ["top.inside", "top.outside"]),
    ("(← top).on \"top.inside\" fun s => s.chamferedOn picks (.two 1 1)", on ["top.inside"]),
    ("(← top).on \"top.inside\" fun s => s.shelledOn [.face \"base.top\"] 1", on ["top.inside"]),
    ("(← top).on \"top.inside\" fun s => s.draftedOn [.face \"base.left\"] (vec 0 0 1) 0 \
      (.ofDegrees 3)", on ["top.inside"]),
    ("(← top).setback [\"top\"] (1 / 10) (only := [\"top.inside\"])", only ["top.inside"]),
    ("(← top).setback [\"top\"] (1 / 10) [\"top.inside\"]", only ["top.inside"]),
    ("(← top).setback some_ (1 / 10)", .error "features are given by code"),
    ("(← base).setback [\"base\"] (1 / 10)", .ok ("which", "made")),
    ("(← base).setbackOn [.face \"base.top\"] 1", .ok ("which", "picked")),
    ("(← base).setbackOn [.face \"base.top\"] 1 (madeBy := [\"base\"])",
      .ok ("makers", s!"{["base"]}")),
    ("(← top).on \"top.inside\" fun s => s.setback [\"top\"] 1", .error "only about top.inside"),
    ("(← top).on \"top.inside\" fun s => feature (s.filletedOn picks 1) (name := \"front\")",
      .error "typed by hand"),
    ("(← top).on \"top.inside\" fun s => (s.filletedOn picks 1)",
      .error "typed by hand"),
    ("(← top).on \"top.inside\" fun s => do s.filletedOn picks 1",
      .error "typed by hand"),
    ("(← top).on \"top.inside\" fun s => return (← s.filletedOn picks 1)",
      .error "typed by hand"),
    ("(← top).on \"top.inside\" fun s => /- why -/ s.filletedOn picks 1",
      .error "typed by hand"),
    ("(← top).on \"top.inside\" fun s => suppressed (.ok s) <| s.filletedOn picks 1",
      .error "typed by hand"),
    ("(← top).on \"top.inside\" fun s => s |>.filletedOn picks 1",
      .error "typed by hand"),
    ("(← top).onEach (l := [\"top.inside\"]) (change := fun s => s.filletedOn picks 1)",
      .error "typed by hand"),
    ("(← top).on \"top.inside\" fun (s : Solid) => s.filletedOn picks 1", .error "typed by hand"),
    (s!"(← top).on \"top.inside\" fun s =>\n{"".pushn ' ' 60}s.filletedOn picks 1",
      on ["top.inside"]),
    ("return (← base) \\ (← feature (.ok (ball (vec 0 0 0) 1)) (name := \"front\"))",
      .error "more than one operation"),
    ("return (← base) \\ (← suppressed drilled <| .ok (ball (vec 0 0 0) 1))",
      .error "switched off"),
    ("(← top).onEach [\"top.inside\", \"top.outside\"] fun s => s.setback [\"top\"] 1",
      .error "only about top.inside, top.outside"),
    ("(← top).on \"top.inside\" fun s => s.setbackOn [.face \"base.top\"] 1 [\"top\"]",
      on ["top.inside"]),
    ("(← top).onEach some_ fun s => s.filletedOn picks 1", .error "bodies are given by code"),
    ("(← top).cutBy (ball (vec 9 9 9) 1) (only := some_)", .error "bodies are given by code"),
    ("(← top).on \"top.inside\" fun s => do (← s.filletedOn picks 1).filletedOn picks 1",
      .error "typed by hand"),
    ("return (← base) \\ (← plan.extrudeThrough (← base).extent)", .ok ("extent", "through")),
    ("return (← base) \\ (← plan.extrudeThrough (← drilled).extent)",
      .error "it goes as far as drilled")]

/-- The value of a field in words. -/
def valueText : Form.Value → String
  | .picks ps => s!"{(ps.map (·.label)).toList}"
  | .text t => t
  | .choice c => c
  | _ => ""

/-- The failures of the features written by hand. -/
def byHand (known : Command.State) : IO (Array String) := do
  let mut bad := #[]
  for (code, want) in cases do
    let several := has code "(← top)" || has code ".split"
    let kind := if several then "Bodies" else "Solid"
    let text := s!"{before}def t : Res {kind} := feature do {code}\n"
    let st ← process known text
    if !accepted st then
      bad := bad.push s!"Lean does not accept {code}: \
        {← st.messages.toList.mapM (·.toString)}"
      continue
    let .ok fs ← featuresOf st | bad := bad.push s!"not read: {code}"; continue
    let some f := fs.features.find? (·.name == "t") | bad := bad.push s!"no t: {code}"; continue
    match RunFeatureOps.editForm fs f, want with
    | .error why, .error part =>
      unless has why part do bad := bad.push s!"{code} has no form, but: {why}"
    | .error why, .ok _ => bad := bad.push s!"{code} has no form: {why}"
    | .ok _, .error _ => bad := bad.push s!"{code} has a form"
    | .ok (_, values), .ok (id, shown) =>
      let now := ((values.get? id).map valueText).getD ""
      if now != shown then bad := bad.push s!"{code}: the form shows {id} as {now}"
      let .ok results ← byForm st text "" | bad := bad.push s!"{code}: no form"; continue
      -- OK without a change writes nothing, and with one every other argument stays
      match (results[0]?.map (·.2)).getD (.error "nothing was tried") with
      | .ok new => if new != text then bad := bad.push s!"{code} became {new}"
      | .error why => bad := bad.push s!"{code}: OK is refused: {why}"
      for (what, new) in results do
        let .ok new := new | continue
        for word in ["(only := ", "[\"top.inside\"", "some_", "\"top.outside\"]", " false",
            "on \"top.inside\" fun s => s.", ").extent"] do
          if has code word && !has new word then
            bad := bad.push s!"{code}, {what}: {word} is lost: {new.drop before.length}"
  for (code, _) in cases do LeanTests.Support.tried code (!bad.any (has · code))
  return bad

/-- The failures of the forms: arguments added by hand, operations inside `on` and `onEach`, and
features written by hand. -/
def failures (env : Environment) : IO (Array String) := do
  let known ← known env
  let (bad, shown) ← added known
  let (lost, tried) ← inBodies known
  let bad := bad ++ lost ++ (← byHand known)
  -- (that the search has met what it is for)
  let missed := [("LeanKernel.Bodies.split", "only"), ("LeanKernel.Bodies.splitEach", "only"),
    ("LeanKernel.Bodies.mirrored", "only"), ("LeanKernel.Bodies.mirrored", "keep")].filter
      (!shown.contains ·)
  let bad := bad ++ (missed.map fun (c, p) => s!"no form was tried with {p} of {c}").toArray
  let missed := (["round", "chamfer", "shell", "draft", "setback"].flatMap fun o =>
    [s!"{o} on", s!"{o} onEach"]).filter (!tried.contains ·)
  let bad := bad ++ (missed.map (s!"not tried: {·}")).toArray
  return if shown.size < 40 then bad.push s!"only {shown.size} calls have a form" else bad

/-- What a form leaves of a feature that was changed by hand. -/
def run (check : LeanTests.Support.Check) : IO Unit :=
  LeanTests.Support.inHeader check "feature forms" failures

end LeanTests.FeatureForms
