/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanTests.FeatureForms

/-!
# An argument written by hand outlives a change of the operation

Run from `LeanTests/StubUnits.lean` (alone: `IDEIL_TEST_UNITS=LeanTests.KeepArguments.run`). The
unit elaborates the text of files (`LeanTests.Support.inHeader`). A choice of a form can call
another function, or give the new part another place, and the call is written anew. An argument that
the form does not show, such as `(name := "spare")`, is the user's: it stands in the new text, or
the change is refused with its name. `CadView.Cad.Write.keptArgs_spec` is the statement about the
arguments of the new call; here the forms are used from the text to the text.

First the cases that a user meets. Then every operation with a choice between functions, with each
argument that its functions can have and its form does not show.
-/

namespace LeanTests.KeepArguments

open Lean Elab
open Ideil.UI
open Ideil.Core
open Ideil.Core.Cad (Value Make)
open LeanTests.FeatureForms
open LeanTests.FeatureWrite (variants set)
open LeanTests.LoftMode (has)
open CadView.Cad

/-- The text after each choice of the form of the feature `t`, by the field and the id of the
choice, or why the writer refuses it. It is the choice `only?`, or without it one for each other
function and each other place of the new part. `more` is what is picked with it. Empty without a
form. -/
def chosen (st : Command.State) (text : String) (only? : Option (String × String) := none)
    (more : Form.Values := #[]) :
    IO (Array (String × Except String String)) := do
  let .ok fs ← featuresOf st | throw (IO.userError "the features are not read")
  let some f := fs.features.find? (·.name == "t") | throw (IO.userError "there is no feature t")
  let .ok (spec, values) := RunFeatureOps.editForm fs f | return #[]
  let values := (Form.start spec "part.lean" values none (some "t") (FormEdit.taken fs)).values
  let values := values.filter (fun (id, _) => !more.any (·.1 == id)) ++ more
  let some o := Cad.Ops.find? spec.op | throw (IO.userError "there is no operation")
  -- what is called, and where the new part goes
  let way (vs : Form.Values) : Option String := do
    let .change _ m ← (FormEdit.edit fs o (some "t") vs).toOption | none
    return s!"{m.decl} {m.sign == "+" || !m.bodies.isEmpty}"
  let mut out := #[]
  let mut seen := #[(way values).getD ""]
  for d in o.fields do
    let .choice os := d.kind | continue
    for c in os do
      if only?.any (· != (d.id, c.id)) then continue
      let vs := values.map fun (id, v) => if id == d.id then (id, .choice c.id) else (id, v)
      let .ok e := FormEdit.edit fs o (some "t") vs | continue
      let some w := way vs | continue
      if only?.isNone && seen.contains w then continue
      seen := seen.push w
      out := out.push (s!"{d.id} {c.id}", ← written st text e)
  return out

/-- Features written by hand, a choice of their forms, and what is in the text then, or
that the choice is refused with its name. -/
def cases : List (String × (String × String) × Except String String) :=
  let spare := "(name := \"spare\")"
  let plane := "(plane := .offset .xy 3)"
  let extruded := s!"return (← base) \\ (← plan.extrude 0 5 {plane})"
  [(s!"(← base).mirrored .xz {spare}", ("keeps", "apart"), .ok spare),
    (s!"(← base).mirroredApart .xz {spare}", ("keeps", "joined"), .ok spare),
    (s!"(← base).mirroredApart .xz {spare}", ("keeps", "image"), .ok spare),
    ("(← base).mirrored .xz true \"spare\"", ("keeps", "apart"), .ok spare),
    (extruded, ("extent", "through"), .ok plane),
    (extruded, ("result", "body"), .ok plane),
    -- (the sketch as an argument)
    (s!"return (← base) \\ (← Sketch.extrude plan 0 5 {plane})", ("extent", "through"), .ok plane),
    (s!"return (← base) \\ (← plan.extrudeThrough (← base).extent {plane})", ("extent", "one"),
      .ok plane),
    (s!"(← base).withBody (← Gear.spur 2 20 10 {spare})", ("result", "join"), .ok spare),
    (s!"(← base).withBody (← Gear.spur 2 20 10 {spare})", ("result", "new"), .ok spare),
    (s!"(← base).split (← plan.revolveCutter .y) {spare}", ("plane", "six"), .ok spare),
    (s!"(← base).splitEach (← plan.revolveCutters .y) {spare}", ("plane", "drawn"), .ok spare),
    (s!"(← base).repeatedAlong [\"base\"] (vec 1 0 0) 10 4 {spare}", ("layout", "round"),
      .ok spare),
    -- (the call inside that of `on`, which ends with it)
    ("(← top).on \"top.inside\" fun s => s.filletedOn [.edge \"base.top\" \"base.left\"] (1 / 9)",
      ("sets", "tip"), .ok "fun s => s.easedOn"),
    -- (the functions for a part of several bodies)
    (s!"(← top).drilledBy plan (.through 1) {spare}", ("at", "typed"), .ok spare),
    (s!"(← top).mirrored .xz (keep := false) {spare}", ("where", "off"), .ok spare),
    ("(← base).repeatedSixWays [\"base\"] (centre := vec 0 1 0)", ("layout", "round"),
      .error "has the argument centre := vec 0 1 0")]

/-- Features with an argument that their form has only for another choice. They have no form, so no
choice can take it away. -/
def closed : List String :=
  ["plan.pipe 1 (bend := 2) (plane := .xz)", "plan.smoothExtrude 0 5 (plane := .xz)",
    "plan.smoothRevolve (plane := .xz)"]

/-- What is picked for a hole at typed places. -/
def picked : Form.Values := #[("face", .text "(.face \"base.top\")")]

/-- The failures of the cases by hand. -/
def byHand (known : Command.State) : IO (Array String) := do
  let mut bad := #[]
  for (code, choice, want) in cases do
    let several := ["Apart", ".split", "withBody", "(← top)"].any (has code ·)
    let kind := if several then "Bodies" else "Solid"
    let text := s!"{before}def t : Res {kind} := feature do {code}\n"
    let st ← process known text
    unless accepted st do
      bad := bad.push s!"Lean does not accept {code}: {← st.messages.toList.mapM (·.toString)}"
      continue
    let #[(_, new)] ← chosen st text (some choice) picked
      | bad := bad.push s!"no change of {code}"
        continue
    match want, new with
    | .ok piece, .ok new =>
      unless has new piece && new != text do
        bad := bad.push s!"{piece} is lost: {code} became {new.drop before.length}"
    | .error why, .error said => unless has said why do bad := bad.push s!"{code}: {said}"
    | .ok _, .error said => bad := bad.push s!"{code} is refused: {said}"
    | .error _, .ok new => bad := bad.push s!"{code} became {new.drop before.length}"
  for code in closed do
    let text := s!"{before}def t : Res Loft.Built := {code}\n"
    let st ← process known text
    unless accepted st do bad := bad.push s!"Lean does not accept {code}"; continue
    unless (← chosen st text).isEmpty do bad := bad.push s!"there is a form for {code}"
  for (code, (field, choice), _) in cases do
    LeanTests.Support.tried s!"{code}, {field} {choice}" (!bad.any (has · code))
  for code in closed do LeanTests.Support.tried s!"{code} has no form" (!bad.any (has · code))
  return bad

/-- The failures of every operation with a choice between functions, and the parameters tried, each
after its function. -/
def everywhere (known : Command.State) : IO (Array String × Array String) := do
  let mut bad := #[]
  let mut tried := #[]
  let .ok f ← Write.fileOf known.env {} known.infoState.trees.toArray
    | throw (IO.userError "the features above are not read")
  for o in Cad.Ops.table do
    if o.others.isEmpty then continue
    let mut seen : Array String := #[]
    for vs in variants o do
      let vs := set (set vs "input" (.names #["base"])) "only" (.names #[])
      let .ok (m : Make) := o.make vs | continue
      if seen.contains m.decl then continue
      let .ok (m : Write.Make) := fromJson? (toJson m) | continue
      let .ok a ← ((Write.insert m "t" "" .none).run f).run | continue
      seen := seen.push m.decl
      let text := Write.applied before a.edits 0 before.utf8ByteSize
      let text := ((text.splitOn "\n#cad").headD text).trimAsciiEnd.toString
      for (p, values) in optionals known.env m.decl.toName do
        if o.args.any (·.param == p) then continue
        let some v := values[0]? | continue
        let piece := s!"({p} := {v})"
        -- (a new part stands in brackets behind its sign)
        let text := if text.endsWith ")" && !m.sign.isEmpty then
            s!"{text.dropEnd 1} {piece})\n" else s!"{text} {piece}\n"
        let st ← process known text
        unless accepted st do continue
        for (what, new) in ← chosen st text do
          tried := tried.push s!"{m.decl} {p}"
          let before' := bad.size
          match new with
          | .ok new => unless has new piece do
              bad := bad.push s!"{o.id}, {what}: {piece} is lost: {new.drop before.length}"
          | .error _ => pure ()
          LeanTests.Support.tried s!"{o.id}, {what}: {p} of {m.decl}" (bad.size == before')
  return (bad, tried)

/-- The failures of the cases by hand and of every operation. -/
def failures (env : Environment) : IO (Array String) := do
  let known ← known env
  let hand ← byHand known
  let (bad, tried) ← everywhere known
  -- (that the search has met what it is for)
  let missed := ["LeanKernel.Solid.mirrored name", "LeanKernel.Solid.split name",
    "LeanKernel.Solid.repeatedSixWays centre"].filter (!tried.contains ·)
  return hand ++ bad ++ (missed.map (s!"not tried: {·}")).toArray

/-- An argument that the user wrote stays when a form writes the call anew. -/
def run (check : LeanTests.Support.Check) : IO Unit :=
  LeanTests.Support.inHeader check "kept arguments" failures

end LeanTests.KeepArguments
