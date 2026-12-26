/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Core.CadFeature
import Ideil.Core.CadPickTerm
import Ideil.UI.Form.Basic

/-!
# What answers a refusal

leancad says why an operation is refused, and in some cases what would do: the largest radius that
fits, or that a draft has to come before a round. A pick that finds nothing on a sketched part comes
with what may have changed in the sketch. This module reads these sentences, says them in
the words of the form, and makes the values that a button at the foot of the form puts in
(`Form.Fix`).

A size that leancad gives as fitting is taken as it is when it is written in digits. One with a root
in it is rounded down. Where the sentence has a bound that does not work itself, the button has a
smaller number. The preview tries what the button puts in, as any other value.

## Main definitions

* `Ideil.UI.FormFix.about`: the words for a refusal, and its answer.

## References

* `docs/design/form.md`: the form.
-/

namespace Ideil.UI.FormFix

open Ideil.Core.Cad (Features Feature)
open Form (Fix Values)

/-- A term of a sum as leancad writes it: `7/2`, `√2` or `3/2·√5`. -/
private def term? (t : String) : Option Float := do
  let root? (t : String) : Option Float :=
    if !t.startsWith "√" then none else ((t.drop 1).toString.toNat?).map fun n => n.toFloat.sqrt
  let ratio? (t : String) : Option Float := match t.splitOn "/" with
    | [a] => a.toNat?.map Nat.toFloat
    | [a, b] => do
      let (x, y) := (← a.toNat?, ← b.toNat?)
      if y == 0 then none else some (x.toFloat / y.toFloat)
    | _ => none
  match t.splitOn "·" with
  | [a] => root? a <|> ratio? a
  | [a, b] => return (← ratio? a) * (← root? b)
  | _ => none

/-- The value of a number as leancad writes it in a sentence, near enough for a person. `none` for a
root of a root. -/
def value? (t : String) : Option Float := do
  let mut sum : Float := 0
  let mut sign : Float := 1
  for w in t.trimAscii.toString.splitOn " " do
    if w == "+" then sign := 1
    else if w == "-" then sign := -1
    else
      let (s, w) := if w.startsWith "-" then (-sign, (w.drop 1).toString) else (sign, w)
      sum := sum + s * (← term? w)
  return sum

/-- `x` above 0 rounded down to three digits, written with a point. -/
def rounded (x : Float) : String := Id.run do
  if !(x > 1e-6 && x < 1e9) then return ""
  let mut places := 0
  let mut top := x
  while places < 9 && top < 100 do
    top := top * 10
    places := places + 1
  return Form.writeNumber (mkRat (top + 1e-9).floor.toUInt64.toNat (10 ^ places)) true

/-- True when `t` is a number that a field can show as it stands. -/
private def isPlain (t : String) : Bool := (Form.number? t).isSome

/-- The text after the last `lead` in `why`, up to `stop`. -/
private def after? (why lead stop : String) : Option String := do
  let parts := why.splitOn lead
  if parts.length < 2 then none
  let rest ← parts.getLast?
  let t := if stop.isEmpty then rest else (rest.splitOn stop).headD ""
  let t := (if t.endsWith "." then (t.dropEnd 1).toString else t).trimAscii.toString
  if t.isEmpty then none else some t

/-- `t` for a person: a number with a root gets its value. -/
private def said (t : String) : String :=
  if isPlain t then t else match value? t with
    | some x => s!"about {rounded x}"
    | none => t

/-- The number for a field that the size `t` gives, which fits itself. -/
private def fitting? (t : String) : Option String :=
  if isPlain t then some t else (value? t).map (rounded ·) |>.filter (!·.isEmpty)

/-- A number below the bound `t`: nine tenths of it. -/
private def under? (t : String) : Option String :=
  (value? t).map (fun x => rounded (0.9 * x)) |>.filter (!·.isEmpty)

/-- The largest size that the sentence `why` gives for the operation `op` with the values `vs`: the
sentence with numbers for a person, and the values that would fit. -/
def size? (op : String) (vs : Values) (why : String) : Option (String × Fix) := do
  let one (id t new : String) : String × Fix :=
    (why.replace t (said t), { label := s!"Use {new}", values := #[(id, .text new)] })
  match op with
  | "round" =>
    if let some t := (after? why "; a radius of " " fits") then
      return one (if vs.choice "sets" == "tip" then "far" else "r") t (← fitting? t)
    let t ← after? why "the radius has to be smaller than " ";"
    return one "r" t (← under? t)
  | "chamfer" =>
    if let some t := after? why "; a size of " " fits" then
      return one "d" t (← fitting? t)
    let t ← after? why "; the sizes " " fit"
    let [a, b] := t.splitOn " and " | none
    let (x, y) := (← fitting? a, ← fitting? b)
    if vs.choice "how" != "two" then none
    return ((why.replace a (said a)).replace b (said b),
      { label := s!"Use {x} and {y}", values := #[("d", .text x), ("e", .text y)] })
  | "shell" =>
    let t ← after? why "it has to be thinner than " ";"
    return one "t" t (← under? t)
  | "setback" =>
    let t ← after? why "; " " fits"
    let x ← (Form.number? t).map (Form.writeNumber · true) <|> fitting? t
    return (why.replace s!"; {t} fits" s!"; {x} fits",
      { label := s!"Use {x}", values := #[("t", .text x)] })
  | _ => none

/-- The row that has to come after the operation, when `why` says that a face picked runs on
smoothly into the face of a round: the features of `fs` with their places. The name of the face
that is not picked says which one it is; a face of a round has the sides beside its edge in its
name. -/
def behind? (fs : Features) (why : String) : Option (Nat × Feature) := do
  let rest ← after? why " runs on smoothly into " ", which is not picked"
  let name := ((rest.splitOn " ").findRev? fun w => (w.splitOn ".").length > 1).getD ""
  if (name.splitOn "&").length < 2 then none
  let maker := Core.Cad.featureOfName name
  if maker.isEmpty then none
  let i ← fs.features.findIdx? fun f => f.name == maker || maker.startsWith (f.name ++ ".")
  return (i, ← fs.features[i]?)

/-- What has changed in a sketch, when `why` says that there is no face of a name that a feature of
`fs` made from that sketch gave: the faces over a sketch with several outlines have the name of
their outline, `plate.b1.top`, and those of a hole say so, `plate.b1.hole.k1.k2` or, over one
outline, `plate.hole.k2` (`Sketch.solidOf`). -/
def redrawn? (fs : Features) (why : String) : Option String := do
  let gone ← (why.splitOn "; there is no face ")[1]?
  (gone.splitOn " or ").findSome? fun name => do
    let (maker, _) := Core.Cad.nameParts name
    let made := fun (f : Feature) => do
      let sketch ← f.uses.findSome? fun i => fs.features[i]?.filter (·.kind matches .sketch)
      if f.name == maker then
        return s!"The outlines or the lines of {sketch.name} have changed. Pick again"
      guard (maker.startsWith (f.name ++ "."))
      let outline := (maker.drop (f.name.length + 1)).toString
      guard (!(outline.splitOn ".").any fun part => part.all Char.isDigit)
      if outline == "hole" then
        return s!"The holes of {sketch.name} have changed. Pick again"
      if let [around, hole] := outline.splitOn ".hole." then
        return s!"The hole {hole} in the outline {around} of {sketch.name} is gone, is not in \
          that outline any more, or one of the two begins with another line. Pick again"
      return s!"The outline {outline} of {sketch.name} is gone, is a hole now, or begins with \
        another line. Pick again"
    fs.features.findSome? made

/-- `why` without the feature that it names at its end, `(in round1)`, and that name. -/
private def origin (why : String) : String × String :=
  match why.splitOn " (in " with
  | [a, b] => if b.endsWith ")" then (a, (b.dropEnd 1).toString) else (why, "")
  | _ => (why, "")

/-- The words of the form `f` for an edge that runs straight out from the tip of a cone, which `why`
refuses a round or a chamfer, and the change to a radius that grows from the tip where the form has
that choice. -/
private def alongCone? (f : Form) (why : String) : Option (String × Option Fix) := do
  guard ((why.splitOn "runs straight down a cone is not done").length > 1)
  let lead := "an edge runs straight out from the tip of a cone, and no ball of one size \
    rolls along it"
  let grows := "Radius grows from the tip"
  match f.spec.op, f.fromTip? with
  | "round", some true =>
    some (s!"{lead}. Its radius can grow from the tip: choose {grows} under Radii",
      some { label := "Let the radius grow", values :=
        #[("sets", .choice "tip"), ("far", .text (f.values.text "r"))] })
  | "round", some false =>
    some (s!"{lead}. Make a round of its own for the edges from one tip: with them alone, the form \
      has the choice {grows}", none)
  | "round", none => some (lead, none)
  | _, some _ =>
    some (s!"{lead}. A chamfer cannot be made there; Round has the choice {grows}", none)
  | _, none => some (lead, none)

/-- The words for the refusal `why` of the form `f` in a document with the features `fs`, and what
answers it. `why` begins with the name of leancad's function, which the title of the form stands
for. -/
def about (fs : Features) (f : Form) (why : String) : String × Option Fix := Id.run do
  let own := ["filletedOn: ", "filletedOnEach: ", "easedOn: ", "chamferedOn: ", "shelledOn: ",
    "draftedOn: ", "setbackOn: ", "setback: "]
  let why := match own.find? fun (s : String) => why.startsWith s with
    | some s => (why.drop s.length).toString
    | none => why
  -- (what another feature is refused for is not answered by a value of this form)
  let (own, at_) := origin why
  if !at_.isEmpty && f.target? != some at_ && fs.features.any (·.name == at_) then
    return (Core.Cad.plainNames why, none)
  let why := own
  if let some told := alongCone? f why then return told
  if let some (words, x) := size? f.spec.op f.values why then
    return (Core.Cad.plainNames words, some x)
  let some (i, row) := behind? fs why
    | let more := ((redrawn? fs why).map (". " ++ ·)).getD ""
      return (Core.Cad.plainNames why ++ more, none)
  let what := if f.spec.op == "setback" then "set-back" else f.spec.title.toLower
  let face := match f.spec.op with
    | "shell" => "an open face"
    | _ => "a face you picked"
  let lead := s!"{face} runs on smoothly into {row.name}. A {(what.splitOn " ").headD what} has to \
    stand before {row.name} in the part, or take its face too"
  -- a new feature can go in front of that row, on what the row itself is made from
  match f.target?, row.uses with
  | none, #[j] =>
    let some input := fs.features[j]? | return (lead, none)
    if i ≤ j then return (lead, none)
    return (lead, some { label := s!"Put it before {row.name}", values := #[
      ("input", .picks #[Form.named .feature input.name]), ("after", .text input.decl.toString)] })
  | _, _ => return (lead, none)

end Ideil.UI.FormFix
