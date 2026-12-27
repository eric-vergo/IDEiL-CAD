/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import LeanKernel
import CadView.Scene.Basic
import CadView.Cad.ClosedForm
import CadView.Cad.Exactness
import CadView.Cad.NumberForm

/-!
# leancad's report of a solid, with its labels

What the `#cad` command computes for a solid and how it says it. The computation
(`CadView.Cad.measureSolid`) is pure and runs in a task of its own: leancad's report of the
boundary, and the comparison of its volume with the bounds that leancad computes for the recipe
(`CadView.Cad.compareWithBounds`); a report whose volume or area contradicts them is never shown.
The words follow `docs/proved/VOCABULARY.md`: a value is "exact, not proved" or "approximate",
never proved (the label "proved" belongs to a theorem that IDEiL's re-check accepted). The decimal
beside a closed form is rounded. Tight bounds on the volume have a label of their own
(`CadView.Cad.boundsLabel`). The bounds are never called proved: compiled code
computes them, and no theorem covers that calculation.

## Main definitions

* `CadView.Cad.Outcome`, `CadView.Cad.measureSolid`: what leancad gives for a solid.
* `CadView.Cad.compareWithBounds`: the reported volume against the bounds that leancad computes
  for the recipe.
* `CadView.Cad.labelWords`, `CadView.Cad.reportText`: the words of a label and of a report.
* `CadView.Cad.Bounds`, `CadView.Cad.boundsLabel`: the bounds on the volume and their label.
* `CadView.Cad.contradictionText`, `CadView.Cad.boundsWarning?`: the words of the comparison.

## Tags

CAD, volume, area, bounds, label
-/

namespace CadView.Cad

open LeanKernel

/-- The number of decimal places that `#cad` shows. -/
def places : Nat := 6

/-- A value of a report with its enclosure (`LeanKernel.Val.enclose`) and the texts that `#cad`
shows of it, all computed once, where the value is computed (`Enclosed.of`): the comparison with
the bounds reads the enclosure, and a message only reads the texts, so that nothing is computed
from the value when a message is written. -/
structure Enclosed where
  /-- The value. -/
  val : Val
  /-- Its enclosure, `val.enclose`. -/
  iv : Iv
  /-- The value as a decimal with `places` places, as `LeanKernel.Val.decimal?` gives it: from
  the enclosure when it determines the places, else by `Val.decimal?` itself; `none` when
  neither determines them. -/
  decimal : Option String
  /-- The closed form of the value, `CadView.Cad.closedForm val`. -/
  form : String
  deriving Inhabited

/-- The value `v` with its enclosure, its decimal to `places` places and its closed form. -/
def Enclosed.of (v : Val) : Enclosed :=
  let iv := v.enclose
  ⟨v, iv, (iv.decimal? places).orElse fun _ => v.decimal? places, closedForm v⟩

/-- The sign of `v.val` where it is decided, as `LeanKernel.Val.sign?` gives it: from the
enclosure when it excludes zero, else by `Val.sign?` itself. -/
def Enclosed.sign? (v : Enclosed) : Option Int :=
  match v.iv.signOf with
  | some s => some s
  | none => v.val.sign?

/-- The sign of `v.val - q` where it is decided: from the enclosure of `v.val` when it lies wholly
on one side of `q`, else by `LeanKernel.Val.sign?` of the exact difference. -/
def Enclosed.signAgainst (v : Enclosed) (q : Rat) : Option Int :=
  if q < v.iv.lo then some 1
  else if v.iv.hi < q then some (-1)
  else (v.val - Val.ofSurd (Surd.ofRat q)).sign?

/-- leancad's report of a boundary, with the enclosures of its volume and its area. -/
structure Measured where
  /-- The report. -/
  report : Report
  /-- Its volume, `report.volume`, with its enclosure. -/
  volume : Enclosed
  /-- Its area, `report.area`, with its enclosure. -/
  area : Option Enclosed

/-- The report `r` with the enclosures of its volume and its area. -/
def Measured.of (r : Report) : Measured :=
  ⟨r, .of r.volume, r.area.map .of⟩

/-- A measure of a solid that leancad reports. -/
inductive Quantity where
  /-- The volume. -/
  | volume
  /-- The area of the boundary. -/
  | area
  deriving BEq, Inhabited

/-- What leancad reported for a solid that contradicts what leancad computes for its recipe. None of
the report's values is shown for it: they come from the same boundary. Each value is held with the
texts that the error shows of it (`Enclosed`), computed with the report. -/
inductive Contradiction where
  /-- leancad measured the negative value `value` for the quantity `what`, which is wrong for every
  recipe; `bounds` are the bounds on the volume that leancad computes for the recipe, rounded
  outward (`outward`), where it computes any. -/
  | negative (what : Quantity) (value : Enclosed) (bounds : Option (Rat × Rat))
  /-- The reported volume `volume` is not negative and lies outside the bounds that leancad computes
  for the recipe, and outside `lo` and `hi`, those bounds rounded outward (`outsideRounded`). -/
  | outside (volume : Enclosed) (lo hi : Rat)
  deriving Inhabited

/-- How the reported volume of a solid stands against the bounds that leancad computes for its
recipe, when nothing contradicts them. None of these says that a value is proved or checked. The
bounds held are leancad's, rounded outward (`outward`). -/
inductive BoundsCheck where
  /-- The reported volume lies within the bounds that `lo` and `hi` round. -/
  | within (lo hi : Rat)
  /-- The comparison did not decide whether the reported volume lies within the bounds that `lo` and
  `hi` round. -/
  | undecided (lo hi : Rat)
  /-- leancad computes no bounds for the recipe (`LeanKernel.Solid.volumeBetween` gives none:
  leancad has no box that holds the whole recipe, `LeanKernel.Solid.extent`, or the one it has
  holds no point, its lower corner above its upper one, which only a box given by hand makes), so
  the volume was not compared with any. -/
  | noBounds
  /-- No comparison was made (`noComparison`): the command holds the volume against the bounds of
  `LeanKernel.Solid.volumeWithin`, which are closer, and compares it so only where there are none.
  -/
  | notCompared
  deriving Inhabited

/-- The depth that stands for no comparison (`compareWithBounds`). No comparison has it, since it is
above `maxBoundsDepth`. -/
def noComparison : Nat := 255

/-- The bounds `lo` and `hi` rounded outward to multiples of `2⁻ⁿ`: `lo` down and `hi` up, so that
the rounded ones hold whatever `lo` and `hi` hold. A bound that is such a multiple stays as it is.
leancad's own bounds on a part that lies aslant are fractions of tens of thousands of bits, more
than a report can hold (`CadView.Cad.Measure.comparable?`) and far more than a message shows. -/
def outward (n : Nat) (lo hi : Rat) : Rat × Rat :=
  let unit : Rat := ((2 ^ n : Nat) : Rat)
  (((lo * unit).floor : Rat) / unit, ((hi * unit).ceil : Rat) / unit)

/-- The contradiction of the volume `v`, which was shown to lie below `lo` or above `hi`, with these
bounds rounded outward (`outward`) to the first of 64, 128, 256, 512 and 1024 binary places at
which `v` is shown to lie outside them still; with `lo` and `hi` as they are when it is at none. So
the bounds that the message names contradict the volume whenever leancad's own do. -/
def outsideRounded (v : Enclosed) (lo hi : Rat) : Contradiction := Id.run do
  for n in [64, 128, 256, 512, 1024] do
    let (a, b) := outward n lo hi
    if v.signAgainst a == some (-1) || v.signAgainst b == some 1 then return .outside v a b
  return .outside v lo hi

/-- The reported volume and area `m` of the solid `s` against the bounds on its volume that leancad
computes for the recipe at the depth `depth` (`LeanKernel.Solid.volumeBetween s depth`):

* a contradiction (`.error`) when the volume or the area is shown to be negative, which needs no
  bounds, or when the volume is shown to lie below the lower bound or above the upper one;
* else `.within` when the volume is shown to lie within the bounds, `.undecided` when neither is
  shown at this depth, and `.noBounds` when leancad computes no bounds for the recipe.

At `noComparison` leancad computes no bounds: a negative volume or area is a contradiction still,
and every other report is `.notCompared`.

Every comparison is exact and with the bounds as leancad gives them: the sign of the volume, of the
area and of the volume's difference from each bound, from the enclosure (`LeanKernel.Val.enclose`)
where it decides and by `LeanKernel.Val.sign?` where it does not; never floating point. The result
names the bounds rounded outward to 64 binary places (`outward`), or to more where a contradiction
needs them (`outsideRounded`). It depends on the recipe, its report and `depth` alone. It bounds the
volume only, and of the area it checks only the sign. The bounds go by the boxes of the recipe, so a
box that does not hold its part gives bounds that need not hold the volume, whether the reported
volume is right or wrong. -/
def compareWithBounds (s : Solid) (m : Measured) (depth : Nat) :
    Except Contradiction BoundsCheck := do
  let bounds := if depth == noComparison then none else s.volumeBetween depth
  let named := bounds.map fun (lo, hi) => outward 64 lo hi
  if m.volume.sign? == some (-1) then throw (.negative .volume m.volume named)
  if let some a := m.area then
    if a.sign? == some (-1) then throw (.negative .area a named)
  if depth == noComparison then return .notCompared
  let (some (lo, hi), some (a, b)) := (bounds, named) | return .noBounds
  let fromLo := m.volume.signAgainst lo
  let fromHi := m.volume.signAgainst hi
  if fromLo == some (-1) || fromHi == some 1 then throw (outsideRounded m.volume lo hi)
  if fromLo.any (· ≥ 0) && fromHi.any (· ≤ 0) then return .within a b
  return .undecided a b

/-- The numbers of faces, edges and vertices of a boundary that leancad found and did not measure
(`LeanKernel.Brep.account`). A message gives them the label "approximate" whatever leancad's mark:
nothing confirms them. -/
structure Counts where
  /-- The number of faces of each kind of surface, `none` where leancad does not tell it. -/
  faces : Option (List (String × Int))
  /-- The number of edges. -/
  edges : Nat
  /-- The number of vertices. -/
  vertices : Nat
  deriving Inhabited

/-- What leancad gives for a solid. -/
inductive Outcome where
  /-- The recipe holds a part that leancad refused, or an operation of it refused, with leancad's
  reason. -/
  | refused (why : Refusal)
  /-- leancad did not build or measure the boundary, with leancad's reason, which names the
  surfaces it is about where leancad has them at hand. No single part of the recipe is to blame.
  For a recipe with a number that leancad's exact arithmetic does not cover, the reason is that of
  `badNumber?`, and leancad was not asked. -/
  | failed (why : Refusal)
  /-- leancad built the boundary and has no measure for one of its faces, with leancad's reason and
  what it counted. -/
  | counted (counts : Counts) (why : Refusal)
  /-- The report of the boundary that leancad built, with leancad's word on its exactness and how
  its volume stands against the bounds that leancad computes for the recipe (`compareWithBounds`),
  which it does not contradict. -/
  | measured (m : Measured) (word : KernelWord) (check : BoundsCheck)
  /-- leancad built and measured the boundary, and its report contradicts what leancad computes for
  the recipe (`compareWithBounds`). It holds no report, so that none of its values is shown. -/
  | contradicted (c : Contradiction)

/-- What leancad gives for the solid `s`: its refusal, the failure of its boundary (`boundary?`),
the counts of a boundary that it does not measure (`LeanKernel.Brep.account`), or the report of the
boundary with `kernelWord` and its comparison with the bounds at the depth `depth`
(`compareWithBounds`), or the contradiction that the comparison found. A number that is not of
leancad's form comes first (`badNumber?`), since leancad's own refusal does not name it. `boundary`
is the boundary of `s`, which is not asked for before these two. -/
def measureWith (depth : Nat) (s : Solid) (boundary : Thunk (Res Brep)) : Outcome :=
  if let some why := badNumber? s then .failed why else
  match s.no with
  | some why => .refused why
  | none =>
    match boundary.get with
    | .error why => .failed why
    | .ok b =>
      match b.account with
      | .error why => .failed why
      | .ok a =>
        match a.measures, a.faces with
        | .ok (volume, area), some faces =>
          let m := Measured.of ⟨volume, area, faces, a.edges, a.vertices, a.exactness⟩
          match compareWithBounds s m depth with
          | .error c => .contradicted c
          | .ok check => .measured m (kernelWord b) check
        | .error why, _ => .counted ⟨a.faces, a.edges, a.vertices⟩ why
        | .ok _, none => .failed "leancad did not count the faces"

/-- What leancad gives for the solid `s` (`measureWith`), with the boundary that it builds for it.
-/
def measureSolid (depth : Nat) (s : Solid) : Outcome :=
  measureWith depth s (Thunk.mk fun _ => boundary? s)

/-- What leancad gives for `r`, a solid or the refusal of the operation that made it, with the
comparison at the depth `depth` (`measureSolid`). -/
def measureRes (depth : Nat) (r : Res Solid) : Outcome :=
  match r with
  | .ok s => measureSolid depth s
  | .error why => .refused why

/-- The words of a label: "exact, not proved" or "approximate". -/
def labelWords : Scene.Label → String
  | .exact => "exact, not proved"
  | .approximate => "approximate"

/-- True if `d` is a decimal of zeros alone. -/
private def allZeros (d : String) : Bool :=
  d.all fun c => c == '0' || c == '.' || c == '-'

/-- The decimal of `v` that `#cad` shows: "about" it to `places` places, or the words that say that
it is not determined to them. A decimal of zeros alone says "not zero" when the enclosure lies to
one side of zero. A decimal is always approximate. It reads `v.decimal` and the ends of `v.iv`, and
computes nothing from the value. -/
def aboutText (v : Enclosed) : String :=
  match v.decimal with
  | some d =>
    if allZeros d && (0 < v.iv.lo || v.iv.hi < 0) then s!"about {d}, not zero" else s!"about {d}"
  | none => s!"not determined to {places} places"

/-- Scaling by an integral multiple of the denominator gives exactly the same rational. -/
theorem scaled_den (q : Rat) (k : Nat) (h : 10 ^ k % q.den = 0) :
    q = mkRat (q.num * (10 ^ k / q.den : Nat)) (10 ^ k) := by
  have he := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)
  have hn : 10 ^ k / q.den ≠ 0 := by
    intro hz
    rw [hz, Nat.mul_zero] at he
    exact Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 10)) he.symm
  exact (Rat.mkRat_self q).symm.trans <| (Rat.mkRat_mul_right hn).symm.trans
    (congrArg (mkRat _) he)

/-- Whole numbers and decimals rounded to zero need no second spelling. -/
private def Enclosed.shownDecimal? (v : Enclosed) : Option String :=
  v.decimal.filter fun d => !allZeros d && !v.form.all (fun c => c.isDigit || c == '-')

/-- The integer to print at the decimal scale for an equality. Only the enclosure supplies
the digits. -/
def Enclosed.equalDigits? (v : Enclosed) : Option Int :=
  if v.shownDecimal?.isSome && v.iv.lo == v.iv.hi && 10 ^ places % v.iv.lo.den == 0 then
    some (v.iv.lo.num * (10 ^ places / v.iv.lo.den : Nat))
  else none

/-- The expression with its optional label. An equal decimal follows the expression, a rounded
one follows the label. -/
def formText (v : Enclosed) (label : String := "") : String :=
  if let some n := v.equalDigits? then
    s!"{v.form} = {Tight.Answer.decimal n places}{label}"
  else
    let expression := v.form ++ label
    match v.shownDecimal? with
    | none => expression
    | some d => s!"{expression} (≈ {d})"

/-- The integer printed after an equals sign represents both ends of the enclosure exactly. -/
theorem formText_scaled {v : Enclosed} {n : Int} (h : v.equalDigits? = some n) (l : String) :
    v.iv.lo = v.iv.hi ∧ v.iv.lo = mkRat n (10 ^ places) ∧
      formText v l = s!"{v.form} = {Tight.Answer.decimal n places}{l}" := by
  have printed : formText v l = s!"{v.form} = {Tight.Answer.decimal n places}{l}" := by
    simp [formText, h]
  unfold Enclosed.equalDigits? at h
  split at h
  · rename_i he
    simp only [Bool.and_eq_true, beq_iff_eq] at he
    refine ⟨he.1.2, ?_, printed⟩
    rw [← Option.some.inj h]
    exact scaled_den _ _ he.2
  · contradiction

/-- The value `v` with the label `l`: the closed form with a decimal when it is exact, and the
decimal alone when it is approximate. It reads the texts of `v` and computes nothing from the
value. -/
def valueText (l : Scene.Label) (v : Enclosed) : String :=
  match l with
  | .exact => formText v s!", {labelWords l}"
  | .approximate => s!"{aboutText v}, {labelWords l}"

/-! ### The bounds on the volume that a reader sees -/

/-- What bounds are about. It decides what they rest on, so it is part of the bounds. -/
inductive About where
  /-- A recipe: `LeanKernel.Solid.volumeWithin`. -/
  | recipe
  /-- A loft, or a loft with solids: `LeanKernel.Loft.bounds`,
  `LeanKernel.Loft.Built.volumeWithin`. No theorem is asked for. -/
  | loft
  /-- A loft by itself, for whose recipe leancad says what the bounds rest on
  (`LeanKernel.Loft.standing`). Only the verified measuring program's answer for a recipe that
  Lean's kernel accepted has it (`CadView.Cad.Measure.loftReplyOf?`). -/
  | stated (standing : Loft.Standing)
  deriving BEq, Repr, Inhabited

/-- Bounds on a volume, with what they are about. -/
structure VolumeBounds extends Tight.Answer where
  /-- What the volume is of. -/
  about : About
  /-- leancad's mark on the recipe (`LeanKernel.Solid.exactness`). Where it is not `exact`, an
  operation has put a surface or a number near the true one into the recipe, and the bounds are
  those of the recipe with it. -/
  mark : Exactness := .exact
  /-- True until the term is known to take no number that is rounded without a mark on the recipe
  (`Bounds.knowing`). The bounds are those of the recipe with that number. -/
  unsure : Bool := true
  /-- True while Lean checks that the recipe is the value of the term, for bounds that are not
  confirmed yet. -/
  checking : Bool := false
  deriving Inhabited

/-- The label of bounds on the volume of what Lean's kernel accepted for the term, by the verified
measuring program. It belongs to what the bounds are about. The word for a recipe has this one
place. It rests on the theorems `LeanKernel.Solid.volumeWithinUntil_spec` and
`LeanKernel.Solid.volumeWithin_shown` of leancad's proofs, and it is for
`LeanKernel.Solid.volumeWithinUntil` alone, with the numbers as `LeanKernel.Tight.Answer.told`
writes them. The word for a loft by itself is leancad's own, which rests on
`LeanKernel.Loft.stated_spec`. No other value has either: not the exact report, not an area, and
not a loft that is joined to solids. -/
def boundsLabel : About → String
  | .recipe => "guaranteed"
  | .loft => Tight.standing
  | .stated s => s.word

/-- What the label `boundsLabel` says, for the last lines of a message. It belongs to that label. -/
def boundsMeaning : About → String
  | .recipe => "Guaranteed: Lean has checked a proof that the volume of the recipe, as it is \
      written down, lies in the printed interval."
  | .loft => "Computed bounds, not proved: the volume of the loft lies between them by \
      leancad's calculation from the outlines and the choices of the loft. No proof covers that \
      calculation."
  | .stated s => match s.why? with
    | some why => "Computed bounds, not proved: the volume of the loft lies between them by \
        leancad's calculation. Its proofs do not cover this loft: it has " ++ why ++ "."
    | none => loftProved ++ if s == .proved then "." else ". The label names what was rounded or \
        computed, such as the corners of a regular outline with seven sides, or the places of two \
        outlines that are joined: the volume is that of the loft with those."
where
  loftProved := "Guaranteed: it is proved that the volume of the solid between the outlines, as \
    they are written down, lies in the printed interval. That is not said of the triangles of the \
    picture, of a STEP file, or of a solid that the loft is a part of"

/-- The label of bounds that were computed in the process of the command, which nothing confirms. -/
def weakBoundsLabel : String := "computed bounds, not confirmed"

/-- As `weakBoundsLabel`, while the check that can confirm them goes on. -/
def checkingBoundsLabel : String := "computed bounds, being confirmed"

/-- What a message says of the bounds on the volume (`LeanKernel.Solid.volumeWithin`). -/
inductive Bounds where
  /-- Nothing: they were not asked for. -/
  | off
  /-- They are being computed, and the command is elaborated again when they are there. -/
  | running
  /-- There are none, for this reason. -/
  | none (why : String)
  /-- The bounds. `confirmed` is true when the verified measuring program computed them from a
  recipe that Lean's kernel accepted for the term. -/
  | found (a : VolumeBounds) (confirmed : Bool)
  deriving Inhabited

/-- The bounds without the word for confirmed ones, for a command that may not give it. -/
def Bounds.weak : Bounds → Bounds
  | .found a _ => .found { a with checking := false } false
  | b => b

/-- The bounds with what is known of the numbers in the term: the marks of its angles, `none` for a
mark that is not known, and `rounds` when the term can take another rounded number. A mark that is
not known never counts as exact. -/
def Bounds.knowing (marks : Array (Option Exactness)) (rounds : Bool) : Bounds → Bounds
  | .found a c => .found { a with
      mark := marks.foldl (fun m k => m.min (k.getD .exact)) a.mark
      unsure := rounds || marks.any (·.isNone) } c
  | b => b

/-- True if the bounds take the place of the comparison with `LeanKernel.Solid.volumeBetween`
(`compareWithBounds`), or will: they are as close as was asked. Bounds that a limit cut short can be
so wide that they hold a wrong volume. -/
def Bounds.reached : Bounds → Bool
  | .running => true
  | .found a _ => a.reached
  | .off | .none _ => false

/-- True if a volume within the bounds needs no warning that the comparison did not decide: they are
as close as was asked (`Bounds.reached`), or within a hundredth of the volume. -/
def Bounds.close : Bounds → Bool
  | .found a _ => a.reached || (a.hi - a.lo) * 100 ≤ a.lo
  | b => b.reached

/-- The label of the bounds `a`. It never stands alone for a recipe that is not marked exact, or
whose term takes a number that can be rounded. -/
def boundsWords (a : VolumeBounds) (confirmed : Bool) : String :=
  let words := if confirmed then boundsLabel a.about
    else if a.checking then checkingBoundsLabel else weakBoundsLabel
  if a.mark != .exact then s!"{words}, for a recipe marked {a.mark}"
  else if a.unsure then s!"{words}, for a recipe that can hold rounded numbers"
  else words

/-- What the mark of the recipe says about the bounds `a`, as a line after a message, or nothing for
a recipe that is marked exact and takes no number that can be rounded. -/
def markMeaning (a : VolumeBounds) : String :=
  match a.mark, a.unsure with
  | .exact, false => ""
  | .exact, true => "\nThe term takes a number that can be rounded, such as an angle. The bounds \
      are those of the recipe with that number, not of the solid that it stands for."
  | .rounded, _ => "\nThe recipe is marked rounded: it holds a number near the true one. The \
      bounds are those of the recipe with that number, not of the solid that it stands for."
  | .approximate, _ => "\nThe recipe is marked approximate: it can hold a surface near the true \
      one. The bounds are those of the recipe as it is, not of the solid that it stands for."

/-- The numbers of the bounds `a`. Those of a recipe are written by leancad's
`LeanKernel.Tight.Answer.told` and in no other way: `LeanKernel.Solid.volumeWithin_shown` is about
the numbers that it writes, and `LeanKernel.Loft.stated_spec` for a loft. Where no theorem is
about the loft, bounds more than a hundredth of the volume apart are two
numbers (`LeanKernel.Tight.Answer.line`). -/
def boundsNumbers (a : VolumeBounds) : String :=
  let proved := match a.about with
    | .recipe => true
    | .loft => false
    | .stated s => s.why?.isNone
  if proved then a.told else match a.line.splitOn " (the bounds are wide" with
    | [wide, _] => (wide.dropPrefix "volume ").toString
    | _ => a.told

/-- How the volume `v` stands against the bounds `a`, from its enclosure alone. -/
inductive Against where
  /-- The enclosure lies within the bounds. -/
  | inside
  /-- The enclosure has no point in common with the bounds. -/
  | outside
  /-- Neither is shown. -/
  | open_
  deriving BEq

/-- The volume `v` against the bounds `a`. -/
def Enclosed.against (v : Enclosed) (a : VolumeBounds) : Against :=
  if v.iv.hi < a.lo || a.hi < v.iv.lo then .outside
  else if a.lo ≤ v.iv.lo && v.iv.hi ≤ a.hi then .inside
  else .open_

/-- What a message does with leancad's volume beside the bounds. -/
inductive Beside where
  /-- It shows the volume. -/
  | shown
  /-- It shows the bounds alone. -/
  | hidden
  /-- It is an error that shows no value. -/
  | error
  deriving BEq

/-- What a message does with the volume `v`, which leancad marks `exact` or not, beside the bounds
`b`. An approximate volume that is not shown to lie within them is never written. An exact one
outside them is an error. -/
def Enclosed.beside (v : Enclosed) (exact : Bool) : Bounds → Beside
  | .found a _ => match v.against a with
    | .inside => .shown
    | .outside => if exact then .error else .hidden
    | .open_ => if exact then .shown else .hidden
  | _ => .shown

/-- The second line of a volume, in brackets under its value. -/
private def under (t : String) : String := s!"\n       ({t})"

/-- The first lines of a message: the volume `v` with the label `l`, and the bounds `b`. Confirmed
bounds come first and alone where the value is only approximate, and beside an exact value. Bounds
that nothing confirms never take the place of a value. `suffix` follows the first label. -/
def volumeText (l : Scene.Label) (v : Enclosed) (b : Bounds) (suffix : String := "") : String :=
  let value := s!"volume {valueText l v}{suffix}"
  match b with
  | .off => value
  | .running => value ++ under "bounds on it are being computed"
  | .none why => value ++ under s!"no bounds: {why}"
  | .found a confirmed =>
    if confirmed && l == .approximate then
      s!"volume {boundsNumbers a}, {boundsWords a confirmed}{suffix}"
    else value ++ under s!"{boundsWords a confirmed}: {boundsNumbers a}"

/-- `n` things of the name `one`, plural `many`. -/
def count (n : Int) (one many : String) : String :=
  if n == 1 then s!"1 {one}" else s!"{n} {many}"

/-- The counts `c` in words: the faces by kind of surface, the edges and vertices. -/
def boundaryText (c : Counts) : String :=
  let faces := match c.faces with
    | some faces => faces.map fun (k, n) => count n s!"{k} face" s!"{k} faces"
    | none => ["a number of faces that leancad does not tell"]
  ", ".intercalate (faces ++ [count c.edges "edge" "edges", count c.vertices "vertex" "vertices"])

/-- What Lake does with a message that it saved at compilation. -/
def replayText (compilation : Bool) : String :=
  if compilation then
    "\nLake replays the saved result. Stock Lake with --old can show it after inputs change."
  else ""

/-- The word after a value of a message that Lake saved at compilation. -/
def atBuildText (compilation : Bool) : String :=
  if compilation then " (at compilation)" else ""

/-- The report `m` in words, each value with the label `l`, and the bounds `b` on the volume. The
first line gives the volume and its label so that a single-line view can show both. -/
def reportText (l : Scene.Label) (m : Measured) (compilation := false) (b : Bounds := .off) :
    String :=
  let atBuild := atBuildText compilation
  let area := match m.area with
    | some a => s!"area {valueText l a}"
    | none => "area: leancad does not measure it for this solid"
  let why := match l with
    | .exact => s!"Exact, not proved: closed forms from leancad's exact arithmetic, each with a \
        decimal rounded to {places} places. No proof checks them."
    | .approximate => "Approximate: the warnings say why."
  let meaning := match b with
    | .found a true => s!"\n{boundsMeaning a.about}{markMeaning a}"
    | .found a false => markMeaning a
    | _ => ""
  let boundary := boundaryText ⟨m.report.faces, m.report.edges, m.report.vertices⟩
  s!"{volumeText l m.volume b atBuild}\n{area}{atBuild}\n\
    boundary {boundary}: {labelWords l}{atBuild}\n{why}{meaning}\
    {replayText compilation}"

/-- The bounds `a` in words where there is no value beside them, with the reason `why`. -/
def boundsAloneText (a : VolumeBounds) (confirmed : Bool) (why : String) (compilation := false) :
    String :=
  let meaning := (if confirmed then s!"\n{boundsMeaning a.about}" else "") ++ markMeaning a
  s!"volume {boundsNumbers a}, {boundsWords a confirmed}{atBuildText compilation}\n{why}{meaning}\
    {replayText compilation}"

/-- The remarks `l` of a recipe (`LeanKernel.Solid.remarks`) as a message, at most eight of them. -/
def remarksText (l : List String) : String :=
  "\n".intercalate (l.take 8 ++ if l.length ≤ 8 then [] else [s!"and {l.length - 8} more remarks"])

/-- The counts `c` of a boundary that leancad does not measure, as a line of a message. -/
def countsText (c : Counts) : String :=
  s!"boundary {boundaryText c}: {labelWords .approximate}"

/-- The error for a volume `v` of leancad's boundary that lies outside the bounds `a` that leancad
computes from the recipe. It calls neither of them right. -/
def disagreementText (v : Enclosed) (a : VolumeBounds) (advice : String) : String :=
  s!"The two volumes that leancad computes for this solid disagree: {aboutText v} from its \
    boundary, and {boundsNumbers a} as bounds from its recipe alone. One of them is wrong, which \
    is a defect of leancad.{advice} No value of this solid is shown."

/-- The rational `q` as a decimal with `n` places, rounded exactly: down when `up` is false and up
when it is true, so that a lower bound is shown no larger and an upper bound no smaller than it
is. -/
def ratDecimal (q : Rat) (n : Nat) (up : Bool) : String :=
  let scaled := q * ((10 ^ n : Nat) : Rat)
  let k : Int := if up then scaled.ceil else scaled.floor
  let sign := if k < 0 then "-" else ""
  let whole := k.natAbs / 10 ^ n
  let frac := toString (k.natAbs % 10 ^ n)
  if n == 0 then s!"{sign}{whole}" else s!"{sign}{whole}.{"".pushn '0' (n - frac.length)}{frac}"

/-- The bounds `lo` and `hi` in words, each to `places` places, the lower rounded down and the upper
rounded up, so that the interval shown holds the bounds. -/
def boundsText (lo hi : Rat) : String :=
  s!"from {ratDecimal lo places false} to {ratDecimal hi places true}"

/-- The words of a quantity. -/
def Quantity.words : Quantity → String
  | .volume => "volume"
  | .area => "area"

/-- The sentence that says why no value of a contradicted report is shown. -/
def noValueText : String :=
  "No value of this solid is shown: its volume, its area and the counts of its boundary come from \
    the same boundary."

/-- The advice to check a box given by hand first, when `byHand` names places where the recipe
gives a part a box by hand (`CadView.Cad.Scan.byHand`), with a space before it; else empty. -/
def byHandAdvice (byHand : Array Lean.Name) : String :=
  if byHand.isEmpty then "" else
    let names := ", ".intercalate (byHand.map (·.toString)).toList
    s!" This recipe gives a part a box by hand ({names}): check first that the box holds the part."

/-- The advice to check a surface given by hand first, when `surfaces` names places where the term
gives the recipe one (`CadView.Cad.Scan.surfaces`), with a space before it; else empty. -/
def surfacesAdvice (surfaces : Array Lean.Name) : String :=
  if surfaces.isEmpty then "" else
    let names := ", ".intercalate (surfaces.map (·.toString)).toList
    s!" This recipe gives a surface by hand ({names}): check first that its numbers are those of a \
      surface of its kind."

/-- The error for the contradiction `c`, found at the depth `depth` (`compareWithBounds`).
`byHand` names the places where the recipe gives a part a box by hand (`CadView.Cad.Scan.byHand`),
if any: the message then says to check that box first (`byHandAdvice`), since leancad measures a
part by such a box and computes the bounds by it. `surfaces` names those where the term gives a
surface by hand (`CadView.Cad.Scan.surfaces`), whose numbers the message says to check in the same
way (`surfacesAdvice`). The message gives the reported value as a decimal and never calls it exact,
and never calls the bounds proved. A negative value is wrong for every recipe, so its message blames
no box of leancad. It reads the texts of the values (`Enclosed`) and computes nothing from them. -/
def contradictionText (c : Contradiction) (depth : Nat) (byHand : Array Lean.Name)
    (surfaces : Array Lean.Name := #[]) : String :=
  let advice := byHandAdvice byHand ++ surfacesAdvice surfaces
  match c with
  | .negative what v bounds =>
    let at_ := match bounds with
      | some (lo, hi) => s!" The bounds that leancad computes for the volume of this recipe at \
          depth {depth} are {boundsText lo hi}."
      | none => ""
    s!"leancad measured a negative {what.words} for this solid, {aboutText v}, which is \
      wrong for every recipe.{at_}{advice} {noValueText}"
  | .outside v lo hi =>
    s!"leancad's reported volume of this solid, {aboutText v}, lies outside the bounds that \
      leancad computes for this recipe at depth {depth}, {boundsText lo hi}. This is a defect of \
      leancad (a wrong volume, or a box that leancad computed that does not hold its part), \
      unless a box given by hand in the recipe does not hold its part.{advice} {noValueText}"

/-- The largest depth of the bounds on the volume that `#cad` accepts (`cad.boundsDepth`). The
cost of the bounds multiplies with each step of the depth, and leancad's computation cannot be
stopped, so a depth above this is refused before anything is computed. -/
def maxBoundsDepth : Nat := 16

/-- The warning for the comparison `check` at the depth `depth`, when the volume was not compared
with bounds: the comparison did not decide at this depth or did not finish, or leancad computes no
bounds for the recipe. `none` when the volume lies within the bounds. Neither warning can be read
as a check passed, and the label of the values is unchanged. Below `maxBoundsDepth` the warning for
a comparison that did not decide says how to ask for a greater depth; at it, that none is accepted.
-/
def boundsWarning? (check : BoundsCheck) (depth : Nat) : Option String :=
  match check with
  | .within .. => none
  | .undecided lo hi =>
    let deeper := if depth < maxBoundsDepth then
        "To compare at a greater depth: set_option cad.boundsDepth <depth> in #cad …"
      else s!"#cad accepts no greater depth than {maxBoundsDepth}."
    some s!"The volume of this solid was not compared with bounds: at depth {depth}, the \
      comparison with the bounds that leancad computes for this recipe, {boundsText lo hi}, did \
      not decide whether the volume lies between them. {deeper}"
  | .noBounds => some "The volume of this solid was not compared with bounds: leancad computes \
      bounds on the volume only from a box that holds the whole recipe, and it has none for this \
      recipe, or the one it has holds no point (a box given by hand whose lower corner lies above \
      its upper one). leancad has such a box where the parts of the recipe give one: both parts of \
      a union, either part of an intersection, the first part of a difference."
  | .notCompared => some "The volume of this solid was not compared with bounds: the comparison \
      did not finish within the time limit."

end CadView.Cad
