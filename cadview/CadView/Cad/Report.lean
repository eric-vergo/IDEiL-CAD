/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanKernel
import CadView.Scene.Basic
import CadView.Cad.Exactness

/-!
# leancad's report of a solid, with its labels

What the `#cad` command computes for a solid and how it says it. The computation
(`CadView.Cad.measureSolid`) is pure and runs in a task of its own: leancad's report of the
boundary, and the comparison of its volume with the bounds that leancad computes for the recipe
(`CadView.Cad.compareWithBounds`); a report whose volume or area contradicts them is never shown.
The words follow `docs/proved/VOCABULARY.md`: a value is "exact, not proved" or "approximate",
never proved (the label "proved" belongs to a theorem that IDEiL's re-check accepted), and every
decimal is approximate. The bounds are never called proved: they are computed by compiled code, and
the theorem that makes them bounds has conditions that `#cad` does not establish.

## Main definitions

* `CadView.Cad.Outcome`, `CadView.Cad.measureSolid`: what leancad gives for a solid.
* `CadView.Cad.compareWithBounds`: the reported volume against the bounds that leancad computes
  for the recipe.
* `CadView.Cad.labelWords`, `CadView.Cad.reportText`: the words of a label and of a report.
* `CadView.Cad.contradictionText`, `CadView.Cad.boundsWarning?`: the words of the comparison.

## Tags

CAD, volume, area, bounds, label
-/

namespace CadView.Cad

open LeanKernel

/-- A value of a report with its enclosure (`LeanKernel.Val.enclose`), computed once and read
both by the comparison with the bounds and by the decimal that `#cad` shows. -/
structure Enclosed where
  /-- The value. -/
  val : Val
  /-- Its enclosure, `val.enclose`. -/
  iv : Iv
  deriving Inhabited

/-- The value `v` with its enclosure. -/
def Enclosed.of (v : Val) : Enclosed := ⟨v, v.enclose⟩

/-- The sign of `v.val` where it is decided, as `LeanKernel.Val.sign?` gives it: from the
enclosure when it excludes zero, else by `Val.sign?` itself. -/
def Enclosed.sign? (v : Enclosed) : Option Int :=
  match v.iv.signOf with
  | some s => some s
  | none => v.val.sign?

/-- `v.val` as a decimal with `n` places, as `LeanKernel.Val.decimal?` gives it: from the
enclosure when it determines the places, else by `Val.decimal?` itself. -/
def Enclosed.decimal? (v : Enclosed) (n : Nat) : Option String :=
  (v.iv.decimal? n).orElse fun _ => v.val.decimal? n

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
the report's values is shown for it: they come from the same boundary. -/
inductive Contradiction where
  /-- leancad measured the negative value `value` for the quantity `what`, which is wrong for every
  recipe; `bounds` are the bounds on the volume that leancad computes for the recipe, where it
  computes any. -/
  | negative (what : Quantity) (value : Val) (bounds : Option (Rat × Rat))
  /-- The reported volume `volume` is not negative and lies outside the bounds `lo` and `hi` that
  leancad computes for the recipe. -/
  | outside (volume : Val) (lo hi : Rat)
  deriving Inhabited

/-- How the reported volume of a solid stands against the bounds that leancad computes for its
recipe, when nothing contradicts them. None of these says that a value is proved or checked. -/
inductive BoundsCheck where
  /-- The reported volume lies within the bounds `lo` and `hi`. -/
  | within (lo hi : Rat)
  /-- The comparison did not decide whether the reported volume lies within the bounds `lo` and
  `hi`. -/
  | undecided (lo hi : Rat)
  /-- leancad computes no bounds for the recipe (`LeanKernel.Solid.volumeBetween` gives none: the
  recipe gives no box), so the volume was not compared with any. -/
  | noBounds
  deriving Inhabited

/-- The reported volume and area `m` of the solid `s` against the bounds on its volume that leancad
computes for the recipe at the depth `depth` (`LeanKernel.Solid.volumeBetween s depth`):

* a contradiction (`.error`) when the volume or the area is shown to be negative, which needs no
  bounds, or when the volume is shown to lie below the lower bound or above the upper one;
* else `.within` when the volume is shown to lie within the bounds, `.undecided` when neither is
  shown at this depth, and `.noBounds` when leancad computes no bounds for the recipe.

Every comparison is exact: the sign of the volume, of the area and of the volume's difference from
each bound, from the enclosure (`LeanKernel.Val.enclose`) where it decides and by
`LeanKernel.Val.sign?` where it does not; never floating point. The result depends on the recipe,
its report and `depth` alone. It bounds the volume only, and of the area it checks only the sign.
The bounds go by the boxes of the recipe, so a box that does not hold its part gives bounds that
need not hold the volume, whether the reported volume is right or wrong. -/
def compareWithBounds (s : Solid) (m : Measured) (depth : Nat) :
    Except Contradiction BoundsCheck := do
  let bounds := s.volumeBetween depth
  if m.volume.sign? == some (-1) then throw (.negative .volume m.volume.val bounds)
  if let some a := m.area then
    if a.sign? == some (-1) then throw (.negative .area a.val bounds)
  let some (lo, hi) := bounds | return .noBounds
  let fromLo := m.volume.signAgainst lo
  let fromHi := m.volume.signAgainst hi
  if fromLo == some (-1) || fromHi == some 1 then throw (.outside m.volume.val lo hi)
  if fromLo.any (· ≥ 0) && fromHi.any (· ≤ 0) then return .within lo hi
  return .undecided lo hi

/-- What leancad gives for a solid. -/
inductive Outcome where
  /-- The recipe holds a part that leancad refused, or an operation of it refused, with leancad's
  reason. -/
  | refused (why : Refusal)
  /-- leancad did not build or measure the boundary, with leancad's reason, which names the
  surfaces it is about where leancad has them at hand. No single part of the recipe is to blame. -/
  | failed (why : Refusal)
  /-- The report of the boundary that leancad built, with leancad's word on its exactness and how
  its volume stands against the bounds that leancad computes for the recipe (`compareWithBounds`),
  which it does not contradict. -/
  | measured (m : Measured) (word : KernelWord) (check : BoundsCheck)
  /-- leancad built and measured the boundary, and its report contradicts what leancad computes for
  the recipe (`compareWithBounds`). It holds no report, so that none of its values is shown. -/
  | contradicted (c : Contradiction)

/-- What leancad gives for the solid `s`: its refusal, the failure of its boundary, or the report
of the boundary with `kernelWord` and its comparison with the bounds at the depth `depth`
(`compareWithBounds`), or the contradiction that the comparison found. -/
def measureSolid (depth : Nat) (s : Solid) : Outcome :=
  match s.no with
  | some why => .refused why
  | none =>
    match Brep.make s with
    | .error why => .failed why
    | .ok b =>
      match b.measure with
      | .error why => .failed why
      | .ok r =>
        let m := Measured.of r
        match compareWithBounds s m depth with
        | .error c => .contradicted c
        | .ok check => .measured m (kernelWord b) check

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

/-- The number of decimal places that `#cad` shows. -/
def places : Nat := 6

/-- The decimal of `v` that `#cad` shows: "about" it to `places` places, or the words that say that
it is not determined to them. A decimal is always approximate. -/
def aboutText (v : Enclosed) : String :=
  match v.decimal? places with
  | some d => s!"about {d}"
  | none => s!"not determined to {places} places"

/-- The value `v` with the label `l`: the closed form when it is exact, with a decimal, and the
decimal alone when it is approximate. A decimal is always approximate. -/
def valueText (l : Scene.Label) (v : Enclosed) : String :=
  match l with
  | .exact => s!"{v.val}: exact, not proved ({aboutText v}: approximate)"
  | .approximate => s!"{aboutText v}: approximate"

/-- `n` things of the name `one`, plural `many`. -/
def count (n : Int) (one many : String) : String :=
  if n == 1 then s!"1 {one}" else s!"{n} {many}"

/-- The counts of the report `r` in words: its faces by kind of surface, its edges and vertices. -/
def boundaryText (r : Report) : String :=
  let faces := r.faces.map fun (k, n) => count n s!"{k} face" s!"{k} faces"
  ", ".intercalate (faces ++ [count r.edges "edge" "edges", count r.vertices "vertex" "vertices"])

/-- The report `m` in words, each value with the label `l`. The message says what leancad
computed and the label of each value, and never shows a bare number. -/
def reportText (l : Scene.Label) (m : Measured) : String :=
  let area := match m.area with
    | some a => s!"area {valueText l a}"
    | none => "area: leancad does not measure it for this solid"
  let why := match l with
    | .exact => "Exact, not proved: closed forms from leancad's exact arithmetic. No proof \
        checks them."
    | .approximate => "Approximate: the warnings say why."
  s!"leancad measured this solid:\nvolume {valueText l m.volume}\n{area}\n\
    boundary {boundaryText m.report}: {labelWords l}\n{why}"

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

/-- The error for the contradiction `c`, found at the depth `depth` (`compareWithBounds`). For a
volume outside the bounds, `byHand` names the places where the recipe gives a part a box by hand
(`CadView.Cad.Scan.byHand`), if any: the message then says to check that box first. The message
gives the reported value as a decimal and never calls it exact, and never calls the bounds proved. A
negative value is wrong for every recipe, so its message says nothing about boxes. -/
def contradictionText (c : Contradiction) (depth : Nat) (byHand : Array Lean.Name) : String :=
  match c with
  | .negative what v bounds =>
    let at_ := match bounds with
      | some (lo, hi) => s!" The bounds that leancad computes for the volume of this recipe at \
          depth {depth} are {boundsText lo hi}."
      | none => ""
    s!"leancad measured a negative {what.words} for this solid, {aboutText (.of v)}, which is \
      wrong for every recipe.{at_} {noValueText}"
  | .outside v lo hi =>
    let first := if byHand.isEmpty then "" else
      let names := ", ".intercalate (byHand.map (·.toString)).toList
      s!" This recipe gives a part a box by hand ({names}): check first that the box holds the \
        part."
    s!"leancad's reported volume of this solid, {aboutText (.of v)}, lies outside the bounds that \
      leancad computes for this recipe at depth {depth}, {boundsText lo hi}. This is a defect of \
      leancad (a wrong volume, or a box that leancad computed that does not hold its part), \
      unless a box given by hand in the recipe does not hold its part.{first} {noValueText}"

/-- The warning for the comparison `check` at the depth `depth`, when the volume was not compared
with bounds: the comparison did not decide at this depth, or leancad computes no bounds for the
recipe. `none` when the volume lies within the bounds. Neither warning can be read as a check
passed, and the label of the values is unchanged. -/
def boundsWarning? (check : BoundsCheck) (depth : Nat) : Option String :=
  match check with
  | .within .. => none
  | .undecided lo hi => some s!"The volume of this solid was not compared with bounds: at depth \
      {depth}, the comparison with the bounds that leancad computes for this recipe, \
      {boundsText lo hi}, did not decide whether the volume lies between them. To compare at a \
      greater depth: set_option cad.boundsDepth <depth> in #cad …"
  | .noBounds => some "The volume of this solid was not compared with bounds: leancad computes \
      bounds on the volume only for a recipe that gives a box, and this recipe gives none."

end CadView.Cad
