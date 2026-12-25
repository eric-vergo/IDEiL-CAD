/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanKernel.Brep
import CadView.Cad.ClosedForm

/-!
# The form of a recipe's numbers

leancad's proofs show that the sign, the equality, the sums, the products and the reciprocals of its
exact numbers agree with the real numbers for numbers of one form (`Surd.Fit` in these proofs): no
zero under a root of a flat sum, and in each part `a + b√r` a number `r` of this form that is above
zero and whose root comes after every root in `a` and `b`. leancad's operations keep this form, but
the type of the numbers does not ask for it. `LeanKernel.Surd.ext` and `LeanKernel.Flat.mk` take any
numbers, so that `√-1` is a number of leancad.

So `#cad`, the measuring program and the CAD view look at every number of a recipe before they
measure or draw it, and refuse a recipe that has a number of another form (`badNumber?`). They get
its boundary from `boundary?` alone.

## Main definitions

* `CadView.Cad.formFault?`: why a number is not of this form.
* `CadView.Cad.numbersOf`: the numbers of a surface.
* `CadView.Cad.badNumber?`: the refusal of a recipe with a number of another form.
* `CadView.Cad.boundary?`: the boundary of a recipe whose numbers are all of this form.

## Tags

CAD, exact arithmetic, nested radical, recipe
-/

namespace CadView.Cad

open LeanKernel

/-- The number `x` as text for a sentence, cut after 120 characters. -/
private def numberText (x : Surd) : String :=
  let text := (ClosedForm.Sum.ofSurd x).text
  if text.length ≤ 120 then text else s!"{text.take 120}…"

/-- The last root of a number, `r` in `a + b√r`. In a number of leancad's form it comes after every
other root of the number. -/
private def lastRoot? : Surd → Option Surd
  | .flat _ => none
  | .ext _ _ r => some r

/-- Why the number `x` is not of the form for which leancad's proofs hold, when it is not, in words
that go on from "because". The last roots of `a` and `b` stand for all their roots, since `a` and
`b` are of this form themselves. -/
def formFault? : Surd → Option String
  | .flat x =>
    if x.terms.any (·.1 == 0) then some "it takes the root of 0, which is not above zero" else none
  | .ext a b r =>
    (formFault? a).orElse fun _ => (formFault? b).orElse fun _ => (formFault? r).orElse fun _ =>
      if r.sign ≤ 0 then some s!"it takes the root of {numberText r}, which is not above zero"
      else ([a, b].filterMap lastRoot?).find? (!·.before r) |>.map fun s =>
        s!"its root of {numberText r} does not come after its root of {numberText s} in leancad's \
          order"

private def ofPoint : P3 → List Surd
  | ⟨x, y, z⟩ => [x, y, z]

private def ofPair : Surd × Surd → List Surd
  | (x, y) => [x, y]

private def ofConic : Conic → List Surd
  | ⟨xx, xy, yy, x, y, o⟩ => [xx, xy, yy, x, y, o]

/-- The numbers of a surface. Every constructor is here with all that it holds, and a flag with its
type, so that another place for a number in `LeanKernel.Surf` stops the build. -/
def numbersOf : Surf → List Surd
  | .plane n d => ofPoint n ++ [d]
  | .sphere c r2 => ofPoint c ++ [r2]
  | .cyl c a r2 => [c, a].flatMap ofPoint ++ [r2]
  | .cone c a k2 => [c, a].flatMap ofPoint ++ [k2]
  | .torus c a R r => [c, a].flatMap ofPoint ++ [R, r]
  | .quad c a p q s => [c, a].flatMap ofPoint ++ [p, q, s]
  | .tube c u w => [c, u, w].flatMap ofPoint
  | .trough c u w => [c, u, w].flatMap ofPoint
  | .wall c v w b => [c, v, w].flatMap ofPoint ++ [b]
  | .horn c u w m => [c, u, w, m].flatMap ofPoint
  | .egg c u v w => [c, u, v, w].flatMap ofPoint
  | .husk c u v w (_ : Bool) s => [c, u, v, w].flatMap ofPoint ++ [s]
  | .plate c u w s => [c, u, w].flatMap ofPoint ++ [s]
  | .eave c u w a => [c, u, w, a].flatMap ofPoint
  | .bead c u w a (_ : Bool) => [c, u, w, a].flatMap ofPoint
  | .spun c a q => [c, a].flatMap ofPoint ++ ofConic q
  | .lathe c a o v w b => [c, a].flatMap ofPoint ++ [o, v, w].flatMap ofPair ++ [b]
  | .saddle c u v w => [c, u, v, w].flatMap ofPoint

/-- The refusal of the surface `s` when it has a number that is not of leancad's form
(`formFault?`). -/
def badSurf? (s : Surf) : Option Refusal :=
  (numbersOf s).findSome? fun x =>
    (formFault? x).map fun why =>
      { kind := .invalid, operands := [.surf s, .number x]
        why := s!"the recipe has the number {numberText x}, which leancad's exact arithmetic \
          does not cover because {why} (it covers the roots that Surd.sqrt?, Surd.root? and \
          Surd.sqrtRat? give)" }

/-- The refusal of the recipe `s` when it has a number that is not of leancad's form
(`badSurf?`), with the surface that has it. Every constructor is here with all that it holds. The
corners of a box are rational numbers, which have no root, and their type is written so that a
change of it stops the build. A refused part has no surface. A note holds a mark, names,
surfaces with their names, remarks, and whether it is around one shape. -/
def badNumber? : Solid → Option Refusal
  | .prim sides box =>
    let _ : Option ((Rat × Rat × Rat) × (Rat × Rat × Rat)) := box.map fun ⟨lo, hi⟩ => (lo, hi)
    sides.findSome? fun (s, (_ : Bool)) => badSurf? s
  | .union a b | .inter a b | .diff a b => (badNumber? a).orElse fun _ => badNumber? b
  | .refused _ => none
  | .note ⟨(_ : Exactness), (_ : List String), sides, (_ : Bool), (_ : List String), (_ : Bool)⟩
      s =>
    (sides.findSome? fun (t, (_ : List String)) => badSurf? t).orElse fun _ => badNumber? s

/-- The boundary that leancad builds for the recipe `s`, or its refusal. A recipe with a number that
is not of leancad's form is refused, and leancad is not asked (`badNumber?`). -/
def boundary? (s : Solid) : Res Brep :=
  match badNumber? s with
  | some why => .error why
  | none => Brep.make s

end CadView.Cad
