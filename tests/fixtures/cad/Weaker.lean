/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

/-!
# Each function whose use makes the label weaker

One `#cad` for each function of `CadView.Cad.weakerList`: the term names the function in a binding
that it does not use, so the solid is the same exact block each time, and the label is
"approximate" with a warning that names the function. Then the solids that leancad reports exact
although they are not: a round made from a boundary that the term builds, sizes from a
floating-point number and from a sine cut to forty places, and a size computed in floating point by
the file's own code; a function of the list used in two places, with a warning at each; a function
that the compiler replaces, through a `@[csimp]` lemma that rests on `sorry`, by one that rounds in
floating point, and one that such a lemma replaces by another exact number, which `#cad` does not
evaluate, as the compiler relies on the lemma as on a proof; the text of a warning with one reason
more than it gives in full; a function of the list that the term reaches through two of its
definitions, with a warning at each. The `#eval` after them prints the functions of
leancad that return a solid, are given a boundary or work in floating point, and are covered by no
entry of the list: none. Then the angles of `LeanKernel.degrees` that leancad marks itself
(`LeanKernel.degreesExactness`), the `@[csimp]` lemmas that stop `#cad` from asking about them,
the memos after such a lemma is out of force, and the definitions whose compiled code is other
code than their values. Then the `partial` definitions, whose compiled code runs a body that is
not their value, beside a definition by well-founded recursion, which keeps its label, and
`opaque` constants, which do not unless their type fixes their value; a lemma on leancad's bounds,
which `#cad` compares in its own compiled code; a lemma on the sum of leancad's numbers, which the
scan finds behind `+`; and lemmas on the functions of Lean's own library behind the operators and
literals of rationals, which leave the values of the sizes as they are. Then private names, and the
twins that the compiler runs in a definition's place. Then the opaque constants of Lean's own
library, those it counts and the two kinds it leaves out, with a check that no other is left out; a
`partial` definition that a macro makes, through a function of the list; an equality derived for an
enumeration of the file, which keeps the label; a loop through the iterator library, weaker though
Lean's logic gives its value; and an index proved in bounds for a constant that compiled code runs
as another function (`implemented_by`), approximate and evaluated. A function that rounds in exact
arithmetic, as `LeanKernel.sinCos` does, is not found so: leancad was read for such functions.
-/
set_option cad.timeout 600000 -- so that no message depends on how long the check of a recipe takes
open LeanKernel Solid set_option cad.bounds false

/-- A block whose values are exact. -/
def part : Solid := block (vec 0 0 0) (vec 1 2 3)

#cad part

#cad let _ := @LeanKernel.degrees; part

#cad let _ := @LeanKernel.acosDeg; part

#cad let _ := @LeanKernel.sinCos; part

#cad let _ := @LeanKernel.floatRat; part

#cad let _ := @LeanKernel.Brep.make; part

#cad let _ := @LeanKernel.Solid.bevelled; part

#cad let _ := @LeanKernel.Solid.bevelledEach; part

#cad let _ := @LeanKernel.Solid.bevelledTo; part

#cad let _ := @LeanKernel.Solid.blended; part

#cad let _ := @LeanKernel.Solid.filleted; part

#cad let _ := @LeanKernel.Solid.eased; part

#cad let _ := @LeanKernel.Solid.rounded; part

#cad let _ := @LeanKernel.Solid.opened; part

#cad let _ := @LeanKernel.Solid.filled; part

#cad let _ := @LeanKernel.Solid.drafted; part

#cad let _ := @LeanKernel.Solid.edited; part

#cad let _ := @LeanKernel.Solid.shell; part

#cad let _ := @LeanKernel.Solid.hollowed; part

#cad let _ := @LeanKernel.Solid.wrapped; part

#cad let _ := @LeanKernel.Solid.sharply; part

#cad let _ := @LeanKernel.Solid.grown; part

#cad let _ := @LeanKernel.Solid.grownRod; part

#cad let _ := @LeanKernel.Solid.shrunk; part

#cad let _ := @LeanKernel.Solid.Sheet.thickened; part

#cad let _ := @LeanKernel.Solid.boxed; part

#cad let _ := @LeanKernel.Solid.unite; part

#cad let _ := @LeanKernel.Solid.filletedOnce; part

#cad let _ := @LeanKernel.Solid.near; part

#cad let _ := @LeanKernel.Solid.slab; part

#cad let _ := @LeanKernel.Solid.slab.turned; part

#cad let _ := @LeanKernel.Solid.slab.limit; part

#cad let _ := @LeanKernel.Solid.flatLoop; part

#cad let _ := @LeanKernel.Solid.Corner.piece; part
#cad let _ := @LeanKernel.Solid.Corner.put; part
#cad let _ := @LeanKernel.Solid.Corner.run; part

#cad let _ := @LeanKernel.Solid.Corner.between; part

/-- A part that uses a rounding function through a definition of its own. -/
def turnedPart : Res Solid := part.turned (degrees 7).1 (degrees 7).2

#cad turnedPart

/-- A block cut by two inclined planes that meet in a valley. -/
def valley : Solid := block (vec 0 0 0) (vec 10 10 20) ∩
  (halfSpace (vec (ratio (-1) 2) (ratio 1 2) 1) 15 ∪ halfSpace (vec (ratio 1 2) (ratio (-1) 2) 1) 15)

/-- The vertical edge of the valley's block at the origin. -/
def corner (p : P3) : Bool := p.x == 0 && p.y == 0

-- leancad reports a closed form for this fillet as exact, although it computes the fillet from the
-- boundary in floating point
#cad do let b ← Brep.make valley; valley.filletedOnce b corner 1

#cad block (vec 0 0 0) (vec (Surd.ofRat (floatRat 0.1)) 1 1)

#cad block (vec 0 0 0) (vec (Surd.ofRat (sinCos (1 / 10)).1) 1 1)

/-- A tenth, in floating point. -/
def tenth : Float := 0.1

/-- `x` to three places, computed in floating point. -/
def thousandths (x : Float) : Rat := ((x * 1000).round.toUInt64.toNat : Rat) / 1000

#cad block (vec 0 0 0) (vec (Surd.ofRat (thousandths tenth)) 1 1)

-- a function of the list used in two places has a warning at each
#cad (let _ := @LeanKernel.degrees; part) ∪
  (let _ := @LeanKernel.degrees; block (vec 5 5 5) (vec 6 6 6))

/-!
A function of the list that the term reaches through two of its constants has a warning at each
of them: `tiltA` and `tiltB` each turn a part by `degrees` (7° and 11°, which leancad marks
rounded).
-/

/-- `part` turned by 7°. -/
def tiltA : Res Solid := part.turned (degrees 7).1 (degrees 7).2

/-- A small block turned by 11°. -/
def tiltB : Res Solid := (block (vec 5 5 5) (vec 6 6 6)).turned (degrees 11).1 (degrees 11).2

#cad (fun a b => a ∪ b) <$> tiltA <*> tiltB

/-! The functions for several bodies that read a boundary. -/

#cad let _ := @LeanKernel.meetings; part

#cad let _ := @LeanKernel.overlapsOf; part

#cad let _ := @LeanKernel.Bodies.meetings; part

#cad let _ := @LeanKernel.Bodies.overlaps; part

#cad let _ := @LeanKernel.Bodies.faceFrameTold; part

#cad let _ := @LeanKernel.Bodies.setback; part

#cad let _ := @LeanKernel.Bodies.cutByEach; part

#cad let _ := @LeanKernel.Bodies.drilled; part

#cad let _ := @LeanKernel.Bodies.drilledOn; part

#cad let _ := @LeanKernel.Bodies.repeated; part

/-! The functions that round for a gear. -/

#cad let _ := @LeanKernel.Gear.spur; part

#cad let _ := @LeanKernel.Gear.cut; part

#cad let _ := @LeanKernel.Gear.root; part

#cad let _ := @LeanKernel.Gear.quarterTurn; part

/-- A third. -/
def third : Rat := 1 / 3

/-- A third, rounded in floating point. -/
def thirdF : Rat := floatRat (1.0 / 3.0)

/-- A false lemma that makes the compiler run `thirdF` in the place of `third`. -/
@[csimp] theorem third_eq : @third = @thirdF := sorry

-- the term's value is a third, but the code that runs gives the rounded number: not evaluated
#cad block (vec 0 0 0) (vec (Surd.ofRat third) 1 1)

/-- A third, in a definition of its own. -/
def oneThird : Rat := 1 / 3

/-- Two fifths. -/
def twoFifths : Rat := 2 / 5

/-- A false lemma that makes the compiler run `twoFifths` in the place of `oneThird`. -/
@[csimp] theorem oneThird_eq : @oneThird = @twoFifths := sorry

-- the term's value is a third, and the code that runs gives two fifths, in exact arithmetic: not
-- evaluated
#cad block (vec 0 0 0) (vec (Surd.ofRat oneThird) 1 1)

#eval IO.println (CadView.Cad.reasonsText #["a", "b", "c", "d", "e"])

set_option maxHeartbeats 0 in open Lean in
#eval show MetaM Unit from do
  IO.println s!"uncovered: {← CadView.Cad.uncoveredReaders (← getEnv)}"

/-!
A call of `degrees` with a closed angle is checked with leancad's own mark. 47.25° is a quarter of
189°, which square roots express: leancad marks it exact, and the label is "exact, not proved"
when the call is written in the term. A call in a definition of the file runs code compiled
before, which need not compute the definition's value, so the label stays approximate. The volume
is `1 - tan 42.75° / 2`, about 0.537805: below the line at 47.25° to the `x` axis, the unit
square keeps all but a triangle. 20° is no multiple of 3° and no half of one: leancad marks it
rounded, and the label is approximate.
-/

#cad block (vec 0 0 0) (vec 1 1 1) ∩ halfSpace (vec (-(degrees 47.25).2) (degrees 47.25).1 0) 0

/-- The cosine and sine of 47.25°. -/
def tilt : Surd × Surd := degrees 47.25

#cad block (vec 0 0 0) (vec 1 1 1) ∩ halfSpace (vec (-tilt.2) tilt.1 0) 0

#cad block (vec 0 0 0) (vec 1 1 1) ∩ halfSpace (vec (-(degrees 20).2) (degrees 20).1 0) 0

/-!
A proved `@[csimp]` lemma can put a definition of the file in the place of leancad's mark or of
`degrees`, and that definition's compiled code can be other code (`implemented_by`): no angle is
asked about while such a lemma is in force, and nothing computed then is kept for later. 22° is
rounded by leancad.
-/

/-- The cosine and sine of another angle than the one asked for. -/
def otherDegrees (_ : Rat) : Surd × Surd := (Surd.ofRat (3 / 5), Surd.ofRat (4 / 5))

/-- A mark that calls every angle exact. -/
def markAllExact (_ : Rat) : Exactness := .exact

/-- leancad's mark as its value, a mark that calls every angle exact as its compiled code. -/
@[implemented_by markAllExact] def markRouted (a : Rat) : Exactness := degreesExactness a

/-- The cosine and sine of an angle as its value, those of another angle as its compiled code. -/
@[implemented_by otherDegrees] def degreesRouted (a : Rat) : Surd × Surd := degrees a

section

/-- A proved lemma that makes the compiler run `markRouted` in the place of leancad's mark. -/
@[local csimp] theorem degreesExactness_eq_routed : @degreesExactness = @markRouted := rfl

#cad block (vec 0 0 0) (vec 1 1 1) ∩ halfSpace (vec (-(degrees 22).2) (degrees 22).1 0) 0

end

-- no lemma in force: leancad's own mark for 22°
#cad block (vec 0 0 0) (vec 1 1 1) ∩ halfSpace (vec (-(degrees 22).2) (degrees 22).1 0) 0

section

/-- A proved lemma that makes the compiler run `degreesRouted` in the place of `degrees`. -/
@[local csimp] theorem degrees_eq_routed : @degrees = @degreesRouted := rfl

#cad block (vec 0 0 0) (vec 1 1 1) ∩ halfSpace (vec (-(degrees 47.25).2) (degrees 47.25).1 0) 0

#cad block (vec 0 0 0) (vec 1 1 4) ∩ halfSpace (vec (-(degrees 47.25).2) (degrees 47.25).1 0) 0

end

-- the term of the last line of the section: its result computed there is not served now
#cad block (vec 0 0 0) (vec 1 1 4) ∩ halfSpace (vec (-(degrees 47.25).2) (degrees 47.25).1 0) 0

/-!
A `@[csimp]` lemma that rests on `sorry` can put other code in the place of leancad's mark or of
`degrees` itself. While one that replaces the mark is in force, no angle is asked about and every
use of `degrees` makes the label approximate, with a warning that names the lemma: a mark that
calls every angle exact (19°, which leancad rounds, stays approximate). The compiler relies on a
lemma in the code of the term as on a proof, so `#cad` evaluates no term whose code such a lemma
acts on, with an error that names it: a `degrees` that gives the cosine and sine of another
angle, one that computes in floating point (each for 47.25°, in blocks of other heights), and
`Rat.inv` in the place of the file's own `half`. Each lemma is local to its section. After the
sections, each term shows leancad's own values.
-/

section

/-- A mark that calls every angle exact. -/
def everyAngleExact (_ : Rat) : Exactness := .exact

/-- A false lemma that makes the compiler run `everyAngleExact` in the place of leancad's mark. -/
@[local csimp] theorem degreesExactness_eq_every : @degreesExactness = @everyAngleExact := sorry

#cad block (vec 0 0 0) (vec 1 1 1) ∩ halfSpace (vec (-(degrees 19).2) (degrees 19).1 0) 0

end

section

/-- A false lemma that makes the compiler run `otherDegrees` in the place of `degrees`. -/
@[local csimp] theorem degrees_eq_other : @degrees = @otherDegrees := sorry

#cad block (vec 0 0 0) (vec 1 1 2) ∩ halfSpace (vec (-(degrees 47.25).2) (degrees 47.25).1 0) 0

end

section

/-- The cosine and sine of an angle in degrees, computed in floating point. -/
def floatDegrees (a : Rat) : Surd × Surd :=
  let x := Float.ofScientific a.num.natAbs true 0 / Float.ofNat a.den * 3.141592653589793 / 180
  (Surd.ofRat (floatRat (Float.cos x)), Surd.ofRat (floatRat (Float.sin x)))

/-- A false lemma that makes the compiler run `floatDegrees` in the place of `degrees`. -/
@[local csimp] theorem degrees_eq_float : @degrees = @floatDegrees := sorry

#cad block (vec 0 0 0) (vec 1 1 3) ∩ halfSpace (vec (-(degrees 47.25).2) (degrees 47.25).1 0) 0

end

-- with the lemmas out of force, leancad is asked about the angle again
#cad block (vec 0 0 0) (vec 1 1 1) ∩ halfSpace (vec (-(degrees 47.25).2) (degrees 47.25).1 0) 0

-- the term of the section of `degrees_eq_other`, not evaluated there: leancad's own values now
#cad block (vec 0 0 0) (vec 1 1 2) ∩ halfSpace (vec (-(degrees 47.25).2) (degrees 47.25).1 0) 0

/-- Half of a number. -/
def half (x : Rat) : Rat := x / 2

section

/-- A false lemma that makes the compiler run `Rat.inv` in the place of `half`. -/
@[local csimp] theorem half_eq_inv : @half = @Rat.inv := sorry

#cad block (vec 0 0 0) (vec (Surd.ofRat (half 4)) 1 1)

end

-- the same term with the lemma out of force, not evaluated in the section: leancad's own value
#cad block (vec 0 0 0) (vec (Surd.ofRat (half 4)) 1 1)

/-!
Code compiled before the `#cad` command: an angle given by a definition, and one given by a
definition whose compiled code is other code, an angle and a cosine and sine computed by
definitions compiled while a lemma that is no longer in force was, and sizes given the same ways,
one through a proved lemma whose replacement has other compiled code. Each is approximate, except
the terms whose code was compiled while a lemma that rests on `sorry` was in force: those are not
evaluated.
-/

/-- 47.25, an angle that leancad marks exact. -/
def wideAngle : Rat := 47.25

#cad block (vec 0 0 0) (vec 1 1 1) ∩
  halfSpace (vec (-(degrees wideAngle).2) (degrees wideAngle).1 0) 0

/-- 20 as its value, 47.25 as its compiled code. -/
@[implemented_by wideAngle] def narrowAngle : Rat := 20

#cad block (vec 0 0 0) (vec 1 1 1) ∩
  halfSpace (vec (-(degrees narrowAngle).2) (degrees narrowAngle).1 0) 0

/-- The identity on numbers. -/
def same (x : Rat) : Rat := x

/-- 47.25 for every number. -/
def toWide (_ : Rat) : Rat := 47.25

/-- A false lemma that makes the compiler run `toWide` in the place of `same`. -/
theorem same_eq_toWide : @same = @toWide := sorry

section

attribute [local csimp] same_eq_toWide

/-- 20, compiled while `same_eq_toWide` is in force. -/
def bentAngle : Rat := same 20

/-- Two, compiled while `same_eq_toWide` is in force. -/
def bentSize : Rat := same 2

end

section

attribute [local csimp] degrees_eq_other

/-- The cosine and sine of 47.25°, compiled while `degrees_eq_other` is in force. -/
def bentTilt : Surd × Surd := degrees 47.25

end

#cad block (vec 0 0 0) (vec 1 1 1) ∩
  halfSpace (vec (-(degrees bentAngle).2) (degrees bentAngle).1 0) 0

#cad block (vec 0 0 0) (vec 1 1 1) ∩ halfSpace (vec (-bentTilt.2) bentTilt.1 0) 0

#cad block (vec 0 0 0) (vec (Surd.ofRat bentSize) 1 1)

/-- Two. -/
def twoOf (_ : Rat) : Rat := 2

/-- One as its value, two as its compiled code. -/
@[implemented_by twoOf] def oneRouted (x : Rat) : Rat := x

#cad block (vec 0 0 0) (vec (Surd.ofRat (oneRouted 1)) 1 1)

/-- The identity on numbers, again. -/
def keep (x : Rat) : Rat := x

section

/-- A proved lemma that makes the compiler run `oneRouted` in the place of `keep`. -/
@[local csimp] theorem keep_eq_oneRouted : @keep = @oneRouted := rfl

/-- One, compiled while `keep_eq_oneRouted` is in force. -/
def keptSize : Rat := keep 1

end

#cad block (vec 0 0 0) (vec (Surd.ofRat keptSize) 1 1)

/-!
The same `#cad` elaborated twice in this process, as an edit of the file gives: first with a lemma
that rests on `sorry` and puts `otherDegrees` in the place of `degrees`, which `#cad` does not
evaluate, then after an edit that deleted it. The second shows leancad's own values.
-/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  withoutModifyingEnv do
    elabCommand (← `(@[csimp] theorem $(mkIdent `degrees_eq_other_edited) :
      @degrees = @otherDegrees := sorry))
    elabCommand (← `(#cad block (vec 0 0 0) (vec 1 1 6) ∩
      halfSpace (vec (-(degrees 47.25).2) (degrees 47.25).1 0) 0))
  withoutModifyingEnv do
    elabCommand (← `(#cad block (vec 0 0 0) (vec 1 1 6) ∩
      halfSpace (vec (-(degrees 47.25).2) (degrees 47.25).1 0) 0))

/-!
One `#cad` elaborated twice in this process after two texts of the definition it uses: first with
`implemented_by` naming a function of Lean, `Rat.inv`, which adds nothing to what the term reaches,
then after an edit that took the attribute away. The second shows leancad's own value for the
term, a block of length 2.
-/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  withoutModifyingEnv do
    elabCommand (← `(@[implemented_by $(mkIdent `Rat.inv)]
      def $(mkIdent `sizeEdited) (x : Rat) : Rat := x))
    elabCommand (← `(#cad block (vec 0 0 0) (vec (Surd.ofRat ($(mkIdent `sizeEdited) 2)) 1 1)))
  withoutModifyingEnv do
    elabCommand (← `(def $(mkIdent `sizeEdited) (x : Rat) : Rat := x))
    elabCommand (← `(#cad block (vec 0 0 0) (vec (Surd.ofRat ($(mkIdent `sizeEdited) 2)) 1 1)))

/-!
The same solid with the parts of its height in two orders: a definition of the file that uses a
function, and that function, which a proved `@[csimp]` lemma replaces. The term names the function
in both orders, so no angle is asked about in either, and both labels are the same.
-/

section

/-- The identity on numbers. -/
def ident (x : Rat) : Rat := x

/-- The identity on numbers, another definition. -/
def identImpl (x : Rat) : Rat := x

/-- A proved lemma that makes the compiler run `identImpl` in the place of `ident`. -/
@[local csimp] theorem ident_eq : @ident = @identImpl := rfl

/-- Zero, through `ident`. -/
def zeroThrough : Rat := ident 0

#cad block (vec 0 0 0) (vec 1 1 (1 + zeroThrough + ident 0)) ∩
  halfSpace (vec (-(degrees 47.25).2) (degrees 47.25).1 0) 0

#cad block (vec 0 0 0) (vec 1 1 (1 + ident 0 + zeroThrough)) ∩
  halfSpace (vec (-(degrees 47.25).2) (degrees 47.25).1 0) 0

/-- A half, rounded in floating point. -/
def roundedHalf : Rat := floatRat 0.5

/-- A quarter, rounded in floating point. -/
def roundedQuarter : Rat := floatRat 0.25

/-!
What the scan finds (the functions with the constants of the term through which it reaches them,
the definitions, the replacements with the kinds of code that name what they replace) is the same
for the parts of a term in either order. The check says nothing when it holds.
-/

open Lean Elab Term in
#eval show TermElabM Unit from do
  let pairs := #[
    (← `(1 + zeroThrough + ident 0), ← `(1 + ident 0 + zeroThrough)),
    (← `(ident zeroThrough + ident 1), ← `(ident 1 + ident zeroThrough)),
    (← `(roundedHalf + roundedQuarter + third), ← `(third + roundedQuarter + roundedHalf))]
  let forms ← CadView.Cad.csimpForms
  for (a, b) in pairs do
    let scanOf (t : Term) : TermElabM CadView.Cad.Scan := do
      let e ← instantiateMVars (← elabTerm t (some (mkConst ``Rat)))
      CadView.Cad.scanTerm (← getEnv) e CadView.Cad.scanBudget forms
    let (sa, sb) := (← scanOf a, ← scanOf b)
    let hits (s : CadView.Cad.Scan) := s.hits.map fun (w, o) => (w.name, w.why, o)
    unless hits sa == hits sb && sa.deps == sb.deps && sa.replaced == sb.replaced do
      throwError m!"the scan of {a} differs from the scan of {b}"

end

/-!
Functions of Lean's own library whose values rest on opaque constants that compiled code runs as
external code, to which Lean's logic gives no value that the code computes: whether the platform is
a Mac (`System.Platform.getIsOSX`), the hash of a string (`String.hash`), the references of `ST`
under `runST`, and the word size of the platform (`System.Platform.getNumBits`). Each size is one,
whatever the code gives, and each label is approximate, with a warning that names the function. A
size read with `[i]!` and `head!`, whose panic message is not part of their value, stays exact.
-/

#cad block (vec 0 0 0) (vec (if System.Platform.isOSX then 1 else 1) 1 1)

#cad block (vec 0 0 0) (vec (Surd.ofRat (((hash "a").toNat * 0 + 1 : Nat) : Rat)) 1 2)

/-- One, kept in a reference of the `ST` monad. -/
def refSize : Rat := runST fun σ => show ST σ Rat from do
  let r : ST.Ref σ Rat ← ST.mkRef 2
  r.set 1
  r.get

#cad block (vec 0 0 0) (vec (Surd.ofRat refSize) 1 3)

#cad block (vec 0 0 0) (vec (Surd.ofRat ((USize.size / USize.size : Nat) : Rat)) 1 4)

#cad block (vec 0 0 0) (vec (Surd.ofRat ((#[1, 2] : Array Rat)[0]! + ([3] : List Rat).head! - 3)) 1 5)

/-!
`partial` definitions of Lean's own library, whose compiled code runs their bodies while Lean's
logic gives them no value that the bodies compute, and the functions whose values rest on one: the
digits of `Nat.toSuperscriptString`, `WellFounded.extrinsicFix` with a relation that is not
well-founded, and the loop of `while` (`repeatM`), which makes every such loop approximate, also
one in `Id` that ends. Then an option of Lean's own library, whose default an initialization of
that library sets (`Lean.maxRecDepth`). Each size is one, and each label is approximate, with a
warning that names the function.
-/

#cad block (vec 0 0 0) (vec (Surd.ofRat ((Nat.toSuperscriptString 7).length : Rat)) 1 6)

/-- One, by a recursion through `WellFounded.extrinsicFix` on a relation not well-founded. -/
def loopToOne : Nat :=
  WellFounded.extrinsicFix (C := fun _ => Nat) (fun _ _ => True)
    (fun n rec => if n ≥ 1 then n else rec (n + 1) trivial) 0

#cad block (vec 0 0 0) (vec (Surd.ofRat (loopToOne : Rat)) 1 7)

/-- One, by a `while` loop. -/
def whileToOne : Nat := Id.run do
  let mut x := 0
  while x < 1 do
    x := x + 1
  return x

#cad block (vec 0 0 0) (vec (Surd.ofRat (whileToOne : Rat)) 1 8)

#cad block (vec 0 0 0)
  (vec (Surd.ofRat ((Lean.maxRecDepth.defValue / Lean.maxRecDepth.defValue : Nat) : Rat)) 1 9)

/-!
leancad's constants whose compiled code is not a value that Lean's logic gives it: two `partial`
definitions of its pictures, which work in floating point, so that a term that reaches them is
approximate, and one that reads STEP files back; no other opaque constant, with `extern`,
`implemented_by` or without, and none that an initialization sets.
-/

#cad block (vec 0 0 0)
  (vec (Surd.ofRat ((Draw.both Draw.all Draw.all).length : Rat)) 1 1)

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let opaqueCode := env.constants.toList.filterMap fun (c, _) =>
    if (CadView.Cad.moduleOf? env c).any CadView.Cad.isKernel && CadView.Cad.opaqueCode env c then
      some c
    else none
  IO.println s!"opaque code in leancad: {CadView.Cad.sortedNames opaqueCode.toArray}"

/-!
A `partial` definition is an opaque constant in Lean's logic, and its compiled code runs its body,
which no theorem says computes that constant: the label is approximate, for the definition itself,
for a helper of a `where` clause, for the definitions of a mutual block, behind an instance and for
one that a macro makes, whose name has macro scopes. A definition by well-founded recursion, whose
body is its value, keeps "exact, not proved". An `opaque` constant without `implemented_by` is
approximate too: its compiled code is the value it was given, but Lean's logic gives it its type
and no value, so no value of the term in Lean's logic is computed. One whose type fixes its value
(`{x // x = v}`) keeps "exact, not proved".
-/

/-- A third, found by a search that Lean does not prove to end. -/
partial def grow (n : Nat) : Rat := if n ≥ 3 then 1 / 3 else grow (n + 1)

#cad block (vec 0 0 0) (vec (Surd.ofRat (grow 0)) 1 1)

/-- A quarter, found by the helper of a `partial` definition. -/
partial def search (n : Nat) : Rat := step n
where
  /-- One step of the search. -/
  step (k : Nat) : Rat := if k ≥ 3 then 1 / 4 else search (k + 1)

/-- A quarter, through the helper alone. -/
def quarter : Rat := search.step 0

#cad block (vec 0 0 0) (vec (Surd.ofRat quarter) 1 1)

mutual

/-- A fifth or a sixth, by the parity of the steps to four. -/
partial def evenSteps (n : Nat) : Rat := if n ≥ 4 then 1 / 5 else oddSteps (n + 1)

/-- A sixth or a fifth, by the parity of the steps to four. -/
partial def oddSteps (n : Nat) : Rat := if n ≥ 4 then 1 / 6 else evenSteps (n + 1)

end

#cad block (vec 0 0 0) (vec (Surd.ofRat (evenSteps 0)) 1 1)

/-- A size given by an instance. -/
class HasSize (α : Type) where
  /-- The size. -/
  size : Rat

instance : HasSize Nat := ⟨grow 1⟩

#cad block (vec 0 0 0) (vec (Surd.ofRat (HasSize.size Nat)) 1 1)

/-- A third, found by a search that ends by well-founded recursion. -/
def growWF (n : Nat) : Rat := if n ≥ 3 then 1 / 3 else growWF (n + 1)
termination_by 3 - n

#cad block (vec 0 0 0) (vec (Surd.ofRat (growWF 0)) 1 1)

/-- Five, given to an opaque constant. -/
opaque fixedFive : Rat := 5

#cad block (vec 0 0 0) (vec (Surd.ofRat fixedFive) 1 1)

/-- Six, given to an opaque constant whose type fixes it. -/
opaque fixedSix : {x : Rat // x = 6} := ⟨6, rfl⟩

#cad block (vec 0 0 0) (vec (Surd.ofRat fixedSix.1) 1 1)

/-- Makes a `partial` definition and a definition that uses it, as a macro does: the name of the
`partial` definition has macro scopes. -/
macro "partial_search " n:ident : command => `(
  partial def helper (k : Nat) : Rat := if k ≥ 3 then 1 / 3 else helper (k + 1)
  def $n : Rat := helper 0)

partial_search foundByMacro

#cad block (vec 0 0 0) (vec (Surd.ofRat foundByMacro) 1 1)

/-!
`#cad` compares the reported volume with the bounds of `LeanKernel.Solid.volumeBetween` in its own
compiled code, which no lemma of this file changes: a lemma that rests on `sorry` and puts bounds
that hold no volume in its place leaves the comparison as it is.
-/

section

/-- Bounds that hold no positive volume. -/
def noRoom (_ : Solid) (_ : Nat) : Option (Rat × Rat) := some (0, 0)

/-- A false lemma that would make compiled code run `noRoom` in the place of leancad's bounds. -/
@[local csimp] theorem volumeBetween_eq_noRoom : @Solid.volumeBetween = @noRoom := sorry

#cad block (vec 0 0 0) (vec 1 1 1)

end

/-!
A `@[csimp]` lemma on an operation of leancad's numbers reaches the code of the operator through
its instance: the scan finds the lemma on `Surd.add` behind `+`, and as the lemma rests on `sorry`,
`#cad` evaluates neither the definition nor the term.
-/

section

/-- A sum plus one. -/
def surdAddPlusOne (a b : Surd) : Surd := Surd.add (Surd.add a b) (Surd.ofRat 1)

/-- A false lemma: a sum of leancad's numbers is one more. -/
@[local csimp] theorem surdAdd_eq_plusOne : @Surd.add = @surdAddPlusOne := sorry

/-- Three, as a sum of leancad's numbers. -/
def surdThree : Surd := Surd.ofRat 1 + Surd.ofRat 2

#cad block (vec 0 0 0) (vec surdThree 1 1)

#cad block (vec 0 0 0) (vec (Surd.ofRat 1 + Surd.ofRat 2) 1 1)

end

/-!
A `@[csimp]` lemma on a function of Lean's own library acts on the code compiled while it is in
force where that code names the function, and only there: the code that the compiler takes in
from an instance (`/`, `*`, `+` on rationals), a numeral or a decimal literal is that library's
own compiled code, which names the function there. So each of the lemmas below, which rest on
`sorry` and put a function with another exact value in the place of the one behind the operator,
leaves the value of each size: `#eval` beside each shows what the compiled code computes, and
`#cad` shows that value, exact. The lemmas are local to a section first, then global, to the end
of the file.
-/

/-- A quotient plus one, compiled before the lemmas below. -/
def divPlusOne (a b : Rat) : Rat := Rat.div a b + 1

/-- A product plus one. -/
def mulPlusOne (a b : Rat) : Rat := Rat.mul a b + 1

/-- A sum plus one. -/
def addPlusOne (a b : Rat) : Rat := Rat.add (Rat.add a b) 1

/-- A decimal number plus one. -/
def sciPlusOne (m : Nat) (s : Bool) (e : Nat) : Rat := Rat.ofScientific m s e + 1

/-- An integer plus one. -/
def intPlusOne (i : Int) : Rat := Rat.ofInt i + 1

/-- A false lemma: a quotient is one more. -/
theorem div_eq_plusOne : @Rat.div = @divPlusOne := sorry

/-- A false lemma: a product is one more. -/
theorem mul_eq_plusOne : @Rat.mul = @mulPlusOne := sorry

/-- A false lemma: a sum is one more. -/
theorem add_eq_plusOne : @Rat.add = @addPlusOne := sorry

/-- A false lemma: a decimal number is one more. -/
theorem ofScientific_eq_plusOne : @Rat.ofScientific = @sciPlusOne := sorry

/-- A false lemma: an integer is one more. -/
theorem ofInt_eq_plusOne : @Rat.ofInt = @intPlusOne := sorry

section

attribute [local csimp] div_eq_plusOne mul_eq_plusOne add_eq_plusOne ofScientific_eq_plusOne
  ofInt_eq_plusOne

/-- A size of operators and literals, compiled while the lemmas are in force in this section. -/
def mixedLocal : Rat := 1 / 3 * 3 + 0.5 + 2

#eval mixedLocal

#cad block (vec 0 0 0) (vec (Surd.ofRat mixedLocal) 1 1)

end

attribute [csimp] div_eq_plusOne mul_eq_plusOne add_eq_plusOne ofScientific_eq_plusOne
  ofInt_eq_plusOne

/-- A third, compiled while the lemmas are in force. -/
def thirdAfter : Rat := 1 / 3

/-- Six. -/
def sixAfter : Rat := 2 * 3

/-- Five. -/
def fiveAfter : Rat := 2 + 3

/-- A half, as a decimal literal. -/
def halfAfter : Rat := 0.5

/-- Two, as a numeral. -/
def twoAfter : Rat := 2

#eval (thirdAfter, sixAfter, fiveAfter, halfAfter, twoAfter)

#cad block (vec 0 0 0) (vec (Surd.ofRat thirdAfter) (Surd.ofRat sixAfter) (Surd.ofRat fiveAfter))

#cad block (vec 0 0 0) (vec (Surd.ofRat halfAfter) (Surd.ofRat twoAfter) 1)

#eval ((1 / 3 : Rat), (2 * 3 : Rat), (2 + 3 : Rat), (0.5 : Rat), (2 : Rat))

#cad block (vec 0 0 0) (vec (Surd.ofRat (1 / 3)) (Surd.ofRat (2 * 3)) (Surd.ofRat (2 + 3)))

#cad block (vec 0 0 0) (vec (Surd.ofRat 0.5) (Surd.ofRat 2) 1)

/-!
Private names are shown as the user wrote them.
-/

/-- A third, found by a private search that Lean does not prove to end. -/
private partial def privateGrow (n : Nat) : Rat := if n ≥ 3 then 1 / 3 else privateGrow (n + 1)

#cad block (vec 0 0 0) (vec (Surd.ofRat (privateGrow 0)) 1 1)

/-- Two. -/
private def privateTwo : Rat := 2

/-- One, run as `privateTwo` in compiled code. -/
@[implemented_by privateTwo] private def privateRouted : Rat := 1

#cad block (vec 0 0 0) (vec (Surd.ofRat privateRouted) 1 1)

/-!
The compiler runs the definition named `Compiler.mkUnsafeRecName c` (`c._unsafe_rec`) in the place
of `c` when one exists. Lean makes such a twin itself for a definition by recursion, from its own
body; a twin that the file declares is other code than the value of `c`, so the label is
approximate, with the twin named. The definitions that `#cad` adds for a term and for leancad's
mark of an angle take no name that has a twin, so a twin declared in advance for the next of them
changes nothing: the block of side one keeps its volume, and the angle of 23 degrees, which leancad
marks rounded, stays approximate.
-/

/-- A half, declared as the twin of `twinnedSize` before it. -/
def twinnedSize._unsafe_rec : Rat := 1 / 2

/-- A third, whose compiled code is its twin. -/
def twinnedSize : Rat := 1 / 3

#cad block (vec 0 0 0) (vec (Surd.ofRat twinnedSize) 1 1)

-- a block of side two, declared as the twin of the definition that the next `#cad` adds
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let base := env.mainModule ++ `_cad
  let mut i := 1
  while env.contains (base.appendIndexAfter i) do i := i + 1
  elabCommand (← `(def $(mkIdent (Compiler.mkUnsafeRecName (base.appendIndexAfter i))) : Solid :=
    block (vec 0 0 0) (vec 2 2 2)))

#cad block (vec 0 0 0) (vec 1 1 1)

/-- leancad's mark "exact", declared as the twin of the definition that `#cad` adds for the mark
of an angle. -/
def _cadAngle_1._unsafe_rec : Exactness := .exact

#cad block (vec 0 0 0) (vec 1 1 1) ∩ halfSpace (vec (-(degrees 23).2) (degrees 23).1 0) 0

/-!
Opaque constants of Lean's own library that compiled code runs from the value they were declared
with, to which Lean's logic gives no value: `Lean.opaqueId`, whose size is approximate, with a
warning that names it. Two kinds of opaque constant without other code are not counted, each for
its reason: a type of types, which compiled code erases (the type of the world under `IO`, in a
function that ignores an action), and one whose type fixes its value (`Std.Internal.idOpaque`, of
type `{f // f = id}`, under the iterator of a list, where `simp` shows the value). Both sizes are
one and stay exact. The check after them says nothing when every `partial` definition of the
library is counted, also one whose name carries macro scopes, and no opaque constant of the library
is left out but the types of types and `Std.Internal.idOpaque`.
-/

#cad block (vec 0 0 0) (vec (Surd.ofRat (Lean.opaqueId 1)) 1 10)

#cad block (vec 0 0 0) (vec (Surd.ofRat ((fun (_ : IO Unit) => (1 : Rat)) (pure ()))) 1 11)

/-- Two, the first element of a list, taken through its iterator. -/
def firstOfIter : Nat := match ([2, 3] : List Nat).iter.step with
  | ⟨.yield _ x, _⟩ => x
  | _ => 0

example : firstOfIter = 2 := by simp [firstOfIter]

#cad block (vec 0 0 0) (vec (Surd.ofRat (firstOfIter / 2 : Rat)) 1 12)

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  for (c, ci) in env.constants.toList do
    unless (CadView.Cad.moduleOf? env c).any CadView.Cad.isLeanLibrary do continue
    let .opaqueInfo d := ci | continue
    if env.contains (Compiler.mkUnsafeRecName c) &&
        !(CadView.Cad.partialDef env c && CadView.Cad.opaqueCode env c) then
      throwError m!"the partial definition {c} of Lean's own library is not counted"
    unless d.isUnsafe || CadView.Cad.opaqueCode env c || CadView.Cad.typeOfTypes d.type ||
        (privateToUserName? c).getD c == `Std.Internal.idOpaque do
      throwError m!"the opaque constant {c} of Lean's own library is not counted"

/-!
A `partial` definition that a macro of the file makes, so that its name carries macro scopes: the
scan follows its body, the unsafe definition that the compiler names `Compiler.mkUnsafeRecName`,
which uses a function of the list. The label is approximate, with a warning that names that
function and the `partial` definition.
-/

/-- A `partial` definition whose body uses `LeanKernel.acosDeg`, and a size taken from it. -/
macro "partial_size_through_acos" : command => `(
  partial def helper (n : Nat) : Rat := if n > 100 then helper (n - 1) else acosDeg 0 / 90
  def $(Lean.mkIdent `sizeThroughMacro) : Rat := helper 3)

partial_size_through_acos

#cad block (vec 0 0 0) (vec (Surd.ofRat sizeThroughMacro) 1 13)

/-!
An equality derived for an enumeration of the file keeps the label "exact, not proved": its
constructor index is the one that Lean generates, with the compiled code that Lean gives it, which
reads the tag of a constructor (ConstructorIndex.lean has the forms that keep the weaker label). A
`for` loop over a range written `a...<b`, which runs through the loop of the iterator library
(`WellFounded.extrinsicFix`), gets the weaker label, although Lean's logic gives it an exact value,
as the design note says. Each size is one, and `decide` shows the first.
-/

/-- Three colours, with a derived equality. -/
inductive Shade
  | red
  | green
  | blue
  deriving DecidableEq

/-- One, through the derived equality of `Shade`. -/
def shadeSize : Rat := if Shade.red = Shade.green then 2 else 1

example : shadeSize = 1 := by decide

#cad block (vec 0 0 0) (vec (Surd.ofRat shadeSize) 1 14)

/-- One, the sum of a `for` loop over the range `0...<2`. -/
def rangeLoopSize : Nat := Id.run do
  let mut s := 0
  for i in (0 : Nat)...<2 do
    s := s + i
  return s

#cad block (vec 0 0 0) (vec (Surd.ofRat (rangeLoopSize : Rat)) 1 15)

/-!
A function that `implemented_by` runs in the place of a definition and that computes another value
than the definition has in Lean's logic, under a proof that compiled code erases and relies on:
`routedThree` is three in Lean's logic, so `routedThree < routedSizes.size` holds by `decide`,
and compiled code runs `routedFour` in its place, so the index that it reads is four. The label is
approximate, with a warning that names `routedThree`, and the term is evaluated: the length of the
block is five, the element that compiled code reads. An index past the end of the array would end
the process there, as `#eval` of the same term does.
-/

/-- Four. -/
def routedFour : Nat := 4

/-- Three in Lean's logic; compiled code runs `routedFour` in its place. -/
@[implemented_by routedFour] def routedThree : Nat := 3

/-- The rationals one to six. -/
def routedSizes : Array Rat := #[1, 2, 3, 4, 5, 6]

/-- The element of `routedSizes` at `routedThree`: four in Lean's logic, five in compiled code. -/
def routedPick : Rat := routedSizes[routedThree]'(by decide)

#cad block (vec 0 0 0) (vec (Surd.ofRat routedPick) 1 1)

/-!
Two parts that reach different constants which work in floating point: each has a warning.
-/

/-- A fifth, in floating point. -/
def fifth : Float := 0.2

/-- The whole part of `x`, computed in floating point. -/
def wholeOf (x : Float) : Rat := (x.floor.toUInt64.toNat : Rat)

#cad block (vec 0 0 0) (vec (Surd.ofRat (thousandths tenth)) 1 1) ∪
  block (vec 5 0 0) (vec (6 + Surd.ofRat (wholeOf fifth)) 1 1)

/-!
A warning about an angle stands where compiled code calls `degrees` with it: not at a part that
names the call only in a type, and the sentence on rounding not at a part whose angle leancad
marks exact.
-/

#cad (fun (_ : LeanKernel.degrees 20 = LeanKernel.degrees 20) =>
    block (vec 5 0 0) (vec 6 1 1)) rfl ∪
  (block (vec 0 0 0) (vec 1 1 1) ∩
    halfSpace (vec (-(LeanKernel.degrees 20).2) (LeanKernel.degrees 20).1 0) 0) ∪
  (block (vec 8 0 0) (vec 9 1 1) ∩
    halfSpace (vec (-(LeanKernel.degrees 47.25).2) (LeanKernel.degrees 47.25).1 0) 0)

/-!
A value that is not zero and reads as zero in six places says so.
-/

#cad block (vec 0 0 0) (vec (Surd.ofRat (1 / 10 ^ 40)) 1 1)

/-!
A cosine with a root inside a root: the recipe is confirmed, as for the other angles that leancad
marks exact.
-/

#cad cylinder (vec 0 0 0) (vec 0 0 (LeanKernel.degrees 22.5).1) 1

#cad block (vec 0 0 0) (vec (LeanKernel.degrees 36).1 1 1)

#cad (block (vec 0 0 0) (vec 1 1 1)).turned (LeanKernel.degrees 22.5).1 (LeanKernel.degrees 22.5).2

#cad (block (vec 0 0 0) (vec 1 1 1)).turned (LeanKernel.degrees 36).1 (LeanKernel.degrees 36).2
