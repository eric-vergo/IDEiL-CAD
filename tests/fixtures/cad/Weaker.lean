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
floating point; the text of a warning with one reason more than it gives in full. The `#eval` after
them prints the functions of leancad that return a solid, are
given a boundary or work in floating point, and are covered by no entry of the list: none. Last,
the angles of `LeanKernel.degrees` that leancad marks itself (`LeanKernel.degreesExactness`). A
function that rounds its input in exact arithmetic, as `LeanKernel.sinCos` does, is not found by
that check; such functions were found by reading leancad, by the rule of the module docstring of
`CadView.Cad.Weaker`.
-/

open LeanKernel Solid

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

#cad let _ := @LeanKernel.Solid.Corner.apply; part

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

/-- A third. -/
def third : Rat := 1 / 3

/-- A third, rounded in floating point. -/
def thirdF : Rat := floatRat (1.0 / 3.0)

/-- A false lemma that makes the compiler run `thirdF` in the place of `third`. -/
@[csimp] theorem third_eq : @third = @thirdF := sorry

-- the term's value is a third, but the code that runs gives the rounded number
#cad block (vec 0 0 0) (vec (Surd.ofRat third) 1 1)

#eval IO.println (CadView.Cad.reasonsText #["a", "b", "c", "d", "e"])

open Lean in
#eval show CoreM Unit from do
  IO.println s!"uncovered: {CadView.Cad.uncoveredReaders (← getEnv)}"

/-!
A call of `degrees` with a closed angle is checked with leancad's own mark. 47.25° is a quarter of
189°, which square roots express: leancad marks it exact, and the label is "exact, not proved",
also when the call is in a definition of the file. The volume is `1 - tan 42.75° / 2`, about
0.537805: below the line at 47.25° to the `x` axis, the unit square keeps all but a triangle. 20°
is no multiple of 3° and no half of one: leancad marks it rounded, and the label is approximate.
-/

#cad block (vec 0 0 0) (vec 1 1 1) ∩ halfSpace (vec (-(degrees 47.25).2) (degrees 47.25).1 0) 0

/-- The cosine and sine of 47.25°. -/
def tilt : Surd × Surd := degrees 47.25

#cad block (vec 0 0 0) (vec 1 1 1) ∩ halfSpace (vec (-tilt.2) tilt.1 0) 0

#cad block (vec 0 0 0) (vec 1 1 1) ∩ halfSpace (vec (-(degrees 20).2) (degrees 20).1 0) 0
