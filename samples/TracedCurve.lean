/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

/-!
# Traced curves: two linked rings, and a ring cut by a plane

Two rings (tori), each through the hole of the other, without touching. leancad writes no exact
curve for the crossing of two tori, so its tracer decides in floating point whether and where they
meet; it keeps no traced edge here. `#cad` gives bounds on the volume, which it calculates from the
recipe alone. The area is approximate, and a warning names the two surfaces.
-/

open LeanKernel Solid

/-- Two rings of radius 2 and tube radius 1/2 at right angles, each through the other's hole. -/
def rings : Solid :=
  ring (vec 0 0 0) (vec 0 0 1) 2 (1 / 2) ∪ ring (vec 2 0 0) (vec 0 1 0) 2 (1 / 2)

#cad rings

/-- A ring cut by an inclined plane through its centre. leancad calculates the curves around
the tube and builds the boundary. It cannot measure the faces along these curves, so
`#cad` gives bounds on the volume alone, and leancad's reason as a warning. -/
def cutRing : Solid := ring (vec 0 0 0) (vec 0 0 1) 2 (1 / 2) ∩ halfSpace (vec 1 0 1) 0

#cad cutRing

/-- An oblique cylinder and a ring. The crossing still needs leancad's tracer. -/
def slant : Solid :=
  cylinder (vec (-1) (-4) 1) (vec 0 6 1) 3 ∪ ring (vec (-2) 2 1) (vec 0 1 0) 4 2

#cad slant
