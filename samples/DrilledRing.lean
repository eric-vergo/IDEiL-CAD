/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

/-!
# A ring drilled askew

A ring with a hole through its tube, about an axis that is parallel to none of the ring's. The hole
meets the tube in a curve that has no closed form. `#cad` gives bounds on the volume from the
recipe alone.
-/

open LeanKernel Solid

/-- A ring of radius 3 with a tube of radius 1, drilled with radius 1/2. -/
def drilledRing : Solid :=
  ring (vec 0 0 0) (vec 0 0 1) 3 1 \ cylinder (vec 1 (-1) (-2)) (vec 5 1 2) (1 / 2)

#cad drilledRing
