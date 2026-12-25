/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView
import Proofs.FeatureShapes

/-!
# Parts with a closed cavity

A ball with a void in it, and a box with a cavity. The surface of each has two pieces, one outside
and one around the cavity. The theorems say that it is two separate spheres.
-/

open LeanKernel Solid Metric

namespace Gallery.Hollow

/-- The outside of a float: a ball of radius 5. -/
def shell : Res Solid := feature do return ball (vec 1 2 3) 5

/-- The float: the ball with a void of radius 4 about the same center. -/
def float : Res Solid := feature do return (← shell) \ ball (vec 1 2 3) 4

/-- The kernel accepts the float; its surface is two separate spheres, up to homeomorphism, and is
not connected. -/
@[cad_proves float]
theorem float_spheres : ∃ s, float = .ok s ∧ s.no = none ∧
    Nonempty (frontier s.regular ≃ₜ sphere (0 : Space) 1 ⊕ sphere (0 : Space) 1) ∧
    ¬ IsPreconnected (frontier s.regular) :=
  spheres_of_isHollowBall (by decide +kernel)

#cad float

/-- A box with a closed cavity: a block 4 by 4 by 3, with walls 1 thick. -/
def casket : Res Solid := feature do
  return block (vec 0 0 0) (vec 4 4 3) \ block (vec 1 1 1) (vec 3 3 2)

/-- The kernel accepts the box; its surface is two separate spheres, up to homeomorphism, and is
not connected. -/
@[cad_proves casket]
theorem casket_spheres : ∃ s, casket = .ok s ∧ s.no = none ∧
    Nonempty (frontier s.regular ≃ₜ sphere (0 : Space) 1 ⊕ sphere (0 : Space) 1) ∧
    ¬ IsPreconnected (frontier s.regular) :=
  feature_carries_regular
    (P := fun A => Nonempty (frontier A ≃ₜ sphere (0 : Space) 1 ⊕ sphere (0 : Space) 1) ∧
      ¬ IsPreconnected (frontier A))
    "casket" (by decide +kernel) (spheres_of_isInnerBlock (by decide +kernel))

#cad casket

/-- The box, cut in half for a picture. The theorem is about `casket`. -/
def halved : Res Solid := feature do return (← casket) \ block (vec 2 (-1) (-1)) (vec 5 5 4)

#cad halved

end Gallery.Hollow
