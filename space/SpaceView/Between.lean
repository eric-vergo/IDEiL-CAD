/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Proofs.Approximable
import Proofs.Representable

/-!
# A set between two solids, for instance search

For a set that is not the solid of a recipe, `LeanKernel.Solid.Sandwiches` says that it lies between
two solids. In this file we give a class for this, so that `#cad` finds the two solids of a set, and
members for the sets that leancad's proofs treat.

The class says nothing about how close the two solids are to each other.

## Main definitions

* `SpaceView.Between`: a set with a solid inside it and a solid around it.
* `SpaceView.Between.ofBall`: a ball of a real radius between two rational numbers.

## Tags

inner approximation, outer approximation, recipe, type class
-/

open LeanKernel Metric Set

namespace SpaceView

/-- A set with a solid inside it and a solid around it. -/
class Between (A : Set Space) where
  /-- The recipe of the solid inside the set. -/
  lower : Solid
  /-- The recipe of the solid around the set. -/
  upper : Solid
  /-- The set lies between the two solids. -/
  sandwiches : lower.Sandwiches upper A

namespace Between

/-- A ball about a point of the kernel whose radius `ρ` lies between two rational numbers, the first
above zero. -/
@[instance_reducible]
def ofBall (c : Space) [ToPoint c] (ρ : ℝ) (r s : ℚ) (h : 0 < r) (hr : (r : ℝ) ≤ ρ)
    (hs : ρ ≤ (s : ℝ)) : Between (closedBall c ρ) where
  lower := .ball (ToPoint.point c) (.ofRat r)
  upper := .ball (ToPoint.point c) (.ofRat s)
  sandwiches := Spec.ballSandwiches_holds c ρ 0 (ToPoint.point c) (.ofRat r) (.ofRat s) ToPoint.fit
    (Surd.fit_ofRat r) (Surd.fit_ofRat s) (by rw [Surd.val_ofRat]; exact_mod_cast h)
    (by rw [ToPoint.toSpace_eq, dist_self]) (by rwa [Surd.val_ofRat, add_zero])
    (by rwa [Surd.val_ofRat, add_zero])

/-- A ball of radius `π` lies between those of the radii 3.14 and 3.15. -/
noncomputable instance (c : Space) [ToPoint c] : Between (closedBall c Real.pi) :=
  ofBall c Real.pi 3.14 3.15 (by norm_num) (by have := Real.pi_gt_d2; norm_num at this ⊢; linarith)
    (by have := Real.pi_lt_d2; norm_num at this ⊢; linarith)

/-- The points with `x⁴ + y⁴ + z⁴ ≤ 1` lie between two solids with plane faces. -/
noncomputable instance : Between quarticBall := ⟨_, _, sandwiches_quarticBall⟩

end Between

end SpaceView
