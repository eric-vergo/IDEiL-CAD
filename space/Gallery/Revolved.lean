/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView
import Proofs.Classic.Examples
import Proofs.FeatureShapes

/-!
# Outlines that are revolved, and their volumes

An outline is drawn in (distance from the axis, height) and revolved about the z axis. By the
theorem of Pappus the volume of the solid is the area that the outline encloses times the way that
the centroid of this area travels. Each theorem gives the volume as a number, and says that it is
this product. No number for the area or the centroid is proved.
-/

open LeanKernel Solid MeasureTheory

namespace Gallery.Revolved

/-- Half a disc of radius 2 with its straight side on the axis, revolved. -/
def halfDisc : Res Solid := feature do revolvePath (0, -2) [.arc (0, 0) true (0, 2), .to (0, -2)]

/-- The kernel accepts the outline of half a disc; the volume is 32/3·π, and it is the area enclosed
times the way of the centroid. -/
@[cad_proves halfDisc]
theorem halfDisc_volume : ∃ s, halfDisc = .ok s ∧ s.no = none ∧
    volume s.regular = ENNReal.ofReal (32 / 3 * Real.pi) ∧
    let P := Spec.region (0, -2) [.arc (0, 0) true (0, 2), .to (0, -2), .to (0, -2)]
    0 < volume P ∧ volume P < ⊤ ∧ 0 < (centroid P).1 ∧
      volume s.regular = volume P * ENNReal.ofReal (2 * Real.pi * (centroid P).1) :=
  feature_carries_regular
    (P := fun A => volume A = ENNReal.ofReal (32 / 3 * Real.pi) ∧
      let P := Spec.region (0, -2) [.arc (0, 0) true (0, 2), .to (0, -2), .to (0, -2)]
      0 < volume P ∧ volume P < ⊤ ∧ 0 < (centroid P).1 ∧
        volume A = volume P * ENNReal.ofReal (2 * Real.pi * (centroid P).1))
    "halfDisc" (by decide +kernel) Classic.revolvedHalfDisc_volume

#cad halfDisc

/-- A rectangle from 3 to 5 beside the axis, with a round side towards the axis, revolved. -/
def bushing : Res Solid := feature do
  revolvePath (3, -1) [.to (5, -1), .to (5, 1), .to (3, 1), .arc (3, 0) true (3, -1)]

/-- The kernel accepts the outline of the bushing; the volume is 92/3·π + 3·π², and it is the area
enclosed times the way of the centroid. -/
@[cad_proves bushing]
theorem bushing_volume : ∃ s, bushing = .ok s ∧ s.no = none ∧
    volume s.regular = ENNReal.ofReal (92 / 3 * Real.pi + 3 * Real.pi ^ 2) ∧
    let P := Spec.region (3, -1)
      [.to (5, -1), .to (5, 1), .to (3, 1), .arc (3, 0) true (3, -1), .to (3, -1)]
    0 < volume P ∧ volume P < ⊤ ∧ 0 < (centroid P).1 ∧
      volume s.regular = volume P * ENNReal.ofReal (2 * Real.pi * (centroid P).1) :=
  feature_carries_regular
    (P := fun A => volume A = ENNReal.ofReal (92 / 3 * Real.pi + 3 * Real.pi ^ 2) ∧
      let P := Spec.region (3, -1)
        [.to (5, -1), .to (5, 1), .to (3, 1), .arc (3, 0) true (3, -1), .to (3, -1)]
      0 < volume P ∧ volume P < ⊤ ∧ 0 < (centroid P).1 ∧
        volume A = volume P * ENNReal.ofReal (2 * Real.pi * (centroid P).1))
    "bushing" (by decide +kernel) Classic.revolvedWasher_volume

#cad bushing

end Gallery.Revolved
