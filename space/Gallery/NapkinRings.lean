/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView
import Proofs.Classic.Examples
import Proofs.FeatureShapes

/-!
# Two napkin rings

Two balls of different size are each drilled through the center. What is left of each is 8 high
along the drill, and the two have the same volume. `volume` is Mathlib's volume of a set of space,
and not the number that `#cad` shows. `ENNReal.ofReal` puts a real number among the values that a
volume can have.
-/

open LeanKernel Solid MeasureTheory

namespace Gallery.NapkinRings

/-- A ball of radius 5, drilled through the center with radius 3. -/
def large : Res Solid := feature do
  return ball (vec 0 0 0) 5 \ cylinder (vec 0 0 (-5)) (vec 0 0 5) 3

/-- A ball of radius 13/3, drilled through the center with radius 5/3. -/
def small : Res Solid := feature do
  return ball (vec 0 0 0) (13 / 3) \ cylinder (vec 0 0 (-13 / 3)) (vec 0 0 (13 / 3)) (5 / 3)

private theorem height_volume {p q : P3} {R' r' : Surd} {R r : ℚ} (r0 : 0 < r) (rR : r < R)
    (e : (8 : ℚ) ^ 2 = 4 * (R ^ 2 - r ^ 2)) (hR : Surd.ofRat R = R')
    (hr : Surd.ofRat r = r') (hp : Classic.at_ 0 0 (-R) = p) (hq : Classic.at_ 0 0 R = q) :
    heightAlong (q.toSpace - p.toSpace) (ball (vec 0 0 0) R' \ cylinder p q r').regular = 8 ∧
      volume (ball (vec 0 0 0) R' \ cylinder p q r').regular =
        ENNReal.ofReal (256 / 3 * Real.pi) := by
  obtain ⟨h, v⟩ := Classic.drilledBall_height_volume r0 rR (by norm_num) e
  subst hR hr hp hq
  exact ⟨h.trans (by norm_num), v.trans (by congr 1; push_cast; ring)⟩

/-- The kernel accepts the drilled ball of radius 5; it is 8 high along the drill, and has the
volume 256/3·π. -/
@[cad_proves large]
theorem large_volume : ∃ s, large = .ok s ∧ s.no = none ∧
    heightAlong ((vec 0 0 5).toSpace - (vec 0 0 (-5)).toSpace) s.regular = 8 ∧
    volume s.regular = ENNReal.ofReal (256 / 3 * Real.pi) :=
  feature_carries_regular
    (P := fun A => heightAlong ((vec 0 0 5).toSpace - (vec 0 0 (-5)).toSpace) A = 8 ∧
      volume A = ENNReal.ofReal (256 / 3 * Real.pi)) "large" (by decide +kernel)
    ⟨_, rfl, Option.isNone_iff_eq_none.1 (by decide +kernel),
      height_volume (R := 5) (r := 3) (by norm_num) (by norm_num) (by norm_num)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

#cad large

/-- The kernel accepts the drilled ball of radius 13/3; it too is 8 high along the drill, and has
the volume 256/3·π. -/
@[cad_proves small]
theorem small_volume : ∃ s, small = .ok s ∧ s.no = none ∧
    heightAlong ((vec 0 0 (13 / 3)).toSpace - (vec 0 0 (-13 / 3)).toSpace) s.regular = 8 ∧
    volume s.regular = ENNReal.ofReal (256 / 3 * Real.pi) :=
  feature_carries_regular
    (P := fun A => heightAlong ((vec 0 0 (13 / 3)).toSpace - (vec 0 0 (-13 / 3)).toSpace) A = 8 ∧
      volume A = ENNReal.ofReal (256 / 3 * Real.pi)) "small" (by decide +kernel)
    ⟨_, rfl, Option.isNone_iff_eq_none.1 (by decide +kernel),
      height_volume (R := 13 / 3) (r := 5 / 3) (by norm_num) (by norm_num) (by norm_num)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

#cad small

end Gallery.NapkinRings
