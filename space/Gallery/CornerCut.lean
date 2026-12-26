/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView
import Holds
import Proofs.FeatureShapes

/-!
# A cube without a ball about one corner

The space of the CAD view is Mathlib's `EuclideanSpace ℝ (Fin 3)`: `Holds.workspace` says it for all
recipes. This file says it of one part. The part is a program with exact numbers, and the theorem
gives its solid as a set of points of that space, by inequalities between real numbers.

The set is closed up (`closure (interior …)`), because a solid contains its surface: the points at
the distance 1 from the corner are in the solid, where the cube goes on behind them.

Change a number of the part, and the proof fails until the theorem has the same number.
-/

open LeanKernel Solid

namespace Gallery.CornerCut

/-- The part of a cube of side 2 that is outside a ball of radius 1 about one of its corners. -/
def cornerCut : Res Solid := feature do
  return block (vec 0 0 0) (vec 2 2 2) \ ball (vec 2 0 2) 1

/-- The kernel accepts the part. Its solid is the set of the points of space with coordinates from 0
to 2, without the points at most 1 from the corner `(2, 0, 2)`, closed up. -/
@[cad_proves cornerCut]
theorem cornerCut_set : ∃ s, cornerCut = .ok s ∧ s.no = none ∧
    s.regular = closure (interior ({x : EuclideanSpace ℝ (Fin 3) | ∀ i, 0 ≤ x i ∧ x i ≤ 2} \
      {x | dist x !₂[2, 0, 2] ≤ 1})) := by
  refine feature_carries_regular (P := (· = _)) _ (by decide +kernel)
    ⟨_, rfl, by decide +kernel, ?_⟩
  have zero : Surd.val 0 = 0 := (Surd.val_ofRat 0).trans (by norm_num)
  have one : Surd.val 1 = 1 := (Surd.val_ofRat 1).trans (by norm_num)
  have two : Surd.val 2 = 2 := (Surd.val_ofRat 2).trans (by norm_num)
  have f0 : (0 : Surd).Fit := Surd.fit_ofRat 0
  have f2 : (2 : Surd).Fit := Surd.fit_ofRat 2
  have cube := Holds.box (vec 0 0 0) (vec 2 2 2) ⟨f0, f0, f0⟩ ⟨f2, f2, f2⟩
    (by intro i; fin_cases i <;> simp [V3.toSpace, vec, two, zero])
  have bite := Holds.ball (vec 2 0 2) 1 ⟨f2, f0, f2⟩ (Surd.fit_ofRat 1) (by simp [one])
  rw [(Holds.combined _ _ _ _ cube bite).2.2.regular_eq]
  congr 3
  · ext x
    simp [Fin.forall_fin_succ, Pi.le_def, V3.toSpace, vec, two, zero]
    tauto
  · ext x
    simp [V3.toSpace, vec, two, zero, one]

#cad cornerCut

end Gallery.CornerCut
