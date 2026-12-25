/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView
import Proofs.Classic.Examples
import Proofs.FeatureShapes

/-!
# A cone, a ball and a cylinder

The three are equally wide and equally high, and their volumes are as 1 to 2 to 3. `volume` is
Mathlib's volume of a set of space, and not the number that `#cad` shows.
-/

open LeanKernel Solid MeasureTheory

namespace Gallery.Archimedes

/-- A cone of radius 3 and height 6. -/
def cone : Res Solid := feature do return frustum (vec 0 0 (-3)) (vec 0 0 3) 3 0

/-- A ball of radius 3. -/
def sphere : Res Solid := feature do return ball (vec 0 0 0) 3

/-- A cylinder of radius 3 and height 6. -/
def can : Res Solid := feature do return cylinder (vec 0 0 (-3)) (vec 0 0 3) 3

/-- The kernel accepts the cone, and its volume is 18·π. -/
@[cad_proves cone]
theorem cone_volume : ∃ s, cone = .ok s ∧ s.no = none ∧
    volume s.regular = ENNReal.ofReal (18 * Real.pi) :=
  feature_carries_regular (P := fun A => volume A = ENNReal.ofReal (18 * Real.pi)) "cone"
    (by decide +kernel) ⟨_, rfl, Classic.cone_ball_cylinder_volume.1.1,
      Classic.cone_ball_cylinder_volume.2.1⟩

#cad cone

/-- The kernel accepts the ball, and its volume is 36·π. -/
@[cad_proves sphere]
theorem sphere_volume : ∃ s, sphere = .ok s ∧ s.no = none ∧
    volume s.regular = ENNReal.ofReal (36 * Real.pi) :=
  feature_carries_regular (P := fun A => volume A = ENNReal.ofReal (36 * Real.pi)) "sphere"
    (by decide +kernel) ⟨_, rfl, Classic.cone_ball_cylinder_volume.1.2.1,
      Classic.cone_ball_cylinder_volume.2.2.1⟩

#cad sphere

/-- The kernel accepts the cylinder, and its volume is 54·π. -/
@[cad_proves can]
theorem can_volume : ∃ s, can = .ok s ∧ s.no = none ∧
    volume s.regular = ENNReal.ofReal (54 * Real.pi) :=
  feature_carries_regular (P := fun A => volume A = ENNReal.ofReal (54 * Real.pi)) "can"
    (by decide +kernel) ⟨_, rfl, Classic.cone_ball_cylinder_volume.1.2.2,
      Classic.cone_ball_cylinder_volume.2.2.2⟩

#cad can

end Gallery.Archimedes
