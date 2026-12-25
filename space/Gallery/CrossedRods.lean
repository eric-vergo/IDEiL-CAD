/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView
import Proofs.Classic.Examples
import Proofs.FeatureShapes

/-!
# What two crossing rods share

Two round rods of the same radius cross at a right angle. What they share has no circle for a face,
and its volume is a whole number, without π. `volume` is Mathlib's volume of a set of space, and not
the number that `#cad` shows.
-/

open LeanKernel Solid MeasureTheory

namespace Gallery.CrossedRods

/-- What two rods of radius 3 and length 10 share, which cross at a right angle in their middles. -/
def shared : Res Solid := feature do
  return cylinder (vec (-5) 0 0) (vec 5 0 0) 3 ∩ cylinder (vec 0 (-5) 0) (vec 0 5 0) 3

/-- The kernel accepts what the two rods share, and its volume is 144. -/
@[cad_proves shared]
theorem shared_volume : ∃ s, shared = .ok s ∧ s.no = none ∧
    volume s.regular = ENNReal.ofReal 144 :=
  feature_carries_regular (P := fun A => volume A = ENNReal.ofReal 144) "shared"
    (by decide +kernel) ⟨_, rfl, Classic.crossedRods_volume.1, Classic.crossedRods_volume.2⟩

#cad shared

end Gallery.CrossedRods
