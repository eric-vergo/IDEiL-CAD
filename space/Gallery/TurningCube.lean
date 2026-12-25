/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView
import Proofs.Split.TurningCube

/-!
# A cube cut into 27 bodies

A cube of side 54 is cut six times by one open profile, revolved about each axis on both sides.

*Neither the part nor the proof is written here.* The part is leancad's example
`Examples/Features/TurningCube.lean`; to see its recipe, go to the definition of `bottom`. The proof
is in `Proofs/Split/TurningCube.lean`, and takes Lean several minutes and about 14 GB of memory.
This file cites the theorem and reads it as it was compiled. A cube with other numbers is another
part, and the theorem says nothing about it.

The theorem is about 27 bodies at rest. It does not say that the layers turn, nor that each body is
in one piece.
-/

open LeanKernel Solid MeasureTheory

namespace Gallery.TurningCube

open Examples.Features.TurningCube (bottom)

/-- The kernel accepts the part, and it has 27 bodies. It accepts the recipe of each, and each has
an interior point and a volume that is neither zero nor infinite. Together they are the cube of side
54, the points whose three coordinates are at most 27 from 0. No two have an interior point in
common, and their volumes add up to 54³. -/
@[cad_proves bottom]
theorem bottom_bodies : ∃ b, bottom = .ok b ∧ b.list.length = 27 ∧
    (∀ y ∈ b.list, y.solid.no = none ∧ (interior y.solid.regular).Nonempty ∧
      0 < volume y.solid.regular ∧ volume y.solid.regular < ⊤) ∧
    ⋃ y ∈ b.list, y.solid.regular = {x : Space | ∀ i, |x i| ≤ 27} ∧
    b.list.Pairwise (fun y z => Disjoint (interior y.solid.regular) (interior z.solid.regular)) ∧
    (b.list.map fun y => volume y.solid.regular).sum = ENNReal.ofReal (54 ^ 3) :=
  Examples.turningCube_bodies

#cad bottom

end Gallery.TurningCube
