/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView
import Proofs.Classic.DrawnCircle

/-!
# An O-ring

A circle, and a line outside it in the same plane. The circle, revolved about the line, is an
O-ring. Its surface is a torus. The proof is one line: Lean's proof checker works out the recipe of
the part and tests it (`by decide +kernel`), and the theorem `LeanKernel.Solid.torus_of_isTorus`
does the rest.

Change the circle and the theorem is checked again. With the center at `(1, 0)` and the start at
`(2, 0)` the circle touches the line, and the proof fails, because the solid is no solid torus.

*Solid torus* and *torus* are meant up to homeomorphism (`≃ₜ`): a closed disc times a circle, and a
circle times a circle.
-/

open LeanKernel Solid Metric MeasureTheory

namespace Gallery.ORing

/-- The O-ring: a circle of radius 1 with its center 3 from the z axis, revolved about this axis. -/
def oring : Res Solid := feature do revolvePath (4, 0) [.arc (3, 0) true (4, 0)]

/-- The kernel accepts the O-ring; it is a solid torus, and its surface is a torus, up to
homeomorphism. -/
@[cad_proves oring]
theorem oring_torus : ∃ s, oring = .ok s ∧ s.no = none ∧
    Nonempty (s.regular ≃ₜ closedBall (0 : ℂ) 1 × Circle) ∧
    Nonempty (frontier s.regular ≃ₜ Circle × Circle) :=
  torus_of_isTorus (by decide +kernel)

/-- The kernel accepts the O-ring, and its volume is 6·π². -/
@[cad_proves oring]
theorem oring_volume : ∃ s, oring = .ok s ∧ s.no = none ∧
    volume s.regular = ENNReal.ofReal (6 * Real.pi ^ 2) :=
  Classic.oring_volume

#cad oring

end Gallery.ORing
