/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView
import Proofs.TorusTest
import SketchView

/-!
# An O-ring from a sketch

A sketch of a circle and of a line outside it, in the same plane. The circle, revolved about the line,
is an O-ring, and its surface is a torus. The proof is one line: Lean's proof checker solves the
sketch, works out the recipe of the part and tests it (`by decide +kernel`), and the theorem
`LeanKernel.Solid.torus_of_isTorus` does the rest.

Change the radius or the place of the center, in the source or in the sketch, and the theorem is
checked again. Where the circle reaches the line the proof fails.

*Solid torus* and *torus* are meant up to homeomorphism (`≃ₜ`): a closed disc times a circle, and a
circle times a circle.
-/

open LeanKernel Solid Sketch.Build Metric

namespace Gallery.SketchedRing

/-- A circle of radius 1, its center 3 to the right of a line. -/
def plan : Sketch := sketch do
  let o ← point "O"
  let top ← point "top"
  let c ← point "C"
  let _ ← line "axis" o top
  let ring ← circle "ring" c
  fix o 0 0
  fix top 0 1
  fix c 3 0
  radius ring 1

#sketch plan

/-- The O-ring: the circle of the sketch, revolved about the line. -/
def oring : Res Solid := feature do plan.revolve (.line "axis") (plane := .xz)

/-- The kernel accepts the O-ring; it is a solid torus, and its surface is a torus, up to
homeomorphism. -/
@[cad_proves oring]
theorem oring_torus : ∃ s, oring = .ok s ∧ s.no = none ∧
    Nonempty (s.regular ≃ₜ closedBall (0 : ℂ) 1 × Circle) ∧
    Nonempty (frontier s.regular ≃ₜ Circle × Circle) :=
  torus_of_isTorus (by decide +kernel)

#cad oring

end Gallery.SketchedRing
