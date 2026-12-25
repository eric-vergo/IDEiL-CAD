/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView
import Proofs.FeatureShapes
import Proofs.ShapeExamples

/-!
# Rings of other kinds

Rings that are drawn in another way than the O-ring of `ORing.lean`, one part that looks like a ring
and is none, and the proof that a ring is no block.
-/

open LeanKernel Solid Metric

namespace Gallery.Rings

/-- An O-ring: the circle about `(3, 0)` through `(4, 0)`, revolved about the z axis. -/
def oring : Res Solid := feature do revolvePath (4, 0) [.arc (3, 0) true (4, 0)]

/-- The O-ring about a slanting axis: the line through `(1, 2, 3)` along `(1, 2, 2)`. -/
def tilted : Res Solid := feature do
  (← oring).placed (vec 1 2 3) (vec (2 / 3) (-2 / 3) (1 / 3)) (vec (2 / 3) (1 / 3) (-2 / 3))
    (vec (1 / 3) (2 / 3) (2 / 3))

/-- The kernel accepts the tilted ring; it is a solid torus, and its surface is a torus, up to
homeomorphism. -/
@[cad_proves tilted]
theorem tilted_torus : ∃ s, tilted = .ok s ∧ s.no = none ∧
    Nonempty (s.regular ≃ₜ closedBall (0 : ℂ) 1 × Circle) ∧
    Nonempty (frontier s.regular ≃ₜ Circle × Circle) :=
  torus_of_isTorus (by decide +kernel)

#cad tilted

/-- The circle of the O-ring, drawn as two half circles. -/
def drawn : Res Solid := feature do
  revolvePath (4, 0) [.arc (3, 0) true (2, 0), .arc (3, 0) true (4, 0)]

/-- The kernel accepts the ring of two arcs; it is a solid torus, and its surface is a torus, up to
homeomorphism. -/
@[cad_proves drawn]
theorem drawn_torus : ∃ s, drawn = .ok s ∧ s.no = none ∧
    Nonempty (s.regular ≃ₜ closedBall (0 : ℂ) 1 × Circle) ∧
    Nonempty (frontier s.regular ≃ₜ Circle × Circle) :=
  feature_carries_regular
    (P := fun A => Nonempty (A ≃ₜ closedBall (0 : ℂ) 1 × Circle) ∧
      Nonempty (frontier A ≃ₜ Circle × Circle))
    "drawn" (by decide +kernel) (torus_of_two_arcs (by decide +kernel))

#cad drawn

/-- A washer: the rectangle from 3 to 5 out from the axis and from 0 to 1 up, revolved. -/
def washer : Res Solid := feature do return revolve [(3, 0), (5, 0), (5, 1), (3, 1)]

/-- The kernel accepts the washer; it is a solid torus, and its surface is a torus, up to
homeomorphism. -/
@[cad_proves washer]
theorem washer_torus : ∃ s, washer = .ok s ∧ s.no = none ∧
    Nonempty (s.regular ≃ₜ closedBall (0 : ℂ) 1 × Circle) ∧
    Nonempty (frontier s.regular ≃ₜ Circle × Circle) :=
  feature_carries_regular
    (P := fun A => Nonempty (A ≃ₜ closedBall (0 : ℂ) 1 × Circle) ∧
      Nonempty (frontier A ≃ₜ Circle × Circle))
    "washer" (by decide +kernel) (torus_of_convex_outline (by decide +kernel))

#cad washer

/-- The circle about `(1, 0)` through `(2, 0)`, revolved about the z axis, which it touches. -/
def horn : Res Solid := feature do revolvePath (2, 0) [.arc (1, 0) true (2, 0)]

/-- The kernel accepts the circle that touches its axis; the solid is no solid torus, and its
surface is no torus. -/
@[cad_proves horn]
theorem horn_not_torus : ∃ s, horn = .ok s ∧ s.no = none ∧
    IsEmpty (s.regular ≃ₜ closedBall (0 : ℂ) 1 × Circle) ∧
    IsEmpty (frontier s.regular ≃ₜ Circle × Circle) :=
  feature_carries_regular
    (P := fun A => IsEmpty (A ≃ₜ closedBall (0 : ℂ) 1 × Circle) ∧
      IsEmpty (frontier A ≃ₜ Circle × Circle))
    "horn" (by decide +kernel) Examples.Torus.horn_not_torus

#cad horn

/-- A crate: a block 4 by 2 by 1. -/
def crate : Res Solid := feature do return block (vec 0 0 0) (vec 4 2 1)

/-- The kernel accepts the O-ring and the crate; the two solids are not homeomorphic, and neither
are their surfaces. -/
@[cad_proves oring, cad_proves crate]
theorem oring_not_crate : ∃ s t, oring = .ok s ∧ crate = .ok t ∧ s.no = none ∧ t.no = none ∧
    IsEmpty (s.regular ≃ₜ t.regular) ∧ IsEmpty (frontier s.regular ≃ₜ frontier t.regular) :=
  no_homeomorph_of_isTorus (by decide +kernel) (by decide +kernel)

#cad oring

#cad crate

end Gallery.Rings
