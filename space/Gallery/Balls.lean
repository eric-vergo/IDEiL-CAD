/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView
import Proofs.ConvexTest

/-!
# Parts without a hole

Six parts that look different. Each is a ball and has a sphere for its surface, up to homeomorphism:
there is a continuous one-to-one map of the part onto a ball whose inverse is continuous too. So the
theorems say nothing of size or roundness.

Each part is convex, and Lean's proof checker finds this out from the recipe
(`by decide +kernel`). The theorem `LeanKernel.Solid.ball_of_isConvex` does the rest.
-/

open LeanKernel Solid Metric

namespace Gallery.Balls

/-- A crate: a block 4 by 2 by 1. -/
def crate : Res Solid := feature do return block (vec 0 0 0) (vec 4 2 1)

/-- The kernel accepts the crate; it is a ball, and its surface is a sphere, up to
homeomorphism. -/
@[cad_proves crate]
theorem crate_ball : ∃ s, crate = .ok s ∧ s.no = none ∧
    Nonempty (s.regular ≃ₜ closedBall (0 : Space) 1) ∧
    Nonempty (frontier s.regular ≃ₜ sphere (0 : Space) 1) :=
  ball_of_isConvex (by decide +kernel)

#cad crate

/-- A pin: a cylinder of radius 1 and length 3, along a slanting axis. -/
def pin : Res Solid := feature do return cylinder (vec 0 0 0) (vec 1 2 2) 1

/-- The kernel accepts the pin; it is a ball, and its surface is a sphere, up to homeomorphism. -/
@[cad_proves pin]
theorem pin_ball : ∃ s, pin = .ok s ∧ s.no = none ∧
    Nonempty (s.regular ≃ₜ closedBall (0 : Space) 1) ∧
    Nonempty (frontier s.regular ≃ₜ sphere (0 : Space) 1) :=
  ball_of_isConvex (by decide +kernel)

#cad pin

/-- A cone 3 high on a disc of radius 1. -/
def point : Res Solid := feature do return frustum (vec 0 0 0) (vec 0 0 3) 1 0

/-- The kernel accepts the cone; it is a ball, and its surface is a sphere, up to
homeomorphism. -/
@[cad_proves point]
theorem point_ball : ∃ s, point = .ok s ∧ s.no = none ∧
    Nonempty (s.regular ≃ₜ closedBall (0 : Space) 1) ∧
    Nonempty (frontier s.regular ≃ₜ sphere (0 : Space) 1) :=
  ball_of_isConvex (by decide +kernel)

#cad point

/-- A lens: what two balls of radius 5, whose centers are 8 apart, have in common. -/
def lens : Res Solid := feature do return ball (vec 0 0 0) 5 ∩ ball (vec 0 0 8) 5

/-- The kernel accepts the lens; it is a ball, and its surface is a sphere, up to
homeomorphism. -/
@[cad_proves lens]
theorem lens_ball : ∃ s, lens = .ok s ∧ s.no = none ∧
    Nonempty (s.regular ≃ₜ closedBall (0 : Space) 1) ∧
    Nonempty (frontier s.regular ≃ₜ sphere (0 : Space) 1) :=
  ball_of_isConvex (by decide +kernel)

#cad lens

/-- A wedge: a right-angled triangle with two sides of length 2, extruded to the height 1. -/
def wedge : Res Solid := feature do return extrude [(0, 0), (2, 0), (0, 2)] 0 1

/-- The kernel accepts the wedge; it is a ball, and its surface is a sphere, up to
homeomorphism. -/
@[cad_proves wedge]
theorem wedge_ball : ∃ s, wedge = .ok s ∧ s.no = none ∧
    Nonempty (s.regular ≃ₜ closedBall (0 : Space) 1) ∧
    Nonempty (frontier s.regular ≃ₜ sphere (0 : Space) 1) :=
  ball_of_isConvex (by decide +kernel)

#cad wedge

/-- A corner piece: the tetrahedron with the origin and the three unit points as its corners. -/
def corner : Res Solid := feature do return hull [vec 0 0 0, vec 1 0 0, vec 0 1 0, vec 0 0 1]

/-- The kernel accepts the corner piece; it is a ball, and its surface is a sphere, up to
homeomorphism. -/
@[cad_proves corner]
theorem corner_ball : ∃ s, corner = .ok s ∧ s.no = none ∧
    Nonempty (s.regular ≃ₜ closedBall (0 : Space) 1) ∧
    Nonempty (frontier s.regular ≃ₜ sphere (0 : Space) 1) :=
  ball_of_isConvex (by decide +kernel)

#cad corner

end Gallery.Balls
