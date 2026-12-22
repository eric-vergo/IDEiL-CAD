/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import SketchProofs.Unique
import SketchSamples.InKernel

/-!
# Two sketches, over the real numbers

`SketchSamples.InKernel` has Lean's kernel compute that the exact checker accepts the values of a
triangle and of a plate with two rounded corners. With what is proved of the checker, each of
these computations is a theorem about real points: the drawing satisfies the sketch, and no other
one does. The solver lists no exception for either sketch, so every choice holds strictly: the
statements have `[]` where a list of choices that may be on their boundary would stand.

Each theorem has one short proof, so a sketch of one's own is proved in the same way: state that the
checker accepts its proposal, prove that by `decide +kernel`, and apply `Sketch.check_sound` and
`Sketch.proposal_unique`.
-/

namespace SketchSamples

open Sketch

/-- Every choice of the triangle picked a position. -/
theorem triangle_moot : triangle.proposal.2 = [] := by decide +kernel

/-- The triangle's drawing satisfies the triangle's sketch over the real numbers. -/
theorem triangle_satisfies : triangle.Satisfies [] triangleValues.drawing :=
  triangle_moot ▸ check_sound _ _ _ triangle_accepted

/-- No other drawing over the real numbers satisfies the triangle's sketch. -/
theorem triangle_unique (d : Drawing) (h : triangle.Satisfies [] d) :
    triangle.Agree d triangleValues.drawing :=
  (proposal_unique _ triangle_accepted).2 d (triangle_moot ▸ h)

/-- Every choice of the plate picked a position. -/
theorem plate_moot : filletedPlate.proposal.2 = [] := by decide +kernel

/-- The plate's drawing satisfies the plate's sketch over the real numbers. -/
theorem plate_satisfies : filletedPlate.Satisfies [] plateValues.drawing :=
  plate_moot ▸ check_sound _ _ _ plate_accepted

/-- No other drawing over the real numbers satisfies the plate's sketch. -/
theorem plate_unique (d : Drawing) (h : filletedPlate.Satisfies [] d) :
    filletedPlate.Agree d plateValues.drawing :=
  (proposal_unique _ plate_accepted).2 d (plate_moot ▸ h)

end SketchSamples
