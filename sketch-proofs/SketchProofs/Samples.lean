/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import SketchProofs.Unique
import SketchSamples.InKernel

/-!
# Two sketches, over the real numbers

`SketchSamples.InKernel` has Lean's kernel compute that the exact checker accepts the values of a
triangle and of a plate with two rounded corners. With what is proved of the checker, each of these
computations is a theorem about real points: the drawing satisfies the sketch, and no other one does.

Each theorem has one short proof, so a sketch of one's own is proved in the same way: state that the
checker accepts its proposal, prove that by `decide +kernel`, and apply `Sketch.check_sound` and
`Sketch.proposal_unique`.
-/

namespace SketchSamples

open Sketch

/-- The triangle's drawing satisfies the triangle's sketch over the real numbers. -/
theorem triangle_satisfies : triangle.Satisfies triangle.proposal.2 triangleValues.drawing :=
  check_sound _ _ _ triangle_accepted

/-- No other drawing over the real numbers satisfies the triangle's sketch. -/
theorem triangle_unique (d : Drawing) (h : triangle.Satisfies triangle.proposal.2 d) :
    triangle.Agree d triangleValues.drawing :=
  (proposal_unique _ triangle_accepted).2 d h

/-- The plate's drawing satisfies the plate's sketch over the real numbers. -/
theorem plate_satisfies : filletedPlate.Satisfies filletedPlate.proposal.2 plateValues.drawing :=
  check_sound _ _ _ plate_accepted

/-- No other drawing over the real numbers satisfies the plate's sketch. -/
theorem plate_unique (d : Drawing) (h : filletedPlate.Satisfies filletedPlate.proposal.2 d) :
    filletedPlate.Agree d plateValues.drawing :=
  (proposal_unique _ plate_accepted).2 d h

end SketchSamples
