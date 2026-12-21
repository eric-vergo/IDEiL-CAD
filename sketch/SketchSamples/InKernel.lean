/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Sketch
import SketchSamples.Triangle
import SketchSamples.FilletedPlate

/-!
# The solver in the kernel

The planner and the solver are total, structurally recursive (or recursive on fuel) and free of
floats, so Lean's kernel can run them: each `example` below has the kernel evaluate the plan or the
solution of a sample sketch with `decide +kernel` and compare it with the exact answer. A further pair of statements
names the proposed values and the choices allowed to lie on their boundary. Each statement
is about the result of the independent checker on those inputs.
-/

open LeanKernel

namespace SketchSamples

example : (match triangle.plan with | .ok p => p.steps.length | .error _ => 0) = 3 := by
  decide +kernel

example : (match triangle.solve with
    | .ok sol => (sol.values.point? 2).any fun (x, y) =>
      x == Surd.ofRat (16 / 5) && y == Surd.ofRat (12 / 5)
    | .error _ => false) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
example : (match filletedPlate.solve with
    | .ok sol => (sol.values.point? 3).any (fun (x, y) => x == 35 && y == 15) &&
      sol.values.radius? 8 == some 5
    | .error _ => false) = true := by
  decide +kernel

/-- The proposed coordinates and radii of the triangle. -/
def triangleValues : Sketch.Values := triangle.proposal.1

/-- The proposed coordinates and radii of the plate. -/
def plateValues : Sketch.Values := filletedPlate.proposal.1

/-- The checker accepts the values of the triangle with the specified boundary exceptions. -/
theorem triangle_accepted : triangle.check triangleValues triangle.proposal.2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The checker accepts the values of the plate with the specified boundary exceptions. -/
theorem plate_accepted : filletedPlate.check plateValues filletedPlate.proposal.2 = true := by
  decide +kernel

end SketchSamples
