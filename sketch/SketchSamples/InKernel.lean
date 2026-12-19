/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Sketch
import SketchSamples.Triangle
import SketchSamples.FilletedPlate

/-!
# The solver in the kernel

The planner and the solver are total, structurally recursive (or recursive on fuel) and free of
floats, so Lean's kernel can run them: each `example` below has the kernel evaluate the plan or the
solution of a sample sketch with `decide +kernel` and compare it with the exact answer. This keeps
the solver within what a later exact checker can evaluate in the kernel: a change that made it
`partial` or opaque to the kernel fails the build of this file. An example states what one run
of the solver gives on one sketch; it is not a theorem about the solver.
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

end SketchSamples
