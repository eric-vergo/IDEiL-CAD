/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Sketch.Plane
import Sketch.Model
import Sketch.Build
import Sketch.Reference
import Sketch.Exact
import Sketch.Plan
import Sketch.Solve
import Sketch.Check
import Sketch.Place
import Sketch.Status
import Sketch.Profile
import Sketch.Feature
import Sketch.Smooth

/-!
# The sketcher

2D sketches written as Lean source, planned as ruler-and-compass construction steps and solved
in leancad's exact numbers, then turned into solids by leancad. The design is in
`docs/design/sketcher.md`.

* `Sketch.Model`: entities, constraints, choices, refusals.
* `Sketch.Build`: writing a sketch with named references.
* `Sketch.Exact`: the construction steps in exact numbers.
* `Sketch.Plan`: the planner.
* `Sketch.Solve`: the exact solver and its checks.
* `Sketch.Check`: independent checks of proposed values.
* `Sketch.Place`: the exact solution of a sketch with freedom left, by its places.
* `Sketch.Status`: what is fixed, free or in conflict.
* `Sketch.Profile`: the outlines of a solved sketch, with their holes, and the open chains.
* `Sketch.Feature`: a sketch in a plane of space, extruded or revolved.
* `Sketch.Smooth`: lofts, pipes and smooth outlines from sketches.
-/
