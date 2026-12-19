/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Sketch
import SketchSamples.Triangle
import SketchSamples.FilletedPlate
import SketchSamples.Slot
import SketchSamples.TangentChain
import LeanTests.Support.Check

/-!
# From a sketch to a solid

Run from `LeanTests/StubUnits.lean` (alone: `IDEIL_TEST_UNITS=LeanTests.SketchSolids.run`). Each
sample sketch is solved, its closed profile is extruded from `z = 0` to `z = 10` (or revolved
about the `z` axis) by leancad, and the solid's exact volume, as leancad's report prints it, is
compared with the closed form worked out by hand:

* the triangle with sides 5, 3 and 4 (area 6): volume `60`; revolved, with its centroid at
  `ρ = 41/15`, `2π · 6 · 41/15 = 164/5·π`;
* the 40 by 20 plate with a corner rounded to radius 5 (area `775 + 25π/4`): `7750 + 125/2·π`;
* the slot (area `300 + 25π`): `3000 + 250·π`;
* the chain of tangent arcs (area 1200, the quarter circles cancel): `12000`.
-/

namespace LeanTests.SketchSolids

open LeanKernel Sketch
open LeanTests.Support (Check)

/-- The volume of a solid as leancad's report prints it, or the reason it refuses. -/
def volume (s : Except Refusal Solid) : Except String String := do
  match s with
  | .error r => throw s!"sketch refused: {r.message}"
  | .ok solid =>
    match solid.report with
    | .ok r => return toString r.volume
    | .error why => throw s!"kernel refused: {why}"

/-- One check that the solid that `make` builds from the solved sketch `s` has the exact volume
`want`. -/
def exactVolume (check : Check) (what : String) (s : Sketch) (make : Solution → Except Refusal Solid)
    (want : String) : IO Unit :=
  let name := s!"sketch to solid: {what} has volume {want}"
  match s.solve with
  | .error r => check name false s!"sketch refused: {r.message}"
  | .ok sol =>
    match volume (make sol) with
    | .ok v => check name (v == want) s!"volume {v}"
    | .error why => check name false why

/-- Runs the checks of this module, reporting each through `check`. -/
def run (check : Check) : IO Unit := do
  let up := fun (sol : Solution) => sol.extrude 0 10
  exactVolume check "the triangle extruded by 10" SketchSamples.triangle up "60"
  exactVolume check "the triangle revolved about the z axis" SketchSamples.triangle
    Solution.revolve "164/5·π"
  exactVolume check "the plate with a rounded corner extruded by 10" SketchSamples.filletedPlate up
    "7750 + 125/2·π"
  exactVolume check "the slot extruded by 10" SketchSamples.slot up "3000 + 250·π"
  exactVolume check "the chain of tangent arcs extruded by 10" SketchSamples.tangentChain up
    "12000"

end LeanTests.SketchSolids
