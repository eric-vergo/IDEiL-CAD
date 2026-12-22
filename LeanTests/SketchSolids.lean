/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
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
* the chain of tangent arcs (area 1200, the quarter circles cancel): `12000`;
* a quarter of the unit disc revolved about the `z` axis, a half ball: `2/3·π`;
* the quadrilateral through `(0, 0)`, `(√2, 0)`, `(1, 2)` and `(0, √3)` (area `√2 + √3/2`):
  `10·√2 + 5·√3`.

A profile that is not one simple loop is refused (an edge back along another, a crossing of two
segments, a segment across an arc), and so is a revolved profile that reaches `x < 0` at a corner
or along an arc, an extrusion that does not go upwards, and a profile written with more roots than
the budget the sketch was solved within allows.
-/

namespace LeanTests.SketchSolids

open LeanKernel Sketch Sketch.Build
open LeanTests.Support (Check)

/-- The volume of a solid as leancad's report prints it, or the reason it refuses. -/
def volume (s : Except Sketch.Refusal Solid) : Except String String := do
  match s with
  | .error r => throw s!"sketch refused: {r.message}"
  | .ok solid =>
    match solid.report with
    | .ok r => return toString r.volume
    | .error why => throw s!"kernel refused: {why}"

/-- One check that the solid that `make` builds from the solved sketch `s` has the exact volume
`want`. -/
def exactVolume (check : Check) (what : String) (s : Sketch)
    (make : Solution → Except Sketch.Refusal Solid) (want : String) : IO Unit :=
  let name := s!"sketch to solid: {what} has volume {want}"
  match s.solve with
  | .error r => check name false s!"sketch refused: {r.message}"
  | .ok sol =>
    match volume (make sol) with
    | .ok v => check name (v == want) s!"volume {v}"
    | .error why => check name false why

/-- A quarter of the unit disc about `O = (0, 0)` from `B = (1, 0)` to `C = (0, 1)`: the
counter-clockwise arc when `ccw`, else the other three quarters. -/
def pie (ccw : Bool) : Sketch := sketch do
  let o ← point "O"
  let b ← point "B"
  let c ← point "C"
  let ob ← segment "OB" o b
  let _ ← arc "arc" o b c ccw
  let co ← segment "CO" c o
  fix o 0 0
  horizontal ob
  distance o b 1
  vertical co
  east b o
  north c o

/-- A closed loop of segments through the fixed corners `pts`, in order. -/
def loop (pts : List (Surd × Surd)) : Sketch := sketch do
  let ps ← pts.mapM fun _ => point ""
  for (p, (x, y)) in ps.zip pts do fix p x y
  for (p, q) in ps.zip (ps.drop 1 ++ ps.take 1) do
    let _ ← segment "" p q

/-- One check that the profile of the solved sketch `s` is refused by `make` with a message that
contains `why`. -/
def refusedProfile (check : Check) (what : String) (s : Sketch)
    (make : Solution → Except Sketch.Refusal Solid) (why : String) : IO Unit :=
  let name := s!"sketch to solid: {what} is refused"
  match s.solve with
  | .error r => check name false s!"sketch refused: {r.message}"
  | .ok sol =>
    match make sol with
    | .error r => check name (r.kind == .malformed && r.message.startsWith "sketch profile: " &&
        (r.message.splitOn why).length > 1) r.message
    | .ok _ => check name false "built"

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
  exactVolume check "a quarter disc revolved about the z axis" (pie true) Solution.revolve "2/3·π"
  -- revolved profiles that reach x < 0
  refusedProfile check "three quarters of a disc revolved, its arc across the axis" (pie false)
    Solution.revolve "the arc about (0, 0) passes where x is below zero"
  refusedProfile check "a triangle beyond the axis revolved"
    (loop [(-3, 0), (-1, 0), (-1, 1)]) Solution.revolve "a corner at (-3, 0) has x below zero"
  refusedProfile check "an L across the axis revolved"
    (loop [(-1, -1), (1, -1), (1, 0), (0, 0), (0, 1), (-1, 1)]) Solution.revolve
    "x below zero"
  exactVolume check "a unit square with an edge on the axis revolved"
    (loop [(0, 0), (1, 0), (1, 1), (0, 1)]) Solution.revolve "π"
  -- loops that are not simple
  refusedProfile check "two segments between the same two points" (loop [(0, 0), (3, 0)]) up
    "run along each other"
  refusedProfile check "a bow tie" (loop [(0, 0), (2, 2), (2, 0), (0, 2)]) up
    "meet at (1, 1)"
  refusedProfile check "a loop whose segment crosses its arc"
    (sketch do
      let o ← point "O"
      let p ← point "P"
      let q ← point "Q"
      let t ← point "S"
      let axis ← line "axis" o p
      let _ ← arc "arc" o p q
      let _ ← segment "QS" q t
      let _ ← segment "SP" t p
      fix o 0 0
      fix p 1 0
      onLine q axis
      west q o
      fix t 0 2) up "meet at (-3/5, 4/5)"
  -- Both corners of the arc are strictly to the right of the axis.
  let cap := fun (y : Surd) => sketch do
    let o ← point "O"
    let a ← point "A"
    let b ← point "B"
    let c ← point "C"
    let axis ← line "axis" o a
    let _ ← arc "arc" o a b
    let _ ← segment "BC" b c
    let _ ← segment "CA" c a
    fix o 1 0
    fix a 1 2
    onLine b axis
    south b o
    fix c y 3
  refusedProfile check "a left semicircle crossed by a chord extension" (cap (-2)) up
    "two of its edges meet"
  refusedProfile check "an arc past the axis with positive end radii" (cap 3)
    Solution.revolve "the arc about (1, 0) passes where x is below zero"
  refusedProfile check "an extrusion from z = 1 down to z = 0" SketchSamples.triangle
    (·.extrude 1 0) "not upwards"
  -- the budget a sketch was solved within bounds its profile: each edge reads one root, the
  -- whole loop two
  let rooted := loop [(0, 0), (root 2, 0), (1, 2), (0, root 3)]
  let name := "sketch to solid: a profile written with two roots, solved within one, is refused"
  match rooted.solve { roots := 0 } with
  | .error r => check name false s!"sketch refused: {r.message}"
  | .ok sol =>
    match sol.extrude 0 1 with
    | .error r => check name (r.kind == .tooLarge &&
        (r.message.splitOn "2 independent square roots, past the budget of 1").length > 1) r.message
    | .ok _ => check name false "built"
  exactVolume check "the same profile within the default budget" rooted up
    "10·√2 + 5·√3"

end LeanTests.SketchSolids
