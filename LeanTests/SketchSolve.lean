/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Sketch
import SketchSamples.Triangle
import SketchSamples.FilletedPlate
import SketchSamples.Slot
import SketchSamples.TangentChain
import SketchSamples.InKernel
import LeanTests.Support.Check

/-!
# Sketches solved exactly

Run from `LeanTests/StubUnits.lean` (alone: `IDEIL_TEST_UNITS=LeanTests.SketchSolve.run`). The
sample sketches written as Lean source (`sketch/SketchSamples/`) are planned and solved, and every
point and radius is compared with the exact value worked out by hand: a triangle from its three
sides (rational, with `√3`, with `√23`, and with the nested root `√(15 + 16√2)`), a plate with a
rounded corner, a slot whose straight sides touch both ends, and a chain of tangent arcs. The
choices of each sketch pick the branch: a wrong branch gives other coordinates. A choice about a
point that a step finds in one position only may lie on its boundary. A segment at 47.25° to the
`x` axis, a quarter of 189°, ends at the cosine and sine of 47.25°: the point is checked against
the cosine and sine of 9° written by hand, through the angle taken four times. Along a chain of
constructions the terms of the numbers double; the budget stops the solver past 32 terms. Importing
`SketchSamples.InKernel` has every build of this module evaluate the solver in Lean's kernel.
-/

namespace LeanTests.SketchSolve

open LeanKernel Sketch Sketch.Build
open LeanKernel.Solid (P2)
open LeanTests.Support (Check)

/-- The point `(x, y)`. -/
def pt (x y : Surd) : P2 := (x, y)

/-- The place of the entity named `name` in `s`. -/
def idOf (s : Sketch) (name : String) : Nat :=
  ((s.entities.zipIdx.find? fun (e, _) => e.name == name).map (·.2)).getD s.entities.length

/-- The values of a solved sketch as text, for a failure. -/
def shown (s : Sketch) (v : Values) : String :=
  ", ".intercalate <| s.entities.zipIdx.filterMap fun (e, i) =>
    match v.point? i, v.radius? i with
    | some p, _ => some s!"{e.name} = ({p.1}, {p.2})"
    | _, some r => some s!"radius of {e.name} = {r}"
    | _, _ => none

/-- One check that `s` solves, with each named point at its place and each named round entity
of its radius. -/
def solves (check : Check) (what : String) (s : Sketch) (points : List (String × P2))
    (radii : List (String × Surd) := []) : IO Unit :=
  match s.solve with
  | .error r => check s!"sketch: {what} solves exactly" false s!"refused: {r.message}"
  | .ok sol =>
    let v := sol.values
    let ok := points.all (fun (n, p) => (v.point? (idOf s n)).any (Exact.same · p)) &&
      radii.all fun (n, r) => (v.radius? (idOf s n)).any (· == r)
    check s!"sketch: {what} solves exactly" ok (shown s v)

/-- A triangle on the base `A = (0, 0)`, `B = (ab, 0)`, with `|AC| = ac`, `|BC| = bc` and `C`
north of `A`. -/
def triangle (ab bc ac : Surd) : Sketch := sketch do
  let a ← point "A"
  let b ← point "B"
  let c ← point "C"
  let base ← segment "AB" a b
  let _ ← segment "BC" b c
  let _ ← segment "CA" c a
  fix a 0 0
  horizontal base
  distance a b ab
  distance b c bc
  distance c a ac
  east b a
  north c a

/-- A strip of `n` triangles: each new corner is 1 from the corner two back and `1 + 1/(i + 2)`
from the last one, so each step brings a new square root and the terms double. -/
def strip (n : Nat) : Sketch := sketch do
  let p ← point "corner 0"
  let q ← point "corner 1"
  let base ← segment "base" p q
  fix p 0 0
  horizontal base
  distance p q 1
  east q p
  let mut a := p
  let mut b := q
  for i in [0:n] do
    let c ← point s!"corner {i + 2}"
    distance a c 1
    distance b c (1 + Surd.ofRat (1 / (i + 2 : Nat)))
    left c a b
    a := b
    b := c

/-- `A = (0, 0)` and `B = (1, 0)` fixed, and `C` at distance 1 from `A`, north of it, with `AC` at
`deg` degrees to `AB`: `C` is the cosine and sine of `deg`. -/
def atAngle (deg : Rat) : Sketch := sketch do
  let a ← point "A"
  let b ← point "B"
  let c ← point "C"
  let ab ← segment "AB" a b
  let ac ← segment "AC" a c
  fix a 0 0
  fix b 1 0
  distance a c 1
  angle ab ac deg
  north c a

/-- Whether `(x, y)` is the cosine and sine of 47.25°, checked without the sketcher's cosine and
sine: it lies on the unit circle, in the first quarter turn above the diagonal (between 45° and
90°), and the angle taken four times is 189°, whose cosine and sine are `-cos 9°` and `-sin 9°`,
with `cos 9° = (√(3 + √5) + √(5 - √5)) / 4` and `sin 9° = (√(3 + √5) - √(5 - √5)) / 4`. Of the
angles whose fourfold is 189°, only 47.25° lies between 45° and 90°. -/
def isCosSin4725 (x y : Surd) : Bool := Id.run do
  let some u := Exact.sqrt? (3 + root 5) | return false
  let some v := Exact.sqrt? (5 - root 5) | return false
  let (c2, s2) := (x * x - y * y, 2 * x * y)
  let (c4, s4) := (c2 * c2 - s2 * s2, 2 * c2 * s2)
  return x * x + y * y == 1 && x.sign > 0 && (y - x).sign > 0 &&
    c4 == -(u + v) * Surd.ofRat (1 / 4) && s4 == -(u - v) * Surd.ofRat (1 / 4)

/-- Whether a plan has a step that places two points together. -/
def hasTouch (s : Sketch) : Bool :=
  match s.plan with
  | .ok p => p.steps.any fun | .touch .. => true | _ => false
  | .error _ => false

/-- Runs the checks of this module, reporting each through `check`. -/
def run (check : Check) : IO Unit := do
  solves check "the sample triangle with sides 5, 3 and 4" SketchSamples.triangle
    [("A", pt 0 0), ("B", pt 5 0), ("C", pt (16 / 5 : Rat) (12 / 5 : Rat))]
  solves check "a triangle with sides 2, 2 and 2" (triangle 2 2 2)
    [("B", pt 2 0), ("C", pt 1 (root 3))]
  solves check "a triangle with sides 2, √3 and √2" (triangle 2 (root 3) (root 2))
    [("B", pt 2 0), ("C", pt (3 / 4 : Rat) (Surd.ofRat (1 / 4) * root 23))]
  -- sides 1, 3/2 and √2 + 1: C = (7/8 + √2, √(15 + 16√2)/8), a root nested in a root
  match (triangle 1 (3 / 2 : Rat) (root 2 + 1)).solve with
  | .error r =>
    check "sketch: a triangle with sides 1, 3/2 and √2 + 1 solves exactly" false r.message
  | .ok sol =>
    let ok := match sol.values.point? 2 with
      | some (x, y) =>
        x == Surd.ofRat (7 / 8) + root 2 && y * y == (15 + 16 * root 2) * Surd.ofRat (1 / 64) &&
          y.sign > 0 && y.depth == 1
      | none => false
    check "sketch: a triangle with sides 1, 3/2 and √2 + 1 solves exactly, with a nested root" ok
      (shown sol.sketch sol.values)
  solves check "the plate with a rounded corner" SketchSamples.filletedPlate
    [("A", pt 0 0), ("B", pt 40 0), ("P", pt 40 15), ("O", pt 35 15), ("Q", pt 35 20),
      ("D", pt 0 20)] [("fillet", 5)]
  solves check "the slot" SketchSamples.slot
    [("M", pt 0 0), ("N", pt 30 0), ("A", pt 30 (-5)), ("B", pt 30 5), ("C", pt 0 5),
      ("D", pt 0 (-5))] [("right end", 5), ("left end", 5)]
  check "sketch: the slot's sides are each placed as the line touching both ends"
    (hasTouch SketchSamples.slot) ""
  solves check "the chain of tangent arcs" SketchSamples.tangentChain
    [("A", pt 0 0), ("F", pt 60 0), ("E", pt 60 30), ("D", pt 40 30), ("N", pt 40 20),
      ("C", pt 30 20), ("M", pt 20 20), ("B", pt 20 10), ("G", pt 0 10)]
    [("upper arc", 10), ("lower arc", 10)]
  -- a choice whose sign is zero, about a point that its step finds in one position
  solves check "two lines crossing at P, with P east of a point above it"
    (sketch do
      let a ← point "A"
      let b ← point "B"
      let c ← point "C"
      let d ← point "D"
      let e ← point "E"
      let p ← point "P"
      let l1 ← line "first line" b c
      let l2 ← line "second line" d e
      fix a 0 5
      fix b 0 0
      fix c 1 0
      fix d 0 0
      fix e 0 1
      onLine p l1
      onLine p l2
      east p a) [("P", pt 0 0)]
  -- the budget on the size of numbers
  match (strip 6).solve with
  | .ok sol =>
    let terms := (sol.growth.map (·.terms)).foldl max 0
    check "sketch: a strip of six triangles solves, its last corner with 32 terms" (terms == 32)
      s!"{terms} terms"
  | .error r =>
    check "sketch: a strip of six triangles solves, its last corner with 32 terms" false r.message
  match (strip 7).solve with
  | .error r =>
    check "sketch: a strip of seven triangles is past the budget of 32 terms"
      (r.kind == .tooLarge && (r.message.splitOn "64 terms").length > 1) r.message
  | .ok _ =>
    check "sketch: a strip of seven triangles is past the budget of 32 terms" false "solved"
  match (strip 7).solve { terms := 64 } with
  | .ok _ => check "sketch: a larger budget solves the strip of seven triangles" true ""
  | .error r =>
    check "sketch: a larger budget solves the strip of seven triangles" false r.message
  -- a halved angle: 47.25° is a quarter of 189°
  let name := "sketch: a segment at 47.25° ends at the cosine and sine of 47.25°"
  match (atAngle (4725 / 100)).solve with
  | .ok sol =>
    match sol.values.point? (idOf (atAngle (4725 / 100)) "C") with
    | some (x, y) => check name (isCosSin4725 x y) s!"C = ({x}, {y})"
    | none => check name false "no point C"
  | .error r => check name false r.message

end LeanTests.SketchSolve
