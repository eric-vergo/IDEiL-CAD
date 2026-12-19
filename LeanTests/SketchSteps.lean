/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Sketch
import LeanTests.Support.Check

/-!
# The sketcher's construction steps

Run from `LeanTests/StubUnits.lean` (alone: `IDEIL_TEST_UNITS=LeanTests.SketchSteps.run`). Each
ruler-and-compass step of `Sketch.Exact` meets exact inputs whose answers are worked out by hand,
the degenerate ones included: lines that are parallel or one line, a line that misses or touches a
circle, circles that do not meet, that touch from outside and from inside, that are one circle;
the lines that touch two circles, and those from a point; a line moved sideways; the exact cosine
and sine of an angle, and the angles that have none; a square root denested, and the root of a
number too large to denest kept as a new root that squares back to the number.
-/

namespace LeanTests.SketchSteps

open LeanKernel Sketch.Exact
open LeanKernel.Solid (P2)
open LeanTests.Support (Check)

/-- The point `(x, y)`. -/
def pt (x y : Surd) : P2 := (x, y)

/-- Whether a step found exactly the points `want`, in that order. -/
def found (m : Meet) (want : List P2) : Bool :=
  match m with
  | .points ps => ps.length == want.length && (ps.zip want).all fun (p, q) => same p q
  | _ => false

/-- Whether a step found no point. -/
def foundNone : Meet → Bool
  | .none => true
  | _ => false

/-- Whether a step found that its two curves are one. -/
def foundWhole : Meet → Bool
  | .whole => true
  | _ => false

/-- What a step found, as text for a failure. -/
def text : Meet → String
  | .none => "none"
  | .whole => "whole"
  | .points ps => toString (ps.map fun p => s!"({p.1}, {p.2})")

/-- Whether the pairs found are exactly `want`, in any order. -/
def samePairs (got want : List (P2 × P2)) : Bool :=
  got.length == want.length &&
    want.all fun (a, b) => got.any fun (c, d) => same a c && same b d

/-- Runs the checks of this module, reporting each through `check`. -/
def run (check : Check) : IO Unit := do
  let m := fun (name : String) (got : Meet) (ok : Bool) =>
    check s!"sketch step: {name}" ok (text got)
  -- a line meets a line
  let g := lineLine (pt 0 0) (pt 1 0) (pt 2 (-1)) (pt 0 1)
  m "the x axis meets the vertical line x = 2 at (2, 0)" g (found g [pt 2 0])
  let g := lineLine (pt 0 0) (pt 1 0) (pt 0 1) (pt 2 0)
  m "two parallel lines do not meet" g (foundNone g)
  let g := lineLine (pt 0 0) (pt 1 0) (pt 3 0) (pt (-2) 0)
  m "one line twice is a whole line" g (foundWhole g)
  -- a line meets a circle
  let g := lineCircle (pt 0 0) (pt 1 0) (pt 0 0) 25
  m "the x axis meets the circle of radius 5 at (5, 0), then (-5, 0)" g
    (found g [pt 5 0, pt (-5) 0])
  let g := lineCircle (pt 0 5) (pt 1 0) (pt 0 0) 25
  m "the line y = 5 touches the circle of radius 5 at (0, 5)" g (found g [pt 0 5])
  let g := lineCircle (pt 0 6) (pt 1 0) (pt 0 0) 25
  m "the line y = 6 misses the circle of radius 5" g (foundNone g)
  let g := lineCircle (pt 0 0) (pt 1 1) (pt 0 0) 2
  m "the diagonal meets the circle of radius √2 at (1, 1), then (-1, -1)" g
    (found g [pt 1 1, pt (-1) (-1)])
  -- two circles meet
  let g := circleCircle (pt 0 0) 16 (pt 5 0) 9
  m "radius 4 about (0, 0) meets radius 3 about (5, 0) at (16/5, ±12/5), the left one first" g
    (found g [pt (16 / 5 : Rat) (12 / 5 : Rat), pt (16 / 5 : Rat) (-12 / 5 : Rat)])
  let g := circleCircle (pt 0 0) 4 (pt 2 0) 4
  m "two circles of radius 2, 2 apart, meet at (1, ±√3)" g
    (found g [pt 1 (root 3), pt 1 (-root 3)])
  let g := circleCircle (pt 0 0) 1 (pt 2 0) 1
  m "two circles of radius 1, 2 apart, touch from outside at (1, 0)" g (found g [pt 1 0])
  let g := circleCircle (pt 0 0) 4 (pt 1 0) 1
  m "radius 2 about (0, 0) and radius 1 about (1, 0) touch from inside at (2, 0)" g
    (found g [pt 2 0])
  let g := circleCircle (pt 0 0) 1 (pt 3 0) 1
  m "two circles of radius 1, 3 apart, do not meet" g (foundNone g)
  let g := circleCircle (pt 0 0) 25 (pt 1 0) 1
  m "a small circle inside a large one does not meet it" g (foundNone g)
  let g := circleCircle (pt 1 1) 9 (pt 1 1) 9
  m "one circle twice is a whole circle" g (foundWhole g)
  let g := circleCircle (pt 1 1) 9 (pt 1 1) 4
  m "two circles about one centre with two radii do not meet" g (foundNone g)
  -- a line moved sideways
  let off := fun (name : String) (got : Option P2) (want : P2) =>
    check s!"sketch step: {name}" (got.any (same · want))
      (toString ((got.map fun p => s!"({p.1}, {p.2})").getD "none"))
  off "the x axis moved 3 to its left passes through (0, 3)" (offset (pt 0 0) (pt 2 0) 3 true)
    (pt 0 3)
  off "the x axis moved 3 to its right passes through (0, -3)" (offset (pt 0 0) (pt 2 0) 3 false)
    (pt 0 (-3))
  off "the diagonal moved √2 to its left passes through (-1, 1)"
    (offset (pt 0 0) (pt 1 1) (root 2) true) (pt (-1) 1)
  -- the lines that touch two circles
  let t := touching (pt 0 0) 5 (pt 30 0) 5
  let r2 := root 2
  check "sketch step: two circles of radius 5, 30 apart, have four common tangents"
    (samePairs t [(pt 0 (-5), pt 30 (-5)), (pt 0 5, pt 30 5),
      (pt (5 / 3 : Rat) (-(10 / 3 : Rat) * r2), pt (85 / 3 : Rat) ((10 / 3 : Rat) * r2)),
      (pt (5 / 3 : Rat) ((10 / 3 : Rat) * r2), pt (85 / 3 : Rat) (-(10 / 3 : Rat) * r2))])
    (toString (t.map fun (a, b) => s!"({a.1}, {a.2})-({b.1}, {b.2})"))
  let t := touching (pt 0 0) 5 (pt 6 0) 5
  check "sketch step: two overlapping circles have only their two outer tangents" (t.length == 2)
    s!"{t.length} pairs"
  let t := touching (pt 0 0) 3 (pt 5 0) 0
  check "sketch step: the tangents from (5, 0) to the circle of radius 3 touch it at (9/5, ±12/5)"
    (samePairs t [(pt (9 / 5 : Rat) (-12 / 5 : Rat), pt 5 0),
      (pt (9 / 5 : Rat) (12 / 5 : Rat), pt 5 0)])
    (toString (t.map fun (a, b) => s!"({a.1}, {a.2})-({b.1}, {b.2})"))
  check "sketch step: a point inside a circle has no tangent through it"
    (touching (pt 0 0) 3 (pt 1 0) 0).isEmpty ""
  -- exact angles
  let cs := fun (deg : Rat) (want : Option P2) =>
    let got := cosSin deg
    check s!"sketch step: the cosine and sine of {deg}°"
      (match got, want with
       | some g, some w => same g w
       | none, none => true
       | _, _ => false)
      ((got.map fun p => s!"({p.1}, {p.2})").getD "none")
  let h : Surd := Surd.ofRat (1 / 2)
  cs 0 (some (pt 1 0))
  cs 90 (some (pt 0 1))
  cs 30 (some (pt (root 3 * h) h))
  cs 45 (some (pt (root 2 * h) (root 2 * h)))
  cs 135 (some (pt (-(root 2 * h)) (root 2 * h)))
  cs 270 (some (pt 0 (-1)))
  cs (-90) (some (pt 0 (-1)))
  cs 1 none
  let c3 := cosSin 3
  check "sketch step: the cosine and sine of 3° are exact and on the unit circle"
    (c3.any fun (c, s) => c * c + s * s == 1) ""
  -- square roots: denested up to `denestTerms` terms, kept as a new root past it
  let r := sqrt? (3 + 2 * root 2)
  check "sketch step: the square root of 3 + 2√2 is 1 + √2" (r.any (· == 1 + root 2))
    (toString r)
  let nine : Surd := [2, 3, 5, 7, 11, 13, 17, 19].foldl (fun x p => x + root p) 1
  let r := sqrt? (2 * nine)
  check "sketch step: the square root of a number of 9 terms squares back to it, in checked form"
    (nine.parts.length == 9 && r.any fun r => r * r == 2 * nine && r.sign > 0 && Sketch.fits r)
    (toString r)
  check "sketch step: a number of 9 terms below zero has no square root" (sqrt? (-nine)).isNone
    ""

end LeanTests.SketchSteps
