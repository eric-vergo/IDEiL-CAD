/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import LeanKernel.Ops

/-!
# Exact construction steps

The ruler-and-compass steps of the sketcher, in leancad's exact numbers (`LeanKernel.Surd`): a
line meets a line, a line meets a circle, two circles meet, the two lines at a distance from a
line, the lines that touch two circles, and a direction turned by an angle. Each step gives every
position it finds, or says why it finds none, so that the solver can pick one by the sketch's
choices. A square root is taken with `Surd.root?`, which first tries to write it with the roots
already in the number (`Surd.sqrt?`) and only then keeps a new nested root; for a number of more
than `denestTerms` terms, whose search would take too long, the new root is kept at once.

A line is a point on it and a direction along it; a circle is its centre and the square of its
radius, so that no root is needed to write it.

## Main definitions

* `Sketch.Exact.Meet`: what a step finds.
* `Sketch.Exact.lineLine`, `Sketch.Exact.lineCircle`, `Sketch.Exact.circleCircle`: the meeting
  points.
* `Sketch.Exact.offset`: a line moved sideways by a distance.
* `Sketch.Exact.touching`: the points where a line touches two circles.
* `Sketch.Exact.cosSin`: the exact cosine and sine of an angle in degrees, where there is one.
-/

namespace Sketch.Exact

open LeanKernel
open LeanKernel.Solid (P2)

/-- The sum of two vectors. -/
def add (p q : P2) : P2 := (p.1 + q.1, p.2 + q.2)

/-- The difference `p - q` of two vectors. -/
def sub (p q : P2) : P2 := (p.1 - q.1, p.2 - q.2)

/-- The vector `p` scaled by `k`. -/
def scale (k : Surd) (p : P2) : P2 := (k * p.1, k * p.2)

/-- The dot product. -/
def dot (p q : P2) : Surd := p.1 * q.1 + p.2 * q.2

/-- The cross product `p.1 q.2 - p.2 q.1`: positive when `q` turns left from `p`. -/
def cross (p q : P2) : Surd := p.1 * q.2 - p.2 * q.1

/-- The vector turned a quarter turn counter-clockwise. -/
def perp (p : P2) : P2 := (-p.2, p.1)

/-- The square of the length of a vector. -/
def norm2 (p : P2) : Surd := dot p p

/-- Whether two points are one point, as numbers (not as they are written). -/
def same (p q : P2) : Bool := p.1 == q.1 && p.2 == q.2

/-- Whether a vector is zero. -/
def isZero (p : P2) : Bool := p.1.isZero && p.2.isZero

/-- The most terms of a number whose square root is first sought among the numbers written with
the roots already in it (`LeanKernel.Surd.root?`). That search takes time that grows steeply with
the terms (compiled, about 0.1 s for 8 terms and 30 s for 15 terms that do not denest); the root of
a number with more terms is kept as a new root at once. -/
def denestTerms : Nat := 8

/-- The square root of a number that is not below zero, or `none` when it is below zero. A number
of at most `denestTerms` terms has its root written with the roots already in it where leancad
finds such a form; any other root is kept as a new root, `√c · √(x / c)` with `c` the rational
that divides the number's terms, as `LeanKernel.Surd.root?` keeps it. -/
def sqrt? (x : Surd) : Option Surd :=
  if x.parts.length ≤ denestTerms then x.root? else
  match x.sign with
  | 0 => some 0
  | 1 => do
    let c := x.content
    return .ext 0 (← Surd.sqrtRat? c) (x * Surd.ofRat c⁻¹)
  | _ => none

/-- What a construction step finds: no point, one point, two points, or a whole curve of points
(the two lines, or the two circles, are one). -/
inductive Meet where
  /-- No point. -/
  | none
  /-- The points found, one or two, distinct. -/
  | points (ps : List P2)
  /-- The two curves are one: every point of them meets. -/
  | whole
deriving Inhabited

/-- Where the line through `p` along `u` meets the line through `q` along `v`. Neither
direction is zero. -/
def lineLine (p u q v : P2) : Meet :=
  let det := cross u v
  if det.isZero then
    if (cross u (sub q p)).isZero then .whole else .none
  else
    let t := cross (sub q p) v / det
    .points [add p (scale t u)]

/-- Where the line through `p` along `u` meets the circle about `c` whose radius squared is
`r2`. The direction is not zero. Of two points, the first is the one further along `u`. -/
def lineCircle (p u c : P2) (r2 : Surd) : Meet :=
  -- The points are `p + t u` with `a t² + 2 b t + k = 0`.
  let w := sub p c
  let a := norm2 u
  let b := dot u w
  let k := norm2 w - r2
  let disc := b * b - a * k
  match disc.sign with
  | 0 => .points [add p (scale (-b / a) u)]
  | 1 =>
    match sqrt? disc with
    | some r => .points [add p (scale ((r - b) / a) u), add p (scale ((-r - b) / a) u)]
    | none => .none
  | _ => .none

/-- Where the circle about `c` with radius squared `r2` meets the circle about `d` with radius
squared `s2`. Of two points, the first is to the left of the line from `c` to `d`. -/
def circleCircle (c : P2) (r2 : Surd) (d : P2) (s2 : Surd) : Meet :=
  let e := sub d c
  let dd := norm2 e
  if dd.isZero then
    if (r2 - s2).isZero then .whole else .none
  else
    -- The points are `c + a e ± k perp e`.
    let a := (dd + r2 - s2) / (2 * dd)
    let h2 := r2 - a * a * dd
    let foot := add c (scale a e)
    match h2.sign with
    | 0 => .points [foot]
    | 1 =>
      match sqrt? (h2 / dd) with
      | some k => .points [add foot (scale k (perp e)), add foot (scale (-k) (perp e))]
      | none => .none
    | _ => .none

/-- The line through `p` along `u` moved sideways by the distance `d`: to its left when
`left`, else to its right. It is `none` when the root of the squared length of `u` cannot be
taken (never, for a direction that is not zero). -/
def offset (p u : P2) (d : Surd) (left : Bool) : Option P2 := do
  let n ← sqrt? (norm2 u)
  let k := if left then d / n else -(d / n)
  return add p (scale k (perp u))

/-- The points where a line touches both the circle about `c` with radius `r` and the circle
about `d` with radius `s`, one pair for each such line: the point on the first circle, then the
point on the second. A radius of zero is a point the line passes through. The lines are those that
leave both circles on one side (outer) and, when `s` is not zero, those that pass between them
(inner).

A line `n · x = k` with `|n| = 1` touches the first circle with `n · c - k = r`, and the second
with `n · d - k = ± s`. So `n · (d - c) = ± s - r = α`, and `n = (α e + β perp e) / |e|²` with
`e = d - c` and `β = ± √(|e|² - α²)`. The points are `c - r n` and `d ∓ s n`. -/
def touching (c : P2) (r : Surd) (d : P2) (s : Surd) : List (P2 × P2) :=
  let e := sub d c
  let dd := norm2 e
  if dd.isZero then [] else
  let signs : List Surd := if s.isZero then [1] else [1, -1]
  signs.flatMap fun σ =>
    let α := σ * s - r
    let rest := dd - α * α
    let pair := fun (β : Surd) =>
      let n := scale (1 / dd) (add (scale α e) (scale β (perp e)))
      (sub c (scale r n), sub d (scale (σ * s) n))
    match rest.sign with
    | 0 => [pair 0]
    | 1 => match sqrt? rest with
      | some β => [pair β, pair (-β)]
      | none => []
    | _ => []

/-- The exact cosine and sine of `degrees`, where they can be written with square roots: for
the whole multiples of 3° halved any number of times (`LeanKernel.rooted`, then quarter turns).
It is `none` for any other angle, which has no exact value here. -/
def cosSin (degrees : Rat) : Option (Surd × Surd) := do
  let quarters := (degrees / 90).floor
  let (c, s) ← rooted (degrees - 90 * quarters)
  return match quarters % 4 with
    | 0 => (c, s)
    | 1 => (-s, c)
    | 2 => (-c, -s)
    | _ => (s, -c)

/-- The vector `u` turned counter-clockwise by `degrees`, or `none` when the angle has no
exact cosine and sine (`cosSin`). -/
def turn (u : P2) (degrees : Rat) : Option P2 := do
  let (c, s) ← cosSin degrees
  return (c * u.1 - s * u.2, s * u.1 + c * u.2)

end Sketch.Exact
