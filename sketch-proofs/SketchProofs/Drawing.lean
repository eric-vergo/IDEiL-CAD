/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Proofs.Degrees
import Sketch

/-!
# What a sketch says over the real numbers

A drawing puts each point of a sketch in the real plane and gives each circle and arc a real radius.
This file says when a drawing satisfies a sketch. It uses real numbers only: no exact number of
leancad is compared here, a dimension of the sketch enters as the real number it denotes
(`LeanKernel.Surd.val`), and an angle as its real cosine and sine.

`Sketch.Satisfies` has four parts.

* Every constraint holds, those that the arcs imply included. "On" and "tangent to" a segment mean
  the whole line through it, and "on" and "tangent to" an arc mean its whole circle; which of the
  two ways the arc runs from its start to its stop is not part of the meaning. An angle between
  two lines or segments is one up to a half turn. Two circles that touch are two circles.
* Every choice holds: its point is strictly on the side the choice names. The choices listed in
  `moot` may also have their point on the boundary.
* No line, segment or arc has its two points at one place.
* Every radius is above zero.

The last two are part of the meaning, not extra assumptions about a proof. With them left out, a
line whose two points coincide would be at every distance from every point.

## Main definitions

* `Sketch.Drawing`: a position for each point and a radius for each circle and arc.
* `Sketch.Constraint.Holds`: a constraint, as a statement about a drawing.
* `Sketch.Choice.side`: the real number that a choice asks to be positive.
* `Sketch.Satisfies`: a drawing satisfies a sketch.
* `Sketch.Values.drawing`: the drawing that the exact values of a solution denote.
* `Sketch.Agree`: two drawings place every point and size every circle and arc of a sketch alike.
-/

namespace Sketch

open LeanKernel

namespace Plane

/-- The dot product of two vectors. -/
def dot (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2

/-- The cross product of two vectors: positive when `v` points to the left of `u`, and zero exactly
when the two are parallel or one is zero. -/
def cross (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- The Euclidean length of a vector. (The norm of `ℝ × ℝ` in Mathlib is the larger of the two
absolute values.) -/
noncomputable def length (u : ℝ × ℝ) : ℝ := √(dot u u)

/-- The Euclidean distance between two points. -/
noncomputable def distance (p q : ℝ × ℝ) : ℝ := length (q - p)

/-- The vector `u` turned counter-clockwise by the angle `θ`, in radians. -/
noncomputable def rotate (θ : ℝ) (u : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos θ * u.1 - Real.sin θ * u.2, Real.sin θ * u.1 + Real.cos θ * u.2)

/-- The point `x` is on the line through the two points `a` and `b`. -/
def OnLine (x a b : ℝ × ℝ) : Prop := cross (b - a) (x - a) = 0

/-- The distance from the point `x` to the line through the two points `a` and `b`. -/
noncomputable def distLine (x a b : ℝ × ℝ) : ℝ := |cross (b - a) (x - a)| / distance a b

end Plane

open Plane

/-- A drawing of a sketch: a position for each point and a radius for each circle and arc, by place
in the sketch's list of entities. What it says at the place of another kind of entity, or past the
end of the list, has no meaning. -/
structure Drawing where
  /-- The position of the point at a place. -/
  point : ℕ → ℝ × ℝ
  /-- The radius of the circle or arc at a place. -/
  radius : ℕ → ℝ

/-- The entity at place `l` is the line or the segment from the point `a` to the point `b`. -/
def Ends (s : Sketch) (l a b : ℕ) : Prop := (s.entity? l).bind Entity.ends? = some (a, b)

/-- The entity at place `o` is a circle or an arc about the point `c`. -/
def Centre (s : Sketch) (o c : ℕ) : Prop := (s.entity? o).bind Entity.centre? = some c

/-- The line through the straight entity `l` touches the whole circle of the round entity `o`: the
centre is at the distance of one radius from the line. -/
def TouchesLine (s : Sketch) (d : Drawing) (l o : ℕ) : Prop :=
  ∃ a b c, s.Ends l a b ∧ s.Centre o c ∧
    distLine (d.point c) (d.point a) (d.point b) = d.radius o

/-- The whole circles of the round entities `o` and `o'` touch, and are two circles: the distance
between the centres is the sum of the radii, or their difference when one circle is `inner` to the
other. -/
def TouchesCircle (s : Sketch) (d : Drawing) (o o' : ℕ) (inner : Bool) : Prop :=
  ∃ c c', s.Centre o c ∧ s.Centre o' c' ∧
    distance (d.point c) (d.point c') =
      (if inner then |d.radius o - d.radius o'| else d.radius o + d.radius o') ∧
    (d.point c ≠ d.point c' ∨ d.radius o ≠ d.radius o')

/-- A constraint of the sketch `s`, as a statement about the drawing `d`.

* `fixed p x y`: the point is at `(x, y)`.
* `coincident p q`: the two points are at one place.
* `distance p q r`: the distance from `p` to the point `q`, or to the whole line through the line
  or segment `q`, is `r`.
* `radius o r`: the radius is `r`.
* `angle l m a`: the direction of `m` is parallel to that of `l` turned counter-clockwise by `a`
  degrees. This is an angle up to a half turn: `m` may point either way along its line.
* `parallel l m`, `perpendicular l m`: the directions are parallel, or at a right angle.
* `horizontal l`, `vertical l`: the two points have one `y`, or one `x`.
* `equal a b`: two lines or segments have one length between their points, or two circles or arcs
  have one radius.
* `onObject p o`: the point is on the whole line through the line or segment `o`, or on the whole
  circle of the circle or arc `o`.
* `tangent a b inner`: a line or segment and a circle or arc, in either order, touch as
  `TouchesLine` says, or two circles or arcs as `TouchesCircle` says. -/
def Constraint.Holds (s : Sketch) (d : Drawing) : Constraint → Prop
  | .fixed p x y => d.point p = (x.val, y.val)
  | .coincident p q => d.point p = d.point q
  | .distance p q r =>
    if s.isPoint q then Plane.distance (d.point p) (d.point q) = r.val
    else ∃ a b, s.Ends q a b ∧ distLine (d.point p) (d.point a) (d.point b) = r.val
  | .radius o r => d.radius o = r.val
  | .angle l m a => ∃ p q p' q', s.Ends l p q ∧ s.Ends m p' q' ∧
    cross (rotate (a * Real.pi / 180) (d.point q - d.point p)) (d.point q' - d.point p') = 0
  | .parallel l m => ∃ p q p' q', s.Ends l p q ∧ s.Ends m p' q' ∧
    cross (d.point q - d.point p) (d.point q' - d.point p') = 0
  | .perpendicular l m => ∃ p q p' q', s.Ends l p q ∧ s.Ends m p' q' ∧
    dot (d.point q - d.point p) (d.point q' - d.point p') = 0
  | .horizontal l => ∃ p q, s.Ends l p q ∧ (d.point p).2 = (d.point q).2
  | .vertical l => ∃ p q, s.Ends l p q ∧ (d.point p).1 = (d.point q).1
  | .equal a b =>
    if s.isStraight a then ∃ p q p' q', s.Ends a p q ∧ s.Ends b p' q' ∧
      Plane.distance (d.point p) (d.point q) = Plane.distance (d.point p') (d.point q')
    else d.radius a = d.radius b
  | .onObject p o =>
    if s.isStraight o then ∃ a b, s.Ends o a b ∧ OnLine (d.point p) (d.point a) (d.point b)
    else ∃ c, s.Centre o c ∧ Plane.distance (d.point c) (d.point p) = d.radius o
  | .tangent a b inner =>
    if s.isRound a && s.isRound b then s.TouchesCircle d a b inner
    else if s.isStraight a then s.TouchesLine d a b
    else s.TouchesLine d b a

/-- The real number that a choice asks to be positive. For `left` and `right` it is twice the signed
area of the triangle of the three points. For `ahead` and `behind` it is the dot product with the
direction from `a` to `b`. For the others it is a difference of coordinates. -/
def Choice.side (d : Drawing) : Choice → ℝ
  | .left p a b => cross (d.point b - d.point a) (d.point p - d.point a)
  | .right p a b => -cross (d.point b - d.point a) (d.point p - d.point a)
  | .ahead p a b => dot (d.point p - d.point a) (d.point b - d.point a)
  | .behind p a b => -dot (d.point p - d.point a) (d.point b - d.point a)
  | .east p a => (d.point p).1 - (d.point a).1
  | .west p a => (d.point a).1 - (d.point p).1
  | .north p a => (d.point p).2 - (d.point a).2
  | .south p a => (d.point a).2 - (d.point p).2

/-- The drawing `d` satisfies the sketch `s`, where the choices at the places `moot` may be on their
boundary. See the head of this file for what each part means. -/
structure Satisfies (s : Sketch) (moot : List ℕ) (d : Drawing) : Prop where
  /-- Every constraint holds: those written in the sketch, and that the start and the stop of each
  arc are on its circle. -/
  constraints : ∀ c ∈ s.all, c.Holds s d
  /-- Every choice holds, strictly unless its place is in `moot`. -/
  choices : ∀ j c, s.choices[j]? = some c → 0 < c.side d ∨ j ∈ moot ∧ c.side d = 0
  /-- The two points of a line or a segment are at two places. -/
  ends_ne : ∀ l a b, s.Ends l a b → d.point a ≠ d.point b
  /-- The start and the stop of an arc are at two places. -/
  arc_ne : ∀ (i : ℕ) (n : String) (c a b : ℕ) (ccw : Bool),
    s.entity? i = some (.arc n c a b ccw) → d.point a ≠ d.point b
  /-- Every radius is above zero. -/
  radius_pos : ∀ o c, s.Centre o c → 0 < d.radius o

/-- The drawing that the exact values denote. A missing value is read as zero. -/
noncomputable def Values.drawing (v : Values) : Drawing where
  point i := ((v.point? i).map fun p => (p.1.val, p.2.val)).getD 0
  radius i := ((v.radius? i).map (·.val)).getD 0

/-- The two drawings are one drawing of the sketch `s`: each point is at one place in both, and each
circle and arc has one radius in both. -/
def Agree (s : Sketch) (d e : Drawing) : Prop :=
  (∀ i, s.isPoint i → d.point i = e.point i) ∧ ∀ i, s.isRound i → d.radius i = e.radius i

end Sketch
