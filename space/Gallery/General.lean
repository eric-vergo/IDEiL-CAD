/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Proofs.Assembly.Motions
import Proofs.Assembly.Rings
import Proofs.Assembly.Slides
import Proofs.Assembly.Tolerance
import Proofs.Assembly.Turning
import Proofs.Classic.Archimedes
import Proofs.Classic.CrossedCylinders
import Proofs.Classic.DrawnCircle
import Proofs.Classic.Napkin
import Proofs.Classic.Pappus
import Proofs.ConvexTest
import Proofs.Split.Chain
import Proofs.TurnedOutline

/-!
# The general theorems behind the parts

The theorems of leancad's proofs that the parts of the other files use, and those that say the same
of every part of a kind. Each is stated here once more in full and closed by the theorem of the
proofs. When a theorem there says less than it did, this file does not build. A change of a
definition that a statement uses is found by the digests in `gallery.txt`.

`Fit` says of a number of the kernel that it is well formed. `val` is the real number that it stands
for.
-/

open LeanKernel Solid Assembly Classic Metric Set MeasureTheory Shapes

namespace Gallery.General

/-! ### What shape a part has -/

/-- If a part passes the test `isTorus`, the kernel accepts it, it is a solid torus, and its surface
is a torus. -/
theorem torus {part : Res Solid} (h : part.toOption.any isTorus = true) :
    ∃ s, part = .ok s ∧ s.no = none ∧ Nonempty (s.regular ≃ₜ closedBall (0 : ℂ) 1 × Circle) ∧
      Nonempty (frontier s.regular ≃ₜ Circle × Circle) :=
  torus_of_isTorus h

/-- If a part passes the test `isTorus`, its solid is a round solid torus: the points at most `r`
from a circle of radius `R`, with `r < R`. -/
theorem roundTorus {part : Res Solid} (h : part.toOption.any isTorus = true) :
    ∃ s, part = .ok s ∧ s.no = none ∧ ∃ (c a : Space) (R r : ℝ), a ≠ 0 ∧ 0 < r ∧ r < R ∧
      s.regular = solidTorus c a R r :=
  solidTorus_of_isTorus h

/-- A whole circle that the kernel accepts, revolved about the z axis, is a solid torus, and its
surface a torus, exactly when the radius is less than the distance of the center from the axis. -/
theorem revolvedCircle (a c : Solid.P2) (ccw : Bool) (s : Solid) (a1 : a.1.Fit) (a2 : a.2.Fit)
    (c1 : c.1.Fit) (c2 : c.2.Fit) (ok : revolvePath a [.arc c ccw a] = .ok s) :
    0 < Spec.radius c a ∧ Spec.radius c a ≤ c.1.val ∧
      s.regular = revolved (disc (Spec.pt2 c) (Spec.radius c a)) ∧
      (Nonempty (s.regular ≃ₜ closedBall (0 : ℂ) 1 × Circle) ↔ Spec.radius c a < c.1.val) ∧
      (Nonempty (frontier s.regular ≃ₜ Circle × Circle) ↔ Spec.radius c a < c.1.val) :=
  Spec.revolvedCircle_holds a c ccw s a1 a2 c1 c2 ok

/-- If a part passes the test `isConvex`, the kernel accepts it, it is a ball, and its surface is a
sphere. -/
theorem ball {part : Res Solid} (h : part.toOption.any isConvex = true) :
    ∃ s, part = .ok s ∧ s.no = none ∧ Nonempty (s.regular ≃ₜ closedBall (0 : Space) 1) ∧
      Nonempty (frontier s.regular ≃ₜ sphere (0 : Space) 1) :=
  ball_of_isConvex h

/-- If the kernel accepts an outline and finds it to be one convex polygon with all corners off the
axis, the revolved solid is a solid torus, and its surface a torus. -/
theorem convexOutline {l : List Solid.P2} (h : convexMissesAxis l = true) :
    ∃ s, (.ok (revolve l) : Res Solid) = .ok s ∧ s.no = none ∧
      Nonempty (s.regular ≃ₜ closedBall (0 : ℂ) 1 × Circle) ∧
      Nonempty (frontier s.regular ≃ₜ Circle × Circle) :=
  torus_of_convex_outline h

/-- A part that passes `isTorus` and one that passes `isConvex` are both accepted; neither the
solids nor their surfaces are homeomorphic. -/
theorem ringIsNoBall {ring body : Res Solid} (h : ring.toOption.any isTorus = true)
    (k : body.toOption.any isConvex = true) :
    ∃ s t, ring = .ok s ∧ body = .ok t ∧ s.no = none ∧ t.no = none ∧
      IsEmpty (s.regular ≃ₜ t.regular) ∧ IsEmpty (frontier s.regular ≃ₜ frontier t.regular) :=
  no_homeomorph_of_isTorus h k

/-! ### Parts that fit and move -/

/-- A bar in the middle of a square window is clear of it as drawn just when both sides are less
than the window's. It touches the window at no angle just when its diagonal is. -/
theorem barInWindow (a b l h W T w : Surd) (fa : a.Fit) (fb : b.Fit) (fl : l.Fit) (fh : h.Fit)
    (fW : W.Fit) (fT : T.Fit) (fw : w.Fit) (a0 : 0 < a.val) (b0 : 0 < b.val) (lh : l.val < h.val)
    (lT : l.val ≤ T.val) (h0 : 0 ≤ h.val) (T0 : 0 < T.val) (w0 : 0 < w.val) (wW : w.val < W.val) :
    let bar := (block (vec (-a) (-b) l) (vec a b h)).regular
    let window := (windowPlate W T w).regular
    (Disjoint bar window ↔ a.val < w.val ∧ b.val < w.val) ∧
      ((∀ θ, Disjoint (turn 0 (vec 0 0 1).toSpace θ '' bar) window) ↔
        a.val ^ 2 + b.val ^ 2 < w.val ^ 2) :=
  barInWindow_holds a b l h W T w fa fb fl fh fW fT fw a0 b0 lh lT h0 T0 w0 wW

/-- A square peg can be held so that a push along the axis of a round hole takes it through just
when the diagonal of its square end, or that of one of its long sides, is at most the diameter of
the hole. -/
theorem squarePegStraight (a L W T r : Surd) (fa : a.Fit) (fL : L.Fit) (fW : W.Fit) (fT : T.Fit)
    (fr : r.Fit) (a0 : 0 < a.val) (L0 : 0 < L.val) (T0 : 0 < T.val) (r0 : 0 < r.val)
    (rW : r.val < W.val) :
    let peg := (block (vec 0 0 0) (vec a a L)).regular
    let plate := (boredPlate W T r).regular
    let hole := (cylinder (vec 0 0 (-1)) (vec 0 0 (T + 1)) r).regular
    (∃ g, SlidesThrough g T.val peg plate hole) ↔
      a.val ^ 2 ≤ 2 * r.val ^ 2 ∨ a.val ^ 2 + L.val ^ 2 ≤ (2 * r.val) ^ 2 :=
  squarePegStraight_holds a L W T r fa fL fW fT fr a0 L0 T0 r0 rW

/-- A round peg can be held so that a push along the axis of a square hole takes it through just
when its radius is at most half the width of the hole, or its diameter and its length together are
at most the diagonal of the hole. -/
theorem roundPegStraight (r L W T b : Surd) (fr : r.Fit) (fL : L.Fit) (fW : W.Fit) (fT : T.Fit)
    (fb : b.Fit) (r0 : 0 < r.val) (L0 : 0 < L.val) (T0 : 0 < T.val) (b0 : 0 < b.val)
    (bW : b.val < W.val) :
    let peg := (cylinder (vec 0 0 0) (vec 0 0 L) r).regular
    let plate := (windowPlate W T b).regular
    let hole := (block (vec (-b) (-b) (-1)) (vec b b (T + 1))).regular
    (∃ g, SlidesThrough g T.val peg plate hole) ↔
      r.val ≤ b.val ∨ 2 * r.val + L.val ≤ 2 * √2 * b.val :=
  roundPegStraight_holds r L W T b fr fL fW fT fb r0 L0 T0 b0 bW

/-- Some motion takes a square peg through a round hole when the diagonal of its square end, or that
of one of its long sides, is at most the diameter of the hole. If the peg is at least as long as it
is wide, a motion takes it through only in the first of these cases. The peg may turn, tilt and move
sideways on the way. -/
theorem squarePegMotion (a L W T r : Surd) (fa : a.Fit) (fL : L.Fit) (fW : W.Fit) (fT : T.Fit)
    (fr : r.Fit) (a0 : 0 < a.val) (L0 : 0 < L.val) (T0 : 0 < T.val) (r0 : 0 < r.val)
    (rW : r.val < W.val) :
    let peg := (block (vec 0 0 0) (vec a a L)).regular
    let plate := (boredPlate W T r).regular
    let hole := (cylinder (vec 0 0 (-1)) (vec 0 0 (T + 1)) r).regular
    (a.val ^ 2 ≤ 2 * r.val ^ 2 ∨ a.val ^ 2 + L.val ^ 2 ≤ (2 * r.val) ^ 2 →
        MovesThrough T.val peg plate hole) ∧
      (a.val ≤ L.val → (MovesThrough T.val peg plate hole ↔ a.val ^ 2 ≤ 2 * r.val ^ 2)) :=
  squarePegMotion_holds a L W T r fa fL fW fT fr a0 L0 T0 r0 rW

/-- Some motion takes a round peg through a square hole when its radius is at most half the width of
the hole, or its diameter and its length together are at most the diagonal of the hole. If the peg
is at least as long as it is wide, a motion takes it through only in the first of these cases. The
peg may turn, tilt and move sideways on the way. -/
theorem roundPegMotion (r L W T b : Surd) (fr : r.Fit) (fL : L.Fit) (fW : W.Fit) (fT : T.Fit)
    (fb : b.Fit) (r0 : 0 < r.val) (L0 : 0 < L.val) (T0 : 0 < T.val) (b0 : 0 < b.val)
    (bW : b.val < W.val) :
    let peg := (cylinder (vec 0 0 0) (vec 0 0 L) r).regular
    let plate := (windowPlate W T b).regular
    let hole := (block (vec (-b) (-b) (-1)) (vec b b (T + 1))).regular
    (r.val ≤ b.val ∨ 2 * r.val + L.val ≤ 2 * √2 * b.val → MovesThrough T.val peg plate hole) ∧
      (2 * r.val ≤ L.val → (MovesThrough T.val peg plate hole ↔ r.val ≤ b.val)) :=
  roundPegMotion_holds r L W T b fr fL fW fT fb r0 L0 T0 b0 bW

/-- Two equal round rings, each through the hole of the other, do not overlap; with one held still,
no continuous rigid motion of the other, without overlap, ever brings a plane between them. -/
theorem chainLink (R r : Surd) (fR : R.Fit) (fr : r.Fit) (r0 : 0 < r.val)
    (rR : 2 * r.val ≤ R.val) :
    let first := (ring (vec 0 0 0) (vec 0 0 1) R r).regular
    let second := (ring (vec R 0 0) (vec 0 1 0) R r).regular
    Disjoint (interior first) (interior second) ∧
      ∀ g : unitInterval → (Space ≃ᵃⁱ[ℝ] Space),
        Continuous (fun q : unitInterval × Space => g q.1 q.2) → (∀ x, g 0 x = x) →
        (∀ t, Disjoint (interior first) (interior (g t '' second))) →
        ∀ t, ¬ Separated first (g t '' second) :=
  chainLink_holds R r fR fr r0 rR

/-- Two round rings of any sizes, in any linked position, the first held still: the second may be
moved, bent, stretched and squeezed continuously, and as long as it does not touch the first, there
is never a plane between them. -/
theorem hookedRings (c a c' a' : P3) (R r R' r' : Surd) (fc : c.Fit) (fa : a.Fit) (fc' : c'.Fit)
    (fa' : a'.Fit) (fR : R.Fit) (fr : r.Fit) (fR' : R'.Fit) (fr' : r'.Fit) (a0 : a.toSpace ≠ 0)
    (a0' : a'.toSpace ≠ 0) (R0 : 0 < R.val) (r0 : 0 < r.val) (R0' : 0 < R'.val) (r0' : 0 < r'.val)
    (hooked : Hooked c.toSpace a.toSpace R.val c'.toSpace a'.toSpace R'.val) :
    let first := (ring c a R r).regular
    let second := (ring c' a' R' r').regular
    ∀ f : unitInterval → Space → Space, Continuous (fun q : unitInterval × Space => f q.1 q.2) →
      (∀ x, f 0 x = x) → (∀ t, Disjoint first (f t '' second)) →
      ∀ t, ¬ Separated first (f t '' second) :=
  hookedRings_holds c a c' a' R r R' r' fc fa fc' fa' fR fr fR' fr' a0 a0' R0 r0 R0' r0' hooked

/-- A shaft and a hole of any real sizes in their tolerances go together with a gap of at least `g`
just when the largest shaft and the smallest hole do. -/
theorem fitWithinTolerance (s₀ s₁ b₀ b₁ g L W T : ℝ) (s0 : 0 < s₀) (ss : s₀ ≤ s₁) (b0 : 0 < b₀)
    (bb : b₀ ≤ b₁) (g0 : 0 ≤ g) (L0 : 0 < L) (T0 : 0 < T) (bW : b₁ / 2 < W) :
    s₁ + 2 * g ≤ b₀ ↔ ∀ s ∈ Icc s₀ s₁, ∀ b ∈ Icc b₀ b₁, ∀ z : ℝ,
      Disjoint (interior (shaft s L z)) (interior (holed W T b)) ∧
        ∀ x ∈ shaft s L z, ∀ y ∈ holed W T b, g ≤ dist x y :=
  fitWithinTolerance_holds s₀ s₁ b₀ b₁ g L W T s0 ss b0 bb g0 L0 T0 bW

/-! ### The classic volumes -/

/-- Drill a ball right through its center. What is left is `2 √(R² - r²)` high, and its volume is `π
/ 6` times the cube of that height. -/
theorem napkinRing (c p q : P3) (R r : Surd) (fc : c.Fit) (fp : p.Fit) (fq : q.Fit) (fR : R.Fit)
    (fr : r.Fit) (r0 : 0 < r.val) (rR : r.val < R.val)
    (hc : c.toSpace ∈ segment ℝ p.toSpace q.toSpace) (hp : R.val ≤ dist p.toSpace c.toSpace)
    (hq : R.val ≤ dist q.toSpace c.toSpace) :
    let s := (Solid.ball c R \ cylinder p q r).regular
    let h := heightAlong (q.toSpace - p.toSpace) s
    h = 2 * √(R.val ^ 2 - r.val ^ 2) ∧ volume s = ENNReal.ofReal (Real.pi / 6 * h ^ 3) :=
  napkinRing_holds c p q R r fc fp fq fR fr r0 rR hc hp hq

/-- A cone, a ball and a cylinder that are equally wide and high have volumes as 1 to 2 to 3, and
the first two lie in the third. -/
theorem archimedes (c p q : P3) (r : Surd) (fc : c.Fit) (fp : p.Fit) (fq : q.Fit) (fr : r.Fit)
    (r0 : 0 < r.val) (hc : c.toSpace = midpoint ℝ p.toSpace q.toSpace)
    (d : dist p.toSpace q.toSpace = 2 * r.val) :
    let cone := (frustum p q r 0).regular
    let ball := (Solid.ball c r).regular
    let cylinder := (Solid.cylinder p q r).regular
    let one := ENNReal.ofReal (2 / 3 * Real.pi * r.val ^ 3)
    cone ⊆ cylinder ∧ ball ⊆ cylinder ∧ volume cone = one ∧ volume ball = 2 * one ∧
      volume cylinder = 3 * one :=
  archimedes_holds c p q r fc fp fq fr r0 hc d

/-- Two equal round rods that cross at a right angle share the volume `16 / 3 * r ^ 3`. -/
theorem crossedCylinders (c p q p' q' : P3) (r : Surd) (fc : c.Fit) (fp : p.Fit) (fq : q.Fit)
    (fp' : p'.Fit) (fq' : q'.Fit) (fr : r.Fit) (r0 : 0 < r.val)
    (hc : c.toSpace ∈ segment ℝ p.toSpace q.toSpace)
    (hc' : c.toSpace ∈ segment ℝ p'.toSpace q'.toSpace)
    (sq : inner ℝ (q.toSpace - p.toSpace) (q'.toSpace - p'.toSpace) = 0)
    (far : ∀ e ∈ [p, q, p', q'], r.val ≤ dist e.toSpace c.toSpace) :
    volume (cylinder p q r ∩ cylinder p' q' r).regular = ENNReal.ofReal (16 / 3 * r.val ^ 3) :=
  crossedCylinders_holds c p q p' q' r fc fp fq fp' fq' fr r0 hc hc' sq far

/-- Revolve an outline of lines and circular arcs that the kernel accepts: the volume is the area
that it encloses times the way that the centroid of this area travels. -/
theorem pappus (start : Solid.P2) (legs : List Leg) (s : Solid) (f1 : start.1.Fit)
    (f2 : start.2.Fit) (fl : ∀ l ∈ legs, Spec.legFit l) (ar : ∀ l ∈ legs, Spec.IsArc l)
    (ok : revolvePath start legs = .ok s) :
    let P := Spec.region start (legs ++ [.to start])
    s.regular = Solid.axial ⁻¹' P ∧ 0 < volume P ∧ volume P < ⊤ ∧ 0 < (centroid P).1 ∧
      volume s.regular = volume P * ENNReal.ofReal (2 * Real.pi * (centroid P).1) :=
  pappus_holds start legs s f1 f2 fl ar ok

/-- A whole circle that the kernel accepts, revolved, has the volume `π r² · 2 π R`, where `R` is
the distance of the center from the axis. -/
theorem revolvedCircleVolume {a c : Solid.P2} {ccw : Bool} {s : Solid} (a1 : a.1.Fit)
    (a2 : a.2.Fit) (c1 : c.1.Fit) (c2 : c.2.Fit) (ok : revolvePath a [.arc c ccw a] = .ok s) :
    volume s.regular = ENNReal.ofReal (Real.pi * Spec.radius c a ^ 2 * (2 * Real.pi * c.1.val)) :=
  volume_revolvedCircle a1 a2 c1 c2 ok

/-! ### What the bodies of a part make up -/

/-- One solid, split as often as one likes by cutters that are tame, with no other operation between
the splits: the bodies are together the solid, no two have an interior point in common, and their
volumes add up to its volume. A body can be empty. -/
theorem splitChain (s : Solid) (b : Bodies) (h : b.From s) :
    ⋃ x ∈ b.list, x.solid.regular = s.regular ∧
      b.list.Pairwise (fun x y =>
        Disjoint (interior x.solid.regular) (interior y.solid.regular)) ∧
      (b.list.map fun x => volume x.solid.regular).sum = volume s.regular :=
  have d := (Spec.splitChain_holds s b h).1
  ⟨d.whole, d.apart, d.volume⟩

end Gallery.General
