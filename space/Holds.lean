/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Proofs.Approximable
import Proofs.BlockArea
import Proofs.Blocks
import Proofs.EdgesRight
import Proofs.Falsify
import Proofs.Infinity
import Proofs.Profiles
import Proofs.RegularLayer
import Proofs.RegularPrimitives
import Proofs.RepresentableCases
import Proofs.Similar

/-!
# The statements of the page, held still

Each theorem of the page "Workspace is R^3" is stated here once more in full and closed by a
theorem of leancad's proofs. When a theorem there says less than it did, this file does not build.
A change of a definition that a statement uses is not seen by Lean here; it is found by the
digests in `definitions.txt`.

The last heading has statements in the words of Mathlib alone: the set is given by inequalities, and
the only words of leancad are the recipe and the report of the kernel.

## Tags

Euclidean space, recipe, regularized set, volume, Hausdorff measure
-/

open LeanKernel MeasureTheory Metric Set

namespace Holds

/-! ### The space of the kernel in one theorem -/

/-- What a recipe of the kernel means in `EuclideanSpace ℝ (Fin 3)`, Mathlib's space of three real
coordinates with the usual distance, in six statements:

* the three numbers of a point of the kernel are its three coordinates;
* the points that the kernel can write are dense, so there is one in every ball;
* a point is in a union, an intersection or a difference of recipes exactly when it is in one of
  the two, in both, or in the first and not in the second;
* the solid of a recipe is the closure of the interior of its set of points, which only unfolds the
  definition of `regular`;
* the solid of a ball is all points of space at most the radius from the center;
* the solid of a block is all points of space with each coordinate between those of its corners.

`x.Fit` says that the expression `x` is in the kernel's normal form: the number under each square
root is positive, and the roots are in a fixed order. Rational numbers are in it, and the kernel's
sums, differences, products and quotients of such numbers are too. A point is `Fit` when its three
numbers are.

The theorem does not say that every point can be written, or that every set is the solid of a
recipe. It says nothing about what the kernel reports: that the volume, the area and the faces are
right for every part is not proved. -/
theorem workspace :
    (∀ p : P3, p.toSpace 0 = p.x.val ∧ p.toSpace 1 = p.y.val ∧ p.toSpace 2 = p.z.val) ∧
    Dense (V3.toSpace '' {p : P3 | p.Fit}) ∧
    (∀ (a b : Solid) (x : EuclideanSpace ℝ (Fin 3)),
      (x ∈ (a ∪ b).points ↔ x ∈ a.points ∨ x ∈ b.points) ∧
      (x ∈ (a ∩ b).points ↔ x ∈ a.points ∧ x ∈ b.points) ∧
      (x ∈ (a \ b).points ↔ x ∈ a.points ∧ x ∉ b.points)) ∧
    (∀ s : Solid, s.regular = closure (interior s.points)) ∧
    (∀ (c : P3) (r : Surd), c.Fit → r.Fit → 0 < r.val →
      (Solid.ball c r).regular = {x : EuclideanSpace ℝ (Fin 3) | dist x c.toSpace ≤ r.val}) ∧
    (∀ lo hi : P3, lo.Fit → hi.Fit → (∀ i, lo.toSpace i < hi.toSpace i) →
      (Solid.block lo hi).regular = {x : EuclideanSpace ℝ (Fin 3) |
        ∀ i, lo.toSpace i ≤ x i ∧ x i ≤ hi.toSpace i}) := by
  refine ⟨fun p => ⟨rfl, rfl, rfl⟩, Spec.densePoints_holds, fun a b x => ?_, fun s => rfl,
    fun c r hc hr h => (Spec.ballRepresents_holds c r hc hr h).regular_eq,
    fun lo hi hl hh h => (Spec.boxRepresents_holds lo hi hl hh h).regular_eq.trans ?_⟩
  · obtain ⟨u, i, d⟩ := Spec.booleans_holds a b
    rw [u, i, d]
    exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
  · ext x
    simp [Pi.le_def, forall_and]

/-! ### The points -/

/-- Two points of the kernel are the same point of space exactly when the kernel's test says so. -/
theorem exactPoints (p q : P3) (hp : p.Fit) (hq : q.Fit) :
    (p - q).isZero = true ↔ p.toSpace = q.toSpace :=
  Spec.exactPoints_holds p q hp hq

/-- The points of space that the kernel's points with well formed numbers denote are dense. -/
theorem densePoints : Dense (V3.toSpace '' {p : P3 | p.Fit}) :=
  Spec.densePoints_holds

/-! ### The point set of a recipe -/

/-- Union, intersection and difference of recipes are those of their point sets. -/
theorem booleans (a b : Solid) : (a ∪ b).points = a.points ∪ b.points ∧
    (a ∩ b).points = a.points ∩ b.points ∧ (a \ b).points = a.points \ b.points :=
  Spec.booleans_holds a b

/-- The point set of every recipe is a Borel set. -/
theorem measurable (s : Solid) : MeasurableSet s.points :=
  Spec.measurable_holds s

/-- The boundary of the point set of a recipe with tame surfaces is nowhere dense and has volume
zero. -/
theorem nullFrontier (s : Solid) (h : s.Tame) :
    IsNowhereDense (frontier s.points) ∧ volume (frontier s.points) = 0 :=
  Spec.nullFrontier_holds s h

/-- A surface whose numbers are those of its kind is tame. -/
theorem tame (f : Surf) (hf : f.Fit) (hp : f.Proper) : f.Tame :=
  Spec.tame_holds f hf hp

/-! ### The solid of a recipe -/

/-- The solid of a recipe is the closure of its interior. -/
theorem regularClosed (s : Solid) : closure (interior s.regular) = s.regular :=
  Spec.regularClosed_holds s

/-- A recipe that passes the kernel's test of an end has a bounded point set, when its surfaces are
proper and each part is inside the box that it has. The test takes a part with a box to have an
end. No surface along an ellipse and no turned conic or cubic is proper
(`LeanKernel.Surf.Proper`). -/
theorem bounded (s : Solid) (hf : s.Fit) (hp : s.Proper) (hb : s.Boxed) (h : s.bounded = true) :
    Bornology.IsBounded s.points :=
  Spec.boundedPoints_holds s hf hp hb h

/-- The solid of a recipe with a bounded point set is compact. -/
theorem regularCompact (s : Solid) (h : Bornology.IsBounded s.points) : IsCompact s.regular :=
  Spec.regularCompact_holds s h

/-- The solid of a recipe has the volume of its point set. -/
theorem regularVolume (s : Solid) (h : s.Tame) : volume s.regular = volume s.points :=
  Spec.regularVolume_holds s h

/-- The solid of a union is the union of the solids; that of an intersection or a difference is the
closure of the interior of the intersection or the difference of the solids. -/
theorem regularBooleans (a b : Solid) (ha : a.Tame) (hb : b.Tame) :
    (a ∪ b).regular = a.regular ∪ b.regular ∧
      (a ∩ b).regular = closure (interior (a.regular ∩ b.regular)) ∧
      (a \ b).regular = closure (interior (a.regular \ b.regular)) :=
  Spec.regularBooleans_holds a b ha hb

/-- The kernel's test of a point off the surfaces of the recipe says whether it is in the solid. -/
theorem regularPointTest (s : Solid) (p : P3) (hs : s.Fit) (ht : s.Tame) (hp : p.Fit)
    (h : ∀ f ∈ s.surfsOf, f.side p ≠ 0) : s.holds p = true ↔ p.toSpace ∈ s.regular :=
  Spec.regularPointTest_holds s p hs ht hp h

/-- Where the kernel extrudes the outline through the points `p :: rest`, the solid is the points
over the region inside the outline, between the two heights. -/
theorem extrude (p : Solid.P2) (rest : List Solid.P2) (lo hi : Surd)
    (h : ∀ q ∈ p :: rest, q.1.Fit ∧ q.2.Fit) (hl : lo.Fit) (hh : hi.Fit)
    (hno : (Solid.extrude (p :: rest) lo hi).no = none) :
    (Solid.extrude (p :: rest) lo hi).regular = {x : EuclideanSpace ℝ (Fin 3) |
      (x 0, x 1) ∈ Spec.region p (rest.map .to ++ [.to p]) ∧ lo.val ≤ x 2 ∧ x 2 ≤ hi.val} :=
  Spec.extrude_holds p rest lo hi h hl hh hno

/-- Where the kernel revolves the outline through the points `p :: rest`, the solid is the points
whose distance from the axis, with their height, is in the region inside the outline. -/
theorem revolve (p : Solid.P2) (rest : List Solid.P2) (h : ∀ q ∈ p :: rest, q.1.Fit ∧ q.2.Fit)
    (hno : (Solid.revolve (p :: rest)).no = none) :
    (Solid.revolve (p :: rest)).regular = {x : EuclideanSpace ℝ (Fin 3) |
      (Real.sqrt (x 0 ^ 2 + x 1 ^ 2), x 2) ∈ Spec.region p (rest.map .to ++ [.to p])} :=
  Spec.revolve_holds p rest h hno

/-- A placement that the kernel accepts is a similarity of space. It carries the solid along,
multiplies its volume by the cube of the scale and the area of its boundary by the square. -/
theorem placedRegular (s s' : Solid) (o i j k : P3) (hs : s.Fit) (ho : o.Fit) (hi : i.Fit)
    (hj : j.Fit) (hk : k.Fit) (h : s.placed o i j k = .ok s') :
    ∃ f : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ x, f x = o.toSpace + x 0 • i.toSpace + x 1 • j.toSpace + x 2 • k.toSpace) ∧
      s'.regular = f '' s.regular ∧ frontier s'.regular = f '' frontier s.regular ∧
      volume s'.regular = ENNReal.ofReal (‖i.toSpace‖ ^ 3) * volume s.regular ∧
      μHE[2] (frontier s'.regular) =
        ENNReal.ofReal (‖i.toSpace‖ ^ 2) * μHE[2] (frontier s.regular) :=
  Spec.placedRegular_holds s s' o i j k hs ho hi hj hk h

/-- Cutting every edge of a convex solid with flat faces back by `d` keeps the points of the solid
that are inside every cut. -/
theorem chamferAll (s t : Solid) (d : Surd) (hs : s.Fit) (hd : d.Fit) (h0 : 0 < d.val)
    (h : Solid.chamferAll s d false = .ok t) :
    t.body = s.body ∩ {x | ∀ p q n₁ n₂ d₁ d₂, Spec.Edge s p q n₁ n₂ d₁ d₂ true →
      x ∈ Spec.mitre n₁ n₂ d₁ d₂ d.val} :=
  Spec.chamferAll_holds s t d hs hd h0 h

/-! ### Which sets of Mathlib are solids of recipes -/

/-- A closed ball with a point of the kernel as centre and a number of the kernel as radius. -/
theorem ball (c : P3) (r : Surd) (hc : c.Fit) (hr : r.Fit) (h : 0 < r.val) :
    (Solid.ball c r).Represents (closedBall c.toSpace r.val) :=
  Spec.ballRepresents_holds c r hc hr h

/-- A box between two points of the kernel. -/
theorem box (lo hi : P3) (hl : lo.Fit) (hh : hi.Fit) (h : ∀ i, lo.toSpace i < hi.toSpace i) :
    (Solid.block lo hi).Represents (WithLp.ofLp ⁻¹' Icc lo.toSpace.ofLp hi.toSpace.ofLp) :=
  Spec.boxRepresents_holds lo hi hl hh h

/-- A solid cylinder: the points at most `r` from a point of the segment, square to it. -/
theorem cylinder (p q : P3) (r : Surd) (hp : p.Fit) (hq : q.Fit) (hr : r.Fit)
    (h : p.toSpace ≠ q.toSpace) (h0 : 0 < r.val) :
    (Solid.cylinder p q r).Represents (solidCylinder p.toSpace q.toSpace r.val) :=
  Spec.cylinderRepresents_holds p q r hp hq hr h h0

/-- A solid cone. -/
theorem cone (p q : P3) (r : Surd) (hp : p.Fit) (hq : q.Fit) (hr : r.Fit)
    (h : p.toSpace ≠ q.toSpace) (h0 : 0 < r.val) :
    (Solid.frustum p q r 0).Represents (solidCone p.toSpace q.toSpace r.val) :=
  Spec.coneRepresents_holds p q r hp hq hr h h0

/-- A solid torus. -/
theorem torus (c a : P3) (R r : Surd) (hc : c.Fit) (ha : a.Fit) (hR : R.Fit) (hr : r.Fit)
    (h : a.toSpace ≠ 0) (h0 : 0 < R.val) (h1 : 0 < r.val) :
    (Solid.ring c a R r).Represents (solidTorus c.toSpace a.toSpace R.val r.val) :=
  Spec.torusRepresents_holds c a R r hc ha hR hr h h0 h1

/-- The convex hull of finitely many points of the kernel that do not lie in one plane. -/
theorem hull (l : List P3) (h : ∀ p ∈ l, p.Fit) (hs : Solid.solidly l = true) :
    (Solid.hull l).Represents (convexHull ℝ (V3.toSpace '' {p | p ∈ l})) :=
  Spec.hullRepresents_holds l h hs

/-- The union of two such sets, and the closure of the interior of their intersection and of their
difference. -/
theorem combined (s t : Solid) (A B : Set (EuclideanSpace ℝ (Fin 3))) (hs : s.Represents A)
    (ht : t.Represents B) : (s ∪ t).Represents (A ∪ B) ∧
      (s ∩ t).Represents (closure (interior (A ∩ B))) ∧
      (s \ t).Represents (closure (interior (A \ B))) :=
  ⟨Spec.unionRepresents_holds s t A B hs ht, Spec.interRepresents_holds s t A B hs ht,
    Spec.diffRepresents_holds s t A B hs ht⟩

/-! ### Sets between two solids -/

/-- The volume of a set between two solids lies between the lower bound that the kernel computes for
the inner solid and the upper bound for the outer. -/
theorem between (lo hi : Solid) (A : Set (EuclideanSpace ℝ (Fin 3))) (m n : ℕ) (a b c d : ℚ)
    (h : lo.Sandwiches hi A) (hl : lo.volumeBetween m = some (a, b))
    (hh : hi.volumeBetween n = some (c, d)) : volume.real A ∈ Icc (a : ℝ) d :=
  Spec.sandwichNumbers_holds lo hi A m n a b c d h hl hh

/-- A set has two solids around it as close as one likes exactly when it is bounded and its boundary
has no volume. -/
theorem approximable (A : Set (EuclideanSpace ℝ (Fin 3))) :
    Nonempty (Approximable A) ↔ Bornology.IsBounded A ∧ volume (frontier A) = 0 :=
  Spec.approximableIff_holds A

/-! ### Volumes and areas -/

/-- The volume of a recipe made of blocks with rational corners is the number that sweeping gives.
It says nothing about what the kernel reports. -/
theorem blocksVolume (s : Solid) (h : s.OfBlocks) (hno : s.no = none) :
    ∃ t, s.blocks? = some t ∧ 0 ≤ t.volume ∧
      volume s.regular = ENNReal.ofReal t.volume ∧ volume s.points = ENNReal.ofReal t.volume :=
  Spec.blocksVolume_holds s h hno

/-- A reported volume between the kernel's bounds is wrong by at most the distance of the bounds. -/
theorem volumeChecked (s : Solid) (r : Report) (n : ℕ) (lo hi : ℚ) (hs : s.Fit) (hp : s.Proper)
    (hb : s.Boxed) (hr : s.report = .ok r) (h : s.volumeBetween n = some (lo, hi))
    (hv : r.volume.val ∈ Icc (lo : ℝ) hi) : |r.volume.val - volume.real s.regular| ≤ hi - lo :=
  Spec.volumeChecked_holds s r n lo hi hs hp hb hr h hv

/-- The area of the boundary of a block. It says nothing about what the kernel reports. -/
theorem blockArea (lo hi : P3) (hl : lo.Fit) (hh : hi.Fit) (hno : (Solid.block lo hi).no = none)
    (hx : lo.x.val ≤ hi.x.val) (hy : lo.y.val ≤ hi.y.val) (hz : lo.z.val ≤ hi.z.val) :
    μHE[2] (frontier (Solid.block lo hi).regular) = ENNReal.ofReal
      (2 * ((hi.x.val - lo.x.val) * (hi.y.val - lo.y.val) +
        (hi.y.val - lo.y.val) * (hi.z.val - lo.z.val) +
        (hi.z.val - lo.z.val) * (hi.x.val - lo.x.val))) :=
  Spec.blockArea_holds lo hi hl hh hno hx hy hz

/-! ### In the words of Mathlib alone -/

/-- The volume that the kernel reports for the unit ball, marked exact, is the Lebesgue measure of
the points with `x² + y² + z² ≤ 1`. -/
theorem unitBall : ∃ r, (Solid.ball (vec 0 0 0) 1).report = .ok r ∧ r.exactness = .exact ∧
    volume {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 ≤ 1} =
      ENNReal.ofReal r.volume.val := by
  have e : {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 ≤ 1} = closedBall 0 1 := by
    ext p
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_one]
    simp [Fin.sum_univ_three]
  rw [e]
  exact Representable.volume_unitBall

/-- The volume that the kernel reports for a cube of side 2 with a ball of radius 1/2 taken out of
its middle, marked exact, is the Lebesgue measure of the points of the cube outside the ball. -/
theorem drilledCube : ∃ r,
    (Solid.block (vec 0 0 0) (vec 2 2 2) \ Solid.ball (vec 1 1 1) (Surd.ofRat (1 / 2))).report =
      .ok r ∧ r.exactness = .exact ∧
    volume {p : EuclideanSpace ℝ (Fin 3) | (∀ i, 0 ≤ p i ∧ p i ≤ 2) ∧
      1 / 4 < (p 0 - 1) ^ 2 + (p 1 - 1) ^ 2 + (p 2 - 1) ^ 2} = ENNReal.ofReal r.volume.val := by
  obtain ⟨r, hr, hm, hv, -⟩ := Solid.exists_marked Anchor.drilled_marked
  refine ⟨r, hr, hm, ?_⟩
  have e : {p : EuclideanSpace ℝ (Fin 3) | (∀ i, 0 ≤ p i ∧ p i ≤ 2) ∧
      1 / 4 < (p 0 - 1) ^ 2 + (p 1 - 1) ^ 2 + (p 2 - 1) ^ 2} = Anchor.drilled.points := by
    rw [Anchor.drilled_points]
    ext p
    have one : ∀ i, (vec 1 1 1 : P3).toSpace i = 1 := fun i => by
      fin_cases i <;> simp [V3.toSpace, vec, Surd.val_one]
    simp only [mem_ofPred_eq, mem_sdiff, mem_preimage, mem_Icc, Pi.le_def, mem_closedBall,
      EuclideanSpace.dist_eq, Fin.sum_univ_three, one, Real.dist_eq, sq_abs, forall_and,
      Pi.ofNat_apply, not_le]
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  obtain ⟨-, -, -, -, r', a, hr', -, hv', -⟩ := Anchor.drilled_meets
  obtain rfl : r' = r := Except.ok.inj (hr'.symm.trans hr)
  rw [e, ← Spec.regularVolume_holds _ Anchor.drilled_tame, Anchor.volume_drilled, hv']

/-- The area that the kernel reports for the unit cube is the two-dimensional Hausdorff measure of
the boundary of the points with coordinates between 0 and 1. -/
theorem unitCubeArea : ∃ r a, (Solid.block (vec 0 0 0) (vec 1 1 1)).report = .ok r ∧
    r.exactness = .exact ∧ r.area = some a ∧
    μHE[2] (frontier {p : EuclideanSpace ℝ (Fin 3) | ∀ i, 0 ≤ p i ∧ p i ≤ 1}) =
      ENNReal.ofReal a.val := by
  obtain ⟨r, hr, hm, -, ha⟩ := Solid.exists_marked Anchor.unitBlock_marked
  refine ⟨r, _, hr, hm, ha, ?_⟩
  have e : {p : EuclideanSpace ℝ (Fin 3) | ∀ i, 0 ≤ p i ∧ p i ≤ 1} =
      (WithLp.ofLp : Space → R3) ⁻¹' Icc 0 1 := by
    ext p
    simp only [mem_ofPred_eq, mem_preimage, mem_Icc, Pi.le_def, forall_and, Pi.zero_apply,
      Pi.one_apply]
  have k : Anchor.unitBlock.regular = (WithLp.ofLp : Space → R3) ⁻¹' Icc 0 1 := by
    have h := Spec.regularBlock_holds (vec 0 0 0) (vec 1 1 1) (by fit) (by fit) (by decide +kernel)
    have e0 : Spec.pt (vec 0 0 0) = 0 := by
      funext i; fin_cases i <;> simp [Spec.pt, vec, show (0 : Surd).val = 0 from Surd.val_nil]
    have e1 : Spec.pt (vec 1 1 1) = 1 := by
      funext i; fin_cases i <;> simp [Spec.pt, vec, show (1 : Surd).val = 1 from Surd.val_one]
    rwa [e0, e1] at h
  rw [e, ← k]
  exact (Anchor.unitBlock_area r _ hr ha).2

end Holds
