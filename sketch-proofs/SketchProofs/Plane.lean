/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import SketchProofs.Statements

/-!
# Plane geometry for the sketcher

Lemmas on dot and cross products, lines, circles and tangents in the real plane, which the proofs
about the checker and the solver use.

## Main statements

* `Sketch.Plane.onLine_iff`: the points of a line are the start plus the multiples of its direction.
* `Sketch.Plane.distLine_le`, `Sketch.Plane.exists_distLine`: the distance to a line is the least
  distance to a point of it.
* `Sketch.Plane.cross_trans`: being parallel is transitive for vectors that are not zero.
* `Sketch.Plane.cross_of_tangent`: where two circles touch, the point is on the line of the centres.
-/

namespace Sketch.Plane

variable {u v w x a b c : ℝ × ℝ} {r t : ℝ}

theorem dot_self_nonneg (u : ℝ × ℝ) : 0 ≤ dot u u :=
  add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

theorem dot_self_eq_zero : dot u u = 0 ↔ u = 0 := by
  rw [dot, add_eq_zero_iff_of_nonneg (mul_self_nonneg _) (mul_self_nonneg _), mul_self_eq_zero,
    mul_self_eq_zero, Prod.ext_iff]; rfl

theorem dot_self_pos (h : u ≠ 0) : 0 < dot u u :=
  lt_of_le_of_ne (dot_self_nonneg u) fun k => h (dot_self_eq_zero.1 k.symm)

theorem length_nonneg (u : ℝ × ℝ) : 0 ≤ length u := Real.sqrt_nonneg _

theorem length_mul_self (u : ℝ × ℝ) : length u * length u = dot u u :=
  Real.mul_self_sqrt (dot_self_nonneg u)

theorem length_pos (h : u ≠ 0) : 0 < length u := Real.sqrt_pos.2 (dot_self_pos h)

theorem dot_self_sub_comm (a b : ℝ × ℝ) : dot (a - b) (a - b) = dot (b - a) (b - a) := by
  simp only [dot, Prod.fst_sub, Prod.snd_sub]; ring

theorem length_eq_iff (h : 0 ≤ r) : length u = r ↔ dot u u = r * r := by
  rw [length, Real.sqrt_eq_iff_mul_self_eq (dot_self_nonneg u) h, eq_comm]

theorem distance_eq_iff (h : 0 ≤ r) : distance a b = r ↔ dot (b - a) (b - a) = r * r :=
  length_eq_iff h

theorem distance_comm (a b : ℝ × ℝ) : distance a b = distance b a := by
  rw [distance, distance, length, length, dot_self_sub_comm]

theorem dist_pos (h : a ≠ b) : 0 < distance a b := length_pos (sub_ne_zero.2 h.symm)

theorem distLine_eq_iff (h : a ≠ b) (h0 : 0 ≤ r) : distLine x a b = r ↔
    cross (b - a) (x - a) * cross (b - a) (x - a) = r * r * dot (b - a) (b - a) := by
  have p := dist_pos h
  have e : dot (b - a) (b - a) = distance a b * distance a b := (length_mul_self _).symm
  rw [distLine, div_eq_iff p.ne', e, ← abs_mul_abs_self (cross _ _),
    show r * r * (distance a b * distance a b) = r * distance a b * (r * distance a b) by ring,
    mul_self_inj (abs_nonneg _) (by positivity)]

/-- A vector parallel to `u` is a multiple of it. -/
theorem eq_smul_of_cross (hu : u ≠ 0) (h : cross u w = 0) : w = (dot u w / dot u u) • u := by
  have d := (dot_self_pos hu).ne'
  simp only [dot, cross] at d h ⊢
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    rw [div_mul_eq_mul_div, eq_div_iff d]
  · linear_combination (-u.2) * h
  · linear_combination u.1 * h

/-- The two directions are parallel when both are parallel to one that is not zero. -/
theorem cross_trans (hu : u ≠ 0) (h : cross u v = 0) (k : cross u w = 0) : cross v w = 0 := by
  rw [eq_smul_of_cross hu h, eq_smul_of_cross hu k]
  simp only [cross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem cross_comm (h : cross u v = 0) : cross v u = 0 := by
  simp only [cross] at h ⊢; linear_combination -h

/-- The points of the line through `a` and `b` are `a` plus the multiples of `b - a`. -/
theorem onLine_iff (h : a ≠ b) : OnLine x a b ↔ ∃ t : ℝ, x = a + t • (b - a) := by
  constructor
  · intro k
    exact ⟨_, sub_eq_iff_eq_add'.1 (eq_smul_of_cross (sub_ne_zero.2 h.symm) k)⟩
  · rintro ⟨t, rfl⟩
    simp only [OnLine, cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

/-- No point of the line is nearer to `x` than `distLine`. -/
theorem distLine_le (h : a ≠ b) (y : ℝ × ℝ) (hy : OnLine y a b) :
    distLine x a b ≤ distance x y := by
  obtain ⟨t, rfl⟩ := (onLine_iff h).1 hy
  have p := dist_pos h
  rw [distLine, div_le_iff₀ p]
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (length_nonneg _) p.le)
  have e1 := length_mul_self (a + t • (b - a) - x)
  have e2 := length_mul_self (b - a)
  rw [mul_pow, distance, distance, sq (length _), sq (length _), e1, e2]
  simp only [cross, dot, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  nlinarith [sq_nonneg ((a.1 + t * (b.1 - a.1) - x.1) * (b.1 - a.1) +
    (a.2 + t * (b.2 - a.2) - x.2) * (b.2 - a.2))]

/-- Some point of the line is at the distance `distLine` from `x`. -/
theorem exists_distLine (h : a ≠ b) : ∃ y, OnLine y a b ∧ distance x y = distLine x a b := by
  have d := (dot_self_pos (sub_ne_zero.2 h.symm)).ne'
  have g : 0 ≤ distLine x a b := div_nonneg (abs_nonneg _) (dist_pos h).le
  have s := (distLine_eq_iff (x := x) h g).1 rfl
  obtain ⟨t, ht⟩ : ∃ t, t * dot (b - a) (b - a) = dot (b - a) (x - a) := ⟨_, div_mul_cancel₀ _ d⟩
  refine ⟨a + t • (b - a), (onLine_iff h).2 ⟨_, rfl⟩, ?_⟩
  rw [distance_eq_iff g]
  refine mul_right_cancel₀ d (Eq.trans ?_ s)
  simp only [cross, dot, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at ht ⊢
  linear_combination (t * ((b.1 - a.1) * (b.1 - a.1) + (b.2 - a.2) * (b.2 - a.2)) -
    ((b.1 - a.1) * (x.1 - a.1) + (b.2 - a.2) * (x.2 - a.2))) * ht

theorem dot_rotate_self (t : ℝ) (u : ℝ × ℝ) : dot (rotate t u) (rotate t u) = dot u u := by
  simp only [dot, rotate]
  linear_combination (u.1 * u.1 + u.2 * u.2) * Real.sin_sq_add_cos_sq t

theorem rotate_ne_zero (t : ℝ) (h : u ≠ 0) : rotate t u ≠ 0 := fun k =>
  h (dot_self_eq_zero.1 (by rw [← dot_rotate_self t, k]; simp [dot]))

theorem rotate_zero (u : ℝ × ℝ) : rotate 0 u = u := by ext <;> simp [rotate]

theorem rotate_quarter (u : ℝ × ℝ) : rotate (Real.pi / 2) u = (-u.2, u.1) := by
  ext <;> simp [rotate]

/-- Turning one vector back is turning the other forward. -/
theorem cross_rotate_neg (t : ℝ) (u v : ℝ × ℝ) :
    cross (rotate (-t) u) v = cross u (rotate t v) := by
  simp only [cross, rotate, Real.cos_neg, Real.sin_neg]; ring

/-- Turning both of two parallel vectors keeps them parallel. -/
theorem cross_rotate (t : ℝ) (u v : ℝ × ℝ) : cross (rotate t u) (rotate t v) = cross u v := by
  simp only [cross, rotate]
  linear_combination (u.1 * v.2 - u.2 * v.1) * Real.sin_sq_add_cos_sq t

/-- When the distance between two centres is the sum or the difference of the radii, a point on
both circles is on the line of the centres. Here `u` goes from the first centre to the second, `w`
from the first centre to the point, and `t` is the second radius or its negative. -/
theorem cross_of_tangent {r t : ℝ} (hw : dot w w = r * r) (hv : dot (w - u) (w - u) = t * t)
    (hu : dot u u = (r + t) * (r + t)) : cross u w = 0 := by
  have h : 2 * dot u w = 2 * (r * (r + t)) := by
    simp only [dot, Prod.fst_sub, Prod.snd_sub] at hw hv hu ⊢
    linear_combination hw + hu - hv
  have k : cross u w * cross u w = dot u u * dot w w - dot u w * dot u w := by
    simp only [cross, dot]; ring
  rw [hw, hu, mul_left_cancel₀ two_ne_zero h] at k
  exact mul_self_eq_zero.1 (k.trans (by ring))

/-- A point `x` of a line that is as far from `c` as the line is, is where the radius from `c`
meets the line at a right angle. -/
theorem dot_eq_zero_of_foot (hx : dot (x - c) (x - c) = r * r)
    (hl : cross u (c - x) * cross u (c - x) = r * r * dot u u) : dot u (x - c) = 0 := by
  have k : dot u (x - c) * dot u (x - c) =
      dot u u * dot (x - c) (x - c) - cross u (c - x) * cross u (c - x) := by
    simp only [cross, dot, Prod.fst_sub, Prod.snd_sub]; ring
  rw [hl, hx] at k
  exact mul_self_eq_zero.1 (k.trans (by ring))

end Sketch.Plane
