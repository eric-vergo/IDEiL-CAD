/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import SketchProofs.Numbers
import SketchProofs.Plane

/-!
# The exact steps find every real position

Each construction step of the sketcher (`Sketch.Exact`) lists the points where two lines or circles
meet. Here it is proved that the list is complete: every real point on both curves is in it. When
the step answers that the curves are one, nothing is claimed.

## Main definitions

* `Sketch.Exact.Meet.Covers`: what a step finds accounts for a real point.

## Main statements

* `Sketch.lineLine_covers`, `Sketch.lineCircle_covers`, `Sketch.circleCircle_covers`: completeness
  of the three meetings.
* `Sketch.offset_spec`: the moved line.
* `Sketch.touching_covers`: completeness of the lines that touch two circles.
* `Sketch.lineLine_fit`, `Sketch.lineCircle_fit`, `Sketch.circleCircle_fit`, `Sketch.touching_fit`:
  every point found is well formed.
-/

namespace Sketch

open LeanKernel Plane
open LeanKernel.Solid (P2)

/-- `X` is one of the points found, or the two curves are one. -/
def Exact.Meet.Covers (X : ℝ × ℝ) : Exact.Meet → Prop
  | .none => False
  | .points ps => ∃ p ∈ ps, DenotesPt p X
  | .whole => True

/-- The points found are well formed. -/
def Exact.Meet.Fit : Exact.Meet → Prop
  | .points ps => ∀ p ∈ ps, ∃ P, DenotesPt p P
  | _ => True

variable {p u q w c d : P2} {P U Q W C D X : ℝ × ℝ} {k r2 s2 : Surd} {K R S : ℝ}

theorem Meet.covers_one (h : DenotesPt p X) : (Exact.Meet.points [p]).Covers X :=
  ⟨p, by simp, h⟩

theorem Meet.covers_two (hp : DenotesPt p P) (hq : DenotesPt q Q) (h : X = P ∨ X = Q) :
    (Exact.Meet.points [p, q]).Covers X := by
  rcases h with rfl | rfl
  · exact ⟨p, by simp, hp⟩
  · exact ⟨q, by simp, hq⟩

theorem Meet.fit_one (h : DenotesPt p P) : (Exact.Meet.points [p]).Fit := by
  intro x hx
  rw [List.mem_singleton.1 hx]
  exact ⟨P, h⟩

theorem Meet.fit_two (hp : DenotesPt p P) (hq : DenotesPt q Q) :
    (Exact.Meet.points [p, q]).Fit := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact ⟨P, hp⟩
  · rw [List.mem_singleton.1 hx]
    exact ⟨Q, hq⟩

theorem lineLine_covers (hp : DenotesPt p P) (hu : DenotesPt u U) (hq : DenotesPt q Q)
    (hw : DenotesPt w W) (hU : U ≠ 0) (hW : W ≠ 0) (h1 : cross U (X - P) = 0)
    (h2 : cross W (X - Q) = 0) : (Exact.lineLine p u q w).Covers X := by
  have D := hu.cross hw
  unfold Exact.lineLine
  dsimp only
  split_ifs with a b
  · trivial
  · refine b ((hu.cross (hq.sub hp)).isZero.2 ?_)
    have k := cross_trans hW (cross_comm (D.isZero.1 a)) h2
    simp only [cross, Prod.fst_sub, Prod.snd_sub] at h1 k ⊢
    linear_combination h1 - k
  · rw [D.isZero] at a
    refine Meet.covers_one ((hp.add (.scale (((hq.sub hp).cross hw).div D) hu)).congr ?_)
    have e := eq_smul_of_cross hU h1
    set t := dot U (X - P) / dot U U
    have T : cross (Q - P) W / cross U W = t := by
      rw [div_eq_iff a]
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only [cross, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] at e1 e2 h2 ⊢
      linear_combination h2 + W.2 * e1 - W.1 * e2
    rw [T, ← e]; simp

theorem lineCircle_covers (hp : DenotesPt p P) (hu : DenotesPt u U) (hc : DenotesPt c C)
    (hr : Denotes r2 R) (hU : U ≠ 0) (h1 : cross U (X - P) = 0)
    (h2 : dot (X - C) (X - C) = R) : (Exact.lineCircle p u c r2).Covers X := by
  have a0 := dot_self_pos hU
  have A := hu.norm2
  have B := hu.dot (hp.sub hc)
  have disc := (B.mul B).sub (A.mul ((hp.sub hc).norm2.sub hr))
  have e := eq_smul_of_cross hU h1
  set t := dot U (X - P) / dot U U
  have key : dot U (P - C) * dot U (P - C) - dot U U * (dot (P - C) (P - C) - R) =
      (dot U U * t + dot U (P - C)) * (dot U U * t + dot U (P - C)) := by
    have X' : X = P + t • U := sub_eq_iff_eq_add'.1 e
    rw [← h2, X']
    simp only [dot, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    ring
  have at_ : ∀ s : ℝ, s = t → X = P + s • U := fun s h => h ▸ sub_eq_iff_eq_add'.1 e
  unfold Exact.lineCircle
  dsimp only
  rw [disc.sign, key]
  obtain ⟨m, hm⟩ : ∃ m, m = dot U U * t + dot U (P - C) := ⟨_, rfl⟩
  rw [key, ← hm] at disc
  rw [← hm]
  rcases (mul_self_nonneg m).eq_or_lt with z | z
  · rw [← z, sign_zero]
    refine Meet.covers_one ((hp.add (.scale (B.neg.div A) hu)).congr (at_ _ ?_).symm)
    have m0 := mul_self_eq_zero.1 z.symm
    rw [div_eq_iff a0.ne']; linear_combination hm - m0
  · rw [_root_.sign_pos z]
    obtain ⟨y, hy, Y⟩ := sqrt?_spec disc z.le
    simp only [SignType.coe_one]
    rw [hy]
    refine Meet.covers_two (hp.add (.scale ((Y.sub B).div A) hu))
      (hp.add (.scale ((Y.neg.sub B).div A) hu)) ?_
    rw [Real.sqrt_mul_self_eq_abs]
    rcases abs_choice m with a | a <;> rw [a]
    · exact .inl (at_ _ (by rw [div_eq_iff a0.ne']; linear_combination hm))
    · exact .inr (at_ _ (by rw [div_eq_iff a0.ne']; linear_combination hm))

theorem circleCircle_covers (hc : DenotesPt c C) (hr : Denotes r2 R) (hd : DenotesPt d D)
    (hs : Denotes s2 S) (h1 : dot (X - C) (X - C) = R) (h2 : dot (X - D) (X - D) = S) :
    (Exact.circleCircle c r2 d s2).Covers X := by
  have E := hd.sub hc
  have N := E.norm2
  unfold Exact.circleCircle
  dsimp only
  split_ifs with a b
  · trivial
  · refine b ((hr.sub hs).isZero.2 ?_)
    have e : D = C := sub_eq_zero.1 (dot_self_eq_zero.1 (N.isZero.1 a))
    rw [← h1, ← h2, e, sub_self]
  · rw [N.isZero] at a
    have n0 : 0 < dot (D - C) (D - C) := lt_of_le_of_ne (dot_self_nonneg _) (Ne.symm a)
    have A := ((N.add hr).sub hs).div ((Denotes.ofNat 2).mul N)
    have H := hr.sub ((A.mul A).mul N)
    set e := D - C
    set α := (dot e e + R - S) / (OfNat.ofNat 2 * dot e e) with hα
    have α' : α * dot e e = dot e (X - C) := by
      rw [hα, ← h1, ← h2, div_mul_eq_mul_div, div_eq_iff (by positivity)]
      simp only [e, dot, Prod.fst_sub, Prod.snd_sub]; ring
    obtain ⟨κ, hκ⟩ : ∃ κ, κ = cross e (X - C) / dot e e := ⟨_, rfl⟩
    have κ' : κ * dot e e = cross e (X - C) := by rw [hκ]; field_simp
    have key : R - α * α * dot e e = κ * κ * dot e e := by
      refine mul_right_cancel₀ a ?_
      have : dot e e * R = dot e (X - C) * dot e (X - C) + cross e (X - C) * cross e (X - C) := by
        rw [← h1]; simp only [dot, cross]; ring
      rw [← α', ← κ'] at this; linear_combination this
    have pos : ∀ s : ℝ, s = κ → X = C + α • e + s • (-e.2, e.1) := by
      rintro s rfl
      have z : ∀ y : ℝ, y * dot e e = 0 → y = 0 := fun y h => (mul_eq_zero.1 h).resolve_right a
      ext
      · refine sub_eq_zero.1 (z _ ?_)
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        have : (X.1 - C.1) * dot e e = dot e (X - C) * e.1 - cross e (X - C) * e.2 := by
          simp only [dot, cross, Prod.fst_sub, Prod.snd_sub]; ring
        rw [← α', ← κ'] at this; linear_combination this
      · refine sub_eq_zero.1 (z _ ?_)
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        have : (X.2 - C.2) * dot e e = dot e (X - C) * e.2 + cross e (X - C) * e.1 := by
          simp only [dot, cross, Prod.fst_sub, Prod.snd_sub]; ring
        rw [← α', ← κ'] at this; linear_combination this
    have foot := hc.add (.scale A E)
    have hyp := H.div N
    rw [H.sign]
    rw [key] at H hyp ⊢
    have hyp := hyp.congr (mul_div_cancel_right₀ _ a)
    rcases (mul_self_nonneg κ).eq_or_lt with z | z
    · rw [← z, zero_mul, sign_zero]
      refine Meet.covers_one (foot.congr ?_)
      rw [pos 0 (mul_self_eq_zero.1 z.symm).symm]; simp
    · rw [_root_.sign_pos (mul_pos z n0)]
      obtain ⟨y, hy, Y⟩ := sqrt?_spec hyp z.le
      simp only [SignType.coe_one]
      rw [hy]
      refine Meet.covers_two (foot.add (.scale Y E.perp)) (foot.add (.scale Y.neg E.perp)) ?_
      rw [Real.sqrt_mul_self_eq_abs]
      rcases abs_choice κ with a | a <;> rw [a]
      · exact .inl (pos _ rfl)
      · exact .inr (pos _ (neg_neg κ))

theorem lineLine_fit (hp : DenotesPt p P) (hu : DenotesPt u U) (hq : DenotesPt q Q)
    (hw : DenotesPt w W) : (Exact.lineLine p u q w).Fit := by
  unfold Exact.lineLine
  dsimp only
  split_ifs
  · trivial
  · trivial
  · exact Meet.fit_one (hp.add (.scale (((hq.sub hp).cross hw).div (hu.cross hw)) hu))

theorem sqrt?_denotes {x y : Surd} {r : ℝ} (hx : Denotes x r) (h : x.sign = 1)
    (hy : Exact.sqrt? x = some y) : Denotes y (√r) := by
  obtain ⟨z, hz, Z⟩ := sqrt?_spec hx (hx.2 ▸ ((sign_eq_one hx.1).1 h).le)
  obtain rfl := Option.some.inj (hy.symm.trans hz)
  exact Z

theorem lineCircle_fit (hp : DenotesPt p P) (hu : DenotesPt u U) (hc : DenotesPt c C)
    (hr : Denotes r2 R) : (Exact.lineCircle p u c r2).Fit := by
  have A := hu.norm2
  have B := hu.dot (hp.sub hc)
  have disc := (B.mul B).sub (A.mul ((hp.sub hc).norm2.sub hr))
  unfold Exact.lineCircle
  dsimp only
  split
  · exact Meet.fit_one (hp.add (.scale (B.neg.div A) hu))
  · rename_i e
    split
    · rename_i y hy
      have Y := sqrt?_denotes disc e hy
      exact Meet.fit_two (hp.add (.scale ((Y.sub B).div A) hu))
        (hp.add (.scale ((Y.neg.sub B).div A) hu))
    · trivial
  · trivial

theorem circleCircle_fit (hc : DenotesPt c C) (hr : Denotes r2 R) (hd : DenotesPt d D)
    (hs : Denotes s2 S) : (Exact.circleCircle c r2 d s2).Fit := by
  have E := hd.sub hc
  have N := E.norm2
  have A := ((N.add hr).sub hs).div ((Denotes.ofNat 2).mul N)
  have H := hr.sub ((A.mul A).mul N)
  have F := hc.add (.scale A E)
  unfold Exact.circleCircle
  dsimp only
  split_ifs
  · trivial
  · trivial
  · split
    · exact Meet.fit_one F
    · rename_i e
      split
      · rename_i y hy
        have n0 := dot_self_nonneg (D - C)
        have pos := H.2 ▸ (sign_eq_one H.1).1 e
        obtain ⟨z, hz, Z⟩ := sqrt?_spec (H.div N) (div_nonneg pos.le n0)
        obtain rfl := Option.some.inj (hy.symm.trans hz)
        exact Meet.fit_two (F.add (.scale Z E.perp)) (F.add (.scale Z.neg E.perp))
      · trivial
    · trivial

/-- A line moved sideways, to its left or to its right. -/
theorem offset_spec {l : Surd} {L : ℝ} (hp : DenotesPt p P) (hu : DenotesPt u U)
    (hl : Denotes l L) (left : Bool) : ∃ q, Exact.offset p u l left = some q ∧
      DenotesPt q (P + (if left then L / length U else -(L / length U)) • (-U.2, U.1)) := by
  obtain ⟨n, hn, N⟩ := sqrt?_spec hu.norm2 (dot_self_nonneg U)
  refine ⟨Exact.add p (Exact.scale (if left then l / n else -(l / n)) (Exact.perp u)),
    by simp only [Exact.offset, hn, Option.bind_eq_bind, Option.bind_some, Option.pure_def], ?_⟩
  cases left
  · exact hp.add (.scale (hl.div N).neg hu.perp)
  · exact hp.add (.scale (hl.div N) hu.perp)

/-- A point at the distance `|L|` from a line is on one of the two lines moved by `L`. -/
theorem on_offset {L : ℝ} (hU : U ≠ 0)
    (h : cross U (X - P) * cross U (X - P) = L * L * dot U U) : ∃ left : Bool,
      cross U (X - (P + (if left then L / length U else -(L / length U)) • (-U.2, U.1))) = 0 := by
  have n0 := (length_pos hU).ne'
  have nn := length_mul_self U
  have k : ∀ s : ℝ, cross U (X - (P + s • (-U.2, U.1))) = cross U (X - P) - s * dot U U := by
    intro s
    simp only [cross, dot, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [← nn, show L * L * (length U * length U) = L * length U * (L * length U) by ring,
    mul_self_eq_mul_self_iff] at h
  rcases h with h | h
  · exact ⟨true, by rw [k, h, ← nn]; simp only [ite_true]; field_simp; ring⟩
  · exact ⟨false, by rw [k, h, ← nn]; simp only [Bool.false_eq_true, ite_false]; field_simp; ring⟩

/-- The segment from `P` to `Q` touches the circle about `C` with radius `R` at `P`, and the circle
about `D` with radius `S` at `Q`. -/
structure Touches (P Q C D : ℝ × ℝ) (R S : ℝ) : Prop where
  /-- The two points are at two places. -/
  ne : P ≠ Q
  /-- The first radius is above zero. -/
  pos_left : 0 < R
  /-- The second radius is above zero. -/
  pos_right : 0 < S
  /-- The first point is on the first circle. -/
  on_left : dot (P - C) (P - C) = R * R
  /-- The second point is on the second circle. -/
  on_right : dot (Q - D) (Q - D) = S * S
  /-- The line is as far from the first centre as the first radius. -/
  line_left : cross (Q - P) (C - P) * cross (Q - P) (C - P) = R * R * dot (Q - P) (Q - P)
  /-- The line is as far from the second centre as the second radius. -/
  line_right : cross (Q - P) (D - P) * cross (Q - P) (D - P) = S * S * dot (Q - P) (Q - P)

/-- The common unit normal of the segment and the two radii: for `σ = 1` or `σ = -1` the points are
`C - R n` and `D - σ S n`, and `n` is `(α E + κ E') / |E|²`, where `E = D - C`, `E'` is `E` turned a
quarter turn and `α = σ S - R`. -/
theorem Touches.normal (h : Touches P Q C D R S) : ∃ σ κ : ℝ, (σ = 1 ∨ σ = -1) ∧
    κ * κ = dot (D - C) (D - C) - (σ * S - R) * (σ * S - R) ∧ 0 < κ * κ ∧
    ∃ n : ℝ × ℝ, P = C - R • n ∧ Q = D - (σ * S) • n ∧ n = (1 / dot (D - C) (D - C)) •
      ((σ * S - R) • (D - C) + κ • (-(D - C).2, (D - C).1)) := by
  have R0 := h.pos_left.ne'
  have S0 := h.pos_right.ne'
  have u0 := dot_self_pos (sub_ne_zero.2 h.ne.symm)
  have f1 := dot_eq_zero_of_foot h.on_left h.line_left
  have f2 : dot (Q - P) (Q - D) = 0 := by
    refine dot_eq_zero_of_foot h.on_right (Eq.trans ?_ h.line_right)
    have : cross (Q - P) (D - Q) = cross (Q - P) (D - P) := by
      simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring
    rw [this]
  obtain ⟨n, hn⟩ : ∃ n : ℝ × ℝ, P = C - R • n := ⟨(1 / R) • (C - P), by
    ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      field_simp <;> ring⟩
  have n1 : dot n n = 1 := by
    have := h.on_left
    rw [hn] at this
    refine mul_left_cancel₀ (mul_ne_zero R0 R0) ?_
    simp only [dot, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at this ⊢
    linear_combination this
  have n0 : n ≠ 0 := fun k => by rw [k] at n1; simp [dot] at n1
  have nu : dot n (Q - P) = 0 := by
    refine (mul_eq_zero.1 (?_ : R * dot n (Q - P) = 0)).resolve_left R0
    have e1 := congrArg Prod.fst hn
    have e2 := congrArg Prod.snd hn
    simp only [dot, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at *
    linear_combination -f1 + (Q.1 - P.1) * e1 + (Q.2 - P.2) * e2
  -- `D - Q` is at a right angle to the segment, so it is a multiple of `n`
  have par : cross n (D - Q) = 0 := by
    refine (mul_eq_zero.1 (?_ : dot (Q - P) (Q - P) * cross n (D - Q) = 0)).resolve_left u0.ne'
    simp only [dot, cross, Prod.fst_sub, Prod.snd_sub] at nu f2 ⊢
    linear_combination ((Q.1 - P.1) * (D.2 - Q.2) - (Q.2 - P.2) * (D.1 - Q.1)) * nu -
      ((Q.1 - P.1) * n.2 - (Q.2 - P.2) * n.1) * -f2
  have e := eq_smul_of_cross n0 par
  rw [n1, div_one] at e
  obtain ⟨m, hm⟩ : ∃ m, m = dot n (D - Q) := ⟨_, rfl⟩
  rw [← hm] at e
  have mm : m * m = S * S := by
    rw [← h.on_right, dot_self_sub_comm, e]
    simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at n1 ⊢
    linear_combination (-(m * m)) * n1
  obtain ⟨σ, hσ, hm'⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ m = σ * S := by
    rcases mul_self_eq_mul_self_iff.1 mm with k | k
    · exact ⟨1, .inl rfl, by rw [k, one_mul]⟩
    · exact ⟨-1, .inr rfl, by rw [k, neg_one_mul]⟩
  have hQ : Q = D - (σ * S) • n := by rw [← hm', ← e, sub_sub_cancel]
  -- `D - C` is the segment plus a multiple of `n`
  have hE : D - C = (Q - P) + (σ * S - R) • n := by
    rw [hn, hQ]
    ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] <;> ring
  refine ⟨σ, ?_⟩
  obtain ⟨α, hα⟩ : ∃ α, α = σ * S - R := ⟨_, rfl⟩
  rw [← hα] at hE ⊢
  obtain ⟨E, hE'⟩ : ∃ E, E = D - C := ⟨_, rfl⟩
  rw [← hE'] at hE ⊢
  obtain ⟨u, hu⟩ : ∃ u, u = Q - P := ⟨_, rfl⟩
  rw [← hu] at hE nu u0
  have aE : dot E n = α := by
    rw [hE]
    simp only [dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      at n1 nu ⊢
    linear_combination nu + α * n1
  have kk : cross E n * cross E n = dot E E - α * α := by
    rw [← aE]
    have : cross E n * cross E n = dot E E * dot n n - dot E n * dot E n := by
      simp only [cross, dot]; ring
    rw [this, n1, mul_one]
  have dd : dot E E = dot u u + α * α := by
    rw [hE]
    simp only [dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      at n1 nu ⊢
    linear_combination 2 * α * nu + α * α * n1
  have d0 : dot E E ≠ 0 := by rw [dd]; nlinarith [mul_self_nonneg α]
  refine ⟨cross E n, hσ, kk, by rw [kk, dd]; linarith, n, hn, hQ, ?_⟩
  rw [← aE]
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    rw [one_div, inv_mul_eq_div, eq_div_iff d0] <;> simp only [dot, cross] <;> ring

/-- One candidate pair of touching points, for a sign and a root. -/
theorem touching_pair {r t σ β : Surd} {a b : ℝ} (hc : DenotesPt c C) (hr : Denotes r R)
    (hd : DenotesPt d D) (ht : Denotes t S) (hσ : Denotes σ a) (hβ : Denotes β b) :
    let n := Exact.scale (1 / Exact.norm2 (Exact.sub d c))
      (Exact.add (Exact.scale (σ * t - r) (Exact.sub d c))
        (Exact.scale β (Exact.perp (Exact.sub d c))))
    let N := (1 / dot (D - C) (D - C)) •
      ((a * S - R) • (D - C) + b • (-(D - C).2, (D - C).1))
    DenotesPt (Exact.sub c (Exact.scale r n)) (C - R • N) ∧
      DenotesPt (Exact.sub d (Exact.scale (σ * t) n)) (D - (a * S) • N) := by
  have E := hd.sub hc
  have M := DenotesPt.scale (Denotes.one.div E.norm2)
    ((DenotesPt.scale ((hσ.mul ht).sub hr) E).add (.scale hβ E.perp))
  exact ⟨hc.sub (.scale hr M), hd.sub (.scale (hσ.mul ht) M)⟩

/-- Every pair of touching points found is well formed. -/
theorem touching_fit {r t : Surd} (hc : DenotesPt c C) (hr : Denotes r R) (hd : DenotesPt d D)
    (ht : Denotes t S) : ∀ x ∈ Exact.touching c r d t,
      (∃ A, DenotesPt x.1 A) ∧ ∃ B, DenotesPt x.2 B := by
  intro x hx
  unfold Exact.touching at hx
  dsimp only at hx
  split at hx
  · cases hx
  obtain ⟨σ, m, hx⟩ := List.mem_flatMap.1 hx
  obtain ⟨a, A⟩ : ∃ a, Denotes σ a := by
    split at m
    · obtain rfl := List.mem_singleton.1 m
      exact ⟨_, Denotes.one⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl
      · exact ⟨_, .one⟩
      · exact ⟨_, Denotes.one.neg⟩
  have pair := fun {β : Surd} {b : ℝ} (h : Denotes β b) => touching_pair hc hr hd ht A h
  split at hx
  · obtain rfl := List.mem_singleton.1 hx
    exact ⟨⟨_, (pair .zero).1⟩, _, (pair .zero).2⟩
  · rename_i e
    split at hx
    · rename_i β hβ
      have B := sqrt?_denotes ((hd.sub hc).norm2.sub
        (((A.mul ht).sub hr).mul ((A.mul ht).sub hr))) e hβ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨⟨_, (pair B).1⟩, _, (pair B).2⟩
      · exact ⟨⟨_, (pair B.neg).1⟩, _, (pair B.neg).2⟩
    · cases hx
  · cases hx

/-- Every pair of touching points is found. -/
theorem touching_covers {r t : Surd} (hc : DenotesPt c C) (hr : Denotes r R) (hd : DenotesPt d D)
    (ht : Denotes t S) (h : Touches P Q C D R S) :
    ∃ x ∈ Exact.touching c r d t, DenotesPt x.1 P ∧ DenotesPt x.2 Q := by
  have E := hd.sub hc
  have N := E.norm2
  have T0 : t.isZero = false := by
    rw [← Bool.not_eq_true, ht.isZero]; exact h.pos_right.ne'
  obtain ⟨σ, κ, hσ, kk, k0, n, hP, hQ, hn⟩ := h.normal
  have N0 : (Exact.norm2 (Exact.sub d c)).isZero = false := by
    rw [← Bool.not_eq_true, N.isZero]
    intro z
    rw [z] at kk
    linarith [mul_self_nonneg (σ * S - R)]
  simp only [Exact.touching, N0, T0, Bool.false_eq_true, ite_false, List.mem_flatMap]
  obtain ⟨σ', m, h1⟩ : ∃ σ' ∈ ([1, -1] : List Surd), Denotes σ' σ := by
    rcases hσ with rfl | rfl
    · exact ⟨1, by simp, .one⟩
    · exact ⟨-1, by simp, Denotes.one.neg⟩
  have K := N.sub (((h1.mul ht).sub hr).mul ((h1.mul ht).sub hr))
  have pair := fun {β : Surd} {b : ℝ} (k : Denotes β b) => touching_pair hc hr hd ht h1 k
  rw [← kk] at K
  obtain ⟨β, hβ, B⟩ := sqrt?_spec K k0.le
  rw [Real.sqrt_mul_self_eq_abs] at B
  have sg := (sign_eq_one K.1).2 (by rw [K.2]; exact k0)
  rw [hn] at hP hQ
  rcases abs_choice κ with a | a <;> rw [a] at B
  · exact ⟨_, ⟨σ', m, by rw [sg]; simp only [hβ]; exact List.mem_cons_self ..⟩,
      (pair B).1.congr hP.symm, (pair B).2.congr hQ.symm⟩
  · have B := B.neg
    rw [neg_neg] at B
    exact ⟨_, ⟨σ', m, by
      rw [sg]; simp only [hβ]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩,
      (pair B).1.congr hP.symm, (pair B).2.congr hQ.symm⟩

end Sketch
