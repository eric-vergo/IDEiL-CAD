/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import SketchProofs.Statements

/-!
# The sketcher's exact numbers as real numbers

This file relates the sketcher's computations on exact numbers to the real numbers they denote. The
relation `Sketch.Denotes x r` says that the exact number `x` is well formed and has the value `r`.
It is kept by every operation the sketcher uses.

## Main definitions

* `Sketch.Denotes`: an exact number is well formed and denotes a real number.
* `Sketch.DenotesPt`: the same for a point or a vector.

## Main statements

* `Sketch.fits_spec`: a number that `Sketch.fits` accepts is well formed.
* `Sketch.sqrt?_spec`: the sketcher finds the square root of every number that is not negative.
* `Sketch.cosSin_spec`: the sketcher's exact cosine and sine are right.
-/

namespace Sketch

open LeanKernel Plane
open LeanKernel.Solid (P2)

/-! ### Well-formed numbers -/

theorem mem_roots (x g : Surd) : g ∈ x.roots ↔ g ∈ roots x := by
  induction x with
  | flat => simp [Surd.roots, roots]
  | ext a b r iha ihb ihr => simp [Surd.roots, roots, iha, ihb, ihr]

theorem sign_eq_one {x : Surd} (h : x.Fit) : x.sign = 1 ↔ 0 < x.val := by
  have z : ∀ s : SignType, (s : ℤ) = 1 ↔ s = 1 := by decide
  rw [Surd.sign_spec h, z, sign_eq_one_iff]

theorem sign_pos {x : Surd} (h : x.Fit) : x.sign > 0 ↔ 0 < x.val := by
  have z : ∀ s : SignType, (s : ℤ) > 0 ↔ s = 1 := by decide
  rw [Surd.sign_spec h, z, sign_eq_one_iff]

theorem sign_neg {x : Surd} (h : x.Fit) : x.sign < 0 ↔ x.val < 0 := by
  have z : ∀ s : SignType, (s : ℤ) < 0 ↔ s = -1 := by decide
  rw [Surd.sign_spec h, z, sign_eq_neg_one_iff]

theorem fits_spec : Spec.Fits := by
  intro x h
  induction x with
  | flat x => simpa [fits, Surd.Fit, Flat.Fit] using h
  | ext a b r iha ihb ihr =>
    simp only [fits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_append] at h
    obtain ⟨⟨⟨⟨ha, hb⟩, hr⟩, hs⟩, ho⟩ := h
    refine ⟨iha ha, ihb hb, ihr hr, (sign_pos (ihr hr)).1 hs, fun g hg => ho g ?_⟩
    simpa [mem_roots] using hg

/-! ### Numbers and the reals they denote -/

/-- The exact number `x` is well formed, and its value is the real number `r`. -/
def Denotes (x : Surd) (r : ℝ) : Prop := x.Fit ∧ x.val = r

namespace Denotes

variable {x y : Surd} {r t : ℝ}

theorem self (h : x.Fit) : Denotes x x.val := ⟨h, rfl⟩

theorem ofRat (q : ℚ) : Denotes (Surd.ofRat q) q := ⟨Surd.fit_ofRat q, Surd.val_ofRat q⟩

theorem zero : Denotes 0 0 := ⟨Surd.fit_ofRat _, Surd.val_nil⟩

theorem one : Denotes 1 1 := ⟨Surd.fit_ofRat _, Surd.val_one⟩

theorem ofNat (n : ℕ) [n.AtLeastTwo] : Denotes (OfNat.ofNat n) (OfNat.ofNat n) :=
  ofNat_fit_val n

theorem add (hx : Denotes x r) (hy : Denotes y t) : Denotes (x + y) (r + t) :=
  ⟨(Surd.add_fit hx.1 hy.1).1, by rw [Surd.val_add, hx.2, hy.2]⟩

theorem sub (hx : Denotes x r) (hy : Denotes y t) : Denotes (x - y) (r - t) :=
  ⟨(Surd.sub_fit hx.1 hy.1).1, by rw [Surd.val_sub, hx.2, hy.2]⟩

theorem neg (hx : Denotes x r) : Denotes (-x) (-r) :=
  ⟨(Surd.neg_fit hx.1).1, by rw [Surd.val_neg, hx.2]⟩

theorem mul (hx : Denotes x r) (hy : Denotes y t) : Denotes (x * y) (r * t) :=
  ⟨(Surd.mul_fit hx.1 hy.1).1, by rw [Surd.val_mul hx.1.real hy.1.real, hx.2, hy.2]⟩

theorem div (hx : Denotes x r) (hy : Denotes y t) : Denotes (x / y) (r / t) :=
  ⟨(Surd.div_spec hx.1 hy.1).1, by rw [(Surd.div_spec hx.1 hy.1).2, hx.2, hy.2]⟩

theorem isZero (hx : Denotes x r) : x.isZero = true ↔ r = 0 := by
  rw [Surd.isZero_spec hx.1, hx.2]

theorem beq (hx : Denotes x r) (hy : Denotes y t) : (x == y) = true ↔ r = t := by
  rw [Surd.beq_spec hx.1 hy.1, hx.2, hy.2]

theorem sign (hx : Denotes x r) : x.sign = (SignType.sign r : ℤ) := by
  rw [Surd.sign_spec hx.1, hx.2]

theorem congr (hx : Denotes x r) (h : r = t) : Denotes x t := h ▸ hx

end Denotes

/-- The exact point or vector `p` is well formed and denotes the real one `P`. -/
def DenotesPt (p : P2) (P : ℝ × ℝ) : Prop := Denotes p.1 P.1 ∧ Denotes p.2 P.2

namespace DenotesPt

variable {p q : P2} {P Q : ℝ × ℝ} {k : Surd} {t : ℝ}

theorem add (hp : DenotesPt p P) (hq : DenotesPt q Q) : DenotesPt (Exact.add p q) (P + Q) :=
  ⟨hp.1.add hq.1, hp.2.add hq.2⟩

theorem sub (hp : DenotesPt p P) (hq : DenotesPt q Q) : DenotesPt (Exact.sub p q) (P - Q) :=
  ⟨hp.1.sub hq.1, hp.2.sub hq.2⟩

theorem scale (hk : Denotes k t) (hp : DenotesPt p P) : DenotesPt (Exact.scale k p) (t • P) :=
  ⟨hk.mul hp.1, hk.mul hp.2⟩

theorem perp (hp : DenotesPt p P) : DenotesPt (Exact.perp p) (-P.2, P.1) := ⟨hp.2.neg, hp.1⟩

theorem dot (hp : DenotesPt p P) (hq : DenotesPt q Q) :
    Denotes (Exact.dot p q) (Plane.dot P Q) :=
  (hp.1.mul hq.1).add (hp.2.mul hq.2)

theorem cross (hp : DenotesPt p P) (hq : DenotesPt q Q) :
    Denotes (Exact.cross p q) (Plane.cross P Q) :=
  (hp.1.mul hq.2).sub (hp.2.mul hq.1)

theorem norm2 (hp : DenotesPt p P) : Denotes (Exact.norm2 p) (Plane.dot P P) := hp.dot hp

theorem same (hp : DenotesPt p P) (hq : DenotesPt q Q) : Exact.same p q = true ↔ P = Q := by
  rw [Exact.same, Bool.and_eq_true, hp.1.beq hq.1, hp.2.beq hq.2, Prod.ext_iff]

theorem isZero (hp : DenotesPt p P) : Exact.isZero p = true ↔ P = 0 := by
  rw [Exact.isZero, Bool.and_eq_true, hp.1.isZero, hp.2.isZero, Prod.ext_iff]; rfl

theorem congr (hp : DenotesPt p P) (h : P = Q) : DenotesPt p Q := h ▸ hp

end DenotesPt

theorem exists_two {p : P2 × P2 → Prop} : (∃ x, p x) ↔ ∃ a b, p (a, b) := Prod.exists

theorem exists_round {p : P2 × Surd → Prop} : (∃ x, p x) ↔ ∃ a r, p (a, r) := Prod.exists

/-! ### Square roots -/

theorem rootParts_go_isSome (fuel d s k m : ℕ) :
    (Flat.rootParts.go fuel d s k m).isSome := by
  induction fuel generalizing d s k m with
  | zero => simp [Flat.rootParts.go]
  | succ n ih =>
    rw [Flat.rootParts.go]
    split_ifs
    · simp
    all_goals exact ih ..

theorem rootParts_isSome (n : ℕ) : (Flat.rootParts n).isSome := by
  unfold Flat.rootParts
  dsimp only
  split_ifs
  · simp
  · exact rootParts_go_isSome ..

theorem sqrtRat?_isSome {q : ℚ} (h : 0 ≤ q) : (Surd.sqrtRat? q).isSome := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (rootParts_isSome q.num.toNat)
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (rootParts_isSome q.den)
  rw [Surd.sqrtRat?, Option.isSome_map, Flat.sqrtRat?, ite_eq_right (not_lt.2 h)]
  split_ifs
  · rfl
  · simp [ha, hb]

theorem content_nonneg (x : Surd) : 0 ≤ x.content := by
  have mk : ∀ a b : ℕ, (0 : ℚ) ≤ mkRat a b := fun a b => by
    rw [Rat.mkRat_eq_div]; positivity
  cases x with
  | flat x =>
    rw [Surd.content]
    have key : ∀ (l : List (ℕ × ℚ)) (c : ℚ), 0 ≤ c → 0 ≤ l.foldl (fun c t =>
        mkRat (c.num.natAbs.gcd t.2.num.natAbs) (c.den.lcm t.2.den)) c := by
      intro l
      induction l with
      | nil => exact fun c h => h
      | cons t l ih => exact fun c _ => ih _ (mk _ _)
    exact key _ _ le_rfl
  | ext a b r => exact mk _ _

/-- A positive number kept under a new root, with its content taken out, is its square root. -/
theorem newRoot_spec {x c : Surd} (hx : x.Fit) (h0 : 0 < x.val)
    (hc : Surd.sqrtRat? x.content = some c) :
    Denotes (.ext 0 c (x * Surd.ofRat x.content⁻¹)) (√x.val) := by
  have C := Surd.sqrtRat_spec' hc
  have c0 : x.content ≠ 0 := fun k => h0.ne' (Surd.content_spec k)
  have cp : (0 : ℝ) < x.content := by exact_mod_cast lt_of_le_of_ne C.2.2 (Ne.symm c0)
  have m := (Denotes.self hx).mul (Denotes.ofRat x.content⁻¹)
  have flat : c.roots = ∅ := by
    obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.1 hc; rfl
  refine ⟨⟨Surd.fit_ofRat _, C.1, m.1, by rw [m.2]; push_cast; positivity, ?_⟩, ?_⟩
  · rw [flat]; simp [Surd.roots, OfNat.ofNat, Surd.ofRat]
  · simp only [Surd.val]
    rw [Surd.val_nil, C.2.1, m.2, zero_add, ← Real.sqrt_mul cp.le]
    congr 1; push_cast; field_simp

theorem root?_isSome {x : Surd} (hx : x.Fit) (h0 : 0 ≤ x.val) : (x.root?).isSome := by
  unfold Surd.root?
  cases e : x.sqrt? with
  | some z => simp
  | none =>
    rw [Option.orElse_none]
    rcases h0.eq_or_lt with h | h
    · rw [(Surd.sign_eq_zero hx).2 h.symm]; rfl
    · rw [(sign_eq_one hx).2 h]
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (sqrtRat?_isSome (content_nonneg x))
      simp [hc]

/-- The sketcher finds the square root of every well-formed number that is not negative. -/
theorem sqrt?_spec {x : Surd} {r : ℝ} (hx : Denotes x r) (h0 : 0 ≤ r) :
    ∃ y, Exact.sqrt? x = some y ∧ Denotes y (√r) := by
  obtain ⟨hx, rfl⟩ := hx
  unfold Exact.sqrt?
  split_ifs
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (root?_isSome hx h0)
    have s := Surd.root_spec hx hy
    exact ⟨y, hy, s.1, s.2.1⟩
  · rcases h0.eq_or_lt with h | h
    · rw [(Surd.sign_eq_zero hx).2 h.symm]
      exact ⟨0, rfl, by rw [← h, Real.sqrt_zero]; exact Denotes.zero⟩
    · rw [(sign_eq_one hx).2 h]
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (sqrtRat?_isSome (content_nonneg x))
      exact ⟨_, by simp [hc], newRoot_spec hx h hc⟩

/-! ### Angles -/

theorem cosSin_spec : Spec.CosSin := by
  intro a z h
  simp only [Exact.cosSin, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
    Option.pure_def, Option.some.injEq] at h
  obtain ⟨c, s, hr, rfl⟩ := h
  obtain ⟨hc, hs, vc, vs⟩ := rooted_spec hr
  set n : ℤ := (a / 90).floor with hn
  dsimp only at hc hs vc vs
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (((a - 90 * n : ℚ) : ℝ) * Real.pi / 180) := ⟨_, rfl⟩
  rw [← ht] at vc vs
  have e : (a : ℝ) * Real.pi / 180 =
      t + ((n % 4 : ℤ) : ℝ) * (Real.pi / 2) + ((n / 4 : ℤ) : ℝ) * (2 * Real.pi) := by
    have : (n : ℝ) = 4 * ((n / 4 : ℤ) : ℝ) + ((n % 4 : ℤ) : ℝ) := by
      exact_mod_cast (Int.mul_ediv_add_emod n 4).symm
    rw [ht]; push_cast; rw [this]; ring
  have m0 := Int.emod_nonneg n (by norm_num : (4 : ℤ) ≠ 0)
  have m4 := Int.emod_lt_of_pos n (by norm_num : (0 : ℤ) < 4)
  rw [e]
  have nc := Surd.neg_fit hc
  have ns := Surd.neg_fit hs
  simp only [Val.IsTurn, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  obtain h | h | h | h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  · simp [h, hc, hs, vc, vs]
  · have k : t + ((1 : ℤ) : ℝ) * (Real.pi / 2) = t + Real.pi / 2 := by push_cast; ring
    rw [h, k, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    exact ⟨ns.1, hc, (Surd.val_neg _).trans (congrArg _ vs), vc⟩
  · have k : t + ((2 : ℤ) : ℝ) * (Real.pi / 2) = t + Real.pi := by push_cast; ring
    rw [h, k, Real.cos_add_pi, Real.sin_add_pi]
    exact ⟨nc.1, ns.1, (Surd.val_neg _).trans (congrArg _ vc),
      (Surd.val_neg _).trans (congrArg _ vs)⟩
  · have k : t + ((3 : ℤ) : ℝ) * (Real.pi / 2) = t + Real.pi / 2 + Real.pi := by push_cast; ring
    rw [h, k, Real.cos_add_pi, Real.sin_add_pi, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    exact ⟨hs, nc.1, vs.trans (neg_neg _).symm, (Surd.val_neg _).trans (congrArg _ vc)⟩

/-- An exact vector turned by an angle is the real one turned by it. -/
theorem turn_spec {u w : P2} {U : ℝ × ℝ} {a : ℚ} (hu : DenotesPt u U)
    (h : Exact.turn u a = some w) : DenotesPt w (rotate (a * Real.pi / 180) U) := by
  simp only [Exact.turn, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
    Option.pure_def, Option.some.injEq] at h
  obtain ⟨c, s, hcs, rfl⟩ := h
  obtain ⟨hc, hs, vc, vs⟩ := cosSin_spec a _ hcs
  have C : Denotes c (Real.cos (a * Real.pi / 180)) := ⟨hc, vc⟩
  have S : Denotes s (Real.sin (a * Real.pi / 180)) := ⟨hs, vs⟩
  exact ⟨(C.mul hu.1).sub (S.mul hu.2), (S.mul hu.1).add (C.mul hu.2)⟩

end Sketch
