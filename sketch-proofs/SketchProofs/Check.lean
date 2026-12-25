/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import SketchProofs.Answers
import SketchProofs.Numbers
import SketchProofs.Plane

/-!
# What the exact checker's answer means

`Sketch.check_sound`: values that the exact checker accepts are a drawing that satisfies the sketch
over the real numbers, with the choices given as exceptions allowed on their boundary.

## Main definitions

* `Sketch.Reads`: the values found so far are exact forms of a drawing's positions and radii.
* `Sketch.Constraint.Good`: the dimensions of a constraint are well formed and not negative.
* `Sketch.Values.Fit`: every number found is well formed, and every radius is above zero.

## Main statements

* `Sketch.holds_spec`: a constraint that holds exactly on the values holds in the drawing.
* `Sketch.sign_spec`: the sign of a choice is that of its side in the drawing.
* `Sketch.satisfies_drawing`: well-formed values that pass the exact tests satisfy the sketch.
* `Sketch.check_sound`: the checker is sound.
-/

namespace Sketch

open LeanKernel Plane
open LeanKernel.Solid (P2)

variable {s : Sketch} {v : Values} {d : Drawing}

/-- Each position and radius in the values `v` is well formed and denotes the one of the drawing
`d`. Values that are missing say nothing. -/
structure Reads (v : Values) (d : Drawing) : Prop where
  /-- The positions found are those of the drawing. -/
  point : ∀ {i p}, v.point? i = some p → DenotesPt p (d.point i)
  /-- The radii found are those of the drawing. -/
  radius : ∀ {o r}, v.radius? o = some r → Denotes r (d.radius o)

/-- The dimensions of a constraint are well formed; a distance is not negative, and a radius is
above zero. -/
def Constraint.Good : Constraint → Prop
  | .fixed _ x y => x.Fit ∧ y.Fit
  | .distance _ _ r => r.Fit ∧ 0 ≤ r.val
  | .radius _ r => r.Fit ∧ 0 < r.val
  | _ => True

/-! ### Entities -/

theorem Ends.straight {l a b : ℕ} (h : s.Ends l a b) : s.isStraight l = true := by
  obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
  simp [isStraight, he, h]

theorem Centre.round {o c : ℕ} (h : s.Centre o c) : s.isRound o = true := by
  obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
  simp [isRound, he, h]

theorem Ends.not_round {l a b : ℕ} (h : s.Ends l a b) : s.isRound l = false := by
  obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
  cases e <;> simp_all [isRound, Entity.ends?, Entity.centre?]

theorem Centre.not_straight {o c : ℕ} (h : s.Centre o c) : s.isStraight o = false := by
  obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
  cases e <;> simp_all [isStraight, Entity.ends?, Entity.centre?]

theorem ends?_eq {l : ℕ} {p q : P2} (h : v.ends? s l = some (p, q)) :
    ∃ a b, s.Ends l a b ∧ v.point? a = some p ∧ v.point? b = some q := by
  simp only [Values.ends?, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨e, he, ⟨a, b⟩, hab, h⟩ := h
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨p', hp, q', hq, rfl, rfl⟩ := h
  exact ⟨a, b, Option.bind_eq_some_iff.2 ⟨e, he, hab⟩, hp, hq⟩

theorem round?_eq {o : ℕ} {p : P2} {r : Surd} (h : v.round? s o = some (p, r)) :
    ∃ c, s.Centre o c ∧ v.point? c = some p ∧ v.radius? o = some r := by
  simp only [Values.round?, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨e, he, c, hc, p', hp, r', hr, rfl, rfl⟩ := h
  exact ⟨c, Option.bind_eq_some_iff.2 ⟨e, he, hc⟩, hp, hr⟩

theorem Ends.not_point {l a b : ℕ} (h : s.Ends l a b) : s.isPoint l = false := by
  obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
  cases e <;> simp_all [isPoint, Entity.ends?, Entity.isPoint]

theorem entityFault_none (h : s.malformed = none) {i : ℕ} {e : Entity}
    (he : s.entity? i = some e) : s.entityFault i e = none := by
  unfold malformed at h
  split at h
  · cases h
  split_ifs at h
  simp only [orElse_none, List.findSome?_eq_none_iff] at h
  exact h.1 (e, i) (List.mk_mem_zipIdx_iff_getElem?.2 he)

theorem Ends.points (h : s.malformed = none) {l a b : ℕ} (hl : s.Ends l a b) :
    s.isPoint a = true ∧ s.isPoint b = true := by
  obtain ⟨e, he, hab⟩ := Option.bind_eq_some_iff.1 hl
  have f := entityFault_none h he
  cases e <;> simp [Entity.ends?] at hab <;> obtain ⟨rfl, rfl⟩ := hab <;>
    simp only [entityFault] at f <;> split_ifs at f with g <;> simpa using g

theorem Centre.point (h : s.malformed = none) {o c : ℕ} (ho : s.Centre o c) :
    s.isPoint c = true := by
  obtain ⟨e, he, hc⟩ := Option.bind_eq_some_iff.1 ho
  have f := entityFault_none h he
  cases e <;> simp [Entity.centre?] at hc <;> subst hc <;>
    simp only [entityFault] at f <;> split_ifs at f with g <;> simp_all

theorem Centre.not_point {o c : ℕ} (ho : s.Centre o c) : s.isPoint o = false := by
  obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 ho
  cases e <;> simp_all [isPoint, Entity.centre?, Entity.isPoint]

/-! ### Constraints and choices -/

/-- A constraint that holds exactly on the values holds in the drawing they denote. -/
theorem holds_spec (hv : Reads v d) (ne : ∀ l a b, s.Ends l a b → d.point a ≠ d.point b)
    (pos : ∀ o c, s.Centre o c → 0 < d.radius o) {c : Constraint} (hc : c.Good)
    (h : c.holds s v = some true) : c.Holds s d := by
  cases c with
  | fixed p x y =>
    simp only [Constraint.holds, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨q, hq, h⟩ := h
    exact ((hv.point hq).same (Q := (x.val, y.val)) ⟨.self hc.1, .self hc.2⟩).1 h
  | coincident p q =>
    simp only [Constraint.holds, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, h⟩ := h
    exact ((hv.point hx).same (hv.point hy)).1 h
  | distance p q r =>
    have R := Denotes.self hc.1
    simp only [Constraint.holds, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
    obtain ⟨x, hx, h⟩ := h
    have X := hv.point hx
    simp only [Constraint.Holds]
    split_ifs at h ⊢ with k
    · simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨y, hy, h⟩ := h
      exact (distance_eq_iff hc.2).2 ((((hv.point hy).sub X).norm2.beq (R.mul R)).1 h)
    · simp only [Option.bind_eq_some_iff, Option.some.injEq, exists_two] at h
      obtain ⟨y, z, hyz, h⟩ := h
      obtain ⟨a, b, hab, ha, hb⟩ := ends?_eq hyz
      have A := hv.point ha
      have U := (hv.point hb).sub A
      have K := U.cross (X.sub A)
      exact ⟨a, b, hab, (distLine_eq_iff (ne _ _ _ hab) hc.2).2
        (((K.mul K).beq ((R.mul R).mul U.norm2)).1 h)⟩
  | radius o r =>
    simp only [Constraint.holds, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨x, hx, h⟩ := h
    exact ((hv.radius hx).beq (.self hc.1)).1 h
  | angle l m a =>
    simp only [Constraint.holds, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, exists_two] at h
    obtain ⟨x, y, hl, z, w, hm, t, ht, h⟩ := h
    obtain ⟨p, q, hpq, hp, hq⟩ := ends?_eq hl
    obtain ⟨p', q', hpq', hp', hq'⟩ := ends?_eq hm
    exact ⟨p, q, p', q', hpq, hpq', ((turn_spec ((hv.point hq).sub (hv.point hp)) ht).cross
      ((hv.point hq').sub (hv.point hp'))).isZero.1 h⟩
  | parallel l m =>
    simp only [Constraint.holds, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, exists_two] at h
    obtain ⟨x, y, hl, z, w, hm, h⟩ := h
    obtain ⟨p, q, hpq, hp, hq⟩ := ends?_eq hl
    obtain ⟨p', q', hpq', hp', hq'⟩ := ends?_eq hm
    exact ⟨p, q, p', q', hpq, hpq', (((hv.point hq).sub (hv.point hp)).cross
      ((hv.point hq').sub (hv.point hp'))).isZero.1 h⟩
  | perpendicular l m =>
    simp only [Constraint.holds, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, exists_two] at h
    obtain ⟨x, y, hl, z, w, hm, h⟩ := h
    obtain ⟨p, q, hpq, hp, hq⟩ := ends?_eq hl
    obtain ⟨p', q', hpq', hp', hq'⟩ := ends?_eq hm
    exact ⟨p, q, p', q', hpq, hpq', (((hv.point hq).sub (hv.point hp)).dot
      ((hv.point hq').sub (hv.point hp'))).isZero.1 h⟩
  | horizontal l =>
    simp only [Constraint.holds, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, exists_two] at h
    obtain ⟨_, _, hl, h⟩ := h
    obtain ⟨p, q, hpq, hp, hq⟩ := ends?_eq hl
    exact ⟨p, q, hpq, (sub_eq_zero.1 (((hv.point hq).2.sub (hv.point hp).2).isZero.1 h)).symm⟩
  | vertical l =>
    simp only [Constraint.holds, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, exists_two] at h
    obtain ⟨_, _, hl, h⟩ := h
    obtain ⟨p, q, hpq, hp, hq⟩ := ends?_eq hl
    exact ⟨p, q, hpq, (sub_eq_zero.1 (((hv.point hq).1.sub (hv.point hp).1).isZero.1 h)).symm⟩
  | equal a b =>
    simp only [Constraint.holds, Option.bind_eq_bind, Option.pure_def] at h
    simp only [Constraint.Holds]
    split_ifs at h ⊢ with k
    · simp only [Option.bind_eq_some_iff, Option.some.injEq, exists_two] at h
      obtain ⟨x, y, hl, z, w, hm, h⟩ := h
      obtain ⟨p, q, hpq, hp, hq⟩ := ends?_eq hl
      obtain ⟨p', q', hpq', hp', hq'⟩ := ends?_eq hm
      refine ⟨p, q, p', q', hpq, hpq', congrArg Real.sqrt ?_⟩
      exact (((hv.point hq).sub (hv.point hp)).norm2.beq
        ((hv.point hq').sub (hv.point hp')).norm2).1 h
    · simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨x, hx, y, hy, h⟩ := h
      exact ((hv.radius hx).beq (hv.radius hy)).1 h
  | onObject p o =>
    simp only [Constraint.holds, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
    obtain ⟨x, hx, h⟩ := h
    have X := hv.point hx
    simp only [Constraint.Holds]
    split_ifs at h ⊢ with k
    · simp only [Option.bind_eq_some_iff, Option.some.injEq, exists_two] at h
      obtain ⟨y, z, hyz, h⟩ := h
      obtain ⟨a, b, hab, ha, hb⟩ := ends?_eq hyz
      exact ⟨a, b, hab, (((hv.point hb).sub (hv.point ha)).cross
        (X.sub (hv.point ha))).isZero.1 h⟩
    · simp only [Option.bind_eq_some_iff, Option.some.injEq, exists_round] at h
      obtain ⟨y, r, hyr, h⟩ := h
      obtain ⟨c, hc, hy, hr⟩ := round?_eq hyr
      have R := hv.radius hr
      exact ⟨c, hc, (distance_eq_iff (pos _ _ hc).le).2
        (((X.sub (hv.point hy)).norm2.beq (R.mul R)).1 h)⟩
  | tangent a b inner =>
    clear hc
    simp only [Constraint.Holds]
    by_cases k : (s.isRound a && s.isRound b) = true
    · rw [ite_eq_left k]
      obtain ⟨x, r, y, t, ha, hb, dis, h⟩ := holds_circles k h
      simp only [Constraint.distinctCircles, ha, hb, Bool.not_eq_true',
        Bool.and_eq_false_iff] at dis
      obtain ⟨c, hc, hx, hr⟩ := round?_eq ha
      obtain ⟨c', hc', hy, ht⟩ := round?_eq hb
      have R := hv.radius hr
      have T := hv.radius ht
      have X := hv.point hx
      have Y := hv.point hy
      refine ⟨c, c', hc, hc', ?_, ?_⟩
      · cases inner
        · simp only [Bool.false_eq_true, ite_false] at h ⊢
          rw [distance_eq_iff (add_pos (pos _ _ hc) (pos _ _ hc')).le]
          exact ((Y.sub X).norm2.beq ((R.add T).mul (R.add T))).1 h
        · simp only [ite_true] at h ⊢
          rw [distance_eq_iff (abs_nonneg _), abs_mul_abs_self]
          exact ((Y.sub X).norm2.beq ((R.sub T).mul (R.sub T))).1 h
      · refine dis.imp (fun h e => ?_) fun h e => ?_
        · rw [(X.same Y).2 e] at h; cases h
        · rw [(R.beq T).2 e] at h; cases h
    · rw [ite_eq_right k]
      obtain ⟨l, o, hlo, x, y, z, r, hl, ho, h⟩ := holds_line k h
      have touches : s.TouchesLine d l o := by
        obtain ⟨p, q, hpq, hp, hq⟩ := ends?_eq hl
        obtain ⟨c, hc, hz, hr⟩ := round?_eq ho
        have R := hv.radius hr
        have U := (hv.point hq).sub (hv.point hp)
        have K := U.cross ((hv.point hz).sub (hv.point hp))
        exact ⟨p, q, c, hpq, hc, (distLine_eq_iff (ne _ _ _ hpq) (pos _ _ hc).le).2
          (((K.mul K).beq ((R.mul R).mul U.norm2)).1 h)⟩
      split_ifs at hlo ⊢ <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj hlo <;> exact touches

/-- The exact sign of a choice is the sign of the real number it asks to be positive. -/
theorem sign_spec (hv : Reads v d) {c : Choice} {n : ℤ} (h : c.sign v = some n) :
    n = (SignType.sign (c.side d) : ℤ) := by
  have neg : ∀ {x : Surd} {r : ℝ}, Denotes x r → -x.sign = (SignType.sign (-r) : ℤ) := by
    intro x r hx
    rw [hx.sign, Left.sign_neg]; cases SignType.sign r <;> rfl
  cases c <;>
    simp only [Choice.sign, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
  case left p a b =>
    obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := h
    exact (((hv.point hz).sub (hv.point hy)).cross ((hv.point hx).sub (hv.point hy))).sign
  case right p a b =>
    obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := h
    exact neg (((hv.point hz).sub (hv.point hy)).cross ((hv.point hx).sub (hv.point hy)))
  case ahead p a b =>
    obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := h
    exact (((hv.point hx).sub (hv.point hy)).dot ((hv.point hz).sub (hv.point hy))).sign
  case behind p a b =>
    obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := h
    exact neg (((hv.point hx).sub (hv.point hy)).dot ((hv.point hz).sub (hv.point hy)))
  case east p a =>
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    exact ((hv.point hx).1.sub (hv.point hy).1).sign
  case west p a =>
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    exact neg (((hv.point hx).1.sub (hv.point hy).1)) |>.trans (by rw [neg_sub]; rfl)
  case north p a =>
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    exact ((hv.point hx).2.sub (hv.point hy).2).sign
  case south p a =>
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    exact neg (((hv.point hx).2.sub (hv.point hy).2)) |>.trans (by rw [neg_sub]; rfl)

/-! ### A well-formed sketch -/

theorem good_of_malformed (h : s.malformed = none) : ∀ c ∈ s.all, c.Good := by
  have w : ∀ c ∈ s.constraints, s.constraintFault c = none := by
    unfold malformed at h
    split at h
    · cases h
    split_ifs at h
    simp only [orElse_none, List.findSome?_eq_none_iff] at h
    exact h.2.1
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  · have f := w c hc
    cases c with
    | fixed p x y =>
      simp only [constraintFault] at f
      split_ifs at f with _ k
      simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at k
      exact ⟨fits_spec _ k.1, fits_spec _ k.2⟩
    | distance p q r =>
      simp only [constraintFault] at f
      split_ifs at f with _ _ _ k n
      simp only [Bool.not_eq_true', Bool.not_eq_false] at k
      have F := fits_spec _ k
      exact ⟨F, not_lt.1 fun l => n ((sign_neg F).2 l)⟩
    | radius o r =>
      simp only [constraintFault] at f
      split_ifs at f with _ k n
      simp only [Bool.not_eq_true', Bool.not_eq_false] at k
      have F := fits_spec _ k
      exact ⟨F, (sign_pos F).1 (not_le.1 n)⟩
    | _ => trivial
  · simp only [implied, List.mem_flatMap] at hc
    obtain ⟨⟨e, i⟩, -, hc⟩ := hc
    cases e <;> simp at hc
    rcases hc with rfl | rfl <;> trivial

/-! ### The checker -/

/-- Every number found is well formed, and every radius found is above zero. -/
structure Values.Fit (v : Values) : Prop where
  /-- The positions found are well formed. -/
  point : ∀ {i p}, v.point? i = some p → ∃ P, DenotesPt p P
  /-- The radii found are well formed and above zero. -/
  radius : ∀ {o r}, v.radius? o = some r → r.Fit ∧ 0 < r.val

/-- Well-formed values denote the numbers of their drawing. -/
theorem Values.Fit.reads (h : v.Fit) : Reads v v.drawing where
  point {i p} hp := by
    obtain ⟨P, A, B⟩ := h.point hp
    have e : v.drawing.point i = (p.1.val, p.2.val) := by simp [Values.drawing, hp]
    rw [e]
    exact ⟨.self A.1, .self B.1⟩
  radius {o r} hr := by
    have e : v.drawing.radius o = r.val := by simp [Values.drawing, hr]
    rw [e]
    exact .self (h.radius hr).1

theorem fit_of_valid (h : v.valid = true) : v.Fit := by
  simp only [Values.valid, Bool.and_eq_true, List.all_eq_true] at h
  constructor
  · intro i p hp
    have k := h.1 _ (point?_mem hp)
    change (fits p.1 && fits p.2) = true at k
    rw [Bool.and_eq_true] at k
    exact ⟨(_, _), .self (fits_spec _ k.1), .self (fits_spec _ k.2)⟩
  · intro o r hr
    have k := h.2 _ (radius?_mem hr)
    change (fits r && decide (r.sign > 0)) = true at k
    rw [Bool.and_eq_true, decide_eq_true_eq] at k
    have F := fits_spec _ k.1
    exact ⟨F, (sign_pos F).1 k.2⟩

/-- Two points that the checker finds apart are apart in the drawing. -/
theorem degenerate_ne (hr : Reads v d)
    (hc : ∀ i, s.isPoint i = true → (v.point? i).isSome) (h : Solve.degenerate s v = none)
    {i a b : ℕ} {e : Entity} (he : s.entity? i = some e)
    (hab : e.ends? = some (a, b) ∨ ∃ n c ccw, e = .arc n c a b ccw)
    (pa : s.isPoint a = true) (pb : s.isPoint b = true) : d.point a ≠ d.point b := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (hc a pa)
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (hc b pb)
  have k := List.findSome?_eq_none_iff.1 h (e, i) (List.mk_mem_zipIdx_iff_getElem?.2 he)
  intro z
  have m := ((hr.point hx).same (hr.point hy)).2 z
  rcases hab with hab | ⟨n, c, ccw, rfl⟩
  · cases e <;> simp [Entity.ends?] at hab <;> obtain ⟨rfl, rfl⟩ := hab <;>
      simp [hx, hy, m] at k
  · simp [hx, hy, m] at k

/-- Well-formed values that pass the exact tests are a drawing that satisfies the sketch: this is
what the checker and the solver have in common. -/
theorem satisfies_drawing {moot : List ℕ} (wf : s.malformed = none) (hv : v.Fit)
    (points : ∀ i, s.isPoint i = true → (v.point? i).isSome)
    (radii : ∀ o, s.isRound o = true → (v.radius? o).isSome)
    (nd : Solve.degenerate s v = none) (cons : ∀ c ∈ s.all, c.holds s v = some true)
    (choices : ∀ x ∈ s.choices.zipIdx,
      x.1.accepts v (Choice.mask s.choices.length moot) x.2 = true) :
    s.Satisfies moot v.drawing := by
  have hr := hv.reads
  have ne : ∀ l a b, s.Ends l a b → v.drawing.point a ≠ v.drawing.point b := by
    intro l a b hl
    obtain ⟨e, he, hab⟩ := Option.bind_eq_some_iff.1 hl
    exact degenerate_ne hr points nd he (.inl hab) (hl.points wf).1 (hl.points wf).2
  have pos : ∀ o c, s.Centre o c → 0 < v.drawing.radius o := by
    intro o c ho
    obtain ⟨r, hr'⟩ := Option.isSome_iff_exists.1 (radii o ho.round)
    rw [← (hr.radius hr').2]
    exact (hv.radius hr').2
  refine ⟨fun c m => holds_spec hr ne pos (good_of_malformed wf c m) (cons c m), ?_, ne, ?_, pos⟩
  · intro j c hj
    have k := choices (c, j) (List.mk_mem_zipIdx_iff_getElem?.2 hj)
    obtain ⟨n, hn, k⟩ := (Option.any_eq_true ..).1 k
    have e := sign_spec hr hn
    have lt : j < s.choices.length := (List.getElem?_eq_some_iff.1 hj).1
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq,
      Choice.mask_spec _ _ _ lt] at k
    have p : ∀ z : SignType, (z : ℤ) > 0 → z = 1 := by decide
    have q : ∀ z : SignType, (z : ℤ) = 0 → z = 0 := by decide
    rcases k with k | ⟨k, m⟩
    · exact .inl (sign_eq_one_iff.1 (p _ (e ▸ k)))
    · exact .inr ⟨m, sign_eq_zero_iff.1 (q _ (e ▸ k))⟩
  · intro i n c a b ccw he
    have f := entityFault_none wf he
    simp only [entityFault] at f
    split_ifs at f with g
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at g
    exact degenerate_ne hr points nd he (.inr ⟨n, c, ccw, rfl⟩) g.1.2 g.2

/-- **The checker is sound.** Values that it accepts are a drawing that satisfies the sketch, with
the choices given as exceptions allowed on their boundary. -/
theorem check_sound : Spec.CheckSound := by
  intro s v moot h
  obtain ⟨hc, wf, valid, nd, cons, choices⟩ := rejection_none (Option.isNone_iff_eq_none.1 h)
  refine satisfies_drawing wf (fit_of_valid valid) (fun i hi => ?_) (fun o ho => ?_) nd cons choices
  · obtain ⟨e, he, k⟩ := (Option.any_eq_true ..).1 hi
    exact (complete_spec hc he).1.trans k
  · obtain ⟨e, he, k⟩ := (Option.any_eq_true ..).1 ho
    exact (complete_spec hc he).2.trans k

end Sketch
