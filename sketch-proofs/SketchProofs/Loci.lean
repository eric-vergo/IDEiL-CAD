/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import SketchProofs.Meetings
import SketchProofs.Check

/-!
# What a plan says about a drawing

A construction step names directions, lengths and loci by the entities they are read from. Here each
gets its meaning in a drawing over the real numbers, and the solver's exact values are proved to be
those meanings.

## Main definitions

* `Sketch.Dir.real`, `Sketch.Len.real`: a direction and a length in a drawing.
* `Sketch.Locus.Has`: a point is on a locus.
* `Sketch.Step.Sound`: what a step says is true of a drawing.

## Main statements

* `Sketch.dir_spec`, `Sketch.len_spec`, `Sketch.shape_spec`: the solver's values of a direction, a
  length and a locus.
* `Sketch.shape_fit`, `Sketch.meet_fit`: the numbers of a locus, and every position found on two
  loci, are well formed.
* `Sketch.meet_spec`: a point on two loci is among the positions the solver finds.
-/

namespace Sketch

open LeanKernel Plane
open LeanKernel.Solid (P2)

variable {s : Sketch} {v : Values} {d : Drawing}

/-- A direction in a drawing. -/
noncomputable def Dir.real (d : Drawing) : Dir → ℝ × ℝ
  | .axis => (1, 0)
  | .of a b => d.point b - d.point a
  | .turn e a => rotate (a * Real.pi / 180) (e.real d)

/-- A length in a drawing. -/
noncomputable def Len.real (d : Drawing) : Len → ℝ
  | .given x => x.val
  | .radius o => d.radius o
  | .between a b => distance (d.point a) (d.point b)
  | .fromLine p l =>
    |cross (l.dir.real d) (d.point p - d.point l.through)| / length (l.dir.real d)
  | .add a b => a.real d + b.real d
  | .sub a b => a.real d - b.real d

/-- The dimensions written in a length are well formed. -/
def Len.Fit : Len → Prop
  | .given x => x.Fit
  | .add a b | .sub a b => a.Fit ∧ b.Fit
  | _ => True

/-- The dimensions written in a locus are well formed. -/
def Locus.Fit : Locus → Prop
  | .offset _ r | .circle _ r => r.Fit
  | _ => True

/-- The dimensions written in a step are well formed. -/
def Step.Fit : Step → Prop
  | .fix _ x y _ => x.Fit ∧ y.Fit
  | .same .. => True
  | .size _ r _ => r.Fit
  | .meet _ a b _ _ alts => a.Fit ∧ b.Fit ∧ ∀ t ∈ alts, t.1.Fit ∧ t.2.1.Fit
  | .touch _ _ _ r _ e _ _ => r.Fit ∧ e.Fit

/-- The point `X` is on the locus in the drawing `d`. -/
def Locus.Has (d : Drawing) (X : ℝ × ℝ) : Locus → Prop
  | .line l => cross (l.dir.real d) (X - d.point l.through) = 0
  | .offset l r => r.Fit ∧
    cross (l.dir.real d) (X - d.point l.through) * cross (l.dir.real d) (X - d.point l.through) =
      r.real d * r.real d * dot (l.dir.real d) (l.dir.real d)
  | .circle c r => r.Fit ∧ dot (X - d.point c) (X - d.point c) = r.real d * r.real d
  | .thales a b => dot (X - d.point a) (X - d.point b) = 0

/-- What a construction step says is true of the drawing `d`: the point it places is where it says,
and the radius it finds is the length it says. -/
def Step.Sound (d : Drawing) : Step → Prop
  | .fix p x y _ => DenotesPt (x, y) (d.point p)
  | .same p q _ => d.point p = d.point q
  | .meet p a b _ _ alts => a.Has d (d.point p) ∧ b.Has d (d.point p) ∧
    ∀ t ∈ alts, t.1.Has d (d.point p) ∧ t.2.1.Has d (d.point p)
  | .size o r _ => r.Fit ∧ d.radius o = r.real d
  | .touch p q c r c' e _ _ => r.Fit ∧ e.Fit ∧
    Touches (d.point p) (d.point q) (d.point c) (d.point c') (r.real d) (e.real d)

/-! ### Directions and lengths -/

theorem point_ok {i : ℕ} {p : P2} (h : Solve.point s v i = .ok p) : v.point? i = some p := by
  unfold Solve.point at h
  split at h
  · rename_i q e; rw [e]; exact congrArg some (Except.ok.inj h)
  · cases h

theorem dir_spec (hv : Reads v d) {uses : List ℕ} {D : Dir} {u : P2}
    (h : Solve.dir s v uses D = .ok u) : DenotesPt u (D.real d) ∧ D.real d ≠ 0 := by
  induction D generalizing u with
  | axis =>
    obtain rfl := ok_pure.1 h
    exact ⟨⟨.one, .zero⟩, fun k => one_ne_zero (congrArg Prod.fst k)⟩
  | of a b =>
    simp only [Solve.dir, ok_bind] at h
    obtain ⟨p, hp, q, hq, h⟩ := h
    have U := (hv.point (point_ok hp)).sub (hv.point (point_ok hq))
    split_ifs at h with z
    · cases h
    · obtain rfl := ok_pure.1 h
      exact ⟨U, fun k => z (U.isZero.2 k)⟩
  | turn e a ih =>
    simp only [Solve.dir, ok_bind] at h
    obtain ⟨w, hw, h⟩ := h
    split at h
    · rename_i x hx
      obtain rfl := ok_pure.1 h
      exact ⟨turn_spec (ih hw).1 hx, rotate_ne_zero _ (ih hw).2⟩
    · cases h

theorem lenAbs_spec {x : Surd} {r : ℝ} (hx : Denotes x r) : Denotes (Solve.len.abs x) |r| := by
  unfold Solve.len.abs
  split_ifs with k <;> rw [sign_neg hx.1, hx.2] at k
  · rw [abs_of_neg k]; exact hx.neg
  · rw [abs_of_nonneg (not_lt.1 k)]; exact hx

theorem len_spec (hv : Reads v d) {uses : List ℕ} {L : Len} {x : Surd} (hL : L.Fit)
    (h : Solve.len s v uses L = .ok x) : Denotes x (L.real d) := by
  induction L generalizing x with
  | given y => obtain rfl := ok_pure.1 h; exact .self hL
  | radius o =>
    simp only [Solve.len] at h
    split at h
    · rename_i r e; obtain rfl := ok_pure.1 h; exact hv.radius e
    · cases h
  | between a b =>
    simp only [Solve.len, ok_bind] at h
    obtain ⟨p, hp, q, hq, h⟩ := h
    have N := ((hv.point (point_ok hp)).sub (hv.point (point_ok hq))).norm2
    obtain ⟨y, hy, Y⟩ := sqrt?_spec N (dot_self_nonneg _)
    rw [hy] at h
    obtain rfl := ok_pure.1 h
    exact Y
  | fromLine p l =>
    simp only [Solve.len, ok_bind] at h
    obtain ⟨u, hu, q, hq, t, ht, h⟩ := h
    have U := (dir_spec hv hu).1
    obtain ⟨y, hy, Y⟩ := sqrt?_spec U.norm2 (dot_self_nonneg _)
    rw [hy] at h
    obtain rfl := ok_pure.1 h
    exact (lenAbs_spec (U.cross ((hv.point (point_ok hq)).sub (hv.point (point_ok ht))))).div Y
  | add a b iha ihb =>
    simp only [Solve.len, ok_bind] at h
    obtain ⟨y, hy, z, hz, h⟩ := h
    obtain rfl := ok_pure.1 h
    exact (iha hL.1 hy).add (ihb hL.2 hz)
  | sub a b iha ihb =>
    simp only [Solve.len, ok_bind] at h
    obtain ⟨y, hy, z, hz, h⟩ := h
    obtain rfl := ok_pure.1 h
    exact (iha hL.1 hy).sub (ihb hL.2 hz)

theorem len2_spec (hv : Reads v d) {uses : List ℕ} {L : Len} {x : Surd} (hL : L.Fit)
    (h : Solve.len2 s v uses L = .ok x) : Denotes x (L.real d * L.real d) := by
  have gen : ∀ {L : Len} {x : Surd}, L.Fit →
      (do let r ← Solve.len s v uses L; return r * r) = Except.ok x →
      Denotes x (L.real d * L.real d) := by
    intro L x hL h
    obtain ⟨y, hy, h⟩ := ok_bind.1 h
    obtain rfl := ok_pure.1 h
    exact (len_spec hv hL hy).mul (len_spec hv hL hy)
  cases L with
  | given y => obtain rfl := ok_pure.1 h; exact (Denotes.self hL).mul (.self hL)
  | between a b =>
    simp only [Solve.len2, ok_bind] at h
    obtain ⟨p, hp, q, hq, h⟩ := h
    obtain rfl := ok_pure.1 h
    exact ((hv.point (point_ok hp)).sub (hv.point (point_ok hq))).norm2.congr
      (length_mul_self _).symm
  | radius o => exact gen hL h
  | fromLine p l => exact gen hL h
  | add a b => exact gen hL h
  | sub a b => exact gen hL h

/-! ### Loci -/

/-- The numbers of one line or one circle are well formed, and no direction is zero. -/
def Solve.Shape.Fit : Solve.Shape → Prop
  | .lines ls => ∀ l ∈ ls, (∃ P, DenotesPt l.1 P) ∧ ∃ U, DenotesPt l.2 U ∧ U ≠ 0
  | .circle c r2 => (∃ C, DenotesPt c C) ∧ ∃ R, Denotes r2 R

/-- The point `X` is on one of the lines, or on the circle. -/
def Solve.Shape.Has (X : ℝ × ℝ) : Solve.Shape → Prop
  | .lines ls => ∃ l ∈ ls, ∃ P U, DenotesPt l.1 P ∧ DenotesPt l.2 U ∧ U ≠ 0 ∧ cross U (X - P) = 0
  | .circle c r2 => ∃ C R, DenotesPt c C ∧ Denotes r2 R ∧ dot (X - C) (X - C) = R

theorem Shape.fit_one {p u : P2} {P U : ℝ × ℝ} (hp : DenotesPt p P)
    (hu : DenotesPt u U ∧ U ≠ 0) : (Solve.Shape.lines [(p, u)]).Fit := by
  intro l hl
  rw [List.mem_singleton.1 hl]
  exact ⟨⟨P, hp⟩, U, hu⟩

theorem shape_fit (hv : Reads v d) {uses : List ℕ} {L : Locus} {S : Solve.Shape} (hL : L.Fit)
    (h : Solve.shape s v uses L = .ok S) : S.Fit := by
  cases L with
  | line l =>
    simp only [Solve.shape, ok_bind] at h
    obtain ⟨p, hp, u, hu, h⟩ := h
    obtain rfl := ok_pure.1 h
    exact Shape.fit_one (hv.point (point_ok hp)) (dir_spec hv hu)
  | offset l r =>
    simp only [Solve.shape, ok_bind] at h
    obtain ⟨p, hp, u, hu, x, hx, h⟩ := h
    have P := hv.point (point_ok hp)
    have U := dir_spec hv hu
    have L := len_spec hv hL hx
    split_ifs at h with z
    · obtain rfl := ok_pure.1 h
      exact Shape.fit_one P U
    · obtain ⟨a, ha, A⟩ := offset_spec P U.1 L true
      obtain ⟨b, hb, B⟩ := offset_spec P U.1 L false
      rw [ha, hb] at h
      obtain rfl := ok_pure.1 h
      exact fun l hl => (List.mem_cons.1 hl).elim
        (fun e => e ▸ ⟨⟨_, A⟩, _, U⟩) fun hl => Shape.fit_one B U l hl
  | circle c r =>
    simp only [Solve.shape, ok_bind] at h
    obtain ⟨p, hp, x, hx, h⟩ := h
    obtain rfl := ok_pure.1 h
    exact ⟨⟨_, hv.point (point_ok hp)⟩, _, len2_spec hv hL hx⟩
  | thales a b =>
    simp only [Solve.shape, ok_bind] at h
    obtain ⟨p, hp, q, hq, h⟩ := h
    obtain rfl := ok_pure.1 h
    have P := hv.point (point_ok hp)
    have Q := hv.point (point_ok hq)
    exact ⟨⟨_, DenotesPt.scale (Denotes.one.div (.ofNat 2)) (P.add Q)⟩, _,
      (Q.sub P).norm2.div (.ofNat 4)⟩

theorem Locus.Has.fit {L : Locus} {X : ℝ × ℝ} (h : L.Has d X) : L.Fit := by
  cases L <;> first | exact h.1 | trivial

theorem shape_spec (hv : Reads v d) {uses : List ℕ} {L : Locus} {S : Solve.Shape} {X : ℝ × ℝ}
    (hX : L.Has d X) (h : Solve.shape s v uses L = .ok S) : S.Fit ∧ S.Has X := by
  refine ⟨shape_fit hv hX.fit h, ?_⟩
  cases L with
  | line l =>
    simp only [Solve.shape, ok_bind] at h
    obtain ⟨p, hp, u, hu, h⟩ := h
    obtain rfl := ok_pure.1 h
    have U := dir_spec hv hu
    exact ⟨_, List.mem_singleton_self _, _, _, hv.point (point_ok hp), U.1, U.2, hX⟩
  | offset l r =>
    simp only [Solve.shape, ok_bind] at h
    obtain ⟨p, hp, u, hu, x, hx, h⟩ := h
    have P := hv.point (point_ok hp)
    have U := dir_spec hv hu
    have L := len_spec hv hX.1 hx
    split_ifs at h with z
    · obtain rfl := ok_pure.1 h
      refine ⟨_, List.mem_singleton_self _, _, _, P, U.1, U.2,
        mul_self_eq_zero.1 (hX.2.trans ?_)⟩
      rw [L.isZero.1 z]; ring
    · obtain ⟨a, ha, A⟩ := offset_spec P U.1 L true
      obtain ⟨b, hb, B⟩ := offset_spec P U.1 L false
      rw [ha, hb] at h
      obtain rfl := ok_pure.1 h
      obtain ⟨left, hl⟩ := on_offset U.2 hX.2
      cases left
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), _, _, B, U.1, U.2, hl⟩
      · exact ⟨_, List.mem_cons_self .., _, _, A, U.1, U.2, hl⟩
  | circle c r =>
    simp only [Solve.shape, ok_bind] at h
    obtain ⟨p, hp, x, hx, h⟩ := h
    obtain rfl := ok_pure.1 h
    exact ⟨_, _, hv.point (point_ok hp), len2_spec hv hX.1 hx, hX.2⟩
  | thales a b =>
    simp only [Solve.shape, ok_bind] at h
    obtain ⟨p, hp, q, hq, h⟩ := h
    obtain rfl := ok_pure.1 h
    have P := hv.point (point_ok hp)
    have Q := hv.point (point_ok hq)
    refine ⟨_, _, DenotesPt.scale (Denotes.one.div (.ofNat 2)) (P.add Q),
      (Q.sub P).norm2.div (.ofNat 4), ?_⟩
    simp only [Locus.Has, dot, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hX ⊢
    linear_combination hX

/-- Dropping repeats from a list adds nothing to it. -/
theorem dedup_mem {α : Type} {e : α → α → Bool} {F : α → Prop} {l : List α} (h : ∀ x ∈ l, F x) :
    ∀ x ∈ l.foldl (fun acc x => if acc.any (e x) then acc else acc ++ [x]) [], F x := by
  refine foldl_inv (P := fun r => ∀ x ∈ r, F x) l (by simp) fun acc y hy ha => ?_
  split_ifs
  · exact ha
  · exact List.forall_mem_append.2 ⟨ha, by simpa using h y hy⟩

/-- Dropping repeats from a list keeps, for each element, one that the test takes for it. -/
theorem dedup_spec {α : Type} {e : α → α → Bool} {F T : α → Prop}
    (he : ∀ x y, F x → F y → e x y = true → T x → T y) (l : List α) :
    ∀ acc : List α, (∀ x ∈ acc, F x) → (∀ x ∈ l, F x) → (∃ x, (x ∈ acc ∨ x ∈ l) ∧ T x) →
      let r := l.foldl (fun acc x => if acc.any (e x) then acc else acc ++ [x]) acc
      (∀ x ∈ r, F x) ∧ ∃ x ∈ r, T x := by
  induction l with
  | nil => rintro acc ha - ⟨x, hx, t⟩; exact ⟨ha, x, by simpa using hx, t⟩
  | cons y l ih =>
    rintro acc ha hl ⟨x, hx, t⟩
    have Fy := hl y (List.mem_cons_self ..)
    have hl' : ∀ x ∈ l, F x := fun x h => hl x (List.mem_cons_of_mem _ h)
    simp only [List.foldl_cons]
    split_ifs with k
    · refine ih acc ha hl' ?_
      rcases hx with hx | hx
      · exact ⟨x, .inl hx, t⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · obtain ⟨z, hz, ez⟩ := List.any_eq_true.1 k
          exact ⟨z, .inl hz, he _ _ Fy (ha z hz) ez t⟩
        · exact ⟨x, .inr hx, t⟩
    · refine ih _ ?_ hl' ?_
      · intro x h
        rcases List.mem_append.1 h with h | h
        · exact ha x h
        · rw [List.mem_singleton.1 h]; exact Fy
      · rcases hx with hx | hx
        · exact ⟨x, .inl (List.mem_append_left _ hx), t⟩
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact ⟨x, .inl (List.mem_append_right _ (List.mem_singleton_self _)), t⟩
          · exact ⟨x, .inr hx, t⟩

/-- Where a line or a circle meets another, as `Sketch.Solve.meet` takes them one by one. -/
def meetOne : Solve.Shape → Solve.Shape → Exact.Meet
  | .lines [(p, u)], .lines [(q, w)] => Exact.lineLine p u q w
  | .lines [(p, u)], .circle c r2 | .circle c r2, .lines [(p, u)] => Exact.lineCircle p u c r2
  | .circle c r2, .circle d s2 => Exact.circleCircle c r2 d s2
  | _, _ => .none

/-- The single curves of a shape. -/
def curves : Solve.Shape → List Solve.Shape
  | .lines ls => ls.map fun l => .lines [l]
  | c => [c]

theorem curves_fit {S : Solve.Shape} (h : S.Fit) : ∀ x ∈ curves S, x.Fit ∧
    ((∃ l, x = .lines [l]) ∨ ∃ c r, x = .circle c r) := by
  cases S with
  | lines ls =>
    intro x hx
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
    exact ⟨by simpa [Solve.Shape.Fit] using h l hl, .inl ⟨l, rfl⟩⟩
  | circle c r =>
    intro x hx
    rw [List.mem_singleton.1 hx]
    exact ⟨h, .inr ⟨c, r, rfl⟩⟩

theorem curves_has {S : Solve.Shape} {X : ℝ × ℝ} (h : S.Has X) : ∃ x ∈ curves S, x.Has X := by
  cases S with
  | lines ls =>
    obtain ⟨l, hl, h⟩ := h
    exact ⟨_, List.mem_map.2 ⟨l, hl, rfl⟩, l, List.mem_singleton_self _, h⟩
  | circle c r => exact ⟨_, List.mem_singleton_self _, h⟩

theorem meetOne_fit {S T : Solve.Shape} (hS : S.Fit) (hT : T.Fit) : (meetOne S T).Fit := by
  unfold meetOne
  split
  · obtain ⟨⟨_, P⟩, _, U, -⟩ := hS _ (List.mem_singleton_self _)
    obtain ⟨⟨_, Q⟩, _, W, -⟩ := hT _ (List.mem_singleton_self _)
    exact lineLine_fit P U Q W
  · obtain ⟨⟨_, P⟩, _, U, -⟩ := hS _ (List.mem_singleton_self _)
    obtain ⟨⟨_, C⟩, _, R⟩ := hT
    exact lineCircle_fit P U C R
  · obtain ⟨⟨_, P⟩, _, U, -⟩ := hT _ (List.mem_singleton_self _)
    obtain ⟨⟨_, C⟩, _, R⟩ := hS
    exact lineCircle_fit P U C R
  · obtain ⟨⟨_, C⟩, _, R⟩ := hS
    obtain ⟨⟨_, D⟩, _, R'⟩ := hT
    exact circleCircle_fit C R D R'
  · trivial

theorem meetOne_covers {S T : Solve.Shape} {X : ℝ × ℝ}
    (hS : (∃ l, S = .lines [l]) ∨ ∃ c r, S = .circle c r)
    (hT : (∃ l, T = .lines [l]) ∨ ∃ c r, T = .circle c r) (h : S.Has X) (k : T.Has X) :
    (meetOne S T).Covers X := by
  have line : ∀ {l : P2 × P2}, (Solve.Shape.lines [l]).Has X →
      ∃ P U, DenotesPt l.1 P ∧ DenotesPt l.2 U ∧ U ≠ 0 ∧ cross U (X - P) = 0 := by
    rintro l ⟨m, hm, h⟩; rwa [List.mem_singleton.1 hm] at h
  rcases hS with ⟨⟨p, u⟩, rfl⟩ | ⟨c, r, rfl⟩ <;> rcases hT with ⟨⟨q, w⟩, rfl⟩ | ⟨c', r', rfl⟩
  · obtain ⟨P, U, hP, hU, U0, h⟩ := line h
    obtain ⟨Q, W, hQ, hW, W0, k⟩ := line k
    exact lineLine_covers hP hU hQ hW U0 W0 h k
  · obtain ⟨P, U, hP, hU, U0, h⟩ := line h
    obtain ⟨C, R, hC, hR, k⟩ := k
    exact lineCircle_covers hP hU hC hR U0 h k
  · obtain ⟨P, U, hP, hU, U0, k⟩ := line k
    obtain ⟨C, R, hC, hR, h⟩ := h
    exact lineCircle_covers hP hU hC hR U0 k h
  · obtain ⟨C, R, hC, hR, h⟩ := h
    obtain ⟨C', R', hC', hR', k⟩ := k
    exact circleCircle_covers hC hR hC' hR' h k

/-- `Sketch.Solve.meet`, written with the two functions above. -/
theorem meet_eq (S T : Solve.Shape) : Solve.meet S T =
    let found := (curves S).flatMap fun x => (curves T).map fun y => meetOne x y
    if found.any fun | .whole => true | _ => false then none
    else some ((found.flatMap fun | .points ps => ps | _ => []).foldl
      (fun acc p => if acc.any (Exact.same p) then acc else acc ++ [p]) []) := rfl

/-- The points where the curves of two shapes meet are well formed. -/
theorem found_fit {S T : Solve.Shape} (hS : S.Fit) (hT : T.Fit) :
    ∀ p ∈ ((curves S).flatMap fun x => (curves T).map fun y => meetOne x y).flatMap
      fun | .points ps => ps | _ => [], ∃ P, DenotesPt p P := by
  intro p hp
  obtain ⟨m, hm, hp⟩ := List.mem_flatMap.1 hp
  obtain ⟨x, hx, hm⟩ := List.mem_flatMap.1 hm
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hm
  have f := meetOne_fit (curves_fit hS x hx).1 (curves_fit hT y hy).1
  revert f hp
  cases meetOne x y <;> simp [Exact.Meet.Fit]
  exact fun a b => b _ _ a

/-- Every position the solver finds is well formed. -/
theorem meet_fit {S T : Solve.Shape} {ps : List P2} (hS : S.Fit) (hT : T.Fit)
    (h : Solve.meet S T = some ps) : ∀ p ∈ ps, ∃ P, DenotesPt p P := by
  rw [meet_eq] at h
  dsimp only at h
  split_ifs at h with w
  obtain rfl := Option.some.inj h
  exact dedup_mem (found_fit hS hT)

/-- A point on both loci is among the positions the solver finds, unless the loci share a curve. -/
theorem meet_spec {S T : Solve.Shape} {X : ℝ × ℝ} {ps : List P2} (hS : S.Fit ∧ S.Has X)
    (hT : T.Fit ∧ T.Has X) (h : Solve.meet S T = some ps) : ∃ p ∈ ps, DenotesPt p X := by
  rw [meet_eq] at h
  dsimp only at h
  split_ifs at h with w
  obtain rfl := Option.some.inj h
  refine (dedup_spec (e := Exact.same) (F := fun p => ∃ P, DenotesPt p P)
    (T := fun p => DenotesPt p X) ?_ _ [] (by simp) (found_fit hS.1 hT.1) ?_).2
  · rintro x y ⟨P, hP⟩ ⟨Q, hQ⟩ e t
    exact hQ.congr ((t.same hQ).1 e).symm
  · obtain ⟨x, hx, X1⟩ := curves_has hS.2
    obtain ⟨y, hy, Y1⟩ := curves_has hT.2
    have c := meetOne_covers (curves_fit hS.1 x hx).2 (curves_fit hT.1 y hy).2 X1 Y1
    have m : meetOne x y ∈ (curves S).flatMap fun x => (curves T).map fun y => meetOne x y :=
      List.mem_flatMap.2 ⟨x, hx, List.mem_map.2 ⟨y, hy, rfl⟩⟩
    generalize meetOne x y = M at c m
    cases M with
    | none => exact c.elim
    | whole => exact (w (List.any_eq_true.2 ⟨_, m, rfl⟩)).elim
    | points qs =>
      obtain ⟨p, hp, t⟩ := c
      exact ⟨p, .inr (List.mem_flatMap.2 ⟨_, m, hp⟩), t⟩

end Sketch
