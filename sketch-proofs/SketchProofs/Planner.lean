/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import SketchProofs.Loci
import SketchProofs.Moves

/-!
# Every step of a plan follows from the sketch

The planner names the loci of each point by the constraints that give them. Here it is proved that
it names them rightly: in every drawing that satisfies the sketch, each point is on the loci of its
step, and each radius is the length of its step.

## Main definitions

* `Sketch.DirsOk`: the directions the planner knows are those of the lines in a drawing.
* `Sketch.LineOk`: a line the planner knows is the line through a straight entity.

## Main statements

* `Sketch.dirsNow_ok`: the planner's directions are right.
* `Sketch.loci_sound`: so are its loci.
-/

namespace Sketch

open LeanKernel Plane Plan

variable {s : Sketch} {d : Drawing} {moot : List ℕ}

/-! ### Entities and constraints as the planner reads them -/

theorem getD_toArray {α : Type} (l : List α) (i : ℕ) (e : α) :
    l.toArray.getD i e = (l[i]?).getD e := by simp [Array.getD_eq_getD_getElem?]

theorem Ends.inj {l a b a' b' : ℕ} (h : s.Ends l a b) (k : s.Ends l a' b') : a = a' ∧ b = b' := by
  have := h.symm.trans k; simpa using this

theorem Centre.inj {o c c' : ℕ} (h : s.Centre o c) (k : s.Centre o c') : c = c' := by
  have := h.symm.trans k; simpa using this

theorem ctx_ends {l a b : ℕ} (h : (Ctx.of s).ends l = some (a, b)) : s.Ends l a b := by
  change (s.entities.toArray.getD l default).ends? = _ at h
  rw [getD_toArray] at h
  change (s.entities[l]?).bind _ = _
  cases e : s.entities[l]? with
  | none => rw [e] at h; cases h
  | some x => rw [e] at h; exact h

theorem ctx_centre {o c : ℕ} (h : (Ctx.of s).centre o = some c) : s.Centre o c := by
  change (s.entities.toArray.getD o default).centre? = _ at h
  rw [getD_toArray] at h
  change (s.entities[o]?).bind _ = _
  cases e : s.entities[o]? with
  | none => rw [e] at h; cases h
  | some x => rw [e] at h; exact h

theorem ctx_straight {l : ℕ} (h : (Ctx.of s).straight l = true) : ∃ a b, s.Ends l a b := by
  obtain ⟨⟨a, b⟩, h⟩ := Option.isSome_iff_exists.1 h
  exact ⟨a, b, ctx_ends h⟩

theorem ctx_round {o : ℕ} (h : (Ctx.of s).round o = true) : ∃ c, s.Centre o c := by
  obtain ⟨c, h⟩ := Option.isSome_iff_exists.1 h
  exact ⟨c, ctx_centre h⟩

theorem ctx_point {l a b : ℕ} (h : (Ctx.of s).point l = true) (k : s.Ends l a b) : False := by
  change (s.entities.toArray.getD l default).isPoint = _ at h
  rw [getD_toArray] at h
  have n := k.not_point
  obtain ⟨e, he, -⟩ := Option.bind_eq_some_iff.1 k
  change s.entities[l]? = _ at he
  rw [he] at h
  rw [isPoint, entity?, he] at n
  exact Bool.false_ne_true (n.symm.trans h)

/-- A constraint the planner looks up is one of the sketch, or stands for a place past the end. -/
theorem ctx_con (k : ℕ) : (Ctx.of s).cons.getD k default ∈ s.all ∨
    (Ctx.of s).cons.getD k default = default := by
  change s.all.toArray.getD k default ∈ _ ∨ s.all.toArray.getD k default = _
  rw [getD_toArray]
  cases e : s.all[k]? with
  | none => exact .inr rfl
  | some c => exact .inl (List.mem_of_getElem? e)

theorem zip_mem {c : Constraint} {k : ℕ} (h : (c, k) ∈ (Ctx.of s).cons.zipIdx.toList) :
    c ∈ s.all := by
  exact List.mem_of_getElem? (zipIdx_mem h)

theorem ctx_rim {o p : ℕ} (h : (Ctx.of s).rim o p = true) :
    Constraint.onObject p o ∈ s.all ∧ ∃ c, s.Centre o c := by
  have m : (p, o) ∈ (Ctx.of s).rims := by simpa [Ctx.rim] using h
  obtain ⟨c, hc, h⟩ := List.mem_filterMap.1 m
  split at h
  · split_ifs at h with r
    obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa using h
    exact ⟨hc, ctx_round r⟩
  · cases h

theorem rims_mem {o p : ℕ} (h : (p, o) ∈ (Ctx.of s).rims) : (Ctx.of s).rim o p = true := by
  simpa [Ctx.rim] using h

/-! ### What the constraints say -/

namespace Satisfies

variable (S : s.Satisfies moot d)
include S

theorem ne {l a b : ℕ} (h : s.Ends l a b) : d.point b - d.point a ≠ 0 :=
  sub_ne_zero.2 (S.ends_ne _ _ _ h).symm

theorem on_circle {p o c : ℕ} (h : Constraint.onObject p o ∈ s.all) (hc : s.Centre o c) :
    dot (d.point p - d.point c) (d.point p - d.point c) = d.radius o * d.radius o := by
  have k := S.constraints _ h
  simp only [Constraint.Holds, hc.not_straight, Bool.false_eq_true, ite_false] at k
  obtain ⟨c', hc', k⟩ := k
  obtain rfl := hc.inj hc'
  exact (distance_eq_iff (S.radius_pos _ _ hc).le).1 k

theorem on_line {p o a b : ℕ} (h : Constraint.onObject p o ∈ s.all) (hl : s.Ends o a b) :
    cross (d.point b - d.point a) (d.point p - d.point a) = 0 := by
  have k := S.constraints _ h
  simp only [Constraint.Holds, hl.straight, ite_true] at k
  obtain ⟨a', b', hl', k⟩ := k
  obtain ⟨rfl, rfl⟩ := hl.inj hl'
  exact k

theorem touches_line {a b l o p q c : ℕ} {inner : Bool} (h : Constraint.tangent a b inner ∈ s.all)
    (hl : s.Ends l p q) (ho : s.Centre o c) (e : a = l ∧ b = o ∨ a = o ∧ b = l) :
    cross (d.point q - d.point p) (d.point c - d.point p) *
      cross (d.point q - d.point p) (d.point c - d.point p) =
      d.radius o * d.radius o * dot (d.point q - d.point p) (d.point q - d.point p) := by
  have k : s.TouchesLine d l o := by
    have k := S.constraints _ h
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa [Constraint.Holds, hl.straight, hl.not_round] using k
    · simpa [Constraint.Holds, ho.not_straight, hl.not_round] using k
  obtain ⟨p', q', c', hl', ho', k⟩ := k
  obtain ⟨rfl, rfl⟩ := hl.inj hl'
  obtain rfl := ho.inj ho'
  exact (distLine_eq_iff (S.ends_ne _ _ _ hl) (S.radius_pos _ _ ho).le).1 k

theorem touches_circle {o o' c c' : ℕ} {inner : Bool}
    (h : Constraint.tangent o o' inner ∈ s.all) (ho : s.Centre o c) (ho' : s.Centre o' c') :
    distance (d.point c) (d.point c') =
      (if inner then |d.radius o - d.radius o'| else d.radius o + d.radius o') := by
  have k := S.constraints _ h
  simp only [Constraint.Holds, ho.round, ho'.round, Bool.and_self, ite_true] at k
  obtain ⟨x, y, hx, hy, k, -⟩ := k
  obtain rfl := ho.inj hx
  obtain rfl := ho'.inj hy
  exact k

/-- The signed second radius: the centres are `|r + t|` apart. -/
theorem touches_circle' {o o' c c' : ℕ} {inner : Bool}
    (h : Constraint.tangent o o' inner ∈ s.all) (ho : s.Centre o c) (ho' : s.Centre o' c') :
    ∃ t, t * t = d.radius o' * d.radius o' ∧
      (if inner then d.radius o - d.radius o' else d.radius o + d.radius o') = d.radius o + t ∧
      dot (d.point c' - d.point c) (d.point c' - d.point c) =
        (d.radius o + t) * (d.radius o + t) := by
  have k := S.touches_circle h ho ho'
  cases inner
  · refine ⟨_, rfl, rfl, ?_⟩
    exact (distance_eq_iff (add_pos (S.radius_pos _ _ ho) (S.radius_pos _ _ ho')).le).1 k
  · refine ⟨-d.radius o', by ring, by simp [sub_eq_add_neg], ?_⟩
    rw [← sub_eq_add_neg, ← abs_mul_abs_self]
    exact (distance_eq_iff (abs_nonneg _)).1 k

/-- The direction of `m` is that of `l` turned by `a` degrees, up to a half turn. -/
theorem turned {c : Constraint} (h : c ∈ s.all) {l m : ℕ} {a : ℚ}
    (e : c = .parallel l m ∧ a = 0 ∨ c = .perpendicular l m ∧ a = 90 ∨ c = .angle l m a) :
    ∃ p q p' q', s.Ends l p q ∧ s.Ends m p' q' ∧
      cross (rotate (a * Real.pi / 180) (d.point q - d.point p)) (d.point q' - d.point p') = 0 := by
  have k := S.constraints _ h
  rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl
  · obtain ⟨p, q, p', q', h1, h2, k⟩ := k
    refine ⟨p, q, p', q', h1, h2, ?_⟩
    rw [show ((0 : ℚ) : ℝ) * Real.pi / 180 = 0 by simp, rotate_zero]; exact k
  · obtain ⟨p, q, p', q', h1, h2, k⟩ := k
    refine ⟨p, q, p', q', h1, h2, ?_⟩
    rw [show ((90 : ℚ) : ℝ) * Real.pi / 180 = Real.pi / 2 by push_cast; ring, rotate_quarter]
    simp only [cross, dot] at k ⊢; linear_combination -k
  · exact k

end Satisfies

/-! ### Directions -/

/-- Each direction the planner knows is not zero, and is that of its line in the drawing. -/
def DirsOk (s : Sketch) (d : Drawing) (dirs : Array (Option DirInfo)) : Prop :=
  ∀ l i, dirs.getD l none = some i → i.dir.real d ≠ 0 ∧
    ∀ a b, s.Ends l a b → cross (i.dir.real d) (d.point b - d.point a) = 0

theorem DirsOk.set {dirs : Array (Option DirInfo)} (h : DirsOk s d dirs) {l : ℕ} {i : DirInfo}
    (n : i.dir.real d ≠ 0)
    (k : ∀ a b, s.Ends l a b → cross (i.dir.real d) (d.point b - d.point a) = 0) :
    DirsOk s d (dirs.setIfInBounds l (some i)) := by
  intro m j hj
  rw [getD_set] at hj
  split_ifs at hj with e
  · obtain rfl := Option.some.inj hj
    obtain rfl := e.1
    exact ⟨n, k⟩
  · exact h m j hj

theorem dirPass_ok (S : s.Satisfies moot d) (st : PlanState) {dirs : Array (Option DirInfo)}
    (h : DirsOk s d dirs) : DirsOk s d (dirPass (Ctx.of s) st dirs) := by
  unfold dirPass
  rw [← Array.foldl_toList]
  refine foldl_inv _ h ?_
  rintro dirs ⟨c, k⟩ hc h
  have m := zip_mem hc
  -- a direction carried from `l` to `m`, or back
  have link : ∀ {l m : ℕ} {a : ℚ} {x y : DirInfo → DirInfo},
      (∀ i, (x i).dir = .turn i.dir a) → (∀ i, (y i).dir = .turn i.dir (-a)) →
      (c = .parallel l m ∧ a = 0 ∨ c = .perpendicular l m ∧ a = 90 ∨ c = .angle l m a) →
      DirsOk s d (match dirs.getD l none, dirs.getD m none with
        | some i, none => dirs.setIfInBounds m (some (x i))
        | none, some i => dirs.setIfInBounds l (some (y i))
        | _, _ => dirs) := by
    intro l m a x y hx hy e
    obtain ⟨p, q, p', q', h1, h2, k⟩ := S.turned (by assumption) e
    split
    · rename_i i hi _
      have o := h l i hi
      refine h.set (by rw [hx]; exact rotate_ne_zero _ o.1) fun u w hu => ?_
      obtain ⟨rfl, rfl⟩ := h2.inj hu
      rw [hx]
      refine cross_trans (rotate_ne_zero _ (S.ne h1)) ?_ k
      rw [Dir.real, cross_rotate]
      exact cross_comm (o.2 _ _ h1)
    · rename_i i _ hi
      have o := h m i hi
      refine h.set (by rw [hy]; exact rotate_ne_zero _ o.1) fun u w hu => ?_
      obtain ⟨rfl, rfl⟩ := h1.inj hu
      rw [hy, Dir.real, show ((-a : ℚ) : ℝ) * Real.pi / 180 = -((a : ℝ) * Real.pi / 180) by
        push_cast; ring, cross_rotate_neg]
      exact cross_trans (S.ne h2) (cross_comm (o.2 _ _ h2)) (cross_comm k)
    · exact h
  dsimp only
  split_ifs with u
  · exact h
  split
  · rename_i l
    split_ifs
    · obtain ⟨p, q, hl, k⟩ := S.constraints _ m
      refine h.set (fun k => one_ne_zero (congrArg Prod.fst k)) fun a b hab => ?_
      obtain ⟨rfl, rfl⟩ := hl.inj hab
      simp [cross, Dir.real, k]
    · exact h
  · rename_i l
    split_ifs
    · obtain ⟨p, q, hl, k⟩ := S.constraints _ m
      have e : (Dir.turn .axis 90).real d = (0, 1) := by
        rw [Dir.real, show ((90 : ℚ) : ℝ) * Real.pi / 180 = Real.pi / 2 by push_cast; ring,
          rotate_quarter]
        simp [Dir.real]
      refine h.set (by rw [e]; exact fun k => one_ne_zero (congrArg Prod.snd k)) fun a b hab => ?_
      obtain ⟨rfl, rfl⟩ := hl.inj hab
      rw [e]; simp [cross, k]
    · exact h
  · exact link (x := fun i => _) (y := fun i => _) (fun _ => rfl) (fun _ => rfl) (.inl ⟨rfl, rfl⟩)
  · exact link (x := fun i => _) (y := fun i => _) (fun _ => rfl) (fun _ => rfl)
      (.inr (.inl ⟨rfl, rfl⟩))
  · exact link (x := fun i => _) (y := fun i => _) (fun _ => rfl) (fun _ => rfl) (.inr (.inr rfl))
  · exact h

theorem dirsNow_ok (S : s.Satisfies moot d) (st : PlanState) :
    DirsOk s d (dirsNow (Ctx.of s) st) := by
  have go : ∀ (n : ℕ) (dirs : Array (Option DirInfo)), DirsOk s d dirs →
      DirsOk s d (dirsNow.go (Ctx.of s) st n dirs) := by
    intro n
    induction n with
    | zero => exact fun _ h => h
    | succ n ih =>
      intro dirs h
      rw [dirsNow.go]
      split_ifs
      · exact dirPass_ok S st h
      · exact ih _ (dirPass_ok S st h)
  refine go _ _ fun l i hi => ?_
  obtain ⟨x, a, b, hx, hab, e⟩ := seed_ok (fun e j i h => by
    dsimp only at h
    split at h
    · rename_i a b hab
      split_ifs at h
      exact ⟨a, b, hab, by rw [← Option.some.inj h]⟩
    · cases h) hi
  have E : s.Ends l a b := Option.bind_eq_some_iff.2 ⟨x, hx, hab⟩
  rw [e]
  refine ⟨S.ne E, fun a' b' h => ?_⟩
  obtain ⟨rfl, rfl⟩ := E.inj h
  simp only [Dir.real, cross]; ring

/-! ### Lines -/

/-- The line `k` is the one through the straight entity `l` from `a` to `b`: its direction is a
multiple of `b - a` that is not zero, and it goes through `a` or `b`. -/
def LineOk (d : Drawing) (k : Line) (a b : ℕ) : Prop :=
  ∃ t : ℝ, t ≠ 0 ∧ k.dir.real d = t • (d.point b - d.point a) ∧ (k.through = a ∨ k.through = b)

theorem dir_smul (S : s.Satisfies moot d) {l a b : ℕ} (h : s.Ends l a b) {D : Dir}
    (n : D.real d ≠ 0) (k : cross (D.real d) (d.point b - d.point a) = 0) :
    ∃ t : ℝ, t ≠ 0 ∧ D.real d = t • (d.point b - d.point a) := by
  have e := eq_smul_of_cross (S.ne h) (cross_comm k)
  exact ⟨_, fun z => n (by rw [e, z, zero_smul]), e⟩

theorem LineOk.cross {k : Line} {a b : ℕ} (h : LineOk d k a b) (X : ℝ × ℝ) : ∃ t : ℝ, t ≠ 0 ∧
    Plane.cross (k.dir.real d) (X - d.point k.through) =
      t * Plane.cross (d.point b - d.point a) (X - d.point a) ∧
    dot (k.dir.real d) (k.dir.real d) =
      t * t * dot (d.point b - d.point a) (d.point b - d.point a) := by
  obtain ⟨t, t0, e, h⟩ := h
  refine ⟨t, t0, ?_, ?_⟩
  · rcases h with h | h <;> rw [h, e] <;>
      simp only [Plane.cross, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;> ring
  · rw [e]; simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem knownLine_ok (S : s.Satisfies moot d) {st : PlanState} {dirs : Array (Option DirInfo)}
    (h : DirsOk s d dirs) {l : ℕ} {k : Line} {key : DirKey}
    (e : knownLine (Ctx.of s) st dirs l = some (k, key)) :
    ∃ a b, s.Ends l a b ∧ LineOk d k a b := by
  obtain ⟨a, b, i, hab, hi, e, h'⟩ := knownLine_ok' e
  have E := ctx_ends hab
  have o := h l i hi
  obtain ⟨t, t0, ht⟩ := dir_smul S E o.1 (o.2 _ _ E)
  exact ⟨a, b, E, t, t0, e ▸ ht, h'⟩

/-- A point on the line of a straight entity is on the planner's line. -/
theorem LineOk.has {k : Line} {a b : ℕ} (h : LineOk d k a b) {X : ℝ × ℝ}
    (hX : Plane.cross (d.point b - d.point a) (X - d.point a) = 0) : (Locus.line k).Has d X := by
  obtain ⟨t, -, e, -⟩ := h.cross X
  rw [Locus.Has, e, hX, mul_zero]

/-- A point at a distance from the line of a straight entity is on the planner's pair of lines. -/
theorem LineOk.offset {k : Line} {a b : ℕ} (h : LineOk d k a b) {X : ℝ × ℝ} {r : Len}
    (hr : r.Fit) (hX : Plane.cross (d.point b - d.point a) (X - d.point a) *
      Plane.cross (d.point b - d.point a) (X - d.point a) =
      r.real d * r.real d * dot (d.point b - d.point a) (d.point b - d.point a)) :
    (Locus.offset k r).Has d X := by
  obtain ⟨t, -, e, f⟩ := h.cross X
  refine ⟨hr, ?_⟩
  rw [e, f]; linear_combination t * t * hX

/-- An end of a straight entity is on the pair of lines along it at the distance that it has from
the point `q`. -/
theorem offset_end (S : s.Satisfies moot d) {l a b p q : ℕ} (h : s.Ends l a b) {D : Dir}
    (n : D.real d ≠ 0) (k : cross (D.real d) (d.point b - d.point a) = 0) {r : Len} (hr : r.Fit)
    (hp : a = p ∨ b = p) (hq : cross (d.point b - d.point a) (d.point q - d.point a) *
      cross (d.point b - d.point a) (d.point q - d.point a) =
      r.real d * r.real d * dot (d.point b - d.point a) (d.point b - d.point a)) :
    (Locus.offset ⟨q, D⟩ r).Has d (d.point p) := by
  obtain ⟨t, -, e⟩ := dir_smul S h n k
  refine ⟨hr, ?_⟩
  rw [e]
  rcases hp with rfl | rfl <;>
    simp only [cross, dot, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hq ⊢ <;>
    linear_combination t * t * hq

/-- The line through a centre at a right angle to a line that touches the circle at `X`. -/
theorem foot_has (S : s.Satisfies moot d) {l a b : ℕ} (h : s.Ends l a b) {D : Dir}
    (n : D.real d ≠ 0) (k : cross (D.real d) (d.point b - d.point a) = 0) {X : ℝ × ℝ} {c : ℕ}
    (hX : dot (d.point b - d.point a) (X - d.point c) = 0) :
    (Locus.line ⟨c, .turn D 90⟩).Has d X := by
  obtain ⟨t, -, e⟩ := dir_smul S h n k
  simp only [Locus.Has, Dir.real]
  rw [show ((90 : ℚ) : ℝ) * Real.pi / 180 = Real.pi / 2 by push_cast; ring, rotate_quarter, e]
  simp only [cross, dot, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hX ⊢
  linear_combination -t * hX

/-- Where a line touches a circle at one of its own ends, the radius is at a right angle to it. -/
theorem foot_dot (S : s.Satisfies moot d) {l a b o c x : ℕ} (h : s.Ends l a b)
    (ho : s.Centre o c) (hx : x = a ∨ x = b)
    (hc : Constraint.onObject x o ∈ s.all)
    (ht : cross (d.point b - d.point a) (d.point c - d.point a) *
      cross (d.point b - d.point a) (d.point c - d.point a) =
      d.radius o * d.radius o * dot (d.point b - d.point a) (d.point b - d.point a)) :
    dot (d.point b - d.point a) (d.point x - d.point c) = 0 := by
  refine dot_eq_zero_of_foot (S.on_circle hc ho) (Eq.trans ?_ ht)
  have : cross (d.point b - d.point a) (d.point c - d.point x) =
      cross (d.point b - d.point a) (d.point c - d.point a) := by
    rcases hx with rfl | rfl <;> simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring
  rw [this]

/-! ### Loci -/

theorem lineRound_sound (S : s.Satisfies moot d) {st : PlanState} {dirs : Array (Option DirInfo)}
    (h : DirsOk s d dirs) {p k l o a b : ℕ} {inner : Bool}
    (hc : Constraint.tangent a b inner ∈ s.all) (e : a = l ∧ b = o ∨ a = o ∧ b = l) :
    ∀ x ∈ loci.lineRound (Ctx.of s) st dirs p k l o, x.locus.Has d (d.point p) := by
  intro x hx
  obtain ⟨u, w, c, huw, hoc, hx⟩ := lineRound_ok hx
  have E := ctx_ends huw
  have C := ctx_centre hoc
  have T := S.touches_line hc E C e
  -- the radius to the end of the line where it touches
  have foot : ∀ {t t' : ℕ}, touchEnd (Ctx.of s) o u w = some (t, t') →
      (t = u ∧ t' = w ∨ t = w ∧ t' = u) ∧
        dot (d.point w - d.point u) (d.point t - d.point c) = 0 := by
    intro t t' ht
    obtain ⟨tt, on⟩ := touchEnd_ok ht
    exact ⟨tt, foot_dot S E C (tt.imp (·.1) (·.1)) (ctx_rim on).1 T⟩
  rcases hx with ⟨t', ht, ⟨i, hi, hx⟩ | hx⟩ | ⟨rfl, ⟨t, t', i, ht, hi, hx⟩ | ⟨m, key, hm, hx⟩⟩ <;>
    rw [hx]
  · -- the point is where the line touches, on the radius at a right angle
    exact foot_has S E (h l i hi).1 ((h l i hi).2 _ _ E) (foot ht).2
  · -- the same radius, by the circle over the segment to the line's other end
    obtain ⟨tt, F⟩ := foot ht
    rcases tt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [Locus.Has, dot, Prod.fst_sub, Prod.snd_sub] at F ⊢ <;> linarith
  · -- the point is the centre
    refine foot_has S E (h l i hi).1 ((h l i hi).2 _ _ E) ?_
    have F := (foot ht).2
    simp only [dot, Prod.fst_sub, Prod.snd_sub] at F ⊢; linarith
  · obtain ⟨u', w', E', L⟩ := knownLine_ok S h hm
    obtain ⟨rfl, rfl⟩ := E.inj E'
    exact L.offset trivial T

theorem roundRound_sound (S : s.Satisfies moot d) {st : PlanState} {p k o o' : ℕ} {inner : Bool}
    (hc : Constraint.tangent o o' inner ∈ s.all) :
    ∀ x ∈ loci.roundRound (Ctx.of s) st p k o o' inner, x.locus.Has d (d.point p) := by
  intro x hx
  replace hx := roundRound_ok hx
  obtain ⟨c, c', h1, h2, hx⟩ := hx
  have C := ctx_centre h1
  have C' := ctx_centre h2
  obtain ⟨t, tt, sum, D⟩ := S.touches_circle' hc C C'
  have both : (centresLen o o' inner).Fit ∧ (centresLen o o' inner).real d = d.radius o + t := by
    rw [← sum]; cases inner <;> exact ⟨⟨trivial, trivial⟩, rfl⟩
  rcases hx with ⟨q, g1, g2, hx⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩
  · -- the centres and the point where the circles touch are on one line
    have on := S.on_circle (ctx_rim g1).1 C
    have on' := S.on_circle (ctx_rim g2).1 C'
    have Z := cross_of_tangent (u := d.point c' - d.point c) (w := d.point q - d.point c) on
      (by rw [sub_sub_sub_cancel_right, tt]; exact on') D
    rcases hx with ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩ <;> rw [hx]
    · exact Z
    · exact cross_comm Z
    · simp only [Locus.Has, Dir.real, cross, Prod.fst_sub, Prod.snd_sub] at Z ⊢
      linear_combination Z
  · rw [hx]; exact ⟨both.1, by rw [both.2]; exact D⟩
  · rw [hx]; exact ⟨both.1, by rw [both.2, dot_self_sub_comm]; exact D⟩

theorem Satisfies.equal_ends (S : s.Satisfies moot d) {a b y z u w : ℕ} (A : s.Ends a y z)
    (B : s.Ends b u w) (m : Constraint.equal a b ∈ s.all ∨ Constraint.equal b a ∈ s.all) :
    dot (d.point z - d.point y) (d.point z - d.point y) =
      distance (d.point u) (d.point w) * distance (d.point u) (d.point w) := by
  refine (distance_eq_iff (length_nonneg _)).1 ?_
  rcases m with m | m
  · have H := S.constraints _ m
    simp only [Constraint.Holds, A.straight, ite_true] at H
    obtain ⟨_, _, _, _, h1, h2, H⟩ := H
    obtain ⟨rfl, rfl⟩ := A.inj h1
    obtain ⟨rfl, rfl⟩ := B.inj h2
    exact H
  · have H := S.constraints _ m
    simp only [Constraint.Holds, B.straight, ite_true] at H
    obtain ⟨_, _, _, _, h1, h2, H⟩ := H
    obtain ⟨rfl, rfl⟩ := B.inj h1
    obtain ⟨rfl, rfl⟩ := A.inj h2
    exact H.symm

theorem fromCon_sound (S : s.Satisfies moot d) (good : ∀ c ∈ s.all, c.Good) {st : PlanState}
    {dirs : Array (Option DirInfo)} (h : DirsOk s d dirs) {p k : ℕ}
    (hp : (Ctx.of s).point p = true) {x : Cand} {c : Constraint} (m : c ∈ s.all)
    (hx : FromCon (Ctx.of s) st dirs p k x c) : x.locus.Has d (d.point p) := by
  have g := good _ m
  have H := S.constraints _ m
  have ends_of : ∀ {a b y z u w : ℕ}, (Ctx.of s).ends a = some (y, z) →
      (Ctx.of s).ends b = some (u, w) →
      (Constraint.equal a b ∈ s.all ∨ Constraint.equal b a ∈ s.all) →
      (y = p ∧ x.locus = .circle z (.between u w) ∨ z = p ∧ x.locus = .circle y (.between u w)) →
      x.locus.Has d (d.point p) := by
    intro a b y z u w ha hb m hx'
    have L := S.equal_ends (ctx_ends ha) (ctx_ends hb) m
    rcases hx' with ⟨rfl, hx'⟩ | ⟨rfl, hx'⟩ <;> rw [hx']
    · exact ⟨trivial, by rw [dot_self_sub_comm]; exact L⟩
    · exact ⟨trivial, L⟩
  cases hx with
  | toPoint hb hx =>
    simp only [Constraint.Holds] at H
    split_ifs at H
    · rw [hx]
      exact ⟨g.1, by rw [dot_self_sub_comm]; exact (distance_eq_iff g.2).1 H⟩
    · obtain ⟨_, _, H, -⟩ := H; exact (ctx_point hb H).elim
  | ofPoint hx =>
    simp only [Constraint.Holds] at H
    split_ifs at H
    · rw [hx]
      exact ⟨g.1, (distance_eq_iff g.2).1 H⟩
    · obtain ⟨_, _, H, -⟩ := H; exact (ctx_point hp H).elim
  | toLine hl hx =>
    obtain ⟨u, w, E, L⟩ := knownLine_ok S h hl
    simp only [Constraint.Holds, E.not_point, Bool.false_eq_true, ite_false] at H
    obtain ⟨u', w', E', H⟩ := H
    obtain ⟨rfl, rfl⟩ := E.inj E'
    rw [hx]
    exact L.offset g.1 ((distLine_eq_iff (S.ends_ne _ _ _ E) g.2).1 H)
  | ofLine hb hi hp hx =>
    have E := ctx_ends hb
    have o := h _ _ hi
    simp only [Constraint.Holds, E.not_point, Bool.false_eq_true, ite_false] at H
    obtain ⟨u', w', E', H⟩ := H
    obtain ⟨rfl, rfl⟩ := E.inj E'
    rw [hx]
    exact offset_end S E o.1 (o.2 _ _ E) g.1 hp ((distLine_eq_iff (S.ends_ne _ _ _ E) g.2).1 H)
  | onLine hl hx =>
    obtain ⟨u, w, E, L⟩ := knownLine_ok S h hl
    rw [hx]; exact L.has (S.on_line m E)
  | onCircle ho hx => rw [hx]; exact ⟨trivial, S.on_circle m (ctx_centre ho)⟩
  | through ho hx =>
    rw [hx]
    exact ⟨trivial, by rw [dot_self_sub_comm]; exact S.on_circle m (ctx_centre ho)⟩
  | equalLeft ha hb hx => exact ends_of ha hb (.inl m) hx
  | equalRight ha hb hx => exact ends_of ha hb (.inr m) hx
  | touchLine hx => exact lineRound_sound S h m (.inl ⟨rfl, rfl⟩) x hx
  | touchLine' hx => exact lineRound_sound S h m (.inr ⟨rfl, rfl⟩) x hx
  | touchCircle hx => exact roundRound_sound S m x hx

/-- The dimensions in the loci that the planner lists are the sketch's. -/
theorem loci_fit (good : ∀ c ∈ s.all, c.Good) {st : PlanState}
    {dirs : Array (Option DirInfo)} {p : ℕ} : ∀ x ∈ loci (Ctx.of s) st dirs p, x.locus.Fit := by
  intro x hx
  rcases loci_ok hx with ⟨k, hx⟩ | ⟨-, -, a, b, i, -, -, -, ⟨-, hx⟩ | ⟨-, hx⟩⟩
  · have g : ((Ctx.of s).cons.getD k default).Good ∨
        (Ctx.of s).cons.getD k default = .fixed default default default :=
      (ctx_con k).imp (good _) id
    generalize (Ctx.of s).cons.getD k default = c at g hx
    rcases g with g | rfl
    swap; · cases hx
    have round : ∀ {l o : ℕ}, x ∈ loci.lineRound (Ctx.of s) st dirs p k l o → x.locus.Fit := by
      intro l o hx
      obtain ⟨_, _, _, -, -, ⟨_, -, ⟨_, -, hx⟩ | hx⟩ |
        ⟨-, ⟨_, _, _, -, -, hx⟩ | ⟨_, _, -, hx⟩⟩⟩ := lineRound_ok hx <;> rw [hx] <;> trivial
    cases hx with
    | toPoint _ hx | ofPoint hx | toLine _ hx | ofLine _ _ _ hx => rw [hx]; exact g.1
    | onLine _ hx | onCircle _ hx | through _ hx => rw [hx]; trivial
    | equalLeft _ _ hx | equalRight _ _ hx =>
      rcases hx with ⟨-, hx⟩ | ⟨-, hx⟩ <;> rw [hx] <;> trivial
    | touchLine hx | touchLine' hx => exact round hx
    | touchCircle hx =>
      have both : ∀ {o o' : ℕ} {inner : Bool}, (centresLen o o' inner).Fit := by
        intro o o' inner; cases inner <;> exact ⟨trivial, trivial⟩
      obtain ⟨_, _, -, -, ⟨_, -, -, ⟨-, hx⟩ | ⟨-, hx⟩ | ⟨-, hx⟩⟩ | ⟨-, hx⟩ | ⟨-, hx⟩⟩ :=
        roundRound_ok hx <;> rw [hx] <;> first | trivial | exact both
  · rw [hx]; trivial
  · rw [hx]; trivial

/-- Every locus the planner lists for a point holds that point, in every drawing that satisfies the
sketch. -/
theorem loci_sound (S : s.Satisfies moot d) (good : ∀ c ∈ s.all, c.Good) {st : PlanState}
    {dirs : Array (Option DirInfo)} (h : DirsOk s d dirs) {p : ℕ}
    (hp : (Ctx.of s).point p = true) : ∀ x ∈ loci (Ctx.of s) st dirs p,
      x.locus.Has d (d.point p) := by
  intro x hx
  replace hx := loci_ok hx
  rcases hx with ⟨k, hx⟩ | ⟨e, l, a, b, i, he, hab, hi, hx⟩
  · rcases ctx_con (s := s) k with m | m
    · exact fromCon_sound S good h hp m hx
    · have hx : FromCon (Ctx.of s) st dirs p k x (.fixed default default default) := by
        rw [m] at hx; exact hx
      cases hx
  · have E : s.Ends l a b := Option.bind_eq_some_iff.2 ⟨e, zipIdx_mem he, hab⟩
    have o := h l i hi
    obtain ⟨t, t0, ht⟩ := dir_smul S E o.1 (o.2 _ _ E)
    rcases hx with ⟨rfl, hx⟩ | ⟨rfl, hx⟩ <;> rw [hx]
    · exact LineOk.has ⟨t, t0, ht, .inr rfl⟩ (by simp [cross])
    · exact LineOk.has ⟨t, t0, ht, .inl rfl⟩ (by simp only [cross]; ring)

end Sketch
