/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import SketchProofs.Statements

/-!
# What has been tested when the checker, the solver or the planner answers

The checker, the solver and the planner are programs that stop at the first fault they find. Each
theorem here reads one of them: from its answer it draws the tests that were passed and the steps
that were taken. No real number occurs in this file.

## Main statements

* `Sketch.rejection_none`: the tests behind the checker's answer.
* `Sketch.solve_ok`, `Sketch.plan_ok`: a solution is what the steps of a plan give, and a plan is
  what the planner reaches.
* `Sketch.meet_ok`, `Sketch.touch_ok`, `Sketch.size_ok`, `Sketch.same_ok`, `Sketch.fix_ok`: what
  each kind of step computes.
* `Sketch.pick_ok`: the candidate picked is the only one, or the only one on which every choice is
  strict.
-/

namespace Sketch

open Plan

variable {s : Sketch} {v : Values}

theorem orElse_none {α : Type} {o : Option α} {f : Unit → Option α} :
    o.orElse f = none ↔ o = none ∧ f () = none := by
  cases o <;> simp

theorem orElse_some {α : Type} {o : Option α} {f : Unit → Option α} {a : α} :
    o.orElse f = some a ↔ o = some a ∨ o = none ∧ f () = some a := by
  cases o <;> simp

/-- What each step of a fold keeps, the fold keeps. -/
theorem foldl_inv {α β : Type} {f : β → α → β} {P : β → Prop} (l : List α) {b : β} (h0 : P b)
    (h : ∀ b, ∀ a ∈ l, P b → P (f b a)) : P (l.foldl f b) := by
  induction l generalizing b with
  | nil => exact h0
  | cons a l ih =>
    exact ih (h b a (List.mem_cons_self ..) h0) fun b x hx => h b x (List.mem_cons_of_mem _ hx)

/-! ### The checker -/

/-- A loop that stops at its first message, when it ends without one. -/
theorem forIn_none {α β : Type} {l : List α} {g : α → ForInStep (Option (Option β) × Unit)}
    {o : Option (Option β)} (h : (forIn (m := Id) l (none, ()) fun c _ => g c).fst = o)
    (hg : ∀ c, g c = .yield (none, ()) ∨ ∃ m, g c = .done (some (some m), ())) :
    (o = none ∧ ∀ c ∈ l, g c = .yield (none, ())) ∨ ∃ m, o = some (some m) := by
  subst h
  induction l with
  | nil => exact .inl ⟨rfl, by simp⟩
  | cons a l ih =>
    rw [List.forIn_cons]
    rcases hg a with h | ⟨m, h⟩
    · rw [h]
      refine ih.imp (fun k => ⟨k.1, fun c hc => ?_⟩) id
      rcases List.mem_cons.1 hc with rfl | hc
      · exact h
      · exact k.2 c hc
    · rw [h]; exact .inr ⟨m, rfl⟩

/-- What the checker has tested when it gives no reason to reject. -/
theorem rejection_none {moot : List ℕ} (h : s.rejection v moot = none) :
    v.complete s = true ∧ s.malformed = none ∧ v.valid = true ∧ Solve.degenerate s v = none ∧
      (∀ c ∈ s.all, c.holds s v = some true) ∧
      ∀ x ∈ s.choices.zipIdx, x.1.accepts v (Choice.mask s.choices.length moot) x.2 = true := by
  unfold rejection at h
  simp only [Id.run] at h
  dsimp only [bind, pure] at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  swap; · cases h
  rename_i h1
  split at h
  swap; · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i h2
  split at h
  swap; · cases h
  rename_i h3
  split at h
  · cases h
  rename_i h4
  have wf : s.malformed = none := by
    cases e : s.malformed with
    | none => rfl
    | some y => exact absurd e (h2 y)
  have nd : Solve.degenerate s v = none := by
    cases e : Solve.degenerate s v with
    | none => rfl
    | some y => exact absurd e (h4 y)
  refine ⟨h1, wf, h3, nd, ?_⟩
  split at h
  · rename_i r e
    subst h
    rcases forIn_none e (fun c => by (repeat' split) <;> simp) with k | ⟨m, k⟩
    · cases k.1
    · cases k
  rename_i e1
  split at h
  · rename_i r e
    subst h
    rcases forIn_none e (fun c => by split <;> simp) with k | ⟨m, k⟩
    · cases k.1
    · cases k
  rename_i e2
  constructor
  · rcases forIn_none e1 (fun c => by (repeat' split) <;> simp) with k | ⟨m, k⟩
    · intro c hc
      have := k.2 c hc
      split at this
      · split at this
        · cases this
        · cases this
        · assumption
      · cases this
    · cases k
  · rcases forIn_none e2 (fun c => by split <;> simp) with k | ⟨m, k⟩
    · intro c hc
      have := k.2 c hc
      split at this
      · assumption
      · cases this
    · cases k

theorem point?_eq {i : ℕ} : v.point? i = (v.points[i]?).getD none :=
  Array.getD_eq_getD_getElem? ..

theorem radius?_eq {i : ℕ} : v.radius? i = (v.radii[i]?).getD none :=
  Array.getD_eq_getD_getElem? ..

theorem point?_mem {i : ℕ} {p} (h : v.point? i = some p) : some p ∈ v.points.toList := by
  rw [point?_eq] at h
  cases e : v.points[i]? with
  | none => rw [e] at h; cases h
  | some q => rw [e] at h; cases h; exact Array.mem_toList_iff.2 (Array.mem_of_getElem? e)

theorem radius?_mem {i : ℕ} {p} (h : v.radius? i = some p) : some p ∈ v.radii.toList := by
  rw [radius?_eq] at h
  cases e : v.radii[i]? with
  | none => rw [e] at h; cases h
  | some q => rw [e] at h; cases h; exact Array.mem_toList_iff.2 (Array.mem_of_getElem? e)

/-- Complete values have a position for each point and a radius for each circle and arc. -/
theorem complete_spec (h : v.complete s = true) {i : ℕ} {e : Entity}
    (he : s.entity? i = some e) : (v.point? i).isSome = e.isPoint ∧
      (v.radius? i).isSome = e.centre?.isSome := by
  simp only [Values.complete, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h⟩ := h
  have he : s.entities[i]? = some e := he
  have hi : i < s.entities.length := (List.getElem?_eq_some_iff.1 he).1
  have k := h (e, v.points[i]'(h1 ▸ hi), v.radii[i]'(h2 ▸ hi)) (by
    apply List.mem_of_getElem? (i := i)
    rw [List.getElem?_zip_eq_some]
    refine ⟨he, ?_⟩
    rw [List.getElem?_zip_eq_some]
    simp [h1, h2, hi])
  rw [point?_eq, radius?_eq]
  simpa [h1, h2, hi] using k

/-- Two circles that touch exactly: what the check reads and tests. -/
theorem holds_circles {a b : ℕ} {inner : Bool} (k : (s.isRound a && s.isRound b) = true)
    (h : (Constraint.tangent a b inner).holds s v = some true) :
    ∃ p r q t, v.round? s a = some (p, r) ∧ v.round? s b = some (q, t) ∧
      (Constraint.tangent a b inner).distinctCircles s v = true ∧
      (Exact.norm2 (Exact.sub q p) ==
        (if inner then r - t else r + t) * (if inner then r - t else r + t)) = true := by
  change (if (s.isRound a && s.isRound b) = true then _ else _) = _ at h
  rw [ite_eq_left k] at h
  obtain ⟨⟨p, r⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨q, t⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨p, r, q, t, h1, h2, Bool.and_eq_true_iff.1 (Option.some.inj h)⟩

/-- A line that touches a circle exactly: what the check reads and tests. -/
theorem holds_line {a b : ℕ} {inner : Bool} (k : ¬ (s.isRound a && s.isRound b) = true)
    (h : (Constraint.tangent a b inner).holds s v = some true) :
    ∃ l o, (if s.isStraight a = true then (a, b) else (b, a)) = (l, o) ∧
      ∃ p q c r, v.ends? s l = some (p, q) ∧ v.round? s o = some (c, r) ∧
        (Exact.cross (Exact.sub q p) (Exact.sub c p) * Exact.cross (Exact.sub q p) (Exact.sub c p)
          == r * r * Exact.norm2 (Exact.sub q p)) = true := by
  change (if (s.isRound a && s.isRound b) = true then _ else _) = _ at h
  rw [ite_eq_right k] at h
  generalize e : (if s.isStraight a = true then (a, b) else (b, a)) = lo at h ⊢
  obtain ⟨l, o⟩ := lo
  obtain ⟨⟨p, q⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨c, r⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨l, o, rfl, p, q, c, r, h1, h2, Option.some.inj h⟩

/-! ### Values in their slots -/

theorem getD_set {α : Type} (a : Array α) (i j : ℕ) (x e : α) :
    (a.setIfInBounds i x).getD j e = if i = j ∧ i < a.size then x else a.getD j e := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : i = j
  · subst h
    by_cases k : i < a.size <;> simp [k]
  · simp [h]

theorem point?_place (v : Values) (i j : ℕ) (p) :
    (v.place i p).point? j = if i = j ∧ i < v.points.size then some p else v.point? j :=
  getD_set ..

theorem radius?_size (v : Values) (i j : ℕ) (r) :
    (v.size i r).radius? j = if i = j ∧ i < v.radii.size then some r else v.radius? j :=
  getD_set ..

/-- The sign of a choice is known once its points are placed. -/
theorem sign_isSome {c : Choice} (h : ∀ i ∈ c.points, (v.point? i).isSome) :
    ∃ n, c.sign v = some n := by
  cases c <;> simp only [Choice.points, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, Option.isSome_iff_exists] at h
  case east | west | north | south =>
    obtain ⟨⟨p, hp⟩, a, ha⟩ := h
    simp [Choice.sign, hp, ha]
  all_goals
    obtain ⟨⟨p, hp⟩, ⟨a, ha⟩, b, hb⟩ := h
    simp [Choice.sign, hp, ha, hb]

/-! ### The solver -/

theorem ok_bind {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    x >>= f = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem ok_pure {ε α : Type} {a b : α} : (pure a : Except ε α) = .ok b ↔ a = b := by
  simp [pure, Except.pure]

theorem not_throw {ε α : Type} {e : ε} {b : α} : ¬ (throw e : Except ε α) = .ok b := by
  simp [throw, throwThe, MonadExceptOf.throw]

theorem not_throw_bind {ε α β : Type} {e : ε} {f : α → Except ε β} {b : β} :
    ¬ (throw e >>= f) = .ok b := fun h => (ok_bind.1 h).elim fun _ h => not_throw h.1

theorem ite_ok {ε α : Type} {c : Prop} [Decidable c] {x y : Except ε α} {b : α}
    (h : (if c then x else y) = .ok b) : c ∧ x = .ok b ∨ ¬ c ∧ y = .ok b := by
  split at h
  · exact .inl ⟨by assumption, h⟩
  · exact .inr ⟨by assumption, h⟩

/-- A loop that throws at the first element that fails a test, when it ends without throwing. -/
theorem forIn_ok {ε α : Type} {l : List α} {p : α → Bool} {e : α → ε} {u : Unit}
    (h : (forIn l () fun x _ =>
      if p x = true then pure (ForInStep.yield ()) else do
        throw (e x)
        pure (ForInStep.yield ()) : Except ε Unit) = .ok u) : ∀ c ∈ l, p c = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.forIn_cons] at h
    obtain ⟨r, hr, h⟩ := ok_bind.1 h
    split at hr
    · rename_i k
      obtain rfl := ok_pure.1 hr
      exact List.forall_mem_cons.2 ⟨k, ih h⟩
    · exact (not_throw_bind hr).elim

/-- A computation whose only result, when it gives one, is `y`. -/
def Gives {ε α : Type} (x : Except ε α) (y : α) : Prop := ∀ b, x = .ok b → b = y

theorem Gives.throw {ε α : Type} {e : ε} {y : α} : Gives (throw e : Except ε α) y :=
  fun _ h => (not_throw h).elim

theorem Gives.pure {ε α : Type} {y : α} : Gives (pure y : Except ε α) y :=
  fun _ h => (ok_pure.1 h).symm

theorem Gives.bind {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {y : β}
    (h : ∀ a, Gives (f a) y) : Gives (x >>= f) y := by
  intro b k
  obtain ⟨a, -, k⟩ := ok_bind.1 k
  exact h a b k

theorem Gives.ite {ε α : Type} {c : Prop} [Decidable c] {x x' : Except ε α} {y : α}
    (h : Gives x y) (h' : Gives x' y) : Gives (if c then x else x') y := by
  split
  · exact h
  · exact h'

/-- The solver's values are those that the steps of the plan give. -/
theorem solve_ok {s : Sketch} {b : Budget} {sol : Solution} (h : s.solve b = .ok sol) :
    ∃ p gs used, s.plan = .ok p ∧
      Solve.steps s b p.steps (Values.empty s.entities.length, [], [], []) =
        .ok (sol.values, gs, sol.moot, used) := by
  unfold solve at h
  simp only [ok_bind] at h
  obtain ⟨_, -, p, hp, _, -, ⟨v, gs, moot, used⟩, hs, _, -, h⟩ := h
  refine ⟨p, gs, used, hp, ?_⟩
  obtain rfl : sol = ⟨s, p, v, gs, moot, b⟩ := by
    refine (?_ : Gives _ _) _ h
    dsimp only
    repeat' first
      | exact Gives.throw
      | exact Gives.pure
      | refine Gives.bind fun _ => ?_
      | refine Gives.ite ?_ ?_
      | split
  exact hs

/-- What the solver has tested when it gives a solution: the segments, lines and arcs are not
degenerate, and every constraint and every choice holds on the values. -/
theorem solve_checks {s : Sketch} {b : Budget} {sol : Solution} (h : s.solve b = .ok sol) :
    Solve.degenerate s sol.values = none ∧ (∀ c ∈ s.all, c.holds s sol.values = some true) ∧
      ∀ x ∈ s.choices.zipIdx,
        x.1.accepts sol.values (Choice.mask s.choices.length sol.moot) x.2 = true := by
  unfold solve at h
  simp only [ok_bind] at h
  obtain ⟨_, -, p, hp, _, -, ⟨v, gs, moot, used⟩, hs, _, -, h⟩ := h
  dsimp only at h
  generalize hb : List.filterMap _ used.eraseDups = broken at h
  split at h
  · rcases ite_ok h with ⟨-, h⟩ | ⟨-, h⟩
    · exact (not_throw_bind h).elim
    rcases ite_ok h with ⟨-, h⟩ | ⟨-, h⟩
    · exact (not_throw_bind h).elim
    rcases ite_ok h with ⟨-, h⟩ | ⟨-, h⟩ <;> exact (not_throw_bind h).elim
  rename_i whole
  split at h
  · exact (not_throw_bind h).elim
  rename_i deg
  split at h
  swap
  · exact (not_throw_bind h).elim
  rename_i extra
  obtain ⟨_, hc, h⟩ := ok_bind.1 h
  obtain rfl := ok_pure.1 h
  have nd : Solve.degenerate s v = none := by
    cases e : Solve.degenerate s v with
    | none => rfl
    | some r => exact absurd e (deg r)
  refine ⟨nd, fun c m => ?_, forIn_ok hc⟩
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 m
  have lt : k < s.all.length := (List.getElem?_eq_some_iff.1 hk).1
  have u : k ∈ used := by
    have := List.filter_eq_nil_iff.1 (List.isEmpty_iff.1 extra) k (List.mem_range.2 lt)
    simpa using this
  have none : broken = [] := by
    cases broken with
    | nil => rfl
    | cons x l => exact (whole x.1 x.2 rfl).elim
  have := List.filterMap_eq_nil_iff.1 (hb.trans none) k (List.mem_eraseDups.2 u)
  split at this
  · rename_i e
    simpa [hk] using e
  · cases this

theorem steps_cons {s : Sketch} {b : Budget} {e : Step} {l : List Step} {v v' : Values}
    {gs gs' : List Growth} {m m' u u' : List ℕ}
    (h : Solve.steps s b (e :: l) (v, gs, m, u) = .ok (v', gs', m', u')) :
    ∃ D, Solve.step s b v e = .ok D ∧
      Solve.steps s b l (D.values, gs ++ D.growth, m ++ D.moot, u ++ D.uses) =
        .ok (v', gs', m', u') := ok_bind.1 h

/-- What a step returns after the size of its points is checked. -/
theorem check_ok {s : Sketch} {b : Budget} {v : Values} {ps u m : List ℕ} {D : Solve.Done}
    (h : Solve.step.check s b v ps u m = .ok D) : D.values = v ∧ D.moot = m := by
  unfold Solve.step.check at h
  obtain rfl : D = ⟨v, ps.map (Solve.grow v), m, u⟩ := by
    refine (?_ : Gives _ _) _ h
    refine Gives.bind fun _ => Gives.pure
  exact ⟨rfl, rfl⟩

theorem meetPair_ok {s : Sketch} {b : Budget} {v : Values} {p : ℕ} {x y : Locus}
    {xs : List LeanKernel.Surd} {u : List ℕ} {o : Option (List LeanKernel.Solid.P2)}
    {r : List ℕ}
    (h : Solve.meetPair s b v p x y xs u = .ok (o, r)) :
    ∃ S T, Solve.shape s v u x = .ok S ∧ Solve.shape s v u y = .ok T ∧ Solve.meet S T = o := by
  simp only [Solve.meetPair, ok_bind, ok_pure, Prod.mk.injEq] at h
  obtain ⟨_, -, S, hS, T, hT, h, -⟩ := h
  exact ⟨S, T, hS, hT, h⟩

theorem meetAlts_ok {s : Sketch} {b : Budget} {v : Values} {p : ℕ} {xs : List LeanKernel.Surd}
    {l : List (Locus × Locus × List ℕ)} {ps : List LeanKernel.Solid.P2} {r u : List ℕ}
    (h : Solve.meetAlts s b v p xs l = .ok (some (ps, r, u))) :
    ∃ t ∈ l, ∃ S T w, Solve.shape s v w t.1 = .ok S ∧ Solve.shape s v w t.2.1 = .ok T ∧
      Solve.meet S T = some ps := by
  induction l with
  | nil => cases ok_pure.1 h
  | cons t l ih =>
    obtain ⟨x, y, w⟩ := t
    simp only [Solve.meetAlts, ok_bind] at h
    obtain ⟨⟨o, r'⟩, hp, h⟩ := h
    cases o with
    | none =>
      obtain ⟨t, ht, k⟩ := ih h
      exact ⟨t, List.mem_cons_of_mem _ ht, k⟩
    | some qs =>
      have := ok_pure.1 h
      simp only [Option.some.injEq, Prod.mk.injEq] at this
      obtain ⟨S, T, h1, h2, h3⟩ := meetPair_ok hp
      exact ⟨_, List.mem_cons_self .., S, T, w, h1, h2, h3.trans (congrArg some this.1)⟩

/-- A meeting takes a pair of its loci that meet in points, and picks one of them. -/
theorem meet_ok {s : Sketch} {b : Budget} {v : Values} {p : ℕ} {x y : Locus} {uses ds : List ℕ}
    {alts : List (Locus × Locus × List ℕ)} {D : Solve.Done}
    (h : Solve.step s b v (.meet p x y uses ds alts) = .ok D) :
    ∃ t ∈ (x, y, uses) :: alts, ∃ S T w ps u hint one, Solve.shape s v w t.1 = .ok S ∧
      Solve.shape s v w t.2.1 = .ok T ∧ Solve.meet S T = some ps ∧
      Solve.pick s (s.nameOf p) u ds (v.place p) ps hint = .ok (D.values, one) ∧
      D.moot = if one then ds else [] := by
  simp only [Solve.step, ok_bind] at h
  obtain ⟨⟨o, r⟩, hp, h⟩ := h
  cases o with
  | none =>
    obtain ⟨o', ho, h⟩ := ok_bind.1 h
    cases o' with
    | none => exact (not_throw h).elim
    | some q =>
      obtain ⟨t, ht, S, T, w, h1, h2, h3⟩ := meetAlts_ok ho
      obtain ⟨⟨v', one⟩, hv, h⟩ := ok_bind.1 h
      obtain ⟨rfl, m⟩ := check_ok h
      exact ⟨t, List.mem_cons_of_mem _ ht, S, T, w, q.1, _, _, one, h1, h2, h3, hv, m⟩
  | some qs =>
    obtain ⟨S, T, h1, h2, h3⟩ := meetPair_ok hp
    obtain ⟨o', ho, h⟩ := ok_bind.1 h
    obtain rfl := ok_pure.1 ho
    obtain ⟨⟨v', one⟩, hv, h⟩ := ok_bind.1 h
    obtain ⟨rfl, m⟩ := check_ok h
    exact ⟨_, List.mem_cons_self .., S, T, uses, qs, _, _, one, h1, h2, h3, hv, m⟩

/-- Two points that touch two circles: one of the pairs found is picked. -/
theorem touch_ok {s : Sketch} {b : Budget} {v : Values} {p q c c' : ℕ} {r e : Len}
    {uses ds : List ℕ} {D : Solve.Done}
    (h : Solve.step s b v (.touch p q c r c' e uses ds) = .ok D) :
    ∃ x R y E what hint one, Solve.point s v c = .ok x ∧ Solve.len s v uses r = .ok R ∧
      Solve.point s v c' = .ok y ∧ Solve.len s v uses e = .ok E ∧
      Solve.pick s what uses ds (fun x => (v.place p x.1).place q x.2)
        ((Exact.touching x R y E).foldl (fun acc x => if acc.any fun y =>
          Exact.same x.1 y.1 && Exact.same x.2 y.2 then acc else acc ++ [x]) []) hint =
          .ok (D.values, one) ∧ D.moot = if one then ds else [] := by
  simp only [Solve.step, ok_bind] at h
  obtain ⟨_, -, x, hx, R, hR, y, hy, E, hE, ⟨v', one⟩, hv, h⟩ := h
  obtain ⟨rfl, m⟩ := check_ok h
  exact ⟨x, R, y, E, _, _, one, hx, hR, hy, hE, hv, m⟩

theorem size_ok {s : Sketch} {b : Budget} {v : Values} {o : ℕ} {r : Len} {uses : List ℕ}
    {D : Solve.Done} (h : Solve.step s b v (.size o r uses) = .ok D) :
    ∃ x, Solve.len s v uses r = .ok x ∧ D.values = v.size o x ∧ D.moot = [] := by
  simp only [Solve.step, ok_bind] at h
  obtain ⟨_, -, x, hx, h⟩ := h
  obtain rfl : D = ⟨v.size o x, [], [], uses⟩ := by
    refine (?_ : Gives _ _) _ h
    repeat' first
      | exact Gives.throw
      | exact Gives.pure
      | split
  exact ⟨x, hx, rfl, rfl⟩

/-- A radius that the solver finds is above zero. -/
theorem size_pos {s : Sketch} {b : Budget} {v : Values} {o : ℕ} {r : Len} {uses : List ℕ}
    {D : Solve.Done} (h : Solve.step s b v (.size o r uses) = .ok D) {x : LeanKernel.Surd}
    (hx : Solve.len s v uses r = .ok x) : x.sign > 0 := by
  simp only [Solve.step, ok_bind] at h
  obtain ⟨_, -, y, hy, h⟩ := h
  obtain rfl := Except.ok.inj (hy.symm.trans hx)
  rcases ite_ok h with ⟨-, h⟩ | ⟨k, -⟩
  · exact (not_throw_bind h).elim
  · exact Int.not_le.1 k

theorem same_ok {s : Sketch} {b : Budget} {v : Values} {p q : ℕ} {uses : List ℕ}
    {D : Solve.Done} (h : Solve.step s b v (.same p q uses) = .ok D) :
    ∃ x, Solve.point s v q = .ok x ∧ D.values = v.place p x ∧ D.moot = [] := by
  simp only [Solve.step, ok_bind, ok_pure] at h
  obtain ⟨x, hx, rfl⟩ := h
  exact ⟨x, hx, rfl, rfl⟩

theorem fix_ok {s : Sketch} {b : Budget} {v : Values} {p : ℕ} {x y : LeanKernel.Surd}
    {uses : List ℕ} {D : Solve.Done} (h : Solve.step s b v (.fix p x y uses) = .ok D) :
    D.values = v.place p (x, y) ∧ D.moot = [] := by
  simp only [Solve.step, ok_pure] at h
  subst h
  exact ⟨rfl, rfl⟩

/-- The candidate that is picked is the only one, or the only one on which every choice is
strict. -/
theorem pick_ok {α : Type} {s : Sketch} {what : String} {uses ds : List ℕ} {place : α → Values}
    {cands : List α} {hint : List α → String} {v : Values} {one : Bool}
    (h : Solve.pick s what uses ds place cands hint = .ok (v, one)) :
    (one = true ∧ ∃ c, cands = [c] ∧ v = place c) ∨
    one = false ∧ ∃ c ∈ cands, v = place c ∧
      ∀ x ∈ cands, (∀ j ∈ ds, ∀ ch, s.choices[j]? = some ch → (ch.sign (place x)).getD 0 > 0) →
        x = c := by
  unfold Solve.pick at h
  split at h
  · exact (not_throw h).elim
  · rename_i c
    have := ok_pure.1 h
    simp only [Prod.mk.injEq] at this
    exact .inl ⟨this.2.symm, c, rfl, this.1.symm⟩
  · dsimp only at h
    split at h
    · rename_i c e
      have := ok_pure.1 h
      simp only [Prod.mk.injEq] at this
      have m : c ∈ [c] := List.mem_singleton_self _
      rw [← e] at m
      refine .inr ⟨this.2.symm, c, (List.mem_filter.1 m).1, this.1.symm, fun x hx k => ?_⟩
      have : x ∈ [c] := by
        rw [← e]
        refine List.mem_filter.2 ⟨hx, ?_⟩
        rw [List.all_eq_true]
        intro ch hch
        obtain ⟨j, hj, e⟩ := List.mem_filterMap.1 hch
        exact decide_eq_true (k j hj ch e)
      exact List.mem_singleton.1 this
    · exact (not_throw h).elim
    · exact (not_throw h).elim

/-! ### The planner -/

theorem unknown_point {i : ℕ} (h : s.isPoint i = true) : .point i ∈ s.unknowns := by
  obtain ⟨e, he, k⟩ := (Option.any_eq_true ..).1 h
  refine List.mem_filterMap.2 ⟨(e, i), List.mk_mem_zipIdx_iff_getElem?.2 he, ?_⟩
  cases e <;> simp_all [Entity.isPoint]

theorem unknown_radius {i : ℕ} (h : s.isRound i = true) : .radius i ∈ s.unknowns := by
  obtain ⟨e, he, k⟩ := (Option.any_eq_true ..).1 h
  refine List.mem_filterMap.2 ⟨(e, i), List.mk_mem_zipIdx_iff_getElem?.2 he, ?_⟩
  cases e <;> simp_all [Entity.centre?]

/-- A plan is what the planner's run reaches, when it reaches every unknown. -/
theorem plan_ok {s : Sketch} {p : Plan} (h : s.plan = .ok p) : s.malformed = none ∧
    ∃ st, st = Plan.run (Plan.Ctx.of s) (2 * (Plan.Ctx.of s).ents.size + 1)
      { placed := Array.replicate (Plan.Ctx.of s).ents.size false,
        sized := Array.replicate (Plan.Ctx.of s).ents.size false,
        used := Array.replicate (Plan.Ctx.of s).cons.size false, steps := #[] } ∧
      p.steps = st.steps.toList ∧ ∀ u ∈ s.unknowns, (match u with
        | .point p => Plan.flag st.placed p | .radius o => Plan.flag st.sized o) = true := by
  unfold plan at h
  dsimp only at h
  split at h
  · exact absurd (ok_bind.1 h).choose_spec.1 not_throw
  rename_i wf
  have wf : s.malformed = none := by
    cases e : s.malformed with
    | none => rfl
    | some y => exact absurd e (wf y)
  refine ⟨wf, _, rfl, ?_⟩
  split at h
  · rename_i k
    rw [← ok_pure.1 h]
    exact ⟨rfl, fun u hu => List.all_eq_true.1 k u hu⟩
  · exact absurd (ok_bind.1 h).choose_spec.1 not_throw

theorem sizeOf_shape {cx : Ctx} {st : PlanState} {dirs : Array (Option DirInfo)} {o : ℕ}
    {e : Step} (h : Plan.sizeOf cx st dirs o = some e) : ∃ r u, e = .size o r u := by
  simp only [Plan.sizeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨c, -, h⟩ := h
  obtain ⟨k, -, h⟩ := List.exists_of_findSome?_eq_some h
  repeat' first
    | cases h; done
    | cases h; exact ⟨_, _, rfl⟩
    | (obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.1 h; exact ⟨_, _, h.symm⟩)
    | split at h

theorem direct_shape {cx : Ctx} {st : PlanState} {p : ℕ} {e : Step}
    (h : direct cx st p = some e) : (∃ x y u, e = .fix p x y u) ∨ ∃ q u, e = .same p q u := by
  obtain ⟨k, -, h⟩ := List.exists_of_findSome?_eq_some h
  repeat' first
    | cases h; done
    | cases h; exact .inl ⟨_, _, _, rfl⟩
    | cases h; exact .inr ⟨_, _, rfl⟩
    | split at h

end Sketch
