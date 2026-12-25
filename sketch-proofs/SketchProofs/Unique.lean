/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import SketchProofs.Solved

/-!
# A solved sketch has exactly one solution

The solver runs the steps of a plan. Take any drawing over the real numbers that satisfies the
sketch. Each step of the plan is true of it (`Sketch.NextOk`), and a step finds every real position
that its loci allow, so the drawing's own position is among the candidates; the choices, which the
drawing satisfies, leave only that one. So after each step the values found are the drawing's, and
after the last they are all of it. With the values themselves a solution (`Sketch.solve_satisfies`),
there is exactly one. All of this is with the choices that the solver lists as exceptions allowed on
their boundary: a sketch with such a choice can have no drawing that satisfies every choice
strictly.

A choice may be on its boundary in the drawing only where the solver made it moot. `moot_spec` shows
that a choice which picked a position is never one of those.

## Main statements

* `Sketch.step_spec`: a step finds the drawing's own positions.
* `Sketch.solve_unique`, `Sketch.proposal_unique`: one drawing satisfies the sketch, and no other.
-/

namespace Sketch

open LeanKernel Plane Plan
open LeanKernel.Solid (P2)

variable {s : Sketch} {v : Values} {d : Drawing}

/-! ### Values and drawings -/

theorem Reads.place (hv : Reads v d) {i : ℕ} {p : P2} (hp : DenotesPt p (d.point i)) :
    Reads (v.place i p) d where
  point {j q} h := by
    rw [point?_place] at h
    split_ifs at h with e
    · obtain rfl := Option.some.inj h
      rw [← e.1]; exact hp
    · exact hv.point h
  radius h := hv.radius h

theorem Reads.size (hv : Reads v d) {i : ℕ} {r : Surd} (hr : Denotes r (d.radius i)) :
    Reads (v.size i r) d where
  point h := hv.point h
  radius {j q} h := by
    rw [radius?_size] at h
    split_ifs at h with e
    · obtain rfl := Option.some.inj h
      rw [← e.1]; exact hr
    · exact hv.radius h

/-! ### One step -/

/-- The candidate that is picked is the drawing's own, `c`, when the drawing satisfies strictly the
choices that pick it. -/
theorem pick_spec {α : Type} {what : String} {uses ds : List ℕ} {place : α → Values}
    {cands : List α} {hint : List α → String} {w : Values} {one : Bool}
    (h : Solve.pick s what uses ds place cands hint = .ok (w, one)) {c : α} (hc : c ∈ cands)
    (hr : Reads (place c) d)
    (strict : one = false → ∀ j ∈ ds, ∀ ch, s.choices[j]? = some ch →
      0 < ch.side d ∧ ∀ i ∈ ch.points, ((place c).point? i).isSome) : w = place c := by
  rcases pick_ok h with ⟨-, x, rfl, rfl⟩ | ⟨o, x, -, rfl, k⟩
  · rw [List.mem_singleton.1 hc]
  · refine congrArg place (k c hc fun j hj ch hch => ?_).symm
    obtain ⟨pos, full⟩ := strict o j hj ch hch
    obtain ⟨n, hn⟩ := sign_isSome full
    rw [hn, sign_spec hr hn, sign_eq_one_iff.2 pos]
    decide

/-- The values a step finds are those of any drawing it is true of. -/
theorem step_spec {b : Budget} {e : Step} {D : Solve.Done} (hv : Reads v d) (he : e.Sound d)
    (h : Solve.step s b v e = .ok D) (hp : ∀ p ∈ e.places, p < v.points.size)
    (hd : ∀ j ∈ e.deciders, ∀ c, s.choices[j]? = some c →
      ∀ i ∈ c.points, i ∈ e.places ∨ (v.point? i).isSome)
    (strict : D.moot = [] → ∀ j ∈ e.deciders, ∀ c, s.choices[j]? = some c → 0 < c.side d) :
    Reads D.values d := by
  cases e with
  | fix p x y uses =>
    obtain ⟨e, -⟩ := fix_ok h
    rw [e]
    exact hv.place he
  | same p q uses =>
    obtain ⟨x, hx, e, -⟩ := same_ok h
    rw [e]
    exact hv.place ((hv.point (point_ok hx)).congr (Eq.symm he))
  | size o r uses =>
    obtain ⟨x, hx, e, -⟩ := size_ok h
    rw [e]
    exact hv.size ((len_spec hv he.1 hx).congr he.2.symm)
  | meet p x y uses ds alts =>
    obtain ⟨t, ht, S, T, w, ps, u, hint, one, hS, hT, hm, hk, m⟩ := meet_ok h
    have L : t.1.Has d (d.point p) ∧ t.2.1.Has d (d.point p) := by
      rcases List.mem_cons.1 ht with rfl | ht
      · exact ⟨he.1, he.2.1⟩
      · exact he.2.2 t ht
    obtain ⟨c, hc, C⟩ := meet_spec (shape_spec hv L.1 hS) (shape_spec hv L.2 hT) hm
    have E := extends_place v c (hp p (List.mem_singleton_self _))
    have R := hv.place C
    have := pick_spec hk hc R fun o j hj ch hch =>
      ⟨strict (by rw [m, o]; rfl) j hj ch hch, fun i hi =>
        E.point i (hd j hj ch hch i hi).symm⟩
    rw [this]
    exact R
  | touch p q c r c' e uses ds =>
    obtain ⟨x, R, y, E, what, hint, one, hx, hR, hy, hE, hk, m⟩ := touch_ok h
    have X := hv.point (point_ok hx)
    have Y := hv.point (point_ok hy)
    have LR := len_spec hv he.1 hR
    have LE := len_spec hv he.2.1 hE
    obtain ⟨z, hz, Z⟩ := touching_covers X LR Y LE he.2.2
    obtain ⟨-, w, hw, W⟩ := dedup_spec
      (e := fun x y : P2 × P2 => Exact.same x.1 y.1 && Exact.same x.2 y.2)
      (F := fun x => (∃ A, DenotesPt x.1 A) ∧ ∃ B, DenotesPt x.2 B)
      (T := fun x => DenotesPt x.1 (d.point p) ∧ DenotesPt x.2 (d.point q))
      (fun a b Fa Fb k t => by
        obtain ⟨⟨A, hA⟩, B, hB⟩ := Fb
        rw [Bool.and_eq_true] at k
        exact ⟨hA.congr ((t.1.same hA).1 k.1).symm, hB.congr ((t.2.same hB).1 k.2).symm⟩)
      _ [] (by simp) (touching_fit X LR Y LE) ⟨z, .inr hz, Z⟩
    have E := extends_touch v w (hp p (List.mem_cons_self ..))
      (hp q (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
    have R := (hv.place W.1).place W.2
    have := pick_spec hk hw R fun o j hj ch hch =>
      ⟨strict (by rw [m, o]; rfl) j hj ch hch, fun i hi =>
        E.point i (hd j hj ch hch i hi).symm⟩
    rw [this]
    exact R

/-- A step makes moot no choice but those that would pick its position. -/
theorem step_moot {b : Budget} {e : Step} {D : Solve.Done} (h : Solve.step s b v e = .ok D) :
    ∀ j ∈ D.moot, j ∈ e.deciders := by
  cases e with
  | fix p x y uses => rw [(fix_ok h).2]; simp
  | same p q uses => obtain ⟨x, hx, e, m⟩ := same_ok h; rw [m]; simp
  | size o r uses => obtain ⟨x, hx, e, m⟩ := size_ok h; rw [m]; simp
  | meet p x y uses ds alts =>
    obtain ⟨t, ht, S, T, w, ps, u, hint, one, hS, hT, hm, hk, m⟩ := meet_ok h
    rw [m]; cases one <;> simp [Step.deciders]
  | touch p q c r c' e uses ds =>
    obtain ⟨x, R, y, E, what, hint, one, hx, hR, hy, hE, hk, m⟩ := touch_ok h
    rw [m]; cases one <;> simp [Step.deciders]

/-! ### All steps -/

/-- A choice that the steps make moot was so before, or has a point that is not placed yet. -/
theorem moot_spec (wf : s.malformed = none) {b : Budget} {l : List Step} {st st' : PlanState}
    (hl : StepChain (Ctx.of s) st l st') : ∀ {v v' : Values} {gs gs' : List Growth}
    {m m' u u' : List ℕ}, Solve.steps s b l (v, gs, m, u) = .ok (v', gs', m', u') →
    ∀ j ∈ m', j ∈ m ∨ ∃ c, s.choices[j]? = some c ∧ ∃ i ∈ c.points, flag st.placed i = false := by
  induction hl with
  | nil =>
    intro v v' gs gs' m m' u u' h j hj
    have := ok_pure.1 h
    simp only [Prod.mk.injEq] at this
    exact .inl (this.2.2.1 ▸ hj)
  | cons hn _ ih =>
    intro v v' gs gs' m m' u u' h j hj
    obtain ⟨D, hD, h⟩ := steps_cons h
    have N := next_spec wf hn
    rcases ih h j hj with k | ⟨c, hc, i, hi, f⟩
    · rcases List.mem_append.1 k with k | k
      · exact .inl k
      · obtain ⟨c, hc, ⟨i, hi, hp⟩, -⟩ := N.deciders j (step_moot hD j k)
        exact .inr ⟨c, hc, i, hi, (N.places i hp).2⟩
    · refine .inr ⟨c, hc, i, hi, ?_⟩
      by_contra k
      rw [placed_mono (Bool.not_eq_false _ ▸ k)] at f
      cases f

theorem steps_spec (wf : s.malformed = none) {b : Budget} {moot : List ℕ}
    (S : s.Satisfies moot d) {l : List Step} {st st' : PlanState}
    (hl : StepChain (Ctx.of s) st l st') :
    ∀ {v v' : Values} {gs gs' : List Growth} {m u u' : List ℕ},
    Solve.steps s b l (v, gs, m, u) = .ok (v', gs', moot, u') → Reads v d →
    Filled s.entities.length st v →
    (∀ j ∈ m, ∀ c, s.choices[j]? = some c → ∀ i ∈ c.points, flag st.placed i = true) →
    Reads v' d := by
  induction hl with
  | nil =>
    intro v v' gs gs' m u u' h hv _ _
    have := ok_pure.1 h
    simp only [Prod.mk.injEq] at this
    exact this.1 ▸ hv
  | @cons st st' e l hn hl ih =>
    intro v v' gs gs' m u u' h hv hf old
    obtain ⟨D, hD, h⟩ := steps_cons h
    have N := next_spec wf hn
    -- once the step is taken, every point of the choices that pick its position is placed
    have now : ∀ j ∈ e.deciders, ∀ c, s.choices[j]? = some c → ∀ i ∈ c.points,
        flag (after st e).placed i = true := by
      intro j hj c hc i hi
      obtain ⟨c', hc', -, k⟩ := N.deciders j hj
      obtain rfl := Option.some.inj (hc.symm.trans hc')
      rcases k i hi with k | k
      · rw [after_placed, flag_mark]
        exact .inr ⟨k, hf.placed_size ▸ (N.places i k).1⟩
      · exact placed_mono k
    have key := step_spec hv (N.sound S) hD
      (fun p hp => hf.points_size ▸ (N.places p hp).1)
      (fun j hj c hc i hi => by
        obtain ⟨c', hc', -, k⟩ := N.deciders j hj
        obtain rfl := Option.some.inj (hc.symm.trans hc')
        exact (k i hi).imp_right (hf.point i)) (by
        intro m0 j hj c hc
        refine (S.choices j c hc).resolve_right fun k => ?_
        -- the choice picked a position, so it is not moot
        rcases moot_spec wf hl h j k.1 with q | ⟨c', hc', i, hi, f⟩
        · rw [m0, List.append_nil] at q
          obtain ⟨c', hc', ⟨i, hi, hp⟩, -⟩ := N.deciders j hj
          have := old j q c' hc' i hi
          rw [(N.places i hp).2] at this
          cases this
        · rw [now j hj c' hc' i hi] at f
          cases f)
    refine ih h key (step_filled N hf hD) ?_
    intro j hj c hc i hi
    rcases List.mem_append.1 hj with hj | hj
    · exact placed_mono (old j hj c hc i hi)
    · exact now j (step_moot hD j hj) c hc i hi

/-- **A solved sketch has exactly one solution**, the solver's values, when the choices that the
solver lists as exceptions may be on their boundary. -/
theorem solve_unique : Spec.SolveUnique := by
  intro s b sol h
  refine ⟨solve_satisfies h, fun d S => ?_⟩
  obtain ⟨p, gs, used, hp, hs⟩ := solve_ok h
  obtain ⟨wf, st, hl, -⟩ := plan_spec hp
  have hv := steps_spec wf S hl hs
    ⟨fun h => (Option.some_ne_none _ (h.symm.trans (empty_point _ _))).elim,
      fun h => (Option.some_ne_none _ (h.symm.trans (empty_radius _ _))).elim⟩
    (filled_first s _) (by simp)
  constructor
  · intro i hi
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ((solve_filled h).1 i hi)
    have P := hv.point hp
    simp only [Values.drawing, hp, Option.map_some, Option.getD_some]
    exact Prod.ext P.1.2.symm P.2.2.symm
  · intro o ho
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 ((solve_filled h).2 o ho)
    simp only [Values.drawing, hr, Option.map_some, Option.getD_some]
    exact (hv.radius hr).2.symm

/-- A proposal that the checker accepts is the one drawing that satisfies the sketch, when the
choices that the solver lists as exceptions may be on their boundary. -/
theorem proposal_unique : Spec.ProposalUnique := by
  intro s h
  refine ⟨check_sound s _ _ h, fun d S => ?_⟩
  cases e : s.solve with
  | ok sol =>
    have e' : s.proposal = (sol.values, sol.moot) := by simp only [proposal, e]
    rw [e'] at S ⊢
    exact (solve_unique s _ sol e).2 d S
  | error r =>
    -- with no values the checker accepts only a sketch with no entity
    have e' : s.proposal = (Values.empty 0, []) := by simp only [proposal, e]
    rw [e'] at h
    have c := (rejection_none (Option.isNone_iff_eq_none.1 h)).1
    simp only [Values.complete, Values.empty, Bool.and_eq_true, beq_iff_eq] at c
    have nil : s.entities = [] := List.length_eq_zero_iff.1 (by simpa using c.1.1.symm)
    constructor <;> intro i hi <;> simp [isPoint, isRound, entity?, nil] at hi

end Sketch
