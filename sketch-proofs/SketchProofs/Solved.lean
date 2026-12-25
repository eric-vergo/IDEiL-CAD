/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import SketchProofs.Steps

/-!
# The solver's values satisfy a solved sketch

The solver runs the steps of a plan and then tests every constraint, every choice and every pair of
points that must differ, on the exact values it found. The exact tests mean what they say only of
well-formed numbers. Here it is proved that every number a step finds is well formed, that every
radius is above zero, and that a plan finds a value for each point, circle and arc. So the values of
a solved sketch are a drawing that satisfies it.

## Main definitions

* `Sketch.Extends`: values that hold all that others hold, and more.
* `Sketch.Filled`: the values hold what a state of the planner says is found.

## Main statements

* `Sketch.step_fit`, `Sketch.steps_fit`: every number found is well formed.
* `Sketch.steps_filled`: every value is found.
* `Sketch.solve_satisfies`: the values of a solved sketch satisfy it.
-/

namespace Sketch

open LeanKernel Plane Plan
open LeanKernel.Solid (P2)

variable {s : Sketch} {v : Values}

/-! ### Every number is well formed -/

theorem Values.Fit.place (hv : v.Fit) {i : ℕ} {p : P2} (hp : ∃ P, DenotesPt p P) :
    (v.place i p).Fit where
  point {j q} h := by
    rw [point?_place] at h
    split_ifs at h with e
    · obtain rfl := Option.some.inj h
      exact hp
    · exact hv.point h
  radius h := hv.radius h

theorem Values.Fit.size (hv : v.Fit) {i : ℕ} {r : Surd} (hr : r.Fit ∧ 0 < r.val) :
    (v.size i r).Fit where
  point h := hv.point h
  radius {j q} h := by
    rw [radius?_size] at h
    split_ifs at h with e
    · obtain rfl := Option.some.inj h
      exact hr
    · exact hv.radius h

/-- The candidate that is picked is one of those found. -/
theorem pick_mem {α : Type} {what : String} {uses ds : List ℕ} {place : α → Values}
    {cands : List α} {hint : List α → String} {w : Values} {one : Bool}
    (h : Solve.pick s what uses ds place cands hint = .ok (w, one)) : ∃ c ∈ cands, w = place c := by
  rcases pick_ok h with ⟨-, c, rfl, e⟩ | ⟨-, c, hc, e, -⟩
  · exact ⟨c, List.mem_singleton_self _, e⟩
  · exact ⟨c, hc, e⟩

/-- A step whose dimensions are well formed finds well-formed numbers, and a radius above zero. -/
theorem step_fit {b : Budget} {e : Step} {D : Solve.Done} (hv : v.Fit) (he : e.Fit)
    (h : Solve.step s b v e = .ok D) : D.values.Fit := by
  have R := hv.reads
  cases e with
  | fix p x y uses =>
    rw [(fix_ok h).1]
    exact hv.place ⟨(_, _), .self he.1, .self he.2⟩
  | same p q uses =>
    obtain ⟨x, hx, e, -⟩ := same_ok h
    rw [e]
    exact hv.place (hv.point (point_ok hx))
  | size o r uses =>
    obtain ⟨x, hx, e, -⟩ := size_ok h
    have F := (len_spec R he hx).1
    rw [e]
    exact hv.size ⟨F, (sign_pos F).1 (size_pos h hx)⟩
  | meet p x y uses ds alts =>
    obtain ⟨t, ht, S, T, w, ps, u, hint, one, hS, hT, hm, hk, -⟩ := meet_ok h
    have L : t.1.Fit ∧ t.2.1.Fit := by
      rcases List.mem_cons.1 ht with rfl | ht
      · exact ⟨he.1, he.2.1⟩
      · exact he.2.2 t ht
    obtain ⟨c, hc, e⟩ := pick_mem hk
    rw [e]
    exact hv.place (meet_fit (shape_fit R L.1 hS) (shape_fit R L.2 hT) hm c hc)
  | touch p q c r c' e uses ds =>
    obtain ⟨x, X, y, Y, what, hint, one, hx, hX, hy, hY, hk, -⟩ := touch_ok h
    obtain ⟨w, hw, e⟩ := pick_mem hk
    have F := dedup_mem (e := fun x y : P2 × P2 => Exact.same x.1 y.1 && Exact.same x.2 y.2)
      (touching_fit (R.point (point_ok hx)) (len_spec R he.1 hX) (R.point (point_ok hy))
        (len_spec R he.2 hY)) w hw
    rw [e]
    exact (hv.place F.1).place F.2

theorem steps_fit (wf : s.malformed = none) {b : Budget} {l : List Step} {st st' : PlanState}
    (hl : StepChain (Ctx.of s) st l st') : ∀ {v v' : Values} {gs gs' : List Growth}
    {m m' u u' : List ℕ}, Solve.steps s b l (v, gs, m, u) = .ok (v', gs', m', u') → v.Fit →
    v'.Fit := by
  induction hl with
  | nil =>
    intro v v' gs gs' m m' u u' h hv
    have := ok_pure.1 h
    simp only [Prod.mk.injEq] at this
    exact this.1 ▸ hv
  | cons hn _ ih =>
    intro v v' gs gs' m m' u u' h hv
    obtain ⟨D, hD, h⟩ := steps_cons h
    exact ih h (step_fit hv (next_fit wf hn) hD)

/-! ### Every value is found -/

/-- The values `w` hold everything that `v` holds, in arrays of the same sizes, and also the
positions `ps` and the radii `os`. -/
structure Extends (v w : Values) (ps os : List ℕ) : Prop where
  /-- The array of positions keeps its size. -/
  points_size : w.points.size = v.points.size
  /-- The array of radii keeps its size. -/
  radii_size : w.radii.size = v.radii.size
  /-- Every position found stays, and those of `ps` are found. -/
  point : ∀ i, (v.point? i).isSome ∨ i ∈ ps → (w.point? i).isSome
  /-- Every radius found stays, and those of `os` are found. -/
  radius : ∀ o, (v.radius? o).isSome ∨ o ∈ os → (w.radius? o).isSome

theorem extends_place (v : Values) {i : ℕ} (p : P2) (hi : i < v.points.size) :
    Extends v (v.place i p) [i] [] where
  points_size := Array.size_setIfInBounds ..
  radii_size := rfl
  point j h := by
    rw [point?_place]
    split_ifs with e
    · rfl
    · rcases h with h | h
      · exact h
      · exact absurd ⟨(List.mem_singleton.1 h).symm, hi⟩ e
  radius o h := by
    rcases h with h | h
    · exact h
    · cases h

theorem Extends.trans {u v w : Values} {ps qs os rs : List ℕ} (h : Extends u v ps os)
    (k : Extends v w qs rs) : Extends u w (ps ++ qs) (os ++ rs) where
  points_size := k.points_size.trans h.points_size
  radii_size := k.radii_size.trans h.radii_size
  point i m := k.point i (by
    rw [List.mem_append, ← or_assoc] at m
    exact m.imp_left (h.point i))
  radius o m := k.radius o (by
    rw [List.mem_append, ← or_assoc] at m
    exact m.imp_left (h.radius o))

theorem extends_size (v : Values) {o : ℕ} (r : Surd) (ho : o < v.radii.size) :
    Extends v (v.size o r) [] [o] where
  points_size := rfl
  radii_size := Array.size_setIfInBounds ..
  point j h := by
    rcases h with h | h
    · exact h
    · cases h
  radius j h := by
    rw [radius?_size]
    split_ifs with e
    · rfl
    · rcases h with h | h
      · exact h
      · exact absurd ⟨(List.mem_singleton.1 h).symm, ho⟩ e

/-- Two points placed together. -/
theorem extends_touch (v : Values) {p q : ℕ} (x : P2 × P2) (hp : p < v.points.size)
    (hq : q < v.points.size) : Extends v ((v.place p x.1).place q x.2) [p, q] [] :=
  (extends_place v x.1 hp).trans (extends_place _ x.2 ((extends_place v x.1 hp).points_size ▸ hq))

/-- A step finds a value for each point it places and each circle or arc it sizes. -/
theorem step_extends {b : Budget} {e : Step} {D : Solve.Done} (h : Solve.step s b v e = .ok D)
    (hp : ∀ p ∈ e.places, p < v.points.size) (ho : ∀ o ∈ e.sizes, o < v.radii.size) :
    Extends v D.values e.places e.sizes := by
  cases e with
  | fix p x y uses =>
    rw [(fix_ok h).1]
    exact extends_place v _ (hp p (List.mem_singleton_self _))
  | same p q uses =>
    obtain ⟨x, -, e, -⟩ := same_ok h
    rw [e]
    exact extends_place v _ (hp p (List.mem_singleton_self _))
  | size o r uses =>
    obtain ⟨x, -, e, -⟩ := size_ok h
    rw [e]
    exact extends_size v _ (ho o (List.mem_singleton_self _))
  | meet p x y uses ds alts =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hk, _⟩ := meet_ok h
    obtain ⟨c, -, e⟩ := pick_mem hk
    rw [e]
    exact extends_place v c (hp p (List.mem_singleton_self _))
  | touch p q c r c' e uses ds =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hk, _⟩ := touch_ok h
    obtain ⟨w, -, e⟩ := pick_mem hk
    rw [e]
    exact extends_touch v w (hp p (List.mem_cons_self ..))
      (hp q (List.mem_cons_of_mem _ (List.mem_singleton_self _)))

/-- What one entry of an earlier state is, it stays. -/
theorem placed_mono {st : PlanState} {e : Step} {i : ℕ} (h : flag st.placed i = true) :
    flag (after st e).placed i = true := by
  rw [after_placed, flag_mark]; exact .inl h

/-- The values hold a position for each placed point and a radius for each entity sized. -/
structure Filled (n : ℕ) (st : PlanState) (v : Values) : Prop where
  /-- There is a flag for each entity. -/
  placed_size : st.placed.size = n
  /-- There is a slot for each entity. -/
  points_size : v.points.size = n
  /-- There is a slot for each entity. -/
  radii_size : v.radii.size = n
  /-- Every placed point has its position. -/
  point : ∀ i, flag st.placed i = true → (v.point? i).isSome
  /-- Every circle and arc that is sized has its radius. -/
  radius : ∀ o, flag st.sized o = true → (v.radius? o).isSome

theorem step_filled {b : Budget} {st : PlanState} {e : Step} {D : Solve.Done}
    (N : NextOk s st e) (hf : Filled s.entities.length st v) (h : Solve.step s b v e = .ok D) :
    Filled s.entities.length (after st e) D.values := by
  have E := step_extends h (fun p hp => hf.points_size ▸ (N.places p hp).1)
    fun o ho => hf.radii_size ▸ N.sizes o ho
  refine ⟨by rw [after_placed, size_mark, hf.placed_size], E.points_size.trans hf.points_size,
    E.radii_size.trans hf.radii_size, fun i hi => ?_, fun o ho => ?_⟩
  · rw [after_placed, flag_mark] at hi
    exact E.point i (hi.imp (hf.point i) (·.1))
  · rw [after_sized, flag_mark] at ho
    exact E.radius o (ho.imp (hf.radius o) (·.1))

theorem steps_filled (wf : s.malformed = none) {b : Budget} {l : List Step} {st st' : PlanState}
    (hl : StepChain (Ctx.of s) st l st') : ∀ {v v' : Values} {gs gs' : List Growth}
    {m m' u u' : List ℕ}, Solve.steps s b l (v, gs, m, u) = .ok (v', gs', m', u') →
    Filled s.entities.length st v → Filled s.entities.length st' v' := by
  induction hl with
  | nil =>
    intro v v' gs gs' m m' u u' h hf
    have := ok_pure.1 h
    simp only [Prod.mk.injEq] at this
    exact this.1 ▸ hf
  | cons hn _ ih =>
    intro v v' gs gs' m m' u u' h hf
    obtain ⟨D, hD, h⟩ := steps_cons h
    exact ih h (step_filled (next_spec wf hn) hf hD)

/-! ### The solver -/

theorem flag_replicate (n i : ℕ) : flag (Array.replicate n false) i = false := by
  unfold flag
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split_ifs <;> rfl

theorem empty_point (n i : ℕ) : (Values.empty n).point? i = none := by
  rw [point?_eq, Values.empty, Array.getElem?_replicate]
  split_ifs <;> rfl

theorem empty_radius (n i : ℕ) : (Values.empty n).radius? i = none := by
  rw [radius?_eq, Values.empty, Array.getElem?_replicate]
  split_ifs <;> rfl

/-- With no value found, nothing is claimed of the values. -/
theorem empty_fit (n : ℕ) : (Values.empty n).Fit where
  point h := (Option.some_ne_none _ (h.symm.trans (empty_point _ _))).elim
  radius h := (Option.some_ne_none _ (h.symm.trans (empty_radius _ _))).elim

theorem filled_first (s : Sketch) (m : ℕ) :
    Filled s.entities.length (firstState s.entities.length m)
      (Values.empty s.entities.length) :=
  ⟨Array.size_replicate .., Array.size_replicate .., Array.size_replicate ..,
    fun i hi => absurd hi (by rw [firstState, flag_replicate]; simp),
    fun i hi => absurd hi (by rw [firstState, flag_replicate]; simp)⟩

/-- The solver finds a position for each point and a radius for each circle and arc. -/
theorem solve_filled {b : Budget} {sol : Solution} (h : s.solve b = .ok sol) :
    (∀ i, s.isPoint i = true → (sol.values.point? i).isSome) ∧
      ∀ o, s.isRound o = true → (sol.values.radius? o).isSome := by
  obtain ⟨p, gs, used, hp, hs⟩ := solve_ok h
  obtain ⟨wf, st, hl, hpts, hrad⟩ := plan_spec hp
  have hf := steps_filled wf hl hs (filled_first s _)
  exact ⟨fun i hi => hf.point i (hpts i hi), fun o ho => hf.radius o (hrad o ho)⟩

/-- The values of a solved sketch satisfy it, with the choices that the solver lists as exceptions
allowed on their boundary. -/
theorem solve_satisfies {b : Budget} {sol : Solution} (h : s.solve b = .ok sol) :
    s.Satisfies sol.moot sol.values.drawing := by
  obtain ⟨p, gs, used, hp, hs⟩ := solve_ok h
  obtain ⟨wf, st, hl, -⟩ := plan_spec hp
  obtain ⟨nd, cons, choices⟩ := solve_checks h
  exact satisfies_drawing wf (steps_fit wf hl hs (empty_fit _)) (solve_filled h).1
    (solve_filled h).2 nd cons choices

end Sketch
