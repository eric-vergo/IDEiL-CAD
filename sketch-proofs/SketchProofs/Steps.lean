/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import SketchProofs.Planner

/-!
# The steps of a plan

Each step of a plan is true of every drawing that satisfies the sketch, places points that no
earlier step placed, and reads only choices that no other step reads.

## Main definitions

* `Sketch.Step.places`, `Sketch.Step.sizes`, `Sketch.Step.deciders`: what a step finds, and the
  choices that pick its position.
* `Sketch.StepChain`: a list of steps that the planner takes one after another.

## Main statements

* `Sketch.next_spec`: what is known of the planner's next step.
* `Sketch.next_fit`: the dimensions in it are well formed.
* `Sketch.plan_spec`: a plan is a chain of steps that places every point and sizes every circle and
  arc.
-/

namespace Sketch

open LeanKernel Plane Plan

variable {s : Sketch} {d : Drawing} {moot : List ℕ}

/-- The points a step places. -/
def Step.places : Step → List ℕ
  | .fix p .. | .same p .. | .meet p .. => [p]
  | .size .. => []
  | .touch p q .. => [p, q]

/-- The circles and arcs whose radius a step finds. -/
def Step.sizes : Step → List ℕ
  | .size o .. => [o]
  | _ => []

/-- The choices that pick a step's position. -/
def Step.deciders : Step → List ℕ
  | .meet _ _ _ _ ds _ => ds
  | .touch _ _ _ _ _ _ _ ds => ds
  | _ => []

/-! ### The constraints about an unknown -/

theorem about_con {i k : ℕ} (h : k ∈ (Ctx.of s).about.getD i []) :
    (Ctx.of s).cons.getD k default ∈ s.all ∧
      ∃ u ∈ ((Ctx.of s).cons.getD k default).unknowns s, u.place = i := by
  obtain ⟨c, hc, u⟩ := about_mem h
  have : (Ctx.of s).cons.getD k default = c := by
    change s.all.toArray.getD k default = c
    rw [getD_toArray, hc]; rfl
  rw [this]
  exact ⟨List.mem_of_getElem? hc, u⟩

/-! ### Well-formed tangencies -/

/-- A tangency that is about the unknown of a circle or arc is one of that circle or arc. -/
theorem tangent_about (h : s.malformed = none) {a b o c : ℕ} {inner : Bool} (ho : s.Centre o c)
    (hu : ∃ u ∈ (Constraint.tangent a b inner).unknowns s, u.place = o) : a = o ∨ b = o := by
  have one : ∀ {i : ℕ}, (∃ u ∈ (match s.entity? i with
      | some (.point _) => [Unknown.point i]
      | some (.line _ a b) | some (.segment _ a b) => [.point a, .point b]
      | some (.circle _ c) | some (.arc _ c _ _ _) => [.point c, .radius i]
      | none => []), u.place = o) → i = o := by
    intro i hu
    have n := ho.not_point
    have ends : ∀ {x y : ℕ}, s.Ends i x y → x ≠ o ∧ y ≠ o := by
      intro x y hxy
      have p := hxy.points h
      constructor <;> rintro rfl
      · exact Bool.false_ne_true (n.symm.trans p.1)
      · exact Bool.false_ne_true (n.symm.trans p.2)
    have centre : ∀ {x : ℕ}, s.Centre i x → x ≠ o := by
      rintro x hx rfl
      exact Bool.false_ne_true (n.symm.trans (hx.point h))
    cases e : s.entity? i with
    | none => simp [e] at hu
    | some x =>
      rw [e] at hu
      cases x with
      | point => simpa [Unknown.place] using hu
      | line n x y =>
        have k := ends (x := x) (y := y) (Option.bind_eq_some_iff.2 ⟨_, e, rfl⟩)
        simp [Unknown.place, k.1, k.2] at hu
      | segment n x y =>
        have k := ends (x := x) (y := y) (Option.bind_eq_some_iff.2 ⟨_, e, rfl⟩)
        simp [Unknown.place, k.1, k.2] at hu
      | circle n x =>
        have k := centre (x := x) (Option.bind_eq_some_iff.2 ⟨_, e, rfl⟩)
        simpa [Unknown.place, k] using hu
      | arc n x y z w =>
        have k := centre (x := x) (Option.bind_eq_some_iff.2 ⟨_, e, rfl⟩)
        simpa [Unknown.place, k] using hu
  obtain ⟨u, hu, e⟩ := hu
  rcases List.mem_append.1 hu with hu | hu
  · exact .inl (one ⟨u, hu, e⟩)
  · exact .inr (one ⟨u, hu, e⟩)

/-! ### Radii, single points, and two points that touch -/

theorem sizeOf_sound (S : s.Satisfies moot d) (wf : s.malformed = none) {st : PlanState}
    {dirs : Array (Option DirInfo)} (h : DirsOk s d dirs) {o : ℕ} {e : Step}
    (he : sizeOf (Ctx.of s) st dirs o = some e) :
    e.Sound d ∧ e.places = [] ∧ e.sizes = [o] ∧ e.deciders = [] := by
  have good := good_of_malformed wf
  simp only [Plan.sizeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
  obtain ⟨c, hc, he⟩ := he
  have C := ctx_centre hc
  have r0 := S.radius_pos _ _ C
  obtain ⟨k, hk, he⟩ := List.exists_of_findSome?_eq_some he
  obtain ⟨m0, ab⟩ := about_con hk
  by_cases used : flag st.used k = true
  · rw [ite_eq_left used] at he; cases he
  rw [ite_eq_right used] at he
  split at he
  · rename_i q r e
    have m := e ▸ m0
    split_ifs at he with g
    rw [beq_iff_eq] at g
    subst g
    obtain rfl := Option.some.inj he
    exact ⟨⟨(good _ m).1, S.constraints _ m⟩, rfl, rfl, rfl⟩
  · rename_i a b e
    have m := e ▸ m0
    split_ifs at he with g1 g2 g2
    · rw [beq_iff_eq] at g1
      subst g1
      obtain rfl := Option.some.inj he
      have H := S.constraints _ m
      simp only [Constraint.Holds, C.not_straight, Bool.false_eq_true, ite_false] at H
      exact ⟨⟨trivial, H⟩, rfl, rfl, rfl⟩
    · simp only [g1, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at g2
      obtain ⟨⟨rfl, g2⟩, -⟩ := g2
      obtain ⟨c', C'⟩ := ctx_round g2
      obtain rfl := Option.some.inj he
      have H := S.constraints _ m
      simp only [Constraint.Holds, C'.not_straight, Bool.false_eq_true, ite_false] at H
      exact ⟨⟨trivial, H.symm⟩, rfl, rfl, rfl⟩
  · rename_i t q e
    have m := e ▸ m0
    split_ifs at he with g
    simp only [Bool.and_eq_true, beq_iff_eq] at g
    obtain ⟨⟨rfl, -⟩, -⟩ := g
    obtain rfl := Option.some.inj he
    exact ⟨⟨trivial, ((distance_eq_iff r0.le).2 (S.on_circle m C)).symm⟩, rfl, rfl, rfl⟩
  · rename_i a b inner e
    have m := e ▸ m0
    obtain ⟨x, hx⟩ : ∃ x, x = if a == o then b else a := ⟨_, rfl⟩
    rw [← hx] at he
    have about : a = x ∧ b = o ∨ a = o ∧ b = x := by
      rw [e] at ab
      by_cases ha : a = o
      · exact .inr ⟨ha, by simp [hx, ha]⟩
      · exact .inl ⟨by simp [hx, ha], (tangent_about wf C ab).resolve_left ha⟩
    split_ifs at he with g1
    · obtain ⟨⟨ln, key⟩, hk, he⟩ := Option.map_eq_some_iff.1 he
      obtain rfl := he
      obtain ⟨u, w, E, L⟩ := knownLine_ok S h hk
      have T := S.touches_line m E C about
      refine ⟨⟨trivial, ?_⟩, rfl, rfl, rfl⟩
      obtain ⟨t, t0, e1, e2⟩ := L.cross (d.point c)
      have u0 := dot_self_pos (S.ne E)
      have n0 : 0 < dot (ln.dir.real d) (ln.dir.real d) := by
        rw [e2]; exact mul_pos (mul_self_pos.2 t0) u0
      have l0 : 0 < length (ln.dir.real d) := Real.sqrt_pos.2 n0
      rw [Len.real, eq_div_iff l0.ne', ← mul_self_inj (mul_nonneg r0.le l0.le) (abs_nonneg _),
        abs_mul_abs_self, mul_mul_mul_comm, length_mul_self, e1, e2]
      linear_combination -(t * t) * T
    · split at he
      swap; · cases he
      rename_i c' hc'
      split_ifs at he with g2
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at g2
      obtain ⟨⟨⟨rfl, -⟩, -⟩, -⟩ := g2
      obtain rfl := Option.some.inj he
      have C' := ctx_centre hc'
      refine ⟨⟨⟨trivial, trivial⟩, ?_⟩, rfl, rfl, rfl⟩
      simp only [Len.real]
      rcases about with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have := S.touches_circle m C' C
        simp only [Bool.false_eq_true, ite_false] at this
        rw [distance_comm]; linarith
      · have := S.touches_circle m C C'
        simp only [Bool.false_eq_true, ite_false] at this
        linarith
  · cases he

theorem direct_sound (S : s.Satisfies moot d) (wf : s.malformed = none) {st : PlanState} {p : ℕ}
    {e : Step} (he : direct (Ctx.of s) st p = some e) :
    e.Sound d ∧ e.places = [p] ∧ e.sizes = [] ∧ e.deciders = [] := by
  obtain ⟨k, hk, he⟩ := List.exists_of_findSome?_eq_some he
  have m := (about_con hk).1
  split_ifs at he with used
  split at he
  · rename_i q x y e
    rw [e] at m
    split_ifs at he with g
    rw [beq_iff_eq] at g
    subst g
    obtain rfl := Option.some.inj he
    have G := good_of_malformed wf _ m
    exact ⟨DenotesPt.congr (P := (x.val, y.val)) ⟨.self G.1, .self G.2⟩ (S.constraints _ m).symm,
      rfl, rfl, rfl⟩
  · rename_i a b e
    rw [e] at m
    split_ifs at he with g1 g2
    · simp only [Bool.and_eq_true, beq_iff_eq] at g1
      obtain ⟨rfl, -⟩ := g1
      obtain rfl := Option.some.inj he
      exact ⟨S.constraints _ m, rfl, rfl, rfl⟩
    · simp only [Bool.and_eq_true, beq_iff_eq] at g2
      obtain ⟨rfl, -⟩ := g2
      obtain rfl := Option.some.inj he
      exact ⟨(S.constraints _ m).symm, rfl, rfl, rfl⟩
  · cases he

theorem sizeOf_fit (good : ∀ c ∈ s.all, c.Good) {st : PlanState} {dirs : Array (Option DirInfo)}
    {o : ℕ} {e : Step} (h : Plan.sizeOf (Ctx.of s) st dirs o = some e) : e.Fit := by
  simp only [Plan.sizeOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨c, -, h⟩ := h
  obtain ⟨k, hk, h⟩ := List.exists_of_findSome?_eq_some h
  have g := good _ (about_con hk).1
  generalize (Ctx.of s).cons.getD k default = c at g h
  repeat' first
    | cases h; done
    | cases h; first | trivial | exact g.1
    | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h; trivial)
    | split at h

theorem direct_fit (good : ∀ c ∈ s.all, c.Good) {st : PlanState} {p : ℕ} {e : Step}
    (h : direct (Ctx.of s) st p = some e) : e.Fit := by
  obtain ⟨k, hk, h⟩ := List.exists_of_findSome?_eq_some h
  have g := good _ (about_con hk).1
  generalize (Ctx.of s).cons.getD k default = c at g h
  repeat' first
    | cases h; done
    | cases h; trivial
    | split at h

theorem touchStep_sound (wf : s.malformed = none) {st : PlanState} {e : Step}
    (h : touchStep (Ctx.of s) st = some e) :
    (∀ {d moot}, s.Satisfies moot d → e.Sound d) ∧ e.sizes = [] ∧
      (∀ p ∈ e.places, s.isPoint p = true ∧ flag st.placed p = false) ∧
      e.deciders = deciders (Ctx.of s) st e.places := by
  obtain ⟨k, k', m, m', l, o, o', a, b, c, c', ⟨x, y, i, h1, e1⟩, ⟨x', y', i', h2, e2⟩, hab, hc,
    hc', r1, r2, f1, f2, rfl⟩ := touchStep_ok h
  have E := ctx_ends hab
  have C := ctx_centre hc
  have C' := ctx_centre hc'
  refine ⟨fun S => ⟨trivial, trivial, S.ends_ne _ _ _ E, S.radius_pos _ _ C,
    S.radius_pos _ _ C', S.on_circle (ctx_rim r1).1 C, S.on_circle (ctx_rim r2).1 C',
    S.touches_line (zip_mem h1) E C e1, S.touches_line (zip_mem h2) E C' e2⟩, rfl, ?_, rfl⟩
  intro p hp
  simp only [Step.places, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨(E.points wf).1, f1⟩
  · exact ⟨(E.points wf).2, f2⟩

/-! ### The next step -/

theorem pairs_mem {cands : List Cand} {x : ℕ × Cand × Cand} (h : x ∈ pairs cands) :
    x.2.1 ∈ cands ∧ x.2.2 ∈ cands := by
  unfold pairs at h
  dsimp only at h
  obtain ⟨n, -, h⟩ := List.mem_flatMap.1 h
  obtain ⟨⟨a, i⟩, ha, h⟩ := List.mem_flatMap.1 (List.mem_filter.1 h).1
  obtain ⟨b, hb, h⟩ := List.mem_filterMap.1 h
  dsimp only at h
  split_ifs at h
  obtain rfl := Option.some.inj h
  exact ⟨List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.1 ha), List.mem_of_mem_drop hb⟩

theorem bestPair_mem {cands : List Cand} {n : ℕ} {a b : Cand}
    {alts : List (Locus × Locus × List ℕ)} (h : bestPair cands = some (n, a, b, alts)) :
    a ∈ cands ∧ b ∈ cands ∧
      ∀ t ∈ alts, ∃ x ∈ cands, ∃ y ∈ cands, t.1 = x.locus ∧ t.2.1 = y.locus := by
  unfold bestPair at h
  split at h
  · rename_i n' a' b' rest e
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl, rfl⟩ := h
    have m : ∀ x ∈ (n', a', b') :: rest, x.2.1 ∈ cands ∧ x.2.2 ∈ cands := fun x hx =>
      pairs_mem (e ▸ hx)
    have h0 := m _ (List.mem_cons_self ..)
    refine ⟨h0.1, h0.2, fun t ht => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ht
    have hx := m x (List.mem_cons_of_mem _ (List.mem_of_mem_take hx))
    exact ⟨_, hx.1, _, hx.2, rfl, rfl⟩
  · cases h

/-- What is known of a step the planner takes in the state `st`. -/
structure NextOk (s : Sketch) (st : PlanState) (e : Step) : Prop where
  /-- The step is true of every drawing that satisfies the sketch. -/
  sound : ∀ {d moot}, s.Satisfies moot d → e.Sound d
  /-- The points it places are in the sketch and are not placed yet. -/
  places : ∀ p ∈ e.places, p < s.entities.length ∧ flag st.placed p = false
  /-- The circles and arcs it sizes are in the sketch. -/
  sizes : ∀ o ∈ e.sizes, o < s.entities.length
  /-- Each choice it reads is about a point it places, and about no other point that is not placed
  yet. -/
  deciders : ∀ j ∈ e.deciders, ∃ c, s.choices[j]? = some c ∧ (∃ i ∈ c.points, i ∈ e.places) ∧
    ∀ i ∈ c.points, i ∈ e.places ∨ flag st.placed i = true

theorem deciders_spec {st : PlanState} {ps : List ℕ} : ∀ j ∈ deciders (Ctx.of s) st ps,
    ∃ c, s.choices[j]? = some c ∧ (∃ i ∈ c.points, i ∈ ps) ∧
      ∀ i ∈ c.points, i ∈ ps ∨ flag st.placed i = true := by
  intro j hj
  obtain ⟨⟨c, k⟩, hc, h⟩ := List.mem_filterMap.1 hj
  dsimp only at h
  split_ifs at h with g
  obtain rfl := Option.some.inj h
  simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, Bool.or_eq_true,
    List.contains_iff_mem] at g
  exact ⟨c, List.mk_mem_zipIdx_iff_getElem?.1 hc, g.1, g.2⟩

theorem isPoint_lt {i : ℕ} (h : s.isPoint i = true) : i < s.entities.length := by
  by_contra k
  rw [isPoint, entity?, List.getElem?_eq_none (not_lt.1 k)] at h
  cases h

theorem next_spec (wf : s.malformed = none) {st : PlanState} {e : Step}
    (he : next (Ctx.of s) st = some e) : NextOk s st e := by
  have size : (Ctx.of s).ents.size = s.entities.length := by
    change s.entities.toArray.size = _; simp
  rcases next_ok he with ⟨o, ho, he⟩ | ⟨p, hp, f, he⟩ | ⟨p, n, a, b, alts, hp, pt, f, hb, rfl⟩ | he
  · have key := fun {d moot} (S : s.Satisfies moot d) => sizeOf_sound S wf (dirsNow_ok S st) he
    obtain ⟨r, u, rfl⟩ := sizeOf_shape he
    refine ⟨fun S => (key S).1, by simp [Step.places], ?_, by simp [Step.deciders]⟩
    intro x hx
    rw [List.mem_singleton.1 hx]; exact size ▸ ho
  · have key := fun {d moot} (S : s.Satisfies moot d) => direct_sound S wf he
    have shape : e.places = [p] ∧ e.sizes = [] ∧ e.deciders = [] := by
      obtain ⟨x, y, u, rfl⟩ | ⟨q, u, rfl⟩ := direct_shape he <;> exact ⟨rfl, rfl, rfl⟩
    refine ⟨fun S => (key S).1, ?_, by simp [shape], by simp [shape]⟩
    rw [shape.1]
    intro x hx
    rw [List.mem_singleton.1 hx]; exact ⟨size ▸ hp, f⟩
  · obtain ⟨ma, mb, mt⟩ := bestPair_mem hb
    refine ⟨fun {d moot} S => ?_, ?_, by simp [Step.sizes], deciders_spec⟩
    · have L := loci_sound S (good_of_malformed wf) (st := st) (dirsNow_ok S st) pt
      refine ⟨L _ ma, L _ mb, fun t ht => ?_⟩
      obtain ⟨x, hx, y, hy, e1, e2⟩ := mt t ht
      rw [e1, e2]; exact ⟨L _ hx, L _ hy⟩
    · intro x hx
      rw [List.mem_singleton.1 hx]; exact ⟨size ▸ hp, f⟩
  · have T := touchStep_sound wf he
    refine ⟨T.1, fun p hp => ⟨isPoint_lt (T.2.2.1 p hp).1, (T.2.2.1 p hp).2⟩, by simp [T.2.1], ?_⟩
    rw [T.2.2.2]; exact deciders_spec

/-- The dimensions in a step the planner takes are the sketch's, so they are well formed. -/
theorem next_fit (wf : s.malformed = none) {st : PlanState} {e : Step}
    (he : next (Ctx.of s) st = some e) : e.Fit := by
  have good := good_of_malformed wf
  rcases next_ok he with ⟨o, -, he⟩ | ⟨p, -, -, he⟩ | ⟨p, n, a, b, alts, -, -, -, hb, rfl⟩ | he
  · exact sizeOf_fit good he
  · exact direct_fit good he
  · obtain ⟨ma, mb, mt⟩ := bestPair_mem hb
    refine ⟨loci_fit good _ ma, loci_fit good _ mb, fun t ht => ?_⟩
    obtain ⟨x, hx, y, hy, e1, e2⟩ := mt t ht
    rw [e1, e2]; exact ⟨loci_fit good _ hx, loci_fit good _ hy⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, rfl⟩ := touchStep_ok he
    exact ⟨trivial, trivial⟩

/-! ### Chains of steps -/

theorem flag_mark (a : Array Bool) (is : List ℕ) (i : ℕ) :
    flag (mark a is) i = true ↔ flag a i = true ∨ i ∈ is ∧ i < a.size := by
  induction is generalizing a with
  | nil => simp [mark]
  | cons j is ih =>
    change flag (mark (a.setIfInBounds j true) is) i = true ↔ _
    rw [ih, flag, getD_set, Array.size_setIfInBounds, flag]
    split_ifs with e
    · obtain ⟨rfl, h⟩ := e; simp [h]
    · simp only [List.mem_cons]
      constructor
      · rintro (h | ⟨h, k⟩)
        · exact .inl h
        · exact .inr ⟨.inr h, k⟩
      · rintro (h | ⟨rfl | h, k⟩)
        · exact .inl h
        · exact absurd ⟨rfl, k⟩ e
        · exact .inr ⟨h, k⟩

theorem size_mark (a : Array Bool) (is : List ℕ) : (mark a is).size = a.size := by
  induction is generalizing a with
  | nil => rfl
  | cons j is ih => exact (ih _).trans (Array.size_setIfInBounds ..)

theorem places_eq (e : Step) :
    (e.finds.filterMap fun | .point p => some p | _ => none) = e.places := by cases e <;> rfl

theorem sizes_eq (e : Step) :
    (e.finds.filterMap fun | .radius o => some o | _ => none) = e.sizes := by cases e <;> rfl

theorem after_placed (st : PlanState) (e : Step) :
    (after st e).placed = mark st.placed e.places := by rw [← places_eq]; rfl

theorem after_sized (st : PlanState) (e : Step) :
    (after st e).sized = mark st.sized e.sizes := by rw [← sizes_eq]; rfl

/-- The planner goes from one state to another by taking the listed steps one after another. -/
inductive StepChain (cx : Ctx) : PlanState → List Step → PlanState → Prop
  /-- No step. -/
  | nil (st : PlanState) : StepChain cx st [] st
  /-- The next step, then the others. -/
  | cons {st st' : PlanState} {e : Step} {l : List Step} (h : next cx st = some e)
      (t : StepChain cx (after st e) l st') : StepChain cx st (e :: l) st'

theorem run_chain (cx : Ctx) (n : ℕ) (st : PlanState) : ∃ l, StepChain cx st l (run cx n st) ∧
    (run cx n st).steps.toList = st.steps.toList ++ l := by
  induction n generalizing st with
  | zero => exact ⟨[], .nil _, by simp [run]⟩
  | succ n ih =>
    rw [run]
    split
    · rename_i e h
      obtain ⟨l, c, hl⟩ := ih (after st e)
      exact ⟨e :: l, .cons h c, by rw [hl]; simp [after]⟩
    · exact ⟨[], .nil _, by simp⟩

/-- The state before the first step, for a sketch of `n` entities and `m` constraints. -/
def firstState (n m : ℕ) : PlanState where
  placed := Array.replicate n false
  sized := Array.replicate n false
  used := Array.replicate m false
  steps := #[]

/-- A plan is a chain of steps from nothing to a state where every point is placed and every circle
and arc has its radius. -/
theorem plan_spec {p : Plan} (h : s.plan = .ok p) : s.malformed = none ∧
    ∃ st, StepChain (Ctx.of s) (firstState s.entities.length (Ctx.of s).cons.size) p.steps st ∧
      (∀ i, s.isPoint i = true → flag st.placed i = true) ∧
      ∀ o, s.isRound o = true → flag st.sized o = true := by
  obtain ⟨wf, st, hst, hp, all⟩ := plan_ok h
  obtain ⟨l, c, hl⟩ := run_chain (Ctx.of s) (2 * (Ctx.of s).ents.size + 1)
    (firstState (Ctx.of s).ents.size (Ctx.of s).cons.size)
  have size : (Ctx.of s).ents.size = s.entities.length := by
    change s.entities.toArray.size = _; simp
  have e : p.steps = l := by
    rw [hp, hst]; exact hl.trans (List.nil_append _)
  refine ⟨wf, st, ?_, fun i hi => all _ (unknown_point hi), fun o ho => all _ (unknown_radius ho)⟩
  rw [e, hst, ← size]; exact c

end Sketch
