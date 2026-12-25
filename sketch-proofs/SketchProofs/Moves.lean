/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import SketchProofs.Answers

/-!
# Where the planner's loci come from

The planner lists the loci of a point (`Sketch.Plan.loci`) by going through the constraints about it
and the lines that it ends. Each theorem here reads such a list backwards: a locus in it comes from
one constraint, in one of a few ways, or from one line. The planner's next step is read in the same
way. No real number occurs in this file.

## Main statements

* `Sketch.loci_ok`: the constraint or the line that a locus comes from.
* `Sketch.lineRound_ok`, `Sketch.roundRound_ok`: the loci that a tangency gives.
* `Sketch.about_mem`: a constraint is looked up for an entity only when it is about it.
* `Sketch.next_ok`, `Sketch.touchStep_ok`: the planner's next step.
-/

namespace Sketch

open Plan

variable {s : Sketch} {cx : Ctx} {st : PlanState} {dirs : Array (Option DirInfo)} {p k : ℕ}
  {x : Cand}

theorem zipIdx_mem {α : Type} {l : List α} {a : α} {i : ℕ}
    (h : (a, i) ∈ l.toArray.zipIdx.toList) : l[i]? = some a := by
  have h := Array.mem_toList_iff.1 h
  simpa using Array.mk_mem_zipIdx_iff_getElem?.1 h

/-- The directions the planner starts from are those of the lines whose two points are placed. -/
theorem seed_ok {l : ℕ} {i : DirInfo} {f : Entity × ℕ → Option DirInfo}
    (hf : ∀ e j i, f (e, j) = some i → ∃ a b, e.ends? = some (a, b) ∧ i.dir = .of a b)
    (h : ((Ctx.of s).ents.zipIdx.map f).getD l none = some i) :
    ∃ e a b, s.entity? l = some e ∧ e.ends? = some (a, b) ∧ i.dir = .of a b := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map] at h
  change (Option.map f (s.entities.toArray.zipIdx[l]?)).getD none = some i at h
  cases e : s.entities[l]? with
  | none => simp [e] at h
  | some x =>
    have h : f (x, l) = some i := by simpa [e] using h
    obtain ⟨a, b, hab, hi⟩ := hf x l i h
    exact ⟨x, a, b, e, hab, hi⟩

/-- The end of the straight entity from `a` to `b` that is on the round entity `o`, and the other
end. -/
def touchEnd (cx : Ctx) (o a b : ℕ) : Option (ℕ × ℕ) :=
  if cx.rim o a then some (a, b) else if cx.rim o b then some (b, a) else none

theorem touchEnd_ok {o a b t t' : ℕ} (h : touchEnd cx o a b = some (t, t')) :
    (t = a ∧ t' = b ∨ t = b ∧ t' = a) ∧ cx.rim o t = true := by
  unfold touchEnd at h
  split at h
  · cases h; exact ⟨.inl ⟨rfl, rfl⟩, by assumption⟩
  · split at h
    · cases h; exact ⟨.inr ⟨rfl, rfl⟩, by assumption⟩
    · cases h

/-- The loci that a tangency of a line and a circle gives for the point where they touch, and for
the centre. -/
theorem lineRound_ok {l o : ℕ} (h : x ∈ loci.lineRound cx st dirs p k l o) :
    ∃ a b c, cx.ends l = some (a, b) ∧ cx.centre o = some c ∧
      ((∃ t', touchEnd cx o a b = some (p, t') ∧
          ((∃ i, dirs.getD l none = some i ∧ x.locus = .line ⟨c, .turn i.dir 90⟩) ∨
            x.locus = .thales c t')) ∨
        c = p ∧ ((∃ t t' i, touchEnd cx o a b = some (t, t') ∧ dirs.getD l none = some i ∧
            x.locus = .line ⟨t, .turn i.dir 90⟩) ∨
          ∃ m key, knownLine cx st dirs l = some (m, key) ∧
            x.locus = .offset m (.radius o))) := by
  unfold loci.lineRound at h
  split at h
  swap; · cases h
  rename_i a b c hl ho
  refine ⟨a, b, c, hl, ho, ?_⟩
  dsimp only at h
  generalize ht : (if cx.rim o a = true then some (a, b) else
    if cx.rim o b = true then some (b, a) else none) = touch at h
  rw [show touchEnd cx o a b = touch from ht]
  clear ht
  generalize dirs.getD l none = dir at h ⊢
  generalize knownLine cx st dirs l = line at h ⊢
  replace h := List.mem_append.1 h
  rcases h with h | h
  · refine .inl ?_
    split at h
    swap; · cases h
    split at h
    · cases h
    rename_i t t' g
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at g
    obtain ⟨rfl, -⟩ := g
    refine ⟨t', rfl, ?_⟩
    cases dir with
    | some i => exact .inl ⟨i, rfl, by rw [List.mem_singleton.1 h]⟩
    | none =>
      dsimp only [Option.map_none] at h
      split at h
      · exact .inr (by rw [List.mem_singleton.1 h])
      · cases h
  · refine .inr ?_
    split at h
    · cases h
    rename_i g
    refine ⟨by simpa using g, ?_⟩
    replace h := List.mem_append.1 h
    rcases h with h | h
    · refine .inl ?_
      rcases touch with _ | ⟨t, t'⟩
      · cases h
      rcases dir with _ | i
      · cases h
      dsimp only [Option.map_some] at h
      split at h
      · exact ⟨t, t', i, rfl, rfl, by rw [List.mem_singleton.1 h]⟩
      · cases h
    · refine .inr ?_
      rcases line with _ | ⟨m, key⟩
      · cases h
      dsimp only at h
      split at h
      · exact ⟨m, key, rfl, by rw [List.mem_singleton.1 h]⟩
      · cases h

/-- The distance between the centres of two circles that touch. -/
def centresLen (o o' : ℕ) (inner : Bool) : Len :=
  if inner then .sub (.radius o) (.radius o') else .add (.radius o) (.radius o')

/-- The loci that a tangency of two circles gives. -/
theorem roundRound_ok {o o' : ℕ} {inner : Bool}
    (h : x ∈ loci.roundRound cx st p k o o' inner) :
    ∃ c c', cx.centre o = some c ∧ cx.centre o' = some c' ∧
      ((∃ t, cx.rim o t = true ∧ cx.rim o' t = true ∧
          (t = p ∧ x.locus = .line ⟨c, .of c c'⟩ ∨ c' = p ∧ x.locus = .line ⟨c, .of c t⟩ ∨
            c = p ∧ x.locus = .line ⟨c', .of c' t⟩)) ∨
        c' = p ∧ x.locus = .circle c (centresLen o o' inner) ∨
        c = p ∧ x.locus = .circle c' (centresLen o o' inner)) := by
  unfold loci.roundRound at h
  split at h
  swap; · cases h
  rename_i c c' ho ho'
  refine ⟨c, c', ho, ho', ?_⟩
  dsimp only at h
  split at h
  · refine .inr ?_
    split at h
    · cases h
    split at h
    · rename_i g
      simp only [Bool.and_eq_true, beq_iff_eq] at g
      exact .inl ⟨g.1, by rw [List.mem_singleton.1 h]; rfl⟩
    split at h
    · rename_i g
      simp only [Bool.and_eq_true, beq_iff_eq] at g
      exact .inr ⟨g.1, by rw [List.mem_singleton.1 h]; rfl⟩
    · cases h
  · refine .inl ?_
    replace h := List.mem_flatMap.1 h
    obtain ⟨t, ht, h⟩ := h
    replace ht := List.mem_filterMap.1 ht
    obtain ⟨⟨q, r⟩, hq, ht⟩ := ht
    dsimp only at ht
    split at ht
    swap; · cases ht
    rename_i g
    simp only [Bool.and_eq_true, beq_iff_eq] at g
    obtain ⟨rfl, g⟩ := g
    cases ht
    refine ⟨t, by simpa [Ctx.rim] using hq, g, ?_⟩
    split at h
    · rename_i g
      simp only [Bool.and_eq_true, beq_iff_eq] at g
      exact .inl ⟨g.1.1, by rw [List.mem_singleton.1 h]⟩
    split at h
    · rename_i g
      simp only [Bool.and_eq_true, beq_iff_eq] at g
      exact .inr (.inl ⟨g.1.1, by rw [List.mem_singleton.1 h]⟩)
    split at h
    · rename_i g
      simp only [Bool.and_eq_true, beq_iff_eq] at g
      exact .inr (.inr ⟨g.1.1, by rw [List.mem_singleton.1 h]⟩)
    · cases h

/-- The loci that one constraint gives for the point `p`, by the kind of the constraint. -/
inductive FromCon (cx : Ctx) (st : PlanState) (dirs : Array (Option DirInfo)) (p k : ℕ)
    (x : Cand) : Constraint → Prop
  /-- The distance to a point. -/
  | toPoint {b r} (hb : cx.point b = true) (hx : x.locus = .circle b (.given r)) :
    FromCon cx st dirs p k x (.distance p b r)
  /-- The distance from a point. -/
  | ofPoint {a r} (hx : x.locus = .circle a (.given r)) : FromCon cx st dirs p k x (.distance a p r)
  /-- The distance to a line. -/
  | toLine {b r l key} (hl : knownLine cx st dirs b = some (l, key))
    (hx : x.locus = .offset l (.given r)) : FromCon cx st dirs p k x (.distance p b r)
  /-- An end of a line with a known direction, by the distance of that line from a point. -/
  | ofLine {q b r y z i} (hb : cx.ends b = some (y, z)) (hi : dirs.getD b none = some i)
    (hp : y = p ∨ z = p) (hx : x.locus = .offset ⟨q, i.dir⟩ (.given r)) :
    FromCon cx st dirs p k x (.distance q b r)
  /-- On a line. -/
  | onLine {o l key} (hl : knownLine cx st dirs o = some (l, key)) (hx : x.locus = .line l) :
    FromCon cx st dirs p k x (.onObject p o)
  /-- On a circle. -/
  | onCircle {o c} (ho : cx.centre o = some c) (hx : x.locus = .circle c (.radius o)) :
    FromCon cx st dirs p k x (.onObject p o)
  /-- The centre of a circle through a point. -/
  | through {q o} (ho : cx.centre o = some p) (hx : x.locus = .circle q (.radius o)) :
    FromCon cx st dirs p k x (.onObject q o)
  /-- An end of the first of two segments of one length. -/
  | equalLeft {a b y z u w} (ha : cx.ends a = some (y, z)) (hb : cx.ends b = some (u, w))
    (hx : y = p ∧ x.locus = .circle z (.between u w) ∨ z = p ∧ x.locus = .circle y (.between u w)) :
    FromCon cx st dirs p k x (.equal a b)
  /-- An end of the second of two segments of one length. -/
  | equalRight {a b y z u w} (ha : cx.ends a = some (y, z)) (hb : cx.ends b = some (u, w))
    (hx : y = p ∧ x.locus = .circle z (.between u w) ∨ z = p ∧ x.locus = .circle y (.between u w)) :
    FromCon cx st dirs p k x (.equal b a)
  /-- A line and a circle that touch. -/
  | touchLine {l o inner} (hx : x ∈ loci.lineRound cx st dirs p k l o) :
    FromCon cx st dirs p k x (.tangent l o inner)
  /-- A circle and a line that touch. -/
  | touchLine' {l o inner} (hx : x ∈ loci.lineRound cx st dirs p k l o) :
    FromCon cx st dirs p k x (.tangent o l inner)
  /-- Two circles that touch. -/
  | touchCircle {o o' inner} (hx : x ∈ loci.roundRound cx st p k o o' inner) :
    FromCon cx st dirs p k x (.tangent o o' inner)

/-- Where a locus of the point `p` comes from: a constraint, or a line with a known direction whose
other end is placed. -/
theorem loci_ok (h : x ∈ loci cx st dirs p) :
    (∃ k, FromCon cx st dirs p k x (cx.cons.getD k default)) ∨
    ∃ e l a b i, (e, l) ∈ cx.ents.zipIdx.toList ∧ e.ends? = some (a, b) ∧
      dirs.getD l none = some i ∧
      (a = p ∧ x.locus = .line ⟨b, i.dir⟩ ∨ b = p ∧ x.locus = .line ⟨a, i.dir⟩) := by
  unfold loci at h
  dsimp only at h
  replace h := List.mem_append.1 h
  rcases h with h | h
  · refine .inl ?_
    replace h := List.mem_flatMap.1 h
    obtain ⟨k, -, h⟩ := h
    refine ⟨k, ?_⟩
    split at h
    · cases h
    generalize cx.cons.getD k default = c at h ⊢
    split at h
    · split at h
      · rename_i g
        simp only [Bool.and_eq_true, beq_iff_eq] at g
        obtain ⟨⟨rfl, g⟩, -⟩ := g
        exact .toPoint g (by rw [List.mem_singleton.1 h])
      split at h
      · rename_i g
        simp only [Bool.and_eq_true, beq_iff_eq] at g
        obtain ⟨rfl, -⟩ := g
        exact .ofPoint (by rw [List.mem_singleton.1 h])
      split at h
      · rename_i g
        simp only [Bool.and_eq_true, beq_iff_eq] at g
        obtain ⟨rfl, -⟩ := g
        split at h
        · rename_i hl
          exact .toLine hl (by rw [List.mem_singleton.1 h])
        · cases h
      split at h
      · split at h
        · rename_i hb hi
          split at h
          · rename_i g
            simp only [Bool.or_eq_true, beq_iff_eq] at g
            exact .ofLine hb hi g (by rw [List.mem_singleton.1 h])
          · cases h
        · cases h
      · cases h
    · split at h
      · rename_i g
        simp only [Bool.and_eq_true, beq_iff_eq] at g
        obtain ⟨rfl, -⟩ := g
        split at h
        · rename_i hl
          exact .onLine hl (by rw [List.mem_singleton.1 h])
        · cases h
      · split at h
        swap; · cases h
        rename_i ho
        split at h
        · rename_i g
          simp only [Bool.and_eq_true, beq_iff_eq] at g
          obtain ⟨⟨rfl, -⟩, -⟩ := g
          exact .onCircle ho (by rw [List.mem_singleton.1 h])
        split at h
        · rename_i g
          simp only [Bool.and_eq_true, beq_iff_eq] at g
          obtain ⟨⟨rfl, -⟩, -⟩ := g
          exact .through ho (by rw [List.mem_singleton.1 h])
        · cases h
    · rename_i a b
      have one : ∀ a b, x ∈ (match cx.ends a, cx.ends b with
          | some (x, y), some (u, v) =>
            if !(flag st.placed u && flag st.placed v) then [] else
            if x == p && flag st.placed y then
              [({ locus := .circle y (.between u v), uses := [k], key := none, cost := 1 } : Cand)]
            else if y == p && flag st.placed x then
              [({ locus := .circle x (.between u v), uses := [k], key := none, cost := 1 } : Cand)]
            else []
          | _, _ => []) → ∃ y z u w, cx.ends a = some (y, z) ∧ cx.ends b = some (u, w) ∧
            (y = p ∧ x.locus = .circle z (.between u w) ∨
              z = p ∧ x.locus = .circle y (.between u w)) := by
        intro a b h
        split at h
        swap; · cases h
        rename_i y z u w ha hb
        refine ⟨y, z, u, w, ha, hb, ?_⟩
        split at h
        · cases h
        split at h
        · rename_i g
          simp only [Bool.and_eq_true, beq_iff_eq] at g
          exact .inl ⟨g.1, by rw [List.mem_singleton.1 h]⟩
        split at h
        · rename_i g
          simp only [Bool.and_eq_true, beq_iff_eq] at g
          exact .inr ⟨g.1, by rw [List.mem_singleton.1 h]⟩
        · cases h
      replace h := List.mem_append.1 h
      rcases h with h | h
      · obtain ⟨y, z, u, w, ha, hb, hx⟩ := one a b h
        exact .equalLeft ha hb hx
      · obtain ⟨y, z, u, w, ha, hb, hx⟩ := one b a h
        exact .equalRight ha hb hx
    · split at h
      · exact .touchLine h
      · exact .touchLine' h
      · exact .touchCircle h
    · cases h
  · refine .inr ?_
    replace h := List.mem_filterMap.1 h
    obtain ⟨⟨e, l⟩, he, h⟩ := h
    dsimp only at h
    split at h
    swap; · cases h
    rename_i a b D key k hab hD
    refine ⟨e, l, a, b, _, he, hab, hD, ?_⟩
    split at h
    · cases h
    split at h
    · rename_i g
      simp only [Bool.and_eq_true, beq_iff_eq] at g
      cases h
      exact .inl ⟨g.1, rfl⟩
    split at h
    · rename_i g
      simp only [Bool.and_eq_true, beq_iff_eq] at g
      cases h
      exact .inr ⟨g.1, rfl⟩
    · cases h

theorem knownLine_ok' {l : ℕ} {m : Line} {key : DirKey}
    (h : knownLine cx st dirs l = some (m, key)) : ∃ a b i, cx.ends l = some (a, b) ∧
      dirs.getD l none = some i ∧ m.dir = i.dir ∧ (m.through = a ∨ m.through = b) := by
  simp only [knownLine, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨a, b⟩, hab, i, hi, h⟩ := h
  refine ⟨a, b, i, hab, hi, ?_⟩
  dsimp only at h
  split at h
  · cases h; exact ⟨rfl, .inl rfl⟩
  · split at h
    · cases h; exact ⟨rfl, .inr rfl⟩
    · cases h

/-! ### The constraints about an entity -/

/-- The entity an unknown belongs to. -/
def Unknown.place : Unknown → ℕ
  | .point p => p
  | .radius o => o

theorem getD_modify {α : Type} (a : Array (List α)) (i j : ℕ) (f : List α → List α) :
    (a.modify i f).getD j [] = if i = j ∧ i < a.size then f (a.getD j []) else a.getD j [] := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases e : i = j
  · subst e
    by_cases h : i < a.size <;> simp [h]
  · simp [e]

/-- The planner looks a constraint up for an entity only when the constraint is about it. -/
theorem about_mem {i k : ℕ} (h : k ∈ (Ctx.of s).about.getD i []) :
    ∃ c, s.all[k]? = some c ∧ ∃ u ∈ c.unknowns s, u.place = i := by
  let P : Array (List ℕ) → Prop := fun a => ∀ i, ∀ k ∈ a.getD i [],
    ∃ c, s.all[k]? = some c ∧ ∃ u ∈ c.unknowns s, u.place = i
  have pl : ∀ u : Unknown, (match u with | .point p => p | .radius o => o) = u.place := by
    intro u; cases u <;> rfl
  have inner : ∀ (c : Constraint) (k : ℕ), s.all[k]? = some c → ∀ acc, P acc →
      P ((c.unknowns s).foldl (init := acc) fun acc u =>
        acc.modify (match u with | .point p => p | .radius o => o)
          fun l => if l.contains k then l else k :: l) := by
    intro c k hk acc h
    refine foldl_inv (P := P) _ h ?_
    intro acc u hu h i k' hk'
    rw [pl, getD_modify] at hk'
    split at hk'
    · rename_i e
      split at hk'
      · exact h i k' hk'
      · rcases List.mem_cons.1 hk' with rfl | hk'
        · exact ⟨c, hk, u, hu, e.1⟩
        · exact h i k' hk'
    · exact h i k' hk'
  have start : P (s.entities.toArray.map fun _ => []) := by
    intro i k hk
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_map] at hk
    cases e : s.entities.toArray[i]? <;> simp [e] at hk
  have rev : ∀ a : Array (List ℕ), P a → k ∈ (a.map List.reverse).getD i [] →
      ∃ c, s.all[k]? = some c ∧ ∃ u ∈ c.unknowns s, u.place = i := by
    intro a ha h
    refine ha i k ?_
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_map] at h
    rw [Array.getD_eq_getD_getElem?]
    cases e : a[i]? <;> simp [e] at h ⊢
    exact h
  refine rev _ ?_ h
  rw [← Array.foldl_toList]
  refine foldl_inv (P := P) _ start ?_
  rintro acc ⟨c, k⟩ hc h
  exact inner c k (zipIdx_mem hc) acc h

/-! ### The next step -/

/-- Two points placed together: one line touches two circles, each at an end of the line. -/
theorem touchStep_ok {e : Step} (h : touchStep cx st = some e) :
    ∃ k k' m m' l o o' a b c c',
      (∃ x y i, (Constraint.tangent x y i, k) ∈ cx.cons.zipIdx.toList ∧
        (x = l ∧ y = o ∨ x = o ∧ y = l)) ∧
      (∃ x y i, (Constraint.tangent x y i, k') ∈ cx.cons.zipIdx.toList ∧
        (x = l ∧ y = o' ∨ x = o' ∧ y = l)) ∧
      cx.ends l = some (a, b) ∧ cx.centre o = some c ∧ cx.centre o' = some c' ∧
      cx.rim o a = true ∧ cx.rim o' b = true ∧ flag st.placed a = false ∧
      flag st.placed b = false ∧
      e = .touch a b c (.radius o) c' (.radius o') [k, k', m, m'] (deciders cx st [a, b]) := by
  unfold touchStep at h
  dsimp only at h
  obtain ⟨⟨k, l, o⟩, h1, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨⟨k', l', o'⟩, h2, h⟩ := List.exists_of_findSome?_eq_some h
  have tan : ∀ {k l o : ℕ}, (k, l, o) ∈ (cx.cons.zipIdx.toList.filterMap fun (c, k) =>
      if !!flag st.used k then none else
      match c with
      | .tangent a b _ =>
        if cx.straight a && cx.round b then some (k, a, b)
        else if cx.round a && cx.straight b then some (k, b, a) else none
      | _ => none) → ∃ x y i, (Constraint.tangent x y i, k) ∈ cx.cons.zipIdx.toList ∧
        (x = l ∧ y = o ∨ x = o ∧ y = l) := by
    intro k l o h
    replace h := List.mem_filterMap.1 h
    obtain ⟨⟨c, j⟩, hc, h⟩ := h
    dsimp only at h
    split at h
    · cases h
    split at h
    · rename_i a b i
      split at h
      · cases h; exact ⟨_, _, i, hc, .inl ⟨rfl, rfl⟩⟩
      · split at h
        · cases h; exact ⟨_, _, i, hc, .inr ⟨rfl, rfl⟩⟩
        · cases h
    · cases h
  have h1 := tan h1
  have h2 := tan h2
  dsimp only at h
  split at h
  · cases h
  rename_i g
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at g
  obtain ⟨-, rfl⟩ := g
  obtain ⟨⟨a, b⟩, hab, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨c', hc', h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  swap; · cases h
  rename_i g1
  rw [Bool.and_eq_true] at g1
  dsimp only [Option.bind_eq_bind, Option.bind_some] at h
  split at h
  · cases h
  rename_i g2
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at g2
  obtain ⟨m, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨m', -, h⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨k, k', m, m', l, o, o', a, b, c, c', h1, h2, hab, hc, hc', g1.1, g1.2, g2.1.1.1,
    g2.1.1.2, (Option.some.inj h).symm⟩

/-- The kinds of step the planner takes next. -/
theorem next_ok {e : Step} (h : next cx st = some e) :
    (∃ o, o < cx.ents.size ∧ Plan.sizeOf cx st (dirsNow cx st) o = some e) ∨
    (∃ p, p < cx.ents.size ∧ flag st.placed p = false ∧ direct cx st p = some e) ∨
    (∃ p n a b alts, p < cx.ents.size ∧ cx.point p = true ∧ flag st.placed p = false ∧
      bestPair (loci cx st (dirsNow cx st) p) = some (n, a, b, alts) ∧
      e = .meet p a.locus b.locus (a.uses ++ b.uses) (deciders cx st [p]) alts) ∨
    touchStep cx st = some e := by
  unfold next at h
  dsimp only at h
  rw [orElse_some, orElse_some] at h
  rcases h with h | ⟨-, h | ⟨-, h⟩⟩
  · obtain ⟨o, ho, h⟩ := List.exists_of_findSome?_eq_some h
    rw [List.mem_filter, List.mem_range] at ho
    exact .inl ⟨o, ho.1, h⟩
  · obtain ⟨p, hp, h⟩ := List.exists_of_findSome?_eq_some h
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true'] at hp
    exact .inr (.inl ⟨p, hp.1, hp.2.2, h⟩)
  · refine .inr (.inr ?_)
    let P : Option (ℕ × ℕ × Cand × Cand × List (Locus × Locus × List ℕ)) → Prop :=
      fun best => ∀ n p a b alts, best = some (n, p, a, b, alts) →
        (p < cx.ents.size ∧ cx.point p = true ∧ flag st.placed p = false) ∧
          bestPair (loci cx st (dirsNow cx st) p) = some (n, a, b, alts)
    generalize hb : List.foldl _ _ _ = best at h
    have B : P best := by
      rw [← hb]
      refine foldl_inv (P := P) _ (fun _ _ _ _ _ h => nomatch h) ?_
      intro best q hq ih n p a b alts hx
      simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true'] at hq
      split at hx
      · rename_i e1
        split at hx
        · cases hx; exact ⟨hq, e1⟩
        · exact ih _ _ _ _ _ hx
      · rename_i e1
        cases hx; exact ⟨hq, e1⟩
      · exact ih _ _ _ _ _ hx
    split at h
    · rename_i n p a b alts
      obtain ⟨⟨h1, h2, h3⟩, h4⟩ := B _ _ _ _ _ rfl
      exact .inl ⟨p, n, a, b, alts, h1, h2, h3, h4, (Option.some.inj h).symm⟩
    · exact .inr h

end Sketch
