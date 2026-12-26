/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Proofs.Split.Chain
import SketchProofs.Statements

/-!
# Bodies split by sketches

`Sketch.extrudeCutter`, `Sketch.revolveCutter` and `Sketch.revolveCutters`, which cuts from all six
sides, make of a sketch what bodies are split by. This
module proves that they meet the condition of leancad's theorems about splits
(`LeanKernel.Cutter.Tame`), for every sketch, plane and axis that they do not refuse. The edges of a
sketch are segments, arcs and circles, so no kind of sketch is left out.

So the tactic `split_chain` proves for a part that is made of one solid by splits with sketches that
its bodies are together the solid, that no two of them have an interior point in common, and that
their volumes add up to its volume:

```
theorem aboutX_divides : aboutX.Divides cube := by split_chain
```

It says this of the bodies of a part that is accepted. It does not say that the part is accepted,
how many bodies it has, or that none of them is empty.
-/

namespace Sketch

open LeanKernel LeanKernel.Solid
open Spec (IsArc)

/-- Every leg of the chain is a segment or a circular arc. -/
def Chain.Round (o : Chain) : Prop := ∀ l ∈ o.legs, IsArc l

private theorem of_bind {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem of_mapError {ε ε' α : Type} {x : Except ε α} {f : ε → ε'} {a : α}
    (h : x.mapError f = .ok a) : x = .ok a := by
  cases x with
  | error _ => cases h
  | ok a => exact congrArg Except.ok (Except.ok.inj h)

private theorem isArc_leg (e : Edge) (forwards : Bool) : IsArc (e.leg forwards) := by
  unfold Edge.leg
  dsimp only
  split <;> trivial

private theorem round_chainsOf : ∀ (n : ℕ) (l : List Edge), ∀ o ∈ chainsOf n l, o.Round
  | 0, _, o, h => by simp [chainsOf] at h
  | _ + 1, [], o, h => by simp [chainsOf] at h
  | n + 1, first :: rest, o, h => by
    unfold chainsOf at h
    split at h
    · rcases List.mem_cons.1 h with rfl | h
      · intro l hl
        obtain rfl := List.mem_singleton.1 hl
        exact isArc_leg _ _
      · exact round_chainsOf n _ o h
    · dsimp only at h
      rcases List.mem_cons.1 h with rfl | h
      · intro l hl
        obtain ⟨x, -, rfl⟩ := List.mem_map.1 hl
        exact isArc_leg _ _
      · exact round_chainsOf n _ o h

/-- The chains of a solved sketch are of segments and circular arcs. -/
theorem Solution.round_of_chains {sol : Solution} {l : List Chain} (h : sol.chains = .ok l) :
    ∀ o ∈ l, o.Round := by
  have e : l = chainsOf sol.edges.length sol.edges := by
    unfold Solution.chains at h
    dsimp only at h
    split at h
    · split at h
      · cases h
      split at h
      · cases h
      split at h
      · cases h
      obtain ⟨_, -, h⟩ := of_bind h
      split at h
      · cases h
      exact (Except.ok.inj h).symm
    · cases h
  exact e ▸ round_chainsOf _ _

private theorem Chain.Round.mapped {o : Chain} (h : o.Round) (f : P2 → P2) :
    (o.mapped f).Round := by
  intro l hl
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
  have := h m hm
  cases m <;> trivial

private theorem round_of_beside {sol : Solution} {l : List Chain} {axis : Axis} {plane : FaceFrame}
    {b : Beside} (hl : ∀ o ∈ l, o.Round) (h : sol.beside l axis plane = .ok b) :
    ∀ o ∈ b.chains, o.Round := by
  have more : ∀ {l : List Chain} (f : P2 → P2), (∀ o ∈ l, o.Round) →
      ∀ o ∈ l.map (·.mapped f), o.Round := by
    intro l f h o ho
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ho
    exact (h p hp).mapped f
  unfold Solution.beside at h
  obtain ⟨⟨p, d⟩, -, h⟩ := of_bind h
  dsimp only at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (obtain rfl := Except.ok.inj h
       first
         | exact more _ hl
         | exact more _ (more _ hl))

private theorem mem_of_mem_regions {l : List Chain} {r : Region} (h : r ∈ regions l) :
    r.outer ∈ l ∧ ∀ o ∈ r.holes, o ∈ l := by
  have mem : ∀ {o : Chain} {i : Nat} {a : List Nat} {g : Chain × Nat → List Nat},
      (o, i, a) ∈ l.zipIdx.map (fun (x : Chain × Nat) => (x.1, x.2, g x)) → o ∈ l := by
    intro o i a g h
    obtain ⟨⟨x, j⟩, hx, e⟩ := List.mem_map.1 h
    cases e
    exact List.fst_mem_of_mem_zipIdx hx
  obtain ⟨⟨o, i, a⟩, hx, e⟩ := List.mem_filterMap.1 h
  dsimp only at e
  split at e
  · cases e
  obtain rfl := Option.some.inj e
  refine ⟨mem hx, fun q hq => ?_⟩
  obtain ⟨⟨o', i', a'⟩, hy, e⟩ := List.mem_filterMap.1 hq
  dsimp only at e
  split at e
  · obtain rfl := Option.some.inj e
    exact mem hy
  · cases e

private theorem tested_withRemarks {s : Solid} (h : s.Tested) (l : List String) :
    (s.withRemarks l).Tested := by
  unfold withRemarks
  split <;> exact h

private theorem of_mapM {ε α β : Type} {f : α → Except ε β} : ∀ {l : List α} {m : List β},
    l.mapM f = .ok m → ∀ y ∈ m, ∃ x ∈ l, f x = .ok y
  | [], m, h, y, hy => by obtain rfl := Except.ok.inj h; cases hy
  | x :: l, m, h, y, hy => by
    rw [List.mapM_cons] at h
    obtain ⟨a, ha, h⟩ := of_bind h
    obtain ⟨m', hm, h⟩ := of_bind h
    obtain rfl := Except.ok.inj h
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨x, by simp, ha⟩
    · obtain ⟨z, hz, e⟩ := of_mapM hm y hy
      exact ⟨z, by simp [hz], e⟩

private theorem tested_solidOf {sk : Sketch} {l : List Region} {make : Chain → Res Solid}
    {s : Solid}
    (hm : ∀ r ∈ l, ∀ o, o = r.outer ∨ o ∈ r.holes → ∀ t, make o = .ok t → t.Tested)
    (h : solidOf sk l make = .ok s) : s.Tested := by
  unfold solidOf at h
  split at h
  · rename_i r
    obtain ⟨u, hu, h⟩ := of_bind h
    obtain ⟨c, hc, h⟩ := of_bind h
    obtain rfl := Except.ok.inj h
    refine tested_cuts (hm r (by simp) _ (.inl rfl) u hu) fun v hv => ?_
    obtain ⟨o, ho, e⟩ := of_mapM hc v hv
    obtain ⟨w, hw, e⟩ := of_bind e
    obtain rfl := Except.ok.inj e
    -- the word for a hole is a note, which `Tested` does not read
    exact hm r (by simp) o (.inr ho) w hw
  · obtain ⟨m, hs, h⟩ := of_bind h
    obtain rfl := Except.ok.inj h
    refine tested_unions fun t ht => ?_
    obtain ⟨r, hr, e⟩ := of_mapM hs t ht
    obtain ⟨u, hu, e⟩ := of_bind e
    obtain ⟨c, hc, e⟩ := of_bind e
    obtain rfl := Except.ok.inj e
    -- so is the name of an outline
    refine tested_cuts (a := u) (hm r hr _ (.inl rfl) u hu) fun v hv => ?_
    obtain ⟨o, ho, e⟩ := of_mapM hc v hv
    obtain ⟨w, hw, e⟩ := of_bind e
    obtain rfl := Except.ok.inj e
    exact hm r hr o (.inr ho) w hw

private theorem isArc_reversed {start : P2} {legs : List Leg} (h : ∀ l ∈ legs, IsArc l) :
    ∀ l ∈ (Leg.reversed start legs).2, IsArc l := by
  have go : ∀ (legs back : List Leg) (a : P2), (∀ l ∈ legs, IsArc l) → (∀ l ∈ back, IsArc l) →
      ∀ l ∈ (legs.foldl (init := (a, back)) fun (a, back) l => (l.stop, (match l with
        | .to _ => .to a
        | .arc c way _ => .arc c (!way) a
        | .bend p w2 _ => .bend p w2 a) :: back)).2, IsArc l := by
    intro legs
    induction legs with
    | nil => exact fun _ _ _ h => h
    | cons m legs ih =>
      intro back a h k
      refine ih _ _ (fun l hl => h l (List.mem_cons_of_mem _ hl)) fun l hl => ?_
      rcases List.mem_cons.1 hl with rfl | hl
      · have := h m List.mem_cons_self
        cases m <;> trivial
      · exact k l hl
  exact go legs [] start h fun _ h => by cases h

private theorem Chain.Round.reversed {o : Chain} (h : o.Round) : o.reversed.Round :=
  isArc_reversed (start := o.start) h

private theorem tested_withMark {c : Cutter} (h : c.Tested) (m : Exactness) :
    (c.withMark m).Tested := by
  intro box s e
  rcases hu : c.solidFor box with _ | u
  · simp [Cutter.withMark, hu, Except.map] at e
  · obtain rfl : u.withMark m = s := by simpa [Cutter.withMark, hu, Except.map] using e
    exact (tested_of_bare (bare_withMark u m)).2 (h box u hu)

private theorem tested_cutter {sol : Solution} {l : List Chain} {remarks : List String}
    {swap : Bool} {make : Chain → Cutter} {t : Cutter}
    (hm : ∀ o ∈ l, (make o).Tested ∧ (make o.reversed).Tested)
    (h : sol.cutter l remarks swap make = .ok t) : t.Tested := by
  have hm' : ∀ o ∈ (if swap then l.map (·.reversed) else l), (make o).Tested := by
    intro o ho
    split at ho
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ho
      exact (hm p hp).2
    · exact (hm o ho).1
  unfold Solution.cutter at h
  dsimp only at h
  cases hs : swap && l.any (·.closed) <;>
    simp only [hs, ite_true, Bool.false_eq_true, ite_false] at h
  case true => cases h
  generalize (if swap then l.map (·.reversed) else l) = l at h hm'
  split at h
  · rename_i o
    obtain rfl := Except.ok.inj h
    intro box s e
    obtain ⟨u, hu, e⟩ := of_bind e
    obtain rfl := Except.ok.inj e
    exact tested_withRemarks (hm' o (by simp) box u hu) _
  · split at h
    · cases h
    obtain rfl := Except.ok.inj h
    intro box s e
    obtain ⟨u, hu, e⟩ := of_bind e
    obtain rfl := Except.ok.inj e
    refine tested_withRemarks (tested_solidOf (fun r hr o ho v hv => ?_) hu) _
    have k := mem_of_mem_regions hr
    exact hm' o (ho.elim (· ▸ k.1) (k.2 o)) box v hv

/-- What a sketch cuts when it is carried straight through all the bodies meets the condition of the
theorems about splits. -/
theorem tame_extrudeCutter : Spec.ExtrudeCutterTame := by
  intro s plane swap t h
  obtain ⟨⟨sol, remarks⟩, -, h⟩ := of_bind (of_mapError h)
  obtain ⟨site, -, h⟩ := of_bind h
  obtain ⟨_, -, h⟩ := of_bind h
  obtain ⟨l, -, h⟩ := of_bind h
  obtain ⟨c, hc, h⟩ := of_bind h
  obtain rfl := Except.ok.inj h
  exact Cutter.tame_of_tested (tested_withMark (tested_cutter
    (fun _ _ => ⟨Cutter.tested_extruded _ _ _ _ _ _, Cutter.tested_extruded _ _ _ _ _ _⟩)
    (of_mapError hc)) _)

/-- What a sketch cuts when it is turned about an axis meets the condition of the theorems about
splits. -/
theorem tame_revolveCutter : Spec.RevolveCutterTame := by
  intro s axis plane swap t h
  obtain ⟨⟨sol, remarks⟩, -, h⟩ := of_bind (of_mapError h)
  obtain ⟨site, -, h⟩ := of_bind h
  obtain ⟨_, -, h⟩ := of_bind h
  obtain ⟨b, hb, h⟩ := of_bind h
  obtain ⟨c, hc, h⟩ := of_bind h
  obtain rfl := Except.ok.inj h
  obtain ⟨l, hl, hb⟩ := of_bind (of_mapError hb)
  have round := round_of_beside (Solution.round_of_chains hl) hb
  exact Cutter.tame_of_tested (tested_withMark (tested_cutter
    (fun o ho => ⟨Cutter.tested_revolved (round o ho) _ _ _,
      Cutter.tested_revolved (round o ho).reversed _ _ _⟩) (of_mapError hc)) _)

/-- So does what it cuts from all six sides, in each of its six planes. -/
theorem tame_revolveCutters : Spec.RevolveCuttersTame := by
  intro s axis swap l h p hp
  obtain ⟨⟨n, plane⟩, -, e⟩ := of_mapM h p hp
  obtain ⟨t, ht, e⟩ := of_bind e
  obtain rfl := Except.ok.inj e
  exact tame_revolveCutter s axis plane swap t ht

end Sketch

macro_rules | `(tactic| tame_cutter) => `(tactic| exact Sketch.tame_extrudeCutter _ _ _)
macro_rules | `(tactic| tame_cutter) => `(tactic| exact Sketch.tame_revolveCutter _ _ _ _)
macro_rules | `(tactic| tame_cutter) => `(tactic| exact Sketch.tame_revolveCutters _ _ _)
