/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.RunSketch

/-!
# Starting a drag on the picked sketch

A view can have failures for other sketches, including ones drawn behind the part.
The numbers offered to the next gesture must belong to the sketch that is picked.
-/

namespace IdeilProofs.UI.SketchFresh

open Ideil.Core Ideil.UI

/-- Every unrelated failure is skipped when the view looks for a reason to refuse. -/
theorem available :
  ∀ (s : State) src (p : Cad.Pane) (d : Cad.SketchData) (tab : EditorDoc),
    let tabs := (s.sketchDocs src).filter (State.holds src)
    s.paneOf? src = some p → p.picksSketch = true → p.pick = some d.decl →
    p.sketch.data? = some d → d.version = p.version → d.locked? = none →
    p.dueAt = none → p.sketch.hold? = none → p.sketch.moved = false →
    tabs[0]? = some tab → tab.readOnly = false → p.srcGen = some (tab.uid, tab.editGen) →
    (∀ t ∈ tabs, t.buf.lines = tab.buf.lines) →
    (∀ e ∈ p.failed, e.1 ≠ .list p.version ∧ e.1 ≠ .sketch p.version d.decl) →
    s.sketchFresh? src = .ok (d, tab.buf.lines) := by
  intro s src p d tab tabs pane picked pick data version unlocked due hold moved first writable
    gen agree unrelated
  have list : p.failure? (.list p.version) = none := by
    unfold Cad.Pane.failure?
    apply congrArg (Option.map (Prod.snd : Cad.Ask × String → String)) (a₂ := none)
    apply Array.find?_eq_none.mpr
    intro e he h
    apply (unrelated e he).1
    cases hv : e.1 with
    | list v =>
      rw [hv] at h
      change (v == p.version) = true at h
      rw [beq_iff_eq.mp h]
    | _ => rw [hv] at h; contradiction
  have sketch : p.failure? (.sketch p.version d.decl) = none := by
    unfold Cad.Pane.failure?
    apply congrArg (Option.map (Prod.snd : Cad.Ask × String → String)) (a₂ := none)
    apply Array.find?_eq_none.mpr
    intro e he h
    apply (unrelated e he).2
    cases hv : e.1 with
    | sketch v decl =>
      rw [hv] at h
      change (v == p.version && decl == d.decl) = true at h
      simp at h
      rw [h.1, h.2]
    | _ => rw [hv] at h; contradiction
  have all : tabs.all (fun t => sameLines t.buf.lines tab.buf.lines) = true := by
    apply Array.all_eq_true_iff_forall_mem.mpr
    intro t ht
    rw [agree t ht]
    simp [sameLines, withPtrEq, Nat.all_eq_finRange_all]
  unfold tabs at first all
  simp [State.sketchFresh?, pane, picked, first, writable, due, list, pick, sketch,
    data, version, hold, moved, gen, all, unlocked]
  rfl

/-- The picked declaration is checked before a gesture receives any numbers. -/
theorem wrongDeclaration :
  ∀ (s : State) src (p : Cad.Pane) (d : Cad.SketchData),
    s.paneOf? src = some p → p.sketch.data? = some d → p.pick ≠ some d.decl →
    (s.sketchFresh? src).toOption = none := by
  intro s src p d pane data wrong
  simp [State.sketchFresh?, pane, data, wrong]
  repeat' first | rfl | split

end IdeilProofs.UI.SketchFresh
