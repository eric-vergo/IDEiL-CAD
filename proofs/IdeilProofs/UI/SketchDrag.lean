/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.RunSketch
import IdeilProofs.Core.Undo

/-!
# Which undo step belongs to a sketch drag

A press remembers each tab's lines, physical line breaks and history. An answer may return
to that press or write a single change from it. Escape restores it. A release makes no edit.
The comparison below includes both editor groups, in order. It does not model solver arithmetic,
native events, a disk write or the rest of the event loop.
-/

namespace IdeilProofs.UI.SketchDrag

open Ideil.Core Ideil.UI

/-- The text and physical line breaks of a tab, and all its undo and redo steps. -/
private abbrev Contents := Array String × Endings × Undo

/-- What a user can still edit or take back in this tab. -/
private def contents (d : EditorDoc) : Contents := (d.buf.lines, d.layout.endings, d.undo)

/-- The same observations in both groups, with their dividing point. -/
private def view (s : State) := (s.docs.size, s.allDocs.map contents)

/-- The text and physical line breaks of the press, with the complete stacks then. -/
private def original (b : Cad.DragBase) : Contents := (b.buf.lines, b.ends, b.undo)

/-- A single step from the press. The old steps survive in order up to the editor's trim.
Undo gives the press buffer and redo restores the displayed lines. -/
private def OneStep (b : Cad.DragBase) (d : EditorDoc) : Prop :=
  d.buf.lines ≠ b.buf.lines ∧ d.undo.future = [] ∧
    ∃ st tail u v r, d.undo.past = st :: tail ∧ tail <+: b.undo.past ∧
      d.undo.undo d.buf = some (u, b.buf) ∧ u.redo b.buf = some (v, r) ∧ r.lines = d.buf.lines

/-- All tabs are still on the expected generation of a known document incarnation. -/
private def Current (s : State) (src : System.FilePath) (h : Cad.DragText) : Prop :=
  s.tabsOf src = h.tabs ∧ (h.bases.toList.map Cad.DragBase.key).Nodup ∧
    ∀ d ∈ s.allDocs, State.holds src d = true →
    (h.bases.find? (·.key == (d.uid, d.incarnation))).isSome

/-- The isolated range writer can apply the source ranges in every tab on its own text at the
press. This is independent of the move count, grouping, routing and release logic. -/
private def Writable (s : State) (src : System.FilePath) (h : Cad.DragText)
    (g : Cad.Gesture) : Prop :=
  ∀ d ∈ s.allDocs, State.holds src d = true →
    ∀ b, h.bases.find? (·.key == (d.uid, d.incarnation)) = some b →
      let base := d.dragBack b
      let one := { s with docs := #[{ base with undo := {} }], active := 0 }
      (one.tryGesture g).toOption.isSome

/-- The editor's fast comparison tests exactly equality of the line arrays. -/
private theorem same_iff (a b : Array String) : sameLines a b = true ↔ a = b := by
  constructor
  · intro h
    simp only [sameLines, withPtrEq, Bool.and_eq_true, beq_iff_eq, Nat.all_eq_finRange_all,
      List.all_eq_true] at h
    apply Array.ext h.1
    intro i hi hj
    have z := h.2 ⟨i, hi⟩ (List.mem_finRange _)
    simpa [getElem!_pos, hi, hj] using z
  · rintro rfl
    simp [sameLines, withPtrEq, Nat.all_eq_finRange_all]

/-- A trim of a nonempty stack keeps the head and a prefix of the old tail. -/
private theorem retain (limit budget : Nat) (x : UndoStep) (xs : List UndoStep) :
    ∃ ys, keepWithin limit budget (x :: xs) = x :: ys ∧ ys <+: xs := by
  obtain ⟨ys, h⟩ := IdeilProofs.Core.Undo.keepWithin_cons limit budget x xs
  have hp := IdeilProofs.Core.Undo.keepWithin_prefix limit budget (x :: xs)
  rw [h] at hp
  exact ⟨ys, h, (List.prefix_cons_inj x).mp hp⟩

/-- Pairing a physical inverse with the newest step keeps the text inverse and its order. -/
private theorem paired (u : Undo) (x : UndoStep) (xs : List UndoStep) (back : List EndChange)
    (h : u.past = x :: xs) :
    (u.pair back).future = u.future ∧
      ∃ y ys, (u.pair back).past = y :: ys ∧ ys <+: xs ∧
        ∀ b, y.restore b = x.restore b := by
  cases back with
  | nil => exact ⟨rfl, x, xs, h, List.prefix_refl _, fun _ => rfl⟩
  | cons a as_ =>
    let y := { x with ends := (a :: as_) ++ x.ends }
    obtain ⟨ys, hk, hp⟩ := retain u.limit u.lineBudget y xs
    simp only [Undo.pair, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, h]
    exact ⟨trivial, y, ys, hk, hp, fun _ => rfl⟩

/-- A paired step from the original buffer is the only new step. Its inverse works even
if all older steps have been trimmed. -/
private theorem from_press (u : Undo) (b c : Buffer) (back : List EndChange) :
    let v := (u.record b (LineDiff.of b.lines c.lines) c.cur).pair back
    v.future = [] ∧ ∃ st tail w z r, v.past = st :: tail ∧ tail <+: u.past ∧
      v.undo c = some (w, b) ∧ w.redo b = some (z, r) ∧ r.lines = c.lines := by
  let diff := LineDiff.of b.lines c.lines
  let x : UndoStep := { changes := [LineChange.back b.lines diff], cursor := b.cursor,
                         goalCol := b.goalCol, after := c.cur }
  obtain ⟨xs, hx, hpx⟩ := retain u.limit u.lineBudget x u.past
  let a := u.record b diff c.cur
  let v := a.pair back
  obtain ⟨hf, y, ys, hy, hpy, he⟩ := paired a x xs back hx
  have restore : y.restore c = b := by
    rw [he]
    simp only [x, diff, UndoStep.restore, LineChange.applyAll,
      IdeilProofs.Core.Undo.apply_back _ _ _ (IdeilProofs.Core.LineDiff.of_valid _ _)]
    exact IdeilProofs.Support.buffer_ext _ _ rfl rfl rfl
  have taken : ∃ w, v.undo c = some (w, b) := by
    change ∃ w, (a.pair back).undo c = some (w, b)
    simp only [Undo.undo, hy, restore]
    exact ⟨_, rfl⟩
  obtain ⟨w, hw⟩ := taken
  obtain ⟨z, p, hz⟩ := IdeilProofs.Core.Undo.redo_undo v w c b hw
  exact ⟨hf, y, ys, w, z, c.setCursor p, hy, hpy.trans hpx, hw, hz, rfl⟩

/-- Applying a partial operation to a list either fails or keeps all positions. -/
private theorem map_list {α : Type} (f : α → Except String α) (xs ys : List α)
    (h : xs.mapM f = .ok ys) :
    ys.length = xs.length ∧ ∀ (i : Nat) d, xs[i]? = some d →
      ∃ e, ys[i]? = some e ∧ f d = .ok e := by
  induction xs generalizing ys with
  | nil =>
    change Except.ok [] = (Except.ok ys : Except String _) at h
    cases h
    simp
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases hx : f x <;> rw [hx] at h
    · contradiction
    cases hs : xs.mapM f <;> rw [hs] at h
    · contradiction
    rename_i y zs
    change Except.ok (y :: zs) = (Except.ok ys : Except String _) at h
    cases h
    obtain ⟨sz, rel⟩ := ih zs hs
    refine ⟨by simp [sz], ?_⟩
    intro i d hd
    cases i with
    | zero =>
      simp at hd
      subst d
      exact ⟨y, rfl, hx⟩
    | succ i => exact rel i d hd

/-- The array traversal has the same property as the list traversal. -/
private theorem map_array {α : Type} (f : α → Except String α) (xs ys : Array α)
    (h : xs.mapM f = .ok ys) :
    ys.size = xs.size ∧ ∀ (i : Nat) d, xs[i]? = some d →
      ∃ e, ys[i]? = some e ∧ f d = .ok e := by
  have hl : xs.toList.mapM f = .ok ys.toList := by
    rw [← Array.toList_mapM, h]
    rfl
  simpa using map_list f xs.toList ys.toList hl

/-- Changing a tab's view never changes its contents. -/
private theorem map_cad (ds : Array EditorDoc) (i : Nat) (f : Cad.Pane → Cad.Pane) :
    (ds.modify i fun d => { d with cad := f d.cad }).map contents = ds.map contents := by
  apply Array.ext
  · simp
  · intro j _ _
    simp only [Array.getElem_map, Array.getElem_modify]
    split <;> rfl

/-- A display update in either group preserves the observation. -/
private theorem view_cad (s : State) (src : System.FilePath) (f : Cad.Pane → Cad.Pane) :
    view (s.modifyCad src f) = view s := by
  unfold State.modifyCad
  split
  · simp only [view, State.allDocs, Array.size_modify, Array.map_append, map_cad]
  · split
    · rename_i g hg
      split
      · simp only [view, State.allDocs, hg, Option.map_some, Option.getD_some, Array.map_append,
          map_cad]
      · rfl
    · rfl

/-- Direct restoration gives back the two original stacks and every physical line ending. -/
private theorem back_contents (d : EditorDoc) (b : Cad.DragBase) :
    contents (d.dragBack b) = original b := by
  unfold EditorDoc.dragBack
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, bne_eq_false_iff_eq,
      same_iff] at h
    change (d.buf.lines, d.layout.endings, b.undo) = original b
    rw [h.2]
    unfold original Document.Layout.endings
    rw [h.1.1.1, h.1.1.2, h.1.2]
  · cases hs : d.savedTab with
    | some file => rfl
    | none =>
      simp only [contents, EditorDoc.layout, EditorDoc.withText, hs, Option.getD_some, original]
      rfl

/-- The range writer supplies one candidate. Equal lines restore the press. Otherwise the
recorded inverse undoes the drag in one step. -/
private theorem result (d : EditorDoc) (b : Cad.DragBase) :
    contents (d.dragResult b) = original b ∨ OneStep b (d.dragResult b) := by
  unfold EditorDoc.dragResult
  split
  · exact .inl (back_contents _ _)
  · rename_i h
    exact .inr ⟨fun e => h ((same_iff _ _).mpr e.symm),
      from_press b.undo b.buf d.buf ((d.undo.past.head?.map (·.ends)).getD [])⟩

/-- An accepted edit always starts with the tab's own press and has at most one inverse. -/
theorem ownership :
  let step (b : Cad.DragBase) (d : EditorDoc) : Prop :=
    d.buf.lines ≠ b.buf.lines ∧ d.undo.future = [] ∧
      ∃ st tail u v r, d.undo.past = st :: tail ∧ tail <+: b.undo.past ∧
        d.undo.undo d.buf = some (u, b.buf) ∧ u.redo b.buf = some (v, r) ∧ r.lines = d.buf.lines
  ∀ (s : State) src (h : Cad.DragText) g d b t, State.holds src d = true →
    h.bases.find? (·.key == (d.uid, d.incarnation)) = some b →
    s.dragTab src h g d = .ok t →
      (t.buf.lines, t.layout.endings, t.undo) = (b.buf.lines, b.ends, b.undo) ∨
        (g ≠ none ∧ step b t) := by
  intro step
  rw [show step = OneStep from rfl]
  intro s src h g d b t hd hb hit
  simp only [State.dragTab, hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hb] at hit
  cases g with
  | none =>
    cases hit
    exact Or.inl (back_contents d b)
  | some edits =>
    dsimp only at hit
    split at hit
    · contradiction
    · rename_i u c _
      cases hit
      exact (result u.cur b).imp_right fun step => ⟨by simp, step⟩

/-- The cancellation branch spends no inverse, even for a tab holding arbitrary stacks. -/
theorem restore :
  ∀ (s : State) src (h : Cad.DragText) d b, State.holds src d = true →
    h.bases.find? (·.key == (d.uid, d.incarnation)) = some b →
      ∃ t, s.dragTab src h none d = .ok t ∧
        (t.buf.lines, t.layout.endings, t.undo) = (b.buf.lines, b.ends, b.undo) := by
  intro s src h d b hd hb
  exact ⟨d.dragBack b, by simp [State.dragTab, hd, hb], back_contents _ _⟩

/-- A press captures both stacks before any move. A later press has its own baseline. -/
theorem press :
  ∀ (s : State) src d, d ∈ s.allDocs → State.holds src d = true →
    let h := s.dragText src
    d.dragBase ∈ h.bases ∧ d.dragBase.buf = d.buf ∧ d.dragBase.ends = d.layout.endings ∧
      d.dragBase.undo.past = d.undo.past ∧ d.dragBase.undo.future = d.undo.future ∧
      ∀ point at_ data lines, (s.holdOf src point at_ data lines).toDragText = h := by
  intro s src d hd holds
  exact ⟨Array.mem_map_of_mem (Array.mem_filter.mpr ⟨hd, holds⟩), rfl, rfl, rfl, rfl,
    fun _ _ _ _ => rfl⟩

/-- A traversal whose operation succeeds at every element must succeed. -/
private theorem can_map {α : Type} (f : α → Except String α) (xs : Array α)
    (ok : ∀ d ∈ xs, ∃ e, f d = .ok e) : ∃ ys, xs.mapM f = .ok ys := by
  have each : ∀ d ∈ xs.toList, ∃ e, f d = .ok e := by simpa using ok
  rw [Array.mapM_eq_mapM_toList]
  generalize xs.toList = ds at each ⊢
  induction ds with
  | nil => exact ⟨#[], rfl⟩
  | cons d ds ih =>
    obtain ⟨e, he⟩ := each d (by simp)
    have more : ∀ a ∈ ds, ∃ b, f a = .ok b :=
      fun a ha => each a (List.mem_cons_of_mem _ ha)
    obtain ⟨ys, hy⟩ := ih more
    rw [List.mapM_cons, he]
    cases h : ds.mapM f with
    | error why => rw [h] at hy; contradiction
    | ok es => exact ⟨(e :: es).toArray, rfl⟩

/-- Ambiguous snapshots cannot be applied, even with matching generations. -/
theorem duplicate :
  ∀ (s : State) src (h : Cad.DragText) g, ¬ (h.bases.toList.map Cad.DragBase.key).Nodup →
    (s.dragTabs src h g).toOption = none := by
  intro s src h g clash
  unfold State.dragTabs
  split <;> rfl

/-- Every per-tab operation succeeds, so the transaction succeeds in both groups. -/
private theorem all_tabs (s : State) (src : System.FilePath) (h : Cad.DragText)
    (g : Option Cad.Gesture) (current : Current s src h)
    (ok : ∀ d ∈ s.allDocs, State.holds src d = true →
      ∀ b, h.bases.find? (·.key == (d.uid, d.incarnation)) = some b →
        ∃ e, s.dragTab src h g d = .ok e) :
    ∃ u c, s.dragTabs src h g = .ok (u, c) := by
  obtain ⟨same, distinct, found⟩ := current
  let f := s.dragTab src h g
  have each : ∀ d ∈ s.allDocs, ∃ e, f d = .ok e := by
    intro d hd
    cases ht : State.holds src d with
    | false => exact ⟨d, by simp [f, State.dragTab, ht]⟩
    | true =>
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (found d hd ht)
      exact ok d hd ht b hb
  obtain ⟨ds, first⟩ := can_map f s.docs fun d hd => each d (Array.mem_append.mpr (.inl hd))
  obtain ⟨os, second⟩ := can_map f ((s.other?.map (·.docs)).getD #[])
    fun d hd => each d (Array.mem_append.mpr (.inr hd))
  simp only [State.dragTabs, same, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [ite_eq_right (not_not_intro distinct), first, second]
  exact ⟨_, _, rfl⟩

/-- A press on distinct tabs can restore them while their generations and incarnations match. -/
theorem available :
  let currentTabs (s : State) (src : System.FilePath) (h : Cad.DragText) : Prop :=
    s.tabsOf src = h.tabs ∧ (h.bases.toList.map Cad.DragBase.key).Nodup ∧
      ∀ d ∈ s.allDocs, State.holds src d = true →
      (h.bases.find? (·.key == (d.uid, d.incarnation))).isSome
  ∀ (s : State) src,
    (((s.dragText src).bases.toList.map Cad.DragBase.key).Nodup →
      currentTabs s src (s.dragText src)) ∧
    ∀ h, currentTabs s src h → ∃ u c, s.dragTabs src h none = .ok (u, c) := by
  intro currentTabs
  rw [show currentTabs = Current from rfl]
  intro s src
  constructor
  · intro distinct
    refine ⟨rfl, distinct, ?_⟩
    intro d hd holds
    exact Array.find?_isSome.mpr
      ⟨d.dragBase, (press s src d hd holds).1, by simp [EditorDoc.dragBase]⟩
  · intro h now
    apply all_tabs s src h none now
    intro d _ hd b hb
    obtain ⟨e, he, _⟩ := restore s src h d b hd hb
    exact ⟨e, he⟩

/-- No tab of another document is a destination of a drag. -/
private theorem elsewhere (s : State) (src : System.FilePath) (h : Cad.DragText)
    (g : Option Cad.Gesture) (d e : EditorDoc)
    (he : s.dragTab src h g d = .ok e) (hd : State.holds src d = false) : e = d := by
  simp [State.dragTab, hd] at he
  exact he.symm

/-- The transaction covers both groups in order. It leaves every unrelated tab untouched. -/
theorem bothGroups :
  ∀ (s : State) src h g t c, s.dragTabs src h g = .ok (t, c) →
    t.docs.size = s.docs.size ∧ t.allDocs.size = s.allDocs.size ∧
      ∀ (i : Nat) d, s.allDocs[i]? = some d →
        ∃ e, t.allDocs[i]? = some e ∧ s.dragTab src h g d = .ok e ∧
          (State.holds src d = false → e = d) := by
  intro s src h g t c run
  let f := s.dragTab src h g
  let other := (s.other?.map (·.docs)).getD #[]
  unfold State.dragTabs at run
  split at run
  · contradiction
  · split at run
    · contradiction
    dsimp only at run
    cases hf : s.docs.mapM f with
    | error _ => rw [hf] at run; contradiction
    | ok ds =>
      rw [hf] at run
      cases ho : other.mapM f with
      | error _ => rw [ho] at run; contradiction
      | ok os =>
        rw [ho] at run
        cases run
        have all : s.allDocs.mapM f = .ok (ds ++ os) := by
          change (s.docs ++ other).mapM f = _
          rw [Array.mapM_append, hf, ho]
          rfl
        have actual : ((s.other?.map fun a => { a with docs := os }).map (·.docs)).getD #[] =
            os := by
          cases hother : s.other? with
          | some _ => rfl
          | none =>
            simp [other, hother] at ho
            change Except.ok #[] = (Except.ok os : Except String _) at ho
            exact Except.ok.inj ho
        obtain ⟨size, each⟩ := map_array f _ _ all
        refine ⟨(map_array f _ _ hf).1, ?_⟩
        simp only [State.allDocs, actual] at *
        refine ⟨size, ?_⟩
        intro i d hd
        obtain ⟨e, he, hde⟩ := each i d hd
        exact ⟨e, he, hde, elsewhere s src h g d e hde⟩

/-- Another edit or a different sequence of source tabs refuses the whole transaction. -/
theorem interveningEdit :
  ∀ (s : State) src (h : Cad.DragText) g, s.tabsOf src ≠ h.tabs →
    s.dragTabs src h g = .error RunSketch.elsewhereText := by
  intro s src h g changed
  simp [State.dragTabs, changed]

/-- A display update followed by a notice or a request to reread the document has no edit. -/
private theorem view_pair (s : State) (src : System.FilePath) (f g : Cad.Pane → Cad.Pane) :
    view ((s.modifyCad src f).modifyCad src g) = view s := by
  rw [view_cad, view_cad]

/-- A release only updates the view and its pending work. -/
theorem release :
  let seen (s : State) :=
    (s.docs.size, s.allDocs.map fun d => (d.buf.lines, d.layout.endings, d.undo))
  ∀ (s : State) src, seen (s.sketchLetGo src).1 = seen s := by
  intro seen
  rw [show seen = view from rfl]
  intro s src
  unfold State.sketchLetGo
  dsimp only
  split
  · rfl
  · split
    · exact view_pair _ _ _ _
    · split
      · exact view_pair _ _ _ _
      · exact view_cad _ _ _

/-- Without a hold a worker reply cannot write into the source. -/
theorem cancelled :
  ∀ (s : State) src, (s.paneOf? src).bind (·.sketch.hold?) = none →
    s.sketchFollow src = (s, #[]) := by
  intro s src gone
  unfold State.sketchFollow
  cases hp : s.paneOf? src with
  | none => rfl
  | some p =>
    simp only [hp, Option.bind_some] at gone
    dsimp only
    rw [gone]

/-- Escape uses exactly the cancellation transaction. A refusal keeps both groups. -/
theorem escape :
  let seen (s : State) :=
    (s.docs.size, s.allDocs.map fun d => (d.buf.lines, d.layout.endings, d.undo))
  ∀ (s : State) src h, (s.paneOf? src).bind (·.sketch.hold?) = some h →
    let t := (s.sketchDragBack src).1
    match s.dragTabs src h.toDragText none with
    | .ok (u, _) => seen t = seen u
    | .error _ => seen t = seen s := by
  intro seen
  rw [show seen = view from rfl]
  intro s src h hh
  simp only [State.sketchDragBack, hh]
  cases s.dragTabs src h.toDragText none with
  | error _ => exact view_pair _ _ _ _
  | ok a =>
    cases a
    exact view_pair _ _ _ _

/-- A rejected answer cannot repeat a write of the current drag. -/
theorem oldAnswer :
  ∀ (s t : State) src size?, ((t.paneOf? src).getD {}).moves.settled ≤
    ((s.paneOf? src).getD {}).moves.settled → s.sketchAnswered t src size? = (t, #[]) := by
  intro s t src size? old
  exact ite_eq_right (Nat.not_lt.mpr old)

/-- Errors can settle a move, but cannot replay the edit of a previous move. -/
theorem noValues :
  let seen (s : State) :=
    (s.docs.size, s.allDocs.map fun d => (d.buf.lines, d.layout.endings, d.undo))
  ∀ (s t : State) src (size? : Option Nat),
    let p := (t.paneOf? src).getD {}
    size?.any (fun n => p.sketch.data?.any (·.values.size == n)) = false →
      seen (s.sketchAnswered t src size?).1 = seen t := by
  intro seen
  rw [show seen = view from rfl]
  intro s t src size? p empty
  unfold p at empty
  simp only [State.sketchAnswered, empty, Bool.false_eq_true, ↓reduceIte]
  split
  · split
    · exact release t src
    · rfl
  · rfl

/-- Looking up a CAD tab by index selects exactly the tab found by reading the view. -/
private theorem find_view (ds : Array EditorDoc) (src : System.FilePath)
    (f : Cad.Pane → Cad.Pane) :
    let here (d : EditorDoc) := d.kind == .cad src
    let put (d : EditorDoc) := { d with cad := f d.cad }
    match ds.findIdx? here with
    | none => ds.find? here = none
    | some i => ∃ d, ds.find? here = some d ∧ (ds.modify i put).find? here = some (put d) := by
  intro here put
  rw [← Array.toArray_toList (xs := ds)]
  simp only [List.findIdx?_toArray, List.find?_toArray, List.modify_toArray]
  generalize ds.toList = xs
  induction xs with
  | nil => rfl
  | cons d ds ih =>
    have same : here (put d) = here d := rfl
    cases hd : here d with
    | true => simp [List.findIdx?_cons, hd, List.modify_cons, same]
    | false =>
      cases h : ds.findIdx? here <;>
        simp [List.findIdx?_cons, hd, h] at ih ⊢ <;> exact ih

/-- The view read after a write, whether it is in the active group or the other group. -/
private theorem pane_after (s : State) (src : System.FilePath) (f : Cad.Pane → Cad.Pane) :
    (s.modifyCad src f).paneOf? src = (s.paneOf? src).map f := by
  have left := find_view s.docs src f
  dsimp only at left
  unfold State.modifyCad
  split
  · rename_i i hi
    rw [hi] at left
    obtain ⟨d, hd, he⟩ := left
    simp only [State.paneOf?, State.allDocs, Array.find?_append, hd, he]
    rfl
  · rename_i hi
    rw [hi] at left
    split
    · rename_i g hg
      have right := find_view g.docs src f
      dsimp only at right
      split
      · rename_i j hj
        rw [hj] at right
        obtain ⟨d, hd, he⟩ := right
        simp only [State.paneOf?, State.allDocs, hg, Option.map_some, Option.getD_some,
          Array.find?_append, left, hd, he]
        rfl
      · rename_i hj
        rw [hj] at right
        simp only [State.paneOf?, State.allDocs, hg, Option.map_some, Option.getD_some,
          Array.find?_append, left, right]
        rfl
    · rename_i hg
      simp only [State.paneOf?, State.allDocs, hg, Option.map_none, Option.getD_none,
        Array.find?_append, left]
      rfl

/-- A pending drag precedes later reads. An export for this session goes first.
Either way the current serial stays eligible for delivery. -/
theorem requested :
  ∀ (p : Cad.Pane) point d, p.restricted = none → p.version ≠ 0 → p.writing? = none →
    p.sketch.drag? = some point → p.sketch.data? = some d → p.moves.waits = true →
    d.version = p.version →
      let a := Cad.Ask.drag p.version d.decl p.moves.before p.moves.given point
        p.sketch.dragAt.1.toBits p.sketch.dragAt.2.toBits
      let ticket := p.printing.filter (·.of.sid == p.sid)
      p.failure? a = none →
        p.next? = some ((ticket.map Cad.Exporting.ask).getD a) ∧
          p.moves.takes p.moves.given = true := by
  intro p point d trusted version writing drag data waiting same a ticket clear
  unfold a at clear
  refine ⟨?_, ?_⟩
  · unfold ticket
    cases queued : p.printing.filter (·.of.sid == p.sid) with
    | none =>
      simp only [Cad.Pane.next?, Cad.Pane.nextShown?, trusted, Option.isSome_none,
        beq_eq_false_iff_ne.mpr version, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        queued, writing, drag, data, waiting, same, beq_self_eq_true, Bool.and_self, clear]
      rfl
    | some e =>
      simp only [Cad.Pane.next?, Cad.Pane.nextShown?, trusted, Option.isSome_none,
        beq_eq_false_iff_ne.mpr version, Bool.or_self, Bool.false_eq_true, ↓reduceIte, queued]
      rfl
  · simpa [Cad.MoveCount.takes, Cad.MoveCount.waits] using waiting

/-- Reduction of the mouse handler tests a Boolean before looking at the point under the
pointer. A false condition leaves only the continuation for the sketch. -/
private theorem false_branch {α : Type} {P : Prop}
    (f : false.Reflects P → α) (g : true.Reflects P → α)
    (b : Bool) (h : b.Reflects P) (x : α) (no : b = false) (run : ∀ h, f h = x) :
    Bool.rec (motive := fun b => b.Reflects P → α) f g b h = x := by
  subst b
  exact run h

/-- A plain press on a point beneath the toolbar starts a fresh drag. The next move will have
its own number even if the previous drag still has an unanswered move. -/
theorem begins :
  ∀ (s : State) (a : Cad.At) (m : Ideil.Term.Mouse) p d r i lines,
    s.paneOf? a.src = some p → s.cur.cad = p → p.picksSketch = true →
    p.sketch.hold? = none → p.sketch.data? = some d → p.sketch.tool = .select →
    m.kind = .press → m.button = .left → m.mods.shift = false → m.mods.cmd = false →
    RunCad.picturePt? (layout s) p = some r →
    SketchBar.under? r (SketchBar.buttons d p.sketch) a.x a.y = none →
    d.rowUnder? (r.x, r.y, r.w, r.h) a.x a.y = none →
    let g := p.geom r.x r.y r.w r.h
    d.under? p.camera g (a.x, a.y) true = some i →
    d.under? p.camera g (a.x, a.y) = some i → (d.entities[i]?).any (·.kind == .point) = true →
    s.sketchFresh? a.src = .ok (d, lines) →
      ∃ t q, s.sketchMouse a m = some (t, #[.redraw]) ∧
        (∀ run, s.sketchLayer run a m = some (t, #[.redraw])) ∧ t.paneOf? a.src = some q ∧
        q.moves = p.moves.begin ∧ q.sketch.drag? = none ∧
        q.sketch.hold? = some (s.holdOf a.src i (a.x, a.y) d lines) := by
  intro s a m p d r i lines pane active sketch idle data select press left shift command pic
    button row g point hit kind fresh
  let h := s.holdOf a.src i (a.x, a.y) d lines
  let start (q : Cad.Pane) := { q with
    moves := q.moves.begin
    sketch := { q.sketch with
      picked := #[i], rule? := none, hold? := some h, drag? := none, note := "" } }
  let t := s.modifyCad a.src start
  have geom : RunCad.geom? (layout s) p = some g := by rw [RunCad.geom?, pic]; rfl
  have down : (Ideil.Term.MouseKind.press == .press) = true := rfl
  have mouse : s.sketchMouse a m = some (t, #[.redraw]) := by
    simp only [State.sketchMouse, active, idle, Option.any_none, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte]
    conv => lhs; whnf
    have other : (Cad.SketchTool.select == .take) = false := rfl
    have main : (Ideil.Term.MouseButton.left != .left) = false := rfl
    simp [active, data, geom, pic, press, left, select, other, main, row, point,
      guard, hit, shift, command, kind, fresh]
    apply false_branch
    · simp [active, sketch]
    · intro
      rfl
  refine ⟨t, start p, mouse, ?_, ?_, rfl, rfl, rfl⟩
  · intro run
    rw [← mouse]
    simp [State.sketchLayer, active, sketch, idle, press, down, pic, data, button, guard]
  · exact (pane_after s a.src start).trans (by rw [pane]; rfl)

/-- A second press cannot invalidate a request whose answer has yet to be written. -/
theorem busy :
  let seen (s : State) :=
    (s.docs.size, s.allDocs.map fun d => (d.buf.lines, d.layout.endings, d.undo))
  ∀ (s : State) (a : Cad.At) (m : Ideil.Term.Mouse) p,
    s.paneOf? a.src = some p → p = s.cur.cad → p.picksSketch = true →
    p.sketch.hold?.any (·.released) = true → m.kind = .press → m.button = .left →
      ∃ t q, s.sketchMouse a m = some (t, #[.redraw]) ∧ t.paneOf? a.src = some q ∧
        q.sketch.hold? = p.sketch.hold? ∧ q.moves = p.moves ∧ q.asking = p.asking ∧
        q.sketch.note ≠ "" ∧ seen t = seen s := by
  intro seen
  rw [show seen = view from rfl]
  intro s a m p pane active sketch waiting press left
  have yes : (s.cur.cad.picksSketch && m.kind == .press && m.button == .left &&
      s.cur.cad.sketch.hold?.any (·.released)) = true := by
    simp [← active, sketch, waiting, press, left]
    exact ⟨rfl, rfl⟩
  unfold State.sketchMouse
  rw [ite_eq_left yes]
  let note := "Waiting for the last move. Press Escape to cancel this drag."
  refine ⟨_, { p with sketch := { p.sketch with note } }, rfl, ?_, rfl, rfl, rfl,
    by change note ≠ ""; unfold note; decide, view_cad _ _ _⟩
  simp only [pane_after, pane]
  rfl

/-- Nothing else needs to happen between a successful answer and writing its numbers. -/
theorem routed :
  ∀ (before s : State) src p d, s.paneOf? src = some p → p.sketch.data? = some d →
    ((before.paneOf? src).getD {}).moves.settled < p.moves.settled →
      before.sketchAnswered s src (some d.values.size) = s.sketchFollow src := by
  intro before s src p d pane data advance
  simp only [State.sketchAnswered, pane, Option.getD_some, advance, ↓reduceIte, data,
    Option.any_some, beq_self_eq_true]

/-- Delivery updates the current view in either editor group. -/
theorem taken :
  let seen (s : State) :=
    (s.docs.size, s.allDocs.map fun d => (d.buf.lines, d.layout.endings, d.undo))
  ∀ (s : State) src p d point n serial (xs : Array UInt64) note,
    s.paneOf? src = some p → p.asking = some n → p.sketch.data? = some d →
    p.sketch.drag? = some point → d.version = p.version →
    p.moves.takes serial = true → xs.size = d.values.size →
      let u := (s.cadDraggedMsg src p.sid n p.version d.decl serial xs note).1
      ∃ q, u.paneOf? src = some q ∧ p.moves.settled < q.moves.settled ∧
        q.asking = none ∧ q.moves = p.moves.took serial ∧
        q.sketch.hold? = p.sketch.hold? ∧ q.sketch.drag? = some point ∧
        q.sketch.data? = some { d with values := ⟨xs.map Float.ofBits⟩, exact := false } ∧
        q.camera = p.camera ∧ seen u = seen s := by
  intro seen
  rw [show seen = view from rfl]
  intro s src p d point n serial xs note pane asking data dragging version takes size u
  have advance : p.moves.settled < serial := of_decide_eq_true (Bool.and_eq_true_iff.mp takes).1
  have dispatch : u.paneOf? src = some
      { p with asking := none, moves := p.moves.took serial
               sketch := { p.sketch with
                 data? := some { d with values := ⟨xs.map Float.ofBits⟩, exact := false }
                 moved := true, note } } := by
    simp [u, State.cadDraggedMsg, State.cadAnswer, pane_after, pane, asking, data,
      dragging, version, takes, size]
  exact ⟨_, dispatch, Nat.lt_of_lt_of_le advance (Nat.le_max_right _ _), rfl, rfl, rfl,
    dragging, rfl, rfl, view_cad _ _ _⟩

/-- The dispatch of a reply to an earlier drag cannot write the current move a second time. -/
theorem late :
  let seen (s : State) :=
    (s.docs.size, s.allDocs.map fun d => (d.buf.lines, d.layout.endings, d.undo))
  ∀ (s : State) src sid n v decl serial xs note,
    (∀ p, s.paneOf? src = some p → p.sketch.drag? = none ∨ p.moves.takes serial = false) →
      let t := (s.cadDraggedMsg src sid n v decl serial xs note).1
      seen (s.sketchAnswered t src (some xs.size)).1 = seen s := by
  intro seen
  rw [show seen = view from rfl]
  intro s src sid n v decl serial xs note old t
  have eq : ((t.paneOf? src).getD {}).moves.settled = ((s.paneOf? src).getD {}).moves.settled := by
    simp only [t, State.cadDraggedMsg, State.cadAnswer, pane_after]
    cases hp : s.paneOf? src with
    | none => rfl
    | some p =>
      simp only [Option.map_some, Option.getD_some]
      split
      · rfl
      · obtain ended | refused := old p hp
        · cases p.sketch.data? <;> simp [ended]
        · cases p.sketch.data? <;> cases p.sketch.drag? <;> simp [refused]
  rw [oldAnswer s t src _ (Nat.le_of_eq eq)]
  exact view_cad _ _ _
/-- An obsolete failure cannot settle the move for which the view still needs an answer. -/
theorem retry :
  let seen (s : State) :=
    (s.docs.size, s.allDocs.map fun d => (d.buf.lines, d.layout.endings, d.undo))
  ∀ (s : State) src p n v decl start serial point x y why, s.paneOf? src = some p →
    p.asking = some n → v ≠ p.version →
    let a := Cad.Ask.drag v decl start serial point x y
    let t := (s.cadFailedMsg src p.sid n a why false).1
    t.paneOf? src = some { p with asking := none } ∧
      s.sketchAnswered t src none = (t, #[]) ∧ seen t = seen s := by
  intro seen
  rw [show seen = view from rfl]
  intro s src p n v decl start serial point x y why pane asking stale a t
  have eq : t.paneOf? src = some { p with asking := none } := by
    simp [t, a, State.cadFailedMsg, State.cadAnswer, pane_after, pane, asking, stale]
  refine ⟨eq, oldAnswer s t src none ?_, view_cad _ _ _⟩
  simp [eq, pane]

/-- A candidate has the same lines after assigning its history. -/
private theorem candidate_lines (d : EditorDoc) (b : Cad.DragBase) :
    (d.dragResult b).buf.lines = d.buf.lines := by
  unfold EditorDoc.dragResult
  split
  · rename_i same
    have eq := congrArg Prod.fst (back_contents d b)
    exact eq.trans ((same_iff _ _).mp same)
  · rfl

/-- Current tabs with accepted ranges suffice for the entire gesture. -/
private theorem accepted (s : State) (src : System.FilePath) (h : Cad.DragText)
    (g : Cad.Gesture) (current : Current s src h) (ready : Writable s src h g) :
    ∃ u c, s.dragTabs src h (some g) = .ok (u, c) := by
  apply all_tabs s src h _ current
  intro d hd holds b hb
  obtain ⟨⟨v, c⟩, hv⟩ := Option.isSome_iff_exists.mp (ready d hd holds b hb)
  simp only [State.dragTab, holds, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hb]
  cases e : ({ s with docs := #[{ d.dragBack b with undo := {} }], active := 0 }).tryGesture g
  · rw [e] at hv
    contradiction
  · exact ⟨_, rfl⟩

/-- New values use the validated gesture. Neither assigning history nor release drops
a successful edit. -/
theorem arrives :
  let currentTabs (s : State) (src : System.FilePath) (h : Cad.DragText) : Prop :=
    s.tabsOf src = h.tabs ∧ (h.bases.toList.map Cad.DragBase.key).Nodup ∧
      ∀ d ∈ s.allDocs, State.holds src d = true →
      (h.bases.find? (·.key == (d.uid, d.incarnation))).isSome
  let acceptedRanges (s : State) (src : System.FilePath) (h : Cad.DragText)
      (g : Cad.Gesture) : Prop :=
    ∀ d ∈ s.allDocs, State.holds src d = true →
      ∀ b, h.bases.find? (·.key == (d.uid, d.incarnation)) = some b →
        let base := d.dragBack b
        let one := { s with docs := #[{ base with undo := {} }], active := 0 }
        (one.tryGesture g).toOption.isSome
  let seen (s : State) :=
    (s.docs.size, s.allDocs.map fun d => (d.buf.lines, d.layout.endings, d.undo))
  ∀ (before s : State) src p h point d g, s.paneOf? src = some p →
    ((before.paneOf? src).getD {}).moves.settled < p.moves.settled →
    p.sketch.hold? = some h → p.sketch.drag? = some point → p.sketch.data? = some d →
    (d.decl != h.data.decl || d.values.size != h.data.values.size) = false →
    (d.values.data == h.data.values.data) = false →
    h.data.moved h.lines point d.values (Cad.digitsFor (2 * p.camera.half / 400)) = .ok g →
    currentTabs s src h.toDragText → acceptedRanges s src h.toDragText g →
    ∀ (i : Nat) tab, s.allDocs[i]? = some tab → State.holds src tab = true →
      let t := (before.sketchAnswered s src (some d.values.size)).1
      ∃ u c, s.dragTabs src h.toDragText (some g) = .ok (u, c) ∧
        seen t = seen u ∧ seen (t.sketchLetGo src).1 = seen u ∧
        ∃ b, h.bases.find? (·.key == (tab.uid, tab.incarnation)) = some b ∧
            let base := tab.dragBack b
            let one := { s with docs := #[{ base with undo := {} }], active := 0 }
            ∃ v cs, one.tryGesture g = .ok (v, cs) ∧
              (u.allDocs[i]?).map (·.buf.lines) = some v.buf.lines := by
  intro currentTabs acceptedRanges seen
  rw [show currentTabs = Current from rfl]
  rw [show acceptedRanges = Writable from rfl]
  rw [show seen = view from rfl]
  intro before s src p h point d g pane advance held dragging data valid changed moved now ready
  intro i tab hi holds t
  obtain ⟨u, c, applied⟩ := accepted s src h.toDragText g now ready
  have eq : view t = view u := by
    unfold t
    rw [routed before s src p d pane data advance]
    simp only [State.sketchFollow, pane, held, dragging, data, valid, changed, moved,
      Bool.false_eq_true, ↓reduceIte]
    simp only [Except.map, Bind.bind, Except.bind, applied]
    split
    · exact view_pair _ _ _ _
    · exact view_cad _ _ _
  refine ⟨u, c, applied, eq, (release _ _).trans eq, ?_⟩
  have mem := Array.mem_of_getElem? hi
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (now.2.2 tab mem holds)
  refine ⟨b, hb, ?_⟩
  intro base one
  have can : (one.tryGesture g).toOption.isSome := ready tab mem holds b hb
  cases wrote : one.tryGesture g with
  | error why => rw [wrote] at can; contradiction
  | ok a =>
    obtain ⟨v, cs⟩ := a
    refine ⟨v, cs, rfl, ?_⟩
    obtain ⟨e, he, run, _⟩ := (bothGroups s src h.toDragText (some g) u c applied).2.2 i tab hi
    simp only [State.dragTab, holds, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hb] at run
    change (match one.tryGesture g with
      | .error why => .error why
      | .ok (z, _) => .ok (z.cur.dragResult b)) = (Except.ok e : Except String _) at run
    rw [wrote] at run
    cases run
    rw [he, Option.map_some, candidate_lines]
    rfl

/-- Returning to the numbers of the press takes the cancellation path, preserving the
original spelling of the coordinates. -/
theorem returned :
  let seen (s : State) :=
    (s.docs.size, s.allDocs.map fun d => (d.buf.lines, d.layout.endings, d.undo))
  ∀ (s : State) src p h point d, s.paneOf? src = some p → p.sketch.hold? = some h →
    p.sketch.drag? = some point → p.sketch.data? = some d →
    (d.decl != h.data.decl || d.values.size != h.data.values.size) = false →
    (d.values.data == h.data.values.data) = true →
      let t := (s.sketchFollow src).1
      match s.dragTabs src h.toDragText none with
      | .ok (u, _) => seen t = seen u
      | .error _ => seen t = seen s := by
  intro seen
  rw [show seen = view from rfl]
  intro s src p h point d hp hh hm hd compatible same
  simp only [State.sketchFollow, hp, hh, hm, hd, compatible, Bool.false_eq_true, ↓reduceIte, same]
  simp only [Bind.bind, Except.bind]
  cases s.dragTabs src h.toDragText none with
  | error _ => exact view_pair _ _ _ _
  | ok a =>
    cases a
    dsimp only
    split
    · exact view_pair _ _ _ _
    · exact view_cad _ _ _

/-- Every answer goes through the same check against the press in both groups. -/
theorem follow :
  let seen (s : State) :=
    (s.docs.size, s.allDocs.map fun d => (d.buf.lines, d.layout.endings, d.undo))
  ∀ (s : State) src h, (s.paneOf? src).bind (·.sketch.hold?) = some h →
    let t := (s.sketchFollow src).1
    seen t = seen s ∨ ∃ g u c,
        s.dragTabs src h.toDragText g = .ok (u, c) ∧ seen t = seen u := by
  intro seen
  rw [show seen = view from rfl]
  intro s src h hold
  cases hp : s.paneOf? src with
  | none => simp [hp] at hold
  | some p =>
    simp only [hp, Option.bind_some] at hold
    simp only [State.sketchFollow, hp, hold]
    cases p.sketch.drag? with
    | none => exact .inl rfl
    | some point =>
      cases p.sketch.data? with
      | none => exact .inl rfl
      | some d =>
        dsimp only
        split
        · exact .inl (view_pair _ _ _ _)
        · generalize (if d.values.data == h.data.values.data then
              (.ok none : Except String (Option Cad.Gesture))
            else (h.data.moved h.lines point d.values
              (Cad.digitsFor (2 * p.camera.half / 400))).map some) = edit
          cases edit with
          | error _ => exact .inl (view_pair _ _ _ _)
          | ok g =>
            simp only [Bind.bind, Except.bind]
            cases ok : s.dragTabs src h.toDragText g with
            | error _ => exact .inl (view_pair _ _ _ _)
            | ok a =>
              obtain ⟨t, c⟩ := a
              refine .inr ⟨g, t, c, ok, ?_⟩
              dsimp only
              split
              · exact view_pair _ _ _ _
              · exact view_cad _ _ _

/-- The original comment and every undo and redo step survive an exact return and release. -/
theorem return_release :
  let currentTabs (s : State) (src : System.FilePath) (h : Cad.DragText) : Prop :=
    s.tabsOf src = h.tabs ∧ (h.bases.toList.map Cad.DragBase.key).Nodup ∧
      ∀ d ∈ s.allDocs, State.holds src d = true →
      (h.bases.find? (·.key == (d.uid, d.incarnation))).isSome
  let seen (s : State) :=
    (s.docs.size, s.allDocs.map fun d => (d.buf.lines, d.layout.endings, d.undo))
  ∀ (s : State) src p h point d (i : Nat) tab (start : EditorDoc),
    s.paneOf? src = some p → p.sketch.hold? = some h → p.sketch.drag? = some point →
    p.sketch.data? = some d →
    (d.decl != h.data.decl || d.values.size != h.data.values.size) = false →
    (d.values.data == h.data.values.data) = true →
    s.allDocs[i]? = some tab → State.holds src tab = true →
    h.bases.find? (·.key == (tab.uid, tab.incarnation)) = some start.dragBase →
    currentTabs s src h.toDragText →
      let t := (s.sketchFollow src).1
      (seen (t.sketchLetGo src).1).2[i]? =
        some (start.buf.lines, start.layout.endings, start.undo.breakGroup) := by
  intro currentTabs seen
  rw [show currentTabs = Current from rfl]
  rw [show seen = view from rfl]
  intro s src p h point d i tab start hp hh hm hd valid same hi holds base current
  obtain ⟨u, c, run⟩ := (available s src).2 h.toDragText current
  have eq := returned s src p h point d hp hh hm hd valid same
  rw [run] at eq
  obtain ⟨e, he, applied, _⟩ := (bothGroups s src h.toDragText none u c run).2.2 i tab hi
  obtain ⟨v, applied', rest⟩ := restore s src h.toDragText tab start.dragBase holds base
  rw [applied] at applied'
  cases applied'
  change contents e = original start.dragBase at rest
  let t := (s.sketchFollow src).1
  have same' : view (t.sketchLetGo src).1 = view u := (release t src).trans eq
  change (view (t.sketchLetGo src).1).2[i]? = _
  rw [same']
  change (u.allDocs.map contents)[i]? = some (original start.dragBase)
  rw [Array.getElem?_map, he, Option.map_some, rest]

/-- Intervening edits are safe across all three ways a drag can end. -/
theorem stale :
  let seen (s : State) :=
    (s.docs.size, s.allDocs.map fun d => (d.buf.lines, d.layout.endings, d.undo))
  ∀ (s : State) src h, (s.paneOf? src).bind (·.sketch.hold?) = some h →
    s.tabsOf src ≠ h.tabs →
      seen (s.sketchFollow src).1 = seen s ∧ seen (s.sketchDragBack src).1 = seen s ∧
        seen (s.sketchLetGo src).1 = seen s := by
  intro seen
  rw [show seen = view from rfl]
  intro s src h hh changed
  refine ⟨?_, ?_, release s src⟩
  · rcases follow s src h hh with same | ⟨g, t, c, run, _⟩
    · exact same
    · rw [interveningEdit s src h.toDragText g changed] at run
      contradiction
  · have back := escape s src h hh
    rw [interveningEdit s src h.toDragText none changed] at back
    exact back

/-- The sketch owns the left button and there is no lingering toolbar highlight. The first
move must clear the click threshold and start on an unfixed point. Later moves can be smaller.
Both mouse handlers take the projected position and advance the same running count. -/
theorem motion :
  ∀ (s : State) (a : Cad.At) (m : Ideil.Term.Mouse) p d r h e place,
    s.paneOf? a.src = some p → s.cur.cad = p → p.picksSketch = true →
    p.owner = some .sketch → p.sketch.barAt = none → p.sketch.data? = some d →
    p.sketch.hold? = some h → h.released = false → m.kind = .drag → m.button = .left →
    RunCad.picturePt? (layout s) p = some r →
    let far := ((a.x - h.from_.1) ^ 2 + (a.y - h.from_.2) ^ 2).sqrt
    (p.sketch.drag?.isNone && far < RunSketch.dragSlop) = false →
    Cad.onPlane? d.frame p.camera a.u a.v = some place →
    h.data.entities[h.point]? = some e → (e.state == .fixed && p.sketch.drag?.isNone) = false →
      let q := { p with
        moves := p.moves.next
        sketch := { p.sketch with drag? := some h.point, dragAt := place } }
      ∃ t, s.sketchMouse a m = some (t, #[.redraw]) ∧
        (∀ run, s.sketchLayer run a m = some (t, #[.redraw])) ∧ t.paneOf? a.src = some q := by
  intro s a m p d r h e place pane active sketch owner bar data hold held kind left pic far
    distance projection point movable q
  let advance (p : Cad.Pane) := { p with
    moves := p.moves.next
    sketch := { p.sketch with drag? := some h.point, dragAt := place } }
  let t := s.modifyCad a.src advance
  have geom : RunCad.geom? (layout s) p = some (p.geom r.x r.y r.w r.h) := by
    rw [RunCad.geom?, pic]
    rfl
  have mouse : s.sketchMouse a m = some (t, #[.redraw]) := by
    have moving : (Ideil.Term.MouseKind.drag == .press) = false := rfl
    simp only [State.sketchMouse, kind, moving, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
    conv => lhs; whnf
    have pushed : (Ideil.Term.MouseButton.left == .none) = false := rfl
    have main : (Ideil.Term.MouseButton.left != .left) = false := rfl
    unfold far at distance
    simp [active, data, geom, pic, kind, left, pushed, main, owner, hold, held, distance,
      projection, point, movable]
    apply false_branch
    · simp [active, sketch]
    · intro
      rfl
  refine ⟨t, mouse, ?_, ?_⟩
  · intro run
    rw [← mouse]
    simp [State.sketchLayer, active, sketch, hold, kind, bar, guard]
    rfl
  · exact (pane_after s a.src advance).trans (by rw [pane]; rfl)

/-- In the same press, neither a move nor the end of a wait changes its name or
makes an earlier answer eligible again. -/
private theorem since_press (es : List (Option Nat)) (c : Cad.MoveCount) :
    let last := es.foldl (fun c e => e.elim c.next c.took) c
    last.before = c.before ∧ c.settled ≤ last.settled := by
  induction es generalizing c with
  | nil => exact ⟨rfl, Nat.le_refl _⟩
  | cons e es ih =>
    cases e with
    | none => exact ih c.next
    | some j =>
      obtain ⟨name, lower⟩ := ih (c.took j)
      exact ⟨name, Nat.le_trans (Nat.le_max_left _ _) lower⟩

/-- After any earlier moves and answers of the press, the next move keeps the name
of that press. Only an export for this session takes priority. The view still accepts
the new serial and rejects every serial from before the press. -/
theorem next_move :
  ∀ (p : Cad.Pane) (start : Cad.MoveCount) (es : List (Option Nat)) h d place,
    p.moves = es.foldl (fun c e => e.elim c.next c.took) start.begin →
    p.moves.settled ≤ p.moves.given → p.sketch.hold? = some h → p.sketch.data? = some d →
    p.restricted = none → p.version ≠ 0 → p.writing? = none → d.version = p.version →
      let q := { p with
        moves := p.moves.next
        sketch := { p.sketch with drag? := some h.point, dragAt := place } }
      let ask := Cad.Ask.drag p.version d.decl start.given (p.moves.given + 1) h.point
        place.1.toBits place.2.toBits
      let ticket := p.printing.filter (·.of.sid == p.sid)
      p.failure? ask = none →
        q.next? = some ((ticket.map Cad.Exporting.ask).getD ask) ∧
          q.moves.waits = true ∧ q.moves.takes (p.moves.given + 1) = true ∧
          start.given < p.moves.given + 1 ∧ ∀ k ≤ start.given, q.moves.takes k = false := by
  intro p start es h d place path settled _ data trusted version writing current q ask ticket clear
  have facts := since_press es start.begin
  dsimp only at facts
  rw [← path] at facts
  have name : q.moves.before = start.given := facts.1
  have lower : start.given ≤ p.moves.settled := facts.2
  have waits : q.moves.waits = true := decide_eq_true (Nat.lt_succ_of_le settled)
  have ready := requested q h.point d trusted version writing rfl data waits current
  dsimp only at ready
  rw [name] at ready
  obtain ⟨chosen, taken⟩ := ready clear
  refine ⟨chosen, waits, taken, Nat.lt_succ_of_le (Nat.le_trans lower settled), ?_⟩
  intro k old
  have closed : ¬ q.moves.settled < k := Nat.not_lt_of_le (Nat.le_trans old lower)
  simp [Cad.MoveCount.takes, closed]

/-- Either message can end a wait, including a reply with the wrong number of values.
Only a serial already issued and still outstanding can change the count. -/
theorem wait_ends :
  ∀ (s : State) src p sid n v decl j, s.paneOf? src = some p →
    let allowed (t : State) :=
      let c := ((t.paneOf? src).getD {}).moves
      c = p.moves ∨ p.moves.takes j = true ∧ p.moves.settled < j ∧ j ≤ p.moves.given ∧
        c = p.moves.took j
    (∀ xs note, allowed (s.cadDraggedMsg src sid n v decl j xs note).1) ∧
    ∀ start point x y why restricted,
      let ask := Cad.Ask.drag v decl start j point x y
      allowed (s.cadFailedMsg src sid n ask why restricted).1 := by
  intro s src p sid n v decl j pane allowed
  have bounds (ok : p.moves.takes j = true) : p.moves.settled < j ∧ j ≤ p.moves.given := by
    simpa [Cad.MoveCount.takes] using ok
  constructor
  · intro xs note
    simp only [allowed, State.cadDraggedMsg, State.cadAnswer, pane_after, pane,
      Option.map_some, Option.getD_some]
    split
    · exact .inl rfl
    cases p.sketch.data? <;> cases p.sketch.drag? <;> try exact .inl rfl
    by_cases ok : p.moves.takes j = true
    · obtain ⟨later, issued⟩ := bounds ok
      repeat' first | exact .inl rfl | exact .inr ⟨ok, later, issued, rfl⟩ | split
    · left
      simp [Bool.eq_false_iff.mpr ok]
  · intro start point x y why restricted ask
    simp only [allowed, ask, State.cadFailedMsg, State.cadAnswer, pane_after, pane,
      Option.map_some, Option.getD_some]
    split
    · exact .inl rfl
    cases restricted with
    | true => exact .inl rfl
    | false =>
      by_cases ok : p.moves.takes j = true
      · obtain ⟨later, issued⟩ := bounds ok
        repeat' first | exact .inl rfl | exact .inr ⟨ok, later, issued, rfl⟩ | split
      · left
        simp [Bool.eq_false_iff.mpr ok]

/-- In a group, modifying the selected CAD tab cannot change a source position. -/
private theorem cad_positions (ds : Array EditorDoc) (src : System.FilePath) (i : Nat)
    (f : Cad.Pane → Cad.Pane) (found : ds.findIdx? (·.kind == .cad src) = some i) :
    (ds.modify i fun d => { d with cad := f d.cad }).map (Option.guard (State.holds src)) =
      ds.map (Option.guard (State.holds src)) := by
  obtain ⟨hi, isCad, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
  have other : State.holds src ds[i] = false := by
    unfold State.holds
    cases eq : ds[i].kind <;> rw [eq] at isCad <;> first | rfl | contradiction
  apply Array.ext
  · simp
  · intro j _ _
    simp only [Array.getElem_map, Array.getElem_modify]
    split
    · subst j
      have also : State.holds src { ds[i] with cad := f ds[i].cad } = false := other
      simp only [Option.guard, other, also, Bool.false_eq_true, ↓reduceIte]
    · rfl

/-- Updating a view in either group preserves every source tab in place, including its
identity, incarnation, generation and both history stacks. -/
theorem keeps_tabs :
  ∀ (s : State) src (f : Cad.Pane → Cad.Pane),
    let u := s.modifyCad src f
    u.tabsOf src = s.tabsOf src ∧
    u.allDocs.filter (State.holds src) = s.allDocs.filter (State.holds src) ∧
    ∀ (i : Nat) tab, s.allDocs[i]? = some tab → State.holds src tab = true →
      u.allDocs[i]? = some tab := by
  intro s src f u
  have eq : u.allDocs.map (Option.guard (State.holds src)) =
      s.allDocs.map (Option.guard (State.holds src)) := by
    unfold u State.modifyCad
    split
    · rename_i i hi
      simp only [State.allDocs, Array.map_append, cad_positions s.docs src i f hi]
    · split
      · rename_i g hg
        split
        · rename_i i hi
          simp only [State.allDocs, hg, Option.map_some, Option.getD_some, Array.map_append,
            cad_positions g.docs src i f hi]
        · rfl
      · rfl
  have same : u.allDocs.filter (State.holds src) = s.allDocs.filter (State.holds src) := by
    have projected := congrArg (fun a => a.filterMap id) eq
    simpa only [Array.filterMap_map, Function.id_comp, Array.filterMap_eq_filter rfl]
      using projected
  refine ⟨?_, same, ?_⟩
  · unfold State.tabsOf
    rw [same]
  intro i tab hi held
  have atIndex := congrArg (fun a => a[i]?) eq
  have visible : Option.guard (State.holds src) tab = some tab := by simp [Option.guard, held]
  simp only [Array.getElem?_map, hi, Option.map_some, visible] at atIndex
  cases hu : u.allDocs[i]? with
  | none => rw [hu] at atIndex; contradiction
  | some d =>
    rw [hu, Option.map_some] at atIndex
    replace atIndex := Option.some.inj atIndex
    unfold Option.guard at atIndex
    split at atIndex
    · exact atIndex
    · contradiction

/-- Agreement on the two editor groups gives the lines observed at any tab index. -/
private theorem lines_at {s t : State} (i : Nat) (same : view s = view t) :
    (s.allDocs[i]?).map (·.buf.lines) = (t.allDocs[i]?).map (·.buf.lines) := by
  have eq := congrArg (fun v => (v.2[i]?).map Prod.fst) same
  simpa only [view, Array.getElem?_map, Option.map_map, Function.comp_def, contents] using eq

/-- A matching reply with new values reaches every original source tab at its original
index. The generation and range checks use the hold from before dispatch. Even after
release each tab has the lines the isolated range writer computed for that tab. -/
theorem delivered :
  ∀ (s : State) src p d h point n serial (xs : Array UInt64) note g,
    s.paneOf? src = some p → p.asking = some n → p.sketch.data? = some d →
    p.sketch.hold? = some h → p.sketch.drag? = some point → d.version = p.version →
    p.moves.takes serial = true → xs.size = d.values.size →
    d.decl = h.data.decl → d.values.size = h.data.values.size →
    let values : FloatArray := ⟨xs.map Float.ofBits⟩
    (values.data == h.data.values.data) = false →
    h.data.moved h.lines point values (Cad.digitsFor (2 * p.camera.half / 400)) = .ok g →
    s.tabsOf src = h.tabs → (h.bases.toList.map Cad.DragBase.key).Nodup →
    (∀ tab ∈ s.allDocs, State.holds src tab = true →
      (h.bases.find? (·.key == (tab.uid, tab.incarnation))).isSome) →
    let u := (s.cadDraggedMsg src p.sid n p.version d.decl serial xs note).1
    let isolated (tab : EditorDoc) (b : Cad.DragBase) :=
      { u with docs := #[{ tab.dragBack b with undo := {} }], active := 0 }
    (∀ tab ∈ s.allDocs, State.holds src tab = true →
      ∀ b, h.bases.find? (·.key == (tab.uid, tab.incarnation)) = some b →
        ((isolated tab b).tryGesture g).toOption.isSome) →
    ∀ (i : Nat) tab, s.allDocs[i]? = some tab → State.holds src tab = true →
      let t := (s.sketchAnswered u src (some xs.size)).1
      ∃ b, h.bases.find? (·.key == (tab.uid, tab.incarnation)) = some b ∧
        ∃ v cs, (isolated tab b).tryGesture g = .ok (v, cs) ∧
          (t.allDocs[i]?).map (·.buf.lines) = some v.buf.lines ∧
          ((t.sketchLetGo src).1.allDocs[i]?).map (·.buf.lines) = some v.buf.lines := by
  intro s src p d h point n serial xs note g pane asking data held dragging version takes size
    decl count values changed moved tabs unique base u isolated ready i tab hi holds t
  obtain ⟨q, after, advance, _, _, hold, drag, read, camera, _⟩ :=
    taken s src p d point n serial xs note pane asking data dragging version takes size
  have kept :
      u.tabsOf src = s.tabsOf src ∧
      u.allDocs.filter (State.holds src) = s.allDocs.filter (State.holds src) ∧
      ∀ (j : Nat) a, s.allDocs[j]? = some a → State.holds src a = true →
        u.allDocs[j]? = some a := by
    unfold u State.cadDraggedMsg State.cadAnswer
    exact keeps_tabs s src _
  obtain ⟨generation, sources, index⟩ := kept
  have was : ∀ a ∈ u.allDocs, State.holds src a = true → a ∈ s.allDocs := by
    intro a mem srcTab
    have m := Array.mem_filter.mpr ⟨mem, srcTab⟩
    rw [sources] at m
    exact (Array.mem_filter.mp m).1
  have current : Current u src h.toDragText :=
    ⟨generation.trans tabs, unique, fun a mem ha => base a (was a mem ha) ha⟩
  have write : Writable u src h.toDragText g :=
    fun a mem ha => ready a (was a mem ha) ha
  let answer := { d with values, exact := false }
  have length : answer.values.size = xs.size := by
    change (xs.map Float.ofBits).size = xs.size
    exact Array.size_map
  have valid :
      (answer.decl != h.data.decl || answer.values.size != h.data.values.size) = false := by
    rw [length, size, count, show answer.decl = h.data.decl from decl]
    simp
  have step : ((s.paneOf? src).getD {}).moves.settled < q.moves.settled := by
    rw [pane]
    exact advance
  rw [← camera] at moved
  obtain ⟨z, _, _, result, released, b, hb, v, cs, wrote, lines⟩ :=
    arrives s u src q h point answer g after step (hold.trans held) drag read valid changed
      moved current write i tab (index i tab hi holds) holds
  rw [length] at result released
  exact ⟨b, hb, v, cs, wrote, (lines_at i result).trans lines,
    (lines_at i released).trans lines⟩

/-- At a free slot, the selected move and the shell's request number agree with delivery
in either group. If the matching values arrive without an intervening state change, the
request is settled and the ordinary edit handler takes over. -/
theorem scheduled :
  let seen (s : State) :=
    (s.docs.size, s.allDocs.map fun d => (d.buf.lines, d.layout.endings, d.undo))
  ∀ (s : State) src (p : Cad.Pane) point d (asks : Nat),
    s.paneOf? src = some p → p.asking = none → p.restricted = none → p.version ≠ 0 →
    p.writing? = none → p.printing = none → p.sketch.drag? = some point →
    p.sketch.data? = some d → p.moves.waits = true → d.version = p.version →
    let a := Cad.Ask.drag p.version d.decl p.moves.before p.moves.given point
      p.sketch.dragAt.1.toBits p.sketch.dragAt.2.toBits
    let n := asks + 1
    let sent := s.modifyCad src (·.asked n a s.nowMs)
    p.failure? a = none →
    p.next? = some a ∧
    sent.paneOf? src = some { p with asking := some n, askedAt := s.nowMs } ∧
    sent.tabsOf src = s.tabsOf src ∧
    seen sent = seen s ∧
    ∀ (xs : Array UInt64) note, xs.size = d.values.size →
      let u := (sent.cadDraggedMsg src p.sid n p.version d.decl p.moves.given xs note).1
      (∃ q, u.paneOf? src = some q ∧ q.asking = none ∧ q.moves.waits = false ∧
        q.sketch.hold? = p.sketch.hold? ∧ q.sketch.drag? = some point ∧
        q.sketch.data? = some { d with values := ⟨xs.map Float.ofBits⟩, exact := false }) ∧
      seen u = seen s ∧ sent.sketchAnswered u src (some xs.size) = u.sketchFollow src := by
  intro seen
  rw [show seen = view from rfl]
  intro s src p point d asks pane _ trusted version writing printing drag data waiting same a n
    sent clear
  obtain ⟨chosen, takes⟩ := requested p point d trusted version writing drag data waiting same clear
  have next : p.next? = some a := by
    simpa only [printing, Option.filter_none, Option.map_none, Option.getD_none] using chosen
  let q := { p with asking := some n, askedAt := s.nowMs }
  have stamp : sent.paneOf? src = some q := by
    simp only [sent, pane_after, pane, Option.map_some, Cad.Pane.asked, q, printing,
      Option.map_none]
  have kept : view sent = view s := view_cad _ _ _
  have tabs : sent.tabsOf src = s.tabsOf src :=
    (keeps_tabs s src (·.asked n a s.nowMs)).1
  refine ⟨next, stamp, tabs, kept, ?_⟩
  intro xs note size u
  obtain ⟨r, got, advance, free, settled, hold, active, read, _, stable⟩ :=
    taken sent src q d point n p.moves.given xs note stamp rfl data drag same takes size
  have finished : r.moves.waits = false := by
    rw [settled]
    exact decide_eq_false (Nat.not_lt.mpr (Nat.le_max_right _ _))
  refine ⟨⟨r, got, free, finished, hold, active, read⟩, stable.trans kept, ?_⟩
  let answer := { d with values := ⟨xs.map Float.ofBits⟩, exact := false }
  have count : answer.values.size = xs.size := by
    change (xs.map Float.ofBits).size = xs.size
    exact Array.size_map
  rw [← count]
  apply routed sent u src r answer got read
  rw [stamp]
  exact advance

/-- For the last pending move, a refusal in a trusted folder and a reply of the wrong
length both end the wait without replacing the numbers. Handling either makes no edit. -/
theorem wait_settled :
  let seen (s : State) :=
    (s.docs.size, s.allDocs.map fun d => (d.buf.lines, d.layout.endings, d.undo))
  ∀ (s : State) src p n point d, s.paneOf? src = some p → p.asking = some n →
    p.sketch.drag? = some point → p.sketch.data? = some d → d.version = p.version →
    p.moves.waits = true →
    let ask := Cad.Ask.drag p.version d.decl p.moves.before p.moves.given point
      p.sketch.dragAt.1.toBits p.sketch.dragAt.2.toBits
    let closed (t : State) (size? : Option Nat) :=
      (∃ q, t.paneOf? src = some q ∧ q.asking = none ∧
        q.moves = p.moves.took p.moves.given ∧
        q.moves.settled = p.moves.given ∧ q.moves.waits = false ∧ q.sketch.data? = some d) ∧
        seen (s.sketchAnswered t src size?).1 = seen s
    (∀ why, closed (s.cadFailedMsg src p.sid n ask why false).1 none) ∧
    ∀ (xs : Array UInt64) note, xs.size ≠ d.values.size →
      closed (s.cadDraggedMsg src p.sid n p.version d.decl p.moves.given xs note).1
        (some xs.size) := by
  intro seen
  rw [show seen = view from rfl]
  intro s src p n point d pane asking drag data version waiting ask closed
  have lt : p.moves.settled < p.moves.given := of_decide_eq_true waiting
  have takes : p.moves.takes p.moves.given = true := by simp [Cad.MoveCount.takes, lt]
  have finish (t : State) (size? : Option Nat) (q : Cad.Pane) (hit : t.paneOf? src = some q)
      (free : q.asking = none) (path : q.moves = p.moves.took p.moves.given)
      (same : q.sketch.data? = some d) (invalid : size?.any (d.values.size == ·) = false)
      (kept : view t = view s) : closed t size? := by
    have settled : q.moves.settled = p.moves.given := by
      rw [path]
      exact Nat.max_eq_right (Nat.le_of_lt lt)
    have done : q.moves.waits = false := by
      have given : q.moves.given = p.moves.given := by
        rw [path]
        rfl
      simp [Cad.MoveCount.waits, settled, given]
    refine ⟨⟨q, hit, free, path, settled, done, same⟩, ?_⟩
    refine (noValues s t src size? ?_).trans kept
    simp only [hit, Option.getD_some, same, Option.any_some]
    exact invalid
  constructor
  · intro why
    let t := (s.cadFailedMsg src p.sid n ask why false).1
    let q := { p with asking := none, moves := p.moves.took p.moves.given
                      sketch := { p.sketch with note := RunCad.shownWords why } }
    have hit : t.paneOf? src = some q := by
      simp [t, q, ask, State.cadFailedMsg, State.cadAnswer, pane_after, pane, asking, drag, takes]
    exact finish t none q hit rfl rfl data rfl (view_cad _ _ _)
  · intro xs note size
    let t := (s.cadDraggedMsg src p.sid n p.version d.decl p.moves.given xs note).1
    let q := { p with asking := none, moves := p.moves.took p.moves.given }
    have hit : t.paneOf? src = some q := by
      simp [t, q, State.cadDraggedMsg, State.cadAnswer, pane_after, pane, asking, data, drag,
        version, takes, size]
    exact finish t (some xs.size) q hit rfl rfl data (by simp [Ne.symm size]) (view_cad _ _ _)

/-- Dispatching a drag preserves the export queue, including its request number. -/
theorem asked_drag :
  ∀ (p : Cad.Pane) k now v decl start j point x y,
    let a := Cad.Ask.drag v decl start j point x y
    (p.asked k a now).printing = p.printing := by
  intro p k now v decl start j point x y a
  cases queued : p.printing with
  | none => simp [Cad.Pane.asked, queued]
  | some e =>
    have separate : Cad.Pane.sameExport e.ask a = false := by
      unfold a
      cases e.ask <;> rfl
    simp [Cad.Pane.asked, queued, separate]

/-- An ordinary drag refusal frees the matching slot and keeps any queued export,
even when the drag used an older version. -/
theorem queue_preserved :
  ∀ (s : State) src p n v decl start j point x y why e,
    s.paneOf? src = some p → p.asking = some n → p.printing = some e →
    let a := Cad.Ask.drag v decl start j point x y
    let t := (s.cadFailedMsg src p.sid n a why false).1
    ∃ q, t.paneOf? src = some q ∧ q.asking = none ∧ q.printing = some e := by
  intro s src p n v decl start j point x y why e pane asking queued a t
  unfold t State.cadFailedMsg State.cadAnswer
  simp only [pane_after, pane, Option.map_some]
  refine ⟨_, rfl, ?_⟩
  simp [a, asking]
  split <;> exact ⟨rfl, queued⟩

/-- Case checks use the editor, a real text range, and the saved-tab protocol. -/
private def src : System.FilePath := "/work/Sketch.lean"

private def before : State :=
  let d := ({ uid := 7, doc := { path := src } } : EditorDoc).readText "place p 1 3\r\n"
  let s : State := { docs := #[d] }
  let s := (s.editRanges #[⟨⟨0, 11⟩, ⟨0, 11⟩, " -- keep"⟩] none).1
  let s := (s.editRanges #[⟨⟨0, 19⟩, ⟨0, 19⟩, " too"⟩] none).1
  s.doUndo.1

private def hold := before.dragText src

private def atX (s : State) (x : String) : Option State :=
  let h := { hold with tabs := s.tabsOf src }
  (s.dragTabs src h (some #[⟨⟨0, 8⟩, ⟨0, 9⟩, x⟩])).toOption.map (·.1)

#guard before.doc.dirty && before.undo.past.length == 1 && before.undo.future.length == 1

#guard (atX before "2").any fun t =>
  t.buf.lines == #["place p 2 3 -- keep"] && t.undo.past.length == 2 &&
    t.doUndo.1.buf.lines == before.buf.lines && t.doUndo.1.doRedo.1.buf.lines == t.buf.lines

#guard (atX before "2").any fun t =>
  t.cur.savedTab.any fun file =>
    match file.freeze with
    | .error _ => false
    | .ok r =>
      let started := file.step (.start r)
      let saved := started.step (.finish r.key r.serial true)
      started.pending.isSome && !saved.byteDirty &&
        saved.file.saved.baseline.text == "place p 2 3 -- keep\r\n"

#guard ((atX before "2").bind (atX · "1")).any fun t =>
  t.buf.lines == before.buf.lines && t.doUndo.1.buf.lines == #["place p 1 3"] &&
    t.doRedo.1.buf.lines == #["place p 1 3 -- keep too"]

#guard (atX before "2").any fun t =>
  let h := t.dragText src
  let moved := t.dragTabs src h (some #[⟨⟨0, 8⟩, ⟨0, 9⟩, "4"⟩])
  moved.toOption.any fun (u, _) =>
    u.doUndo.1.buf.lines == t.buf.lines && u.doUndo.1.doUndo.1.buf.lines == before.buf.lines

#guard (atX before "2").any fun t =>
  let h := { hold with tabs := t.tabsOf src }
  let edited := (t.editRanges #[⟨⟨0, 19⟩, ⟨0, 19⟩, " newly typed"⟩] none).1
  (edited.dragTabs src h none).toOption.isNone &&
    (edited.dragTabs src h (some #[])).toOption.isNone

#guard
  let d := before.cur.withUid 0
  let s := { before with docs := #[d] }
  (s.dragTabs src (s.dragText src) (some #[⟨⟨0, 8⟩, ⟨0, 9⟩, "2"⟩])).toOption.any
    fun (t, _) =>
      t.buf.lines == #["place p 2 3 -- keep"]

#guard
  let d := before.cur.withUid 0
  let s := { before with docs := #[d, { d with undo := {} }] }
  (s.dragTabs src (s.dragText src) none).toOption.isNone &&
    (s.dragTabs src (s.dragText src) (some #[])).toOption.isNone

#guard
  let source := "sketch do\r\n  let p ← point \"P\"\r\n  -- keep\n"
  let changed := "sketch do\r\n  let p ← point \"P\"\r\n  place p 2 3\r\n  -- keep\n"
  let d := ({ uid := 7, doc := { path := src } } : EditorDoc).readText source
  let s : State := { docs := #[d] }
  let g : Cad.Gesture := #[⟨⟨2, 0⟩, ⟨2, 0⟩, "  place p 2 3\n"⟩]
  (s.dragTabs src (s.dragText src) (some g)).toOption.any fun (t, _) =>
    let u := t.doUndo.1
    let v := u.doRedo.1
    t.cur.layout.payload.toOption == some changed && t.doc.dirty &&
      u.cur.layout.payload.toOption == some source && !u.doc.dirty &&
      v.cur.layout.payload.toOption == some changed && v.doc.dirty

/-- A worker's numbers for the one point, with the actual columns of the place above. -/
private def pointData (x : Float) : Cad.SketchData :=
  { version := 1, decl := `sk, entities := #[{ name := "p" }], values := ⟨#[x, 3]⟩
    insert? := some (0, 0, 0)
    places := #[{ point := 0, x? := some ((0, 8), (0, 9)), y? := some ((0, 10), (0, 11)) }] }

/-- The same source is open in both groups. A different document has the focus. -/
private def splitView : State :=
  let other := before.cur.withUid 18
  let nearby : EditorDoc := { uid := 17, doc := { path := "/work/Other.lean" } }
  let s := { before with
    docs := #[nearby, before.cur, State.newCadView before.cur]
    other? := some { docs := #[other], active := 0 } }
  let h := s.holdOf src 0 (0, 0) (pointData 1) before.buf.lines
  s.modifyCad src fun p => { p with moves := ⟨1, 0, 1⟩, sketch := { p.sketch with
    hold? := some h, data? := some (pointData 2), drag? := some 0 } }

private def away := (splitView.sketchFollow src).1

private def returnedPoint :=
  let s := away.modifyCad src fun p => { p with moves := ⟨2, 0, 2⟩, sketch := { p.sketch with
    drag? := some 0, data? := some (pointData 1) } }
  (s.sketchFollow src).1

private def kept (s : State) : Bool :=
  s.cur.uid == 17 && s.buf.lines == splitView.buf.lines &&
    #[s.docs[1]!, s.otherCur?.getD default].all fun d =>
      d.buf.lines == before.buf.lines && d.undo.past.length == 1 && d.undo.future.length == 1 &&
        d.doc.dirty && d.layout.separators.values == #[.crlf]

#guard away.docs[1]!.buf.lines == #["place p 2 3 -- keep"] &&
  away.otherCur?.any (·.buf.lines == away.docs[1]!.buf.lines)
#guard kept (away.sketchDragBack src).1
#guard kept (returnedPoint.sketchLetGo src).1
#guard kept (returnedPoint.sketchDragBack src).1
#guard kept ((away.sketchDragBack src).1.sketchFollow src).1

#guard (atX before "2").any fun t =>
  t.cur.savedTab.any fun file =>
    match file.freeze with
    | .error _ => false
    | .ok r =>
      let saved := (file.step (.start r)).step (.finish r.key r.serial true)
      let s := t.modifyDoc (·.installTab saved)
      let h := { hold with tabs := s.tabsOf src }
      let u := s.doUndo.1
      let v := u.doRedo.1
      !s.doc.dirty && u.doc.dirty && !v.doc.dirty &&
        u.cur.layout.payload.toOption == some "place p 1 3 -- keep\r\n" &&
        v.cur.layout.payload.toOption == some "place p 2 3 -- keep\r\n" &&
      (s.dragTabs src h none).toOption.any fun (u, _) =>
        u.buf.lines == before.buf.lines && u.doc.dirty &&
          u.cur.savedTab.any (·.file.saved.baseline.text == "place p 2 3 -- keep\r\n")

/-- A real unanswered move, including the session and request numbers of the pending call. -/
private def waiting : State :=
  splitView.modifyCad src fun p =>
    { p with sid := 8, asking := some 9, moves := ⟨2, 1, 1⟩
             solids := #[{ decl := `sk, sketch := true }], pick := some `sk
             sketch := { p.sketch with data? := some (pointData 1) } }

#guard
  let t := waiting.modifyCad src fun p =>
    { p with sketch := { p.sketch with hold? := none, drag? := none } }
  let wrong := t.modifyCad src fun p =>
    let data := { pointData 1 with decl := `another }
    { p with sketch := { p.sketch with data? := some data } }
  let after (a : Cad.Ask) :=
    let u := t.modifyCad src fun p => { p with failed := #[(a, "cannot read")] }
    (u.sketchFresh? src).toOption
  (t.sketchFresh? src).toOption.isSome && (wrong.sketchFresh? src).toOption.isNone &&
    (after (.list 0)).isSome && (after (.list 1)).isNone &&
    (after (.sketch 1 `another)).isSome && (after (.sketch 1 `sk)).isNone

/-- The two operations in the reducer for an answer with these coordinates. -/
private def deliver (s : State) (serial : Nat) (xs : Array UInt64) : State :=
  let (t, _) := s.cadDraggedMsg src 8 9 1 `sk serial xs ""
  (s.sketchAnswered t src (some xs.size)).1

private def answered (s : State) : State :=
  deliver s 2 #[(2 : Float).toBits, (3 : Float).toBits]

#guard
  let a := (answered waiting).sketchLetGo src
  let b := answered (waiting.sketchLetGo src).1
  #[a.1, b].all fun s =>
    (s.paneOf? src).any (·.sketch.hold?.isNone) &&
      #[s.docs[1]!, s.otherCur?.getD default].all fun d =>
        d.buf.lines == #["place p 2 3 -- keep"] && d.undo.past.length == 2

#guard kept (deliver waiting 1 #[(4 : Float).toBits, (3 : Float).toBits])

#guard
  let t := deliver (waiting.sketchLetGo src).1 2 #[(4 : Float).toBits]
  kept t && (t.paneOf? src).any (·.sketch.hold?.isNone)

#guard
  let s := (waiting.sketchLetGo src).1.swapped
  let t := answered s
  t.cur.uid == 18 && t.buf.lines == #["place p 2 3 -- keep"] &&
    (t.paneOf? src).any (·.sketch.hold?.isNone)

#guard
  let s := { (waiting.sketchLetGo src).1 with active := 2 }
  let down := s.sketchMouse ⟨src, 0, 0, 0, 0, 1⟩
    { kind := .press, button := .left, col := 0, row := 0 }
  down.any fun (t, _) =>
    t.cur.cad.sketch.hold?.any (·.released) && !t.cur.cad.sketch.note.isEmpty &&
      (answered t).docs[1]!.buf.lines == #["place p 2 3 -- keep"]

#guard
  let s := (waiting.sketchLetGo src).1.swapped
  let t := deliver s 2 #[(1 : Float).toBits, (3 : Float).toBits]
  (t.refreshCadViews.paneOf? src).any fun p => p.dueAt.isNone && p.sketch.hold?.isNone

#guard
  let s := waiting.modifyCad src fun p =>
    { p with asking := none, sketch := { p.sketch with dragAt := (2, 3) } }
  let a := Cad.Ask.drag 1 `sk 1 2 0 (2 : Float).toBits (3 : Float).toBits
  let sent := s.modifyCad src (·.asked 9 a s.nowMs)
  let done := answered (sent.sketchLetGo src).1
  (s.paneOf? src).any (fun p => p.asking.isNone && p.next? == some a) &&
    (sent.paneOf? src).any (·.asking == some 9) &&
    (done.paneOf? src).any (fun p => p.asking.isNone && !p.moves.waits && p.sketch.hold?.isNone) &&
    #[done.docs[1]!, done.otherCur?.getD default].all fun d =>
      d.buf.lines == #["place p 2 3 -- keep"] && d.undo.past.length == 2

#guard
  let held := (waiting.sketchLetGo src).1
  let point := ((held.paneOf? src).getD {}).sketch.dragAt
  let ask := Cad.Ask.drag 1 `sk 1 2 0 point.1.toBits point.2.toBits
  let refusal := (held.cadFailedMsg src 8 9 ask "No solution" false).1
  let short := (held.cadDraggedMsg src 8 9 1 `sk 2 #[(4 : Float).toBits] "").1
  let settled (s : State) := (s.paneOf? src).any fun p =>
    p.asking.isNone && p.moves.settled == 2 && !p.moves.waits &&
      p.sketch.hold?.any (·.released) &&
      p.sketch.data?.any (·.values.data == (pointData 1).values.data)
  let done (s : State) := kept s && (s.paneOf? src).any (·.sketch.hold?.isNone)
  settled refusal && settled short &&
    done (held.sketchAnswered refusal src none).1 &&
    done (held.sketchAnswered short src (some 1)).1

end IdeilProofs.UI.SketchDrag
