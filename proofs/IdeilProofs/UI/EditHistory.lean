/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.Reduce
import IdeilProofs.Core.Document
import IdeilProofs.Core.Undo
import IdeilProofs.UI.State.TabCheck

/-!
# Editing a tab, undoing the edit and redoing it

An edit can change text, the line endings, the final newline or the preference for new lines.
A command that only moves the caret can also succeed. It emits no `docChanged` and has no new
step to undo.

## Main statements

* `editInvalidates` gives the new text and check generation when an edit changes the document.
* `pairedRedo` checks the two commands starting with a valid step already in the history.
* `editUndoRedo` follows an edit through both commands, including typing and deletion groups.
  It checks every other tab in both groups and prevents an old double tick from returning.
-/

namespace IdeilProofs.Editor

open Ideil.Core Ideil.UI

/-! ## What motion, folding and presentation preserve -/

private structure Frame (s t : State) : Prop where
  active : t.active = s.active
  side : t.activeGroup = s.activeGroup
  other : t.other? = s.other?
  size : t.docs.size = s.docs.size
  rest : ∀ i, i ≠ s.active → t.docs[i]? = s.docs[i]?
  board : t.board = s.board

private theorem Frame.trans {s t u : State} (f : Frame s t) (g : Frame t u) : Frame s u :=
  ⟨g.active.trans f.active, g.side.trans f.side, g.other.trans f.other, g.size.trans f.size,
    fun i h => (g.rest i (by rw [f.active]; exact h)).trans (f.rest i h), g.board.trans f.board⟩

private theorem Frame.valid {s t : State} (f : Frame s t) (h : s.active < s.docs.size) :
    t.active < t.docs.size := by rw [f.active, f.size]; exact h

private theorem modified (s : State) (f : EditorDoc → EditorDoc) : Frame s (s.modifyDoc f) := by
  refine ⟨rfl, rfl, rfl, Array.size_modify, ?_, rfl⟩
  intro i h
  simp only [State.modifyDoc, Array.getElem?_modify, ite_eq_right (Ne.symm h)]

private theorem current (s : State) (f : EditorDoc → EditorDoc) (h : s.active < s.docs.size) :
    (s.modifyDoc f).cur = f s.cur := by
  simp [State.modifyDoc, State.cur, Array.getD, h, Array.getElem_modify_self]

private structure Motion (s t : State) : Prop extends Frame s t where
  key : t.cur.fileKey = s.cur.fileKey
  gen : t.cur.editGen = s.cur.editGen
  lines : t.buf.lines = s.buf.lines
  layout : t.cur.layout = s.cur.layout
  past : t.undo.past = s.undo.past
  future : t.undo.future = s.undo.future

private theorem still (s : State) : Motion s s :=
  ⟨⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem Motion.thenMove {s t u : State} (f : Motion s t) (g : Motion t u) :
    Motion s u :=
  ⟨f.toFrame.trans g.toFrame, g.key.trans f.key, g.gen.trans f.gen, g.lines.trans f.lines,
    g.layout.trans f.layout, g.past.trans f.past, g.future.trans f.future⟩

private theorem moving (s : State) (f : EditorDoc → EditorDoc) (h : s.active < s.docs.size)
    (p : let d := f s.cur
         d.fileKey = s.cur.fileKey ∧ d.editGen = s.cur.editGen ∧ d.buf.lines = s.buf.lines ∧
         d.layout = s.cur.layout ∧ d.undo.past = s.undo.past ∧ d.undo.future = s.undo.future) :
    Motion s (s.modifyDoc f) := by
  obtain ⟨a, b, c, d, e, g⟩ := p
  refine ⟨modified s f, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [State.buf, State.undo, current s f h]
  exact a
  exact b
  exact c
  exact d
  exact e
  exact g

private theorem foldMotion {s : State} (h : s.active < s.docs.size) (f : Folding → Folding) :
    Motion s (s.modifyFold f) :=
  moving s (fun d => { d with fold := f d.fold }) h ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem standMotion {s : State} (h : s.active < s.docs.size) : Motion s s.stand := by
  unfold State.stand
  split
  · apply moving _ _ h
    dsimp only
    unfold EditorDoc.stand
    dsimp only
    repeat' split
    all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact still _

private theorem parkMotion {s : State} (h : s.active < s.docs.size) (p : Pos) :
    Motion s (s.parkAt p) := by
  have b : Motion s (s.setBuf (s.buf.setCursor p)) := by
    apply moving _ _ h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have a : Motion s ((s.setBuf (s.buf.setCursor p)).setAnchor none) := by
    apply b.thenMove
    apply moving _ _ (b.valid h)
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold State.parkAt
  exact a.thenMove (foldMotion (a.valid h) _)

private theorem rowMotion {s : State} (h : s.active < s.docs.size) (i : Nat) :
    Motion s (s.selectRow i) := by
  unfold State.selectRow
  split
  · exact still _
  · have a := moving s (fun d => { d with undo := d.undo.breakGroup }) h
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact a.thenMove (parkMotion (a.valid h) _)

private theorem headerMotion {s : State} (h : s.active < s.docs.size) (before : State) :
    Motion s (s.keepHeader before) := by
  unfold State.keepHeader
  split
  · exact still _
  split
  · exact standMotion h
  split
  · exact rowMotion h _
  · exact still _

private theorem openMotion {s : State} (h : s.active < s.docs.size) (i : Nat) :
    Motion s (s.openRow i) := by
  unfold State.openRow
  split
  · exact still _
  split
  · exact still _
  have a := foldMotion h (·.modifyRow i ({ · with isOpen := true }))
  exact a.thenMove (rowMotion (a.valid h) _)

private theorem afterSelect {s : State} (h : s.active < s.docs.size) (f : Folding → Folding)
    (i : Nat) : Motion s ((s.modifyFold f).selectRow i) :=
  (foldMotion h f).thenMove (rowMotion ((foldMotion h f).valid h) i)

private theorem afterOpen {s : State} (h : s.active < s.docs.size) (f : Folding → Folding)
    (i : Nat) (g : Folding → Folding) :
    Motion s ((((s.modifyFold f).selectRow i).openRow i).modifyFold g) := by
  have a := afterSelect h f i
  have b := a.thenMove (openMotion (a.valid h) i)
  exact b.thenMove (foldMotion (b.valid h) g)

private theorem showMotion {s : State} (h : s.active < s.docs.size) (before : State)
    (d : LineDiff) : Motion s (s.showRestored before d) := by
  unfold State.showRestored
  split
  · exact still _
  dsimp only
  split
  · split
    · exact foldMotion h _
    split
    · exact afterSelect h _ _
    · exact afterOpen h _ _ _
  · exact still _

/-! ## The one-line fast path and the boundary inverse -/

private theorem oneLine {a b : Array String} {d : LineDiff}
    (h : Core.LineDiff.Valid d a b) (hs : a.size = b.size)
    (hc : d.pre + d.suf + 1 = b.size) :
    a.setIfInBounds d.pre b[d.pre]! = b := by
  obtain ⟨_, _, hp, ht⟩ := h
  apply Array.ext
  · simpa only [Array.size_setIfInBounds] using hs
  intro i hi hj
  by_cases e : i = d.pre
  · subst i
    simp [getElem!_pos, hj]
  rw [Array.getElem_setIfInBounds_ne (by omega) (Ne.symm e)]
  by_cases lo : i < d.pre
  · have p := congrArg (fun l : Array String => l[i]!) hp
    have h₁ : i < (a.extract 0 d.pre).size := by simp; omega
    have h₂ : i < (b.extract 0 d.pre).size := by simp; omega
    simpa only [getElem!_pos (a.extract 0 d.pre) i h₁, getElem!_pos (b.extract 0 d.pre) i h₂,
      Array.getElem_extract, Nat.zero_add] using p
  · let j := i - (a.size - d.suf)
    have p := congrArg (fun l : Array String => l[j]!) ht
    have h₁ : j < (a.extract (a.size - d.suf) a.size).size := by simp [j]; omega
    have h₂ : j < (b.extract (b.size - d.suf) b.size).size := by simp [j]; omega
    have e₁ : a.size - d.suf + j = i := by unfold j; omega
    have e₂ : b.size - d.suf + j = i := by unfold j; omega
    simpa only [getElem!_pos (a.extract (a.size - d.suf) a.size) j h₁,
      getElem!_pos (b.extract (b.size - d.suf) b.size) j h₂, Array.getElem_extract, e₁, e₂] using p

private theorem lineResult (t : Document.SavedTab) (b : Buffer) (diff : LineDiff)
    (h : Core.LineDiff.Valid diff t.file.current.lines b.lines)
    (hs : t.file.current.lines.size = b.lines.size)
    (hc : diff.pre + diff.suf + 1 = b.lines.size) :
    let out := t.step (.line diff.pre b.lines[diff.pre]!)
    out.buf.lines = b.lines ∧ out.file.current = { t.file.current with lines := b.lines } := by
  have hl : diff.pre < t.file.current.lines.size := by omega
  simp only [Document.SavedTab.step, Document.FileState.replaceLine, hl, ↓reduceIte,
    oneLine h hs hc, and_self]

private def compatible (x y : Document.Layout) : Prop :=
  x.separators.values = y.separators.values ∧ x.finalNewline = y.finalNewline ∧ x.crlf = y.crlf

private theorem emptyCuts {x y : Document.Layout} {ls : Array String} {back : List EndChange}
    (h : x.editEnds ls [] = some (y, back)) :
    y = { x with lines := ls } ∧ back = [] := by
  cases ha : x.aligned with
  | false => simp [Document.Layout.editEnds, ha, guard] at h; contradiction
  | true =>
    have hbound : x.finalNewline.toNat ≤ x.separators.size := by
      simp only [Document.Layout.aligned, Bool.and_eq_true, beq_iff_eq] at ha
      omega
    have hempty : x.endings.run [] = some (x.endings, []) := by
      simp [Endings.run, Document.Layout.endings, hbound]
    simp [Document.Layout.editEnds, guard, ha, hempty] at h
    split at h
    · simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨h.1.symm, h.2.symm⟩
    · contradiction

private theorem noCuts (x : Document.Layout) (ls : Array String) (ha : x.aligned = true)
    (hlen : ls.size = x.lines.size) :
    x.editEnds ls [] = some ({ x with lines := ls }, []) := by
  have hy : ({ x with lines := ls } : Document.Layout).aligned = true := by
    simpa only [Document.Layout.aligned, Array.isEmpty, hlen] using ha
  have hbound : x.finalNewline.toNat ≤ x.separators.size := by
    simp only [Document.Layout.aligned, Bool.and_eq_true, beq_iff_eq] at ha
    omega
  have hempty : x.endings.run [] = some (x.endings, []) := by
    simp [Endings.run, Document.Layout.endings, hbound]
  simp [Document.Layout.editEnds, guard, ha, hempty]
  simp [Document.Layout.endings, hy]

private theorem sizeCompatible {x y : Document.Layout}
    (hx : x.aligned = true) (hy : y.aligned = true) (he : compatible x y) :
    x.lines.size = y.lines.size := by
  have size : x.separators.size = y.separators.size := by
    rw [← Core.Separators.length_values, he.1, Core.Separators.length_values]
  simp only [Document.Layout.aligned, Array.isEmpty, Bool.and_eq_true, Bool.not_eq_true',
    beq_iff_eq, decide_eq_false_iff_not] at hx hy
  rw [he.2.1] at hx
  omega

private theorem sourceAligned {x y : Document.Layout} {ls : Array String} {cs back}
    (h : x.editEnds ls cs = some (y, back)) : x.aligned = true := by
  cases ha : x.aligned
  · simp [Document.Layout.editEnds, ha, guard] at h
    contradiction
  · rfl

/-- The optimized saved path is allowed to retain an equivalent compact representation. -/
private theorem installed (d : EditorDoc) (b : Buffer) (x : Document.Layout) (physical : Bool)
    (h : d.layout.lines = d.buf.lines) (hx : x.lines = b.lines)
    (hh : physical = false → compatible d.layout x) :
    let out := State.changedLayout d b x (LineDiff.of d.buf.lines b.lines) physical
    out.fileKey = d.fileKey ∧ out.editGen = d.editGen + 1 ∧ out.buf.lines = b.lines ∧
      out.layout.lines = b.lines ∧ compatible out.layout x ∧
      (physical = true ∨ x = { d.layout with lines := b.lines } → out.layout = x) := by
  dsimp only
  unfold State.changedLayout
  cases hd : d.savedTab with
  | none =>
    simp only [hd, EditorDoc.layout, EditorDoc.withText, EditorDoc.fileKey, compatible,
      Option.getD, Document.Layout.endings]
    simp [← hx]
  | some t =>
    have hl : d.layout = t.file.current := by simp [EditorDoc.layout, hd]
    rw [hl] at h
    dsimp only
    split
    · rename_i hot
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hot
      have v := Core.LineDiff.of_valid d.buf.lines b.lines
      have r := lineResult t b (LineDiff.of d.buf.lines b.lines) (h.symm ▸ v)
        (by rw [h]; exact hot.1.2) hot.2
      obtain ⟨rb, rl⟩ := r
      refine ⟨rfl, rfl, rb, congrArg Document.Layout.lines rl, ?_, ?_⟩
      · change compatible (t.step _).file.current x
        rw [rl]
        rw [← hl]
        exact hh hot.1.1
      · intro eq
        change (t.step _).file.current = x
        rw [rl, ← hl]
        exact (eq.resolve_left (by simp [hot.1.1])).symm
    · exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, fun _ => by
        change Document.Layout.mk b.lines x.finalNewline x.crlf x.separators = x
        rw [← hx]⟩

/-! ## Installing a step in exactly one slot -/

private structure Advance (s t : State) : Prop extends Frame s t where
  key : t.cur.fileKey = s.cur.fileKey
  gen : s.cur.editGen < t.cur.editGen
  paired : t.cur.layout.lines = t.buf.lines

private theorem Advance.more {s t r : State} (h : Advance s t) (g : Advance t r) :
    Advance s r :=
  ⟨h.toFrame.trans g.toFrame, g.key.trans h.key, Nat.lt_trans h.gen g.gen, g.paired⟩

private theorem ready {s : State} {route : String}
    (hp : s.tabCheck? s.active = some (.passed route)) :
    ((s.board.find? s.cur.doc.path.toString s.cur.uid).getD {}).engine =
      some (.ready, s.cur.editGen) := by
  obtain ⟨d, hd, hfol, heng, _⟩ := UI.State.TabCheck.tabCheck?_passed hp
  have hc : s.cur = d := by rw [State.cur, Array.getD_eq_getD_getElem?, hd]; rfl
  rw [hc]
  simpa only [State.verdictOf, hfol, ↓reduceIte] using heng

private theorem Advance.noPass {s t : State} (h : Advance s t) (r r' : String)
    (hs : s.tabCheck? s.active = some (.passed r)) :
    t.tabCheck? t.active ≠ some (.passed r') := by
  intro ht
  have p : t.cur.doc.path = s.cur.doc.path := congrArg Document.TabKey.destination h.key
  have i : t.cur.uid = s.cur.uid := congrArg Document.TabKey.uid h.key
  have q := ready ht
  rw [h.board, p, i, ready hs] at q
  exact Nat.ne_of_lt h.gen (congrArg Prod.snd (Option.some.inj q))

private structure Result (s t : State) (b : Buffer) (x : Document.Layout) (u : Undo)
    (physical : Bool) : Prop extends Advance s t where
  next : t.cur.editGen = s.cur.editGen + 1
  written : t.buf.lines = b.lines
  ends : compatible t.cur.layout x
  exactLayout : physical = true ∨ x = { s.cur.layout with lines := b.lines } → t.cur.layout = x
  past : t.undo.past = u.past
  future : t.undo.future = u.future

private theorem Result.move {s t r : State} {b x u p}
    (h : Result s t b x u p) (m : Motion t r) : Result s r b x u p := by
  refine ⟨⟨h.toFrame.trans m.toFrame, m.key.trans h.key, by rw [m.gen]; exact h.gen,
    by rw [m.layout, m.lines]; exact h.paired⟩, m.gen.trans h.next, m.lines.trans h.written,
    ?_, fun a => m.layout.trans (h.exactLayout a), m.past.trans h.past,
    m.future.trans h.future⟩
  rw [m.layout]
  exact h.ends

private theorem Result.exactOfCuts {s t : State} {b x u} {cs back : List EndChange}
    (h : Result s t b x u (!cs.isEmpty))
    (e : s.cur.layout.editEnds b.lines cs = some (x, back)) : t.cur.layout = x := by
  apply h.exactLayout
  cases cs with
  | nil => exact Or.inr (emptyCuts e).1
  | cons => exact Or.inl rfl

private theorem commit (s : State) (b : Buffer) (x : Document.Layout) (u : Undo) (p : Bool)
    (valid : s.active < s.docs.size) (paired : s.cur.layout.lines = s.buf.lines)
    (hx : x.lines = b.lines) (hp : p = false → compatible s.cur.layout x)
    (f : EditorDoc → EditorDoc)
    (post : let d := f s.cur
            let v := State.changedLayout s.cur b x (LineDiff.of s.buf.lines b.lines) p
            d.fileKey = v.fileKey ∧ d.editGen = v.editGen ∧ d.buf.lines = v.buf.lines ∧
            d.layout = v.layout ∧ d.undo = u) :
    Result s (s.modifyDoc f) b x u p := by
  obtain ⟨key, gen, lines, layout, undo⟩ := post
  obtain ⟨k, n, l, a, c, e⟩ := installed s.cur b x p paired hx hp
  refine ⟨⟨modified s f, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [State.buf, State.undo, current s f valid]
  · exact key.trans k
  · exact Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) (gen.trans n).symm
  · exact (congrArg Document.Layout.lines layout).trans (a.trans (lines.trans l).symm)
  · exact gen.trans n
  · exact lines.trans l
  · rw [layout]; exact c
  · exact fun h => layout.trans (e h)
  · rw [undo]
  · rw [undo]

private theorem commitHistory (s : State) (b : Buffer) (x : Document.Layout) (u : Undo)
    (st : UndoStep) (redo : Bool) (back : List EndChange)
    (valid : s.active < s.docs.size) (paired : s.cur.layout.lines = s.buf.lines)
    (run : (if redo then s.undo.redo s.buf else s.undo.undo s.buf) = some (u, b))
    (top : (if redo then s.undo.future else s.undo.past).head? = some st)
    (cuts : s.cur.layout.editEnds b.lines st.ends = some (x, back)) :
    let r := s.restoreGroup redo
    r.2 = #[.docChanged] ∧ Result s r.1 b x (u.pair back (!redo)) (!st.ends.isEmpty) := by
  let diff := LineDiff.of s.buf.lines b.lines
  let f (d : EditorDoc) :=
    let t := State.changedLayout d b x diff (!st.ends.isEmpty)
    { t with undo := u.pair back (!redo), anchor := none, declFresh := State.freshAfter d b }
  have h : Result s (s.modifyDoc f) b x (u.pair back (!redo)) (!st.ends.isEmpty) := by
    refine commit _ _ _ _ _ valid paired (Core.Document.edit _ _ _ _ _ cuts).1 ?_ f
      ⟨rfl, rfl, rfl, rfl, rfl⟩
    intro p
    have empty : st.ends = [] := by
      cases hs : st.ends with
      | nil => rfl
      | cons => rw [hs] at p; contradiction
    rw [empty] at cuts
    rw [(emptyCuts cuts).1]
    exact ⟨rfl, rfl, rfl⟩
  let t := (s.modifyDoc f).modifyFold ({ · with parked? := none })
  have a : Result s t b x (u.pair back (!redo)) (!st.ends.isEmpty) :=
    h.move (foldMotion (h.valid valid) _)
  have built : s.restored redo = .ok (t, diff) := by
    simp only [State.restored, Id.run, run, top, cuts] <;> rfl
  unfold State.restoreGroup
  rw [built]
  exact ⟨rfl, a.move (showMotion (a.valid valid) s diff)⟩

private theorem reverseHead {u : Undo} {st : UndoStep}
    (hs : u.past.head? = some st) (b : Buffer) (back : List EndChange) :
    ∃ v r, u.undo b = some (v, st.restore b) ∧
      (v.pair back true).future.head? = some r ∧ r.ends = back ∧
      ∀ c : Buffer, c.lines = (st.restore b).lines → (r.restore c).lines = b.lines := by
  let c := b.setCursor st.after
  let r := st.reverse b c.cursor c.goalCol st.after
  have hp : ∀ a : Buffer, a.lines = (st.restore b).lines →
      (({ r with ends := back } : UndoStep).restore a).lines = b.lines := by
    intro a h
    change LineChange.applyAll r.changes a.lines = b.lines
    rw [h]
    exact Core.Undo.restore_reverse st b c.cursor c.goalCol st.after
  cases hd : u.past with
  | nil => simp [hd] at hs
  | cons t ts =>
    rw [hd] at hs
    obtain rfl : t = st := Option.some.inj hs
    simp only [Undo.undo, hd]
    refine ⟨_, { r with ends := back }, rfl, ?_, rfl, hp⟩
    cases back with
    | nil => rfl
    | cons a as =>
      change some { r with ends := (a :: as) ++ [] } = _
      rw [List.append_nil]

private theorem historyPair (s : State) (st : UndoStep) (x : Document.Layout)
    (back : List EndChange) (valid : s.active < s.docs.size)
    (paired : s.cur.layout.lines = s.buf.lines) (head : s.undo.past.head? = some st)
    (cuts : s.cur.layout.editEnds (st.restore s.buf).lines st.ends = some (x, back)) :
    let u := s.doUndo.1
    let r := u.doRedo.1
    s.doUndo.2 = #[.docChanged] ∧ Advance s u ∧ u.buf.lines = (st.restore s.buf).lines ∧
      u.cur.layout = x ∧ u.doRedo.2 = #[.docChanged] ∧ Advance u r ∧
      r.buf.lines = s.buf.lines ∧ compatible r.cur.layout s.cur.layout := by
  obtain ⟨v, inv, undo, future, tags, hp⟩ := reverseHead head s.buf back
  obtain ⟨ucmd, a⟩ := commitHistory s _ x v st false back valid paired undo head cuts
  let u := s.doUndo.1
  change Result s u _ _ _ _ at a
  have hx : u.cur.layout = x := a.exactOfCuts cuts
  have htop : u.undo.future.head? = some inv := by rw [a.future]; exact future
  have hl := hp u.buf a.written
  obtain ⟨_, _, y, next, redo, _, same, _⟩ := Core.Document.edit _ _ _ _ _ cuts
  have hr : u.cur.layout.editEnds (inv.restore u.buf).lines inv.ends = some (y, next) := by
    rw [hx, hl, tags, ← paired]
    exact redo
  have hredo : ∃ w, u.undo.redo u.buf = some (w, inv.restore u.buf) := by
    unfold Undo.redo
    cases hs : u.undo.future with
    | nil => simp [hs] at htop
    | cons t tail =>
      rw [hs] at htop
      obtain rfl : t = inv := Option.some.inj htop
      exact ⟨_, rfl⟩
  obtain ⟨w, hw⟩ := hredo
  obtain ⟨rcmd, b⟩ := commitHistory u _ y w inv true next (a.valid valid) a.paired hw htop hr
  refine ⟨ucmd, a.toAdvance, a.written, hx, rcmd, b.toAdvance, b.written.trans hl, ?_⟩
  change compatible (u.restoreGroup true).1.cur.layout s.cur.layout
  rw [b.exactOfCuts hr]
  exact same

/-- A valid top step must undo, and redo must restore every physical boundary and both
flags, even when showing the change moves the caret. This rules out attaching the inverse
boundary changes to the wrong history stack. -/
theorem pairedRedo (s : State) (st : UndoStep) (x : Document.Layout) (back : List EndChange)
    (valid : s.active < s.docs.size) (paired : s.cur.layout.lines = s.buf.lines)
    (head : s.undo.past.head? = some st)
    (cuts : s.cur.layout.editEnds (st.restore s.buf).lines st.ends = some (x, back)) :
    let u := s.doUndo.1
    let r := u.doRedo.1
    s.doUndo.2 = #[.docChanged] ∧ u.buf.lines = (st.restore s.buf).lines ∧
      u.cur.layout = x ∧ u.doRedo.2 = #[.docChanged] ∧
      r.buf.lines = s.buf.lines ∧ r.cur.layout.lines = r.buf.lines ∧
      r.cur.layout.separators.values = s.cur.layout.separators.values ∧
      r.cur.layout.finalNewline = s.cur.layout.finalNewline ∧
      r.cur.layout.crlf = s.cur.layout.crlf := by
  obtain ⟨c, _, l, e, d, r, h, w⟩ := historyPair s st x back valid paired head cuts
  exact ⟨c, l, e, d, h, r.paired, w⟩

/-! ## What an effective edit records -/

private def physical (a b : Document.Layout) (cs : List EndChange) : Bool :=
  !cs.isEmpty && (b.crlf != a.crlf || b.finalNewline != a.finalNewline ||
    b.separators.values != a.separators.values)

private theorem sameWhenFalse {a b : Document.Layout} {ls cs back}
    (h : a.editEnds ls cs = some (b, back))
    (p : physical a b cs = false) : compatible a b := by
  cases cs with
  | nil =>
    rw [(emptyCuts h).1]
    exact ⟨rfl, rfl, rfl⟩
  | cons =>
    simp [physical] at p
    exact ⟨p.2.symm, p.1.2.symm, p.1.1.symm⟩

private theorem differentWhenTrue {a b : Document.Layout} {cs}
    (p : physical a b cs = true) : ¬compatible a b := by
  rintro ⟨l, e, c⟩
  simp [physical, l, e, c] at p

private theorem nonemptyBack {a b : Document.Layout} {ls cs back}
    (h : a.editEnds ls cs = some (b, back))
    (p : physical a b cs = true) : back.isEmpty = false := by
  cases back with
  | cons => rfl
  | nil =>
    obtain ⟨_, _, _, _, rev, _, same, _⟩ := Core.Document.edit _ _ _ _ _ h
    rw [(emptyCuts rev).1] at same
    exact (differentWhenTrue p ⟨same.1.symm, same.2.1.symm, same.2.2.symm⟩).elim

private def savedHistory (s : State) (b : Buffer) (k : EditKind) (p : Bool)
    (back : List EndChange) : Undo :=
  (s.undo.recordGrouped s.buf (LineDiff.of s.buf.lines b.lines) b.cur
    (if p then .other else k) s.nowMs).pair (if p then back else [])

private theorem recorded (s : State) (b : Buffer) (k : EditKind) (x : Document.Layout)
    (cs back : List EndChange) (valid : s.active < s.docs.size)
    (paired : s.cur.layout.lines = s.buf.lines)
    (cuts : s.cur.layout.editEnds b.lines cs = some (x, back))
    (ds : Array Diag) (hl : EditorDoc → HighlightCache) :
    let p := physical s.cur.layout x cs
    let diff := LineDiff.of s.buf.lines b.lines
    let f (d : EditorDoc) :=
      let t := State.recordLayout d b x (if p then back else []) k s.nowMs diff
      { t with diagnostics := ds, anchor := none, hl := hl d }
    Result s (s.modifyDoc f) b x (savedHistory s b k p back) p := by
  refine commit _ _ _ _ _ valid paired (Core.Document.edit _ _ _ _ _ cuts).1
    (sameWhenFalse cuts) _ ?_
  cases e : physical s.cur.layout x cs with
  | false =>
    simp only [State.recordLayout, savedHistory, Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | true =>
    simp only [State.recordLayout, savedHistory, nonemptyBack cuts e, Bool.false_eq_true,
      Bool.not_false, ↓reduceIte]
    exact ⟨rfl, trivial, trivial, rfl, rfl⟩

private def revealEdit (before s : State) : State :=
  if before.atHeader && before.cur.fold.parked? == some before.buf.cur then s.keepHeader before
  else
    let t := s.modifyFold ({ · with parked? := none })
    if t.cur.fold.rowsOn then t else t.stand

private theorem revealMotion (before s : State) (valid : s.active < s.docs.size) :
    Motion s (revealEdit before s) := by
  unfold revealEdit
  split
  · exact headerMotion valid before
  have h := foldMotion valid ({ · with parked? := none })
  dsimp only
  split
  · exact h
  · exact h.thenMove (standMotion (h.valid valid))

private def idle (s : State) (b : Buffer) (p : Bool) : Bool :=
  let d := LineDiff.of s.buf.lines b.lines
  !p && d.pre == s.buf.lines.size && d.pre == b.lines.size

private theorem perform (s : State) (f : Buffer → Buffer) (k : EditKind)
    (c : Option (List EndChange)) (x : Document.Layout) (back : List EndChange)
    (valid : s.active < s.docs.size) (paired : s.cur.layout.lines = s.buf.lines)
    (writable : s.readOnly = false)
    (cuts : s.cur.layout.editEnds (f s.buf).lines (s.editCuts (f s.buf) c) = some (x, back))
    (act : idle s (f s.buf) (physical s.cur.layout x (s.editCuts (f s.buf) c)) = false) :
    let b := f s.buf
    let p := physical s.cur.layout x (s.editCuts b c)
    ∃ t, s.tryEdit f k c = .ok (t, #[.docChanged]) ∧
      Result s t b x (savedHistory s b k p back) p := by
  let b := f s.buf
  let o := s.buf.cur
  let diff := LineDiff.of s.buf.lines b.lines
  let delta : Int := Int.ofNat b.lineCount - Int.ofNat s.buf.lineCount
  let lenDelta : Int :=
    Int.ofNat (b.getLine o.line).length - Int.ofNat (s.buf.getLine o.line).length
  let ds := State.shiftDiags s.diagnostics o b.cur delta lenDelta
  let hl (d : EditorDoc) := d.hl.invalidateFrom b.lines
    (if sameLines d.hl.snap d.buf.lines then some diff else none)
  have r := recorded s b k x _ back valid paired cuts ds hl
  have w := r.move (revealMotion s _ (r.valid valid))
  refine ⟨_, ?_, w⟩
  unfold idle physical at act
  simp only [State.tryEdit, Id.run, writable, Bool.false_eq_true, ↓reduceIte, cuts, act] <;> rfl

private theorem effective (s t : State) (f : Buffer → Buffer) (k : EditKind)
    (c : Option (List EndChange)) (valid : s.active < s.docs.size)
    (paired : s.cur.layout.lines = s.buf.lines)
    (ok : s.tryEdit f k c = .ok (t, #[.docChanged])) :
    ∃ x back, s.cur.layout.editEnds (f s.buf).lines (s.editCuts (f s.buf) c) = some (x, back) ∧
      let p := physical s.cur.layout x (s.editCuts (f s.buf) c)
      Result s t (f s.buf) x (savedHistory s (f s.buf) k p back) p := by
  cases hw : s.readOnly with
  | true => simp only [State.tryEdit, Id.run, hw, ↓reduceIte] at ok; contradiction
  | false =>
    cases he : s.cur.layout.editEnds (f s.buf).lines (s.editCuts (f s.buf) c) with
    | none =>
      simp only [State.tryEdit, Id.run, hw, Bool.false_eq_true, ↓reduceIte, he] at ok
      contradiction
    | some p =>
      obtain ⟨x, back⟩ := p
      cases hi : idle s (f s.buf) (physical s.cur.layout x (s.editCuts (f s.buf) c)) with
      | true =>
        unfold idle physical at hi
        simp only [State.tryEdit, Id.run, hw, Bool.false_eq_true, ↓reduceIte, he, hi] at ok
        have no : (#[] : Array Cmd) = #[.docChanged] := congrArg Prod.snd (Except.ok.inj ok)
        cases no
      | false =>
        obtain ⟨w, run, out⟩ := perform s f k c x back valid paired hw he hi
        rw [run] at ok
        have ht : w = t := congrArg Prod.fst (Except.ok.inj ok)
        subst t
        exact ⟨x, back, rfl, out⟩

/-- An edit with valid cuts that changes lines, boundaries, EOF or preference cannot
silently succeed as a no-op, install different text, or preserve the old tab check. -/
theorem editInvalidates (s : State) (f : Buffer → Buffer) (k : EditKind)
    (c : Option (List EndChange)) (x : Document.Layout) (back : List EndChange)
    (valid : s.active < s.docs.size) (paired : s.cur.layout.lines = s.buf.lines)
    (writable : s.readOnly = false)
    (cuts : s.cur.layout.editEnds (f s.buf).lines (s.editCuts (f s.buf) c) = some (x, back))
    (changed : s.buf.lines ≠ x.lines ∨ s.cur.layout.separators.values ≠ x.separators.values ∨
      s.cur.layout.finalNewline ≠ x.finalNewline ∨ s.cur.layout.crlf ≠ x.crlf) :
    ∃ t, s.tryEdit f k c = .ok (t, #[.docChanged]) ∧
      t.buf.lines = (f s.buf).lines ∧ t.cur.layout.lines = t.buf.lines ∧
      t.cur.layout.separators.values = x.separators.values ∧
      t.cur.layout.finalNewline = x.finalNewline ∧ t.cur.layout.crlf = x.crlf ∧
      t.cur.editGen = s.cur.editGen + 1 ∧
      ∀ r r', s.tabCheck? s.active = some (.passed r) →
        t.tabCheck? t.active ≠ some (.passed r') := by
  have act : idle s (f s.buf) (physical s.cur.layout x (s.editCuts (f s.buf) c)) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    simp only [idle, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    have h₀ := sameWhenFalse cuts h.1.1
    rcases changed with l | e | n | p
    · have hp := (Core.LineDiff.of_valid s.buf.lines (f s.buf).lines).2.2.1
      rw [Array.extract_eq_self_of_le (Nat.le_of_eq h.1.2.symm),
        Array.extract_eq_self_of_le (Nat.le_of_eq h.2.symm)] at hp
      exact l (hp.trans (Core.Document.edit _ _ _ _ _ cuts).1.symm)
    · exact e h₀.1
    · exact n h₀.2.1
    · exact p h₀.2.2
  obtain ⟨t, run, out⟩ := perform s f k c x back valid paired writable cuts act
  exact ⟨t, run, out.written, out.paired, out.ends.1, out.ends.2.1, out.ends.2.2, out.next,
    out.noPass⟩

/-! ## The start of an undo group -/

private theorem firstHead (s : State) (b : Buffer) (k : EditKind) (p : Bool)
    (back : List EndChange)
    (fresh : p = true ∨ Undo.continues s.undo.group s.buf.cur b.cur k s.nowMs 1000 = false) :
    ∃ st, (savedHistory s b k p back).past.head? = some st ∧
      st.ends = (if p then back else []) ∧ (st.restore b).lines = s.buf.lines := by
  let d := LineDiff.of s.buf.lines b.lines
  let t : UndoStep :=
    { changes := [LineChange.back s.buf.lines d], cursor := s.buf.cursor,
      goalCol := s.buf.goalCol, after := b.cur }
  have hc : Undo.continues s.undo.group s.buf.cur b.cur (if p then .other else k)
      s.nowMs 1000 = false := by
    cases p with
    | true =>
      cases s.undo.group with
      | none => rfl
      | some g =>
        obtain ⟨j, _, _⟩ := g
        cases j <;> rfl
    | false => exact fresh.resolve_left Bool.false_ne_true
  refine ⟨{ t with ends := if p then back else [] }, ?_, rfl, ?_⟩
  · unfold savedHistory
    simp only [Undo.recordGrouped, hc, Bool.false_eq_true, ↓reduceIte]
    generalize (if p then back else []) = bs
    cases bs with
    | nil => rfl
    | cons a as =>
      change some { t with ends := (a :: as) ++ [] } = _
      rw [List.append_nil]
  · exact Core.Undo.apply_back _ _ _ (Core.LineDiff.of_valid s.buf.lines b.lines)

private theorem continuedHead (s : State) (b : Buffer) (k : EditKind) (back : List EndChange)
    (join : Undo.continues s.undo.group s.buf.cur b.cur k s.nowMs 1000 = true)
    (st : UndoStep) (head : s.undo.past.head? = some st) (plain : st.ends = []) :
    ∃ v, (savedHistory s b k false back).past.head? = some v ∧
      v.ends = [] ∧ (v.restore b).lines = (st.restore s.buf).lines := by
  have u : ∃ r, s.undo.undo s.buf = some (r, st.restore s.buf) := by
    obtain ⟨r, _, hu, _⟩ := reverseHead head s.buf []
    exact ⟨r, hu⟩
  obtain ⟨r, hu⟩ := u
  let d := LineDiff.of s.buf.lines b.lines
  let w := s.undo.recordGrouped s.buf d b.cur k s.nowMs
  obtain ⟨_, run⟩ := Core.Undo.undo_recordGrouped _ _ _ b _ d _ _ _ _ join hu
    (Core.LineDiff.of_valid _ _)
  change ∃ v, w.past.head? = some v ∧ v.ends = [] ∧
    (v.restore b).lines = (st.restore s.buf).lines
  have e : w.past.head?.map UndoStep.ends = some [] := by
    cases hp : s.undo.past with
    | nil => simp [hp] at head
    | cons t ts =>
      rw [hp] at head
      obtain rfl : t = st := Option.some.inj head
      simp only [w, Undo.recordGrouped, join, ↓reduceIte, hp, keepWithin, List.head?_cons,
        Option.map_some, plain]
  change w.undo b = some _ at run
  unfold Undo.undo at run
  cases hw : w.past with
  | nil => rw [hw] at run; contradiction
  | cons v vs =>
    rw [hw] at run e
    exact ⟨v, rfl, Option.some.inj e, congrArg (fun p => p.2.lines) (Option.some.inj run)⟩

private theorem alignedLike {x y : Document.Layout} (h : compatible x y)
    (l : x.lines = y.lines) (a : y.aligned = true) : x.aligned = true := by
  have size : x.separators.size = y.separators.size := by
    rw [← Core.Separators.length_values, h.1, Core.Separators.length_values]
  simpa only [Document.Layout.aligned, l, size, h.2.1] using a

private theorem undoTarget (s t : State) (b : Buffer) (k : EditKind) (cs back : List EndChange)
    (x : Document.Layout) (start : Array String)
    (paired : s.cur.layout.lines = s.buf.lines)
    (cuts : s.cur.layout.editEnds b.lines cs = some (x, back))
    (out : Result s t b x (savedHistory s b k (physical s.cur.layout x cs) back)
      (physical s.cur.layout x cs))
    (base : if Undo.continues s.undo.group s.buf.cur b.cur k s.nowMs 1000 &&
        s.cur.layout.separators.values == t.cur.layout.separators.values &&
        s.cur.layout.finalNewline == t.cur.layout.finalNewline &&
        s.cur.layout.crlf == t.cur.layout.crlf then
      ∃ st, s.undo.past.head? = some st ∧ st.ends = [] ∧
        (st.restore s.buf).lines = start ∧ start.size = s.buf.lines.size
    else start = s.buf.lines) :
    ∃ st y redo, t.undo.past.head? = some st ∧ (st.restore t.buf).lines = start ∧
      t.cur.layout.editEnds (st.restore t.buf).lines st.ends = some (y, redo) ∧
      compatible y s.cur.layout ∧
      (compatible s.cur.layout t.cur.layout → st.ends = [] ∧ start.size = t.buf.lines.size) := by
  obtain ⟨xl, xa, z, rev, inv, _, same, _⟩ := Core.Document.edit _ _ _ _ _ cuts
  have fromB (st : UndoStep) : (st.restore t.buf).lines = (st.restore b).lines :=
    congrArg (LineChange.applyAll st.changes) out.written
  have past := out.past
  cases hp : physical s.cur.layout x cs with
  | true =>
    have exactLayout := out.exactLayout (.inl hp)
    have neq := differentWhenTrue hp
    split at base
    · rename_i h
      rw [exactLayout] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact (neq ⟨h.1.1.2, h.1.2, h.2⟩).elim
    · obtain ⟨v, top, ends, hl⟩ := firstHead s b k true back (.inl rfl)
      rw [hp] at past
      have restore := (fromB v).trans hl
      refine ⟨v, z, rev, ?_, restore.trans base.symm, ?_, same, ?_⟩
      · rw [past]; exact top
      · rw [exactLayout, restore, ends, ← paired]
        exact inv
      · rw [exactLayout]
        exact fun h => (neq h).elim
  | false =>
    have eq := sameWhenFalse cuts hp
    have sameOld : compatible s.cur.layout t.cur.layout :=
      ⟨eq.1.trans out.ends.1.symm, eq.2.1.trans out.ends.2.1.symm,
        eq.2.2.trans out.ends.2.2.symm⟩
    have ta := alignedLike out.ends (out.paired.trans (out.written.trans xl.symm)) xa
    have sz := sizeCompatible (sourceAligned cuts) ta sameOld
    have head : ∃ v, t.undo.past.head? = some v ∧ v.ends = [] ∧
        (v.restore t.buf).lines = start ∧ start.size = s.buf.lines.size := by
      rw [hp] at past
      simp only [sameOld.1, sameOld.2.1, sameOld.2.2, beq_self_eq_true,
        Bool.and_true] at base
      cases join : Undo.continues s.undo.group s.buf.cur b.cur k s.nowMs 1000 with
      | true =>
        rw [ite_eq_left join] at base
        obtain ⟨st, top, plain, old, size⟩ := base
        obtain ⟨v, h, p, l⟩ := continuedHead s b k back join st top plain
        exact ⟨v, by rw [past]; exact h, p, (fromB v).trans (l.trans old), size⟩
      | false =>
        rw [ite_eq_right (by simp [join])] at base
        obtain ⟨v, h, p, l⟩ := firstHead s b k false back (.inr join)
        exact ⟨v, by rw [past]; exact h, p, (fromB v).trans (l.trans base.symm),
          congrArg Array.size base⟩
    obtain ⟨v, top, p, l, size⟩ := head
    have len : start.size = t.cur.layout.lines.size := by rw [← sz, paired, size]
    refine ⟨v, { t.cur.layout with lines := start }, [], top, l, ?_, ?_, ?_⟩
    · rw [p, l]
      exact noCuts t.cur.layout start ta len
    · exact ⟨sameOld.1.symm, sameOld.2.1.symm, sameOld.2.2.symm⟩
    · exact fun _ => ⟨p, len.trans (congrArg Array.size out.paired)⟩

/-- Undo gives back the start of a typing or deletion group and redo gives back the edit.
Splitting a continuing typing group would undo only the last key and violate this law.
An independent edit starts at the current text. A continuation uses the head that already
holds the group start. An edit with unchanged physical boundaries supplies that premise
for the next continuation. All three commands exclude cross-tab changes and a revived pass
after returning to identical text. -/
theorem editUndoRedo (s t : State) (f : Buffer → Buffer) (k : EditKind)
    (c : Option (List EndChange)) (start : Array String) (valid : s.active < s.docs.size)
    (paired : s.cur.layout.lines = s.buf.lines) (ok : s.tryEdit f k c = .ok (t, #[.docChanged]))
    (base : if Undo.continues s.undo.group s.buf.cur (f s.buf).cur k s.nowMs 1000 &&
        s.cur.layout.separators.values == t.cur.layout.separators.values &&
        s.cur.layout.finalNewline == t.cur.layout.finalNewline &&
        s.cur.layout.crlf == t.cur.layout.crlf then
      ∃ st, s.undo.past.head? = some st ∧ st.ends = [] ∧
        (st.restore s.buf).lines = start ∧ start.size = s.buf.lines.size
    else start = s.buf.lines) :
    let u := t.doUndo.1
    let r := u.doRedo.1
    let kept (v : State) :=
      v.active = s.active ∧ v.activeGroup = s.activeGroup ∧
      v.other? = s.other? ∧ v.docs.size = s.docs.size ∧
      (∀ i, i ≠ s.active → v.docs[i]? = s.docs[i]?) ∧
      v.board = s.board ∧ s.cur.editGen < v.cur.editGen ∧
      v.cur.fileKey = s.cur.fileKey ∧ v.cur.layout.lines = v.buf.lines ∧
      ∀ old now, s.tabCheck? s.active = some (.passed old) →
        v.tabCheck? v.active ≠ some (.passed now)
    let ends (v : State) :=
      (v.cur.layout.separators.values, v.cur.layout.finalNewline, v.cur.layout.crlf)
    kept t ∧ kept u ∧ kept r ∧ t.buf.lines = (f s.buf).lines ∧
      t.doUndo.2 = #[.docChanged] ∧ u.buf.lines = start ∧ ends u = ends s ∧
      u.doRedo.2 = #[.docChanged] ∧ r.buf.lines = t.buf.lines ∧ ends r = ends t ∧
      (ends s = ends t →
        ∃ st, t.undo.past.head? = some st ∧ st.ends = [] ∧
          (st.restore t.buf).lines = start ∧ start.size = t.buf.lines.size) := by
  obtain ⟨x, back, he, a⟩ := effective s t f k c valid paired ok
  obtain ⟨st, y, redo, head, ls, cuts, tags, next⟩ :=
    undoTarget s t (f s.buf) k _ back x start paired he a base
  obtain ⟨cu, b, ub, ux, cr, d, rl, rt⟩ :=
    historyPair t st y redo (a.valid valid) a.paired head cuts
  have e := a.toAdvance.more b
  have g := e.more d
  refine ⟨⟨a.active, a.side, a.other, a.size, a.rest, a.board, a.gen, a.key, a.paired, a.noPass⟩,
    ⟨e.active, e.side, e.other, e.size, e.rest, e.board, e.gen, e.key, e.paired, e.noPass⟩,
    ⟨g.active, g.side, g.other, g.size, g.rest, g.board, g.gen, g.key, g.paired, g.noPass⟩,
    a.written, cu, ub.trans ls, ?_, cr, rl, ?_, ?_⟩
  · simp only [ux, tags.1, tags.2.1, tags.2.2]
  · simp only [rt.1, rt.2.1, rt.2.2]
  · intro same
    simp only [Prod.mk.injEq] at same
    exact ⟨st, head, (next same).1, ls, (next same).2⟩

/- An accepted saved file with mixed boundaries and a tab on each side. -/
private def window : State :=
  let d := ({ doc := { path := "/work/Main.lean" }, uid := 7 } : EditorDoc).readText "x\r\ny\n"
  let v : DocVerdict := { engine := some (.ready, 0), check := some (.accepted, 0) }
  { docs := #[d, { uid := 8 }], other? := some { docs := #[{ uid := 9 }] },
    board := Board.ofRows #[{ path := "/work/Main.lean", uid := 7, verdict := v }] }

#guard window.tabCheck? 0 matches some (.passed _)
#guard window.tryEdit id matches .ok (_, #[])
#guard
  match window.tryEdit id .other (some [⟨0, 1, .uniform .lf 1, true, false⟩]) with
  | .ok (t, #[.docChanged]) =>
    let u := t.doUndo.1
    let r := u.doRedo.1
    t.cur.editGen == window.cur.editGen + 1 &&
      t.buf.lines == window.buf.lines && t.cur.layout.separators.values == #[.lf, .lf] &&
      u.cur.layout.separators.values == #[.crlf, .lf] &&
      r.cur.layout.separators.values == #[.lf, .lf] &&
      !(t.tabCheck? t.active matches some (.passed _))
  | _ => false

#guard
  match window.tryEdit (·.insertNewline) with
  | .ok (t, #[.docChanged]) =>
    let u := t.doUndo.1
    let r := u.doRedo.1
    t.buf.lines == #["", "x", "y"] && u.buf.lines == window.buf.lines &&
      u.cur.layout.separators.values == #[.crlf, .lf] && r.buf.lines == t.buf.lines &&
      r.cur.layout.separators.values == t.cur.layout.separators.values &&
      !(u.tabCheck? u.active matches some (.passed _)) &&
      !(r.tabCheck? r.active matches some (.passed _))
  | _ => false

#guard
  match window.tryEdit (·.insertChar 'a') .typing with
  | .ok (t, #[.docChanged]) =>
    match t.tryEdit (·.insertChar 'b') .typing with
    | .ok (v, #[.docChanged]) =>
      v.buf.lines == #["abx", "y"] && v.undo.past.length == 1 &&
        v.doUndo.1.buf.lines == window.buf.lines &&
        v.doUndo.1.doRedo.1.buf.lines == v.buf.lines
    | _ => false
  | _ => false

end IdeilProofs.Editor
