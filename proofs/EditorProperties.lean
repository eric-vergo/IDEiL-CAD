/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import IdeilProofs.Core.Undo
import IdeilProofs.Core.Document
import IdeilProofs.UI.State.TabCheck
import Ideil.UI.Reduce
import Ideil.UI.RunTrust
import Ideil.UI.Form.TextField
import Ideil.Engine.Protocol
import CadView.Cad.SeveralReport

/-!
# Editor and CAD properties

The text, line ends, and history of the buffer form separate inputs to an undo.
The publication checks use the identity and serial of a saved tab.
The check of a tab uses the current verdict of the editor.
-/

namespace IdeilProofs.Editor

open Ideil.Core Ideil.UI Ideil.Engine Ideil.Engine.Protocol
open IdeilProofs.Core.Separators

/-- Reversing an accepted edit restores the lines and every physical boundary. -/
private def LayoutInverse : Prop :=
  ∀ (x y : Document.Layout) (ls : Array String) (cs back : List EndChange),
    x.editEnds ls cs = some (y, back) →
      ∃ z redo, y.editEnds x.lines back = some (z, redo) ∧
        z.lines = x.lines ∧ Same z.endings x.endings

/-- Pairing the physical inverse with the redo stack keeps that inverse and restores the
pre-undo lines and boundaries, even when the step alone exceeds the history budget. -/
def PairedRedo : Prop :=
  ∀ (u v : Undo) (b c : Buffer) (st : UndoStep) (x y : Document.Layout) (back : List EndChange),
    u.past.head? = some st → u.undo b = some (v, c) → x.lines = b.lines →
    x.editEnds c.lines st.ends = some (y, back) →
      let w := v.pair back true
      ∃ next r z redo, w.future.head?.map UndoStep.ends = some back ∧
        w.redo c = some (next, r) ∧ r = b.setCursor st.after ∧
        y.editEnds r.lines back = some (z, redo) ∧ Same z.endings x.endings

/-- An older serial stays obsolete across every sequence of events in one tab. -/
def OldCompletion : Prop :=
  ∀ (t : Document.SavedTab) (es : List Document.SavedTab.Event)
    (k : Document.TabKey) (n : Nat) (ok : Bool), n < t.serial →
      let u := es.foldl Document.SavedTab.step t
      u.step (.finish k n ok) = u

/-- Completing a save never changes the live buffer or its physical layout. -/
def LiveSave : Prop :=
  ∀ (t : Document.SavedTab) (k : Document.TabKey) (n : Nat) (ok : Bool),
    let u := t.step (.finish k n ok)
    u.buf = t.buf ∧ u.finalNewline = t.finalNewline ∧ u.file.current = t.file.current

/-- A double tick requires a settled saved tab with precisely the visible lines and EOF flag. -/
def TickInput : Prop :=
  ∀ (s : State) (i : Nat) (route : String), s.tabCheck? i = some (.passed route) →
    ∃ d t, s.docs[i]? = some d ∧ d.savedTab = some t ∧
      t.pending = none ∧ t.failed = false ∧ t.byteDirty = false ∧
      d.buf.lines = t.buf.lines ∧ d.doc.finalNewline = t.finalNewline ∧
      d.doc.leanDiffers = false ∧ d.conflictFound = none

/-- A verdict that supported a tick cannot support even partial acceptance after a text edit. -/
def EditInvalidates : Prop :=
  ∀ (d : EditorDoc) (v : DocVerdict) (b : Buffer), d.recheckAccepted v = true →
    (d.withText b).judgedAccepted v = false ∧ (d.withText b).recheckAccepted v = false

/-- Closing a dirty writable tab keeps every tab in place and issues no commands. -/
def DirtyClose : Prop :=
  ∀ (s : State) (i : Nat) (d : EditorDoc), s.docs[i]? = some d →
    d.doc.dirty = true → d.readOnly = false →
    (s.closeTab i).1.docs = s.docs ∧ (s.closeTab i).2 = #[]

/-- A trust reply that matches neither the root nor the file request is a complete no-op. -/
def TrustReply : Prop :=
  ∀ (s : State) (i : TrustInfo), i.path ≠ s.trust.rootAsked →
    (i.path ≠ s.trust.docAsked ∨ (i.readAt? == s.trust.docAt) = false) →
    s.trustCheckedMsg i = (s, #[])

/-- A non-typing replacement that changes a field clears redo. Undo restores the selection and
text, and redo then restores the replacement and its selection. -/
def FieldReplacement : Prop :=
  ∀ (f : TextField) (t : String), (f.replace t).text ≠ f.text →
    let g := f.replace t
    g.future = [] ∧ g.undo.snap = f.snap ∧ g.undo.redo.snap = g.snap

/-- The packed wire representation preserves all tokens and coverage information. -/
def TokenRoundTrip : Prop :=
  ∀ t : Tokens, (WireTokens.ofTokens t).toTokens = t

open CadView.Cad

/-- In a total of multiple bodies a displayed confirmed interval always carries an explicit
disclaimer. The optional text after it describes the precision of the recipe. -/
def SumDisclaimer : Prop :=
  ∀ (rows : Array BodyRow) (m : Meets) (a : VolumeBounds), 1 < rows.size →
    (total rows m).told.bounds = .found a true →
    ∃ before after, (total rows m).told.volume =
      before ++ "computed bounds, not proved" ++ after

private theorem layoutInverse : LayoutInverse := by
  intro x y ls cs back h
  obtain ⟨_, _, z, redo, hz, lines, ends, _⟩ := Core.Document.edit x y ls cs back h
  exact ⟨z, redo, hz, lines, ends⟩

/-- The undo and the paired redo restore the buffer and its physical boundaries. -/
theorem pairedRedo : PairedRedo := by
  intro u v b c st x y back hs hu hl hx
  obtain ⟨z, redo, h, _, same⟩ := layoutInverse x y c.lines st.ends back hx
  rw [hl] at h
  unfold Undo.undo at hu
  split at hu
  · contradiction
  · rename_i t tail hp
    rw [hp] at hs
    obtain rfl : t = st := Option.some.inj hs
    simp only [Option.some.injEq, Prod.mk.injEq] at hu
    obtain ⟨rfl, rfl⟩ := hu
    let p := b.setCursor t.after
    have he : (t.reverse b p.cursor p.goalCol t.after).restore (t.restore b) = p := by
      have hr := Core.Undo.restore_reverse t b p.cursor p.goalCol t.after
      simp only [UndoStep.restore, UndoStep.reverse] at hr
      simp only [UndoStep.restore, UndoStep.reverse, hr, p, Buffer.setCursor,
        Buffer.mk.injEq, true_and]
      exact Subsingleton.elim _ _
    cases back with
    | nil => exact ⟨_, p, z, redo, rfl, congrArg (fun b => some (_, b)) he, rfl, h, same⟩
    | cons a as =>
      refine ⟨_, p, z, redo, ?_, congrArg (fun b => some (_, b)) he, rfl, h, same⟩
      change some ((a :: as) ++ []) = _
      simp

private theorem serialMono (t : Document.SavedTab) (e : Document.SavedTab.Event) :
    t.serial ≤ (t.step e).serial := by
  cases e <;> simp [Document.SavedTab.step]
  all_goals split
  · rename_i h
    rw [h.2.1]
    exact Nat.le_succ _
  · exact Nat.le_refl _
  · split <;> exact Nat.le_refl _
  · exact Nat.le_refl _

/-- Every intervening trace keeps an obsolete completion inert. -/
theorem oldCompletion : OldCompletion := by
  intro t es k n ok h
  induction es generalizing t with
  | nil =>
    simp [Document.SavedTab.step, Nat.ne_of_lt h]
  | cons e es ih => exact ih (t.step e) (Nat.lt_of_lt_of_le h (serialMono t e))

/-- Acknowledging a write leaves even a newer live layout untouched. -/
theorem liveSave : LiveSave := by
  intro t k n ok
  simp only [Document.SavedTab.step]
  split
  · split
    · exact ⟨rfl, rfl, rfl⟩
    · cases ok <;> exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

private theorem checkedLines {a b : Array String} (h : sameLines a b) : a = b := by
  simp only [sameLines, withPtrEq, Bool.and_eq_true, beq_iff_eq, Nat.all_eq_finRange_all,
    List.all_eq_true] at h
  refine Array.ext h.1 fun i hi hj => ?_
  simpa [getElem!_pos, hj] using h.2 ⟨i, hi⟩ (List.mem_finRange _)

/-- The saved input that a displayed double tick requires. -/
theorem tickInput : TickInput := by
  intro s i route h
  obtain ⟨d, hd, _, _, ha, _⟩ := UI.State.TabCheck.tabCheck?_passed h
  simp only [EditorDoc.recheckAccepted, DocVerdict.recheckAccepted, DocVerdict.checkAccepts,
    Bool.and_eq_true, Bool.not_eq_true'] at ha
  have hex := ha.2.2.1
  cases ht : d.savedTab with
  | none => simp [EditorDoc.checkSource?, ht] at hex
  | some t =>
    simp [EditorDoc.checkSource?, ht, guard, Document.SavedTab.settledClean, and_assoc] at hex
    split at hex
    · rename_i good
      refine ⟨d, t, hd, ht, ?_, ?_, ?_, checkedLines ?_, ?_, ?_, ?_⟩ <;> grind
    · contradiction

/-- A new edit excludes a previous acceptance, including as partial evidence. -/
theorem editInvalidates : EditInvalidates := by
  intro d v b h
  have hv := UI.State.TabCheck.engine_of_finishedAt
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).1
  have hh : v.finishedAt (d.editGen + 1) = false := by
    cases he : v.finishedAt (d.editGen + 1)
    · rfl
    · have hn := UI.State.TabCheck.engine_of_finishedAt he
      rw [hv] at hn
      simp at hn
  simp only [EditorDoc.judgedAccepted, EditorDoc.recheckAccepted, DocVerdict.judgedAccepted,
    DocVerdict.recheckAccepted, EditorDoc.withText, hh, Bool.false_and, Bool.and_false, and_self]

/-- A dirty close can show a question without losing any tab. -/
theorem dirtyClose : DirtyClose := by
  intro s i d hd h w
  simp only [State.closeTab, hd, h, w, Bool.not_false, Bool.and_self, ↓reduceIte,
    State.openDialog]
  repeat' split
  all_goals exact ⟨rfl, trivial⟩

/-- The reducer completely ignores mismatched trust replies. -/
theorem trustReply : TrustReply := by
  intro s i hr hd
  rcases hd with h | h <;> simp [State.trustCheckedMsg, hr, h]

/-- Replacing the selected text in a form records a complete undo step. -/
theorem fieldReplacement : FieldReplacement := by
  intro f t h
  unfold TextField.replace at *
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at *
  split at h
  · exact (h rfl).elim
  · rename_i hn
    rw [ite_eq_right hn]
    exact ⟨rfl, rfl, rfl⟩

private theorem byPush (P : Array Token → Prop) (empty : P #[])
    (push : ∀ xs x, P xs → P (xs.push x)) (ts : Array Token) : P ts := by
  obtain ⟨xs⟩ := ts
  rw [← List.reverse_reverse xs]
  generalize xs.reverse = ys
  induction ys with
  | nil => exact empty
  | cons x xs ih =>
    rw [List.reverse_cons]
    simpa [Array.push, List.concat_eq_append] using push (Array.mk xs.reverse) x ih

private theorem packed (ts : Array Token) :
    let a := (WireTokens.ofTokens ⟨ts, 0, 0, false⟩).data
    a.size = 4 * ts.size ∧ ∀ i (h : i < ts.size),
      a[4 * i]! = ts[i].line ∧ a[4 * i + 1]! = ts[i].col ∧
      a[4 * i + 2]! = ts[i].len ∧ a[4 * i + 3]! = TokenKind.idx ts[i].kind := by
  have read (a : Array Nat) (x j : Nat) (h : j < a.size) : (a.push x)[j]! = a[j]! := by
    simp [getElem!_pos, h, Array.getElem_push, Nat.lt_succ_of_lt h]
  induction ts using byPush with
  | empty => simp [WireTokens.ofTokens]
  | push xs x ih =>
    simp only [WireTokens.ofTokens, Array.mkEmpty, Array.foldl_push', Array.size_push] at *
    obtain ⟨sz, hi⟩ := ih
    constructor
    · omega
    intro i h
    by_cases hl : i < xs.size
    · simp (disch := simp [sz] <;> omega) only [read]
      simp only [Array.getElem_push, dite_eq_left hl]
      exact hi i hl
    · have he : i = xs.size := by omega
      subst i
      rw [← sz]
      simp only [getElem!_def, Array.getElem?_push, Array.size_push, Array.getElem_push_eq]
      simp (disch := omega) only [ite_eq_right, ↓reduceIte, and_self]

/-- Unpacking recovers every token field and the metadata that accompanies them. -/
theorem tokenRoundTrip : TokenRoundTrip := by
  rintro ⟨ts, v, n, c⟩
  have hp := packed ts
  simp [WireTokens.ofTokens] at hp
  simp [WireTokens.ofTokens, WireTokens.toTokens, hp.1]
  apply Array.ext
  · simp
  intro i hi h
  have kind (k : TokenKind) : tokenKinds[TokenKind.idx k]?.getD TokenKind.other = k := by
    have eq (a b : TokenKind) : (a == b) → a = b := by
      cases a <;> cases b <;> intro h <;> first | rfl | contradiction
    cases k <;> apply eq <;> decide +kernel
  obtain ⟨a, b, c, d⟩ := hp.2 i h
  simp [a, b, c, d, kind]

private theorem toldAdded (r : BodyRow) : r.told.added = r.added := by
  unfold BodyRow.told
  repeat' split
  all_goals rfl

/-- Even confirmed terms of a sum do not make its displayed range a proof. -/
theorem sumDisclaimer : SumDisclaimer := by
  intro rows m a hs hb
  have ha : (total rows m).told.added = true := by
    rw [toldAdded]
    cases m with
    | apart => simp [total, hs]
    | _ => simp [total, BodyRow.told] at hb
  have hw : ∃ s, boundsWords { a with about := .loft } true =
      "computed bounds, not proved" ++ s := by
    simp [boundsWords, boundsLabel, LeanKernel.Tight.standing,
      show ∀ s : String, toString s = s from fun _ => rfl]
    split
    · exact ⟨", for a recipe marked " ++ toString a.mark, by simp [← String.append_assoc]⟩
    · split
      · exact ⟨", for a recipe that can hold rounded numbers", by simp⟩
      · exact ⟨"", by simp⟩
  obtain ⟨suffix, hw⟩ := hw
  generalize (total rows m).told = r at *
  have str (s : String) : toString s = s := rfl
  cases hv : r.value? with
  | none =>
    simp [BodyRow.volume, hb, ha, hv, hw, str]
    exact ⟨boundsNumbers a ++ ", ", suffix ++ (if r.why = "" then "" else " (" ++ r.why ++ ")"),
      by simp only [String.append_assoc]⟩
  | some p =>
    obtain ⟨l, v⟩ := p
    simp [BodyRow.volume, hb, ha, hv, hw, str]
    split
    · exact ⟨boundsNumbers a ++ ", ", suffix, String.append_assoc.symm⟩
    · exact ⟨valueText l v ++ " (" ++ boundsNumbers a ++ ", ", suffix ++ ")",
        by simp only [String.append_assoc]⟩

/- Examples of inputs satisfying the hypotheses. -/

private def sample : State :=
  let d := ({ doc := { path := "/work/Main.lean" }, uid := 7 } : EditorDoc).readText "x\r\ny\n"
  let v : DocVerdict := { engine := some (.ready, 0), check := some (.accepted, 0) }
  { docs := #[d], board := Board.ofRows #[{ path := "/work/Main.lean", uid := 7, verdict := v }] }

#guard sample.tabCheck? 0 matches some (.passed _)
#guard sample.cur.recheckAccepted (sample.verdictOf sample.cur)
#guard sample.trust.rootAsked != "/old" && sample.trust.docAsked != "/old"
#guard ((TextField.ofText "2").replace "0").text != "2"

private def inserted := (sample.plainKey .enter).1

#guard inserted.docs[0]?.any fun d => d.doc.dirty && !d.readOnly
#guard inserted.cur.savedTab.any fun t =>
  match t.freeze with
  | .error _ => false
  | .ok r => (t.step (.start r)).serial > t.serial
#guard inserted.undo.past.head?.any fun st =>
  !st.ends.isEmpty && (inserted.undo.undo inserted.buf).any fun (_, b) =>
    (inserted.cur.layout.editEnds b.lines st.ends).any fun (_, back) => !back.isEmpty

private def row (name : String) : BodyRow :=
  { name,
    bounds := .found { lo := 1, hi := 2, cells := 1, reached := false, about := .recipe } true }

#guard (total #[row "a", row "b"] (.apart .exact)).told.bounds matches .found _ true

end IdeilProofs.Editor
