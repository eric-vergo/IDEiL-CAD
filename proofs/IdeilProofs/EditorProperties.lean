/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import CadView.Cad.SeveralReport
import Ideil.Engine.Protocol
import Ideil.UI.Form.TextField
import Ideil.UI.Reduce
import Ideil.UI.RunTrust
import IdeilProofs.UI.State.TabCheck

/-!
# Tab state, text fields and messages

These properties concern the state that the editor displays or sends. A tab check uses the saved
input of that tab. A form field has its own selection and undo history.

## Main statements

* `tickInput`, `dirtyClose` and `trustReply` specify the tab, dialog and trust state.
* `fieldReplacement` and `fieldDelete` give the resulting text and the effect of undo and redo.
* `tokenWidth` and `tokenRoundTrip` cover the packed representation of semantic tokens.
* `sumDisclaimer` places the warning about a sum of bounds on the first line of the message.
-/

namespace IdeilProofs.Editor

open Ideil.Core Ideil.UI Ideil.Engine Ideil.Engine.Protocol

/-! ### Save acknowledgments -/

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

/-- An old serial cannot clear a newer pending request, even after more tab events.
This concerns the event function alone. It requires no concurrency in the save command. -/
private theorem oldCompletion (t : Document.SavedTab) (es : List Document.SavedTab.Event)
    (k : Document.TabKey) (n : Nat) (ok : Bool) (h : n < t.serial) :
    let u := es.foldl Document.SavedTab.step t
    u.step (.finish k n ok) = u := by
  induction es generalizing t with
  | nil =>
    simp [Document.SavedTab.step, Nat.ne_of_lt h]
  | cons e es ih => exact ih (t.step e) (Nat.lt_of_lt_of_le h (serialMono t e))

/-- A completion event cannot overwrite a newer buffer, its final newline or its current
layout with the frozen image. This does not establish that a save occurred. -/
private theorem liveSave (t : Document.SavedTab) (k : Document.TabKey) (n : Nat) (ok : Bool) :
    let u := t.step (.finish k n ok)
    u.buf = t.buf ∧ u.finalNewline = t.finalNewline ∧ u.file.current = t.file.current := by
  simp only [Document.SavedTab.step]
  split
  · split
    · exact ⟨rfl, rfl, rfl⟩
    · cases ok <;> exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

/-! ### Tabs and trust -/

private theorem checkedLines {a b : Array String} (h : sameLines a b) : a = b := by
  simp only [sameLines, withPtrEq, Bool.and_eq_true, beq_iff_eq, Nat.all_eq_finRange_all,
    List.all_eq_true] at h
  refine Array.ext h.1 fun i hi hj => ?_
  simpa [getElem!_pos, hj] using h.2 ⟨i, hi⟩ (List.mem_finRange _)

/-- A tick on different text, on a different final newline or with an unsettled save is impossible.
This concerns the editor's saved input. It does not verify the file on disk. -/
theorem tickInput (s : State) (i : Nat) (route : String)
    (h : s.tabCheck? i = some (.passed route)) :
    ∃ d t, s.docs[i]? = some d ∧ d.savedTab = some t ∧
      t.pending = none ∧ t.failed = false ∧ t.byteDirty = false ∧
      d.buf.lines = t.buf.lines ∧ d.doc.finalNewline = t.finalNewline ∧
      d.doc.leanDiffers = false ∧ d.conflictFound = none := by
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

/-- A request to close a dirty writable tab opens the question for that tab. It cannot silently
discard the tab, ignore the request or switch the active tab. The answer is a separate event. -/
theorem dirtyClose (s : State) (i : Nat) (d : EditorDoc) (hd : s.docs[i]? = some d)
    (h : d.doc.dirty = true) (w : d.readOnly = false) :
    let r := s.closeTab i
    r.1.docs = s.docs ∧ r.1.other? = s.other? ∧ r.1.active = s.active ∧ r.2 = #[] ∧
      r.1.mode = .confirmClose i ∧ r.1.dialog? = some (State.closeDialogFor d.tabName) := by
  simp only [State.closeTab, hd, h, w, Bool.not_false, Bool.and_self, ↓reduceIte,
    State.openDialog]
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl, trivial, rfl, rfl⟩

/-- A trust reply updates each matching request. A stale file reply cannot change the editor
unless it also matches the root. This rules out both lost replies and replies for the wrong
file or read location. It says nothing about the subject's trust level. -/
theorem trustReply (s : State) (i : TrustInfo) :
    let r := s.trustCheckedMsg i
    (i.path = s.trust.rootAsked → r.1.trust.root? = some i) ∧
    (i.path = s.trust.docAsked → (i.readAt? == s.trust.docAt) = true →
      r.1.trust.doc? = some i) ∧
    (i.path ≠ s.trust.rootAsked →
      (i.path ≠ s.trust.docAsked ∨ (i.readAt? == s.trust.docAt) = false) → r = (s, #[])) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hr
    simp [State.trustCheckedMsg, hr] <;> split <;> rfl
  · intro hd he
    cases hr : (i.path == s.trust.rootAsked) <;>
      simp only [State.trustCheckedMsg, hr, Bool.false_eq_true, ↓reduceIte] <;>
      simp [hd, he]
  · intro hr hd
    rcases hd with h | h <;> simp [State.trustCheckedMsg, hr, h]

/-! ### Form fields -/

/-- A replacement outside a typing group splices the permitted text into the selected range.
When the text changes, it cannot retain a stale redo step or lose the selection on undo.
Redo returns the new text and selection. -/
theorem fieldReplacement (f : TextField) (t : String) :
    let cs := f.text.toList
    let capacity := TextField.limit - min TextField.limit (cs.length - (f.span.2 - f.span.1))
    let new := (TextField.oneLine t).toList.take capacity
    let g := f.replace t
    g.text.toList = cs.take f.span.1 ++ new ++ cs.drop f.span.2 ∧
      (g.text ≠ f.text → g.future = [] ∧ g.undo.snap = f.snap ∧ g.undo.redo.snap = g.snap) := by
  dsimp only
  constructor
  · unfold TextField.replace
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i he
      simpa only [String.toList_ofList] using congrArg String.toList (beq_iff_eq.mp he).symm
    · simp only [String.toList_ofList]
  · intro h
    unfold TextField.replace at *
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at *
    split at h
    · exact (h rfl).elim
    · rename_i hn
      rw [ite_eq_right hn]
      exact ⟨rfl, rfl, rfl⟩

/-- With a plain caret, deletion to a different valid position removes exactly the characters
between them. Undo cannot lose the old text or misplace the caret. It selects the deleted
range, with the other end at the deletion target. Redo restores the edited snapshot. -/
theorem fieldDelete (f : TextField) (i : Nat) (h : f.anchor = f.caret)
    (hc : f.caret ≤ f.text.length) (hi : i ≤ f.text.length) (hne : i ≠ f.caret) :
    let g := f.deleteTo i
    g.text.toList = f.text.toList.take (min f.caret i) ++ f.text.toList.drop (max f.caret i) ∧
      g.future = [] ∧ g.undo.snap = { f.snap with anchor := i } ∧ g.undo.redo.snap = g.snap := by
  have del : f.deleteTo i = { f with anchor := i }.replace "" := by
    simp [TextField.deleteTo, TextField.hasSelection, h, Nat.min_eq_left hi]
  have step := fieldReplacement { f with anchor := i } ""
  have changed : (f.deleteTo i).text.toList =
      f.text.toList.take (min f.caret i) ++ f.text.toList.drop (max f.caret i) := by
    rw [del]
    simpa [TextField.span, show (TextField.oneLine "").toList = [] from rfl] using step.1
  have different : (f.deleteTo i).text ≠ f.text := by
    intro eq
    rw [eq] at changed
    have size := congrArg List.length changed
    simp only [List.length_take, List.length_drop, List.length_append, String.length_toList] at size
    omega
  refine ⟨changed, ?_⟩
  rw [del] at different ⊢
  exact step.2 different

/-! ### Semantic tokens -/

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

/-- A dropped or extra number in a wire token would break the four-number stride.
This size law includes the empty token array. -/
theorem tokenWidth (t : Tokens) : (WireTokens.ofTokens t).data.size = 4 * t.tokens.size := by
  obtain ⟨ts, _, _, _⟩ := t
  exact (packed ts).1

/-- The wire conversion cannot lose a token, its kind or a field of the coverage record.
This concerns the in-memory conversion, before any message is encoded. -/
theorem tokenRoundTrip (t : Tokens) : (WireTokens.ofTokens t).toTokens = t := by
  obtain ⟨ts, v, n, c⟩ := t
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

/-! ### The sum of the volumes of several bodies -/

open CadView.Cad

private theorem toldAdded (r : BodyRow) : r.told.added = r.added := by
  unfold BodyRow.told
  repeat' split
  all_goals rfl

private theorem volumeDisclaimer (rows : Array BodyRow) (m : Meets) (a : VolumeBounds)
    (hs : 1 < rows.size) (hb : (total rows m).told.bounds = .found a true) :
    ∃ before after, (total rows m).told.volume =
      before ++ "computed bounds, not proved" ++ after := by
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
    simp [BodyRow.volume, BodyRow.forDisplay, hb, ha, hv, hw, str]
    exact ⟨boundsNumbers a ++ ", ", suffix ++ (if r.why = "" then "" else " (" ++ r.why ++ ")"),
      by simp only [String.append_assoc]⟩
  | some p =>
    obtain ⟨l, v⟩ := p
    simp [BodyRow.volume, BodyRow.forDisplay, hb, ha, hv, hw, str]
    split
    · exact ⟨boundsNumbers a ++ ", ", suffix, String.append_assoc.symm⟩
    · exact ⟨valueText l v ++ " (" ++ boundsNumbers a ++ ", ", suffix ++ ")",
        by simp only [String.append_assoc]⟩

/-- If the total for several bodies shows confirmed bounds, the first line must say that the
sum is unproved. The sum cannot silently inherit the label of one body in place of this warning.
The statement concerns the presence of the warning, not every other word on that line. -/
theorem sumDisclaimer (rows : Array BodyRow) (m : Meets) (a : VolumeBounds) (hs : 1 < rows.size)
    (hb : (total rows m).told.bounds = .found a true) :
    ∃ pre post, totalText rows m = pre ++ "computed bounds, not proved" ++ post := by
  obtain ⟨p, q, h⟩ := volumeDisclaimer rows m a hs hb
  have hn : (total rows m).told.hasNumber = true := by simp [BodyRow.hasNumber, hb]
  refine ⟨CadView.Cad.count rows.size "body" "bodies" ++ ", volume " ++ p, q, ?_⟩
  simp [totalText, hn, h, show ∀ s : String, toString s = s from fun _ => rfl,
    String.append_assoc]

/-! ### Inputs that satisfy the hypotheses -/

private def sample : State :=
  let d := ({ doc := { path := "/work/Main.lean" }, uid := 7 } : EditorDoc).readText "x\r\ny\n"
  let v : DocVerdict := { engine := some (.ready, 0), check := some (.accepted, 0) }
  { docs := #[d], board := Board.ofRows #[{ path := "/work/Main.lean", uid := 7, verdict := v }] }

#guard sample.tabCheck? 0 matches some (.passed _)
#guard sample.cur.recheckAccepted (sample.verdictOf sample.cur)
#guard sample.trust.rootAsked != "/old" && sample.trust.docAsked != "/old"
#guard ((TextField.ofText "2").replace "0").text != "2"
#guard !((TextField.ofText "xy").goTo 1).hasSelection

private def inserted := (sample.plainKey .enter).1

#guard inserted.docs[0]?.any fun d => d.doc.dirty && !d.readOnly
#guard inserted.cur.savedTab.any fun t =>
  match t.freeze with
  | .error _ => false
  | .ok r => (t.step (.start r)).serial > t.serial

private def row (name : String) : BodyRow :=
  { name,
    bounds := .found { lo := 1, hi := 2, cells := 1, reached := false, about := .recipe } true }

#guard (total #[row "a", row "b"] (.apart .exact)).told.bounds matches .found _ true

end IdeilProofs.Editor
