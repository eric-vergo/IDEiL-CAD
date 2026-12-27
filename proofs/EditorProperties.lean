/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import IdeilProofs.Core.Undo
import IdeilProofs.Core.Separators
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

end IdeilProofs.Editor
