/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import IdeilProofs.Core.Undo
import IdeilProofs.Core.Document
import IdeilProofs.UI.State.TabCheck
import Ideil.UI.Reduce

namespace IdeilProofs.Editor

open Ideil.Core Ideil.UI

/-- A changed input cannot silently succeed as a no-op or keep the previous pass. -/
def EditInvalidates : Prop :=
  ∀ (s : State) (f : Buffer → Buffer) (k : EditKind) (c : Option (List EndChange))
    (x : Document.Layout) (back : List EndChange),
    s.active < s.docs.size → s.cur.layout.lines = s.buf.lines → s.readOnly = false →
    s.cur.layout.editEnds (f s.buf).lines (s.editCuts (f s.buf) c) = some (x, back) →
    (s.buf.lines ≠ x.lines ∨ s.cur.layout.separators.values ≠ x.separators.values ∨
      s.cur.layout.finalNewline ≠ x.finalNewline ∨ s.cur.layout.crlf ≠ x.crlf) →
    ∃ t, s.tryEdit f k c = .ok (t, #[.docChanged]) ∧
      t.buf.lines = (f s.buf).lines ∧ t.cur.layout.lines = t.buf.lines ∧
      t.cur.layout.separators.values = x.separators.values ∧
      t.cur.layout.finalNewline = x.finalNewline ∧ t.cur.layout.crlf = x.crlf ∧
      t.cur.editGen = s.cur.editGen + 1 ∧
      ∀ r r', s.tabCheck? s.active = some (.passed r) →
        t.tabCheck? t.active ≠ some (.passed r')

/-- A valid top step must undo, and the resulting redo must restore the edited lines,
physical boundaries, EOF and preference, even when showing the change moves the caret. -/
def PairedRedo : Prop :=
  ∀ (s : State) (st : UndoStep) (x : Document.Layout) (back : List EndChange),
    s.active < s.docs.size → s.cur.layout.lines = s.buf.lines →
    s.undo.past.head? = some st →
    s.cur.layout.editEnds (st.restore s.buf).lines st.ends = some (x, back) →
    let u := s.doUndo.1
    let r := u.doRedo.1
    s.doUndo.2 = #[.docChanged] ∧ u.buf.lines = (st.restore s.buf).lines ∧
      u.cur.layout = x ∧ u.doRedo.2 = #[.docChanged] ∧
      r.buf.lines = s.buf.lines ∧ r.cur.layout.lines = r.buf.lines ∧
      r.cur.layout.separators.values = s.cur.layout.separators.values ∧
      r.cur.layout.finalNewline = s.cur.layout.finalNewline ∧
      r.cur.layout.crlf = s.cur.layout.crlf

/-- Undo restores the start of the current group, or this edit's input when it starts a
group. Redo restores the edit. No command may touch a neighbour or revive the original pass.
A continuation must start with the group's inverse in the history. Only edits without a
physical change can continue a group. -/
def EditUndoRedo : Prop :=
  ∀ (s t : State) (f : Buffer → Buffer) (k : EditKind) (c : Option (List EndChange))
    (start : Array String),
    s.active < s.docs.size → s.cur.layout.lines = s.buf.lines →
    s.tryEdit f k c = .ok (t, #[.docChanged]) →
    (if Undo.continues s.undo.group s.buf.cur (f s.buf).cur k s.nowMs 1000 &&
        s.cur.layout.separators.values == t.cur.layout.separators.values &&
        s.cur.layout.finalNewline == t.cur.layout.finalNewline &&
        s.cur.layout.crlf == t.cur.layout.crlf then
      ∃ st, s.undo.past.head? = some st ∧ st.ends = [] ∧
        (st.restore s.buf).lines = start ∧ start.size = s.buf.lines.size
    else start = s.buf.lines) →
    let u := t.doUndo.1
    let r := u.doRedo.1
    let kept (v : State) :=
      v.active = s.active ∧ v.activeGroup = s.activeGroup ∧
      v.other? = s.other? ∧ v.docs.size = s.docs.size ∧
      (∀ i, i ≠ s.active → v.docs[i]? = s.docs[i]?) ∧
      v.cur.fileKey = s.cur.fileKey ∧ v.cur.layout.lines = v.buf.lines ∧
      ∀ old now, s.tabCheck? s.active = some (.passed old) →
        v.tabCheck? v.active ≠ some (.passed now)
    let ends (v : State) :=
      (v.cur.layout.separators.values, v.cur.layout.finalNewline, v.cur.layout.crlf)
    kept t ∧ kept u ∧ kept r ∧ t.buf.lines = (f s.buf).lines ∧
      t.doUndo.2 = #[.docChanged] ∧ u.buf.lines = start ∧ ends u = ends s ∧
      u.doRedo.2 = #[.docChanged] ∧ r.buf.lines = t.buf.lines ∧ ends r = ends t

/- An accepted saved file with mixed boundaries and a tab on each side. -/
private def window : State :=
  let d := ({ doc := { path := "/work/Main.lean" }, uid := 7 } : EditorDoc).readText "x\r\ny\n"
  let v : DocVerdict := { engine := some (.ready, 0), check := some (.accepted, 0) }
  { docs := #[d, { uid := 8 }], other? := some { docs := #[{ uid := 9 }] },
    board := Board.ofRows #[{ path := "/work/Main.lean", uid := 7, verdict := v }] }

#guard window.tabCheck? 0 matches some (.passed _)
#guard
  match window.tryEdit (·.insertNewline) with
  | .ok (t, #[.docChanged]) =>
    let u := t.doUndo.1
    let r := u.doRedo.1
    t.buf.lines == #["", "x", "y"] && u.buf.lines == window.buf.lines &&
      u.cur.layout.separators.values == #[.crlf, .lf] && r.buf.lines == t.buf.lines &&
      r.cur.layout.separators.values == t.cur.layout.separators.values &&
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
