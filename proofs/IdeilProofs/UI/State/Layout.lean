/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.State.Layout

/-!
# The scroll position of the editor

These are properties of `Ideil.UI.State.scrollByPt`. This function scrolls the active text tab by
whole points, as the editor of VS Code scrolls by pixels:

* The position that it keeps is in normal form. That is the first line shown and the part of a row
  below it, and that part is less than one row high.
* The position is exactly the target, clamped between the top and the top of the last line.
* The first line shown is a line of the buffer.

The statements are about the GUI with pixel chrome (`pixelScroll`), when the active tab is one of
the open tabs and hides no lines (`State.folded`). This module does not cover the scroll of the
terminal by whole rows, or that of a tab with folded lines.

## Main statements

* `IdeilProofs.UI.State.Layout.scrollByPt_normal`: after a scroll, the position is in normal form,
  and it is the clamped target.
-/

namespace IdeilProofs.UI.State.Layout

open Ideil.UI

/-- Moving the scroll position changes only the active document's line, the row of its group and part
of a row. -/
private theorem doc_setScrollPos (s : State) (ha : s.active < s.docs.size) (l u : Nat) :
    (s.setScrollPos l u).cur = { s.cur with
      scrollLine := l, scrollRow := if l = s.cur.scrollLine then s.cur.scrollRow else 0,
      scrollSub := u } := by
  simp [State.setScrollPos, State.modifyDoc, State.cur, Array.getD, ha, Array.getElem_modify_self]

/-- Moving the scroll position keeps the row height. -/
private theorem rowHund_setScrollPos (s : State) (l u : Nat) :
    (s.setScrollPos l u).rowHund = s.rowHund := rfl

/-- Take an active tab that is one of the open tabs, that hides no lines, and that scrolls by points
(`pixelScroll`). That is the GUI with pixel chrome, and a text, diff or Markdown preview tab. After
a scroll by `d` points, these are true:

* the part of a row below the first line shown is less than one row high;
* the first line shown is a line of the buffer;
* the position is the old position moved by `d` points, clamped to the top and to the top of the
  last line.

The position (`scrollPos`) is the lines times the row height, plus that part, in hundredths of a
point. -/
theorem scrollByPt_normal (s : State) (d : Int) (ha : s.active < s.docs.size)
    (hp : s.pixelScroll = true) (hf : s.cur.fold.map.isEmpty = true) :
    let s' := s.scrollByPt d
    s'.scrollSub < s'.rowHund ∧ s'.scrollLine ≤ s.buf.lineCount - 1 ∧
      s'.scrollPos = min ((s.buf.lineCount - min s.buf.lineCount 1) * s.rowHund)
        (Int.toNat (Int.ofNat s.scrollPos + d * 100)) := by
  intro s'
  have hrh : 1 ≤ s.rowHund := by simp only [State.rowHund]; omega
  generalize hP : (min ((s.buf.lineCount - min s.buf.lineCount 1) * s.rowHund)
    (Int.toNat (Int.ofNat s.scrollPos + d * 100))) = P
  have hs' : s' = s.setScrollPos (P / s.rowHund) (P % s.rowHund) := by
    simp only [s', State.scrollByPt, State.folded, EditorDoc.lastTopRow, hp, hf, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    exact congrArg (fun p => s.setScrollPos (p / s.rowHund) (p % s.rowHund)) hP
  have hPle : P ≤ (s.buf.lineCount - min s.buf.lineCount 1) * s.rowHund := by
    rw [← hP]; exact Nat.min_le_left _ _
  have hdiv : P / s.rowHund ≤ s.buf.lineCount - min s.buf.lineCount 1 :=
    (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by
      have := Nat.mul_comm (s.buf.lineCount - min s.buf.lineCount 1) s.rowHund; omega)
  rw [hs']
  simp only [State.scrollSub, State.scrollLine, State.scrollPos, EditorDoc.topRow,
    doc_setScrollPos s ha, rowHund_setScrollPos, hf, ↓reduceIte]
  refine ⟨Nat.mod_lt _ (by omega), by omega, ?_⟩
  rw [Nat.mul_comm]; exact Nat.div_add_mod P s.rowHund

-- The statement is not vacuous: a state with pixel chrome (rows of 22 points) and one text tab
-- of three lines meets its hypotheses, and 30 points down is the second line, 8 points into it
-- (evaluated).
#guard
  let s : State := { docs := #[{ buf := Ideil.Core.Buffer.ofString "a\nb\nc" }],
                     pxGeom := some { winW := 800, winH := 600, cellW := 900, cellH := 2200 } }
  let s' := s.scrollByPt 30
  decide (s.active < s.docs.size) && s.pixelScroll && s'.scrollLine == 1 && s'.scrollSub == 800

end IdeilProofs.UI.State.Layout
