/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.State.Layout

/-!
# The scroll position of the editor and the rows of the side bar

The first properties are those of `Ideil.UI.State.scrollByPt`. This function scrolls the active text
tab by whole points, as the editor of VS Code scrolls by pixels:

* The position that it keeps is in normal form. That is the first line shown and the part of a row
  below it, and that part is less than one row high.
* The position is exactly the target, clamped between the top and the top of the last line.
* The first line shown is a line of the buffer.

The statements are about the GUI with pixel chrome (`pixelScroll`), when the active tab is one of
the open tabs and hides no lines (`State.folded`). This module does not cover the scroll of the
terminal by whole rows, or that of a tab with folded lines.

The last property is about `Ideil.UI.rowsWithin`, the number of rows of the file tree that fit above
the OUTLINE section. It is calculated with each layout, and it stops at the first row that does not
fit.

## Main statements

* `IdeilProofs.UI.State.Layout.scrollByPt_normal`: after a scroll, the position is in normal form,
  and it is the clamped target.
* `IdeilProofs.UI.State.Layout.rowsWithin_eq`: the number of rows that fit is the one that a look
  at every row gives.
-/

namespace IdeilProofs.UI.State.Layout

open Ideil.UI

/-- Moving the scroll position changes only the active document's line, the row of its group and
part of a row. -/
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

/-- The rows that fit from `y` to `t`, from row `k` on, with a look at each of `fuel` rows, also
after the first one that does not fit: their number plus `k`. -/
def rowsWithinPlain (h : Nat → Nat) (t fuel k y : Nat) : Nat :=
  ((List.range' k fuel).foldl (fun (s : Nat × Nat × Bool) i =>
    if s.2.2 then (s.1, s.2.1, true) else
    if s.2.1 + h i ≤ t then (s.1 + 1, s.2.1 + h i, false) else (s.1, s.2.1, true))
    (k, y, false)).1

/-- After the first row that does not fit, no row counts. -/
private theorem foldl_stopped (h : Nat → Nat) (t : Nat) (l : List Nat) (n y : Nat) :
    (l.foldl (fun (s : Nat × Nat × Bool) i =>
      if s.2.2 then (s.1, s.2.1, true) else
      if s.2.1 + h i ≤ t then (s.1 + 1, s.2.1 + h i, false) else (s.1, s.2.1, true))
      (n, y, true)).1 = n := by
  induction l with
  | nil => rfl
  | cons i l ih => simpa using ih

/-- `rowsWithin`, which stops at the first row that does not fit, gives for any heights the number
that a look at every row gives. -/
theorem rowsWithin_eq (h : Nat → Nat) (t fuel k y : Nat) :
    rowsWithin h t fuel k y = rowsWithinPlain h t fuel k y := by
  unfold rowsWithinPlain
  induction fuel generalizing k y with
  | zero => rfl
  | succ fuel ih =>
    rw [rowsWithin, List.range'_succ, List.foldl_cons]
    by_cases hy : y + h k ≤ t
    · simp only [hy, ite_true, Bool.false_eq_true, ite_false]
      exact ih _ _
    · simp only [hy, ite_false, Bool.false_eq_true]
      exact (foldl_stopped h t _ k y).symm

-- Not vacuous: three rows of 22 fit in 70, and a tall second row leaves room for the first only.
#guard rowsWithin (fun _ => 22) 70 400 0 0 == 3
#guard rowsWithin (fun k => if k == 1 then 60 else 22) 70 400 0 0 == 1

end IdeilProofs.UI.State.Layout
