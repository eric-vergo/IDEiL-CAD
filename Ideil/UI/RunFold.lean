/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.FoldRanges
import Ideil.UI.Reduce
import Ideil.UI.RowHeaders

/-!
# Folding: the commands and the mouse

`RunFold.handle` makes these commands, as VS Code does:

* **Fold** closes the innermost open range around the caret, and **Unfold** opens the closed one on
  the line of the caret. **Toggle Fold** does the one or the other.
* **Fold All** and **Unfold All** close and open every range.

In a tab shown as rows, the same commands work on the rows: the row of the caret, or all rows.
**Lean Text / Rows** changes between the two views of the file.

The ranges are read from the text when a command needs them (`FoldRanges.ranges`). Only the closed
ones are kept (`Folding.folds`).

`State.foldMouse` takes a press on the chevron of the gutter, on the mark `⋯` after the head of a
closed fold, and on the header of a row. `State.headerKey` takes the keys of the header.
-/

namespace Ideil.UI

open Ideil.Core Ideil.Term

namespace State

/-- The ranges that the active tab can fold. -/
def foldRanges (s : State) : Array FoldRanges.Range :=
  FoldRanges.ranges s.cur.lang s.buf.lines s.cur.symbols

/-- `s` with `folds` as its closed folds, sorted by head. A caret that would be hidden goes to the
end of the head line, as in VS Code, and the selection goes away. -/
def setFolds (s : State) (folds : Array FoldRanges.Range) : State :=
  let folds := folds.qsort fun a b => a.1 < b.1
  let s := s.modifyFold fun f => ({ f with folds, parked? := none } : Folding).remap
  if !s.caretHidden then s else
  let l := s.cur.fold.map.owner s.buf.cur.line
  s.modifyDoc fun d =>
    { d with buf := d.buf.setCursor ⟨l, (d.buf.getLine l).length⟩, anchor := none,
             undo := d.undo.breakGroup }

/-- `s` with the innermost open range around line `l` closed. -/
def foldAt (s : State) (l : Nat) : State :=
  let closed := s.cur.fold.folds
  match ((FoldRanges.around s.foldRanges l).filter fun r => !closed.any (·.1 == r.1)).back? with
  | some r => s.setFolds (closed.push r)
  | none => s

/-- `s` with the closed fold whose head is line `l` open. -/
def unfoldAt (s : State) (l : Nat) : State :=
  s.setFolds (s.cur.fold.folds.filter (·.1 != l))

/-- True if a closed fold has its head at line `l`. -/
def foldedAt (s : State) (l : Nat) : Bool := s.cur.fold.folds.any (·.1 == l)

/-- What the gutter shows for folding at line `l`: `some true` for a closed fold, `some false` for
the start of a range that can be closed. -/
def chevron? (s : State) (l : Nat) : Option Bool :=
  if s.cur.kind != .text || s.asRows then none
  else if s.foldedAt l then some true
  else if FoldRanges.startsAt s.cur.lang s.buf.lines s.cur.symbols l then some false
  else none

/-- The first cell of the mark `⋯` after line `l`, from the left of the text area, when the line is
the head of a closed fold and the mark is on screen. The mark has three cells. -/
def foldMark? (s : State) (l : Nat) : Option Nat :=
  if s.asRows || !s.folded || !s.foldedAt l then none else
  let len := (s.buf.getLine l).length
  if len < s.scrollCol then none else
  let x := (s.lineMap l).toDisplay len + 1
  if x + 3 ≤ (layout s).text.w then some x else none

/-- A key while the keyboard is with the header of a row (`State.onHeader`): Up and Down go to the
header of the next row, Left closes the row and Right opens it, Enter goes into its code. Esc in the
code goes back to the header, and it ends a selection of rows. Other keys are for `plainKey`, which
changes no text from a header. `none` for a key that is not one of these. -/
def headerKey (s : State) (k : Key) (m : Mods) : Option (State × Array Cmd) := do
  if !s.asRows || s.focus != .editor || s.mode != .normal || m != {} then none
  let i ← s.selectedRow?
  if k == .esc && (s.picksRows || (!s.atHeader && s.selection?.isNone)) then
    return ((s.modifyDoc fun d => { d with abbrev? := none }).selectRow i |>.clearMessage, #[])
  if !s.atHeader then none
  match k with
  | .up => return (s.selectRow (i - 1), #[])
  | .down => return (s.selectRow (min (i + 1) (s.cur.fold.rows.size - 1)), #[])
  | .left => return (s.closeRow i, #[])
  | .right => return ((s.openRow i).revealRow i, #[])
  | .enter => return ((s.enterRow i).revealRow i, #[])
  | _ => none

/-- A left press on something that folds (see the module docstring), or `none`. -/
def foldMouse (s : State) (m : Mouse) : Option (State × Array Cmd) := do
  if s.mode != .normal || s.overlay.isSome || m.kind != .press || m.button != .left ||
    m.mods.ctrl || m.mods.shift || s.cur.kind != .text then none
  let l := layout s
  let region ← l.hit m.col m.row
  if region != .text && region != .gutter then none
  let r := s.textRowOf m
  let r := r - min r l.text.y
  if s.asRows then
    -- (the second press of a double click belongs to the row of the first)
    if let some (i, clicks) := s.headerPress? m then
      return ({ s.clickRow i clicks (m.col, m.row) with focus := .editor, drag := none }, #[])
    let (_, part) ← s.rowPartAt? r
    match part with
    | .block _ => return ({ s with focus := .editor, drag := none }, #[])
    | _ => none
  else
    let (line, part) ← (s.viewRows (r + 1)).rowAt r
    if part != .text then none
    let flip (s : State) : State :=
      { if s.foldedAt line then s.unfoldAt line else s.foldAt line with
        focus := .editor, drag := none }
    if region == .gutter then
      -- the cell between the number and the marker
      if m.col + 2 != l.gutter.x + l.gutter.w || (s.chevron? line).isNone then none
      return (flip s, #[])
    else
      let x ← s.foldMark? line
      if m.col < l.text.x + x || m.col ≥ l.text.x + x + 3 then none
      return (flip s, #[])

/-- True if a press at the cell (`col`, `row`) folds or unfolds something: there the GUI pointer is
a hand. -/
def foldClickable (s : State) (col row : Nat) : Bool :=
  (s.foldMouse { kind := .press, button := .left, col, row }).isSome

end State

namespace RunFold

/-- The commands of this module (see the module docstring). -/
def handle (c : Command) (s : State) : Option (State × Array Cmd) :=
  let on (f : State → State) : Option (State × Array Cmd) :=
    if s.cur.kind != .text then some (s.say "Only text can be folded") else some (f s, #[])
  let row (isOpen : Bool) (s : State) : State :=
    match s.selectedRow? with
    | some i => if isOpen then s.openRow i else s.closeRow i
    | none => s
  let l := s.buf.cur.line
  match c with
  | .fold => on fun s => if s.asRows then row false s else s.foldAt l
  | .unfold => on fun s => if s.asRows then row true s else s.unfoldAt l
  | .toggleFold => on fun s =>
    if s.asRows then row (s.selectedRow?.bind (s.cur.fold.rows[·]?) |>.any (!·.isOpen)) s
    else if s.foldedAt l then s.unfoldAt l else s.foldAt l
  | .foldAll => on fun s => if s.asRows then s.setAllRows false else s.setFolds s.foldRanges
  | .unfoldAll => on fun s => if s.asRows then s.setAllRows true else s.setFolds #[]
  | .toggleRows =>
    if s.cur.kind != .text || s.cur.lang != .lean then
      some (s.say "Only a Lean file can be shown as rows")
    else some (s.setRowMode !s.asRows, #[])
  | _ => none

end RunFold

end Ideil.UI
