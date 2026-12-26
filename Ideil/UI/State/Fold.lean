/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.State.Layout

/-!
# The caret in a tab that hides lines

The rules for the caret and for the rows of the CAD layout (`Folding`):

* A movement never stops in a hidden line, and it opens nothing. At a closed fold it goes to the
  next line on screen, as in VS Code. At a closed row it stands for the row: it is **parked** on the
  line that starts the command (`State.landed`).
* Any other way into a hidden line opens what hides it (`State.revealCaret`): Find, Go to
  Definition, the next problem, Go to Line, undo.
* The keyboard is with the **header** of a row while the caret stands for the row
  (`State.atHeader`): always for a closed row, and for an open one after a press on its header. The
  keys then act on the row, no key changes text, and the painters draw a ring around the header and
  no caret. A press in the code, Enter, or a command that leads to a place brings the caret into the
  code (`State.enterRow`).
* A command that works at the caret changes nothing from a header (`State.atCaret`). An edit that
  has its own places (a replacement, a restored copy, a form) is made as in plain text, and the
  caret stays at its row (`State.stand`).
* A selection has each closed row whole or not at all (`Folding.wholeRows`), and the header of each
  row that it has a part of is marked (`RowView.inSelection`). One that began at a header is a
  selection of rows (`State.picksRows`): Delete removes them, and typed text does not replace them.

`State.setRowMode` shows the tab as rows, or as the plain text of the same document.
-/

namespace Ideil.UI.State

open Ideil.Core Ideil.Term

/-- True if the active tab is a text tab shown as rows. -/
def asRows (s : State) : Bool := s.cur.fold.rowsOn && s.cur.kind == .text

/-- True if the caret is in a hidden line. -/
def caretHidden (s : State) : Bool := s.folded && s.cur.fold.map.hides s.buf.cur.line

/-- The index of the row that has the caret (the selected row), when the tab is shown as rows. -/
def selectedRow? (s : State) : Option Nat :=
  if s.asRows then s.cur.fold.rowIdx? s.buf.cur.line else none

/-- True if the keyboard is with the header of the selected row and not with its code: the caret
stands for the row (`Folding.parked?`), and nothing is selected. -/
def atHeader (s : State) : Bool :=
  s.asRows && s.selection?.isNone && (s.caretHidden || s.cur.fold.parked? == some s.buf.cur)

/-- True if the selection began at a header (`Folding.rowAnchor?`), so that it is one of rows. -/
def picksRows (s : State) : Bool :=
  s.asRows && s.anchor.isSome && s.cur.fold.rowAnchor? == s.anchor && s.selection?.isSome

/-- True if the keyboard is with one header, or with the rows selected from one. -/
def onHeader (s : State) : Bool := s.atHeader || s.picksRows

/-- `s` with the caret at `p`, which stands for its row there, and without a selection. -/
def parkAt (s : State) (p : Pos) : State :=
  let s := (s.setBuf (s.buf.setCursor p)).setAnchor none
  s.modifyFold ({ · with parked? := some s.buf.cur })

/-- `d` with a caret that is in a hidden line standing for its closed row. A fold that hides the
caret opens. -/
def _root_.Ideil.UI.EditorDoc.stand (d : EditorDoc) : EditorDoc :=
  let p := d.buf.cur
  if !d.fold.map.hides p.line then d else
  if !d.fold.rowsOn then { d with fold := d.fold.reveal p.line } else
  match (d.fold.rowIdx? p.line).bind (d.fold.rows[·]?) with
  | none => d
  | some r =>
    let q : Pos := ⟨r.found.head, min p.col (d.buf.getLine r.found.head).length⟩
    { d with buf := { d.buf with cursor := q }, fold := { d.fold with parked? := some q } }

/-- `s` with a caret in a hidden line standing for its closed row (`EditorDoc.stand`). -/
def stand (s : State) : State := if s.caretHidden then s.modifyDoc (·.stand) else s

/-- The state after a movement of the caret from `before`. A caret in a hidden line goes to a place
on screen, in the direction of the movement:

* in a closed row, it stands for the row. With a selection (`extend`), the selection takes the whole
  row (`wholeSelection`), or gives it back when the movement goes towards the anchor;
* in a closed fold, it goes to the start of the next line on screen, or to the end of the line
  before the fold. -/
def landed (s : State) (before : Pos) (extend : Bool := false) : State :=
  if !s.caretHidden then s else
  let f := s.cur.fold
  let p := s.buf.cur
  let endOf (l : Nat) : Pos := ⟨l, (s.buf.getLine l).length⟩
  if f.rowsOn then
    if !extend then s.stand else
    match (f.rowIdx? p.line).bind (f.rows[·]?) with
    | none => s
    | some r =>
      let a := s.anchor.getD before
      -- from the far end of a closed row towards the anchor: the row leaves the selection
      let q := if r.holds a.line then
          -- (back in the row of the anchor: that row stays selected)
          if p != a then p else if a == ⟨r.first, 0⟩ then endOf r.last else ⟨r.first, 0⟩
        else if !r.holds before.line then p
        else if a < before && p < before then endOf (r.first - 1)
        else if before < a && before < p then ⟨r.last + 1, 0⟩
        else p
      let s := s.modifyDoc fun d => { d with buf := { d.buf with cursor := q } }
      s.wholeSelection
  else
    let owner := f.map.owner p.line
    let next := f.map.next owner
    if before < p && next < s.buf.lineCount then s.setBuf (s.buf.setCursor ⟨next, 0⟩)
    else s.setBuf (s.buf.setCursor (endOf owner))

/-- The line where Up or Down goes from line `l` when lines are hidden: that of the next owner on
screen. It is `l` at the end of the document. -/
def lineBeside (s : State) (l : Nat) (down : Bool) : Nat :=
  let m := s.cur.fold.map
  let o := m.owner l
  if down then
    let n := m.next o
    if n < s.buf.lineCount then n else l
  else
    let r := m.groupRow o
    if r == 0 then l else (m.atRow (r - 1)).1

/-- The lines that Page Up and Page Down move when lines are hidden: as many as fill `page` rows of
the document. -/
def foldedPage (s : State) (down : Bool) (page : Nat) : Nat :=
  let m := s.cur.fold.map
  let l := s.buf.cur.line
  let r := m.lineRow l
  let t := if down then (m.atRow (min (r + page) (m.total s.buf.lineCount - 1))).1
    else (m.atRow (r - page)).1
  max 1 (if down then t - l else l - t)

/-! ## Rows -/

/-- `s` scrolled so that row `i` is on screen: its header, and as much of its code and of its block
as there is room for. -/
def revealRow (s : State) (i : Nat) : State :=
  match s.cur.fold.map.bands[i]? with
  | none => s
  | some b =>
    let h := max s.editorRows 1
    let top := s.cur.topRow
    let stop := min b.stop (b.start + h)
    if b.start < top then s.setTopRow b.start 0
    else if stop > top + h then s.setTopRow (stop - h) 0
    else s

/-- `s` with the notes of its headers wrapped for the width of the text area. -/
def fitRows (s : State) : State :=
  if !s.asRows then s else
  let cols := (layout s).text.w
  if s.cur.fold.cols == cols then s else
  s.modifyFold fun f => ({ f with cols } : Folding).remap

/-- `s` with row `i` selected and the keyboard with its header (`atHeader`). An open row stays open
and a closed one closed. -/
def selectRow (s : State) (i : Nat) : State :=
  match s.cur.fold.rows[i]? with
  | none => s
  | some r =>
    (s.modifyDoc fun d => { d with undo := d.undo.breakGroup }).parkAt ⟨r.found.head, 0⟩

/-- `s` with row `i` open and selected. The keyboard is with its header, except that a caret in the
code of the open row stays there. -/
def openRow (s : State) (i : Nat) : State :=
  match s.cur.fold.rows[i]? with
  | none => s
  | some r =>
    if r.isOpen && r.holds s.buf.cur.line && !s.onHeader then s else
    (s.modifyFold (·.modifyRow i ({ · with isOpen := true }))).selectRow i

/-- `s` with row `i` open and the caret in its code, on the line that starts its command. -/
def enterRow (s : State) (i : Nat) : State :=
  (s.openRow i).modifyFold ({ · with parked? := none })

/-- `s`, made from `before` by a change of the text, with the keyboard at the header of its row when
it was with a header before. No row opens. -/
def keepHeader (s before : State) : State :=
  if !before.atHeader then s else
  if s.caretHidden then s.stand else
  match s.selectedRow? with
  | some i => s.selectRow i
  | none => s

/-- `s` with row `i` closed. A caret in it then stands for the row. -/
def closeRow (s : State) (i : Nat) : State :=
  match s.cur.fold.rows[i]? with
  | none => s
  | some r =>
    let s := s.modifyFold (·.modifyRow i ({ · with isOpen := false }))
    let s := s.modifyDoc fun d => { d with undo := d.undo.breakGroup }
    if r.holds s.buf.cur.line then s.parkAt ⟨r.found.head, 0⟩ else s.wholeSelection

/-- A press on the header of row `i`: it opens and selects a closed row, and closes an open one. -/
def pressRow (s : State) (i : Nat) : State :=
  match s.cur.fold.rows[i]? with
  | none => s
  | some r => if r.isOpen then (s.closeRow i).selectRow i else
    ((s.selectRow i).openRow i).revealRow i

/-- `s` with every row open, or with every row closed. The caret stays in its row, and its row stays
on screen. -/
def setAllRows (s : State) (isOpen : Bool) : State :=
  let i? := s.selectedRow?
  let header := s.onHeader
  let s := s.modifyFold fun f =>
    let rows := f.rows.map ({ · with isOpen })
    ({ f with rows, shut := #[], parked? := none, undoOpened? := none } : Folding).remap
  let s := match i? with
    | some i => if isOpen && !header then s else s.selectRow i
    | none => s
  s.wholeSelection.scrollToCaretRow

/-- What a header says to a key or a command that works on text. -/
def headerText (s : State) : String :=
  if s.picksRows then "Rows are selected, not their code: Delete removes them, Esc goes back" else
  let name := ((s.selectedRow?.bind (s.cur.fold.rows[·]?)).map (·.key)).getD ""
  let what := if name.isEmpty then "The row" else name
  s!"{what} is selected, not its code: Enter goes into the code"

/-- `f` on `s`, for a command that changes the text at the caret. While the keyboard is with a
header, or rows are selected from there, it changes nothing and says so (`headerText`). With a
selection that began in the code, the command works on the selection, whose rows are marked. -/
def atCaret (s : State) (f : State → State × Array Cmd) : State × Array Cmd :=
  if !s.readOnly && s.onHeader then s.say s.headerText else f s

/-- The words about closed rows that the selection has and that are not all on screen, or `""`.
What a key would change must be visible: the rows on screen have a mark, and these words count the
others. -/
def hiddenSelectionText (s : State) : String := Id.run do
  if !s.asRows then return ""
  let some (x, y) := s.selection? | return ""
  let f := s.cur.fold
  let (i, j) := f.rowsIn s.buf.lines x y
  let top := s.cur.topRow
  let stop := top + max s.editorRows 1
  let mut closed := 0
  let mut off := 0
  for k in [i:j] do
    if f.rows[k]?.any (!·.isOpen) then
      closed := closed + 1
      if f.map.bands[k]?.any fun b => b.start < top || b.start ≥ stop then off := off + 1
  if off == 0 then return ""
  return s!"{closed} closed row{if closed == 1 then " is" else "s are"} selected, {off} of them \
    not on screen: typing or Delete replaces them all"

/-- `s` with the words of `hiddenSelectionText` when the selection is another one than in `before`.
The words go away with the selection that they are about. -/
def noteSelection (s before : State) : State :=
  if !s.cur.fold.rowsOn && !before.cur.fold.rowsOn then s else
  if s.selection? == before.selection? && s.cur.uid == before.cur.uid then s else
  let t := s.hiddenSelectionText
  if !t.isEmpty then s.withMessage t
  else if s.message == before.message && !s.message.isEmpty &&
      s.message == before.hiddenSelectionText then s.clearMessage
  else s

/-- `s` after an event, with what it knows of headers only as long as it holds: a caret that went
into the code or a selection that went away no longer belongs to a header. -/
def settleHeader (s : State) : State :=
  let f := s.cur.fold
  if f.parked?.isNone && f.rowAnchor?.isNone then s else
  let picks := s.picksRows
  let stands := s.caretHidden || (f.parked? == some s.buf.cur && s.selection?.isNone)
  if (picks || f.rowAnchor?.isNone) && (stands || f.parked?.isNone) then s else
  s.modifyFold fun f => { f with rowAnchor? := if picks then f.rowAnchor? else none
                                 parked? := if stands then f.parked? else none }

/-- `s` after an event, with what an undo did to the rows only as long as it holds, in both editor
groups. A row that the undo opened stays open once the caret is in its code. The light on the rows
that changed goes away with the next `step` of the person (a key, a press, a command) that does not
change the text again. -/
def settleRestored (s before : State) (step : Bool) : State :=
  let one (s before : State) : State :=
    let f := s.cur.fold
    if f.undoOpened?.isNone && f.lit?.isNone then s else
    let own := f.undoOpened?.isSome && s.selectedRow? == f.undoOpened? && !s.onHeader
    let b := before.cur
    let out := step && b.fold.lit?.isSome && b.uid == s.cur.uid && b.editGen == s.cur.editGen
    if !own && !out then s else
    s.modifyFold fun f => { f with undoOpened? := if own then none else f.undoOpened?
                                   lit? := if out then none else f.lit? }
  let before := if before.activeGroup == s.activeGroup then before else before.swapped
  let s := one s before
  if s.isSplit && before.isSplit then (one s.swapped before.swapped).swapped else s

/-- The active tab shown as rows (`on`), or as plain text. The document, its history and the caret
stay. All rows are closed the first time. Later, the rows that were open are open again. A tab that
is no Lean file has no rows. -/
def setRowMode (s : State) (on : Bool) : State :=
  let d := s.cur
  if d.fold.rowsOn == on || (on && (d.kind != .text || d.lang != .lean)) then s else
  let headerRows := if s.pxGeom.isSome then 2 else 1
  let s := s.modifyFold fun f =>
    let f := { f with rowsOn := on, headerRows, cols := (layout s).text.w, parked? := none }
    if on && f.rows.isEmpty then f.withRows d.buf.lines else f.remap
  let s := if s.caretHidden && on then
      match s.selectedRow? with
      | some i => s.selectRow i
      | none => s
    else s
  { s with centerJump := false }.ensureVisible

/-! ## The mouse on a header -/

/-- The row whose header the left press `m` is on, and the number of the click there: 2 for the
second press of a double click. That press belongs to the row of the first one, also when the rows
moved under the pointer in between. -/
def headerPress? (s : State) (m : Mouse) : Option (Nat × Nat) := do
  if s.mode != .normal || s.overlay.isSome || !s.asRows || m.kind != .press || m.button != .left ||
    m.mods.ctrl || m.mods.shift then none
  let l := layout s
  let region ← l.hit m.col m.row
  if region != .text && region != .gutter then none
  let near (a b : Nat) : Bool := a ≤ b + 1 && b ≤ a + 1
  let again := s.cur.fold.pressed?.filter fun p =>
    m.clicks ≥ 2 && near m.col p.cell.1 && near m.row p.cell.2
  if let some p := again then return (p.row, m.clicks)
  let r := s.textRowOf m
  let (line, part) ← (s.viewRows (r + 1)).rowAt (r - min r l.text.y)
  let i ← s.cur.fold.rowIdx? line
  match part with
  | .header _ => return (i, 1)
  | _ => none

/-- A press on the header of row `i`, the click number `clicks` there, at the cell `cell`. The first
one opens or closes the row (`pressRow`). The second one gives the row and the scroll position back
as they were before the first, with the row selected. Another one does nothing. -/
def clickRow (s : State) (i clicks : Nat) (cell : Nat × Nat) : State :=
  match s.cur.fold.rows[i]?, s.cur.fold.pressed? with
  | none, _ => s
  | some r, p? =>
    if clicks ≤ 1 then
      let press : RowPress :=
        { row := i, wasOpen := r.isOpen, cell, scroll := (s.cur.topRow, s.cur.scrollSub) }
      (s.pressRow i).modifyFold ({ · with pressed? := some press })
    else match p? with
      | some p =>
        if clicks > 2 || p.row != i || p.wasOpen == r.isOpen then s else
        let s := ((if p.wasOpen then s.openRow i else s.closeRow i)).selectRow i
        s.setTopRow p.scroll.1 p.scroll.2
      | none => s

/-! ## What others give to the rows -/

/-- `s` with `facts` as what the headers of the document `path` show (`RowFact`), in each tab of
it. -/
def setRowFacts (s : State) (path : System.FilePath) (facts : Array RowFact) : State :=
  let put (d : EditorDoc) : EditorDoc :=
    if d.kind != .text || d.doc.path != path || d.fold.facts == facts then d
    else { d with fold := { d.fold with facts }.remap }
  { s with docs := s.docs.map put,
           other? := s.other?.map fun g => { g with docs := g.docs.map put } }

/-- The row that has a block below it. -/
def blockRow? (s : State) : Option Nat :=
  if s.asRows then s.cur.fold.rows.findIdx? (·.blockRows > 0) else none

/-- `s` with a block of `height` points below row `i` of the active tab (the place of a form), and
none below the other rows. The row can be open or closed. With `none`, the block goes away. The
block has whole rows, so it can be some points higher than asked. The row comes on screen with a new
block. A block that only changes its height keeps the scroll, unless all of it was on screen. -/
def setRowBlock (s : State) (block? : Option (Nat × Nat)) : State :=
  let unit := s.rowHund
  let seen (i : Nat) : Bool := s.cur.fold.map.bands[i]?.any fun b =>
    s.cur.topRow ≤ b.start && b.stop ≤ s.cur.topRow + max s.editorRows 1
  let stays := block?.any fun (i, _) => s.blockRow? == some i && !seen i
  let s := s.modifyFold fun f =>
    let rows := f.rows.mapIdx fun k r =>
      { r with blockRows := match block? with
          | some (i, h) => if i == k then (h * 100 + unit - 1) / unit else 0
          | none => 0 }
    ({ f with rows } : Folding).remap
  match block? with
  | some (i, _) => if stays then s else s.revealRow i
  | none => s

end Ideil.UI.State
