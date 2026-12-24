/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.RunPanel
import Ideil.UI.Chrome
import Ideil.UI.RunTerminal
import Ideil.UI.Panel

/-!
# Scrollbars

GUI only, with the chrome on (`ChromePrefs.scrollbars`). A track 1 cell wide is at the right edge of
these panes (`Layout.scrollbars`, trimmed here):

* the text of the editor;
* the file tree (the column to the left of the border of the sidebar). Its track stops above the
  OUTLINE section.
* the body of the infoview;
* the body of the panel. Its track starts under its button row.

The thumb is a `Deco.boxFill` over the cells. The terminal draws none, because the wheel and the
keys scroll there. A press on the thumb starts a drag (`Drag.scrollbar`), and a press in the track
above or below it moves by a page. The GUI pointer is a hand over the thumb.

The geometry (`Scrollbar.thumb`, `topFor`, `hit`) is pure and tested at different sizes. The state
side (`State.scrollInfo`, `setScrollTop`, `scrollTracks`, `scrollThumbs`) maps the scroll position
of each pane to a thumb and back. The mouse side is `Ideil/UI/RunMouse.lean`.
-/

namespace Ideil.UI

open Ideil.Core

namespace Scrollbar

/-- The thumb of a track `height` rows tall, which shows `visible` of `total` rows from `top`. The
value is its offset in the track and its length (at least 1 row). When all fits, the value is `none`
(no thumb). The thumb goes exactly to the bottom when `top` is the last position
(`total - visible`). -/
def thumb (total visible top height : Nat) : Option (Nat × Nat) :=
  if total ≤ visible || height == 0 || visible == 0 then none else
  let len := min height (max 1 (visible * height / total))
  let maxTop := total - visible
  let top := min top maxTop
  let off := top * (height - len) / maxTop
  some (off, len)

/-- The scroll position whose thumb starts at track row `off`. This is the inverse of `thumb`,
rounded to the nearest position, and clamped. -/
def topFor (total visible height off : Nat) : Nat :=
  if total ≤ visible || height == 0 || visible == 0 then 0 else
  let len := min height (max 1 (visible * height / total))
  let maxTop := total - visible
  let room := height - len
  if room == 0 then 0 else
  min maxTop (((min off room) * maxTop + room / 2) / room)

/-- Where a press at track row `row` went. -/
inductive Hit
  /-- Above the thumb (a press jumps there, `jump`). -/
  | above
  /-- On the thumb, `grab` rows below its top. -/
  | thumb (grab : Nat)
  /-- Below the thumb (a press jumps there, `jump`). -/
  | below
deriving Repr, BEq, Inhabited

/-- The part of the track under row `row` (0-based inside the track), or `none` without a thumb. -/
def hit (total visible top height row : Nat) : Option Hit :=
  match thumb total visible top height with
  | none => none
  | some (off, len) =>
    if row < off then some .above
    else if row < off + len then some (.thumb (row - off)) else some .below

/-- A press at track row `row` outside the thumb, as the scroll bars of VS Code take it by default
(`editor.scrollbar.scrollByPage` off, `AbstractScrollbar._onPointerDown`). The value is the position
whose thumb is centered on the row (`ScrollbarState.getDesiredScrollPositionFromOffset`, clamped).
It also has the row inside the thumb that the pointer then holds, so that a drag continues from
there (`_sliderPointerDown`). -/
def jump (total visible height row : Nat) : Nat × Nat :=
  if total ≤ visible || height == 0 || visible == 0 then (0, 0) else
  let len := min height (max 1 (visible * height / total))
  let top := topFor total visible height (row - min row (len / 2))
  let off := ((thumb total visible top height).map (·.1)).getD 0
  (top, min (row - min row off) (len - 1))

/-- The position after a page up (`up`) or down from `top`. -/
def page (total visible top : Nat) (up : Bool) : Nat :=
  let maxTop := total - min total visible
  if up then top - min top visible else min maxTop (top + visible)

end Scrollbar

/-- What a pane shows: `total` rows of content, `visible` of them, from `top`. -/
structure ScrollInfo where
  /-- The rows of the content. -/
  total : Nat
  /-- The rows that the pane shows. -/
  visible : Nat
  /-- The first shown row (0-based). -/
  top : Nat
deriving Repr, BEq, Inhabited

namespace State

/-- The body rows of the panel (under the header and the button row), as the lists and the terminal
see them. -/
private def panelBodyRows (s : State) : Nat := s.panelBody

/-- The rows that display-math blocks add before line `l`, over the lines that the math cache
scanned. These are the lines up to the bottom of the view, or further after they were seen. The
scrollbar of the editor counts screen rows, not lines. -/
def mathRowsBefore (s : State) (l : Nat) : Nat := Id.run do
  if !s.mathActive then return 0
  let m := s.cur.math
  let stop := min l m.valid
  let mut n := 0
  -- only the lines that end display math add rows (`Cache.display`, ascending)
  for i in m.display do
    if i ≥ stop then break
    n := n + s.mathExtraRows i
  return n

/-- The first line whose rows reach screen row `row`, counted from the top of the document with
blocks included. After the scanned lines, each line counts as one row. -/
def lineAtRow (s : State) (row : Nat) : Nat := Id.run do
  if !s.mathActive then return row
  let m := s.cur.math
  let v := m.valid
  -- `r`: the screen row of line `i`'s first row; lines between two display lines take one row
  let mut r := 0
  let mut i := 0
  for j in m.display do
    if j ≥ v then break
    -- lines `[i, j]` take one row each, then line `j`'s block rows
    if row < r + (j + 1 - i) then return i + (row - r)
    r := r + (j + 1 - i)
    let h := s.mathExtraRows j
    if row < r + h then return j
    r := r + h
    i := j + 1
  if row < r + (v - i) then return i + (row - r)
  return v + (row - (r + (v - i)))

/-- The scroll state of pane `p`. The value is `none` when the pane is hidden or has nothing to
scroll. Examples are the Scratchpad tab, an empty list, and the tab of the theme designer, whose
list scrolls itself. -/
def scrollInfo (s : State) (p : Layout.ScrollPane) : Option ScrollInfo :=
  let l := layout s
  match p with
  | .editor =>
    if l.text.isEmpty || s.cur.kind == .themeEditor then none else
    if s.folded then
      some { total := s.cur.fold.map.total s.buf.lineCount, visible := max 1 s.editorRows,
             top := s.cur.topRow }
    else
    -- math preview: block rows count (those of the lines scanned so far)
    some { total := s.buf.lineCount + s.mathRowsBefore s.buf.lineCount,
           visible := max 1 s.editorRows,
           top := s.scrollLine + s.mathRowsBefore s.scrollLine }
  | .editor2 =>  -- the other group's active tab, in `text2`
    match s.otherCur? with
    | some d =>
      if l.text2.isEmpty || d.kind != .text then none else
      some { total := d.fold.map.total d.buf.lineCount,
             visible := max 1 (l.text2.h - (if d.kind.isMarkdown then 1 else 0)),
             top := d.topRow }
    | none => none
  | .tree =>
    if l.sidebar.isEmpty then none else
    let vis := l.sidebar.h - min l.sidebar.h (Chrome.outlineRows s l)
    some { total := s.tree.rows.size, visible := vis, top := s.tree.scroll }
  | .infoview =>
    if l.infoview.isEmpty then none else
    let body := s.infoBodyRows
    let st := s.infoState
    let mx := st.maxScroll s.infoWidth body
    some { total := mx + body, visible := body, top := min st.scroll mx }
  | .panel =>
    if l.panel.isEmpty then none else
    let body := s.panelBodyRows
    match s.panel.tab with
    | .terminal =>
      let mx := s.term.vt.maxScroll
      some { total := mx + body, visible := body, top := mx - min mx s.term.scroll }
    | .build =>
      some { total := s.build.data.lines.size, visible := body, top := s.build.firstLine body }
    | .scratch => none
    | _ =>
      match s.panel.listPos with
      | some (_, sc) => some { total := s.panelListSize, visible := body, top := sc }
      | none => none

/-- Scrolls pane `p` so that `top` is its first shown row (clamped by each pane's own rule). -/
def setScrollTop (s : State) (p : Layout.ScrollPane) (top : Nat) : State :=
  match p with
  | .editor =>
    if s.folded then s.scrollToRow top else
    let mx := s.buf.lineCount - min s.buf.lineCount 1
    s.setScrollLine (min (s.lineAtRow top) mx)
  | .editor2 =>  -- the other group's active tab scrolls in place (the focus stays)
    { s with other? := s.other?.map fun g =>
        { g with docs := g.docs.modify g.active fun d => d.atTopRow (min top d.lastTopRow) } }
  | .tree =>
    let l := layout s
    let vis := l.sidebar.h - min l.sidebar.h (Chrome.outlineRows s l)
    let n := s.tree.rows.size
    { s with tree := { s.tree with scroll := min top (n - min n vis), scrollSub := 0 } }
  | .infoview => s.setInfo (s.infoState.scrollBy s.infoWidth s.infoBodyRows fun _ mx => min top mx)
  | .panel =>
    let body := s.panelBodyRows
    match s.panel.tab with
    | .terminal =>
      let mx := s.term.vt.maxScroll
      s.setTerm { Terminal.clearSel s.term with scroll := mx - min mx top }
    | .build =>
      let n := s.build.data.lines.size
      let mx := n - min body n
      let v := min top mx
      { s with build :=
          { s.build with scroll := if v ≥ mx && s.build.sel.isNone then none else some v,
                         scrollSub := 0 } }
    | .scratch => s
    | t =>
      let n := s.panelListSize
      let sc := min top (n - min n (max body 1))
      let pn := match t with
        | .problems => { s.panel with probScroll := sc }
        | .references => { s.panel with refScroll := sc }
        | .search => { s.panel with searchScroll := sc }
        | .audit => { s.panel with auditScroll := sc }
        | _ => s.panel
      { s with panel := pn }

/-- True if the scrollbars are shown: the GUI, with the chrome part on. -/
def scrollbarsOn (s : State) : Bool := s.isGui && s.prefs.chrome.scrollbars

/-- The tracks (`Layout.scrollbars`) with the trims of the state. The track of the tree stops above
the OUTLINE section, and the track of the panel starts under its button row. Empty when the
scrollbars are off. -/
def scrollTracks (s : State) : Array (Layout.ScrollPane × Rect) :=
  if !s.scrollbarsOn then #[] else
  let l := layout s
  (l.scrollbars).filterMap fun (p, r) =>
    match p with
    | .tree =>
      let o := Chrome.outlineRows s l
      if r.h ≤ o then none else some (p, { r with h := r.h - o })
    | .panel =>
      let b := Panel.buttonRows s.panel.tab s.build.data.running
      if r.h ≤ b then none else some (p, { r with y := r.y + b, h := r.h - b })
    | _ => some (p, r)

/-- The track of pane `p`, if it is shown. -/
def scrollTrack? (s : State) (p : Layout.ScrollPane) : Option Rect :=
  (s.scrollTracks.find? (·.1 == p)).map (·.2)

/-- The thumbs to draw: `(pane, track, thumb offset, thumb length)` for each pane whose content does
not fit. -/
def scrollThumbs (s : State) : Array (Layout.ScrollPane × Rect × Nat × Nat) :=
  s.scrollTracks.filterMap fun (p, r) =>
    match s.scrollInfo p with
    | some i =>
      (Scrollbar.thumb i.total i.visible i.top r.h).map fun (off, len) => (p, r, off, len)
    | none => none

/-- The thumbs as filled rounded boxes over the cells (GUI, `View.decorations`). -/
def scrollbarDecosView (s : State) : Array Ideil.Term.Deco :=
  -- the dim text colour (a mid grey in both presets), the pane lines' colour as the fallback
  let col := if s.theme.dim.fg == .default then s.theme.borderLine else s.theme.dim.fg
  s.scrollThumbs.map fun (_, r, off, len) => .boxFill r.x (r.y + off) 1 len col s.theme.radiusPx

/-- The scrollbar part under screen cell (col, row): the pane, and what the press hit. The value is
`none` outside the tracks, or on a track without a thumb, which lets the press go through to the
pane. -/
def scrollbarAt (s : State) (col row : Nat) :
    Option (Layout.ScrollPane × Rect × Scrollbar.Hit) :=
  s.scrollTracks.findSome? fun (p, r) =>
    if !r.contains col row then none else
    match s.scrollInfo p with
    | some i => (Scrollbar.hit i.total i.visible i.top r.h (row - r.y)).map fun h => (p, r, h)
    | none => none

end State

end Ideil.UI
