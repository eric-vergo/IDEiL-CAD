/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.FormHost
import Ideil.UI.Scrollbar
import Ideil.UI.View.StatusBar
import Ideil.UI.View.Editor
import Ideil.UI.View.Bars
import Ideil.UI.View.Panes
import Ideil.UI.View.Overlays
import Ideil.UI.TrustPrompt
import Ideil.UI.Panel

/-!
# View

`render` draws the state into a new `Screen`. Each pane goes in the rectangle that `layout s` gives
it (`Ideil.UI.Layout`), and each style comes from `s.theme`:

```
| sidebar | gutter(5) | marker(1) | text ...          | goals pane (40, F9) |
|         |-- build panel ---------------------------------------------------- |
| message line (diagnostic on cursor line, or transient message)               |
| status bar                                                                    |
```

Then come the overlays: the key reference (`Mode.help`), a quick pick, a prompt or a popup.

## Modules

The cell painters are in the parts that this module imports. An import of this module imports them
all, and each name stays in the namespace `Ideil.UI`:

* `View/StatusBar.lean`: the text and drawing of the status bar, and the message line.
* `View/Editor.lean`: the editor area for each tab kind (text rows, math rows, diff, image,
  Markdown).
* `View/Bars.lean`: the tab bar, the breadcrumbs and the command bar.
* `View/Panes.lean`: the infoview, the side bar, the bottom panel and the split editor.
* `View/Overlays.lean`: the find bar, dialogs, popups, hover, completion and the context menu.

This module composes them:

* `renderCells` paints each pane and overlay in order;
* `decorations` gives the lines of the GUI in points (`tabDecos` for one tab bar);
* `render` returns the screen with both.
-/

namespace Ideil.UI

open Ideil.Core Ideil.Term

open Ideil.Core.Text (padLeft oneLine)

/-- The lines of the tab bar `r`: its bottom line, split around the active tab, which is lifted. The
active tab is a box with rounded top corners and an accent line on top. This is separate from
`decorations`, so that the other group of the split editor gets its own lines. -/
def tabDecos (s : State) (r : Rect) : Array Deco := Id.run do
  let th := s.theme
  let mut out : Array Deco := #[]
  if !r.isEmpty then
    let (_, more, items) := s.tabBarItems r.w
    -- the `›` marker's cell is outside the active tab's box
    let edge := r.x + r.w - (if more then 1 else 0)
    let act := (items.find? (·.1 == s.active)).map fun (_, dx, label) =>
      let x := r.x + dx
      (x, min (Ideil.Term.listWidth label.toList) (edge - min edge x))
    match act with
    | some (x, w) =>
      if x > r.x then out := out.push (.hline r.y r.x (x - r.x) .bottom th.borderLine)
      if x + w < r.x + r.w then
        out :=
          out.push (.hline r.y (x + w) (r.x + r.w - x - w) .bottom th.borderLine)
      if w > 0 then
        out := out.push (.box x r.y w r.h th.borderLine th.radiusPx .top)
        out := out.push (.hline r.y x w .top th.tabUnderline)
    | none => out := out.push (.hline r.y r.x r.w .bottom th.borderLine)
  return out

/-- The decorations of the GUI for `l` (the terminal gets none):

* the border lines of the sidebar and of the infoview;
* the bottom line of the tab bar, split around the active tab, which is lifted. The active tab is a
  box with rounded top corners and an accent line on top.
* the top edges of the panel and of the find bar.

There are none under the help box or a modal overlay (prompt, popup, quick pick). The hover box and
the completion popup stay inside the text area, which no line crosses. -/
def decorations (s : State) (l : Layout) : Array Deco := Id.run do
  -- the help box and the modal overlays are drawn in cells over the panes: no lines through
  -- them; the context menu, the quick pick and the dialog are rounded boxes over the panes,
  -- with the pane lines cut out under them, and so is the key reference
  let menu? := match s.overlay with | some (.contextMenu m) => some m | _ => none
  let pick? := match s.overlay with | some (.quickPick q) => some q | _ => none
  let dialog? := s.dialog?
  if !s.isGui || l.tooSmall ||
    (s.overlay.isSome && menu?.isNone && pick?.isNone && dialog?.isNone) then return #[]
  let th := s.theme
  let mut out : Array Deco := #[]
  -- the border being dragged is a thick accent line
  let line (d : Drag) : Color × Bool := if s.drag == some d then (th.accent.fg, true) else
    (th.borderLine, false)
  -- with pixel chrome the side bar is a card (`PxSide`, the sashes `PxFrame`)
  if !l.sidebar.isEmpty && s.pxGeom.isNone then
    let (c, t) := line .sidebarBorder
    out := out.push (.vline (l.sidebar.x + l.sidebar.w - 1) l.sidebar.y l.sidebar.h .right c t)
  if !l.infoview.isEmpty then
    let (c, t) := line .infoBorder
    out := out.push (.vline l.infoview.x l.infoview.y l.infoview.h .left c t)
  -- with pixel chrome the tab strips are drawn by `PxTabs`
  let px := s.pxGeom.isSome
  if !px then out := out ++ tabDecos s l.tabBar
  -- the other group's tab bar, the border between the groups (thick accent while
  -- dragged), a dragged tab's drop target (a thick accent line on that tab bar)
  if !l.splitBorder.isEmpty then
    let s2 := s.inactiveLook
    if !px then out := out ++ tabDecos s2 (layout s2).tabBar
    let (c, t) := line .splitBorder
    out := out.push (.vline l.splitBorder.x l.splitBorder.y l.splitBorder.h .left c t)
  if s.splitDropHover then
    let r := if l.tabBar2.isEmpty then l.tabBar else l.tabBar2
    if !r.isEmpty then out := out.push (.hline r.y r.x r.w .bottom th.accent.fg true)
  -- with pixel chrome the panel is a card, drawn by `PxPanel`; the find bar by `PxFind`, the
  -- hover by `PxHover`, the scrollbars by `PxScroll`, the key reference by `PxHelp`
  if !l.panel.isEmpty && !px then
    let (c, t) := if s.drag == some .panelHeader then (th.accent.fg, true) else
      (th.panelEdge, false)
    out := out.push (.hline l.panel.y l.panel.x l.panel.w .top c t)
    -- the active panel tab underlined in accent
    if s.prefs.chrome.panelButtons then
      if let some (_, _, a, z) :=
        (s.panel.tabLabels s.build s.problems.size).find? (·.1 == s.panel.tab) then
        out := out.push (.hline l.panel.y (l.panel.x + a) (z - a) .bottom th.accent.fg)
  if !l.find.isEmpty && !px then
    out := out.push (.hline l.find.y l.find.x l.find.w .top th.findEdge)
  -- rounded outlines: the command bar's centre box, the hover box, the completion popup
  let b := l.barBox
  if !b.isEmpty && pick?.isNone && !px then
    out :=
      out.push (.box b.x b.y b.w b.h th.borderLine th.radiusPx .all)
  if s.overlay.isNone && !px then
    if let some h := s.hover? then
      let r := hoverRect s l h
      -- a goal-term hover can cross the infoview border: clip the pane lines under it
      if !r.isEmpty then
        out := (if h.infoAt?.isSome then clipDecos out r else out).push
          (.box r.x r.y r.w r.h th.borderLine th.radiusPx .all)
    if let some c := s.completion? then
      let r := completionRect s l c
      if !r.isEmpty then out := out.push (.box r.x r.y r.w r.h th.borderLine th.radiusPx .all)
  if let some q := pick?.filter (fun _ => !px) then
    let r := quickPickRect s l q
    if !r.isEmpty then
      out := (clipDecos out r).push (.box r.x r.y r.w r.h th.borderLine th.radiusPx .all)
  if let some d := dialog?.filter (fun _ => !px) then
    let r := d.rect s.cols s.rows
    if !r.isEmpty then
      out := (clipDecos out r).push (.box r.x r.y r.w r.h th.borderLine th.radiusPx .all)
  out := out ++ ThemeEditor.decos s l  -- the colour picker's outline
  out := out ++ RunMarkdown.decos s l  -- lines under the preview's H1 / H2
  -- the scrollbar thumbs
  if !px then out := out ++ s.scrollbarDecosView
  -- the key reference's rounded outline over the pane lines
  if let some r := (helpRect? s).filter (fun _ => s.isGui && !px) then
    if !r.isEmpty then
      out := (clipDecos out r).push (.box r.x r.y r.w r.h th.borderLine th.radiusPx .all)
  if let some m := menu?.filter (fun _ => !px) then
    -- a submenu's parent box too
    if let some p := m.toParent? then
      let r := contextMenuRect s p
      if !r.isEmpty then
        out :=
          (clipDecos out r).push (.box r.x r.y r.w r.h th.borderLine th.radiusPx .all)
    let r := contextMenuRect s m
    if !r.isEmpty then
      out := (clipDecos out r).push (.box r.x r.y r.w r.h th.borderLine th.radiusPx .all)
  return out

/-- The canvas rows that hold the cells of the rows after an area whose bottom is canvas row `y`.
These are the rows that a tile shows in part under its whole rows (`PxTile.rowsAfter`). The first is
`y` (the find, panel header or message row, which the pixel window draws in points). The second is
the status row `status` (also drawn in points). -/
def afterRows (y status n : Nat) : Array Nat := (#[y, status]).extract 0 n

/-- `draw` applied to `scr`, which also writes canvas rows `y` to `y + n - 1` from column `x0` to
`x1`. These are the rows after an area that shows rows in part. Those cells are taken out as
`Screen.extra` entries at the canvas rows that `afterRows` names (filled with the colors of the
editor). Then the rows are put back as they were. -/
def withRowsAfter (scr : Screen) (y n x0 x1 : Nat) (draw : Screen → Screen) : Screen := Id.run do
  if y + n > scr.rows then return draw scr
  let saved := (List.range n).map fun i => scr.cells.getD (y + i) #[]
  let out := draw scr
  let dest := afterRows y (scr.rows - 1) n
  let mut res := out
  for i in [0:n] do
    let row := (out.cells.getD (y + i) #[]).extract x0 x1
    res := { res with extra := res.extra.push (dest.getD i y, x0, row) }
  for (i, c) in (List.range n).zip saved do
    res := { res with cells := res.cells.set! (y + i) c }
  return res

/-- The rows after the infoview's body that its tile shows in part (`PxTile.rowsAfter`). -/
def infoRowsAfter (l : Layout) : Nat :=
  match l.px with
  | some p => ((p.tiles.find? (·.name == "infoview")).map (·.rowsAfter p.geom.cellH)).getD 0
  | none => 0

/-- The rows after the panel's body that its tile shows in part (`PxTile.rowsAfter`: the build
output scrolled by part of a line). -/
def panelRowsAfter (l : Layout) : Nat :=
  match l.px with
  | some p => ((p.tiles.find? (·.name == "panel")).map (·.rowsAfter p.geom.cellH)).getD 0
  | none => 0

/-- The hundredths of a point by which the window of the scratchpad moves down
(`ScratchState.subShown`), when its tab shows in the panel. Otherwise, the value is 0. -/
def scratchSub (s : State) (l : Layout) : Nat :=
  if s.panel.tab != .scratch || !s.build.visible || l.panel.h ≤ 1 then 0 else
  let b := ScratchState.bodyRect l.panel (Panel.buttonRows .scratch)
  if b.h < 2 then 0 else s.scratch.subShown (b.h - 1)

/-- The cell `(row, col)` of the editor's caret in layout `l`, or `none` when the editor shows no
caret: the wheel scrolled it out of view, or the active tab has no text caret (the theme editor,
the welcome page, an image, a Markdown preview, a web page, the library), or the keyboard is with
the header of a row (`State.atHeader`). The column is the width
of the line from `scrollCol` to the caret, through the display map (`State.editorCellOff?`, shared
with `cellOf`). In a diff tab the caret is on the right half. -/
def editorCaret? (s : State) (l : Layout) : Option (Nat × Nat) :=
  let t := l.text
  let cursor := match s.editorCellOff? t.h s.buf.cur with
    | some (cx, ry) => if cx > t.w then none else some (t.y + ry, t.x + cx)
    | none => none
  let cursor := if !s.cur.kind.isDiff then cursor else
    cursor.bind fun (y, x) => let x := x + t.w / 2 + 1; if x < t.x + t.w then some (y, x) else none
  if s.cur.kind.hasTextCaret && !s.atHeader then cursor else none

/-- True if typed text goes to the text of the editor: the editor has the focus, no overlay (a
dialog, the quick pick, the inline name input of the Explorer) is open, the key reference is not
shown, the find widget does not have the focus, and the active tab shows text with a caret
(`DocKind.hasTextCaret`). A pending chord does not count: text input cancels it
(`State.replaceBefore`). This predicate decides the exact delete of a replacement
(`State.replaceBefore`) and, with the caret checks, the text that the input method reads and the
composition shown in the line (`Composition.beforeShown`). -/
def State.editorTakesText (s : State) : Bool :=
  s.mode != .help && s.overlay.isNone && s.focus == .editor && !(s.find?.any (·.focused)) &&
    !s.formHasKeys &&
    s.cur.kind.hasTextCaret

/-- The cells of `render` (`s` already has `cols`/`rows`). -/
private def renderCells (s : State) (cols rows : Nat) : Screen := Id.run do
  let l := layout s
  let mut scr := Screen.blank cols rows
  if l.tooSmall then
    return scr.putStr 0 0 "IDEiL: window too small"
  scr := drawTabBar scr s l
  scr := drawBreadcrumbs scr s l
  scr := drawSidebar scr s l
  -- a diff or Markdown preview tab (and the infoview) that shows rows in part with pixel chrome
  -- (scrolled by part of a row, or its pane taller than its whole rows) also shows the rows after
  -- its area: drawn in the same pass, that much taller, into the canvas rows under the area, taken
  -- out as `Screen.extra` and those rows put back (`withRowsAfter`)
  let px := s.pxGeom.isSome && !l.tooSmall
  let n := s.textRowsAfter l
  scr := if px && n > 0 && s.cur.kind != .text && !l.text.isEmpty then
    withRowsAfter scr (l.text.y + l.text.h) n l.gutter.x (l.text.x + l.text.w) fun scr =>
      let taller := { l with text := { l.text with h := l.text.h + n },
                             gutter := { l.gutter with h := l.gutter.h + n } }
      let scr' := drawEditor scr s taller
      -- the formulas' clip stays the area
      let cut (c : Option (Nat × Nat × Nat × Nat)) := c.map fun (x, y, w, h) =>
        (x, y, w, if y + h > l.text.y + l.text.h then h - min h n else h)
      { scr' with formulas := scr'.formulas.map fun d => { d with clip := cut d.clip } }
    else drawEditor scr s l
  scr := drawSplit scr s l
  let rc := l.infoview
  let ni := infoRowsAfter l
  scr := if px && ni > 0 && !rc.isEmpty && rc.h ≥ 2 then
    withRowsAfter scr (rc.y + rc.h) ni rc.x (rc.x + rc.w) fun scr =>
      let n0 := scr.formulas.size
      let scr' := drawInfoview scr s { l with infoview := { rc with h := rc.h + ni } }
      -- the messages' formulas' clip stays the pane
      let cut (c : Option (Nat × Nat × Nat × Nat)) := c.map fun (x, y, w, h) =>
        (x, y, w, if y + h > rc.y + rc.h then h - min h ni else h)
      { scr' with
        formulas := scr'.formulas.mapIdx fun i d =>
          if i < n0 then d else { d with clip := cut d.clip } }
    else drawInfoview scr s l
  -- the build output scrolled by part of a line shows the line after its body too
  let rp := l.panel
  let np := panelRowsAfter l
  scr := if px && np > 0 && !rp.isEmpty && s.panel.tab == .build then
    withRowsAfter scr (rp.y + rp.h) np rp.x (rp.x + rp.w) fun scr =>
      drawPanel scr s { l with panel := { rp with h := rp.h + np } }
    -- the scratchpad scrolled by part of a row: drawn one row taller, its window of rows one row
    -- longer over its body and its input line, and the input line in the row under the panel
    -- (`PxPanel.scratchOps` draws them moved and the input line at its place)
    else if px && !rp.isEmpty && scratchSub s l > 0 then
      withRowsAfter scr (rp.y + rp.h) 1 rp.x (rp.x + rp.w) fun scr =>
        drawPanel scr s { l with panel := { rp with h := rp.h + 1 } }
    else drawPanel scr s l
  let (scrF, findCursor) := drawFind scr s l
  scr := scrF
  -- with pixel chrome the message is a toast (`PxDialog.toastOps`) and its row an overlay without
  -- a band: the rows a long message would wrap onto are the editor's, shown under the toast
  scr := if px then scr else drawMessage scr s l
  scr := if l.status.isEmpty then scr else drawStatus scr s l
  scr := drawDragHighlight (Banner.draw (drawCommandBar scr s l) s l) s l
  if let some vm := VM.Help.compute s then
    scr := (CellHelp.cells scr vm (CellHelp.rect vm cols rows) s.theme s.isGui).1
    return { scr with cursor := none }
  let cursor := editorCaret? s l
  -- the focused terminal shows the shell's cursor (none when DECTCEM hid it)
  let cursor := if s.focus == .panel && s.panel.tab == .terminal then
      Terminal.cursor? s.term (Terminal.bodyRect l) else cursor
  -- the focused scratchpad shows its cursor in the input line
  let cursor := if s.focus == .panel && s.panel.tab == .scratch then
      s.scratch.cursor? l.panel (Panel.buttonRows .scratch) else cursor
  match s.overlay with
  | some (.prompt d) =>
    -- modal, no text cursor; with pixel chrome `PxDialog` draws it
    if s.pxGeom.isSome then return { scr with cursor := none }
    return { drawDialog scr s d with cursor := none }
  | some (.quickPick q) =>
    -- with pixel chrome `PxPick` draws it
    if s.pxGeom.isSome then return { scr with cursor := none }
    let (scr', c) :=
      q.drawCursor scr s.theme cols rows (barAnchor l); return { scr' with cursor := c }
  | none => return { drawNavPopups scr s l with cursor := findCursor.orElse fun _ => cursor }
  | some (.contextMenu m) =>  -- over the panes; the cursor is hidden under the box
    let rc := contextMenuRect s m
    let pr := m.parentRect  -- and under a submenu's parent box
    let cursor := cursor.filter fun (r, c) => !rc.contains c r && !pr.contains c r
    -- with pixel chrome `PxMenu` draws it
    if s.pxGeom.isSome then return { drawNavPopups scr s l with cursor }
    return { drawContextMenu (drawNavPopups scr s l) s m with cursor }

/-- The rows after the text area of an editor group, when its tile shows them in part. With pixel
chrome, this is a group scrolled by part of a row (`EditorDoc.scrollSub`), or a pane taller than its
whole rows (`PxTile.tail`). The value has these items:

* the gutter and text cells of `drawEditorAfter`, from the column of the gutter, each at the canvas
  row that `afterRows` names;
* the formulas that LeAnTeX draws, and the decorations drawn on those rows (at the screen rows under
  the text area).

Otherwise, there are none. `s` draws the group (for the other group, `inactiveLook`), and `l` is its
layout. -/
def afterText? (s : State) (l : Layout) (others : Bool := true) :
    Option (Array (Nat × Nat × Array Cell) × Array FormulaDraw × Array Deco) := do
  let n := s.textRowsAfter l
  if s.pxGeom.isNone || n == 0 || l.text.isEmpty || l.tooSmall then none
  if !others && s.cur.kind != .text then none
  let y := l.text.y + l.text.h
  -- a text tab draws the rows; a diff or Markdown preview tab its area that much taller, of which
  -- the last rows, their formulas and decorations are kept
  let inAfter (r : Nat) : Bool := y ≤ r && r < y + n
  let scr := if s.cur.kind == .text then drawEditorAfter (Screen.blank s.cols (y + n)) s l n else
    let taller := { l with text := { l.text with h := l.text.h + n },
                           gutter := { l.gutter with h := l.gutter.h + n } }
    let scr := drawEditor (Screen.blank s.cols (y + n)) s taller
    { scr with formulas := scr.formulas.filter (inAfter ·.y),
               decos := scr.decos.filter fun
                 | .hline r .. => inAfter r | .vline _ r k .. => r < y + n && y < r + k
                 | .box _ r _ h .. => r < y + n && y < r + h
                 | .boxFill _ r _ h .. => r < y + n && y < r + h }
  let dest := afterRows y (s.rows - 1) n
  let rows := (List.range n).toArray.map fun i =>
    let row := (scr.cells.getD (y + i) #[]).extract l.gutter.x (l.text.x + l.text.w)
    let row := (({ cols := row.size, rows := 1, cells := #[row] } : Screen).fillDefaults
      s.theme.editor).cells.getD 0 row
    (dest.getD i y, l.gutter.x, row)
  return (rows, scr.formulas, scr.decos)

/-- The cell (row, column) of the caret on a row after the text area (`afterText?`). This applies
when the tab of the focused group is scrolled by part of a row. The line of the caret must be the
line shown there. -/
def afterTextCursor? (s : State) (l : Layout) : Option (Nat × Nat) := do
  let n := s.textRowsAfter l
  if s.pxGeom.isNone || n == 0 || s.overlay.isSome || s.mode != .normal then none
  if s.focus == .panel || s.cur.kind != .text || s.atHeader then none
  let t := l.text
  let (cx, ry) ← s.editorCellOff? (t.h + n) s.buf.cur
  if ry < t.h || cx > t.w then none
  return (t.y + ry, t.x + cx)

/-- Draws the whole UI for a terminal of `cols × rows`. `layout` places each cell. In the GUI, the
screen also carries `decorations`. An editor group scrolled by part of a row (pixel chrome) adds the
row after its text (`afterText?`) as `Screen.extra`. It adds its formulas and decorations, and the
caret there. -/
def render (s : State) (cols rows : Nat) : Screen :=
  let s := { s with cols, rows }
  let l := layout s
  let c := renderCells s cols rows
  let afters := if s.pxGeom.isNone then #[] else
    (afterText? s l (others := false)).toArray ++
      (if l.splitBorder.isEmpty then #[] else
        let s2 := s.inactiveLook; (afterText? s2 (layout s2)).toArray)
  -- the rows after the areas drawn in `renderCells`'s pass (`withRowAfter`), with the editor's
  -- colours
  let c := { c with extra := c.extra.map fun ((y, x, row) : Nat × Nat × Array Cell) =>
    (y, x, (({ cols := row.size, rows := 1, cells := #[row] } : Screen).fillDefaults
      s.theme.editor).cells.getD 0 row) }
  let c := if afters.isEmpty then c else
    { c with extra := c.extra ++ afters.flatMap (·.1),
             formulas := c.formulas ++ afters.flatMap (·.2.1),
             decos := c.decos ++ afters.flatMap (·.2.2),
             cursor := c.cursor.orElse fun _ => afterTextCursor? s l }
  -- the cells' own decorations (the pixel indent guides) first, none under the hover
  -- or the completion list (they are cells over the text); pixel popups are drawn over the
  -- guides
  let pops : Array Rect := if s.pxGeom.isSome then #[] else
    (s.hover?.map (hoverRect s l)).toArray ++ (s.completion?.map (completionRect s l)).toArray
  let own := c.decos.filter fun | .vline x y _ _ _ _ => !pops.any (·.contains x y) | _ => true
  { c.fillDefaults s.theme.editor with
    -- the images: the image tabs', the other group's
    decos := own ++ decorations s l, images := images s l ++ splitImages s l,
    -- the native web views of both groups
    webs := s.webDrawsGroup l ++
      (if l.splitBorder.isEmpty then #[] else
        let s2 := s.inactiveLook; s2.webDrawsGroup (layout s2)) }

end Ideil.UI
