/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.State.Math
import Ideil.UI.State.TabStrip
import Ideil.UI.FileTree
import Ideil.UI.Layout.Points
import Ideil.UI.Panel
import Ideil.UI.WebPolicy

/-!
# State layout and scrolling

The geometry of the state:

* `layout`: the rectangle of each pane for the window size and the kind of the tab;
* the sizes of the pixel panes (`syncPanePts`, `savedPanes`);
* hit tests of a cell (`hitAt`, `tabAt`);
* the rows and columns of the editor;
* `ensureVisible`;
* `resize`, with its clamp (`clampScroll`).

## Implementation notes

In the terminal, the layout is computed in cells (`Layout.compute`). With pixel chrome, it is
computed in points (`Layout.Points`, the split views of VS Code), and the cells are derived. The
input is the size of each pane in points (`LayoutPrefs.sidebarPt`, `infoPt`, `panelPt`,
`splitProp`). A zoom changes the cell size, and the points keep the panes the same size on screen.
`syncPanePts` keeps the cell preferences in step with the points, and keeps the sizes that each
layout gave.
-/

namespace Ideil.UI

open Ideil.Core

/-- True if the web tab `w` shows the slim row (Back, Forward, Reload, and Lean at the right, with
no address and no breadcrumbs). This is true when its page is loaded and is on one of the sites of
IDEiL itself:

* the documentation server with the manual and the bundled books;
* the server of the blueprint or of a generated site (`WebSource.of`);
* the site that the tab was opened on.

An external page, and a page that failed to load, keep the full row with the address. Thus the user
always sees where an outside page is. -/
def State.webSlim (s : State) (w : WebTab) : Bool :=
  !w.failed &&
    (WebSource.of w.url s.site.docsUrl? s.site.docsBooks s.site.url?.toList != .elsewhere ||
      (WebSource.under? w.url w.site).isSome)

/-- The frame line of web tab `w` (on its slim row, `webSlim`). It applies when the page is on a
blueprint site that IDEiL served. The record of that site must not say that its marks rest on the
two-checker replay (`SiteState.marks`, `SiteMarks.note?`). The line then gives the words that the
marks of the site are those of its generator, and that IDEiL has not checked them. The value is
`none` on each other page. The Simple Browser of VS Code has no such line, because it serves no
sites of its own. -/
def State.siteNote? (s : State) (w : WebTab) : Option String := do
  if w.failed then none
  let (_, m) ← s.site.marks.find? fun (base, _) => (WebSource.under? w.url base).isSome
  m.note?

/-- The short frame line where the whole one does not fit (`State.siteNote?`). -/
def siteNoteShort : String := "IDEiL has not checked this site's marks"

/-- The layout preferences in force for the shown tab:

* Tabs without an engine get no infoview, so their room goes to the content. These are the Color
  Theme tab, a diff, the Welcome tab, a Markdown preview, a CAD view and a web tab. The preference
  is kept, and other tabs show the infoview again. In the CAD layout, the infoview stays while the
  picture has the focus, and is about the text beside it (`State.infoBeside`).
* With pixel chrome, the tab strip is always shown.
* With pixel chrome, the Welcome page, the Color Theme editor and a web tab of the sites of IDEiL
  itself (`webSlim`) have no breadcrumbs. -/
def State.layoutPrefs (s : State) : LayoutPrefs :=
  -- The inactive group's drawing takes the rule from the focused group's tab.
  let k := if s.drawingOther then (s.otherCur?.map (·.kind)).getD s.cur.kind else s.cur.kind
  let p := if k == .themeEditor || k == .welcome || k.isDiff || k.isMarkdown ||
      (k.isCad && !s.cadLayout.on) || k.isWeb || k == .library then
    { s.prefs with infoview := false } else s.prefs
  -- the pixel chrome's tab strip is always shown, as VS Code's
  let p := if s.pxGeom.isSome then { p with tabsAlways := true } else p
  -- the workspace-trust banner while the root or the active file is in restricted mode
  let p := { p with banner := s.trust.bannerShown }
  -- the ribbon of the CAD layout is drawn in points only
  let p := if s.cadLayout.on && s.pxGeom.isSome then { p with ribbonPt := VsM.ribbonH } else p
  -- VS Code's Welcome page and its settings-like pages (the Color Theme editor) have no resource,
  -- so no breadcrumbs; the terminal keeps its row
  -- the slim row of IDEiL's own sites has no breadcrumbs (`webSlim`)
  let slimWeb := match k with | .web w => s.webSlim w | _ => false
  if s.pxGeom.isSome && (k == .welcome || k == .themeEditor || k == .library || slimWeb) then
    { p with chrome := { p.chrome with breadcrumbs := false } } else p

/-- True if the command bar row of the GUI is shown in the window `g`. -/
def State.barShownPx (p : LayoutPrefs) (g : PxGeom) : Bool :=
  Layout.barShown p (g.winW * 100 / max g.cellW 1) 8

/-- What the point layout lays out the window `g` from (`Layout.Points.Input`):

* the pane sizes in points of the preferences `p` (from the cells, when the points are not known
  yet);
* the automatic height of the panel (`State.panelAutoPt`). This is a third of the height of the
  window when the layout was first made. It is kept after that, as the first panel size of VS Code.
  Before that, it is a third of this window. A height that the user set (`panelRows` and `panelPt`)
  is kept;
* the proportions of the editor groups. -/
def State.pointInput (s : State) (p : LayoutPrefs) (g : PxGeom) : Layout.Points.Input :=
  let cw := max g.cellW 1
  let ch := max g.cellH 1
  let top := Layout.cardsTop (State.barShownPx p g || g.titleInset > 0) p.banner p.ribbonPt
  let head := 2 + VsM.paneTitleH
  let panel := match p.panelRows with
    | none => if s.panelAutoPt > 0 then s.panelAutoPt else g.winH / 3
    | some r => if p.panelPt > 0 then p.panelPt else head + (r - min r 1) * ch / 100
  let split : Layout.Points.Split := if s.other?.isNone then .one else
    if s.cadLayout.on then
      (if s.cadLayout.widthPt == 0 then .even else .left s.cadLayout.widthPt) else
    match p.splitProp with
    | some (l, r) => .ratio l r
    | none => if p.splitWidth == 0 then .even
      else .right (if p.splitPt > 0 then p.splitPt else Layout.splitPtOf p.splitWidth cw)
  { winW := g.winW, top, bottom := Layout.cardsBottom g.winH p.statusBar,
    side := if p.sidebarPt > 0 then p.sidebarPt else p.sidebarWidth * cw / 100,
    sideShown := p.sidebar,
    info := if p.infoPt > 0 then p.infoPt else (p.infoWidth * cw + 99) / 100,
    infoShown := p.infoview, split, panel, panelShown := s.build.visible }

/-- `l` with the cells of its editor tiles drawn moved up by the part of a row that their tabs are
scrolled by (`PxTile.dy`). `sub1` is for the tile of the focused group (`editor`), and `sub2` for
the tile of the other group (`editor2`). -/
def Layout.scrolledBy (l : Layout) (sub1 sub2 : Nat) (fixed1 fixed2 : Nat := 0) : Layout :=
  if sub1 == 0 && sub2 == 0 then l else
  { l with px := l.px.map fun p =>
      { p with tiles := p.tiles.map fun t =>
          if t.name == "editor" then { t with dy := sub1, fixed := fixed1 }
          else if t.name == "editor2" then { t with dy := sub2, fixed := fixed2 } else t } }

/-- `l` with the `tail` under the whole rows of its editor tiles (`PxTile.tail`), kept only for a
group whose tab scrolls by points. `ed1` is for the focused group, and `ed2` for the other group.
The other tab kinds draw their own page and show no row in part. -/
def Layout.tailsFor (l : Layout) (ed1 ed2 : Bool) : Layout :=
  if ed1 && ed2 then l else
  { l with px := l.px.map fun p =>
      { p with tiles := p.tiles.map fun t =>
          if (t.name == "editor" && !ed1) || (t.name == "editor2" && !ed2) then { t with tail := 0 }
          else t } }

/-- `l` with the cells of its infoview tile drawn moved up by `sub` hundredths of a point. This is
the part of a row that the body of the infoview is scrolled by (`InfoviewState.subShown`). -/
def Layout.infoScrolledBy (l : Layout) (sub : Nat) : Layout :=
  if sub == 0 then l else
  { l with px := l.px.map fun p =>
      { p with tiles := p.tiles.map fun t =>
          if t.name == "infoview" then { t with dy := sub } else t } }

/-- `l` with the cells of its panel tile drawn moved up by `sub` hundredths of a point. This is the
part of a line that the build output is scrolled by (`BuildPanel.subShown`). Its first `fixed` rows
(the button row over the output) are kept in place. -/
def Layout.panelScrolledBy (l : Layout) (sub fixed : Nat) : Layout :=
  if sub == 0 then l else
  { l with px := l.px.map fun p =>
      { p with tiles := p.tiles.map fun t =>
          if t.name == "panel" then { t with dy := sub, fixed } else t } }

/-- The build output's rows in a panel `h` rows high (its header and button row taken off). -/
def State.buildBodyRows (s : State) (h : Nat) : Nat :=
  h - min h (1 + Panel.buttonRows s.panel.tab s.build.data.running)

/-- True if a tab of this kind scrolls by points with pixel chrome (as the editor, diff editor and
Markdown preview of VS Code do). These are text, diff and Markdown preview tabs. The other kinds
scroll by rows, or they do not scroll (Welcome scrolls by its own points, an image zooms, a web page
scrolls itself). -/
def EditorDoc.scrollsByPt (d : EditorDoc) : Bool :=
  d.kind == .text || d.kind.isDiff || d.kind.isMarkdown

/-- The part of a row a tab is scrolled by, as drawn: `scrollSub` for the kinds that scroll by
points (`scrollsByPt`), 0 for the others. -/
def EditorDoc.subShown (d : EditorDoc) : Nat := if d.scrollsByPt then d.scrollSub else 0

/-- The rows at the top of a tab's text area that do not scroll: a Markdown preview's toolbar. -/
def EditorDoc.fixedRows (d : EditorDoc) : Nat := if d.kind.isMarkdown then 1 else 0

/-- The rows of the side bar in points, with pixel chrome and the OUTLINE section on:
`(top, bottom)`. They go from under the title of the side bar to the bottom edge of the card less
its border. Else the value is `none`. -/
def State.sideRowsPt? (s : State) (l : Layout) : Option (Nat × Nat) := do
  let p ← l.px
  if l.sidebar.isEmpty || !s.prefs.chrome.outlineSection then none
  let bottom := p.sidebar.y + p.sidebar.h - min (p.sidebar.y + p.sidebar.h) 1
  return (p.sidebar.y + 1 + VsM.paneTitleH, bottom)

/-- The smallest OUTLINE section a sash drag leaves: its header and one row (VS Code's pane
minimum, a header and a little body). -/
def State.outlineMinPt : Nat := FileTree.headerPt + VsM.rowH

/-- The smallest tree a sash drag leaves above the OUTLINE section: its folder's header and one
row. -/
def State.treeMinPt : Nat := FileTree.headerPt + VsM.rowH

/-- The height `pt` of the OUTLINE section (with its header), clamped to what the rows
`(top, bottom)` of the side bar hold. It is at least `outlineMinPt`, and it leaves `treeMinPt` to
the tree. -/
def State.outlineClamp (top bottom pt : Nat) : Nat :=
  let room := bottom - min bottom top
  max outlineMinPt (min pt (room - min room treeMinPt))

/-- The automatic height of the OUTLINE section in points (when its sash set none), with its header.
It is a row for each symbol (at least one), and at most half of the rows of the side bar, `room`
points. It follows the window by points. Thus the header of the section moves with the bottom of the
window, and does not jump back a row. -/
def State.outlineAutoPt (s : State) (room : Nat) : Nat :=
  min (FileTree.headerPt + max 1 s.cur.symbols.size * VsM.rowH) (room / 2)

/-- The y of the header of the OUTLINE section with pixel chrome. The section must be expanded, and
the side bar tall enough for the two minimums. It is the bottom of the card less the height of the
section in points, clamped. The height is the one that its sash set (`LayoutPrefs.outlinePt`), else
the automatic height (`outlineAutoPt`). Else the value is `none`, and the section is in rows, as in
the terminal. -/
def State.outlineTopPt? (s : State) (l : Layout) : Option Nat := do
  if !s.outlineOpen then none
  let (top, bottom) ← s.sideRowsPt? l
  if bottom < top + outlineMinPt + treeMinPt then none
  let pt := if s.prefs.outlinePt == 0 then s.outlineAutoPt (bottom - top) else s.prefs.outlinePt
  return bottom - outlineClamp top bottom pt

/-- How many rows, at most `fuel`, fit one below another from `y` to `t`, plus `k`. The rows start
from row `k`, and `h` gives the height of each. -/
def rowsWithin (h : Nat → Nat) (t : Nat) : (fuel k y : Nat) → Nat
  | 0, k, _ => k
  | fuel + 1, k, y => if y + h k ≤ t then rowsWithin h t fuel (k + 1) (y + h k) else k

/-- With the height of the OUTLINE section in points (`outlineTopPt?`): the whole rows of the tree
above the section. Also the whole symbol rows of the section under its header. The rows of the tree
start from its first row shown, and its folder headers are 28 points. The value is `none` without
pixel chrome. -/
def State.outlineFit? (s : State) (l : Layout) : Option (Nat × Nat) := do
  let t ← s.outlineTopPt? l
  let (top, bottom) ← s.sideRowsPt? l
  let rs := s.tree.rows
  let n := rowsWithin (fun k => FileTree.rowPt rs (s.tree.scroll + k)) t 400 0 top
  return (n, (bottom - min bottom (t + FileTree.headerPt)) / VsM.rowH)

/-- `l` with the side bar rows that the points of the OUTLINE section give, when its height is set
in points. `outlineFit?` gives the whole rows of the tree, the header, and the whole rows of the
section. -/
def Layout.withOutlineFit (l : Layout) (s : State) : Layout :=
  match s.outlineFit? l with
  | some (tr, br) => { l with sidebar := { l.sidebar with h := tr + 1 + br } }
  | none => l

/-- Where each pane goes for the window size of the state. In the terminal, this is `Layout.compute`
over the cells. With pixel chrome, it is the point layout (`Layout.Points`) over the points of the
window, and the cells derived from it (`Layout.Points.cells`). Thus the layout is a function of only
the state and the window size in points. Then each pane is put in points (`Layout.withPx`). -/
def layout (s : State) : Layout :=
  let p := s.layoutPrefs
  let findRows := (s.find?.map (·.rows)).getD 0
  let lc2 := (s.otherCur?.map (·.buf.lineCount)).getD 0
  match s.pxGeom with
  | some g =>
    let i := s.pointInput p g
    let pn := Layout.Points.panes i
    Layout.Points.cells p i pn g.cellW g.cellH (State.barShownPx p g) p.banner s.docCount findRows
      s.buf.lineCount (s.other?.map fun _ => s.activeGroup == 1) lc2
    -- the tree's 22 point rows, then every pane in points
    |>.pxSidebar s.pxGeom
    |>.withPx s.pxGeom
    -- the OUTLINE section's height in points, when its sash set one
    |>.withOutlineFit s
    -- the editor tiles moved by the part of a row their tabs are scrolled by
    |>.scrolledBy s.cur.subShown ((s.otherCur?.map (·.subShown)).getD 0) s.cur.fixedRows
      ((s.otherCur?.map (·.fixedRows)).getD 0)
    -- and the infoview's
    |>.infoScrolledBy s.infoTab.info.subShown
    -- the row in part under the whole rows for the tabs that scroll by points
    |>.tailsFor s.cur.scrollsByPt ((s.otherCur?.map (·.scrollsByPt)).getD true)
    -- and the build output's
    |> fun l => if s.panel.tab != .build then l else
      l.panelScrolledBy (s.build.subShown (s.buildBodyRows l.panel.h))
        (Panel.buttonRows .build s.build.data.running)
  | none =>
  -- the gutter follows the line count, of the other group's tab too
  let go (p : LayoutPrefs) :=
    Layout.compute p s.cols s.rows s.docCount s.build findRows s.buf.lineCount
      (s.other?.map fun _ => (s.prefs.splitWidth, s.activeGroup == 1)) lc2
  let l := go p
  -- the infoview yields to a split that would not fit beside it (the user's groups stay; the
  -- preference is kept, so the infoview shows again once both fit)
  if s.other?.isSome && p.infoview && l.splitBorder.isEmpty then
    let l' := go { p with infoview := false }
    if l'.splitBorder.isEmpty then l else l'
  else l

/-- The pane sizes made those of the points (GUI with pixel chrome):

* After a zoom (the cell size changed after the last sync), the cells follow the points.
* Else a change of the cells (a key, a double click, the config, the session) sets the points (`n`
  cells: `n × cell`). Points that are not known yet (an old config) come from the cells.

Then the panes keep the sizes that the point layout gives them. The split views of VS Code also keep
the sizes of their views from one layout to the next. Thus a side bar that gave way to a narrow
window stays at that width when the window grows again (the editor takes the room). A split read
from a session gets its proportions. -/
def State.syncPanePts (s : State) : State := Id.run do
  let some g := s.pxGeom | return s
  let cw := max g.cellW 1
  let ch := max g.cellH 1
  let cellsOf (pt : Nat) : Nat := (pt * 100 + cw / 2) / cw
  let ptOf (c : Nat) : Nat := c * cw / 100
  let head := 2 + VsM.paneTitleH
  let rowsOf (pt : Nat) : Nat := 1 + (pt - min pt head) * 100 / ch
  let ptOfRows (r : Nat) : Nat := head + (r - min r 1) * ch / 100
  let zoom := s.paneCell != (0, 0) && s.paneCell != (g.cellW, g.cellH)
  let mut p := s.prefs
  if zoom then
    if p.sidebarPt > 0 then p := { p with sidebarWidth := cellsOf p.sidebarPt }
    if p.infoPt > 0 then p := { p with infoWidth := p.infoPt * 100 / cw }
    if p.splitPt > 0 && p.splitWidth > 0 then
      p := { p with splitWidth := Layout.splitCellsOf p.splitPt cw }
    if p.panelPt > 0 && p.panelRows.isSome then p := { p with panelRows := some (rowsOf p.panelPt) }
  else
    if p.sidebarPt == 0 || cellsOf p.sidebarPt != p.sidebarWidth then
      p := { p with sidebarPt := ptOf p.sidebarWidth }
    if p.infoPt == 0 || p.infoPt * 100 / cw != p.infoWidth then
      p := { p with infoPt := (p.infoWidth * cw + 99) / 100 }
    if p.splitWidth == 0 then p := { p with splitPt := 0, splitProp := none }
    else if p.splitPt == 0 || Layout.splitCellsOf p.splitPt cw != p.splitWidth then
      p := { p with splitPt := Layout.splitPtOf p.splitWidth cw, splitProp := none }
    match p.panelRows with
    | none => p := { p with panelPt := 0 }
    | some r =>
      if p.panelPt == 0 || rowsOf p.panelPt != r then p := { p with panelPt := ptOfRows r }
  -- the sizes the layout gave, and the cells that follow from them
  let l := layout { s with prefs := p }
  if l.sidePt > 0 then p := { p with sidebarPt := l.sidePt, sidebarWidth := cellsOf l.sidePt }
  if l.infoPt > 0 then p := { p with infoPt := l.infoPt, infoWidth := l.infoPt * 100 / cw }
  if l.splitPt > 0 && p.splitWidth > 0 then
    let room := (l.px.map (·.splitRoom)).getD 0
    p := { p with splitPt := l.splitPt, splitWidth := Layout.splitCellsOf l.splitPt cw,
                  splitProp := p.splitProp.orElse fun _ =>
                    some (room - min room l.splitPt, l.splitPt) }
  if p.panelRows.isSome && l.panelPt > 0 then
    p := { p with panelPt := l.panelPt, panelRows := some (rowsOf l.panelPt) }
  -- the panel's automatic height: a third of the window at the first layout, then the height the
  -- layout gave it (VS Code's grid keeps a view's size while the window changes)
  let auto := if s.panelAutoPt > 0 then s.panelAutoPt else g.winH / 3
  let auto := if p.panelRows.isNone && l.panelPt > 0 then l.panelPt else auto
  if p == s.prefs && s.paneCell == (g.cellW, g.cellH) && auto == s.panelAutoPt then return s
  return { s with prefs := p, paneCell := (g.cellW, g.cellH), panelAutoPt := auto }

/-- The split view of a sash of kind `k` in the point layout of `i`, the index of the sash in it,
and an offset. The offset changes the end of the view before the sash into the point that the
pointer holds. It is in points along the axis of the split view. The value `none` means that it is
not a sash, or that there is no split. -/
def pointSashOf (i : Layout.Points.Input) (k : Drag) : Option (SplitView × Nat × Nat) :=
  match k with
  | .sidebarBorder => some (Layout.Points.row i, Layout.Points.sideSash, 0)
  | .infoBorder => some (Layout.Points.row i, Layout.Points.infoSash, 0)
  -- the pointer holds the panel card's top edge, a gap under the editor card
  | .panelHeader => some (Layout.Points.column i, Layout.Points.panelSash, i.top + VsM.gap)
  | .splitBorder =>
    let pn := Layout.Points.panes i
    let room := Layout.Points.groupRoom i pn.editor
    (Layout.Points.proportionsOf i.split room).map fun (l, r) =>
      -- the groups start at the editor card's inner left edge
      (Layout.Points.groups l r room, Layout.Points.splitSash,
        Layout.Points.actPt + pn.side + VsM.gap + 1)
  | _ => none

/-- A sash of the pixel chrome dragged to `pos`, as the split views of VS Code drag a sash
(`SplitView.dragStart`, `dragTo`, `dragEnd`). `pos` is in points along its axis. It is x for the
border of the side bar, the infoview and the split, and y for the top edge of the panel. The drag
works in these steps:

1. The first motion starts the drag from the point where the pointer was pressed (`State.pressPt?`).
   When no press point is known, it is the position of the sash.
2. Each motion resizes by the travel of the pointer from there. The views on the two sides are
   clamped to their limits. The side bar snaps shut more than half its minimum below it, and opens
   again when dragged back.
3. The new sizes become the sizes of the panes (for the split, its proportions).

Other drags, and `s` without pixel geometry, do not change. -/
def State.sashDragTo (s : State) (k : Drag) (pos : Nat) : State := Id.run do
  let some g := s.pxGeom | return s
  let cw := max g.cellW 1
  let ch := max g.cellH 1
  let i := s.pointInput s.layoutPrefs g
  let some (sv, idx, origin) := pointSashOf i k | return s
  -- measured from the press, as VS Code's sash: a press beside the border's exact point does not
  -- make the border jump to the pointer
  let pressed := s.pressPt?.map fun (x, y) => if k == .panelHeader then y else x
  let (d, start) := s.sash?.getD
    (sv.dragStart idx, pressed.getD (origin + sv.offsets.getD (idx + 1) 0))
  let sv := (sv.dragTo d ((pos : Int) - start)).dragEnd
  let at_ (n : Nat) := SplitView.itemAt sv.items n
  let mut p := s.prefs
  match k with
  | .sidebarBorder | .infoBorder =>
    let sd := at_ 1
    let pt := if sd.visible then sd.size else sd.cachedSize.getD p.sidebarPt
    p := { p with sidebar := sd.visible, sidebarPt := pt,
                  sidebarWidth := (pt * 100 + cw / 2) / cw }
    let inf := at_ 4
    if inf.visible && i.infoShown then
      p := { p with infoPt := inf.size, infoWidth := inf.size * 100 / cw }
  | .panelHeader =>
    let pt := (at_ 2).size
    let head := 2 + VsM.paneTitleH
    p := { p with panelPt := pt, panelRows := some (1 + (pt - min pt head) * 100 / ch) }
  | _ =>
    let (l, r) := ((at_ 0).size, (at_ 1).size)
    -- the border of the CAD layout is not the split of the ordinary window
    if s.cadLayout.on then
      return { s with cadLayout := s.cadLayout.setWidth l, sash? := some (d, start) }
    p := { p with splitProp := some (l, r), splitPt := r, splitWidth := Layout.splitCellsOf r cw }
  return { s with prefs := p, sash? := some (d, start) }

/-- The pane sizes to save: the points, and the cells at the default editor font (Menlo 12, which a
terminal or an older build reads). Thus the cells written do not depend on the zoom in force. -/
def State.savedPanes (s : State) : LayoutPrefs × PanePts :=
  let p := s.prefs
  match s.pxGeom with
  | none => (p, { sidebar := (some p.sidebarPt).filter (· > 0),
                  info := (some p.infoPt).filter (· > 0),
                  panel := (some p.panelPt).filter (· > 0),
                  split := (some p.splitPt).filter (· > 0) })
  | some g =>
    -- the cell size at 12 points (Menlo's advance and line height scale with the size)
    let cw := max 1 (g.cellW * 12 / max g.fontPt 1)
    let ch := max 1 (g.cellH * 12 / max g.fontPt 1)
    let cellsOf (pt : Nat) : Nat := (pt * 100 + cw / 2) / cw
    let head := 2 + VsM.paneTitleH
    let p := { p with
      sidebarWidth := if p.sidebarPt > 0 then max Layout.minSidebarWidth (cellsOf p.sidebarPt)
        else p.sidebarWidth
      infoWidth := if p.infoPt > 0 then max Layout.minInfoWidth (cellsOf p.infoPt) else p.infoWidth
      splitWidth := if p.splitPt > 0 && p.splitWidth > 0 then cellsOf p.splitPt else p.splitWidth
      panelRows := if p.panelPt > 0 then
          p.panelRows.map fun _ => max 2 (1 + (p.panelPt - min p.panelPt head) * 100 / ch)
        else p.panelRows }
    (p, { sidebar := (some p.sidebarPt).filter (· > 0), info := (some p.infoPt).filter (· > 0),
          panel := (some p.panelPt).filter (· > 0),
          split := (some p.splitPt).filter (· > 0) })

/-- The message of a panel that cannot show. `Layout.panelHeight` must have 12 rows under the
command bar, so with the bar shown the window must have 13. -/
def State.panelTooSmallMsg (s : State) : String :=
  let need := if (layout s).commandBar.isEmpty then 12 else 13
  s!"The panel needs at least {need} rows (now {s.rows})"

/-- The region under a cell with the GUI's wide border hits (`Layout.hit … wide`). -/
def State.hitAt (s : State) (col row : Nat) : Option Region := (layout s).hit col row s.isGui

namespace State

/-- The tab whose label covers screen column `col` of the tab bar (which starts at `x0`), as
`tabBarItems` lays out the bar. The `Bool` tells if the column is on the close button of the tab. -/
def tabAt (s : State) (x0 col : Nat) : Option (Nat × Bool) :=
  let (_, _, items) := s.tabBarItems (layout s).tabBar.w
  (items.find? fun (_, x, l) => x0 + x ≤ col && col < x0 + x + Ideil.Term.listWidth l.toList).map
    fun (i, x, l) =>
      -- the label's last two cells (`× `) are the close button
      let w := Ideil.Term.listWidth l.toList
      (i, s.prefs.chrome.tabClose && x0 + x + w ≤ col + 2)

end State

namespace State

/-- Rows for buffer text (minus message line, status bar, tab bar and build panel, and a
Markdown preview's toolbar row). -/
def editorRows (s : State) : Nat :=
  (layout s).text.h - (if s.cur.kind.isMarkdown then 1 else 0)

/-- The columns of the editor area, with the gutter. -/
def editorCols (s : State) : Nat := let l := layout s; l.gutter.w + l.text.w

/-- True if the goals pane is really drawn (it must have enough width). -/
def goalsVisible (s : State) : Bool := (layout s).infoview.w > 0

/-- Columns of the text area (without the gutter). In the cards of a tab shown as rows, a line ends
three cells before the right end, inside the border. -/
def textCols (s : State) : Nat :=
  (layout s).text.w - (if s.cur.fold.rowsOn && s.pxGeom.isSome then 3 else 0)

/-- True if the active document has unsaved changes. -/
def dirty (s : State) : Bool := s.doc.dirty

/-- `s` with the caret in text that is on screen. A caret that came into a hidden line opens the
fold or the row that hides it (as VS Code does), except a caret that stands for its closed row
(`Folding.parked?`). -/
def revealCaret (s : State) : State :=
  let f := s.cur.fold
  let p := s.buf.cur
  if !f.map.hides p.line || f.parked? == some p then s else
  s.modifyFold fun f => { f.reveal p.line with parked? := none }

/-- `ensureVisible` in the vertical direction for a tab that hides lines (`folded`). The caret's row
comes on screen. This is the header of its row for a caret that stands for a closed row, and the
header is shown with the first line of an open one. -/
def scrollToCaretRow (s : State) : State := Id.run do
  let h := max s.editorRows 1
  let d := s.cur
  let m := d.fold.map
  let p := s.buf.cur
  let c := m.lineRow p.line
  let hidden := m.hides p.line
  -- the rows to show: `[a, b]`
  let a := m.groupRow (m.owner p.line)
  let a := if c - a < h then a else c
  let above := match m.bandAt? p.line with | some b => b.above | none => 1
  let b := if hidden then a + min (h - 1) (above - 1) else c
  let onScreen (s : State) : Bool :=
    if hidden then s.cur.topRow ≤ a && b < s.cur.topRow + h
    else ((s.viewRows h).rowOf? p.line).isSome
  let top := d.topRow
  if onScreen s then
    -- the caret on a row scrolled out in part: the row is shown whole
    return if c == top && d.scrollSub > 0 then s.setTopRow top 0 else s
  if s.centerJump then
    return s.setTopRow (min (c - h / 2) (m.total s.buf.lineCount - h)) 0
  if a < top then return s.setTopRow a 0
  -- rows of display math push the caret down: the view goes on until it is on screen
  let mut t := b + 1 - h
  for _ in [0:h] do
    if onScreen (s.setTopRow t 0) || t ≥ c then break
    t := t + 1
  return s.setTopRow t 0

/-- Scrolls so that the cursor is visible. A fold or a row that hides it opens (`revealCaret`), and
a selection has whole closed rows (`wholeSelection`). -/
def ensureVisible (s : State) : State :=
  let s := s.revealCaret.wholeSelection
  let folded := s.folded
  let s := if folded then s.scrollToCaretRow else s
  let p := s.buf.cur
  let h := max s.editorRows 1
  let w := max s.textCols 1
  let off := !folded && (p.line < s.scrollLine || p.line ≥ s.scrollLine + h)
  -- a jump to an off-screen line centres it (clamped to the last full screen)
  let sl := if s.centerJump && off then
      min (p.line - h / 2) (s.buf.lineCount - min s.buf.lineCount h)
    else if folded then s.scrollLine
    else if p.line < s.scrollLine then p.line
    else if p.line ≥ s.scrollLine + h then p.line + 1 - h else s.scrollLine
  -- math preview: display blocks take rows, so the caret's row is counted from the top
  let sl := if !s.mathActive || folded || p.line < sl then sl else Id.run do
    let mut sl := sl
    let mut rows :=
      (List.range (p.line - sl)).foldl (fun n i => n + 1 + s.mathExtraRows (sl + i)) 0
    while rows ≥ h && sl < p.line do
      rows := rows - (1 + s.mathExtraRows sl)
      sl := sl + 1
    return sl
  -- horizontal scroll in cells: advance `scrollCol` (a codepoint index) until the
  -- cells from it to the cursor leave room for the cursor's own cell
  let sc := if p.col < s.scrollCol then p.col
    else if s.mathActive && !(s.lineMap p.line).isIdentity then Id.run do
      -- math preview: the cells through the map at candidate scrolls, the first scroll that
      -- shows the caret found by halving (each try maps the line once, so a far jump costs the
      -- logarithm of the distance, not the distance), no farther than the drawn part's end
      let hides (sc : Nat) : Bool := (s.lineMapAt p.line sc).toDisplay p.col ≥ w
      let cap := min p.col (s.lineMap p.line).chars.size
      if !hides s.scrollCol || cap ≤ s.scrollCol then return s.scrollCol
      if hides cap then return cap
      -- `hides lo` and `!hides hi` throughout
      let mut lo := s.scrollCol
      let mut hi := cap
      for _ in [0:64] do
        if hi ≤ lo + 1 then break
        let mid := (lo + hi) / 2
        if hides mid then lo := mid else hi := mid
      return hi
    else Id.run do
    -- a caret past the drawn part of a line the editor cuts (`Text.renderLimit`) is drawn after
    -- the marker: the cells up to the marker's end are revealed, and only the drawn part is read
    let line := s.buf.getLine p.line
    let cut := Text.cutForView line && p.col > Text.renderLimit && !s.cur.renderAll
    let pc := if cut then Text.renderLimit else p.col
    let seg := (Text.window line s.scrollCol (pc - min pc s.scrollCol)).toList
    let mut sc := s.scrollCol
    -- columns past the end of the line count one cell each
    let mut width := Ideil.Term.listWidth seg + (pc - min pc s.scrollCol - seg.length) +
      (if cut then overflowCells line.length else 0)
    let mut rest := seg
    while width ≥ w do
      match rest with
      | c :: cs => width := width - Ideil.Term.charWidth c; rest := cs
      | [] => width := width - 1
      sc := sc + 1
    return if cut then min sc pc else sc
  -- the caret on the first row, partly scrolled out at the top: the row is shown whole (VS
  -- Code reveals the caret's line)
  let s := s.setScroll sl sc
  if p.line == sl && !folded && s.scrollSub > 0 then s.setScrollPos sl 0 else s

/-- True if the active tab scrolls by points: the GUI with pixel chrome, and a text, diff or
Markdown preview tab (`EditorDoc.scrollsByPt`). The terminal UI and the other tab kinds scroll by
whole rows. -/
def pixelScroll (s : State) : Bool := s.pxGeom.isSome && s.cur.scrollsByPt

/-- The row height of the editor in hundredths of a point (the cell height, and 100 without pixel
geometry). -/
def rowHund (s : State) : Nat := max ((s.pxGeom.map (·.cellH)).getD 100) 1

/-- The editor's scroll position in hundredths of a point: the rows above the first row shown
(`EditorDoc.topRow`, the lines above `scrollLine` in a tab that hides nothing) of `rowHund`, and
`scrollSub` below them. -/
def scrollPos (s : State) : Nat := s.cur.topRow * s.rowHund + s.scrollSub

/-- Scrolls the active text tab by `d` whole points (+ down), as the editor of VS Code scrolls by
pixels. The position is kept between the top and the top of the last line. The first row shown is
the position over the row height (`scrollLine`), and the rest is `scrollSub`. Without `pixelScroll`,
it scrolls by the rows of `d` points (rounded toward zero). -/
def scrollByPt (s : State) (d : Int) : State :=
  let rh := s.rowHund
  let mx := s.cur.lastTopRow * rh
  let pos := min mx (Int.toNat (Int.ofNat s.scrollPos + d * 100))
  if s.folded then s.setTopRow (pos / rh) (if s.pixelScroll then pos % rh else 0)
  else if s.pixelScroll then s.setScrollPos (pos / rh) (pos % rh)
  else s.setScrollLine (pos / rh)

/-- Scrolls the active text tab so that row `r` of the document is the first one shown, not past the
last position (`EditorDoc.lastTopRow`). In a tab that hides nothing, the rows are its lines. -/
def scrollToRow (s : State) (r : Nat) : State :=
  let r := min r s.cur.lastTopRow
  if s.folded then s.setTopRow r 0 else s.setScrollLine r

/-- The rows after the text area of the focused group that its tile shows in part
(`PxTile.rowsAfter`). Its rows are moved up by part of a row, or the pane has points under its whole
rows. The value is 0 in the terminal. -/
def textRowsAfter (s : State) (l : Layout := layout s) : Nat :=
  match l.px with
  | some p => ((p.tiles.find? (·.name == "editor")).map (·.rowsAfter p.geom.cellH)).getD 0
  | none => 0

/-- The view height of the editor in hundredths of a point: the whole rows of its text area and the
points under them (`PxTile.tail`). Without pixel geometry, it is the rows times `rowHund`. -/
def textViewHund (s : State) (l : Layout := layout s) : Nat :=
  let tail := match l.px with
    | some p => ((p.tiles.find? (·.name == "editor")).map (·.tail)).getD 0
    | none => 0
  l.text.h * s.rowHund + tail

/-- `s` with the row drawn at text area row `k` (from 0) made whole. VS Code also reveals the line
that a press puts the caret on:

* a first row moved up under the top is shown from its top;
* a row cut by the bottom (the rows after the whole rows) is scrolled up to end at the bottom.

Other rows, and the terminal, do not change. -/
def revealTextRow (s : State) (k : Nat) : State :=
  if !s.pixelScroll then s else
  if k == 0 && s.scrollSub > 0 then s.setScrollPos s.scrollLine 0 else
  let bottom := (k + 1) * s.rowHund
  let view := s.textViewHund + s.scrollSub
  if bottom ≤ view then s else s.scrollByPt (Int.ofNat ((bottom - view + 99) / 100))

/-- The screen row that a GUI mouse event over the text area of the focused group stands for: the
row drawn under its point. In an editor scrolled by part of a row (`PxTile.dy`), the bottom of the
text area shows part of the row after it, `text.y + text.h`. There the hit map gives its last row,
which keeps the region correct. In all other places, it is the row of the event itself. This is the
cell of the hit map, a scripted cell, or the cell of the terminal. -/
def textRowOf (s : State) (m : Ideil.Term.Mouse) : Nat :=
  match m.pt, (layout s).px with
  | some (x, y), some p =>
    match p.tiles.find? fun t => t.name == "editor" && t.inPart with
    | some t =>
      if (p.tileRect t).contains x y then
        t.src.y + p.tileRowAt t y
      else m.row
    | none => m.row
  | _, _ => m.row

/-- True if screen cell (`col`, `row`) is on the row after the text area, in the columns of the text
(`textRowOf`). An editor scrolled by part of a row shows this row at its bottom. -/
def onRowAfterText (s : State) (col row : Nat) : Bool :=
  let l := layout s
  let t := l.text
  s.textRowsAfter l > 0 && row ≥ t.y + t.h && row < t.y + t.h + s.textRowsAfter l &&
    t.x ≤ col && col < t.x + t.w

/-- Narrowest terminal that shows the goals pane. -/
def goalsMinCols (s : State) : Nat := s.prefs.infoWidth + Layout.infoReserve

/-- The cells that the text can scroll past the end of the widest line. These are the
`editor.scrollBeyondLastColumn` of VS Code (4 columns) and, with pixel chrome, the overlay scrollbar
of the editor. The scrollbar is 14 points, as VS Code adds `verticalScrollbarWidth` to the content
width. -/
def scrollBeyondCols (s : State) : Nat :=
  4 + match s.pxGeom with
    | some g => (1400 + g.cellW - 1) / max g.cellW 1
    | none => 0

/-- The cells that a line on screen can fill: the width of the text area less `scrollBeyondCols` (at
least 1). -/
def scrollRoom (s : State) : Nat :=
  let w := max s.textCols 1
  max (w - min w s.scrollBeyondCols) 1

/-- The buffer lines on screen, from `scrollLine`. -/
def linesOnScreen (s : State) : List String :=
  if s.folded then
    ((s.viewRows (max s.editorRows 1)).rows.filter (·.2 == .text)).toList.map
      fun (l, _) => s.buf.getLine l
  else
  let last := min (s.scrollLine + max s.editorRows 1) s.buf.lineCount
  (List.range (last - min last s.scrollLine)).map fun i => s.buf.getLine (s.scrollLine + i)

/-- How many codepoints from the head of `cs` fit in `budget` cells (`Ideil.Term.charWidth`). It
also tells if one more does not fit (`true`), or if `cs` comes to its end (`false`). -/
def fitCount (cs : List Char) (budget : Nat) : Nat × Bool := Id.run do
  let mut used := 0
  let mut n := 0
  for c in cs do
    let w := Ideil.Term.charWidth c
    if used + w > budget then return (n, true)
    used := used + w
    n := n + 1
  return (n, false)

/-- The first codepoint column from which line `l`, as the editor draws it, fits in `room` cells.
This is the drawn part (`Text.shownPart`) and the marker of a cut line (`overflowCells`). The value
is 0 when the full line fits.

The line is read backwards from the end of the drawn part. The last `room + 1` codepoints are
enough, unless zero-width marks among them leave cells over (then the full drawn part is read). The
cost is the cells shown, at most `Text.renderLimit` codepoints, whatever the length of the line.
With `all` (the render limit off for the editor), the full line is drawn, without a marker. It is
then read back from its end over at most `room + 1 + Text.renderLimit` codepoints. -/
def fitFrom (l : String) (room : Nat) (all : Bool := false) : Nat :=
  let t := if all then l else Text.shownPart l
  let n := t.length
  let budget := room - min room (if all then 0 else overflowCells l.length)
  let tail (k : Nat) : List Char := (t.takeEnd k).toString.toList.reverse
  let k := budget + 1
  let (j, full) := fitCount (tail k) budget
  if full || k ≥ n then n - j else
  let k2 := min n (k + Text.renderLimit)
  n - (fitCount (tail k2) budget).1

/-- The largest horizontal scroll (a codepoint index, as `scrollCol`) that the lines on screen
permit. This is the first column from which the widest of these lines still fills the width of the
text area (`fitFrom`). The line has `scrollBeyondCols` after its end. It is 0 when each line on
screen fits.

This is as the maximum `scrollLeft` of VS Code after a layout. VS Code measures its widest line
again from the lines that it renders, which stop at `editor.stopRenderingLineAfter` with their
marker. Each line is read back from its drawn end over only the cells of the room. -/
def maxScrollCol (s : State) : Nat :=
  let room := s.scrollRoom
  s.linesOnScreen.foldl (fun m l => max m (fitFrom l room s.cur.renderAll)) 0

/-- True if `sc ≤ maxScrollCol`: some line on screen, shown from codepoint `sc - 1`, is wider than
`scrollRoom`. `fitFrom` reads each line back from its drawn end over only the cells of the room.
Thus a very long line costs no more than a short one. -/
def scrollColAllowed (s : State) (sc : Nat) : Bool :=
  let room := s.scrollRoom
  sc == 0 || s.linesOnScreen.any fun l => fitFrom l room s.cur.renderAll ≥ sc

/-- The scroll of the shown text, kept and only clamped to the new maximum, in the two axes. The
vertical scroll is clamped to the last line (the maximum of the wheel), and the horizontal scroll to
`maxScrollCol`. Other tab kinds (a diff, a preview, an image) keep their scroll unchanged. -/
def clampScroll (s : State) : State :=
  if s.cur.kind != .text then s else
  let s := if s.folded && s.cur.topRow ≥ s.cur.lastTopRow then s.setTopRow s.cur.lastTopRow 0 else s
  let sl := min s.scrollLine (s.buf.lineCount - min s.buf.lineCount 1)
  let s := if sl == s.scrollLine then s else s.setScrollLine sl
  -- the last line's top is the deepest position
  let s := if sl + 1 ≥ s.buf.lineCount && !s.folded && s.scrollSub > 0 then s.setScrollPos sl 0
    else s
  if s.scrollColAllowed s.scrollCol then s else
  s.setScroll s.scrollLine (min s.scrollCol s.maxScrollCol)

/-- `(top, sub)` over rows of `h`: `sub` brought below `h` when `top` moves on by the whole rows in
it. This is the normal form of a position whose row height shrank under it. -/
def resplit (top sub h : Nat) : Nat × Nat := (top + sub / max h 1, sub % max h 1)

/-- The positions kept as a row and the part of it scrolled out, in their normal form, after the row
height changed. In the normal form, the part is below the height of the row. A zoom changes the
cell. These are the positions of each surface whose rows are the height of the editor cell:

* the editor position of each tab in the two groups. That of a text tab is kept at or above the top
  of its last line;
* the position of its infoview;
* the positions of the build output, of the completion list and of the scratch output.

The rows of the other lists keep their heights in points through a zoom. The result is `s` itself
when each position is already in its normal form (the check reads a few numbers for each tab). This
is the one normalization of a change of row height. The `resize` of the reducer, the geometry update
of the shell and `prepareFrame` before each frame all call it. -/
def normRowSubs (s : State) : State :=
  if s.pxGeom.isNone then s else
  let rh := s.rowHund
  let bad (d : EditorDoc) : Bool :=
    d.scrollSub ≥ rh || Infoview.InfoviewState.subShown d.info ≥ rh
  let fix (d : EditorDoc) : EditorDoc := Id.run do
    let mut d := d
    if d.scrollSub ≥ rh then
      let (l, sub) := resplit d.topRow d.scrollSub rh
      let last := d.lastTopRow
      d := if d.kind == .text && l ≥ last then d.atTopRow last else d.atTopRow l sub
    let i := d.info
    if Infoview.InfoviewState.subShown i ≥ rh then
      let (t, sub) := resplit i.scroll i.scrollSub rh
      d := { d with info := { i with scroll := t, scrollSub := sub, subAt := t } }
    return d
  let s := if s.docs.any bad || s.other?.any (·.docs.any bad) then s.mapAllDocs fix else s
  let b := s.build
  let s := match b.scroll with
    | some f =>
      if b.scrollSub < rh then s else
      let (f, sub) := resplit f b.scrollSub rh
      { s with build := { b with scroll := some f, scrollSub := sub } }
    | none => s
  let s := match s.completion? with
    | some c =>
      let h := max 1 (rh / 100)
      if c.scrollSub < h then s else
      let (t, sub) := resplit c.scroll c.scrollSub h
      { s with completion? := some { c with scroll := t, scrollSub := sub } }
    | none => s
  -- the scratch output, counted up from its newest row
  let sc := s.scratch
  if sc.scrollSub < rh then s else
  let (t, sub) := resplit sc.scroll sc.scrollSub rh
  { s with scratch := { sc with scroll := t, scrollSub := sub } }

/-- A resize keeps the two scroll positions of the two editor groups, clamped to the new maximum
(`clampScroll`). The editor of VS Code does the same on a layout. The caret can leave the view, and
it is not brought back. Text that fits after the window grew is shown from its start (the clamp).
Each position of a part of a row is first brought below the row height (`normRowSubs`). The resize
of a zoom comes with a new cell. -/
def resize (s : State) (cols rows : Nat) : State :=
  let s1 := { s with cols, rows }.normRowSubs
  let s1 := if s1.isSplit then s1.swapped.clampScroll.swapped else s1
  let s' := s1.clampScroll
  -- the "Split needs at least N editor columns" message follows the size
  let s' := if !s'.message.startsWith "Split needs at least " then s' else
    let l := layout s'
    if s'.isSplit && !l.splitBorder.isEmpty then s'.clearMessage
    else s'.withMessage
      s!"Split needs at least {Layout.splitMinCols} editor columns \
        (now {cols - l.sidebar.w - l.infoview.w})"
  -- the "Sidebar needs at least N columns (now M)" message too: gone once the sidebar fits,
  -- else with the new width
  if !s'.message.startsWith "Sidebar needs at least " then s' else
  if (layout s').sidebar.w > 0 || !s'.prefs.sidebar then s'.clearMessage
  else s'.withMessage s!"Sidebar needs at least {Layout.sidebarMinCols} columns (now {cols})"

end State

end Ideil.UI
