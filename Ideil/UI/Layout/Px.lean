/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.Layout.Rect

/-!
# The pixel layout's types

This module has these types:

* what the GUI shell measures (`PxGeom`);
* the metrics of VS Code in points (`VsM`);
* the composed layout in window points (`PxTile`, `PxLayout`, and its mapping between points and
  cells).

`Layout.compose` (`Ideil/UI/Layout/Cells.lean`) builds a `PxLayout` from the cell layout.

## Implementation notes

Units: a `PxGeom` cell is in hundredths of a point, so a cell 7.22 points wide is 722. Each other
length here is in whole points. The DPI scale is a percentage (200 on a Retina screen).

## References

* `docs/design/pixel-chrome.md`: the pixel chrome.
* `docs/design/chrome.md`: the composed layout ("Layout model") and the source of each VS Code
  metric.
-/

namespace Ideil.UI

/-- What the GUI shell measures in each frame:

* the window in points;
* the editor cell in hundredths of a point (Menlo 12: about 722 × 1800);
* the DPI scale (percent). -/
structure PxGeom where
  /-- The window's width in points. -/
  winW : Nat
  /-- The window's height in points. -/
  winH : Nat
  /-- The editor cell's width in hundredths of a point. -/
  cellW : Nat
  /-- The editor cell's height in hundredths of a point. -/
  cellH : Nat
  /-- The backing scale in percent (100 is 1×, 200 is Retina). -/
  dpi : Nat := 100
  /-- The status band of the uncomposed grid, in points. The shell uses it to size the window. The
  status area of the composed layout is `VsM.statusAreaH`. -/
  statusH : Nat := 22
  /-- The inset of the traffic lights at the left of the title row (unified title bar). The value 0
  means none. -/
  titleInset : Nat := 0
  /-- True if the window is the key window. -/
  focused : Bool := true
  /-- The em of the editor font in points (Menlo 12, and zoom changes it). The code of the pixel
  popups is drawn in it (`ChromeOp.text` with `PxHover.mono`). -/
  fontPt : Nat := 12
  /-- The text baseline of the editor row below the top of the cell, in hundredths of a point. The
  baseline of an inline formula goes there. The value 0 means unknown: the backend then estimates
  half the cell plus 0.35 em. -/
  monoBase : Nat := 0
deriving Repr, BEq, Inhabited

/-! The metrics in points of the floating panels ("modern UI") of VS Code 1.145.2. They are measured
on the reference capture of the VS Code of this Mac (Dark 2026), and read from its workbench CSS /
JS. The references of the module give the source of each metric. -/
namespace VsM
/-- The title bar (IDEiL: the command bar row). -/
def titleH : Nat := 32
/-- The banner under the title bar (`BannerPart`'s height): IDEiL's workspace-trust banner. -/
def bannerH : Nat := 26
/-- The ribbon of the CAD layout, under the title bar and the banner: an icon over its name. -/
def ribbonH : Nat := 54
/-- The floating card margin (`--modern-ui-floating-card-margin`, `spacing.size40`). -/
def gap : Nat := 4
/-- The activity bar card: from x 4, 44 wide (`FLOATING_ACTIVITYBAR_WIDTH` 36 + the 8 lane).
This is its x. -/
def actX : Nat := 4
/-- The activity bar card's width. -/
def actW : Nat := 44
/-- One activity bar action (the measured pitch). -/
def actItemH : Nat := 44
/-- Editor tabs (`EDITOR_TAB_HEIGHT.modernUI`), its bottom border included. -/
def tabH : Nat := 32
/-- Breadcrumbs (`BreadcrumbsControl.HEIGHT`). -/
def bcH : Nat := 22
/-- Pane composite title / header (`TITLE_HEIGHT`, `HEADER_HEIGHT`): the side bar title, the
panel header. -/
def paneTitleH : Nat := 35
/-- List and tree rows (`ITEM_HEIGHT`), and section headers. -/
def rowH : Nat := 22
/-- The panel body's left padding (VS Code's terminal / output views). -/
def panelPad : Nat := 12
/-- The status area at the bottom: 2 top padding, the 22 item band, the floating bottom padding. -/
def statusAreaH : Nat := 28
/-- The status items' band in the status area. -/
def statusItemH : Nat := 22
/-- Card corner radius (`cornerRadius.large`). -/
def radius : Nat := 8
/-- The small corner radius (`cornerRadius.small`). -/
def radiusSmall : Nat := 4
end VsM

namespace PxGeom
/-- Cell columns across the whole window width. -/
def cols (g : PxGeom) : Nat := g.winW * 100 / max g.cellW 1
/-- Cell rows above the status band. -/
def gridRows (g : PxGeom) : Nat := (g.winH - min g.winH g.statusH) * 100 / max g.cellH 1
/-- The reducer's rows: the grid rows plus the status row. -/
def rows (g : PxGeom) : Nat := g.gridRows + 1
/-- The window size in points of `cols × gridRows` cells plus the band. -/
def windowFor (g : PxGeom) (cols rows : Nat) : Nat × Nat :=
  ((cols * g.cellW + 99) / 100, ((rows - min rows 1) * g.cellH + 99) / 100 + g.statusH)
end PxGeom

/-- A block of cells of the canvas (the grid of the reducer) drawn at a point of the window. The GUI
blits the canvas tile by tile (`IdeilGui.Lower.lowerTiles`). -/
structure PxTile where
  /-- The cells of the canvas. -/
  src : Rect
  /-- Where its top-left corner goes: the x, in window points. -/
  x : Nat
  /-- Where its top-left corner goes: the y, in window points. -/
  y : Nat
  /-- What the tile shows (`text`, `tabs`, …). Tests and the probe read it. -/
  name : String := ""
  /-- The cells are drawn this many hundredths of a point above `y` (an editor scrolled by part of a
  row, `EditorDoc.scrollSub`). The rectangle of the tile, the part of the window that it shows,
  stays at `y`. -/
  dy : Nat := 0
  /-- The first rows of the tile that stay in place when its cells are moved up by `dy` (the toolbar
  row of a Markdown preview). The rows under them are drawn moved up. -/
  fixed : Nat := 0
  /-- The hundredths of a point of its pane under its whole rows (less than a row). The row after
  the last row is drawn there in part, also at rest. VS Code also draws the line under the last
  whole line, cut by the view. -/
  tail : Nat := 0
deriving Repr, BEq, Inhabited

/-- True if a tile shows a row in part. That is, it is moved up by part of a row (`dy`), or it has a
pane taller than its whole rows (`tail`). -/
def PxTile.inPart (t : PxTile) : Bool := t.dy > 0 || t.tail > 0

/-- The rows after the last row of a tile that the tile shows in part, for rows `ch` hundredths of a
point high. At rest without a `tail`, there are none. Else there are one or two, because the cells
moved up by `dy` and the `tail` under them can reach into the second row. -/
def PxTile.rowsAfter (t : PxTile) (ch : Nat) : Nat := (t.dy + t.tail + max ch 1 - 1) / max ch 1

/-- Each region in window points. The grid of the reducer stays a uniform cell grid (the canvas).
The window is composed of the cards of VS Code:

* the title bar (the command bar row);
* the activity bar;
* the side bar;
* the editor card (tab strips, breadcrumbs, the text, the infoview);
* the panel card;
* the status area.

`rowY` gives each row of the grid its band in the editor column (`(y, h)`). The find and message
rows have no band, because they are overlays. `colX` gives each column its x. The cell regions are
`tiles`. -/
structure PxLayout where
  /-- The measurements it was composed for. -/
  geom : PxGeom
  /-- The whole window. -/
  window : PxRect
  /-- The title bar (the command bar row). -/
  title : PxRect := {}
  /-- The workspace-trust banner under the title bar (the banner row). -/
  banner : PxRect := {}
  /-- The ribbon of the CAD layout under them, across the window (no cell row). -/
  ribbon : PxRect := {}
  /-- The activity bar card. -/
  activity : PxRect := {}
  /-- The side bar card. -/
  sidebar : PxRect := {}
  /-- The editor card (tab strips, breadcrumbs, text, infoview). -/
  editor : PxRect := {}
  /-- The panel card. -/
  panel : PxRect := {}
  /-- The status area (VS Code's status bar with its floating paddings). -/
  status : PxRect := {}
  /-- The 22 point band of the status items. -/
  statusItems : PxRect := {}
  /-- The side bar's width in cell columns (0: hidden). -/
  sideW : Nat := 0
  /-- The x in points of the editor area's first column (the editor card's inner left edge, one
  point inside its border). -/
  edX : Nat := 0
  /-- The y in points of the first text row (below the tab strip and the breadcrumbs). -/
  textTop : Nat := 0
  /-- Every grid row's band `(y, h)` in the editor column (`(0, 0)`: none, as for the overlay
  rows). -/
  rowY : Array (Nat × Nat) := #[]
  /-- The cell regions, in the order that they are drawn. -/
  tiles : Array PxTile := #[]
  /-- A point-exact split. The border column is `0` for none, or the column placed by cells. -/
  splitCol : Nat := 0
  /-- The split border's x. -/
  splitX : Nat := 0
  /-- The two groups' room, in points. -/
  splitRoom : Nat := 0
  /-- The right group's width (its border column included), in points. -/
  splitRightPt : Nat := 0
  /-- The column after the right group (the infoview's, else the grid's width). -/
  splitEnd : Nat := 0
deriving Repr, BEq, Inhabited

namespace PxLayout

/-- The x of grid column `c`. The columns of the side bar start from the right edge of the activity
bar. The columns of the editor area start from the inner left edge of the editor card. -/
def colX (p : PxLayout) (c : Nat) : Nat :=
  let cw := p.geom.cellW
  if c < p.sideW then VsM.actX + VsM.actW + c * cw / 100
  -- the right group's columns from the split's point
  -- (the border column is the 1 point border: the right group's cells start right after it)
  else if p.splitCol > 0 && c ≥ p.splitCol then
    (if c == p.splitCol then p.splitX else p.splitX + 1 + (c - p.splitCol - 1) * cw / 100)
  else p.edX + (c - p.sideW) * cw / 100

/-- The right group's cells (its border column included) in `pt` points: the border
is one point, the columns after it whole cells. -/
def _root_.Ideil.UI.Layout.splitCellsOf (pt cw : Nat) : Nat :=
  1 + (pt - min pt 1) * 100 / max cw 1
/-- The points `splitCellsOf` gives back `w` cells for (rounded up). -/
def _root_.Ideil.UI.Layout.splitPtOf (w cw : Nat) : Nat := 1 + ((w - min w 1) * cw + 99) / 100

/-- The width in points of `w` columns from `c`. The width of a left group (which ends at the border
column of the split) reaches the point of the split. -/
def spanW (p : PxLayout) (c w : Nat) : Nat :=
  if p.splitCol > 0 && c < p.splitCol && c + w == p.splitCol then
    p.splitX - min p.splitX (p.colX c)
  else if p.splitCol > 0 && c > p.splitCol && c + w == p.splitEnd then
    p.splitX + p.splitRightPt - min (p.splitX + p.splitRightPt) (p.colX c)
  else w * p.geom.cellW / 100

/-- The band of row `r` (`(0, 0)` past the grid). -/
def rowBand (p : PxLayout) (r : Nat) : Nat × Nat := p.rowY.getD r (0, 0)

/-- The rectangle of a tile in points: the part of the window that it shows, its whole rows and the
`tail` under them. Its cells moved up by `dy` are cut there. -/
def tileRect (p : PxLayout) (t : PxTile) : PxRect :=
  ⟨t.x, t.y, t.src.w * p.geom.cellW / 100, (t.src.h * p.geom.cellH + t.tail) / 100⟩

/-- The point of the top-left corner of a cell in tile `t`. It is moved up by the `dy` of the tile,
to the whole point at or above. A row past the last row of the tile continues its rows. -/
def tilePt (p : PxLayout) (t : PxTile) (col row : Nat) : Nat × Nat :=
  let k := row - min row t.src.y
  let down : Int := Int.ofNat (k * p.geom.cellH) - (if k < t.fixed then 0 else t.dy)
  (t.x + (col - min col t.src.x) * p.geom.cellW / 100,
    Int.toNat (t.y + Int.fdiv down 100))

/-- The last tile of `ts` that holds cell (col, row). -/
def tileOf? (ts : Array PxTile) (col row : Nat) : Option PxTile :=
  ts.reverse.find? (·.src.contains col row)

/-- The top-left point of a cell: by its tile, else by the bands. -/
def cellPt (p : PxLayout) (ts : Array PxTile) (col row : Nat) : Nat × Nat :=
  match tileOf? ts col row with
  | some t => p.tilePt t col row
  | none => (p.colX col, (p.rowBand row).1)

/-- The cell under a point by the bands: the column whose x range holds `x` (clamped), the row
whose band holds `y` (the nearest band). -/
def bandCell (p : PxLayout) (x y : Nat) : Nat × Nat := Id.run do
  let cw := max p.geom.cellW 1
  let edgeS := VsM.actX + VsM.actW
  let col := if p.sideW > 0 && x < p.edX - min p.edX VsM.gap then
    min (p.sideW - 1) ((x - min x edgeS) * 100 / cw)
    else if p.splitCol > 0 && x ≥ p.splitX then
      (if x == p.splitX then p.splitCol else p.splitCol + 1 + (x - p.splitX - 1) * 100 / cw)
    else p.sideW + (x - min x p.edX) * 100 / cw
  let mut row := 0
  let mut best := 1000000
  for i in [0:p.rowY.size] do
    let (y0, h) := p.rowY[i]!
    if h == 0 then continue
    if y0 ≤ y && y < y0 + h then return (col, i)
    let d := if y < y0 then y0 - y else y - (y0 + h - 1)
    if d < best then best := d; row := i
  return (col, row)

/-- The row of tile `t` drawn under point `y` (in its rectangle), counted from its first row. The
rows under its `fixed` rows are moved up by `dy`. The part of the row after its last row, which a
scrolled tile shows at its bottom, is `t.src.h`. -/
def tileRowAt (p : PxLayout) (t : PxTile) (y : Nat) : Nat :=
  let ch := max p.geom.cellH 1
  let d := (y - min y t.y) * 100
  if d < t.fixed * ch then d / ch else (d + t.dy) / ch

/-- The cell under a point: the topmost tile that holds it, else (`strict = false`) by the bands. -/
def cellAt? (p : PxLayout) (ts : Array PxTile) (x y : Nat) (strict : Bool := false) :
    Option (Nat × Nat) :=
  match ts.reverse.find? (fun t => (p.tileRect t).contains x y) with
  | some t =>
    -- the row drawn under the point (its cells moved up by `dy`); the part of the next row a
    -- scrolled tile shows at its bottom stands for its last row
    some (t.src.x + (x - t.x) * 100 / max p.geom.cellW 1,
    t.src.y + min (t.src.h - min t.src.h 1) (p.tileRowAt t y))
  | none => if strict then none else some (p.bandCell x y)

/-- Which row after the last row of a tile a point is on (1 the first, 2 the second, 0 none). These
are the rows that the tile shows in part at its bottom. There, `cellAt?` gives the cell of the last
row. -/
def nextRowAt (p : PxLayout) (ts : Array PxTile) (x y : Nat) : Nat :=
  match ts.reverse.find? (fun t => (p.tileRect t).contains x y) with
  | some t =>
    let k := p.tileRowAt t y
    if t.inPart && k ≥ t.src.h then k + 1 - t.src.h else 0
  | none => 0

/-- The cell under a point, by the tiles only (`cellAt?` strict, over `tiles`). -/
def cellAt (p : PxLayout) (x y : Nat) : Option (Nat × Nat) := p.cellAt? p.tiles x y true

end PxLayout

end Ideil.UI
