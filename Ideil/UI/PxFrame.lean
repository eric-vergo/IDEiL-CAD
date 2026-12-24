/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.PxChrome
import Ideil.UI.PxRows
import Ideil.UI.Panel

/-!
# The composed GUI frame

The reducer draws its uniform cell grid (`View.render`). In the GUI with pixel chrome, the window is
composed of the cards of VS Code (`PxLayout`, `Layout.compose`):

* the canvas is blitted tile by tile (`Screen.tiles`);
* the chrome is drawn in points (`Screen.chrome`: the cards under the tiles, the pixel elements over
  them);
* the decorations, the images, the web views and the cursor move from their cells to the points of
  the tiles that show those cells.

This module is the only place that knows how cells and points meet:

- `tiles s`: the tiles of the layout (each overlay has its pixel widget, so no overlay is a tile);
- `cellPt`, `rectPt`: a cell (rectangle) of the grid → window points;
- `gridFor s g`: the grid (cols, rows) that the point layout derives for the window `g`;
- `sized s w h`: the state laid out in a window of `w × h` points;
- `screen s scr`: the composed frame of the `scr` of `render`, with other composed frames (`Embed`)
  placed in it.

The other way is the hit map of the frame (`Ideil/UI/VM/Hit.lean`). It goes from a window point to
the grid cell for which a mouse event there stands.
-/

namespace Ideil.UI

/-- A composed frame placed in another (the `embeds` of `PxFrame.screen`): the preview of the app in
the theme designer.

* `x y w h` is the preview rectangle in window points.
* `col row` is the top-left of the **host cell rectangle**, the host cells that the preview covers
  (`PxFrame.hostRect`).
* `frame` is a frame of `PxFrame.screen`, with its chrome in points from (0, 0) and its tiles with
  indices into its own cells. Or it is a plain cell frame (no tiles: its whole grid at (0, 0)).

Its grid must fit in the host cell rectangle, and what is outside is cut off. -/
structure Embed where
  /-- The left edge of the preview rectangle, in window points. -/
  x : Nat
  /-- The top edge of the preview rectangle, in window points. -/
  y : Nat
  /-- The width of the preview rectangle, in points. -/
  w : Nat
  /-- The height of the preview rectangle, in points. -/
  h : Nat
  /-- The left column of the host cell rectangle. -/
  col : Nat
  /-- The top row of the host cell rectangle. -/
  row : Nat
  /-- The embedded frame. -/
  frame : Ideil.Term.Screen
deriving Inhabited

end Ideil.UI

namespace Ideil.UI.PxFrame

open Ideil.Term

/-- Each tile of the frame, from bottom to top. -/
def tiles (s : State) (l : Layout := layout s) : Array PxTile :=
  match l.px with
  | none => #[]
  | some p => p.tiles

/-- A cell rectangle in points: its top-left by the tile that shows that cell, and its size in
cells. -/
def rectPt (p : PxLayout) (ts : Array PxTile) (r : Rect) : PxRect :=
  let (x, y) := p.cellPt ts r.x r.y
  ⟨x, y, r.w * p.geom.cellW / 100, r.h * p.geom.cellH / 100⟩

/-- The grid (cols, rows) of the layout of the state in the window `g`. These are the cells that the
point layout derives from the points of the window (`Layout.Points.cells`). They go to the status
row, or to the message row when the status bar is hidden. -/
def gridFor (s : State) (g : PxGeom) : Nat × Nat :=
  let l := layout { s with pxGeom := some g }
  if l.status.isEmpty then (l.message.w, l.message.y + 1) else (l.status.w, l.status.y + 1)

/-- `s` laid out in a window of `w × h` points. It keeps its cell size and the rest of its geometry.
Without a geometry, `s` does not change. It gets the geometry and the grid of that window. Thus
`layout`, `View.render` and `screen` draw the state into a rectangle of that size, for any size of
the real window. -/
def sized (s : State) (w h : Nat) : State :=
  match s.pxGeom with
  | none => s
  | some g =>
    let g := { g with winW := w, winH := h }
    let (cols, rows) := gridFor s g
    { s with pxGeom := some g, cols, rows }

/-- A decoration as chrome ops in points (`rectPt` of its cells). -/
def decoOps (s : State) (p : PxLayout) (ts : Array PxTile) (d : Deco) : Array ChromeOp :=
  let ch := p.geom.cellH / 100
  let dflt := s.theme.borderLine
  let col (c : Color) := match c with | .default => dflt | c => c
  match d with
  | .hline r c n e color thick =>
    let q := rectPt p ts ⟨c, r, n, 1⟩
    let t := if thick then 2 else 1
    let y := if e == .top then q.y else q.y + ch - min ch t
    #[.rect q.x y q.w t (col color)]
  | .vline c r n e color thick =>
    let q := rectPt p ts ⟨c, r, 1, n⟩
    let t := if thick then 2 else 1
    let x := if e == .left then q.x else q.x + q.w - min q.w t
    #[.rect x q.y t q.h (col color)]
  | .box x y w h color rad _ =>
    let q := rectPt p ts ⟨x, y, w, h⟩
    #[.stroke q.x q.y q.w q.h (col color) 1 rad]
  | .boxFill x y w h color rad =>
    let q := rectPt p ts ⟨x, y, w, h⟩
    #[.rect q.x q.y q.w q.h (match color with | .default => s.theme.editor.bg | c => c) rad]

/-- The cards under the tiles: the shell, the activity bar, the side bar, and the editor and panel
cards. The shell has the `modernUI.shellBackground` of VS Code (= the background of the title bar).
-/
def cardOps (s : State) (p : PxLayout) : Array ChromeOp := Id.run do
  -- an inactive window's shell is `titleBar.inactiveBackground`: in the dark presets
  -- the editor background (Dark 2026 #121314, Dark Modern #1F1F1F), in the light ones the active
  -- colour
  let dark :=
    match s.theme.editor.bg with | .rgb r g b => r.toNat + g.toNat + b.toNat ≤ 384 | _ => true
  let shell := if !p.geom.focused && dark then
    s.theme.editor.bg else s.theme.bgOr .titleBar s.theme.editor.bg
  let mut out : Array ChromeOp := #[.rect 0 0 p.window.w p.window.h shell]
  let card (r : PxRect) (bg : Color) : Array ChromeOp :=
    if r.isEmpty then #[] else #[.rect r.x r.y r.w r.h bg VsM.radius]
  out := out ++ card p.activity (s.theme.bgOr .activityBar shell)
  out := out ++ card p.sidebar (s.theme.bgOr .sidebar s.theme.sidebarBg)
  out := out ++ card p.editor s.theme.editor.bg
  out := out ++ card p.panel (s.theme.bgOr .panel s.theme.editor.bg)
  return out

/-- The borders of the cards over the tiles (1 point, `widget.border` or `activityBar.border`). -/
def borderOps (s : State) (p : PxLayout) : Array ChromeOp := Id.run do
  let line := s.theme.borderLine
  let mut out : Array ChromeOp := #[]
  let st (r : PxRect) (c : Color) : Array ChromeOp :=
    if r.isEmpty then #[] else #[.stroke r.x r.y r.w r.h c 1 VsM.radius]
  out := out ++ st p.activity (s.theme.fgOr .activityBarBorder line)
  out := out ++ st p.sidebar (s.theme.fgOr .activityBarBorder line)
  out := out ++ st p.editor (s.theme.fgOr .editorGroupBorder line)
  out := out ++ st p.panel (s.theme.fgOr .panelBorder line)
  return out

/-! ## Embedded frames -/

/-- The host cell rectangle of `e` in a host grid of `cols × rows` cells, with cells of the size
that `g` gives. From `(e.col, e.row)`, these are the cells that `e.w × e.h` points cover (a cell
covered in part counts), cut at the edge of the grid. -/
def hostRect (g : PxGeom) (cols rows : Nat) (e : Embed) : Rect :=
  let up (n d : Nat) : Nat := (n * 100 + max d 1 - 1) / max d 1
  ⟨e.col, e.row, min (up e.w g.cellW) (cols - min cols e.col),
    min (up e.h g.cellH) (rows - min rows e.row)⟩

/-- The pieces of tile `t` outside the cell rectangle `r`, at most four (above, left, right, below).
Each is at the points where `t` shows its cells. The value is `t` itself when they do not meet. -/
def cutTile (p : PxLayout) (r : Rect) (t : PxTile) : Array PxTile :=
  let s := t.src
  let x0 := max s.x r.x
  let x1 := min (s.x + s.w) (r.x + r.w)
  let y0 := max s.y r.y
  let y1 := min (s.y + s.h) (r.y + r.h)
  if x1 ≤ x0 || y1 ≤ y0 then #[t] else
    let piece (c rw w h : Nat) : Array PxTile :=
      if w == 0 || h == 0 then #[] else
        let (x, y) := p.tilePt t c rw
        #[{ t with src := ⟨c, rw, w, h⟩, x, y }]
    piece s.x s.y s.w (y0 - s.y) ++ piece s.x y0 (x0 - s.x) (y1 - y0) ++
      piece x1 y0 (s.x + s.w - x1) (y1 - y0) ++ piece s.x y1 s.w (s.y + s.h - y1)

/-- The cells of `sub` written into `host` from `(r.x, r.y)`, only those inside the rectangle `r`.
-/
def blitCells (host sub : Screen) (r : Rect) : Screen := Id.run do
  let mut out := host
  for i in [0:min sub.rows r.h] do
    for j in [0:min sub.cols r.w] do
      out := out.set (r.y + i) (r.x + j) (sub.get i j)
  return out

/-! ## The tiles of the editor scrolled by part of a row -/

/-- True if the tile is the tile of an editor group, whose cells scroll by points (`PxTile.dy`).
-/
def isEditorTile (t : PxTile) : Bool := t.name == "editor" || t.name == "editor2"

/-- True if the cells of the tile scroll by points. These are the tiles of an editor group, of the
infoview, and of the panel (the build output). -/
def scrollsByPt (t : PxTile) : Bool := isEditorTile t || t.name == "infoview" || t.name == "panel"

/-- True if the cells of the tile scroll by points (`scrollsByPt`) and the tile shows a row in part
(`PxTile.inPart`). Such a tile is the tile of an editor group, of the infoview or of the panel. It
is moved up by part of a row, or it is a pane taller than its whole rows. -/
def scrolled (t : PxTile) : Bool := scrollsByPt t && t.inPart

/-- The tiles by which the frame places cells. A tile that shows rows after its text in part also
holds them (`PxTile.rowsAfter`). The first is the canvas row under it, and the second is the status
row, both in `Screen.extra`. -/
def placeTiles (ts : Array PxTile) (ch : Nat) : Array PxTile :=
  ts.map fun t => if scrolled t then { t with src := { t.src with h := t.src.h + t.rowsAfter ch } }
    else t

/-- The tiles as laid out before the scroll. The rectangle of an editor tile is its text area, for
any offset (the clip rectangles of the images drawn in it). -/
def viewTiles (ts : Array PxTile) : Array PxTile := ts.map fun t => { t with dy := 0 }

/-- A tile that shows a row in part (or the pieces of it outside the embeds, `cutTile`) as ops:

* the rectangle of the tile as a clip;
* the cells of each piece at their exact sub-point origin (the origin of the tile, moved up by
  `dy`);
* the rows after the text (the canvas row under the tile, then the status row), under the last row;
* the `fixed` rows of the tile at their place over them;
* the end of the clip. -/
def scrolledOps (p : PxLayout) (t : PxTile) (pieces : Array PxTile) : Array ChromeOp :=
  let r := p.tileRect t
  let (cw, ch) := (p.geom.cellW, p.geom.cellH)
  let x0 : Int := t.x * 100
  let y0 : Int := Int.ofNat (t.y * 100) - t.dy
  let ptOf (c rw : Nat) : Int × Int :=
    (x0 + (c - min c t.src.x) * cw, y0 + (rw - min rw t.src.y) * ch)
  let tiles := pieces.map fun q =>
    let (x, y) := ptOf q.src.x q.src.y
    ChromeOp.tile q.src.x q.src.y q.src.w q.src.h x y
  let (_, ya) := ptOf t.src.x (t.src.y + t.src.h)
  -- the rows that stay in place (a Markdown preview's toolbar) over the rows moved up under them
  let fixed := if t.fixed == 0 then #[] else
    #[ChromeOp.tile t.src.x t.src.y t.src.w (min t.fixed t.src.h) x0 (t.y * 100)]
  -- the second row after the text has its cells in the status row (`View.afterRows`)
  let second := if t.rowsAfter ch < 2 then #[] else
    #[ChromeOp.tile t.src.x (p.rowY.size - 1) t.src.w 1 x0 (ya + ch)]
  #[.clip r.x r.y r.w r.h] ++ tiles ++
    #[.tile t.src.x (t.src.y + t.src.h) t.src.w 1 x0 ya] ++ second ++ fixed ++ #[.unclip]

/-- `ops`, clipped to the rectangle of the scrolled editor tile that holds cell rectangle `c`
(placed by `placeTiles`). Thus nothing of a row moved up by part of a row shows outside the text
area. Otherwise, the ops stay as they are. -/
def clipToScrolled (p : PxLayout) (ts : Array PxTile) (c : Rect) (ops : Array ChromeOp) :
    Array ChromeOp :=
  match ts.find? fun t => scrolled t &&
      { t.src with h := t.src.h + t.rowsAfter p.geom.cellH }.contains c.x c.y with
  | some t =>
    if ops.isEmpty then ops else
    let r := p.tileRect t
    #[.clip r.x r.y r.w r.h] ++ ops ++ #[.unclip]
  | none => ops

/-- The caret of the editor on a row that a scrolled editor tile shows only in part. This is its
first row, moved up under the top of the tile, or the row after the text. This is a 2 point bar in
the cursor color, clipped to the tile. The value is `none` on each other row (the caret is then the
cursor of the back end at `cursorPt`). -/
def partCaret? (s : State) (p : PxLayout) (ts : Array PxTile) (cur : Option (Nat × Nat)) :
    Option (Array ChromeOp) := do
  let (row, col) ← cur
  let t ← ts.find? fun t => scrolled t && t.src.contains col row ||
    scrolled t && t.src.y + t.src.h ≤ row && row < t.src.y + t.src.h + t.rowsAfter p.geom.cellH &&
      t.src.x ≤ col && col < t.src.x + t.src.w
  if !(row == t.src.y && t.dy > 0) && row < t.src.y + t.src.h then none
  let (x, y) := p.tilePt t col row
  let r := p.tileRect t
  let color := match (s.theme.get .cursor).fg with | .default => .rgb 0xFF 0xC8 0x00 | c => c
  return #[.clip r.x r.y r.w r.h, .rect x y 2 (p.geom.cellH / 100) color, .unclip]

/-- The ops of a frame under its tiles and over them, split at its `.tiles` marker. Without a
marker, all are over, as the GUI draws them. -/
def opRuns (scr : Screen) : Array ChromeOp × Array ChromeOp :=
  match scr.chrome.findIdx? (· == .tiles) with
  | some i => (scr.chrome.extract 0 i, scr.chrome.extract (i + 1) scr.chrome.size)
  | none => (#[], scr.chrome)

/-- A canvas block of an embedded frame (`ChromeOp.tile`: the embed's own cells). It moves to
the host cell rectangle `r`, where its cells are written (`blitCells`), and is cut to it. Other ops
stay as they are. -/
def rebase (r : Rect) : ChromeOp → ChromeOp
  | .tile c rw cs rs x y =>
    .tile (r.x + c) (r.y + rw) (min cs (r.w - min r.w c)) (min rs (r.h - min r.h rw)) x y
  | op => op

/-- A run of the ops of `e`, moved to the origin of the preview rectangle (`ChromeOp.translate`,
each constructor). It is clipped to that rectangle (none for an empty run). Its canvas blocks are
moved to the host cell rectangle `r` (`rebase`). The GUI replays the ops under and over the tiles as
two passes, each with its own clip stack. Thus a run never spans the marker. -/
def clipRun (e : Embed) (r : Rect) (ops : Array ChromeOp) : Array ChromeOp :=
  if ops.isEmpty then #[] else
    #[.clip e.x e.y e.w e.h] ++
      ops.filterMap (fun op => (op.translate e.x e.y).map (rebase r)) ++ #[.unclip]

/-- The tiles of `e` as `Screen.tiles` numbers of the host:

* moved by `(e.x, e.y)`;
* their cells moved to `(r.x, r.y)`, and cut to the host cell rectangle `r`;
* cut to the cells that start inside the points of the embed. The cell size is that of the host
  (`cellW`, `cellH` in hundredths of a point). A size of 0 means not cut. The grid of a scene can be
  wider than the points at which it is composed. Without this cut, a tile of it goes past the embed,
  over what is next to it.

A frame without tiles is one tile of its whole grid at (0, 0). -/
def embedTiles (e : Embed) (r : Rect) (cellW cellH : Nat := 0) : Array Nat := Id.run do
  let f := e.frame
  let nums := if f.tiles.isEmpty then #[0, 0, f.cols, f.rows, 0, 0] else f.tiles
  -- the cells that start within `room` points
  let fit (room c : Nat) : Nat := if c == 0 then room else (room * 100 + c - 1) / c
  let mut out : Array Nat := #[]
  for k in [0:nums.size / 6] do
    let n (i : Nat) := nums[6 * k + i]!
    let w := min (n 2) (r.w - min r.w (n 0))
    let h := min (n 3) (r.h - min r.h (n 1))
    let w := if cellW == 0 then w else min w (fit (e.w - min e.w (n 4)) cellW)
    let h := if cellH == 0 then h else min h (fit (e.h - min e.h (n 5)) cellH)
    if w > 0 && h > 0 then
      out := out ++ #[r.x + n 0, r.y + n 1, w, h, e.x + n 4, e.y + n 5]
  return out

/-! ## Formulas -/

/-- `op` in the ink `ink` when it is drawn in `Color.default` (the material of a formula without its
own color). -/
def inked (ink : Color) : ChromeOp → ChromeOp := TexMath.inked ink

/-- `v` hundredths of a point on the nearest device pixel at `dpi` percent. -/
def snapPt (dpi : Nat) (v : Int) : Int := TexMath.snapPt dpi v

/-- The baseline origin of formula `d` in the window, in hundredths of a point, with its cell
rectangle at `a` (points). It is on a whole device pixel.

* A display block (`place` 2) is at the left of the rectangle, centered vertically in the rectangle,
  with its `above` rows over `a` (`FormulaDraw.above`).
* An inline formula (`place` 1, 5, 9) is on the text baseline of the row (`PxGeom.monoBase`). It is
  centered in its cells, flush right (5) or flush left (9), and kept inside a quarter row above and
  below the row. -/
def formulaOrigin (g : PxGeom) (a : PxRect) (d : FormulaDraw) : Int × Int :=
  let ch : Int := g.cellH
  let base : Int := if g.monoBase > 0 then g.monoBase else g.cellH / 2 + g.fontPt * 35
  let (ax, ay, aw, ah) : Int × Int × Int × Int := (a.x * 100, a.y * 100, a.w * 100, a.h * 100)
  let (w, asc, desc) : Int × Int × Int := (d.width, d.ascent, d.descent)
  let (ox, oy) :=
    if d.place == 2 then
      -- the whole block's rectangle: its rows scrolled out above the pane included
      let up : Int := d.above * ch
      (ax, ay - up + max 0 ((ah + up - asc - desc) / 2) + asc)
    else
      let (top, bot) := (ay - ch / 4, ay + ah + ch / 4)
      let al := d.place % 16 / 4
      let ox := if al == 1 then ax + aw - w else if al == 2 then ax else ax + (aw - w) / 2
      let oy := ay + base
      let oy := if oy - asc < top then top + asc else oy
      (ox, if oy + desc > bot then bot - desc else oy)
  (snapPt g.dpi ox, snapPt g.dpi oy)

/-- The ops of formula `d` at their place in the window, and the masks that they draw.

* The place is the `formulaOrigin` of its cell rectangle, placed by the tiles `pts`. The ops are in
  its ink.
* When the box of the formula crosses its clip rectangle (placed by `vts`, the text area for any
  scroll), the ops are cut there.
* What is outside the window and the clip rectangle is left out, and a large mask is cut to what is
  shown (`TexMath.fitShown`). -/
def formulaOps (p : PxLayout) (pts vts : Array PxTile) (d : FormulaDraw) :
    Array ChromeOp × Array MaskSpec :=
  let a := rectPt p pts ⟨d.x, d.y, d.w, d.h⟩
  let (ox, oy) := formulaOrigin p.geom a d
  let ops := d.ops.filterMap fun op => (inked d.color op).translateSub ox oy
  let dpi := p.geom.dpi
  let dev (v : Nat) : Int := (v * dpi / 100 : Nat)
  let (ww, wh) := (dev p.geom.winW, dev p.geom.winH)
  match d.clip with
  | none => TexMath.fitShown ops d.masks dpi (0, 0, ww, wh)
  | some (x, y, w, h) =>
    let c := rectPt p vts ⟨x, y, w, h⟩
    let (ops, ms) := TexMath.fitShown ops d.masks dpi
      (dev c.x, dev c.y, min ww (dev (c.x + c.w)), min wh (dev (c.y + c.h)))
    let inside := c.x * 100 ≤ ox && c.y * 100 ≤ oy - d.ascent &&
      ox + d.width ≤ (c.x + c.w) * 100 && oy + d.descent ≤ (c.y + c.h) * 100
    if inside || ops.isEmpty then (ops, ms)
    else (#[.clip c.x c.y c.w c.h] ++ ops ++ #[.unclip], ms)

/-! ## The op store -/

/-- The largest number of ops that the op store of the GUI (`IdeilGui.Lower.Store`) holds in a
frame; it drops and counts the ops after it. A composed frame stays inside it (`screen`). -/
def opMax : Nat := 262144

/-- The bytes of text, paths and keys that the op store of the GUI holds in a frame, with the zero
at the end of each (`IdeilGui.Lower.PxOp.poolBytes`). A frame inside `opMax` ops stays far below
it. -/
def poolMax : Nat := 16777216

/-- The entries `ops` take in the op store (`ChromeOp.storeEntries`). -/
def storeUse (ops : Array ChromeOp) : Nat := ops.foldl (fun n op => n + op.storeEntries) 0

/-- The ops of the formulas in order, each formula whole, when they fit in `room` entries of the op
store. Also the number of formulas left out. Content gives way, so the chrome drawn after the
formulas always gets to the store. -/
def formulaRun (ofs : Array (Array ChromeOp)) (room : Nat) : Array ChromeOp × Nat := Id.run do
  let mut out : Array ChromeOp := #[]
  let mut left := room
  let mut cut := 0
  for ops in ofs do
    let n := storeUse ops
    if n ≤ left then
      out := out ++ ops
      left := left - n
    else cut := cut + 1
  return (out, cut)

/-! ## The frame -/

/-- The composed frame of `scr` (`render s`). `scr` does not change without pixel geometry. The
frame has these parts:

* the tiles;
* the chrome ops under the tiles: the cards;
* the `.tiles` marker, where the tiles of the canvas are drawn;
* the chrome ops over them: the pixel elements, the decorations in points, the borders of the cards,
  the overlays and the caret;
* the images and the cursor at their points.

The frame fits the op store of the GUI (`opMax`). The ops of the formulas can fill it. Then the
formulas after the room that all other items leave are left out, never the chrome (`formulaRun`,
counted in `Screen.formulasCut`).

Each of `embeds` (none by default, which leaves the frame as it is) is placed in it:

* its cells are written into the grid at its host cell rectangle (`hostRect`);
* the tiles of the host are cut around that rectangle (`cutTile`), and its tiles are added
  (`embedTiles`);
* its ops under its tiles go before the `.tiles` marker of the host, and its ops over them
  immediately after it. Each run is clipped to the preview rectangle (`clipRun`).

The pixel elements, decorations, borders, overlays and caret of the host stay over it. Only the
cells, tiles and chrome of an embed are taken. A composed frame has its decorations as ops, and a
preview has no images, web views or cursor. -/
def screen (s : State) (scr : Screen) (l : Layout := layout s) (embeds : Array Embed := #[]) :
    Screen := Id.run do
  let some p := l.px | return scr
  let ts := tiles s l
  let placed := embeds.map fun e => (e, hostRect p.geom scr.cols scr.rows e)
  let cut (t : PxTile) : Array PxTile :=
    placed.foldl (fun qs (_, r) => qs.flatMap (cutTile p r)) #[t]
  -- an editor tile scrolled by part of a row is drawn by ops before the marker (`scrolledOps`),
  -- the others are the canvas's tiles
  let shown := ts.flatMap fun t => if scrolled t then #[] else cut t
  let tileNums := shown.foldl (init := #[]) fun a t =>
    a ++ #[t.src.x, t.src.y, t.src.w, t.src.h, t.x, t.y]
  let tileNums := placed.foldl
    (fun a (e, r) => a ++ embedTiles e r p.geom.cellW p.geom.cellH) tileNums
  -- an empty tile list means a frame without a pixel layout (the whole grid at the origin): when
  -- every tile is drawn by ops (an editor showing a row in part, alone), one empty tile says there
  -- is a layout
  let tileNums := if tileNums.isEmpty then #[0, 0, 0, 0, 0, 0] else tileNums
  let scrolledRun := ts.flatMap fun t =>
    if scrolled t then scrolledOps p t (cut { t with dy := 0 }) else #[]
  let under := cardOps s p ++ scrolledRun ++
    placed.flatMap fun (e, r) => clipRun e r (opRuns e.frame).1
  -- the cells of the rows after the text are placed by the scrolled tiles too, and what is drawn
  -- on a scrolled tile's rows is cut at its rectangle
  let pts := placeTiles ts p.geom.cellH
  let decoOf (d : Deco) : Array ChromeOp :=
    let c : Rect := match d with
      | .hline r c n _ _ _ => ⟨c, r, n, 1⟩ | .vline c r n _ _ _ => ⟨c, r, 1, n⟩
      | .box x y w h _ _ _ => ⟨x, y, w, h⟩ | .boxFill x y w h _ _ => ⟨x, y, w, h⟩
    clipToScrolled p ts c (decoOps s p pts d)
  let part := partCaret? s p ts scr.cursor
  -- the formulas LeAnTeX laid out first, under everything else drawn over the tiles
  let vts := viewTiles ts
  let rest := placed.flatMap (fun (e, r) => clipRun e r (opRuns e.frame).2) ++
    PxChrome.ops s l ++ scr.decos.flatMap decoOf ++ borderOps s p ++
    PxChrome.overlayOps s l ++ PxChrome.caretOps s l ++ part.getD #[]
  let fms := scr.formulas.map (formulaOps p pts vts)
  let ofs := fms.map (·.1)
  -- an op takes at most two entries: only a frame that might not fit is counted entry by entry
  let most := 2 * (under.size + 1 + rest.size + ofs.foldl (· + ·.size) 0)
  let (fops, cut) := if most ≤ opMax then (ofs.flatten, 0) else
    formulaRun ofs (opMax - min opMax (storeUse under + 1 + storeUse rest))
  let chrome := under ++ #[ChromeOp.tiles] ++ fops ++ rest
  let scr := placed.foldl (fun h (e, r) => blitCells h e.frame r) scr
  -- an image placed in points already (a CAD view's picture) keeps its place
  let images := scr.images.map fun d =>
    if d.pt then d else
    let q := rectPt p pts ⟨d.x, d.y, d.w, d.h⟩
    { d with x := q.x, y := q.y, w := q.w, h := q.h, pt := true }
  -- a UI input's caret is a chrome op (1 point, `caretOps`); the editor's the 2 point
  -- cursor (an op on a row a scrolled tile shows in part, `partCaret?`)
  -- the focused terminal's cursor is its block cell (`Terminal.draw`)
  let termCaret := s.focus == .panel && s.panel.tab == .terminal
  let cursorPt := if (PxChrome.cursor? s l).isSome || part.isSome || termCaret then
    none else scr.cursor.map fun (r, c) => p.cellPt pts c r
  -- no text cursor over an open menu's boxes
  let cursorPt := cursorPt.filter fun (x, y) => !(PxMenu.boxes s l).any (·.box.contains x y)
  -- the formulas stay for their masks (the shell fills them before the frame is drawn): those
  -- their ops draw, cut to what is shown; with the embedded frames' own and the hover's
  let shownFs := (scr.formulas.zip fms).map fun (d, (_, ms)) => { d with masks := ms }
  let formulas := shownFs ++ placed.flatMap (fun (e, _) => e.frame.formulas) ++
    PxHover.formulaMasks s l ++ PxRing.formulaMasks s l ++ PxCad.formulaMasks s l ++
    PxRibbon.formulaMasks s l ++ PxRows.formulaMasks s l
  -- the cell cursor only beside its point: a renderer that finds no point draws the cell
  -- cursor at its canvas cell, where the tiles no longer are (a UI input's caret, the partly
  -- shown row's caret, the terminal's block and a cursor under a menu have no point)
  let cursor := if cursorPt.isNone then none else scr.cursor
  return { scr with tiles := tileNums, chrome, decos := #[], images, cursor, cursorPt, formulas,
                    formulasCut := cut }

/-- The rectangle of a web view in points (the tile that shows its top-left cell). -/
def webRect (s : State) (d : WebDraw) (l : Layout := layout s) : Option (Nat × Nat × Nat × Nat) :=
  l.px.map fun p =>
    let q := rectPt p (tiles s (l := l)) ⟨d.x, d.y, d.w, d.h⟩
    (q.x, q.y, q.w, q.h)

end Ideil.UI.PxFrame
