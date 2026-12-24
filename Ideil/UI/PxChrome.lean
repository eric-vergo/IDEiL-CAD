/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.View
import Ideil.UI.Codicon
import Ideil.UI.PxTabs
import Ideil.UI.PxCad
import Ideil.UI.PxSide
import Ideil.UI.PxCrumbs
import Ideil.UI.PxPanel
import Ideil.UI.PxScroll
import Ideil.UI.PxPick
import Ideil.UI.PxMenu
import Ideil.UI.PxFind
import Ideil.UI.PxForm
import Ideil.UI.PxTitle
import Ideil.UI.PxTrust
import Ideil.UI.PxRibbon
import Ideil.UI.PxDialog
import Ideil.UI.PxInfo
import Ideil.UI.PxWelcome
import Ideil.UI.PxLibrary
import Ideil.UI.PxWeb
import Ideil.UI.PxHover
import Ideil.UI.PxHelp
import Ideil.UI.PxThemeEd
import Ideil.UI.PxGutter
import Ideil.UI.PxRows
import Ideil.UI.PxInfoBody
import Ideil.UI.PxPanelList
import Ideil.UI.PxImage
import Ideil.UI.PxPicker
import Ideil.UI.PxDiff
import Ideil.UI.PxThemeSample

/-!
# Pixel chrome: the status bar and the chrome of the frame

The chrome of the GUI, drawn with the pixel primitives (`ChromeOp`, window points) instead of cells
(`docs/design/pixel-chrome.md`). This module has the **status bar**. It is the 22 point band of VS
Code at the bottom of the window (`PxLayout.status`). Its text is in the UI font at 12 points, and
the branch and problem glyphs are Codicons.

The reducer keeps its status row (`Layout.status`, the last row), and the band shows it. Its content
is `View.statusText`, cut into pieces at the item separators (`pieces`: `|` and runs of two or more
spaces).

There are two placements (`Placement`):

- `cells`: each piece starts where its first cell is (`col × cell width`). Thus each item keeps its
  cell span as its hit target, and the scripts and tests that use cells click the same items. The
  text is in the UI font, which is narrower than the cells.
- `packed` (the placement of the GUI): the pieces are laid out from their measured widths, with the
  paddings of VS Code.

`hitCol` maps a point of the band to the cell column that `RunChrome.statusHit` reads. Thus a click
in points and a click in cells go to the same item. The ops come from `ops`, and the GUI shell puts
them in `Screen.chrome` for each frame. Nothing in this module runs in the terminal
(`State.pxGeom = none`).

## Main definitions

* `segments`, `hitCol`, `statusOps`, `statusCol?`: the status bar.
* `ops`, `overlayOps`: the ops of all painters of a frame, under and over the overlays.
* `overlayRects`: the boxes of the overlays, where a native web view gets a hole.
* `cursor?`, `caretOps`: the caret of a pixel input.
-/

namespace Ideil.UI.PxChrome

open Ideil.Term

/-- Pixel placement of the status pieces. -/
inductive Placement
  /-- Each piece starts at its first cell (`col × cell width`), so an item keeps its cell span as
  its hit target. The text is in the UI font. -/
  | cells
  /-- The pieces are laid out from their measured widths, with the paddings of VS Code (the
  placement of the GUI). -/
  | packed
deriving Repr, BEq, Inhabited

/-- The status bar metrics of VS Code, in points. The text is 12, and icons are 14. The icons stand
in for its 16 px codicons at the narrower cell placement. The item padding is 5, and the first item
is 8 from the edge. -/
def statusFont : Nat := 12
/-- The size of a status bar codicon in the cell placement (points). This is the 16 px icon of VS
Code, made narrower. -/
def statusIcon : Nat := 14
/-- The padding on each side of a status bar item (points), 5 as in VS Code. -/
def itemPad : Nat := 5

/-- The pieces of the status text: `(first cell column, cell width, text)`. The text is cut at `|`
(a piece of its own) and at runs of two or more spaces. Single spaces stay inside a piece. -/
def pieces (t : String) : Array (Nat × Nat × String) := statusPieces t

/-- The Codicon that stands for a status glyph (`⑂` branch, `⊗` errors, `⚠` warnings). -/
def iconOf : Char → Option Nat
  | '⑂' => some Codicon.gitBranch
  | '⊗' => some Codicon.error
  | '⚠' => some Codicon.warning
  | _ => none

/-- A piece split into text runs and icons (`none` when the icons are not available). -/
def runs (m : UiMetrics) (t : String) : Array (Sum String Nat) := Id.run do
  let mut out : Array (Sum String Nat) := #[]
  let mut cur := ""
  -- the language status `{}` is VS Code's `$(bracket)` codicon (its label's
  -- space after it is the gap, `IconGap.Site.status`)
  let t := if m.icons then t.replace "{}" "\uE001" else t
  for c in t.toList do
    match (if m.icons then
      (if c == '\uE001' then some (Codicon.cp "bracket") else iconOf c) else none) with
    | some cp =>
      if !cur.isEmpty then out := out.push (.inl cur)
      cur := ""
      out := out.push (.inr cp)
    | none => cur := cur.push c
  if !cur.isEmpty then out := out.push (.inl cur)
  return out

/-- The status bar codicons of VS Code (16, the codicon font size) in the packed placement. -/
def packedIcon : Nat := 16
/-- The side padding of the floating status bar (`padding-left: spacing.size120`). Also, the label
margin of an item (3 on each side) and its padding (5 on each side). -/
def sidePad : Nat := 12
/-- The margin on each side of the label of a status bar item (points), 3 as in VS Code. -/
def labelMargin : Nat := 3

/-- The width of a piece in points (icons are `icon` wide). -/
def pieceWidth (m : UiMetrics) (t : String) (icon : Nat := statusIcon) : Nat :=
  (runs m t).foldl (init := 0) fun acc r => acc + match r with
    | .inl s => m.widthPt statusFont 400 s
    | .inr _ => icon

/-- The groups of the packed placement, as the left and right status groups of VS Code. The pieces
before the `Ln` item go on the left (product, branch, problems, file). The other pieces go on the
right. The `|` separators are removed. -/
def groups (ps : Array (Nat × Nat × String)) :
    Array (Nat × Nat × String) × Array (Nat × Nat × String) :=
  let ps := ps.filter (·.2.2 != "|")
  let i := (ps.findIdx? (·.2.2.startsWith "Ln ")).getD ps.size
  (ps.extract 0 i, ps.extract i ps.size)

/-- A placed piece. It has these values:

* its cell column and width (the item of the cell rules);
* its text;
* its rectangle in the band (`x`, `w`: the hit target);
* the width that it can use to draw (`room`). -/
structure Seg where
  /-- The first cell column of the piece. -/
  col : Nat
  /-- The width of the piece in cells. -/
  cells : Nat
  /-- The text of the piece. -/
  text : String
  /-- The left edge of the hit target of the piece in the band (points). -/
  x : Nat
  /-- The width of the hit target of the piece (points). -/
  w : Nat
  /-- The width that the piece can use to draw (points). -/
  room : Nat
deriving Repr, BEq, Inhabited

/-- The pieces of the status bar placed in the band `band`. The cell width `cellW` is in hundredths
of a point. -/
def segments (m : UiMetrics) (t : String) (band : PxRect) (cellW : Nat) (pl : Placement := .cells) :
    Array Seg := Id.run do
  let ps := pieces t
  let mut out : Array Seg := #[]
  for i in [0:ps.size] do
    let (col, cells, text) := ps[i]!
    match pl with
    | .cells =>
      let x0 := band.x + col * cellW / 100
      let x1 := band.x + (col + cells) * cellW / 100
      let next := match ps[i + 1]? with
        | some (c, _, _) => band.x + c * cellW / 100
        | none => band.x + band.w
      out := out.push { col, cells, text, x := x0, w := x1 - min x1 x0, room := next - min next x0 }
    | .packed => pure ()
  if pl == .packed then
    -- left group from the padding, right group packed against the right padding
    let (left, right) := groups ps
    let mut lx := band.x + sidePad + labelMargin
    for (col, cells, text) in left do
      let w := pieceWidth m text packedIcon + 2 * itemPad
      out := out.push { col, cells, text, x := lx, w, room := w }
      lx := lx + w + 2 * labelMargin
    let ws := right.map fun (_, _, t) => pieceWidth m t packedIcon + 2 * itemPad
    let total := ws.foldl (· + ·) 0 + 2 * labelMargin * right.size
    let mut rx := band.x + band.w - min (band.x + band.w) (sidePad + total) + labelMargin
    rx := max rx lx
    for i in [0:right.size] do
      let (col, cells, text) := right[i]!
      out := out.push { col, cells, text, x := rx, w := ws[i]!, room := ws[i]! }
      rx := rx + ws[i]! + 2 * labelMargin
  return out

/-- The cell column that a point of the band stands for (`none`: between the items). With the
`cells` placement, this is the column under `x`. With `packed`, it is the first column of the item.
-/
def hitCol (segs : Array Seg) (pl : Placement) (cellW : Nat) (bandX x : Nat) : Option Nat :=
  (segs.find? fun g => g.x ≤ x && x < g.x + g.w).map fun g =>
    match pl with
    | .cells => min (g.col + g.cells - 1) ((x - min x bandX) * 100 / max cellW 1)
    | .packed => g.col

/-- The ops of one piece: text runs and icons from `x`, vertically centered in `band`. When they do
not fit, they are clipped to the room of the piece. -/
def segOps (m : UiMetrics) (g : Seg) (band : PxRect) (fg : Color) (pl : Placement)
    (hoverBg : Option Color := none) : Array ChromeOp := Id.run do
  let icon := if pl == .packed then packedIcon else statusIcon
  let lb := m.lineBox statusFont
  let ty := band.y + (band.h - min band.h lb) / 2
  let iy := band.y + (band.h - min band.h icon) / 2
  let fits := pieceWidth m g.text icon ≤ g.room
  let mut x := g.x + (if pl == .packed then itemPad else 0)
  let mut out : Array ChromeOp := #[]
  -- the hover
  if let some c := hoverBg then out := out.push (.rect g.x band.y g.w band.h c)
  if !fits then out := out.push (.clip g.x band.y g.room band.h)
  for r in runs m g.text do
    match r with
    | .inl s =>
      let s := if fits || (runs m g.text).size > 1 then s else m.ellipsize statusFont 400 s g.room
      out := out.push (.text x ty s statusFont fg)
      x := x + m.widthPt statusFont 400 s
    | .inr cp =>
      out := out.push (.icon cp x iy icon fg)
      x := x + icon
  if !fits then out := out.push .unclip
  return out

/-- The placement that the GUI uses: `packed`, the item groups of VS Code. -/
def placement : Placement := .packed

/-- The status bar as pixel chrome: the background of the band, the strip above it (the background
of the message row) and the pieces. Empty without `State.pxGeom`. -/
def statusOps (s : State) (l : Layout := layout s) : Array ChromeOp := Id.run do
  let some p := l.px | return #[]
  if l.status.isEmpty then return #[]
  let st := s.theme.status
  let (fg, bg) := if st.reverse then (st.bg, st.fg) else (st.fg, st.bg)
  let _ := bg  -- the status area is on the shell (VS Code's floating panels)
  let mut out : Array ChromeOp := #[]
  let hov := match (s.theme.get .statusItemHoverBg).bg with | .default => st.fg | c => c
  for g in segments s.uiMetrics (statusText s) p.statusItems p.geom.cellW placement do
    let over := s.hoverPt.any fun (x, y) => p.statusItems.contains x y && g.x ≤ x && x < g.x + g.w
    -- an error, warning or prominent item on its own background, in its own colour
    match statusItemSlot? s g.text with
    | some k =>
      out := out ++ segOps s.uiMetrics g p.statusItems (s.theme.fgOr k fg) placement
        (some (s.theme.bgOr k hov))
    | none =>
      out := out ++
        segOps s.uiMetrics g p.statusItems fg placement (if over then some hov else none)
  return out

/-- The cell column of the status item under the point `(x, y)`, `none` when the point is not on
an item of the band. -/
def statusCol? (s : State) (x y : Nat) (l : Layout := layout s) : Option Nat := do
  let p ← l.px
  if !p.status.contains x y then none
  hitCol (segments s.uiMetrics (statusText s) p.statusItems p.geom.cellW placement) placement
    p.geom.cellW p.statusItems.x x

/-- Each pixel chrome op of the frame below the overlays, from bottom to top. First come the ops of
each painter, then the status bar. The painters are Welcome, the theme editor, the gutter, the web
toolbar, the title bar and the trust banner. Then come the side bar, the tabs, the infoview, the
breadcrumbs, the panel, the image chrome, the edges of a CAD view, the diff chrome, and the
scrollbars. -/
def ops (s : State) (l : Layout := layout s) : Array ChromeOp :=
  PxWelcome.ops s l ++ PxThemeEd.ops s l ++ PxThemeSample.ops s l ++ PxPicker.ops s l ++
    PxGutter.ops s l ++ PxRows.ops s l ++ PxLibrary.ops s l ++
  PxWeb.ops s l ++ PxTitle.ops s l ++ PxTrust.ops s l ++ PxRibbon.ops s l ++
  PxSide.ops s l ++ PxTabs.ops s l ++
    PxInfo.ops s l ++
    PxInfoBody.ops s l ++
  PxCrumbs.ops s l ++ PxPanel.ops s l ++ PxPanelList.allOps s l ++ PxImage.ops s l ++
    PxCad.ops s l ++ PxDiff.ops s l ++
  PxScroll.ops s l ++ statusOps s l

/-- The boxes of the pixel overlays (find widget, toast, quick pick, menus, dialog). A native web
view gets a hole there (`Backend.webViewHoles`), so a page never hides an overlay. -/
def overlayRects (s : State) (l : Layout := layout s) : Array PxRect :=
  ((PxFind.frame? s l).bind (·.2.get? .box)).toArray ++ PxForm.boxes s l ++
    (PxDialog.toasts s l).map (·.box) ++
  (PxPick.geo? s l).toArray.map (·.box) ++ (PxMenu.boxes s l).map (·.box) ++
    (PxDialog.geo? s l).toArray.map (·.box) ++
  PxHover.boxes s l ++ ((PxHelp.frame? s l).bind (·.2.get? .box)).toArray

/-- The overlays in pixels, over all other items. These are hovers, the find widget, the toasts, the
quick pick, the context menus, the dialog and the key reference. -/
def overlayOps (s : State) (l : Layout := layout s) : Array ChromeOp :=
  ((PxForm.frame? s l).map (PxForm.ops s)).getD #[] ++
  PxHover.ops s l ++ ((PxFind.frame? s l).map fun (vm, hs) => PxFind.ops vm s hs).getD #[] ++
  PxDialog.toastOps s l ++ PxPick.ops s l ++ PxMenu.ops s l ++ PxDialog.dialogOps s l ++
  ((PxHelp.frame? s l).map fun (vm, hs) => PxHelp.ops vm s hs).getD #[]

/-- The text cursor of a pixel input, if one has it. The input is the quick pick, the inline name
input of the tree, or the field of the find widget. -/
def cursor? (s : State) (l : Layout := layout s) : Option (Nat × Nat) :=
  (((PxPick.cursor? s l).orElse fun _ => PxSide.inputCursor? s l).orElse fun _ =>
    PxForm.caret? s l).orElse fun _ =>
    (PxFind.frame? s l).bind fun (vm, hs) => PxFind.cursor? vm s hs

/-- The caret of a UI input. It is 1 point wide, as in the browser, in `input.foreground` (the caret
of the editor stays 2: `editor.cursorWidth`). It is as high as the line box of 13 points. It is at
the point of `cursor?`, centered in the box of 18 points of that point. -/
def caretOps (s : State) (l : Layout := layout s) : Array ChromeOp :=
  match cursor? s l with
  | some (x, y) =>
    let h := s.uiMetrics.lineBox 13
    let fg := match (s.theme.get .input).fg with | .default => s.theme.editor.fg | c => c
    #[.rect x (y + (18 - min 18 h) / 2) 1 h fg]
  | none => #[]

end Ideil.UI.PxChrome
