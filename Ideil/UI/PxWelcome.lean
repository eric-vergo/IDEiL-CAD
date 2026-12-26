/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.View
import Ideil.UI.PxIcons

/-!
# The Welcome tab in pixels

The Welcome page of VS Code (the getting-started editor), drawn over the cell page of the Welcome
tab. `Welcome.draw` stays, for the rules of the TUI and of the cells. The page has these items:

* a large product title with a dim subtitle;
* `Start` and `Recent` headings;
* the actions as links with their codicons;
* the recent entries, each as a link with its folder dim.

Each drawn row stands for its cell row (`cellAt?`). Thus a press, the hand pointer and `×` (forget a
recent entry) keep their cell rules. The keyboard selection (Up and Down) is the focused row: a
rounded `list.hoverBackground` with the focus border.

The metrics come from the `gettingStarted` CSS of VS Code 1.145.2, scaled to the editor card:

* the content is 48 in and 40 down;
* the title is 26 (`fontSize.heading1`) regular, and the subtitle is 15 dim;
* the headings are 18 (`fontSize.heading2`) regular, 34 high;
* the rows are 24 high, with a 16 codicon and 6, and labels 13 in `textLink.foreground`.

The logo mark (the app icon, `UiMetrics.logo`, drawn by PILean: `IdeilArt.Icon`) is above the title,
`logoPt` square. The tile of the icon has a transparent margin of `logoPad` for the shadow. It
starts on the left edge of the rows at the top of the content. The title and each row under it move
down by `logoShift` (`showsLogo`). The rows keep their heights, and `cellAt?` maps a point through
the same placement. Thus a press still goes to the row drawn under it.

The title has no logo in these cases:

* on a page narrower than `logoMinW`;
* when the page is scrolled past the title;
* when the mark will push a row off the page.
-/

namespace Ideil.UI.PxWelcome

open Ideil.Term

/-- The height of a Welcome row (points). -/
def rowH : Nat := 24

/-- The size of the logo mark in points. At 64, the 256 px `logo.png` has exactly 2× and 4× its
pixels at 2× and 1×, so the mipmapped picture stays sharp. -/
def logoPt : Nat := 64
/-- The transparent margin of the icon of the logo (100 of 1024: 6 points). -/
def logoPad : Nat := 6
/-- How far the title and the rows under it move down for the logo (points). This is the 52 points
of the tile and a 16 point gap. -/
def logoShift : Nat := Welcome.logoShiftPt
/-- The narrowest page that shows the logo (points). -/
def logoMinW : Nat := 240

/-- A drawn row: its row index in `Welcome.rows`, its rectangle and the row. -/
structure Placed where
  /-- The index of the row in `Welcome.rows`. -/
  j : Nat
  /-- The box of the row in points. -/
  box : PxRect
  /-- The row. -/
  row : Welcome.Row

/-- The rectangle of the page (the gutter and text of the editor) in points, or `none` when it is
not shown. -/
def area? (s : State) (l : Layout := layout s) : Option PxRect := do
  if s.cur.kind != .welcome || s.overlay.isSome then none
  let p ← l.px
  let a := Welcome.area l
  if a.w == 0 || a.h == 0 then none
  let (x, y) := p.cellPt p.tiles a.x a.y
  let right := p.editor.x + p.editor.w - min (p.editor.x + p.editor.w) 1
  let bot := p.editor.y + p.editor.h - min (p.editor.y + p.editor.h) 1
  return ⟨x, y, right - min right x, bot - min bot y⟩

/-- The points from the top of a placed row down to the top of the next row (`Welcome.advancePt`:
the title with its subtitle). -/
def advanceOf (row : Welcome.Row) : Nat := Welcome.advancePt row

/-- The heights over which the page scrolls, for row `j` from 0. Each height is `Welcome.advancePt`,
and the first row has the top margin of the page above it (40 points, and `drop` for the logo). The
Welcome page of VS Code also scrolls as one. -/
def scrollH (rs : Array Welcome.Row) (drop j : Nat) : Nat :=
  Welcome.advancePt (rs.getD j .blank) + (if j == 0 then 40 + drop else 0)

/-- The rows from the first shown row of the cell page, placed when their top is on the page. The
last row can be shown in part, as the editor cuts the page of VS Code. The rows start `drop` points
below the top of the content.

The page scrolls as one, as the Welcome page of VS Code does. The 40 point top margin (and `drop`)
is above the first row only, and moves up with it. From any later first row, the rows start at the
top of the page. Rows that are fully above the page are left out. -/
def placedFrom (s : State) (r : PxRect) (l : Layout) (drop : Nat) : Array Placed := Id.run do
  let rs := Welcome.rows s
  let t0 := Welcome.top s (Welcome.area l).h
  -- scrolled by part of a row: the rows moved up by it
  let sub := Welcome.subShown s (Welcome.area l).h
  let x := r.x + 48
  let w := min 560 (r.w - min r.w 96)
  let mut y : Int := Int.ofNat (r.y + (if t0 == 0 then 40 + drop else 0)) - sub
  let mut out := #[]
  for j in [t0:rs.size] do
    let row := rs[j]!
    let h := match row with
      | .title => 36 | .blank => 12 | .header _ => 34 | _ => rowH
    if y ≥ Int.ofNat (r.y + r.h) then break
    if y + Int.ofNat (advanceOf row) > Int.ofNat r.y then
      out := out.push { j, box := ⟨x, y.toNat, w, h⟩, row }
    y := y + Int.ofNat (advanceOf row)
  return out

/-- True if the page shows the logo mark above the title. These conditions must be true:

* there is a logo file;
* the rows are at least `logoMinW` wide;
* the title is on the page;
* each row placed without the mark is still placed with it. -/
def showsLogo (s : State) (r : PxRect) (l : Layout := layout s) : Bool :=
  let p0 := placedFrom s r l 0
  !s.uiMetrics.logo.isEmpty && p0.any (fun pl => pl.row == .title && pl.box.w ≥ logoMinW) &&
    (placedFrom s r l logoShift).size == p0.size

/-- The rows as drawn. They move down by `logoShift` when the page shows the logo (`showsLogo`). -/
def placed (s : State) (r : PxRect) (l : Layout := layout s) : Array Placed :=
  placedFrom s r l (if showsLogo s r l then logoShift else 0)

/-- The code point of the codicon of the action row for `Command` (`new-file` for the other
commands). -/
def iconOf : Command → Nat
  | .openFolder => Codicon.cp "folder-opened"
  | .openFileDialog => Codicon.cp "go-to-file"
  | _ => Codicon.cp "new-file"

/-- The painter of the Welcome page, in points. It draws the logo above the title, the title and
subtitle and the headings. It also draws the action and recent rows with their icons, and the
focused row. Empty when the page is not shown. -/
def ops (s : State) (l : Layout := layout s) : Array ChromeOp := Id.run do
  let some r := area? s l | return #[]
  let m := s.uiMetrics
  let th := s.theme
  let fg := th.editor.fg
  let dim := th.dim.fg
  let link := s.theme.fgOr .abbrevFg th.accent.fg
  let items := Welcome.items s
  let sel := Welcome.selected s
  let mut out : Array ChromeOp := #[.rect r.x r.y r.w r.h th.editor.bg]
  let rs := Welcome.rows s
  let logo := showsLogo s r l
  -- the page scrolls as one (its top margin too): the rows pass under its top edge and are cut
  -- at its bottom, the last one shown in part
  out := out.push (.clip r.x r.y r.w r.h)
  for pl in placed s r l do
    let b := pl.box
    let k := ((rs.extract 0 pl.j).filter Welcome.selectable).size
    let isSel := Welcome.selectable pl.row && k == sel && k < items.size
    let hov := s.hoverPt.any fun (x, y) => b.contains x y
    let ty (size : Nat) := b.y + (b.h - min b.h (m.lineBox size)) / 2
    if Welcome.selectable pl.row && (isSel || hov) then
      out := out.push
        (.rect (b.x - min b.x 6) b.y (b.w + 12) b.h (s.theme.bgOr .listHover th.tabActiveBg)
          VsM.radiusSmall)
      if isSel then
        out := out.push
          (.stroke (b.x - min b.x 6) b.y (b.w + 12) b.h (s.theme.fgOr .focusBorder th.accent.fg) 1
            VsM.radiusSmall)
    match pl.row with
    | .title =>
      if logo then
        let y0 := b.y - min b.y (logoShift + logoPad)
        out := out.push (.image m.logo (b.x - min b.x logoPad) y0 logoPt logoPt)
      out := out.push (.text b.x b.y "IDEiL-CAD" 26 fg)
      out := out.push (.text b.x (b.y + b.h) "an IDE for Lean, in Lean" 15 dim)
    | .blank => pure ()
    | .header t =>
      out := out.push (.text b.x (b.y + (b.h - min b.h (m.lineBox 18)) / 2 + 2) t 18 fg)
    | .note t => out := out.push (.text b.x (ty 13) (m.ellipsize 13 400 t b.w) 13 dim)
    | .action c =>
      if m.icons then out := out.push (.icon (iconOf c) b.x (b.y + (b.h - 16) / 2) 16 link)
      out := out.push (.text (b.x + 22) (ty 13) (Welcome.actionLabel c) 13 link)
    | .project p | .file p =>
      let n := Welcome.name p
      let dir :=
        match pl.row with | .file q => (q.parent.map (·.toString)).getD "" | _ => p.toString
      let nw := m.widthPt 13 400 n
      out := out.push (.text b.x (ty 13) (m.ellipsize 13 400 n (b.w - min b.w 24)) 13 link)
      if nw + 40 < b.w then
        out := out.push
          (.text (b.x + nw + 12) (ty 13) (m.ellipsize 13 400 dir (b.w - min b.w (nw + 40))) 13 dim)
      if (isSel || hov) && m.icons then
        out := out.push
          (.icon (Codicon.cp "close") (b.x + b.w - min (b.x + b.w) 20) (b.y + (b.h - 16) / 2) 16
            dim)
  out := out.push .unclip
  return out

/-- The cell that a point on the page stands for. On a row, this is the cell of the row (its `×`
cell over the close icon). In other places on the page, there is no cell. The value `none` means
that this is not the Welcome page. -/
def cellAt? (s : State) (x y : Nat) (l : Layout := layout s) (r? : Option PxRect := area? s l) :
    Option (Nat × Nat) := do
  let r ← r?
  if !r.contains x y then none
  let a := Welcome.area l
  let t0 := Welcome.top s a.h
  let (x0, _) := Welcome.cols a
  -- the rows as drawn (moved up by the part of a row the page is scrolled by)
  match (placed s r l).find? fun pl =>
    pl.box.y ≤ y && y < pl.box.y + pl.box.h && Welcome.selectable pl.row with
  | some pl =>
    let row := a.y + (pl.j - t0)
    let onX := x + 24 ≥ pl.box.x + pl.box.w &&
      (match pl.row with | .project _ | .file _ => true | _ => false)
    return (if onX then Welcome.closeCol a else x0 + 2, row)
  | none => return (s.cols, s.rows)

end Ideil.UI.PxWelcome
