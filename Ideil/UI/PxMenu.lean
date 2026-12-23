/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.View
import Ideil.UI.Codicon
import Ideil.UI.PxPick
import Ideil.UI.Panel

/-!
# Context menus in pixels

The custom menu of VS Code (`docs/design/chrome.md`, "Menus", and the `.monaco-menu` styles in the
workbench bundle):

* The box has `menu.background`, a 1 point `menu.border`, `cornerRadius.large` 8, the widget shadow,
  and 4 points of padding at the top and bottom.
* Items are 24 high, with a 4 point margin on each side. The selected item is on
  `menu.selectionBackground`, radius 6.
* The title is 13 points, from 24 in. The key hint is right-aligned, 24 from the edge, in the dim
  color.
* The first row of a group is under a 1 point separator in `menu.separatorBackground`.
* The parent of a submenu is drawn next to it, with its row selected. The submenu is at the row of
  the parent, and goes 4 over its right edge.

A menu that is taller than the window keeps the `▲` and `▼` rows of the reducer.

The menu opens at the point of the cell to which the reducer anchored it (`ContextMenu.rect`). It
moves left or up to stay in the window. Rows map to the cells of the rows of the reducer
(`cellAt?`). Outside the boxes, a point keeps its cell, unless that cell is under a cell box. Then
it has no cell.
-/

namespace Ideil.UI.PxMenu

open Ideil.Term

/-- The text size of the menu (points). -/
def font : Nat := 13
/-- The height of a menu row (points), 24 as in VS Code. -/
def rowH : Nat := 24
/-- The padding of the menu above, below and next to its rows (points), 4 as in VS Code. -/
def pad : Nat := 4

/-- One menu level as placed: the menu, its cell box and its box in points. -/
structure Box where
  /-- The menu this level shows. -/
  m : ContextMenu
  /-- The box of the level in cells. -/
  cells : Rect
  /-- The box of the level in points. -/
  box : PxRect
deriving Inhabited

/-- The width of the box for its items: 4 + 24 + title + 32 + keys + 24 + 4, at least 160. -/
def widthOf (s : State) (m : ContextMenu) : Nat :=
  let mm := s.uiMetrics
  let tw := m.items.foldl (fun a it => max a (mm.widthPt font 400 it.title)) 0
  let kw := m.items.foldl (fun a it => max a (mm.widthPt 12 400 (PxPick.macKeys it.keys))) 0
  max 160 (2 * pad + 24 + tw + (if kw > 0 then 32 + kw else 0) + 24)

/-- The box of a level in points, from its anchor point. It stays inside the window, above the
status area. -/
def place (s : State) (p : PxLayout) (m : ContextMenu) (cells : Rect) (ax ay : Nat) : Box :=
  let w := widthOf s m
  let h := 2 * pad + cells.h * rowH
  let maxX := p.window.w - min p.window.w (w + 4)
  let maxY := p.status.y - min p.status.y (h + 2)
  { m, cells, box := ⟨min ax maxX, min ay maxY, w, h⟩ }

/-- The levels of the open menu: the parent (if there is one), then the menu. -/
def boxes (s : State) (l : Layout := layout s) : Array Box := Id.run do
  let some (.contextMenu m) := s.overlay | return #[]
  let some p := l.px | return #[]
  let rc := contextMenuRect s m
  if rc.isEmpty then return #[]
  let anchor (r : Rect) : Nat × Nat := (p.colX r.x, (p.rowBand r.y).1)
  match m.toParent? with
  | some pm =>
    let prc := contextMenuRect s pm
    let (ax, ay) := anchor prc
    let pb := place s p pm prc ax ay
    -- the submenu at its parent's selected row, overlapping the parent's right edge by 4
    let sy := pb.box.y + pad + (pm.sel - min pm.sel pm.scroll) * rowH - min (pb.box.y + pad) pad
    let sb := place s p m rc (pb.box.x + pb.box.w - min (pb.box.x + pb.box.w) 4) sy
    return #[pb, sb]
  | none =>
    let (ax, ay) := anchor rc
    return #[place s p m rc ax ay]

/-- The point rectangle of row `i` of a level (0 is the first row of the box). -/
def rowRect (b : Box) (i : Nat) : PxRect :=
    ⟨b.box.x + pad, b.box.y + pad + i * rowH, b.box.w - min b.box.w (2 * pad), rowH⟩

/-- The painter of one menu level `b`, in points: shadow, box, border, its rows with title and key
hint, and the selected row. `selected` is `true` if the selection of this level is shown. -/
def levelOps (s : State) (b : Box) (selected : Bool) : Array ChromeOp := Id.run do
  let mm := s.uiMetrics
  let th := s.theme
  let m := b.m
  let bx := b.box
  let bg := s.theme.bgOr .menu (s.theme.bgOr .popup th.tabActiveBg)
  let fg := s.theme.fgOr .menu th.editor.fg
  let dim := th.dim.fg
  -- the menu's `box-shadow: 0 0 8px 2px widget.shadow` (#0000005C)
  let mut out : Array ChromeOp :=
    #[.shadow (bx.x - min bx.x 2) (bx.y - min bx.y 2) (bx.w + 4) (bx.h + 4) (.rgb 0 0 0)
      (VsM.radius + 2) 8 92]
  out := out.push (.rect bx.x bx.y bx.w bx.h bg VsM.radius)
  out :=
    out.push (.stroke bx.x bx.y bx.w bx.h (s.theme.fgOr .menuBorder th.borderLine) 1 VsM.radius)
  let ov := m.overflow
  -- with the pointer on one of the rows, that row alone is highlighted (a menu
  -- opened by a press showed its first item selected and the hovered one)
  let onRow := s.hoverPt.any fun (x, y) => (List.range b.cells.h).any fun i =>
    (rowRect b i).contains x y
  for i in [0:b.cells.h] do
    let r := rowRect b i
    let ty := r.y + (rowH - min rowH (mm.lineBox font)) / 2
    if ov && (i == 0 || i + 1 == b.cells.h) then
      let down := i != 0
      let on := if down then m.canScrollDown else m.canScrollUp
      if mm.icons then
        out := out.push
          (.icon
            (Codicon.cp
              (if down then
                "chevron-down" else
                  "chevron-up")) (r.x + (r.w - 16) / 2) (r.y + 4) 16 (if on then fg else dim))
      continue
    let k := if ov then m.scroll + i - 1 else i
    let some it := m.items[k]? | continue
    let isSel := k == m.sel && selected && !onRow
    let hov := s.hoverPt.any fun (x, y) => r.contains x y
    if isSel || hov then
      out := out.push (.rect r.x r.y r.w r.h (s.theme.bgOr .menuSel th.accent.fg) 6)
    -- a group's separator over its first row (`.action-label.separator`: 1 point of
    -- `menu.separatorBackground`, 10 in from each side)
    if it.groupStart then
      out := out.push (.rect (r.x + 10) r.y (r.w - min r.w 20) 1 (s.theme.fgOr .menuSeparator bg))
    let rowFg := if it.dim then dim else if isSel || hov then s.theme.fgOr .menuSel fg else fg
    if it.checked && mm.icons then
      out := out.push
        (.icon (Codicon.cp "check") (r.x + 3) (r.y + (rowH - min rowH 14) / 2) 14 rowFg)
    out :=
      out.push (.text (r.x + 20) ty (mm.ellipsize font 400 it.title (r.w - min r.w 44)) font rowFg)
    if !it.keys.isEmpty then
      let k := PxPick.macKeys it.keys  -- macOS's glyphs (VS Code's menus: `⌘W`)
      let kw := mm.widthPt 12 400 k
      out := out.push
        (.text (r.x + r.w - min (r.x + r.w) (20 + kw)) (r.y + (rowH - min rowH (mm.lineBox 12)) / 2)
          k 12 dim)
    if (match it.action with | .submenu _ => true | _ => false) && mm.icons then
      out := out.push
        (.icon (Codicon.cp "chevron-right") (r.x + r.w - min (r.x + r.w) 20) (r.y + 4) 16 rowFg)
  return out

/-- The painter of the open menu: the ops of each level, parents first. Empty without a menu. -/
def ops (s : State) (l : Layout := layout s) : Array ChromeOp :=
    ((boxes s l).map fun b => levelOps s b true).flatten

/-- The cell that a point stands for when a menu is open (`none` if there is no menu). -/
def cellAt? (s : State) (x y : Nat) (other : Option (Nat × Nat)) (l : Layout := layout s)
    (bs : Array Box := boxes s l) : Option (Nat × Nat) := do
  if bs.isEmpty then none
  -- the top level first (the submenu over its parent)
  for b in bs.reverse do
    if b.box.contains x y then
      let i := (y - min y (b.box.y + pad)) / rowH
      return (b.cells.x + 1, b.cells.y + min i (b.cells.h - min b.cells.h 1))
  let underBox (c : Nat × Nat) := bs.any fun b => b.cells.contains c.1 c.2
  return match other with
    | some c => if underBox c then (s.cols, s.rows) else c
    | none => (s.cols, s.rows)

/-- The named targets in points: `menu` (`menu.parent` for a parent level), and `menu.item:<title>`
for each row (with the same prefix). -/
def targets (s : State) (l : Layout := layout s) : Array (String × PxRect) := Id.run do
  let bs := boxes s l
  let mut out := #[]
  for k in [0:bs.size] do
    let b := bs[k]!
    let pre := if k + 1 == bs.size then "menu" else "menu.parent"
    out := out.push (pre, b.box)
    let ov := b.m.overflow
    for i in [0:b.cells.h] do
      if ov && (i == 0 || i + 1 == b.cells.h) then continue
      let kk := if ov then b.m.scroll + i - 1 else i
      if let some it := b.m.items[kk]? then
        out :=
          out.push (s!"{pre}.item:{it.title.map fun c => if c == ' ' then '_' else c}", rowRect b i)
  return out

end Ideil.UI.PxMenu
