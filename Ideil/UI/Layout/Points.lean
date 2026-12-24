/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.Layout.Cells
import Ideil.UI.Layout.SplitView

/-!
# The point-first layout of the GUI

`SplitView` lays out the panes of the GUI in points, as the workbench grid of VS Code lays out its
parts. The cell grid of the reducer is derived from them. There are three split views:

* the **root row**, not proportional. It has these views:
  - the activity bar (fixed);
  - the side bar (Low, at least 170, snaps on a sash drag);
  - the gap after the side bar (fixed);
  - the editor part (High, at least the minimum of its groups);
  - the infoview (Low, at least 170);
  - the right margin of the window (fixed);
* the **editor groups**, proportional. The left and the right group (each at least 220) keep the
  ratio that they were given at any width;
* the **editor column**, not proportional: the editor card (High, at least 70 high), the gap, the
  panel card (Normal, at least 77).

A window resize goes to the High view first. When the editor part is above its minimum, it takes the
full change, so its left edge, and the text in it, do not move. Then the side bar gives way, then
the infoview (Code-OSS visits the Low views in order). Below the sum of the minimums, the views go
past the window and are clipped at its edge, as in VS Code. A resize hides nothing. A snap (the side
bar hidden) occurs only on a sash drag far enough below its minimum.

Each split view is built again from the sizes that the panes had (`Input`). Thus the layout is a
pure function of the sizes of the state and a window size in points (`panes`). It can be laid out
for any rectangle. Because the High view has no bound, the new build gives exactly the split view
that Code-OSS keeps between layouts. The editor part takes what the others leave, or it is at its
minimum and the content goes past the window.

The cells follow (`cells`). The columns of a pane are those that fit in its points. For the side bar
they are rounded, because it is drawn in points and has no tile. The remainder is a padding in the
pane. The rows are those that fit in the editor card and the panel card. `Layout.compose` then puts
the cards at the points.

## Main definitions

* `Points.Input`, `Points.Panes`, `Points.Split`: the sizes in, the panes out.
* `Points.row`, `Points.groups`, `Points.column`: the three split views, laid out
  (`SplitView.laidOut`).
* `Points.panes`: each pane in points. `Points.cells`: the cell `Layout` of the panes.
* `Points.sideSash`, `Points.infoSash`, `Points.splitSash`: the sash indexes of a drag.

## References

* `Ideil/UI/Layout/SplitView.lean`: the port of Code-OSS `splitview.ts` that this module drives, and
  the part table (Code-OSS `layout.ts`, the parts under `src/vs/workbench/browser/parts/`).
* `docs/design/split-view-layout.md`: points first in the GUI.
* `docs/design/split-view-layout.md`: this layout, the overflow rule and the measurements.
-/

namespace Ideil.UI.Layout.Points

open SplitView

/-- The activity bar's view across: from the window's left edge to the bar card's right edge. -/
def actPt : Nat := VsM.actX + VsM.actW

/-- The editor groups as the state has them. -/
inductive Split where
  /-- One group. -/
  | one
  /-- Two groups, half the room each (VS Code's new split). -/
  | even
  /-- Two groups, with the right group this many points wide (with its border). This is for a split
  whose proportions are not known yet (from a session, or a terminal width), taken at this room. -/
  | right (pt : Nat)
  /-- Two groups with saved proportions `(left, right)`. -/
  | ratio (left right : Nat)
  /-- Two groups, with the left group this many points wide at any width of the window. The right
  group takes the rest. This is the CAD layout. -/
  | left (pt : Nat)
deriving Repr, BEq, Inhabited

/-- What the point layout is laid out from: the window in points, and where the cards start and end
vertically. It also has the size of each pane, and if it is shown. The size of a hidden pane is the
size that it comes back at. -/
structure Input where
  /-- The window's width. -/
  winW : Nat
  /-- The cards' top edge (under the title row, or the margin). -/
  top : Nat
  /-- The cards' bottom edge (over the status area's margin). -/
  bottom : Nat
  /-- The side bar card's width. -/
  side : Nat := 0
  /-- True if the side bar is shown. -/
  sideShown : Bool := false
  /-- The infoview's width (its border included). -/
  info : Nat := 0
  /-- True if the infoview is shown. -/
  infoShown : Bool := false
  /-- The editor groups. -/
  split : Split := .one
  /-- The panel card's height. -/
  panel : Nat := 0
  /-- True if the panel is shown. -/
  panelShown : Bool := false
deriving Repr, BEq, Inhabited

/-- Every pane in points. -/
structure Panes where
  /-- The side bar card's width (0: hidden). -/
  side : Nat := 0
  /-- The editor part: the editor card from its left edge to the infoview (or to its right edge
  without one). -/
  editor : Nat := 0
  /-- The infoview's width, its border included (0: hidden). -/
  info : Nat := 0
  /-- The left group's width (with one group: the whole room). -/
  left : Nat := 0
  /-- The right group's width, its border included (0: one group). -/
  right : Nat := 0
  /-- The editor card's height. -/
  editorH : Nat := 0
  /-- The panel card's height (0: hidden). -/
  panel : Nat := 0
deriving Repr, BEq, Inhabited

/-- The root row's sash after the side bar (a drag resizes the side bar). -/
def sideSash : Nat := 1

/-- The root row's sash after the editor part (a drag resizes the infoview). -/
def infoSash : Nat := 3

/-- The editor groups' sash (between the two groups). -/
def splitSash : Nat := 0

/-- The editor column's sash after the editor card (a drag resizes the panel). -/
def panelSash : Nat := 0

/-- The points of the editor card's borders inside the editor part: its left border, and its
right one when no infoview follows. -/
def borders (infoShown : Bool) : Nat := if infoShown then 1 else 2

/-- The editor part's minimum: its groups' (220 each) and its borders, at least the part's 220. -/
def editorMin (i : Input) : Nat :=
  let groups := if i.split == .one then 1 else 2
  max Part.editorMinW (groups * Part.editorMinW + borders i.infoShown)

/-- The root row as the last layout left it, before it is laid out at `i.winW`. The editor part
takes what the others leave, at least its minimum. -/
def rowOf (i : Input) : SplitView :=
  let sd := if i.sideShown then i.side else 0
  let inf := if i.infoShown then i.info else 0
  let rest := actPt + sd + VsM.gap + inf + VsM.gap
  let edMin := editorMin i
  let ed := max edMin (i.winW - min i.winW rest)
  let items := [fixedItem actPt, item Part.sideBar i.side i.sideShown, fixedItem VsM.gap,
    { view := Part.editorW edMin, size := ed }, item Part.infoview i.info i.infoShown,
    fixedItem VsM.gap]
  { items, size := (items.map (·.size)).sum }

/-- The root row laid out at the window's width. -/
def row (i : Input) : SplitView := laidOut (rowOf i) i.winW

/-- The size of view `k` of `sv`. -/
def sizeAt (sv : SplitView) (k : Nat) : Nat := (itemAt sv.items k).size

/-- The room of the editor groups in an editor part `editor` points wide. -/
def groupRoom (i : Input) (editor : Nat) : Nat := editor - min editor (borders i.infoShown)

/-- The editor groups' split view with saved proportions `(l, r)`, before it is laid out. -/
def groupsOf (l r : Nat) : SplitView :=
  proportionalOf [(Part.editorGroup, l), (Part.editorGroup, r)]

/-- The saved proportions of `sp` in a room of `room` points (`none`: one group). -/
def proportionsOf (sp : Split) (room : Nat) : Option (Nat × Nat) :=
  match sp with
  | .one => none
  | .even => some (1, 1)
  | .right pt => let r := max 1 (min pt room); some (max 1 (room - min room r), r)
  | .ratio l r => if l + r == 0 then some (1, 1) else some (l, r)
  | .left pt =>
    -- in a room for both minimums, each group has at least its own
    let l := max 1 (min pt (room - min room Part.editorMinW))
    some (l, max 1 (room - min room l))

/-- The editor groups laid out in `room` points. They are proportional, so the saved ratio stays at
any size. Each group is at least 220, and goes past the room below that. -/
def groups (l r room : Nat) : SplitView := laidOut (groupsOf l r) room

/-- The editor column before it is laid out in `h` points. The editor card takes what the panel and
the gap leave, at least its 70. -/
def columnOf (i : Input) (h : Nat) : SplitView :=
  let rest := if i.panelShown then VsM.gap + i.panel else 0
  let ed := max Part.editorMinH (h - min h rest)
  let items := [{ view := Part.editorH, size := ed }, fixedItem VsM.gap i.panelShown,
    item Part.panel i.panel i.panelShown]
  { items, size := (items.map (·.size)).sum }

/-- The editor column laid out between the cards' top and bottom edges. -/
def column (i : Input) : SplitView :=
  let h := i.bottom - min i.bottom i.top
  laidOut (columnOf i h) h

/-- Every pane in points for the input `i`. -/
def panes (i : Input) : Panes :=
  let r := row i
  let editor := sizeAt r 3
  let room := groupRoom i editor
  let (left, right) := match proportionsOf i.split room with
    | none => (room, 0)
    | some (l, rt) => let g := groups l rt room; (sizeAt g 0, sizeAt g 1)
  let c := column i
  { side := if i.sideShown then sizeAt r 1 else 0, editor, info := if i.infoShown then sizeAt r 4
      else 0, left, right, editorH := sizeAt c 0, panel := if i.panelShown then sizeAt c 2 else 0 }

/-- The cell layout of the panes `pn` (window cell `cw × ch`, hundredths of a point):

* the columns of each pane are those that fit in its points (rounded for the side bar);
* the rows of the editor are those that fit in its card, under the tab strip and the breadcrumbs;
* the rows of the panel are those that fit in its card, under its header;
* the rows of the find bar are those of the overlays. The message and status rows are those of the
  status area (no status row when `p.statusBar` is off).

`cmd` means that the command bar is on row 0. `ban` means that the trust banner is on the row under
it. `split` means two groups, and tells if the right group has the focus. The sizes in points go
with the layout for `compose`. -/
def cells (p : LayoutPrefs) (i : Input) (pn : Panes) (cw ch : Nat) (cmd ban : Bool)
    (docCount findRows lineCount : Nat) (split : Option Bool) (lineCount2 : Nat) : Layout :=
  let cw := max cw 1
  let ch := max ch 1
  let sideW := if pn.side > 0 then max 1 ((pn.side * 100 + cw / 2) / cw) else 0
  let infoW := if pn.info > 0 then max 1 (pn.info * 100 / cw) else 0
  let split := split.filter fun _ => pn.right > 0
  let rw := if split.isSome then Layout.splitCellsOf pn.right cw else 0
  let ew := if split.isSome then pn.left * 100 / cw + rw
    else groupRoom i pn.editor * 100 / cw
  let cols := sideW + ew + infoW
  let tabH := if docCount > 1 || split.isSome || p.tabsAlways then 1 else 0
  let edBottom := i.top + pn.editorH
  -- the rows that fit from `y` to the card's bottom edge (its border's point kept)
  let rowsFrom (y : Nat) : Nat := (edBottom - min edBottom (y + 1)) * 100 / ch
  let textTop := i.top + 1 + tabH * VsM.tabH
  let bcH := if p.chrome.breadcrumbs && rowsFrom (textTop + VsM.bcH) ≥ 3 then 1 else 0
  let edRows := rowsFrom (textTop + bcH * VsM.bcH)
  let head := 2 + VsM.paneTitleH
  let panelH := if pn.panel > 0 then 1 + (pn.panel - min pn.panel head) * 100 / ch else 0
  let statusH := if p.statusBar then 1 else 0
  let rows := tabH + bcH + edRows + panelH + findRows + 1 + statusH
  let l := Layout.place cols rows sideW infoW (split.map fun r => (rw, r)) tabH bcH panelH
    findRows (Layout.gutterColsFor lineCount) (Layout.gutterColsFor lineCount2) statusH
  let l := l.belowTop cols cmd ban
  { l with sidePt := pn.side, infoPt := pn.info, splitPt := if split.isSome then pn.right else 0,
           editorPt := pn.editor, editorHPt := pn.editorH, panelPt := pn.panel,
           ribbonPt := p.ribbonPt }

end Ideil.UI.Layout.Points
