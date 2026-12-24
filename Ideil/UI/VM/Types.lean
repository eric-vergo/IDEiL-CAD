/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.Layout.Rect
import Ideil.UI.Commands

/-!
# View-model types

The shared vocabulary of the view models (`docs/design/view-models.md`). The view model of a surface
carries its content and its *semantic* targets, but never geometry. A semantic target is what an
item is: a find button, the close button of a tab, a title bar control.

Each painter keeps its own geometry: the cell painter in cells, the pixel painter in the points of
VS Code. With what it draws, a painter returns the rectangles of its targets (`Hits`, `CellHits`).

The GUI shell asks one hit map for each frame (`Ideil/UI/VM/Hit.lean`). The map has these parts:

* its layers, one for each surface in a fixed priority. A layer answers a window point with a
  `PointHit` (the grid cell that the point stands for, or no cell).
* its action layers. An action layer answers a left press with an `Action`.

The name of a target (`Named.name`) is its `@name` in the scripted GUI and its line in the targets
file (`PxTargets.lines`). Names never change when a surface moves onto its view model.
-/

namespace Ideil.UI.VM

/-- The surfaces that take pointer events in the GUI, topmost first: the order in which the hit map
asks them (`Hit.Map.of`). `canvas` is the grid itself (the tiles, else the bands of the editor
column). -/
inductive Surface
  /-- The status bar. -/
  | status
  /-- The dialog and the message toasts. -/
  | dialog
  /-- The key reference page. -/
  | help
  /-- The title bar (the command bar row). -/
  | title
  /-- The ribbon of the CAD layout. -/
  | ribbon
  /-- The context menu and its submenus. -/
  | menu
  /-- The quick pick. -/
  | pick
  /-- The find and replace widget. -/
  | find
  /-- The form of an operation. -/
  | form
  /-- The hover and the suggest widget. -/
  | hover
  /-- The overlay scrollbars and the side bar's sash. -/
  | scroll
  /-- The editor tab strips. -/
  | tabs
  /-- The activity bar and the side bar. -/
  | side
  /-- The breadcrumbs bars. -/
  | crumbs
  /-- The Welcome tab. -/
  | welcome
  /-- The Library tab. -/
  | library
  /-- The slot list of the theme editor and its buttons. A point on the color picker falls through
  to the cell grid. -/
  | themeEditor
  /-- The infoview's header strip. -/
  | infoStrip
  /-- The infoview's body rows. -/
  | infoBody
  /-- The panel's list tabs (Search, References, Sorries, Audit). -/
  | panelList
  /-- The image tab's controls. -/
  | image
  /-- The panel's header and the Problems list. -/
  | panel
  /-- The grid itself: the tiles, else the bands of the editor column. -/
  | canvas
deriving Repr, BEq, Inhabited

/-- What a pointer at a window point stands for in the reducer's grid. -/
inductive PointHit
  /-- The grid cell (`col`, `row`): the reducer's cell rules handle the event there. -/
  | cell (col row : Nat)
  /-- On a surface, but no cell stands for the point: the event lands outside the grid, where the
  reducer ignores it. -/
  | offGrid
deriving Repr, BEq, Inhabited

namespace PointHit

/-- The hit as the grid cell of a mouse event: `offGrid` is the cell immediately outside a
`cols × rows` grid. -/
def toCell (cols rows : Nat) : PointHit → Nat × Nat
  | .cell c r => (c, r)
  | .offGrid => (cols, rows)

/-- A cell of a `cols × rows` grid as a hit. `(cols, rows)`, immediately outside the grid, is
`offGrid`.
-/
def ofCell (cols rows : Nat) (c : Nat × Nat) : PointHit :=
  if c == (cols, rows) then .offGrid else .cell c.1 c.2

end PointHit

/-- One layer's answer for a point. -/
inductive Answer
  /-- Not this surface's point: the next layer answers. -/
  | pass
  /-- The point of this surface, with nothing that it stands for (a press in the gap between the
  cards when a menu is open). -/
  | gap
  /-- This surface's point, and what it stands for. -/
  | hit (h : PointHit)
deriving Repr, BEq, Inhabited

/-- What a left press at a point does when it is a pixel action and not a cell:

* a command;
* a right press on a cell (the `…` of the tab strip: the menu of the active tab);
* a press at a different point (Source Control: the branch of the status bar);
* a press on a cell (the gear: the `≡` button). -/
inductive Action
  /-- Runs the command `c`. -/
  | cmd (c : Command)
  /-- A right press on the cell (`col`, `row`). -/
  | rightCell (col row : Nat)
  /-- A left press at the window point (`x`, `y`). -/
  | pressPt (x y : Nat)
  /-- A left press on the cell (`col`, `row`). -/
  | pressCell (col row : Nat)
deriving Repr, BEq, Inhabited

/-- A pixel painter's hit rectangles, keyed by semantic target (later entries are on top). -/
abbrev Hits (τ : Type) := Array (τ × PxRect)

/-- A cell painter's hit rectangles, keyed by semantic target (later entries are on top). -/
abbrev CellHits (τ : Type) := Array (τ × Rect)

/-- The topmost target whose rectangle holds window point (x, y). -/
def Hits.at? {τ : Type} (hs : Hits τ) (x y : Nat) : Option τ :=
  (hs.findRev? (·.2.contains x y)).map (·.1)

/-- The rectangle of target `t` (its first entry). -/
def Hits.get? {τ : Type} [BEq τ] (hs : Hits τ) (t : τ) : Option PxRect :=
  (hs.find? (·.1 == t)).map (·.2)

/-- The topmost target under the pointer `pt` (a painter's hover: `hits.hover? s.hoverPt`). -/
def Hits.hover? {τ : Type} (hs : Hits τ) (pt : Option (Nat × Nat)) : Option τ :=
  pt.bind fun (x, y) => hs.at? x y

/-- The topmost target whose cells hold (`col`, `row`). -/
def CellHits.at? {τ : Type} (hs : CellHits τ) (col row : Nat) : Option τ :=
  (hs.findRev? (·.2.contains col row)).map (·.1)

/-- The cells of target `t` (its first entry). -/
def CellHits.get? {τ : Type} [BEq τ] (hs : CellHits τ) (t : τ) : Option Rect :=
  (hs.find? (·.1 == t)).map (·.2)

/-- Cell hits as the targets of a wider type (a surface's targets inside the cell map's sum). -/
def CellHits.lift {τ σ : Type} (f : τ → σ) (hs : CellHits τ) : CellHits σ :=
  hs.map fun (t, r) => (f t, r)

/-- A semantic target's name: its scripted-GUI `@name` and its targets-file line. -/
class Named (τ : Type) where
  /-- The target's name. -/
  name : τ → String

/-- Named hit rectangles as the targets list (`PxTargets.targets`). -/
def Hits.named {τ : Type} [Named τ] (hs : Hits τ) : Array (String × PxRect) :=
  hs.map fun (t, r) => (Named.name t, r)

/-- The part of one surface in the hit map of the GUI. It gives the answer of the surface for window
point (x, y). `strict` means a press, which can land in a gap. -/
structure Layer where
  /-- The surface the layer belongs to. -/
  surface : Surface
  /-- The answer for window point (`x`, `y`). `strict` is set for a press. -/
  answer : (x y : Nat) → (strict : Bool) → Answer

namespace Layer

/-- A layer from the hit rectangles of a painter. The topmost rectangle (the last in order) that
holds the point gives the hit of its target. At other points in `region`, the answer is `inside`. By
default, the point stands for no cell there. Outside `region`, the next layer answers. -/
def ofHits {τ : Type} (surface : Surface) (region : PxRect) (hits : Hits τ) (hitOf : τ → PointHit)
    (inside : Answer := .hit .offGrid) : Layer where
  surface
  answer x y _ :=
    if !region.contains x y then .pass else
    match hits.at? x y with
    | some t => .hit (hitOf t)
    | none => inside

/-- A modal layer from the hit rectangles of a painter. It answers each point. The topmost rectangle
that holds the point gives the hit of its target. Each other point gets `outside`. By default this
is no cell, and a press there lands outside the grid. -/
def modal {τ : Type} (surface : Surface) (hits : Hits τ) (hitOf : τ → PointHit)
    (outside : Answer := .hit .offGrid) : Layer where
  surface
  answer x y _ :=
    match hits.at? x y with
    | some t => .hit (hitOf t)
    | none => outside

/-- A layer from the point-to-cell function of a surface. The function gives `none` for a point that
is not on this surface, and the cell `(cols, rows)` for no cell. -/
def ofCellAt (surface : Surface) (cols rows : Nat) (f : Nat → Nat → Option (Nat × Nat)) :
    Layer where
  surface
  answer x y _ := match f x y with
    | some c => .hit (PointHit.ofCell cols rows c)
    | none => .pass

end Layer

/-- One surface's part of the press actions: the action of a left press at window point (x, y). -/
structure ActionLayer where
  /-- The surface the layer belongs to. -/
  surface : Surface
  /-- The action of a left press at window point (`x`, `y`). It is `none` when there is no action.
  -/
  action? : (x y : Nat) → Option Action

end Ideil.UI.VM
