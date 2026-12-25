/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.PxTargets
import Ideil.UI.VM.Types

/-!
# The GUI's hit map

One path for hit tests in the pixel GUI (`docs/design/view-models.md`, "Hit testing"). The shell
builds one `Map` for each frame state (`Map.of`). The map has these parts:

* the layout, computed one time;
* the layer of each surface, in a fixed priority;
* the press actions;
* the named targets.

The layers are in this priority, topmost first:

1. the status area;
2. the modal dialog and the key reference;
3. the title bar;
4. an open menu or quick pick;
5. the find widget;
6. the popups;
7. the sliders;
8. the tab strips;
9. the side bar;
10. the breadcrumbs;
11. the pages;
12. the infoview;
13. the panel;
14. the canvas.

Each pointer question of the frame is a lookup in the map:

- `pointAt?`: what a pointer at a window point stands for (`none`: a gap between the cards);
- `cellAt?`: the same, as the grid cell of a mouse event (no cell: the cell immediately outside the
  grid);
- `actionAt?`: the pixel action of a left press. Examples are the chevron of the find widget, the
  group actions of the tab strips, and the overflow button of the panel. Others are the activity bar
  and the title actions of the side bar;
- `frac`: where a point is in its text cell;
- `targets`, `find?`, `lines`: the named targets (`PxTargets`).

A surface on its view model adds a layer made from the hit rectangles of its painter
(`VM.Layer.ofHits`, `VM.Layer.modal`). The title bar, the find widget and the key reference do this.
The other surfaces answer through their own point-to-cell functions (`VM.Layer.ofCellAt`), and they
get the layout of the frame. -/

namespace Ideil.UI.VM.Hit

open Ideil.Term

/-- The hit map of one frame (see the module docstring). -/
structure Map where
  /-- The state the map is of. -/
  s : State
  /-- Its layout, computed one time. -/
  l : Layout
  /-- The pointer layers, topmost first. -/
  layers : Array Layer
  /-- The press actions, topmost first. -/
  actions : Array ActionLayer
  /-- The named targets (`PxTargets.targets`), computed on first use. -/
  targets : Thunk (Array (String × PxRect))

/-- The layers of a pixel layout `p` of state `s` (layout `l`, tab strips `strips`, the find widget
`find`). -/
def layersOf (s : State) (l : Layout) (p : PxLayout) (strips : Thunk (Array PxTabs.Strip))
    (find : Option (Find.FindVM × Hits Find.Target)) : Array Layer := Id.run do
  let cells (sf : Surface) (f : Nat → Nat → Option (Nat × Nat)) : Layer :=
    Layer.ofCellAt sf s.cols s.rows f
  let ts := PxFrame.tiles s (l := l)
  let inCard (x y : Nat) : Bool := [p.title, p.sidebar, p.editor, p.panel].any (·.contains x y)
  -- strict: a gap between the cards (and the activity bar) is no cell; inside a card the tiles,
  -- else the bands (the chrome rows drawn in pixels stand for their cells)
  let plain (x y : Nat) (strict : Bool) : Option (Nat × Nat) :=
    if strict && !inCard x y then none else p.cellAt? ts x y false
  let answerOf : Option (Nat × Nat) → Answer
    | some c => .hit (PointHit.ofCell s.cols s.rows c)
    | none => .gap
  -- the geometry the layers share, computed on first use
  let sliders := Thunk.mk fun _ => PxScroll.sliders s l
  let sideRows := Thunk.mk fun _ => PxSide.headerFlags s l
  let bars := Thunk.mk fun _ => PxCrumbs.bars s l
  let infoRows := Thunk.mk fun _ => PxInfoBody.rows? s l
  let dialog := PxDialog.geo? s l
  let help := PxHelp.frame? s l
  let menu := PxMenu.boxes s l
  let pick := PxPick.geo? s l
  let hover := Thunk.mk fun _ => (PxHover.suggestGeo? s l, PxHover.hoverGeo? s l)
  let welcome := Thunk.mk fun _ => PxWelcome.area? s l
  let themeEd := Thunk.mk fun _ => PxThemeEd.geo? s l
  let infoStrip := Thunk.mk fun _ => PxInfo.geo? s l
  let image := Thunk.mk fun _ => PxImage.controls s l
  let mut out : Array Layer := #[]
  -- the status area is the status row
  let statusCell (x y : Nat) : Answer :=
    if p.status.contains x y && !l.status.isEmpty then
      .hit (.cell (min (l.status.w - min l.status.w 1) (x * 100 / max p.geom.cellW 1)) l.status.y)
    else .pass
  out := out.push { surface := .status, answer := fun x y _ => statusCell x y }
  -- a dialog is modal
  out := out.push (cells .dialog fun x y => PxDialog.cellAt? s x y l dialog)
  -- the key reference is modal
  if let some (vm, hs) := help then out := out.push (PxHelp.layer vm s hs)
  if let some t := PxTitle.layer s l then out := out.push t
  if let some t := PxTrust.layer s l then out := out.push t
  if let some t := PxRibbon.layer l then out := out.push t
  -- an open menu, then an open quick pick, take every point (outside their boxes the cell under the
  -- point unless their own cells are there)
  if !menu.isEmpty then
    out := out.push
      { surface := .menu,
        answer := fun x y strict => answerOf (PxMenu.cellAt? s x y (plain x y strict) l menu) }
  if pick.isSome then
    out := out.push
      { surface := .pick,
        answer := fun x y strict => answerOf (PxPick.cellAt? s x y (plain x y strict) l pick) }
  if let some ly := find.bind fun (vm, hs) => PxFind.layer vm l hs then out := out.push ly
  if let some ly := PxForm.layer? s l then out := out.push ly
  -- the hover and the suggest widget (over the editor's cells)
  out := out.push
    (cells .hover fun x y => PxHover.cellAt? s x y (p.cellAt? ts x y false) l hover.get.1
      hover.get.2)
  -- a slider, the side bar's sash
  out := out.push (cells .scroll fun x y => PxScroll.cellAt? s x y l sliders.get)
  -- a tab's close button
  out := out.push (cells .tabs fun x y => PxTabs.cellAt? s x y l strips.get)
  -- the side bar's 22 point rows
  out := out.push (cells .side fun x y => PxSide.cellAt? s x y l sideRows.get)
  out := out.push (cells .crumbs fun x y => PxCrumbs.cellAt? s x y l bars.get)
  out := out.push (cells .welcome fun x y => PxWelcome.cellAt? s x y l welcome.get)
  out := out.push (cells .library fun x y => PxLibrary.cellAt? s x y l)
  out := out.push (cells .themeEditor fun x y => PxThemeEd.cellAt? s x y l themeEd.get)
  out := out.push (cells .infoStrip fun x y => PxInfo.cellAt? s x y l infoStrip.get)
  -- the restart button
  out := out.push (cells .infoBody fun x y => PxInfoBody.cellAt? s x y l infoRows.get)
  -- the list tabs' rows
  out := out.push (cells .panelList fun x y => PxPanelList.cellAt? s x y l)
  -- the image tab's controls
  out := out.push (cells .image fun x y => PxImage.cellAt? s x y l image.get)
  -- the panel header and its sash
  out := out.push (cells .panel fun x y => PxPanel.cellAt? s x y l)
  out := out.push { surface := .canvas, answer := fun x y strict => answerOf (plain x y strict) }
  return out

/-- The press actions of state `s` (layout `l`, tab strips `strips`, the find widget `find`).
`gitPt` is where the press of Source Control goes. -/
def actionsOf (s : State) (l : Layout) (strips : Thunk (Array PxTabs.Strip))
    (find : Option (Find.FindVM × Hits Find.Target)) (gitPt : Unit → Option (Nat × Nat)) : Array
      ActionLayer :=
  #[{ surface := .find, action? := fun x y =>  -- the chevron: Replace
        find.bind fun (vm, hs) => PxFind.toggleAction? vm hs x y },
    { surface := .tabs, action? := fun x y =>
        (PxTabs.actionAt? s x y l strips.get).map
          fun | .inl c => .cmd c | .inr (c, r) => .rightCell c r },
    { surface := .panel, action? := fun x y =>  -- the panel header's overflow button
        l.px.bind fun p => (PxPanel.more? s p l).bind fun (b, _) =>
          if b.contains x y then some (.cmd .panelTabsMore) else none },
    { surface := .ribbon, action? := fun x y => (PxRibbon.actionAt? s l x y).map .cmd },
    { surface := .canvas, action? := fun x y =>  -- the first solids of an empty part
        (PxBegin.actionAt? s l x y).map .cmd },
    { surface := .canvas, action? := fun x y =>  -- the camera's buttons in the picture's corner
        (PxCorner.actionAt? s l x y).map .cmd },
    { surface := .side, action? := fun x y =>
        (PxSide.actionAt? s x y (gitPt ()) l).map fun
          | .cmd c => .cmd c | .pressPt a b => .pressPt a b | .pressCell c r => .pressCell c r }]

/-- The hit map of state `s`. -/
def Map.of (s : State) : Map :=
  let l := layout s
  let targets := Thunk.mk fun _ => PxTargets.targets s l
  let gitPt := fun _ => (PxTargets.findIn? targets.get "status:gitRefresh").map (·.centre)
  let strips := Thunk.mk fun _ => PxTabs.strips s l
  let find := PxFind.frame? s l
  match l.px with
  | some p =>
    { s, l, layers := layersOf s l p strips find, actions := actionsOf s l strips find gitPt,
      targets }
  | none => { s, l, layers := #[], actions := #[], targets }

namespace Map

/-- What a pointer at window point (x, y) stands for. `strict` means a press. The value is `none`
for a gap between the cards, or when there is no pixel geometry. -/
def pointAt? (h : Map) (x y : Nat) (strict : Bool := false) : Option PointHit := Id.run do
  for ly in h.layers do
    match ly.answer x y strict with
    | .pass => continue
    | .gap => return none
    | .hit ph => return some ph
  return none

/-- The surface whose layer answers a pointer at (x, y) (`strict`: a press). The value is `none`
when no layer answers. -/
def surfaceAt? (h : Map) (x y : Nat) (strict : Bool := false) : Option Surface := Id.run do
  for ly in h.layers do
    match ly.answer x y strict with
    | .pass => continue
    | _ => return some ly.surface
  return none

/-- The number of rows after the cell of `cellAt?` that a pointer at (x, y) stands for (0: none).
This applies to a list scrolled by part of a row. Such a list shows a part of the next row under its
last whole row (`Mouse.nextRow`). For a pointer on that part, `cellAt?` gives the cell of the last
whole row. Only the surface that answers the point is asked. -/
def nextRow (h : Map) (x y : Nat) (strict : Bool := false) : Nat :=
  match h.surfaceAt? x y strict with
  | some .pick => if PxPick.nextRow? h.s x y h.l then 1 else 0
  | some .side => PxSide.nextRow? h.s x y h.l
  | some .hover => PxHover.suggestNextRow h.s x y h.l
  | some .canvas =>
    -- the scratchpad's rows moved up by part of a row are drawn over its tile at rest
    PxPanel.scratchNextRow h.s x y h.l +
      (h.l.px.map fun p => p.nextRowAt (PxFrame.tiles h.s (l := h.l)) x y).getD 0
  | _ => 0

/-- The grid cell that a pointer at (x, y) stands for (`strict`: a press). If there is no cell, the
value is `none` in a gap. On a surface, it is the cell immediately outside the grid, and the reducer
ignores the event. -/
def cellAt? (h : Map) (x y : Nat) (strict : Bool := false) : Option (Nat × Nat) :=
  (h.pointAt? x y strict).map (·.toCell h.s.cols h.s.rows)

/-- The pixel action of a left press at (x, y), if the point is one. -/
def actionAt? (h : Map) (x y : Nat) : Option Action :=
  h.actions.findSome? (·.action? x y)

/-- Where point `x` is in text cell (`c`, `r`), in hundredths of the width of the cell (1..99). It
is 0 outside the editor text, where the cell rules stay. -/
def frac (h : Map) (x c r : Nat) : Nat := Id.run do
  let l := h.l
  let some p := l.px | return 0
  if !(l.text.contains c r || l.text2.contains c r) then return 0
  let some t := PxLayout.tileOf? (PxFrame.tiles h.s (l := l)) c r | return 0
  let cw := max p.geom.cellW 1
  let x0 := t.x * 100 + (c - min c t.src.x) * cw
  if x * 100 < x0 then return 0
  return max 1 (min 99 ((x * 100 - x0) * 100 / cw))

/-- The rectangle of named target `name` (the last one of that name). -/
def find? (h : Map) (name : String) : Option PxRect := PxTargets.findIn? h.targets.get name

/-- The targets file's lines (`PxTargets.lines`). -/
def lines (h : Map) : Array String := PxTargets.lines h.s h.l h.targets.get

/-- The tiles of the frame. -/
def tiles (h : Map) : Array PxTile := PxFrame.tiles h.s (l := h.l)

end Map

end Ideil.UI.VM.Hit
