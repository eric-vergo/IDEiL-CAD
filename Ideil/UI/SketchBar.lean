/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.PxRing
import Ideil.UI.RingSets
import Ideil.UI.SketchShape

/-!
# The row of tools over a sketch

A row of icon buttons at the top of the picture of a sketch: the tools, the number and the deletion
of what is selected, and the constraints that fit the selection. The icons and the names are those
of the rings (`Ideil.UI.RingSets.face`). A button of a tool in use is filled, one that can do
nothing now is dim, and the name of the button under the pointer is shown under it.

## Main definitions

* `Ideil.UI.SketchBar.buttons`: the buttons of a view.
* `Ideil.UI.SketchBar.places`: where they are.
* `Ideil.UI.SketchBar.ops`, `Ideil.UI.SketchBar.masks`: the drawing.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.UI.SketchBar

open Ideil.Core Ideil.Term

/-- A button of the row. -/
structure Button where
  /-- The command that a press runs. -/
  command : Command
  /-- True for the tool in use. -/
  on : Bool := false
  /-- False when the command can do nothing now. A press runs it all the same, and the view then
  says what it needs. -/
  able : Bool := true
  /-- True when a gap comes before it. -/
  gap : Bool := false
  deriving Repr, Inhabited

/-- The tools of the row, in their order. -/
def tools : Array Cad.SketchTool :=
  #[.select, .run, .rectangle, .centreRectangle, .draw .circle, .arc3, .draw .arc,
    .draw .segment, .draw .point, .take]

/-- The buttons for the sketch `d` shown in the pane `p`. -/
def buttons (d : Cad.SketchData) (p : Cad.SketchPane) : Array Button :=
  let free := d.locked?.isNone
  let any := !p.picked.isEmpty || p.rule?.isSome
  -- a number to change, or a dimension to make
  let sized := (d.numbered? p).isSome || (p.rule?.isNone && (d.numbersOf p.picked).isEmpty &&
    (d.obvious p.picked).toOption.isSome)
  (tools.map fun t =>
    { command := .cadSketchTool t, on := p.tool == t, able := free || t == .select }) ++
  #[{ command := .cadSketchDimension, able := free && sized, gap := true },
    { command := .cadSketchMark, able := free && p.picked.any fun i =>
        (d.entities[i]?).any fun e => e.kind != .point && e.kind != .line && !e.taken },
    { command := .cadSketchDelete, able := free && any },
    { command := .cadSketchPlane, able := d.plane?.isSome || free, gap := true },
    { command := .cadSketchFinish }] ++
  if !free then #[] else
    (d.fitting p.picked).mapIdx fun i k => { command := .cadConstrain k, gap := i == 0 }

/-- The side of a button, in window points. -/
def size : Nat := 26

/-- The room between two buttons. -/
def space : Nat := 2

/-- The room at a gap. -/
def gapWidth : Nat := 11

/-- The side of an icon. -/
def iconSize : Nat := 16

/-- The buttons with their corners, in the picture's rectangle `r`: from `Cad.barTop` under its top
edge, and in lines under one another where the picture is narrow. A button that has no room under
the others is left out. -/
def places (r : PxRect) (bs : Array Button) : Array (Nat × Nat × Button) := Id.run do
  let mut x := r.x + 8
  let mut y := r.y + Cad.barTop
  let mut out := #[]
  for b in bs do
    if b.gap && x > r.x + 8 then x := x + gapWidth
    if x + size + 8 > r.x + r.w then (x, y) := (r.x + 8, y + size + space)
    if x + size + 8 > r.x + r.w || y + size > r.y + r.h then break
    out := out.push (x, y, b)
    x := x + size + space
  return out

/-- The place in the row of the button at the window point `(px, py)`. -/
def under? (r : PxRect) (bs : Array Button) (px py : Float) : Option Nat :=
  (places r bs).findIdx? fun (x, y, _) => px ≥ x.toFloat && px < (x + size).toFloat &&
    py ≥ y.toFloat && py < (y + size).toFloat

/-- The row in the picture's rectangle `r`, drawn with the theme and the measures of `s`. -/
def ops (s : State) (r : PxRect) (d : Cad.SketchData) (p : Cad.SketchPane) : Array ChromeOp :=
    Id.run do
  let ps := places r (buttons d p)
  let some (_, last, _) := ps.back? | return #[]
  let far := ps.foldl (fun m (x, _, _) => max m x) 0
  let c := PxRing.inks s.theme
  let x := PxRing.ctx s
  let y := r.y + Cad.barTop
  let w := far + size - (r.x + 8)
  let h := last + size - y
  let mut out : Array ChromeOp :=
    #[.rect (r.x + 5) (y - 3) (w + 6) (h + 6) c.bg 6 235,
      .stroke (r.x + 5) (y - 3) (w + 6) (h + 6) c.border 1 6 255]
  for ((bx, y, b), i) in ps.zipIdx do
    if b.on then out := out.push (.rect bx y size size c.mark 4 255)
    else if p.barAt == some i then out := out.push (.rect bx y size size c.fg 4 40)
    let ink := if b.on then c.markInk else c.fg
    let alpha := if b.able then 255 else 90
    let (icon, _) := RingSets.face b.command
    let off := (size - iconSize) / 2
    match RingIcons.icon? icon with
    | some _ =>
      out := out ++ RingIcons.ops icon ((bx + off) * 100 : Nat) ((y + off) * 100 : Nat) iconSize
        x.dpi ink alpha
    | none =>
      if x.metrics.icons then
        out := out.push (.icon (Codicon.cp icon) (bx + off) (y + off) iconSize ink alpha)
  -- the name of the button under the pointer
  if let some (bx, y, b) := p.barAt.bind (ps[·]?) then
    let (_, name) := RingSets.face b.command
    let tw := x.metrics.widthPt 12 600 name
    let bx := min bx (r.x + r.w - min r.w (tw + 20))
    let y := y + size + 6
    out := (out.push (.rect bx y (tw + 14) 22 c.bg 5 255)).push
      (.stroke bx y (tw + 14) 22 c.border 1 5 255)
    out := out.push (.text (bx + 7) (y + 3) name 12 c.fg 600 255)
  return out

/-- The masks of the icons that `ops` draws. -/
def masks (s : State) (r : PxRect) (d : Cad.SketchData) (p : Cad.SketchPane) : Array MaskSpec :=
  (places r (buttons d p)).flatMap fun (_, _, b) =>
    RingIcons.masks (RingSets.face b.command).1 iconSize (PxRing.ctx s).dpi

end Ideil.UI.SketchBar
