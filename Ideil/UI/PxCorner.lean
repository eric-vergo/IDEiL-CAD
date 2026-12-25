/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.PxRibbon
import Ideil.UI.SketchShape
import Ideil.UI.View

/-!
# The corners of the picture of the CAD layout

At the lower left the sign of the axes: the directions of `x`, `y` and `z` in the scene as the
camera sees them, each in its colour. At the lower right a small bar of buttons for the camera: the
view from a corner, from the front and from the top, a step of a turn to each side, and a step of
the zoom out and in. While a sketch is shown, its plane faces the viewer, and only the zoom is
there.

While a scene is being made, a sign above the bar says how many bodies are drawn, with a Stop button
(`Ideil.UI.Cad.Pane.drawingText?`).

A button runs its command, as the ribbon does. A picture without room for a sign or the bar goes
without it.

## Main definitions

* `Ideil.UI.PxCorner.axes`: the ends of the three axes.
* `Ideil.UI.PxCorner.buttons`: the buttons with their boxes.
* `Ideil.UI.PxCorner.stopSign`: the sign of a drawing under way.
* `Ideil.UI.PxCorner.ops`: the painter.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.UI.PxCorner

open Ideil.Term

/-- The length of an axis that lies in the plane of the screen, in points. -/
def axisLength : Float := 28

/-- The size of the text of the buttons and of the axes' names, in points. -/
def textSize : Nat := 11

/-- The height of the bar, in points. -/
def barHeight : Nat := 26

/-- The least width and height of a picture with a sign or a bar, in points. -/
def leastRoom : Nat × Nat := (320, 200)

/-- The rectangle of the picture of the active tab, when it is one of the CAD layout that shows
something and has room. -/
def room? (s : State) (l : Layout) : Option PxRect := do
  let p := s.cur.cad
  if !s.cur.kind.isCad || !p.inLayout || !RunCad.drawsPixels s l || p.restricted.isSome then none
  if p.viewBox?.isNone then none
  let r ← RunCad.picturePt? l p
  if r.w < leastRoom.1 || r.h < leastRoom.2 then none
  return r

/-- The ends of the axes of the scene from their common start, in points on the screen, with their
names and colours. -/
def axes (c : Cad.Camera) : Array (String × Color × Float × Float) :=
  let c := { c with target := ⟨0, 0, 0⟩, half := 1 }
  let to (v : Cad.Vec3) : Float × Float :=
    let (u, w) := c.project v
    (u * axisLength, -w * axisLength)
  #[("x", .rgb 0xCD 0x31 0x31, to ⟨1, 0, 0⟩), ("y", .rgb 0x0D 0xA3 0x6B, to ⟨0, 1, 0⟩),
    ("z", .rgb 0x3B 0x8E 0xEA, to ⟨0, 0, 1⟩)]

/-- The sign of the axes in the picture `r`. -/
private def sign (s : State) (r : PxRect) : Array ChromeOp := Id.run do
  let (x, y) := (Float.ofNat (r.x + 46), Float.ofNat (r.y + r.h - 88))
  let whole (v : Float) : Nat := (Cad.roundInt v).toNat
  let half := s.uiMetrics.lineBox textSize / 2
  let mut out := #[]
  for (name, color, dx, dy) in axes s.cur.cad.camera do
    let hundredths (v : Float) : Int := Cad.roundInt (v * 100)
    out := out.push (.seg (hundredths x) (hundredths y) (hundredths (x + dx)) (hundredths (y + dy))
      color 200)
    out := out.push (.text (whole (x + dx * 1.35 - 3)) (whole (y + dy * 1.35) - half) name textSize
      color)
  return out

/-- The commands of the bar with the words on their buttons. -/
def entries (sketch : Bool) : Array (Command × String) :=
  (if sketch then #[] else
    #[(.cadIso, "Corner"), (.cadFront, "Front"), (.cadTop, "Top"), (.cadTurnLeft, "◂"),
      (.cadTurnRight, "▸")]) ++ #[(.cadZoomOut, "−"), (.cadZoomIn, "+")]

/-- The word on the button that ends a drawing. -/
def stopText : String := "Stop"

/-- The bar and its buttons in the picture of the active tab of `s`. -/
private def group (s : State) (l : Layout) : Option (PxRect × Array (Command × String × PxRect)) :=
  do
  let r ← room? s l
  let es := entries s.cur.cad.picksSketch
  let ws := es.map fun (_, t) => max 22 (s.uiMetrics.widthPt textSize 400 t + 14)
  let w := ws.foldl (· + ·) 4
  let x := r.x + r.w - 10 - w
  let y := r.y + r.h - 10 - barHeight
  let mut at_ := x + 2
  let mut out := #[]
  for ((c, t), w) in es.zip ws do
    out := out.push (c, t, (⟨at_, y + 2, w, barHeight - 4⟩ : PxRect))
    at_ := at_ + w
  return (⟨x, y, w, barHeight⟩, out)

/-- The sign of the drawing under way in the active tab of `s`: its box, its words and the box of
its Stop button. It is there before the first picture too, and not under the preview of an
operation, whose form says how far it is. -/
def stopSign (s : State) (l : Layout) : Option (PxRect × String × PxRect) := do
  let p := s.cur.cad
  if !s.cur.kind.isCad || !p.inLayout || !RunCad.drawsPixels s l || p.restricted.isSome then none
  if s.trial?.any (·.shown?.isSome) then none
  let t ← p.drawingText?
  let r ← RunCad.picturePt? l p
  if r.w < leastRoom.1 || r.h < leastRoom.2 then none
  let b := s.uiMetrics.widthPt textSize 400 stopText + 14
  let w := s.uiMetrics.widthPt textSize 400 t + 14 + b
  let x := r.x + r.w - 10 - w
  let y := r.y + r.h - 16 - 2 * barHeight
  return (⟨x, y, w, barHeight⟩, t, ⟨x + w - b - 2, y + 2, b, barHeight - 4⟩)

/-- The buttons on the screen with their boxes, in whichever editor group the picture is. -/
def buttons (s : State) (l : Layout := layout s) : Array (Command × String × PxRect) :=
  let of (s : State) (l : Layout) := ((group s l).map (·.2)).getD #[] ++
    match stopSign s l with
    | some (_, _, b) => #[(.cadStop, stopText, b)]
    | none => #[]
  of s l ++ if l.splitBorder.isEmpty then #[] else
    let t := s.inactiveLook
    of t (layout t)

/-- The painter for the sign of a drawing under way. -/
private def stopOps (s : State) (l : Layout) : Array ChromeOp := Id.run do
  let some (box, t, b) := stopSign s l | return #[]
  let th := s.theme
  let fg := th.fgOr .hover th.editor.fg
  let y := box.y + (box.h - min box.h (s.uiMetrics.lineBox textSize)) / 2
  let mut out := #[ChromeOp.rect box.x box.y box.w box.h
      (ThemePalette.solidBg th (th.bgOr .hover th.editor.bg)) 7,
    .stroke box.x box.y box.w box.h (th.fgOr .hoverBorder th.dim.fg) 1 7,
    .text (box.x + 8) y t textSize fg]
  let over := s.overlay.isNone && s.hoverPt.any fun (x, y) => b.contains x y
  out := out.push (.rect b.x b.y b.w b.h th.editor.fg 5 (if over then 60 else 28))
  return out.push (.text (b.x + 7) y stopText textSize fg)

/-- The painter for the picture of the active tab of `s`. -/
def ops (s : State) (l : Layout) : Array ChromeOp := stopOps s l ++ Id.run do
  let some r := room? s l | return #[]
  let some (bar, bs) := group s l | return #[]
  let th := s.theme
  let mut out := #[ChromeOp.clip r.x r.y r.w r.h] ++ sign s r
  out := out.push (.rect bar.x bar.y bar.w bar.h (ThemePalette.solidBg th
    (th.bgOr .hover th.editor.bg)) 7)
  out := out.push (.stroke bar.x bar.y bar.w bar.h (th.fgOr .hoverBorder th.dim.fg) 1 7)
  for (_, t, b) in bs do
    if s.overlay.isNone && s.hoverPt.any fun (x, y) => b.contains x y then
      out := out.push (.rect b.x b.y b.w b.h th.editor.fg 5 28)
    let w := s.uiMetrics.widthPt textSize 400 t
    out := out.push (.text (b.x + (b.w - min b.w w) / 2)
      (b.y + (b.h - min b.h (s.uiMetrics.lineBox textSize)) / 2) t textSize
      (th.fgOr .hover th.editor.fg))
  return out.push .unclip

/-- The command of a left press at the window point `(x, y)`. There is none while a dialog or a
menu is open: the press is for that. -/
def actionAt? (s : State) (l : Layout) (x y : Nat) : Option Command := do
  if s.overlay.isSome || s.mode != .normal then none
  ((buttons s l).find? (·.2.2.contains x y)).map (·.1)

/-- The named targets: `corner.<key>`. -/
def targets (s : State) (l : Layout := layout s) : Array (String × PxRect) :=
  (buttons s l).map fun (c, _, r) => (s!"corner.{c.key}", r)

/-- The tooltip of the target `n`: the title of its command. -/
def tip? (n : String) : Option String :=
  ((entries false).push (.cadStop, stopText)).find? (fun (c, _) => n == s!"corner.{c.key}") |>.map
    (·.1.title)

end Ideil.UI.PxCorner
