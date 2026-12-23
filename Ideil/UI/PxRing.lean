/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.Ring
import Ideil.UI.RingIcons
import Ideil.UI.Codicon
import Ideil.UI.Theme
import Ideil.UI.UiText
import Ideil.UI.State.Record
import Ideil.Core.Color

/-!
# A ring in pixels

The drawing of an open ring (`Ideil.UI.Ring`) over the picture of a CAD view: a track, eight round
buttons with an icon each, and a pill in the middle, the hub, with the name of the marked command.
With none marked, the hub shows the name of the ring in the dim colour. The marked button is filled
with the background of the theme's primary button, and its icon takes the colour that reads best on
it. The colours of the rest are those of the menus.

When the ring is drawn away from the press, a small dot shows the press: a release there cancels.
The dashed circle around the point that strokes count from is the dead zone. The hub covers most of
it.

`draw` depends on nothing but its arguments. Lengths are in points; what is at a fraction of a point
goes to the nearest device pixel.
-/

namespace Ideil.UI

open Ideil.Core Ideil.Term Ideil.UI.Ring

namespace PxRing

/-- What a ring is drawn with. -/
structure Ctx where
  /-- The theme. -/
  theme : Theme
  /-- The widths of the UI font. -/
  metrics : UiMetrics
  /-- The backing scale in percent. -/
  dpi : Nat
  /-- The look. -/
  look : Look
  /-- The time. -/
  now : Nat

/-- `v` hundredths of a point on the nearest device pixel at `dpi` percent. -/
def snap (dpi : Nat) (v : Int) : Int :=
  let d : Int := max 1 dpi
  (2 * v * d + 10000) / 20000 * 10000 / d

/-- The one of `cs` that has the highest contrast on `bg`; the first when a colour is not known. -/
def bestOn (bg : Color) (cs : Array Color) : Color :=
  let ratio (c : Color) : Float := match bg, c with
    | .rgb r g b, .rgb r' g' b' => Color.contrast ⟨r, g, b⟩ ⟨r', g', b'⟩
    | _, _ => 0
  (cs.foldl (init := (cs[0]?.getD .default, (0 : Float))) fun (c, x) c' =>
    if ratio c' > x then (c', ratio c') else (c, x)).1

/-- The colour of the menus' background, text and border, the dim colour, and the fill and the ink
of the marked button. -/
structure Inks where
  /-- The background. -/
  bg : Color
  /-- The text and the icons. -/
  fg : Color
  /-- The border. -/
  border : Color
  /-- The dim text. -/
  dim : Color
  /-- The fill of the marked button. -/
  mark : Color
  /-- The icon on it. -/
  markInk : Color

/-- The colours of a ring in the theme `th`. -/
def inks (th : Theme) : Inks :=
  let bg := th.bgOr .menu (th.bgOr .popup th.tabActiveBg)
  let fg := th.fgOr .menu th.editor.fg
  let mark := th.bgOr .button th.accent.fg
  { bg, fg, border := th.fgOr .menuBorder th.borderLine, dim := th.dim.fg, mark,
    markInk := bestOn mark #[th.fgOr .button fg, th.editor.bg, fg] }

/-- The key of the mask of the dead zone's circle. -/
def deadKey (r dpi : Nat) : String := s!"ring.dead.{r}.{dpi}"

/-- The mask of the dead zone's circle of radius `r` points: a dashed line of 1 point. -/
def deadMask (r dpi : Nat) : MaskSpec :=
  let c := r + 1
  let d := s!"M1 {c}a{r} {r} 0 1 0 {2 * r} 0a{r} {r} 0 1 0 {-(2 * r : Int)} 0Z"
  let data := RingIcons.strokePath ((RingIcons.runs d).flatMap (RingIcons.dashed 2 2)) 1
  let n := RingIcons.side (2 * c) dpi
  { key := deadKey r dpi, data, viewBox := s!"0 0 {2 * c} {2 * c}", aspect := "none", w := n,
    h := n, vx := 0, vy := 0, vw := n.toFloat, vh := n.toFloat, dpi }

/-- The text of the hub: the name of the marked command, cut to the room when it is too long, or the
name of the ring. -/
def hubText (x : Ctx) (o : Open) : String :=
  match o.slot? with
  | some s => x.metrics.ellipsize x.look.labelSize 600 s.name x.look.hubRoom
  | none => x.metrics.ellipsize x.look.labelSize 400 o.title x.look.hubRoom

/-- The draw ops of the ring `o`, from bottom to top; none before it shows. -/
def draw (x : Ctx) (o : Open) : Array ChromeOp := Id.run do
  let some (cx, cy) := o.centre? | return #[]
  let k := x.look
  let c := inks x.theme
  let shown := o.appearPct k x.now
  let alpha (pct : Nat) : Nat := 255 * pct * shown / 10000
  let full := alpha 100
  let op := alpha k.opacityPct
  let (cx, cy) := (cx * 100, cy * 100)
  -- a disc of diameter `d` around `(px, py)`, and the line inside its rim
  let corner (px py : Int) (w h : Nat) : Int × Int :=
    (snap x.dpi (px - (w * 50 : Nat)), snap x.dpi (py - (h * 50 : Nat)))
  let at_ (px py : Int) (w h : Nat) (f : ChromeOp) : ChromeOp :=
    let (l, t) := corner px py w h; .shift l t f
  let disc (px py : Int) (d : Nat) (col : Color) (a : Nat) : ChromeOp :=
    at_ px py d d (.rect 0 0 d d col ((d + 1) / 2) a)
  let circle (px py : Int) (d thick : Nat) (col : Color) (a : Nat) : ChromeOp :=
    at_ px py d d (.stroke 0 0 d d col thick ((d + 1) / 2) a)
  let mut out : Array ChromeOp := #[]
  if k.backdropPct > 0 then
    out := out.push (disc cx cy (2 * (k.outer + 10)) c.bg (alpha k.backdropPct))
  let wide := 2 * k.outer
  let band := k.buttonSize + 2 * trackPad
  if k.track then
    out := out.push (circle cx cy wide band c.bg (op * 85 / 100))
    if k.border > 0 then
      out := out.push (circle cx cy wide 1 c.border op)
      out := out.push (circle cx cy (wide - 2 * band + 2) 1 c.border op)
  -- the dead zone, under the hub
  let zone := 2 * (k.deadZone + 1)
  let (zx, zy) := corner cx cy zone zone
  out := out.push (.bitmap (deadKey k.deadZone x.dpi) zx zy (zone * 100) (zone * 100) c.dim
    (alpha 55))
  for i in List.finRange 8 do
    let some s := o.slots[i] | continue
    -- a place whose command can do nothing is never filled
    let on := o.marked? == some i && s.why?.isNone
    let (dx, dy) := offset k.ringRadius i
    let (bx, by_) := (cx + dx, cy + dy)
    let b := k.buttonSize
    if k.shadowBlur > 0 then
      out := out.push (at_ bx by_ b b
        (.shadow 0 0 b b (.rgb 0 0 0) ((b + 1) / 2) k.shadowBlur (alpha 36)))
    out := out.push (disc bx by_ b (if on then c.mark else c.bg) (if on then full else op))
    if !on && k.border > 0 then out := out.push (circle bx by_ b k.border c.border op)
    if s.now then out := out.push (circle bx by_ b 2 c.mark full)
    let ink := if s.why?.isSome then c.dim else if on then c.markInk else c.fg
    let (ix, iy) := corner bx by_ k.iconSize k.iconSize
    match RingIcons.icon? s.icon with
    | some _ => out := out ++ RingIcons.ops s.icon ix iy k.iconSize x.dpi ink full
    | none =>
      if x.metrics.icons then
        out := out.push (.shift ix iy (.icon (Codicon.cp s.icon) 0 0 k.iconSize ink full))
  -- the press, when the ring is drawn away from it
  if o.centre? != some o.press then
    out := out.push (disc (o.press.1 * 100) (o.press.2 * 100) 4 c.dim (alpha 80))
  let text := hubText x o
  if !text.isEmpty then
    let on := o.slot?.isSome
    let weight := if on then 600 else 400
    let tw := x.metrics.widthPt k.labelSize weight text
    let w := tw + 16
    let h := k.labelSize + 10
    if k.shadowBlur > 0 then
      out := out.push (at_ cx cy w h (.shadow 0 0 w h (.rgb 0 0 0) (h / 2) k.shadowBlur (alpha 36)))
    out := out.push (at_ cx cy w h (.rect 0 0 w h c.bg (h / 2) full))
    if k.border > 0 then
      out := out.push (at_ cx cy w h (.stroke 0 0 w h c.border k.border (h / 2) full))
    let lh := x.metrics.lineBox k.labelSize weight
    out := out.push (at_ cx cy tw lh
      (.text 0 0 text k.labelSize (if on then c.fg else c.dim) weight full))
  return out

/-- The masks that `draw` draws. -/
def masks (x : Ctx) (o : Open) : Array MaskSpec :=
  if o.centre?.isNone then #[] else
  o.slots.toArray.foldl (init := #[deadMask x.look.deadZone x.dpi]) fun ms s =>
    match s with
    | some s => ms ++ RingIcons.masks s.icon x.look.iconSize x.dpi
    | none => ms

end PxRing

/-- How the rings look, with the values of the settings. -/
def State.ringLook (s : State) : Ring.Look := Ring.Look.ofValues s.configSaved.ringLook

namespace PxRing

/-- What the open ring of `s` is drawn with. -/
def ctx (s : State) : Ctx :=
  { theme := s.theme, metrics := s.uiMetrics, dpi := (s.pxGeom.map (·.dpi)).getD 100,
    look := s.ringLook, now := s.nowMs }

/-- The draw ops of the open ring of `s`, over the picture of its CAD view. -/
def ops (s : State) (_l : Layout) : Array ChromeOp :=
  match s.ring with
  | some o => if s.pxGeom.isNone then #[] else draw (ctx s) o
  | none => #[]

/-- The masks of the open ring for the shell (`IdeilGui.Render.fillMasks`): one `FormulaDraw`
without ops, nothing without a ring. -/
def formulaMasks (s : State) (_l : Layout) : Array FormulaDraw :=
  match s.ring with
  | some o =>
    let ms := if s.pxGeom.isNone then #[] else masks (ctx s) o
    if ms.isEmpty then #[] else #[{ x := 0, y := 0, w := 0, h := 0, masks := ms }]
  | none => #[]

end PxRing

end Ideil.UI
