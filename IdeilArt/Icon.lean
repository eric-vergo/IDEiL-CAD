/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import IdeilArt.Brand
import PILean.Raster.Blur

/-!
# The app icon and the Welcome mark

IDEiL's mark is a solid turnstile in oblique parallel projection. The front has the gold
gradient. The top and side faces use lighter and darker gold. The body sits on an 824-pixel
rounded tile with a soft shadow on a 1024-pixel canvas.

Each size is drawn directly. At 64 pixels and below, the depth and the leading edges of the
bars fall on whole pixels. At 32 and below, all edges fall on whole pixels and the sloping
faces use steps.

The macOS icon is the ten sizes of `iconset` packed by `iconutil`; the Welcome page's mark is the
icon at `logoSize` pixels (64 points at 4×), the manual's logo the same file.
-/

namespace IdeilArt.Icon

open PILean PILean.Raster

/-- The canvas the geometry is given on, in pixels. -/
def canvas : Float := 1024

/-- The rounded square's side. -/
def tile : Float := 824

/-- Its corner radius. -/
def radius : Float := 185

/-- Its inset from the canvas's edges. -/
def pad : Float := (canvas - tile) / 2

/-- The shadow: the tile's shape moved this far down, black at alpha 90, blurred by a Gaussian of
this standard deviation (all on the 1024 canvas). -/
def shadowDrop : Float := 14

/-- The shadow's standard deviation on the 1024 canvas. -/
def shadowSigma : Float := 18

/-- The dimensions and tones of the solid turnstile. Lengths are in pixels on the full canvas. -/
structure SolidMark where
  /-- The side of the square that contains the front. -/
  extent : Float := 470
  /-- The thickness of each bar. -/
  stroke : Float := 96
  /-- The shift to the right as a fraction of the distance from the centroid to the box center. -/
  shift : Float := 0.28
  /-- The upward shift. -/
  lift : Float := 0
  /-- The length of a receding edge. -/
  depth : Float := 92
  /-- The angle of a receding edge above the horizontal to the right, in degrees. -/
  angle : Float := 40
  /-- The fraction of white mixed into the light gold stop for the top faces. -/
  topTone : Float := 0.45
  /-- The fraction of black mixed into the deep gold stop for the side faces. -/
  sideTone : Float := 0.38

/-- The mark for the app, the Welcome page and the manual. -/
def solidMark : SolidMark := {}

/-- The horizontal and upward components of the depth on the full canvas. -/
def SolidMark.offset (t : SolidMark) : Float × Float :=
  let a := t.angle * 3.141592653589793 / 180
  (t.depth * a.cos, t.depth * a.sin)

/-- The front of one bar, in image coordinates. -/
structure Bar where
  /-- Left edge. -/
  left : Float
  /-- Upper edge. -/
  top : Float
  /-- Right edge. -/
  right : Float
  /-- Lower edge. -/
  bottom : Float

private def Bar.move (b : Bar) (x y : Float) : Bar :=
  ⟨b.left + x, b.top + y, b.right + x, b.bottom + y⟩

private def Bar.path (b : Bar) : Outline :=
  let ⟨l, t, r, b⟩ := b
  (Outline.polyline #[⟨l, t⟩, ⟨r, t⟩, ⟨r, b⟩, ⟨l, b⟩]).close

/-- The two front rectangles at size `n`, before pixel alignment. The shift uses the area
centroid of the front. A translation by half the depth centers the complete body. -/
def bars (t : SolidMark) (n : Nat) : Bar × Bar :=
  let (w, e) := (t.stroke, t.extent)
  let (av, xv) := (w * e, w / 2)
  let (ah, xh) := ((e - w) * w, w + (e - w) / 2)
  let cx := (av * xv + ah * xh) / (av + ah)
  let x := canvas / 2 - e / 2 + t.shift * (e / 2 - cx)
  let y := canvas / 2 - e / 2 - t.lift
  let m := y + e / 2
  let (dx, dy) := t.offset
  let k := n.toFloat / canvas
  let left := (x - dx / 2) * k
  (⟨left, (y + dy / 2) * k, (x + w - dx / 2) * k, (y + e + dy / 2) * k⟩,
    ⟨left, (m - w / 2 + dy / 2) * k, (x + e - dx / 2) * k, (m + w / 2 + dy / 2) * k⟩)

/-- The gradient covers the front before pixel alignment. -/
def frontPaint (t : SolidMark) (n : Nat) : Paint :=
  let (stem, arm) := bars t n
  gold.paint stem.left stem.top arm.right stem.bottom

private def rnd (x : Float) : Float := (x + 0.5).floor

private def align (stem arm : Bar) (n : Nat) : Bar × Bar :=
  let w := stem.right - stem.left
  let h := arm.bottom - arm.top
  if n ≤ 32 then
    let left := rnd stem.left
    let height := max 1 (rnd h)
    let top := rnd ((arm.top + arm.bottom) / 2 - height / 2)
    (⟨left, rnd stem.top, left + max 1 (rnd w), rnd stem.bottom⟩,
      ⟨left, top, rnd arm.right, top + height⟩)
  else
    let left := if w < 1 then (stem.left + stem.right) / 2 - 0.5 else stem.left
    let top := if h < 1 then (arm.top + arm.bottom) / 2 - 0.5 else arm.top
    let shift := rnd left - left
    (⟨rnd left, stem.top, rnd left + max 1 w, stem.bottom⟩,
      ⟨rnd left, rnd top, arm.right + shift, rnd top + max 1 h⟩)

/-- The outline of the tile at size `n`. -/
def tilePath (n : Nat) : Outline :=
  let k := n.toFloat / canvas
  Outline.roundedRect (pad * k) (pad * k) (tile * k) (tile * k) (radius * k)

/-- The shadow and tile before the mark is drawn. -/
def base (n : Nat) : Draw :=
  let k := n.toFloat / canvas
  let d := Draw.new n n ⟨0, 0, 0, 0⟩ .srgb
  let path := tilePath n
  let d := d.dropShadow path 0 (shadowDrop * k) (shadowSigma * k) ⟨0, 0, 0, 90⟩
  d.fill path (background.paint (pad * k) (pad * k) ((pad + tile) * k) ((pad + tile) * k))

private def inside (mask : Mask) (b : Bar) : Bool := Id.run do
  if b.left < 0 || b.top < 0 || b.right > mask.width.toFloat ||
      b.bottom > mask.height.toFloat then return false
  for y in [b.top.floor.toUInt64.toNat:b.bottom.ceil.toUInt64.toNat] do
    for x in [b.left.floor.toUInt64.toNat:b.right.ceil.toUInt64.toNat] do
      if mask.get x y != 255 then return false
  return true

-- Prefer the smallest total movement that keeps both bars off the rim.
private def fit (mask : Mask) (stem arm : Bar) (dx dy : Float) : Option (Bar × Bar) := Id.run do
  let mut best := none
  let mut cost := 9.0
  for i in [0:9] do
    for j in [0:9] do
      let (x, y) := (i.toFloat - 4, j.toFloat - 4)
      let c := x.abs + y.abs
      if c ≥ cost then continue
      let (s, a) := (stem.move x y, arm.move x y)
      if inside mask ⟨s.left, s.top - dy, s.right + dx, s.bottom⟩ &&
          inside mask ⟨s.right, a.top - dy, a.right + dx, a.bottom⟩ then
        best := some (s, a)
        cost := c
  return best

/-- The aligned stem, arm and depth at size `n`. At 16 pixels, prefer two pixels of depth in
each direction if both bars fit inside the tile. -/
def layout (t : SolidMark) (n : Nat) : Bar × Bar × Float × Float := Id.run do
  let (stem, arm) := bars t n
  let (x, y) := t.offset
  let k := n.toFloat / canvas
  if n > 64 then return (stem, arm, x * k, y * k)
  let (stem, arm) := align stem arm n
  let roundDepth := fun (d least : Float) => if t.depth > 0 then max least (rnd (d * k)) else 0
  if let some mask := Mask.ofPath (tilePath n) n n then
    for least in (if n ≤ 16 then [2.0, 1.0] else [1.0]) do
      let (dx, dy) := (roundDepth x least, roundDepth y least)
      if let some (s, a) := fit mask stem arm dx dy then return (s, a, dx, dy)
  return (stem, arm, roundDepth x 1, roundDepth y 1)

-- The faces all wind clockwise so a nonzero fill covers their union.
private def faces (b : Bar) (dx dy : Float) (steps : Bool) : Outline × Outline := Id.run do
  let ⟨l, t, r, b⟩ := b
  if !steps then
    return ((Outline.polyline #[⟨l + dx, t - dy⟩, ⟨r + dx, t - dy⟩, ⟨r, t⟩, ⟨l, t⟩]).close,
      (Outline.polyline #[⟨r, t⟩, ⟨r + dx, t - dy⟩, ⟨r + dx, b - dy⟩, ⟨r, b⟩]).close)
  let mut tops := Outline.empty
  let mut sides := Outline.empty
  for j in [0:dy.toUInt64.toNat] do
    let s := rnd ((j.toFloat + 0.5) * dx / dy)
    tops := tops.append (Outline.rect (l + s) (t - j.toFloat - 1) (r - l) 1)
  for i in [0:dx.toUInt64.toNat] do
    let u := rnd ((i.toFloat + 0.5) * dy / dx)
    sides := sides.append (Outline.rect (r + i.toFloat) (t - u) 1 (b - t))
  return (tops, sides)

/-- Draw the solid turnstile at `n × n` pixels in the sRGB encoding. -/
def render (n : Nat) (t : SolidMark := solidMark) : Image := Id.run do
  let (stem, arm, dx, dy) := layout t n
  let mut d := base n
  if dx > 0 || dy > 0 then
    let (top, side) := faces stem dx dy (n ≤ 32)
    let (top', side') := faces { arm with left := stem.right } dx dy (n ≤ 32)
    let tops := top.append top'
    let dark := lerp (gold.at 1) (rgb 0 0 0) t.sideTone
    let light := lerp (gold.at 0) (rgb 255 255 255) t.topTone
    d := d.fill ((tops.append side).append side') (.solid dark)
    d := d.fill tops (.solid light)
  return (d.fill (stem.path.append arm.path) (frontPaint t n)).toImage

/-- The Welcome page's mark: the icon at 256 pixels (64 points at 1×, 2× and 4×). -/
def logoSize : Nat := 256

/-- The macOS iconset: each file's name and its size in pixels (16 to 512 points at 1× and 2×). -/
def iconset : Array (String × Nat) := Id.run do
  let mut out := #[]
  for n in [16, 32, 128, 256, 512] do
    out := out.push (s!"icon_{n}x{n}.png", n)
    out := out.push (s!"icon_{n}x{n}@2x.png", 2 * n)
  return out

end IdeilArt.Icon
