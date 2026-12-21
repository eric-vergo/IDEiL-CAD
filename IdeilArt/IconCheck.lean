/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import IdeilArt.Icon

/-!
# Checks on the pixels of the app icon

The reference for the rim is the tile's coverage mask before the shadow is added. For the
large sizes, sample each face away from its edges. For the two smallest sizes, count rows
and columns of the two tones and check all pixels for blends.
-/

namespace IdeilArt.Icon

open PILean PILean.Raster

private def pixel (v : Float) : Nat := v.floor.toUInt64.toNat

private def upper (t : SolidMark) : Rgba := lerp (gold.at 0) (rgb 255 255 255) t.topTone
private def flank (t : SolidMark) : Rgba := lerp (gold.at 1) (rgb 0 0 0) t.sideTone

private def clearRim (im bare : Image) (mask : Mask) : Bool := Id.run do
  for y in [0:im.height] do
    for x in [0:im.width] do
      if mask.get x y < 255 && im.getpixel x y != bare.getpixel x y then return false
  return true

private def faceTones (t : SolidMark) (im : Image) : Bool := Id.run do
  let n := im.width
  let (s, a) := bars t n
  let (x, y) := t.offset
  let dx := x * (n.toFloat / canvas)
  let dy := y * (n.toFloat / canvas)
  if dx ≤ 0 || dy ≤ 0 then return false
  for b in [s, { a with left := s.right }] do
    let cx := (b.left + b.right) / 2
    -- The stem's side is visible above the arm.
    let cy := (b.top + (if b.right == s.right then a.top else b.bottom)) / 2
    let front := ((frontPaint t n).at (pixel cx) (pixel cy) .srgb).toRgba .srgb
    if im.getpixel (pixel cx) (pixel cy) != front then return false
    if im.getpixel (pixel (cx + dx / 2)) (pixel (b.top - dy / 2)) != upper t then return false
    if im.getpixel (pixel (b.right + dx / 2)) (pixel (cy - dy / 2)) != flank t then return false
  return true

-- Count distinct rows above each bar and columns to its right. Stop at the next bar so
-- that a pixel of the other face cannot hide a missing step.
private def depthMatches (t : SolidMark) (im : Image) : Bool := Id.run do
  let n := im.width
  let (s, a, _, _) := layout t n
  let (x, y) := t.offset
  let least := if n ≤ 16 then 2 else 1
  let expected := fun d => max least (pixel (d * (n.toFloat / canvas) + 0.5))
  let dx := expected x
  let dy := expected y
  for (bar, stem) in [(s, true), ({ a with left := s.right }, false)] do
    let (l, r) := (pixel bar.left, pixel bar.right)
    let (top, bottom) := (pixel bar.top, pixel bar.bottom)
    let mut rows := 0
    let mut cols := 0
    for j in [(if stem then 0 else pixel s.top):top] do
      for i in [l:n] do
        if im.getpixel i j == upper t then
          rows := rows + 1
          break
    for i in [r:(if stem then pixel a.right else n)] do
      for j in [top - dy:bottom] do
        if im.getpixel i j == flank t then
          cols := cols + 1
          break
    if rows != dy || cols != dx then return false
  return true

private def unblended (t : SolidMark) (im bare : Image) (mask : Mask) : Bool := Id.run do
  let paint := frontPaint t im.width
  for y in [0:im.height] do
    for x in [0:im.width] do
      if mask.get x y != 255 then continue
      let c := im.getpixel x y
      if c != bare.getpixel x y && c != upper t && c != flank t &&
          c != (paint.at x y .srgb).toRgba .srgb then return false
  return true

/-- Return the errors in the tile margin, face colors, depth and pixel alignment of an icon. -/
def problems (n : Nat) (im : Image) : Array String := Id.run do
  if im.width != n || im.height != n then return #["wrong icon size"]
  let some mask := Mask.ofPath (tilePath n) n n | return #["missing tile mask"]
  let bare := (base n).toImage
  let mut out := #[]
  if !clearRim im bare mask then out := out.push "mark on or beyond the rim"
  if (n == 256 || n == 1024) && !faceTones solidMark im then out := out.push "wrong face tones"
  if n == 16 || n == 32 then
    if !depthMatches solidMark im then out := out.push "wrong pixel depth"
    if !unblended solidMark im bare mask then out := out.push "blended pixel"
  return out

/-- Check each error separately with marks on and beyond the rim, swapped tone fractions,
a missing top row and a blended pixel. -/
def plants : Array (String × Bool) := Id.run do
  let n := 32
  let im := render n
  let t := solidMark
  let (_, a, _, dy) := layout t n
  let bare := (base n).toImage
  let y := pixel (a.top - dy)
  let mut short := im
  for x in [0:n] do
    if im.getpixel x y == upper t then short := short.putpixel x y (bare.getpixel x y)
  let swapped := render 256 { t with topTone := t.sideTone, sideTone := t.topTone }
  let blend := im.putpixel (pixel a.left) (pixel a.top) (lerp (upper t) (flank t) 0.5)
  let rim := match Mask.ofPath (tilePath n) n n with
    | none => false
    | some mask => (List.range n).any fun x =>
      let y := n / 2
      mask.get x y > 0 && mask.get x y < 255 &&
        (problems n (im.putpixel x y (upper t))).contains "mark on or beyond the rim"
  return #[("a mark on the rim", rim), ("a mark outside the tile",
      (problems n (im.putpixel 0 0 (upper t))).contains "mark on or beyond the rim"),
    ("interchanged tone fractions", (problems 256 swapped).contains "wrong face tones"),
    ("a missing top row", (problems n short).contains "wrong pixel depth"),
    ("a blended pixel", (problems n blend).contains "blended pixel")]

end IdeilArt.Icon
