/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import IdeilArt.Icon
import IdeilArt.Dmg
import IdeilArt.FileIcons
import PILean.Image.Ops

/-!
# Review sheets

Pictures for reviewing the art, drawn by PILean: an old picture beside the new one with the
difference between them (`compare`), the app icon at every size with the small sizes magnified
(`iconSizes`), the disk-image window in a light and a dark title bar (`window`), and the contact
sheet of the file icons (`contactSheet`). `Diff` measures how far two pictures are apart.

A sheet is a ground with its labels drawn first (`Board`), then the pictures composited onto it.
-/

namespace IdeilArt.Sheets

open PILean PILean.Raster

/-- A light panel's ground and ink. -/
def lightPanel : Rgba × Rgba := (rgb 236 236 238, rgb 40 40 44)

/-- A dark panel's ground and ink. -/
def darkPanel : Rgba × Rgba := (rgb 30 30 34, rgb 215 215 220)

/-- A sheet being made: the drawing of its ground and labels, and the pictures to put on it. -/
structure Board where
  /-- Ground and labels. -/
  d : Draw
  /-- Pictures and their top-left corners. -/
  pics : Array (Image × Int × Int) := #[]

namespace Board

/-- A board of `w × h` pixels on a ground. -/
def new (w h : Nat) (ground : Rgba) : Board := { d := Draw.new w h ground .srgb }

/-- A filled rectangle. -/
def rect (b : Board) (x y w h : Nat) (c : Rgba) : Board :=
  let d := b.d.rectangle x.toFloat y.toFloat (x + w).toFloat (y + h).toFloat (some (.solid c))
  { b with d }

/-- A label: `t` with its top-left at `(x, y)`, capitals `cap` pixels high, in `c`. -/
def label (b : Board) (x y : Nat) (t : String) (c : Rgba) (cap : Float := 9) : Board :=
  let size := cap / Lettering.capHeight
  let (p, w) := Lettering.shape t size 1.1
  let p := p.transform (Affine.translate x.toFloat (y.toFloat + cap))
  let st : Stroke := { width := max 1 w, cap := .round, join := .round }
  { b with d := b.d.stroke p st (.solid c) }

/-- A picture with its top-left at `(x, y)`. -/
def pic (b : Board) (im : Image) (x y : Nat) : Board := { b with pics := b.pics.push (im, x, y) }

/-- The finished sheet (RGB). -/
def finish (b : Board) : Image :=
  (b.pics.foldl (init := b.d.toImage) fun acc (im, x, y) => Image.alphaComposite acc im x y).convert
    .rgb

end Board

/-- How far two pictures of the same size are apart, both composited over a ground: the mean
absolute difference of the colour channels (levels of 255), the largest difference, and the share
of pixels where a channel differs by more than 16 levels. -/
structure Diff where
  /-- The mean absolute difference, in levels. -/
  mean : Float
  /-- The largest difference, in levels. -/
  max : Nat
  /-- The share of pixels differing by more than 16 levels, from 0 to 1. -/
  over16 : Float

/-- `|u - v|`. -/
def absDiff (u v : UInt8) : Nat := if u ≥ v then (u - v).toNat else (v - u).toNat

/-- The largest channel difference of two colours. -/
def chanDiff (p q : Rgba) : Nat := max (absDiff p.r q.r) (max (absDiff p.g q.g) (absDiff p.b q.b))

/-- `Diff` of `a` and `b` over `ground` (`none` when their sizes differ). -/
def diff (a b : Image) (ground : Rgba) : Option Diff := Id.run do
  if a.width != b.width || a.height != b.height then return none
  let mut sum : Nat := 0
  let mut mx : Nat := 0
  let mut over : Nat := 0
  for y in [0:a.height] do
    for x in [0:a.width] do
      let p := Image.overRgba (a.getpixel x y) ground
      let q := Image.overRgba (b.getpixel x y) ground
      let m := chanDiff p q
      sum := sum + absDiff p.r q.r + absDiff p.g q.g + absDiff p.b q.b
      mx := max mx m
      if m > 16 then over := over + 1
  let n := (a.width * a.height).toFloat
  return some { mean := sum.toFloat / (3 * n), max := mx, over16 := over.toFloat / n }

/-- A difference as one line of text. -/
def Diff.line (d : Diff) : String :=
  let r := fun (v : Float) => (v * 100).round / 100
  s!"mean {r d.mean} levels, max {d.max}, {r (d.over16 * 100)} % of pixels over 16 levels"

/-- The picture of the difference: the absolute difference over `ground`, four times as bright,
in grey. -/
def diffImage (a b : Image) (ground : Rgba) : Image :=
  Image.generate .rgba a.width a.height fun x y k =>
    if k == 3 then 255 else
      let p := Image.overRgba (a.getpixel x y) ground
      let q := Image.overRgba (b.getpixel x y) ground
      let m := chanDiff p q
      (min 255 (4 * m)).toUInt8

/-- `im` magnified `k` times with each pixel a block (nearest neighbour). -/
def zoom (im : Image) (k : Nat) : Image := im.resize (im.width * k) (im.height * k) .nearest

/-- An old picture beside the new one and their difference, on a light and on a dark panel, with
a title. `old` and `new` have the same size. -/
def compare (title : String) (old new : Image) : Image := Id.run do
  let (w, h) := (old.width, old.height)
  let gap := 24
  let colW := w + gap
  let panelH := 30 + h + gap
  let mut b := Board.new (gap + 3 * colW) (34 + 2 * panelH) (rgb 0 0 0)
  b := b.label gap 10 title (rgb 230 230 230) 11
  for (p, (ground, ink)) in [(0, lightPanel), (1, darkPanel)] do
    let y0 := 34 + p * panelH
    b := b.rect 0 y0 (gap + 3 * colW) panelH ground
    for (i, name) in [(0, "old"), (1, "new"), (2, "difference x4")] do
      b := b.label (gap + i * colW) (y0 + 8) name ink
    b := b.pic old gap (y0 + 26)
    b := b.pic new (gap + colW) (y0 + 26)
    b := b.pic (diffImage old new ground) (gap + 2 * colW) (y0 + 26)
  return b.finish

/-- The icon sizes the sheet shows: each at true size up to 256, the larger scaled to 256. -/
def shownSizes : Array Nat := #[16, 32, 64, 128, 256, 512, 1024]

/-- The old and new app icon at every size of `shownSizes` (the old pictures by size), on a light
and a dark panel, with 16 pixels magnified eight times and 32 pixels four times under them. -/
def iconSizes (old : Nat → Option Image) (new : Nat → Image) : Image := Id.run do
  let gap := 20
  let shown := fun (n : Nat) => min n 256
  let rowW := gap + shownSizes.foldl (fun acc n => acc + shown n + gap) 0
  let rowH := 22 + 256 + 18 + 128 + 26
  let panelH := 2 * rowH + gap
  let mut b := Board.new rowW (2 * panelH) (rgb 0 0 0)
  for (p, (ground, ink)) in [(0, lightPanel), (1, darkPanel)] do
    let y0 := p * panelH
    b := b.rect 0 y0 rowW panelH ground
    for (r, name) in [(0, "old"), (1, "new")] do
      let y := y0 + gap / 2 + r * rowH
      b := b.label gap y name ink 10
      let mut x := gap
      for n in shownSizes do
        let im? := if r == 0 then old n else some (new n)
        if let some im := im? then
          let im := if n > 256 then im.resize 256 256 .lanczos else im
          b := b.pic im x (y + 22 + 256 - shown n)
        b := b.label x (y + 22 + 256 + 4) (toString n) ink 8
        x := x + shown n + gap
      let mut zx := gap
      for (n, k) in [(16, 8), (32, 4)] do
        let im? := if r == 0 then old n else some (new n)
        if let some im := im? then b := b.pic (zoom im k) zx (y + 22 + 256 + 18)
        zx := zx + n * k + gap
  return b.finish

/-- The mounted window at one pixel a point: a title bar (light or dark), the art, the app's icon
and the Applications icon at their places, and the two labels in PILean's lettering, as Finder
would show them. `art` is the 1× background. -/
def window (art icon apps : Image) (darkBar : Bool) : Image := Id.run do
  let (w, title) := (Dmg.width, 28)
  let h := Dmg.height + title
  let barC := if darkBar then rgb 54 54 56 else rgb 236 236 238
  let txt := if darkBar then rgb 225 225 225 else rgb 60 60 60
  let mut b := Board.new w h barC
  b := b.label (w / 2 - 14) 9 "IDEiL" txt 9
  for (i, c) in [(0, rgb 255 95 87), (1, rgb 254 188 46), (2, rgb 40 200 64)] do
    let d := b.d.ellipse (14 + 20 * i).toFloat 8 (26 + 20 * i).toFloat 20 (some (.solid c))
    b := { b with d }
  b := b.pic art 0 title
  let ic := Dmg.iconPt.toUInt64.toNat
  let labelY := (Dmg.labelTop + 6).toUInt64.toNat + title
  for (im, (cx, cy), name) in [(icon, Dmg.appC, "IDEiL"), (apps, Dmg.appsC, "Applications")] do
    let im := if im.width == ic then im else im.resize ic ic .lanczos
    b := b.pic im (cx.toUInt64.toNat - ic / 2) (cy.toUInt64.toNat - ic / 2 + title)
    let tw := (Lettering.measure name (10 / Lettering.capHeight)).toUInt64.toNat
    let lab := labelImage name (if darkBar then rgb 255 255 255 else rgb 0 0 0)
    b := b.pic lab (cx.toUInt64.toNat - tw / 2) labelY
  return b.finish
where
  /-- A label as a transparent picture. -/
  labelImage (t : String) (c : Rgba) : Image :=
    let size := 10 / Lettering.capHeight
    let tw := (Lettering.measure t size).toUInt64.toNat + 4
    let (p, sw) := Lettering.shape t size 1.1
    let st : Stroke := { width := max 1 sw, cap := .round, join := .round }
    ((Draw.new tw 14 ⟨0, 0, 0, 0⟩ .srgb).stroke (p.transform (Affine.translate 1 11)) st
      (.solid c)).toImage

/-- The old and new disk-image windows side by side, in a light or dark title bar. -/
def windows (oldArt newArt oldIcon newIcon apps : Image) (darkBar : Bool) : Image := Id.run do
  let gap := 20
  let a := window oldArt oldIcon apps darkBar
  let n := window newArt newIcon apps darkBar
  let (ground, ink) := if darkBar then darkPanel else lightPanel
  let mut b := Board.new (3 * gap + a.width + n.width) (a.height + 2 * gap + 12) ground
  b := b.label gap 8 "old" ink
  b := b.label (2 * gap + a.width) 8 "new" ink
  b := b.pic a gap (gap + 12)
  b := b.pic n (2 * gap + a.width) (gap + 12)
  return b.finish

/-- The contact sheet of the file icons: every icon with its name, at 16, 32 and 64 pixels, on a
dark and a light side bar's colour. -/
def contactSheet : Image := Id.run do
  let icons := Ideil.UI.FileIcon.all
  let cols := 5
  let rows := (icons.size + cols - 1) / cols
  let cellW := 236
  let cellH := 84
  let pad := 16
  let panelW := pad + cols * cellW
  let panelH := 34 + rows * cellH
  let mut b := Board.new (2 * panelW) panelH (rgb 0 0 0)
  for (p, light, ground, ink) in
      [(0, false, rgb 37 37 38, rgb 204 204 204), (1, true, rgb 243 243 243, rgb 51 51 51)] do
    let x0 := p * panelW
    b := b.rect x0 0 panelW panelH ground
    b := b.label (x0 + pad) 10 (if light then "Light theme: 16, 32 and 64 px" else
      "Dark theme: 16, 32 and 64 px") ink 10
    for i in [0:icons.size] do
      let ic := icons[i]!
      let (x, y) := (x0 + pad + (i % cols) * cellW, 34 + (i / cols) * cellH)
      b := b.pic (FileIcons.render ic 16 light) x (y + 48)
      b := b.pic (FileIcons.render ic 32 light) (x + 24) (y + 32)
      b := b.pic (FileIcons.render ic 64 light) (x + 64) y
      b := b.label (x + 136) (y + 28) ic.name ink 8
  return b.finish

end IdeilArt.Sheets
