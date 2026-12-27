/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.Core.Invisible
import Ideil.Term.Width

/-!
# Cell grid

A `Screen` is a grid of styled cells. `Screen.diff` calculates the runs of cells that are different
between two frames, and `Ideil.Term.Ansi` changes them into escape sequences. A wide glyph
(`charWidth = 2`) takes its cell and a `cont` cell to its right. Zero-width characters are dropped
(see `docs/design/editor-buffer.md`).

Some parts of a `Screen` are for the GUI only (`Deco`, `ImageDraw`, `WebDraw`, `ChromeOp`, `tiles`,
`cursorPt`). They are hints that the GUI draws again over the cell canvas. The terminal renderer and
`Screen.diff` ignore them.

## References

* `docs/design/chrome.md`: the decorations.
* `docs/design/pixel-chrome.md`: the pixel chrome.
* `docs/design/math-renderer.md`: the formula images in memory.
-/

namespace Ideil.Term

/-- The 8 standard ANSI colors (optionally bright), the default of the terminal, an index into the
xterm 256-color palette, or 24-bit RGB. `Ansi` quantizes `idx` and `rgb` for terminals with fewer
colors (`Ansi.Caps`). -/
inductive Color where
  /-- The terminal's default foreground or background. -/
  | default
  /-- One of the 8 standard ANSI colours, `n` in `0..7`. -/
  | std (n : Nat)
  /-- One of the 8 bright ANSI colours, `n` in `0..7`. -/
  | bright (n : Nat)
  /-- xterm 256-colour index. -/
  | idx (n : Nat)
  /-- A 24-bit color. -/
  | rgb (r g b : UInt8)
deriving Repr, BEq, Inhabited

/-- The Boolean equality of colors is equality. -/
instance : LawfulBEq Color where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> simp_all [BEq.beq, instBEqColor.beq]
  rfl {a} := by cases a <;> simp [BEq.beq, instBEqColor.beq]

namespace Color
/-- ANSI color 0. -/
def black : Color := .std 0
/-- ANSI color 1. -/
def red : Color := .std 1
/-- ANSI color 2. -/
def green : Color := .std 2
/-- ANSI color 3. -/
def yellow : Color := .std 3
/-- ANSI color 4. -/
def blue : Color := .std 4
/-- ANSI color 5. -/
def magenta : Color := .std 5
/-- ANSI color 6. -/
def cyan : Color := .std 6
/-- ANSI color 7. -/
def white : Color := .std 7
/-- Bright black, which is usually a dim gray. -/
def gray : Color := .bright 0
end Color

/-- The text attributes of a cell. -/
structure Style where
  /-- The foreground color. -/
  fg : Color := .default
  /-- The background color. -/
  bg : Color := .default
  /-- Bold. -/
  bold : Bool := false
  /-- True if the text is underlined. -/
  underline : Bool := false
  /-- True if the foreground and the background are swapped. -/
  reverse : Bool := false
  /-- Italic. -/
  italic : Bool := false
deriving Repr, BEq, Inhabited

/-- The Boolean equality of styles is equality. -/
instance : LawfulBEq Style where
  eq_of_beq {a b} h := by
    cases a
    cases b
    change (_ == _ && (_ == _ && (_ == _ && (_ == _ && (_ == _ && _ == _))))) = true at h
    simpa only [Bool.and_eq_true, beq_iff_eq, Style.mk.injEq] using h
  rfl {a} := by
    cases a
    change (_ == _ && (_ == _ && (_ == _ && (_ == _ && (_ == _ && _ == _))))) = true
    simp only [Bool.and_eq_true, beq_iff_eq, and_self]

/-- One cell of the grid: a character and its style. -/
structure Cell where
  /-- The character shown in the cell. -/
  ch : Char := ' '
  /-- The cell's text attributes. -/
  style : Style := {}
  /-- Continuation: the right half of the wide glyph in the cell to the left. Renderers emit
  nothing for it (the terminal already advanced two columns). -/
  cont : Bool := false
deriving Repr, BEq, Inhabited

/-- The Boolean equality of cells is equality. -/
instance : LawfulBEq Cell where
  eq_of_beq {a b} h := by
    cases a
    cases b
    change (_ == _ && (_ == _ && _ == _)) = true at h
    simpa only [Bool.and_eq_true, beq_iff_eq, Cell.mk.injEq] using h
  rfl {a} := by
    cases a
    change (_ == _ && (_ == _ && _ == _)) = true
    simp only [Bool.and_eq_true, beq_iff_eq, and_self]

/-- `a == b`, without a look at the parts of two colors that are the same object. -/
@[inline] def Color.same (a b : Color) : Bool :=
  withPtrEq a b (fun _ => a == b) (by rintro rfl; exact BEq.rfl)

/-- `a == b`, without a look at the parts of two styles, or of two colors, that are the same
object. -/
@[inline] def Style.same (a b : Style) : Bool :=
  withPtrEq a b
    (fun _ => a.fg.same b.fg && a.bg.same b.bg && a.bold == b.bold && a.underline == b.underline &&
      a.reverse == b.reverse && a.italic == b.italic)
    (by rintro rfl; simp [Color.same, withPtrEq])

/-- `a == b`, without a look at the parts of two cells, styles or colors that are the same object.
The cells of a drawn row share objects (`Screen.fillDefaults`), so most comparisons end there. -/
@[inline] def Cell.same (a b : Cell) : Bool :=
  withPtrEq a b (fun _ => a.ch == b.ch && a.cont == b.cont && a.style.same b.style)
    (by rintro rfl; simp [Style.same, Color.same, withPtrEq])

/-- A space with the default style. -/
def Cell.blank : Cell := {}

/-- Which edge of a cell a decoration line sits on. -/
inductive Edge
  /-- The top edge. -/
  | top
  /-- The bottom edge. -/
  | bottom
  /-- The left edge. -/
  | left
  /-- The right edge. -/
  | right
deriving Repr, BEq, Inhabited

/-- Rounded corners of a `Deco.box`: all four, or only the top two (a lifted tab). -/
inductive Corners
  /-- All four corners rounded. -/
  | all
  /-- Only the top two corners rounded. -/
  | top
deriving Repr, BEq, Inhabited

/-- Hints in cell units for the GUI only. The terminal ignores them. Lines are 1 pt thick (2 when
`thick`). The GUI draws them in window points on top of the cell canvas. -/
inductive Deco where
  /-- `len` cells of row `row` from column `col`, on the cells' `edge` (`top`/`bottom`). -/
  | hline (row col len : Nat) (edge : Edge) (color : Color) (thick : Bool := false)
  /-- `len` cells of column `col` from row `row`, on the cells' `edge` (`left`/`right`). -/
  | vline (col row len : Nat) (edge : Edge) (color : Color) (thick : Bool := false)
  /-- The outline of the `w × h` cells at (x, y). `radius` is in points. -/
  | box (x y w h : Nat) (color : Color) (radius : Nat := 0) (corners : Corners := .all)
  /-- A filled rounded rectangle: repaints the corner notches so corners look rounded. -/
  | boxFill (x y w h : Nat) (color : Color) (radius : Nat := 0)
deriving Repr, BEq, Inhabited

/-- GUI only: the picture of the image file `path` (the bytes that `key` names). It is drawn over
the cell canvas in the cell rectangle `x y w h`, centered. If `scalePct` is 0, the picture fits the
rectangle with its aspect kept. If not, it is the percent of its pixel size. The terminal ignores
it. -/
structure ImageDraw where
  /-- The image file. -/
  path : String
  /-- The key of the picture in the texture cache of the GUI. It is the SHA-256 of the bytes that
  the probe of the tab read, and the extension of the format (`ImageInfo.textureKey`). The GUI
  decodes the picture from those bytes, and never from a second read of `path`. -/
  key : String := ""
  /-- The rectangle's left edge (cells, or window points when `pt`). -/
  x : Nat
  /-- The rectangle's top edge (cells, or window points when `pt`). -/
  y : Nat
  /-- The rectangle's width (cells, or window points when `pt`). -/
  w : Nat
  /-- The rectangle's height (cells, or window points when `pt`). -/
  h : Nat
  /-- If 0, the picture fits the rectangle with its aspect kept. If not, this is the percentage of
  the pixel size. -/
  scalePct : Nat := 0
  /-- True if `x y w h` are window points (the composed layout), not cells. -/
  pt : Bool := false
  /-- For a cropped square picture, its left, top and side in window points before clipping.
  The rectangle above gives the clip. -/
  square? : Option (Int × Int × Nat) := none
deriving Repr, BEq, Inhabited

/-- GUI only: the native page of web tab `id` covers the cell rectangle `x y w h` in this frame (the
shell changes it into window points). `url` is what a new view loads. The terminal ignores it. -/
structure WebDraw where
  /-- The web tab's id. -/
  id : Nat
  /-- The address a new view loads. -/
  url : String
  /-- The rectangle's left column. -/
  x : Nat
  /-- The rectangle's top row. -/
  y : Nat
  /-- The rectangle's width in cells. -/
  w : Nat
  /-- The rectangle's height in cells. -/
  h : Nat
deriving Repr, BEq, Inhabited

/-- GUI only: a draw operation of the pixel chrome, in window points. The origin is at the top-left,
and the back end does the HiDPI scaling. Colors carry an `alpha` (255 is opaque). The GUI draws the
ops after the cells, decorations and images. The terminal ignores them.

The sub-point ops (`rule`, `glyph`, `tile`, `shift`, `bitmap`) take signed coordinates in hundredths
of a point. This is the unit of the advances of `Ideil.UI.UiMetrics`. Thus, a position can be
fractional, or to the left of or above the window. The GUI's backend draws them on the nearest
device pixel.
-/
inductive ChromeOp where
  /-- A filled rectangle, corners rounded by `radius` points. -/
  | rect (x y w h : Nat) (color : Color) (radius : Nat := 0) (alpha : Nat := 255)
  /-- A rectangle's outline `thick` points wide (inside the rect), corners rounded by `radius`. -/
  | stroke (x y w h : Nat) (color : Color) (thick : Nat := 1) (radius : Nat := 0)
      (alpha : Nat := 255)
  /-- A line from (x0, y0) to (x1, y1), `thick` points wide (centred on the line). -/
  | line (x0 y0 x1 y1 : Nat) (color : Color) (thick : Nat := 1) (alpha : Nat := 255)
  /-- `text` in the UI font at em `size` points. The top-left of its line box is at (x, y), and the
  box height is `UiMetrics.lineBox size`. A `weight` of 600 or more is bold. -/
  | text (x y : Nat) (text : String) (size : Nat) (color : Color) (weight : Nat := 400)
      (alpha : Nat := 255)
  /-- Codicon `cp` (`Ideil.UI.Codicon`), `size` points square, its top-left at (x, y). -/
  | icon (cp x y size : Nat) (color : Color) (alpha : Nat := 255)
  /-- Clips the next ops to this rectangle (intersected with the current clip) until `unclip`. -/
  | clip (x y w h : Nat)
  /-- Ends the clip that the `clip` of the same pair started. -/
  | unclip
  /-- The cell tiles (`Screen.tiles`) are drawn here: the ops before it go under them (the cards'
  backgrounds), the ops after it over them. Without it every op is over the cells. -/
  | tiles
  /-- A soft shadow of the rounded rectangle (x, y, w, h, corner `radius`), drawn around and under
  it. It is the same as the CSS `box-shadow: 0 0 blur color`, where `blur` points is 2σ of the
  Gaussian. -/
  | shadow (x y w h : Nat) (color : Color) (radius blur : Nat) (alpha : Nat := 255)
  /-- The PNG file `path` stretched into the rectangle (x, y, w, h). It is mipmapped, so a picture
  of 2ⁿ times the size stays sharp (the logo mark of the Welcome page). If the file does not load,
  nothing is drawn. It is drawn in op order, which is different from `Screen.images` (the picture of
  an image tab, under the chrome). -/
  | image (path : String) (x y w h : Nat)
  /-- A filled rectangle at sub-point coordinates. Its top-left is (x, y) and its size is `w × h`,
  in hundredths of a point. It is a TeX rule: a fraction bar, or the border or background of a box.
  The GUI's backend puts each edge on the nearest device pixel. It draws a rule whose size is not
  zero at least one device pixel thick, as browsers draw borders. -/
  | rule (x y : Int) (w h : Nat) (color : Color) (alpha : Nat := 255)
  /-- A line from (x0, y0) to (x1, y1), all in hundredths of a point, `thick` hundredths wide and
  centred on the line: a piece of a curve, whose ends whole points would move visibly. -/
  | seg (x0 y0 x1 y1 : Int) (color : Color) (thick : Nat := 100) (alpha : Nat := 255)
  /-- One character `ch` of the glyph face `face`, at an em of `size` hundredths of a point. The
  face is `ChromeOp.faceUi`, `faceEditor`, `faceIcons`, or a font file that the back end was given
  (`Backend.glyphFace`). The baseline origin of the character is at (x, y) hundredths of a point. If
  `mirror` is true, the character is reflected in the vertical line through the origin (the
  `\reflectbox` of TeX). Thus, its advance goes to the left. -/
  | glyph (x y : Int) (ch : Char) (face size : Nat) (color : Color) (mirror : Bool := false)
      (alpha : Nat := 255)
  /-- The canvas cells `cols × rows` from (`col`, `row`), with their top-left at (x, y) hundredths
  of a point. This is a tile of `Screen.tiles` at a sub-point origin. Different from those tiles, it
  is drawn in op order. Thus, the current `clip` cuts it, and the ops after it are drawn over it. -/
  | tile (col row cols rows : Nat) (x y : Int)
  /-- `op` drawn moved by (`dx`, `dy`) hundredths of a point, as `ChromeOp.translateSub` moves it.
  This is a whole-point op at a sub-point position or at a negative position. (`translate` gives it
  for an op that its own fields cannot place.) -/
  | shift (dx dy : Int) (op : ChromeOp)
  /-- The mask that the back end stores under `key` (`Backend.memPut`). The mask has white pixels
  whose alpha is the coverage of the path of a rendered formula. The op tints the mask with `color`
  and draws it at its own pixel size. Its top-left is at (x, y) hundredths of a point, on the
  nearest device pixel. `w × h` is its size in hundredths of a point. Nothing is drawn when the back
  end does not hold the key. -/
  | bitmap (key : String) (x y : Int) (w h : Nat) (color : Color) (alpha : Nat := 255)
deriving Repr, BEq, Inhabited

namespace ChromeOp

/-- Glyph face 0: the UI font (`text`'s, regular weight). -/
def faceUi : Nat := 0
/-- Glyph face 1: the editor font (the cells'). -/
def faceEditor : Nat := 1
/-- Glyph face 2: the Codicons (`icon`'s). -/
def faceIcons : Nat := 2
/-- The first glyph face that a back end loads from a font file (`Backend.glyphFace`). Faces up to
`faceLimit - 1` can each be given one. A face without a font file draws in the UI font. -/
def faceFile : Nat := 3
/-- One more than the highest glyph face. -/
def faceLimit : Nat := 32

/-- `v` hundredths of a point rounded down to whole points. -/
def floorPt (v : Int) : Int := v / 100
/-- `v` hundredths of a point rounded up to whole points. -/
def ceilPt (v : Int) : Int := -((-v) / 100)

/-- The rectangle `(x0, y0, x1, y1)`, in hundredths of a point, that holds all that `op` draws. The
result is `none` for an op without its own extent. These ops are `clip`, `unclip`, the `tiles`
marker, and a `tile`, whose size is the cells of the back end.

The rectangle can be larger than the ink, but never smaller. A text run is taken as at most 2 em for
each character and 2 em high. A glyph is taken to go at most 4 em from its origin in each direction.
-/
def bounds : ChromeOp → Option (Int × Int × Int × Int)
  | .rect x y w h .. | .stroke x y w h .. | .image _ x y w h =>
    some (x * 100, y * 100, (x + w) * 100, (y + h) * 100)
  | .line x0 y0 x1 y1 _ t _ =>
    let pad : Int := (t * 50 : Nat) + 100
    some (min x0 x1 * 100 - pad, min y0 y1 * 100 - pad, max x0 x1 * 100 + pad,
      max y0 y1 * 100 + pad)
  | .text x y t size .. =>
    some (x * 100, y * 100, (x + 2 * size * t.length) * 100, (y + 2 * size) * 100)
  | .icon _ x y size .. => some (x * 100, y * 100, (x + size) * 100, (y + size) * 100)
  | .shadow x y w h _ _ blur _ =>
    let m : Int := (blur * 150 : Nat) + 100
    some (x * 100 - m, y * 100 - m, (x + w) * 100 + m, (y + h) * 100 + m)
  | .rule x y w h .. | .bitmap _ x y w h .. => some (x, y, x + w, y + h)
  | .seg x0 y0 x1 y1 _ t _ =>
    let pad : Int := t + 100
    some (min x0 x1 - pad, min y0 y1 - pad, max x0 x1 + pad, max y0 y1 + pad)
  | .glyph x y _ _ size .. => some (x - 4 * size, y - 4 * size, x + 4 * size, y + 4 * size)
  | .shift dx dy op => (bounds op).map fun (x0, y0, x1, y1) => (x0 + dx, y0 + dy, x1 + dx, y1 + dy)
  | .clip .. | .unclip | .tiles | .tile .. => none

/-- True if `op` certainly draws nothing in the window. That is, its `bounds` end at or to the left
of the left edge of the window, or at or above its top edge. -/
def outside (op : ChromeOp) : Bool :=
  match op.bounds with
  | some (_, _, x1, y1) => x1 ≤ 0 || y1 ≤ 0
  | none => false

/-- `op`, a whole-point draw op, moved by (`dx`, `dy`) whole points in its own fields. The
whole-point draw ops are `rect`, `stroke`, `line`, `text`, `icon`, `shadow` and `image`. The result
is `none` when a coordinate goes below 0, and for all other ops. -/
def movePt (dx dy : Int) : ChromeOp → Option ChromeOp
  | .rect x y w h c r a => do
    let (x, y) ← pt2 x y; return .rect x y w h c r a
  | .stroke x y w h c t r a => do
    let (x, y) ← pt2 x y; return .stroke x y w h c t r a
  | .line x0 y0 x1 y1 c t a => do
    let (x0, y0) ← pt2 x0 y0; let (x1, y1) ← pt2 x1 y1; return .line x0 y0 x1 y1 c t a
  | .text x y s size c wt a => do
    let (x, y) ← pt2 x y; return .text x y s size c wt a
  | .icon cp x y size c a => do
    let (x, y) ← pt2 x y; return .icon cp x y size c a
  | .shadow x y w h c r b a => do
    let (x, y) ← pt2 x y; return .shadow x y w h c r b a
  | .image p x y w h => do
    let (x, y) ← pt2 x y; return .image p x y w h
  | _ => none
where
  /-- (x + dx, y + dy) when both stay at or above 0. -/
  pt2 (x y : Nat) : Option (Nat × Nat) :=
    let (x', y') := ((x : Int) + dx, (y : Int) + dy)
    if x' < 0 || y' < 0 then none else some (x'.toNat, y'.toNat)

/-- `op` moved by (`dx`, `dy`) hundredths of a point.

* An op that then certainly draws nothing in the window (`outside`) is dropped (`none`). An op that
  is partly outside is kept, and the edge of the window or the current `clip` cuts it.
* A `clip` is never dropped, because its `unclip` must still match. It moves to the whole points
  that hold the moved rectangle, cut at the top and left edges of the window. It is empty when
  nothing of it is left.
* `unclip` and the `tiles` marker stay as they are.
* A whole-point op moved by whole points to a place that its fields can hold keeps its constructor.
  If not, it is put in a `shift`. The offsets of a `shift` add up. When the fields of the op can
  hold a total of whole points, the op is taken out of the `shift` again.
* The sub-point ops move in their own fields. -/
def translateSub (dx dy : Int) : ChromeOp → Option ChromeOp
  | .clip x y w h =>
    let x0 := max 0 (floorPt ((x : Int) * 100 + dx))
    let y0 := max 0 (floorPt ((y : Int) * 100 + dy))
    let x1 := max x0 (ceilPt ((x + w : Nat) * 100 + dx))
    let y1 := max y0 (ceilPt ((y + h : Nat) * 100 + dy))
    some (.clip x0.toNat y0.toNat (x1 - x0).toNat (y1 - y0).toNat)
  | .unclip => some .unclip
  | .tiles => some .tiles
  | .tile c r cs rs x y => some (.tile c r cs rs (x + dx) (y + dy))
  | .rule x y w h c a => keep (.rule (x + dx) (y + dy) w h c a)
  | .seg x0 y0 x1 y1 c t a => keep (.seg (x0 + dx) (y0 + dy) (x1 + dx) (y1 + dy) c t a)
  | .glyph x y ch f size c m a => keep (.glyph (x + dx) (y + dy) ch f size c m a)
  | .bitmap k x y w h c a => keep (.bitmap k (x + dx) (y + dy) w h c a)
  | .shift a b op => translateSub (a + dx) (b + dy) op
  | op => place dx dy op
where
  /-- `op` unless it is `outside`. -/
  keep (op : ChromeOp) : Option ChromeOp := if op.outside then none else some op
  /-- `op` drawn moved by (`ox`, `oy`) hundredths of a point. The move is in its own fields when the
  offset is whole points that the fields can hold. If not, the move is in a `shift`. The result is
  `none` when the op is `outside`. -/
  place (ox oy : Int) (op : ChromeOp) : Option ChromeOp :=
    if ox == 0 && oy == 0 then keep op
    else
      let moved := if ox % 100 == 0 && oy % 100 == 0 then movePt (ox / 100) (oy / 100) op else none
      keep (moved.getD (.shift ox oy op))

/-- `op` moved by (`dx`, `dy`) whole points (`translateSub`). An op that is fully outside the window
is dropped. An op that is partly outside is kept, and the clip cuts it. -/
def translate (dx dy : Int) (op : ChromeOp) : Option ChromeOp :=
  translateSub (dx * 100) (dy * 100) op

/-- The op under a chain of `shift`s, and their total offset in hundredths of a point. The result is
`(0, 0, op)` for an op that is not a `shift`. -/
def unshift : ChromeOp → Int × Int × ChromeOp
  | .shift dx dy op => let (a, b, o) := unshift op; (a + dx, b + dy, o)
  | op => (0, 0, op)

/-- True if `op` is a whole-point draw op, the kind that a back end draws moved by a `shift`
(`Backend.shiftPx`). The other ops move in their own fields (`translateSub`). -/
def wholePt : ChromeOp → Bool
  | .rect .. | .stroke .. | .line .. | .text .. | .icon .. | .shadow .. | .image .. => true
  | _ => false

/-- The limit for sub-point coordinates on their way to a back end that stores them as signed 32-bit
words (`fitSub`). It is 2^30 hundredths of a point, more than ten million points. This is far
outside all windows, and leaves space under the limit of the word for the extent of an op past its
origin. -/
def subBound : Int := 1073741824

/-- `op` with its sub-point coordinates in the range that a signed 32-bit word holds. These
coordinates are those of a rule, a line, a glyph, a block of cells, a mask, and the offsets of a
`shift`.

* A rule is cut to `subBound` on each side (`none` when nothing of it is left).
* A different op whose origin, size or offset is past the limit is dropped (`none`). Such an op
  draws nothing in any window. A coordinate past the range of the word wraps, and then lands in the
  window. (An example is the kern of a formula of millions of points from an opened file.)
* All other ops stay as they are.

This function applies to each op before the op goes to the back end. It applies again to a sub-point
op after a `shift` moved it in its own fields (`IdeilGui.drawChrome`). -/
def fitSub (op : ChromeOp) : Option ChromeOp :=
  let b := subBound
  let inB (v : Int) : Bool := -b ≤ v && v ≤ b
  match op with
  | .rule x y w h c a =>
    let (x0, x1) := (max x (-b), min (x + w) b)
    let (y0, y1) := (max y (-b), min (y + h) b)
    if x1 ≤ x0 || y1 ≤ y0 then none else some (.rule x0 y0 (x1 - x0).toNat (y1 - y0).toNat c a)
  | .seg x0 y0 x1 y1 _ t _ =>
    if inB x0 && inB y0 && inB x1 && inB y1 && (t : Int) ≤ b then some op else none
  | .glyph x y _ _ size .. => if inB x && inB y && (size : Int) ≤ b then some op else none
  | .tile _ _ _ _ x y => if inB x && inB y then some op else none
  | .bitmap _ x y w h .. =>
    if inB x && inB y && (w : Int) ≤ b && (h : Int) ≤ b then some op else none
  | .shift .. => let (dx, dy, _) := unshift op; if inB dx && inB dy then some op else none
  | _ => some op

/-- The number of entries that `op` takes in the op store of the GUI (`IdeilGui.drawChrome`). A
whole-point op under a `shift` takes two (the move, then the op). Each other op takes one (a
sub-point op under a `shift` moves in its own fields). A `shift` alone takes none. -/
def storeEntries (op : ChromeOp) : Nat :=
  match unshift op with
  | (_, _, .shift ..) => 0
  | (0, 0, _) => 1
  | (_, _, o) => if o.wholePt then 2 else 1

end ChromeOp

/-- GUI only: a path of a rendered formula to fill into a mask before the frame is drawn. The shell
rasterizes it (`Ideil.Core.PathFill`) and stores it as `key`, which a `ChromeOp.bitmap` draws.
Lengths are device pixels. The mask is `w × h` pixels, and the viewport of the path is at (`vx`,
`vy`) in it, `vw × vh` pixels. -/
structure MaskSpec where
  /-- The key the mask is stored under (it names every value below). -/
  key : String
  /-- The SVG path data. -/
  data : String
  /-- The `viewBox` (four numbers). -/
  viewBox : String
  /-- The `preserveAspectRatio`. -/
  aspect : String
  /-- The mask's width, in device pixels. -/
  w : Nat
  /-- The mask's height, in device pixels. -/
  h : Nat
  /-- The viewport's left edge in the mask, in device pixels. -/
  vx : Float
  /-- The viewport's top edge in the mask, in device pixels. -/
  vy : Float
  /-- The viewport's width, in device pixels. -/
  vw : Float
  /-- The viewport's height, in device pixels. -/
  vh : Float
  /-- True if the mask is drawn reflected in the viewport (the `\reflectbox` of TeX). -/
  mirror : Bool := false
  /-- The backing scale it is drawn at, in percent. -/
  dpi : Nat := 100
deriving Repr, BEq, Inhabited

/-- GUI only: a formula laid out by the TeX renderer, drawn in the cell rectangle `x y w h` and cut
at `clip` (cells). The values of `place` are these:

* 1: inline on the text baseline of the row, centered in its cells;
* 5: flush right;
* 9: flush left;
* 2: a display block at the left, centered vertically.

The top rows of a display block can be scrolled out of its pane. Then the block is drawn with `y` as
its first shown row, and `above` as the rows of its rectangle over `y`. It is placed as in the whole
rectangle, rows `y - above` to `y + h`, and only the part that `clip` shows is drawn.

`ops` draw the formula with its baseline origin at (0, 0), in hundredths of a point. An op in the
color `Color.default` takes `color`. The GUI places the formula (`Ideil.UI.PxFrame`). The terminal
ignores it. -/
structure FormulaDraw where
  /-- The rectangle's left column. -/
  x : Nat
  /-- The rectangle's top row. -/
  y : Nat
  /-- The rectangle's width in cells. -/
  w : Nat
  /-- The rectangle's height in cells. -/
  h : Nat
  /-- How the formula sits in the rectangle: 1, 5, 9 inline (centred, flush right, flush left), 2 a
  display block. -/
  place : Nat := 1
  /-- The rectangle that the drawing is clipped to, in cells. -/
  clip : Option (Nat × Nat × Nat × Nat) := none
  /-- The advance width, in hundredths of a point. -/
  width : Nat := 0
  /-- The extent above the baseline, in hundredths of a point. -/
  ascent : Nat := 0
  /-- The extent below the baseline, in hundredths of a point. -/
  descent : Nat := 0
  /-- The draw ops, from the baseline origin. -/
  ops : Array ChromeOp := #[]
  /-- The masks the `bitmap` ops among `ops` draw. -/
  masks : Array MaskSpec := #[]
  /-- The ink: the color of the ops in `Color.default`. -/
  color : Color := .default
  /-- The characters of its glyphs that their faces do not have and whose advance the shell did not
  measure yet, as (face name, character). The shell measures them in the font that draws them
  (`IdeilGui.Backend.glyphAdvance`). Then it lays out the formula again before the frame. -/
  wants : Array (String × Char) := #[]
  /-- The rows of the rectangle above `y`, scrolled out of the pane (a display block, `place` 2).
  The rectangle is rows `y - above` to `y + h`. -/
  above : Nat := 0
deriving Repr, BEq, Inhabited

/-- A frame: a grid of cells, the cursor, and the hints for the GUI only. -/
structure Screen where
  /-- The width in cells. -/
  cols : Nat
  /-- The height in cells. -/
  rows : Nat
  /-- The cells, row by row (`rows` arrays of `cols` cells). -/
  cells : Array (Array Cell)
  /-- Cursor as (row, col), or `none` to hide it. -/
  cursor : Option (Nat × Nat) := none
  /-- GUI decorations. `Screen.diff` and `Ansi` ignore them. -/
  decos : Array Deco := #[]
  /-- GUI images, drawn over the cells after the decorations. -/
  images : Array ImageDraw := #[]
  /-- The web tabs shown this frame (native views over the cells). -/
  webs : Array WebDraw := #[]
  /-- The pixel chrome (GUI), drawn over everything but the cursor. -/
  chrome : Array ChromeOp := #[]
  /-- (GUI) The canvas drawn tile by tile, with 6 numbers for each tile. These are the source cells
  (col, row, cols, rows) and the window point of their top-left corner. If it is empty, the whole
  canvas is drawn at the origin. -/
  tiles : Array Nat := #[]
  /-- (GUI) The cursor at a window point (top-left). It replaces the cell of `cursor`. -/
  cursorPt : Option (Nat × Nat) := none
  /-- (GUI) Cells written into the canvas over the cells of the grid, in each frame. Each entry
  `(row, col, cells)` starts at column `col` of canvas row `row`, a row that the window does not
  show from the grid. (An editor scrolled by part of a row shows the line after its text from
  there.) These cells are not part of the grid. `diff`, the terminal and the probe ignore them. -/
  extra : Array (Nat × Nat × Array Cell) := #[]
  /-- (GUI) The formulas that the TeX renderer laid out. They are drawn over the cells where the
  frame places them. `Ideil.UI.PxFrame.screen` changes them into chrome ops, and keeps their masks
  here for the shell. The terminal ignores them. -/
  formulas : Array FormulaDraw := #[]
  /-- (GUI) The number of formulas that `Ideil.UI.PxFrame.screen` did not put in the composed frame.
  Thus, the frame fits the op store of the GUI with all of its chrome. It is 0 unless a frame holds
  hundreds of thousands of formula ops. The `store` of the probe reports it. -/
  formulasCut : Nat := 0
deriving Inhabited

namespace Screen

/-- An empty frame of `cols` × `rows` blank cells. -/
def blank (cols rows : Nat) : Screen :=
  { cols, rows, cells := Array.replicate rows (Array.replicate cols Cell.blank) }

/-- The cell at row `r`, column `c` (0-based). It is a blank outside the grid. -/
def get (s : Screen) (r c : Nat) : Cell := (s.cells.getD r #[]).getD c Cell.blank

/-- Sets one cell. Writes out of range are ignored. If the write puts something else over half of a
wide glyph, the other half becomes blank (with its style kept). Thus, the grid never holds a glyph
without its continuation, or a continuation without its glyph. -/
def set (s : Screen) (r c : Nat) (cell : Cell) : Screen := Id.run do
  let some row := s.cells[r]? | return s
  if c ≥ row.size then return s
  let old := row[c]!
  -- The row is taken out of the grid (and the grid out of `s`) first, so that both are unshared
  -- and the writes below happen in place: a shared row was copied on every write.
  let mut cells := s.cells
  let s := { s with cells := #[] }
  cells := cells.set! r #[]
  let mut row := row
  if !cell.cont && old.cont && c > 0 then
    row := row.set! (c - 1) { ch := ' ', style := row[c - 1]!.style }
  if !old.cont && charWidth old.ch == 2 && !(charWidth cell.ch == 2 && !cell.cont) &&
      c + 1 < row.size && row[c + 1]!.cont then
    row := row.set! (c + 1) { ch := ' ', style := row[c + 1]!.style }
  return { s with cells := cells.set! r (row.set! c cell) }

/-- The character that a cell shows for `ch`:

* a C0 control or DEL shows as its control picture (`␇`, `␛`, `␡`). A tab shows as a blank
  (`Ideil.Core.Invisible.controlShown`);
* a C1 control (U+0080–U+009F) shows as U+FFFD;
* a bidirectional or invisible character shows as its marker (`Ideil.Core.Invisible.markerOf`);
* all other characters show as themselves.

No character that the function returns is a control or changes the direction of the text. None of
the marked characters shows as a plain blank or as nothing. -/
def safeChar (ch : Char) : Char :=
  if ch.toNat < 0x20 || ch.toNat == 0x7f then Ideil.Core.Invisible.controlShown ch
  else if 0x80 ≤ ch.toNat && ch.toNat < 0xa0 then '\uFFFD'
  else Ideil.Core.Invisible.markerOf ch

/-- The character that an editor cell of the GUI shows for `ch`. It is as `safeChar`, with one
difference. A C1 control other than U+0085 is drawn as the font draws it, as the editor of VS Code
draws them. (U+0085 is NEL, a line break in other places.) U+0085 shows as U+FFFD, as in VS Code.
Never use this for a terminal, because a C1 control written to a terminal is a control sequence.
Thus, the cells of the terminal UI keep `safeChar`. Bidirectional and invisible characters get a
marker, as with `safeChar`. -/
def guiCellChar (ch : Char) : Char :=
  if 0x80 ≤ ch.toNat && ch.toNat < 0xa0 && ch.toNat != 0x85 then ch else safeChar ch

/-- The character that a text drawn in a proportional font shows for `ch`. It is the same as for a
cell (`safeChar`), but a space other than U+0020 (`Ideil.Core.Invisible.isOtherSpace`) shows as `␣`.
In such a font, a hair space or a thin space is one point wide, and one name can read as a different
name. -/
def safeTextChar (ch : Char) : Char :=
  if Ideil.Core.Invisible.isOtherSpace ch then Ideil.Core.Invisible.spaceMarker else safeChar ch

/-- `text` with each character as `safeTextChar` shows it. The GUI draws this for a text outside the
cells (the `ChromeOp.text` of the pixel chrome, and the title of the window). Thus, a file name or a
different text that IDEiL does not trust can hold a bidirectional control or an invisible character.
It then shows the same marker as in the editor and the terminal. A space other than U+0020 shows as
`␣`. A text without such characters does not change. -/
def safeText (text : String) : String := text.map safeTextChar

/-- `text` as IDEiL prints it to its standard output or standard error, which the terminal of the
user reads: each character as `safeTextChar` shows it, except a line break (`\n`) and a tab,
which stay. Thus a name or a message that IDEiL did not write sends no control character to that
terminal (no escape sequence, no carriage return, no C1 control) and does not change the direction
of a line, and the output keeps its lines and its tab-separated columns. -/
def safeLines (text : String) : String :=
  text.map fun c => if c == '\n' || c == '\t' then c else safeTextChar c

/-- Writes `text` at (r, c) with `style`, clipped to `maxCols` cells and the edge of the screen.

* Characters go through `safeChar`. A C0 control or DEL shows as its control picture, and a tab as a
  blank. A C1 control shows as U+FFFD, and a bidirectional or invisible character as its marker.
* Each character advances by `charWidth`. A continuation cell follows a wide glyph, and zero-width
  characters are dropped. A wide glyph that does not fit before the limit is written as a space.

The function reads only the characters that it writes (with an iterator over the text, not a list of
all of it). Thus, a row that shows the start of a very long text costs the same as a short text. -/
def putStr (s : Screen) (r c : Nat) (text : String) (style : Style := {})
    (maxCols : Nat := 100000) : Screen := Id.run do
  let mut s := s
  let mut col := c
  let limit := min (c + maxCols) s.cols
  for ch in text.toSlice.chars do
    if col ≥ limit then break
    let ch := safeChar ch
    let w := charWidth ch
    if w == 0 then continue
    if w == 2 then
      if col + 2 > limit then
        s := s.set r col { ch := ' ', style }
        break
      s := s.set r col { ch, style }
      s := s.set r (col + 1) { ch := ' ', style, cont := true }
    else
      s := s.set r col { ch, style }
    col := col + w
  return s

/-- Fills `n` cells of row `r` from `c`. -/
def fill (s : Screen) (r c n : Nat) (cell : Cell) : Screen := Id.run do
  let mut s := s
  for i in [0:n] do s := s.set r (c + i) cell
  return s

/-- Restyle a cell in place (keeps its character). -/
def modifyStyle (s : Screen) (r c : Nat) (f : Style → Style) : Screen :=
  let cell := s.get r c
  s.set r c { cell with style := f cell.style }

/-- The plain text of a row (for tests and for debugging). Continuation cells are skipped, so a wide
glyph shows one time. -/
def rowText (s : Screen) (r : Nat) : String :=
  String.ofList (((s.cells.getD r #[]).toList.filter (!·.cont)).map (·.ch))

end Screen

/-- One screen update. -/
inductive Update where
  /-- Writes `cells` from (row, col). `eol` means: then clear to the end of the line. -/
  | run (row col : Nat) (cells : Array Cell) (eol : Bool)
deriving Repr, Inhabited

namespace Screen

/-- The changed runs of a row from cell `c` on, after those of `out`. `start` is the first cell of
the run that is open, if one is, and `last` is the last changed cell. `eq` is true if the two cells
before `c` are equal: where a row repeats that pair, the result is `eq` again. -/
def rowRuns (r : Nat) (old new : Array Cell) (c : Nat) (eq : Bool) (out : Array Update)
    (start : Option Nat) (last : Nat) : Array Update :=
  if h : c < new.size then
    let eq := if h' : 0 < c ∧ c < old.size then
        if new[c].same new[c - 1] && old[c].same old[c - 1] then eq else old[c].same new[c]
      else (old.getD c Cell.blank).same new[c]
    if eq && c < old.size then rowRuns r old new (c + 1) eq out start last else
    match start with
    | none => rowRuns r old new (c + 1) eq out (some c) c
    | some s =>
      if c > last + 4 then
        rowRuns r old new (c + 1) eq (out.push (.run r s (new.extract s (last + 1)) false))
          (some c) c
      else rowRuns r old new (c + 1) eq out start c
  else match start with
    | none => out
    | some s => out.push (.run r s (new.extract s (last + 1)) false)
termination_by new.size - c

/-- The runs of cells of row `r` that differ between `old` and `new`. Runs separated by fewer than 4
equal cells are merged. -/
def rowDiff (r : Nat) (old new : Array Cell) : Array Update :=
  let n := new.size
  -- a run never starts on a continuation cell or ends between a wide glyph and its
  -- continuation: the renderers redraw the whole glyph
  (rowRuns r old new 0 true #[] none 0).map fun
    | .run r s cells eol =>
      let s' := if s > 0 && (new.getD s Cell.blank).cont then s - 1 else s
      let e := s + cells.size
      let e' := if e < n && (new.getD e Cell.blank).cont then e + 1 else e
      if s' == s && e' == e then .run r s cells eol else .run r s' (new.extract s' e') eol

/-- Full repaint of a row: content up to the last non-blank cell, then clear-to-EOL. -/
def rowFull (r : Nat) (row : Array Cell) : Update := Id.run do
  let mut last := 0
  for c in [0:row.size] do
    if row[c]! != Cell.blank then last := c + 1
  -- No EL after a full-width row: at the pending-wrap position EL would erase the last cell.
  return .run r 0 (row.extract 0 last) (last < row.size)

/-- The updates that change `old` into `new`. A change of dimensions paints everything again. -/
def diff (old new : Screen) : Array Update :=
  if old.cols != new.cols || old.rows != new.rows then
    (Array.range new.rows).map fun r => rowFull r (new.cells.getD r #[])
  else Id.run do
    let mut out := #[]
    for r in [0:new.rows] do
      out := out ++ rowDiff r (old.cells.getD r #[]) (new.cells.getD r #[])
    return out

/-- The updates that paint each row again. -/
def full (new : Screen) : Array Update :=
  (Array.range new.rows).map fun r => rowFull r (new.cells.getD r #[])

end Screen

end Ideil.Term
