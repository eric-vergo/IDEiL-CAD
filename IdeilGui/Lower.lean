/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import IdeilGui.Prim
import IdeilGui.LowerText
import IdeilGui.Backend
import Ideil.UI.Draw.Frame

/-!
# The frame lowered to primitives

The native backend keeps the stored layers of a frame here (`Store`): the chrome ops, the cell
decorations, the canvas tiles, the pictures of the image tabs and the cursor. At the end of each
frame, `Store.frame` lowers them to the primitives of `IdeilGui.Prim` and gives their bytes
(`IdeilGui.encode`). A glyph, UI text, a Codicon, a mask and a picture become quads of their
textures, from the view of the caches (`IdeilGui.CacheState.View`); `chromeNeeds` gives what the
view must hold first. The C side draws the bytes in one pass (`c/ideil_gui_pxplay.c`).

The parts of a frame, in their order of draw:

* the chrome ops before the tiles' marker (`ChromeOp.tiles`), if there are some;
* the canvas, tile by tile (`lowerTiles`), or whole at the origin;
* the cell decorations (`lowerDecos`);
* the pictures of the image tabs (`lowerImages`);
* the chrome ops after the marker, or all of them when there is no marker;
* the cursor (`lowerCursor`).

Each part is balanced (`IdeilGui.balanced`): a part pops every clip that it pushes, and a pop
that finds no clip of the part is dropped. A part that ends with clips pushed pops them. A part
never has more than `IdeilGui.clipKept` clips pushed, the clips that the C side keeps. A clip
nested deeper than that replaces the top clip with its meet with the top (`Box.meet`), and its
unclip puts the top back.

## Device pixels

`snap` gives the nearest whole device pixel of a coordinate, with a tie up. It is
exact: a coordinate is an integer number of hundredths of a point, and the device pixels per
point are the ratio of the canvas width to the window width (`Geom.num`, `Geom.den`). These
coordinates are snapped: the edges of a rule, the origin of a glyph, the top-left of a canvas
block. The other numbers are 32-bit floats, calculated in the order that each formula here gives;
the golden images (`tests/gui/golden/`) pin the pixels that result.

## Cache

`Store.frame` lowers the chrome, the decorations, the tiles and the image tabs again only when they
changed after the last frame (`Memo`), as `IdeilGui.plan` sends them only when they change, or (for
the chrome and the image tabs) when the generation of the caches' view changed. The cursor is
lowered each frame.

## Main definitions

* `snap`, `Geom`: device pixels.
* `PxOp`, `DecoOp`: the stored ops, as the backend gets them.
* `lowerChrome`, `lowerDecos`, `lowerTiles`, `lowerImages`, `lowerCursor`: the parts as
  primitives.
* `chromeNeeds`, `Needs.supply`, `uses`: what the chrome needs of the caches, how it is given to
  them, and the masks and pictures it draws.
* `Store`, `Store.frame`, `Parts.prims`: the frame's state, its bytes and its primitives.
* `withStore`: a backend whose chrome, tiles and cursor go into a `Store`.
-/

namespace IdeilGui.Lower

/-! ### Numbers -/

/-- The nearest integer to `v / d`, a tie up (toward the larger integer); 0 when `d = 0`. This is
how a coordinate goes onto its device pixel, in exact arithmetic. A tie goes the same way at every
position, so a whole number of pixels moved moves each edge by that number (`snap_add`). -/
def snap (v : Int) (d : Nat) : Int := (2 * v + d) / (2 * d)

/-- The low 32 bits of `n` as a signed number (C's conversion of the word to `int32_t`). -/
def i32 (n : Nat) : Int :=
  let w := n % 4294967296
  if w < 2147483648 then w else w - 4294967296

/-- `v` held to the range of a signed 32-bit word (`IdeilGui.subWord`). -/
def clamp32 (v : Int) : Int := max (-2147483648) (min 2147483647 v)

/-- The word of a signed number (two's complement). -/
def word (v : Int) : UInt32 := (v % 4294967296).toNat.toUInt32

open IdeilGui.LowerText (fi fn trunc)
open IdeilGui.CacheState (View Req)

/-- The UTF-8 bytes of `s` up to its first zero byte, then a zero (a C string). -/
def cstr (s : String) : Array UInt8 :=
  let d := s.toUTF8.data
  (if d.contains 0 then d.takeWhile (· != 0) else d).push 0

/-! ### Geometry -/

/-- The frame's geometry, as the C side has it at the frame's start (`ideil_gui_begin`). -/
structure Geom where
  /-- The window's width in points. -/
  sw : Nat := 0
  /-- The canvas width in pixels (the render width). -/
  gw : Nat := 0
  /-- The canvas height in pixels. -/
  gh : Nat := 0
  /-- The cell width in canvas pixels. -/
  cw : Nat := 1
  /-- The cell height in canvas pixels. -/
  ch : Nat := 1
deriving Repr, DecidableEq, Inhabited

/-- Points per canvas pixel: the window width over the canvas width (1 without a canvas). -/
def Geom.k (g : Geom) : Float32 := if g.gw = 0 then 1 else fn g.sw / fn g.gw

/-- Device pixels per point as a float: `1 / k` (1 when `k` is 0). -/
def Geom.kp (g : Geom) : Float32 := if g.k > 0 then 1 / g.k else 1

/-- The numerator of the device pixels per point: the canvas width, or 1 without a size. -/
def Geom.num (g : Geom) : Nat := if g.sw > 0 ∧ g.gw > 0 then g.gw else 1

/-- The denominator of the device pixels per point: the window width, or 1 without a size. -/
def Geom.den (g : Geom) : Nat := if g.sw > 0 ∧ g.gw > 0 then g.sw else 1

/-- The device pixel of the coordinate `v` hundredths of a point (`snap`). -/
def Geom.snapH (g : Geom) (v : Int) : Int := snap (v * g.num) (100 * g.den)

/-! ### The stored ops -/

/-- One stored chrome op, as the backend gets it (`IdeilGui.Backend`'s pixel-chrome fields, the
color resolved). Points are whole numbers; the sub-point ops (`rule`, `glyph`, `tile`, `shift`,
`mask`) are in signed hundredths of a point. -/
inductive PxOp where
  /-- A filled rectangle, corners of radius `r` (0: square). -/
  | fill (x y w h r : Nat) (rgba : UInt32)
  /-- A rectangle's outline `t` inside, corners of radius `r`. -/
  | stroke (x y w h r t : Nat) (rgba : UInt32)
  /-- A line `t` wide (0: 1). -/
  | line (x0 y0 x1 y1 t : Nat) (rgba : UInt32)
  /-- UI text, the line box's top-left at (`x`, `y`). -/
  | text (x y : Nat) (s : String) (size weight : Nat) (rgba : UInt32)
  /-- Codicon `cp`, `size` points square. -/
  | icon (cp x y size : Nat) (rgba : UInt32)
  /-- A clip, met with the clip in force. -/
  | clip (x y w h : Nat)
  /-- The innermost clip removed. -/
  | unclip
  /-- The place of the canvas tiles among the ops. -/
  | tiles
  /-- A soft shadow, corner radius `r`, `blur`. -/
  | shadow (x y w h r blur : Nat) (rgba : UInt32)
  /-- The image file `path` stretched into the rectangle. -/
  | image (path : String) (x y w h : Nat)
  /-- A rule, each edge on the nearest device pixel. -/
  | rule (x y : Int) (w h : Nat) (rgba : UInt32)
  /-- A line `t` wide, in hundredths of a point. -/
  | seg (x0 y0 x1 y1 : Int) (t : Nat) (rgba : UInt32)
  /-- Glyph `cp` of glyph face `face` at an em of `size`, its baseline origin at (`x`, `y`). -/
  | glyph (x y : Int) (cp face size : Nat) (mirror : Bool) (rgba : UInt32)
  /-- The canvas cells (`col`, `row`, `cols`, `rows`) with their top-left at (`x`, `y`). -/
  | tile (col row cols rows : Nat) (x y : Int)
  /-- The next op, a whole-point op, moved by (`dx`, `dy`). -/
  | shift (dx dy : Int)
  /-- The stored mask `key`, tinted, its top-left at (`x`, `y`). -/
  | mask (key : String) (x y : Int) (rgba : UInt32)
deriving Repr, BEq, Inhabited

/-- True for the tiles' marker. -/
def PxOp.isTiles : PxOp → Bool
  | .tiles => true
  | _ => false

/-- The bytes of the store's text pool that an op takes: its string and a zero, or 0. -/
def PxOp.poolBytes : PxOp → Nat
  | .text _ _ s .. | .image s .. | .mask s .. => (cstr s).size
  | _ => 0

/-- One stored cell decoration, as `IdeilGui.Native.packDeco` packs a `Deco`: kind 0 a horizontal
line (`a` row, `b` col, `c` length, `d` edge), 1 a vertical line (`a` col, `b` row, `c` length, `d`
edge), 2 a box, 3 a filled box (`a b c d`: x y w h in cells, `e` the corner radius in points). The
edges are 0 top, 1 bottom, 2 left, 3 right. In `flags`, bit 0 is thick and bit 1 the top corners
only. -/
structure DecoOp where
  /-- The kind (0 to 3). -/
  kind : UInt32
  /-- The first number. -/
  a : UInt32
  /-- The second number. -/
  b : UInt32
  /-- The third number. -/
  c : UInt32
  /-- The edge of a line, or the height of a box. -/
  d : UInt32
  /-- The corner radius of a box. -/
  e : UInt32
  /-- The color. -/
  color : UInt32
  /-- The flags. -/
  flags : UInt32
deriving Repr, BEq, Inhabited

/-! ### Lowering -/

/-- The box of four floats. -/
abbrev bx (x y w h : Float32) : Box := Box.ofFloats x y w h

/-- The outline of the rectangle (`x`, `y`, `w`, `h`), `t` thick inside it, as four rectangles
(top, bottom, left, right), `t` at most half the shorter side; nothing for a thickness of 0. -/
def outline (out : Array Prim) (x y w h t : Float32) (c : UInt32) : Array Prim :=
  let t := if t > w / 2 ∨ t > h / 2 then (if w ≥ h then h / 2 else w / 2) else t
  if t ≤ 0 then out
  else
    out.push (.rect (bx x y w t) c) |>.push (.rect (bx x (y - t + h) w t) c)
      |>.push (.rect (bx x (y + t) t (h - t * 2)) c)
      |>.push (.rect (bx (x - t + w) (y + t) t (h - t * 2)) c)

/-- The canvas cells (`col`, `row`, `cols`, `rows`) with their top-left at (`x`, `y`) hundredths
of a point, put on the nearest device pixel. Nothing for a block that does not lie within the
canvas's rows, and the columns are cut at its right edge. -/
def blitAt (g : Geom) (out : Array Prim) (col row cols rows : Int) (x y : Int) : Array Prim :=
  let k := g.k
  let sx := fi (col * g.cw)
  let sw := fi (cols * g.cw)
  let sh := fi (rows * g.ch)
  let sy := fi (row * g.ch)
  let below := fn g.gh - sy - sh
  let sw := if sx + sw > fn g.gw then fn g.gw - sx else sw
  if sw ≤ 0 ∨ sh ≤ 0 ∨ below < 0 ∨ k ≤ 0 then out
  else
    out.push (.quad texCanvas (bx sx sy sw sh)
      (bx (fi (g.snapH x) * k) (fi (g.snapH y) * k) (sw * k) (sh * k)) 0xFFFFFFFF)

/-- The font of a glyph op of face `face`: the face when it is below 3, or from 3 to 31 with a font
file (bit `face` of `faces`); else 0, the UI font. -/
def glyphFid (faces : UInt32) (face : Nat) : Int :=
  let f := i32 face
  if f < 3 then f else if f < 32 ∧ (faces >>> f.toNat.toUInt32) &&& 1 = 1 then f else 0

/-- The glyph of a glyph op of font `fid` (`glyphFid`) at an em of `size` hundredths of a point:
its raster size in device pixels (quarter pixels for a glyph face) and its scale. -/
def glyphReq (g : Geom) (cp : Nat) (fid : Int) (size : Nat) : Req :=
  let kp := g.kp
  let px := (fi (i32 size) / 100 * kp * (if fid ≥ 3 then 4 else 1) + 0.5).toInt32.toInt
  { cp := cp.toUInt32, size := px.toNat, k := if fid = 1 then 1 else kp, weight := 400,
    fid := fid.toNat }

/-- The primitives of one stored op other than a clip, an unclip or a shift, moved by
(`ox`, `oy`) points (a `shift` before it), after `out`. `faces` has bit `f` set for each glyph
face from 3 to 31 that has a font file. A glyph, the glyphs of UI text, a Codicon, a mask and a
picture file are quads of their textures from the caches' view `v`; one that the view does not
hold draws nothing. These primitives push and pop no clip. -/
def drawOp (g : Geom) (faces : UInt32) (v : View) (ox oy : Float32) (out : Array Prim) :
    PxOp → Array Prim
  | .fill x y w h r c =>
    let b := bx (fi (i32 x) + ox) (fi (i32 y) + oy) (fi (i32 w)) (fi (i32 h))
    if i32 r ≠ 0 then out.push (.sdf b (fi (i32 r)).toBits 0 c g.kp.toBits)
    else out.push (.rect b c)
  | .stroke x y w h r t c =>
    let (px, py) := (fi (i32 x) + ox, fi (i32 y) + oy)
    if i32 r ≠ 0 then
      out.push (.sdf (bx px py (fi (i32 w)) (fi (i32 h))) (fi (i32 r)).toBits (fi (i32 t)).toBits c
        g.kp.toBits)
    else outline out px py (fi (i32 w)) (fi (i32 h)) (fi (i32 t)) c
  | .line x0 y0 x1 y1 t c =>
    let th := if i32 t ≠ 0 then fi (i32 t) else 1
    out.push (.line (fi (i32 x0) + ox).toBits (fi (i32 y0) + oy).toBits (fi (i32 x1) + ox).toBits
      (fi (i32 y1) + oy).toBits th.toBits c)
  | .text x y s size wt c =>
    (LowerText.textFold v true out (fi (i32 x) + ox) (fi (i32 y) + oy) s size wt c g.kp).1
  | .icon cp x y size c =>
    LowerText.iconPrims v out cp.toUInt32 (fi (i32 x) + ox) (fi (i32 y) + oy) size c g.kp
  | .shadow x y w h r blur c =>
    let b := bx (fi (i32 x) + ox) (fi (i32 y) + oy) (fi (i32 w)) (fi (i32 h))
    out.push (.sdf b (fi (i32 r)).toBits (-(fi (i32 blur))).toBits c g.kp.toBits)
  | .image p x y w h =>
    match v.pictures[p]? with
    | some (id, iw, ih) =>
      out.push (.quad id (bx 0 0 (fn iw) (fn ih))
        (bx (fi (i32 x) + ox) (fi (i32 y) + oy) (fi (i32 w)) (fi (i32 h))) 0xFFFFFFFF)
    | none => out
  | .rule x y w h c =>
    let (x, y, w, h) := (clamp32 x, clamp32 y, i32 w, i32 h)
    if w ≤ 0 ∨ h ≤ 0 then out
    else
      let (x0, y0, x1, y1) := (g.snapH x, g.snapH y, g.snapH (x + w), g.snapH (y + h))
      let x1 := if x1 ≤ x0 then x0 + 1 else x1
      let y1 := if y1 ≤ y0 then y0 + 1 else y1
      let kp := g.kp
      out.push (.rect (bx (fi x0 / kp) (fi y0 / kp) (fi (x1 - x0) / kp) (fi (y1 - y0) / kp)) c)
  | .seg x0 y0 x1 y1 t c =>
    let pt (v : Int) := (fi (clamp32 v) / 100).toBits
    out.push (.line (pt x0) (pt y0) (pt x1) (pt y1) (fi (i32 t) / 100).toBits c)
  | .glyph x y cp face size m c =>
    let fid := glyphFid faces face
    let r := glyphReq g cp fid size
    let e := v.glyph r
    if fid < 0 ∨ r.size = 0 ∨ e.advF < 0 ∨ e.tex = 0 then out
    else
      let o := fi (i32 (word (g.snapH (clamp32 x))).toNat)
      let gx := if m then o - fi e.ox - fn e.rect.w else o + fi e.ox
      let gy := fi (i32 (word (g.snapH (clamp32 y))).toNat) - fi e.oy
      out.push (LowerText.glyphQuad e m gx gy g.kp c)
  | .tile col row cols rows x y =>
    blitAt g out (i32 col) (i32 row) (i32 cols) (i32 rows) (clamp32 x) (clamp32 y)
  | .mask key x y c =>
    match v.masks[key]? with
    | some (id, w, h) =>
      let (kp, fx, fy) := (g.kp, fi (clamp32 x) / 100, fi (clamp32 y) / 100)
      let s := 1 / kp
      out.push (.quad id (bx 0 0 (fn w) (fn h))
        (bx ((fx * kp).round * s) ((fy * kp).round * s) (fn w * s) (fn h * s)) c)
    | none => out
  | .clip .. | .unclip | .tiles | .shift .. => out

/-- A segment being lowered: its primitives and the depth of its clips. -/
structure Seg where
  /-- The primitives so far. -/
  out : Array Prim := #[]
  /-- The clips pushed and not popped, at most `clipKept`. -/
  depth : Nat := 0
  /-- The box of the last clip pushed. When `depth` is `clipKept`, it is the top of the stack. -/
  top : Box := ⟨0, 0, 0, 0⟩
  /-- For each clip nested deeper than `clipKept`, the innermost first: the box that the top held
  before that clip replaced it. -/
  over : List Box := []
deriving Inhabited

/-- The segment with the stored op `op` lowered after it, moved by (`ox`, `oy`), any other op
draws (`drawOp`):

* a clip pushes its box. On `clipKept` clips, it pops the top and pushes the box met with the top
  (`Box.meet`) instead, and keeps the top in `over`;
* an unclip of a clip in `over` pops and pushes the top that it kept. Any other unclip pops, and
  does nothing when the segment has no clip. -/
def Seg.add (g : Geom) (faces : UInt32) (v : View) (ox oy : Float32) (s : Seg) : PxOp → Seg
  | .clip x y w h =>
    let b := bx (fi (i32 x) + ox) (fi (i32 y) + oy) (fi (i32 w)) (fi (i32 h))
    if s.depth < clipKept then
      { s with out := s.out.push (.clipPush b), depth := s.depth + 1, top := b }
    else
      let m := b.meet s.top
      { s with out := (s.out.push .clipPop).push (.clipPush m), top := m, over := s.top :: s.over }
  | .unclip =>
    match s.over with
    | t :: rest =>
      { s with out := (s.out.push .clipPop).push (.clipPush t), top := t, over := rest }
    | [] => if s.depth = 0 then s else { s with out := s.out.push .clipPop, depth := s.depth - 1 }
  | op => { s with out := drawOp g faces v ox oy s.out op }

/-- The segment's primitives closed: the end of its run of boxes, then a pop for each clip that
it did not pop. -/
def Seg.close (s : Seg) : Array Prim := s.out.push .sdfEnd ++ Array.replicate s.depth .clipPop

/-- The state of `lowerChrome` over the ops. -/
structure ChromeAcc where
  /-- The finished part before the marker. -/
  under : Array Prim := #[]
  /-- The segment being lowered. -/
  cur : Seg := {}
  /-- The move of the next op (after a `shift`). -/
  pending : Option (Float32 × Float32) := none
  /-- True after the first `tiles` marker. -/
  marked : Bool := false
  /-- The ops before the marker. -/
  before : Nat := 0
deriving Inhabited

/-- One stored op added to the state of `lowerChrome`. The first `tiles` marker closes the part
under the tiles (only when an op came before it). A `shift` moves the op after it, whatever that
op is; a shift that is moved draws nothing. -/
def chromeStep (g : Geom) (faces : UInt32) (v : View) (a : ChromeAcc) (op : PxOp) : ChromeAcc :=
  if !a.marked && op.isTiles then
    let under := if a.before > 0 then a.cur.close else #[]
    { a with under, cur := {}, pending := none, marked := true }
  else
    let before := if a.marked then a.before else a.before + 1
    match a.pending, op with
    | some _, .shift .. => { a with pending := none, before }
    | some (ox, oy), op => { a with cur := a.cur.add g faces v ox oy op, pending := none, before }
    | none, .shift dx dy =>
      { a with pending := some (fi (clamp32 dx) / 100, fi (clamp32 dy) / 100), before }
    | none, op => { a with cur := a.cur.add g faces v 0 0 op, before }

/-- The stored chrome ops as two parts of primitives: those under the tiles (the ops before the
first `tiles` marker; empty without one) and those over them, with the glyphs, masks and pictures
of the caches' view `v`. -/
def lowerChrome (g : Geom) (faces : UInt32) (v : View) (ops : Array PxOp) :
    Array Prim × Array Prim :=
  let a := ops.foldl (chromeStep g faces v) {}
  (a.under, a.cur.close)

/-- The primitives of one cell decoration (`DecoOp`), after `out`. A box with top corners only is
drawn taller under a clip to the box, which it pops. -/
def decoPrims (g : Geom) (out : Array Prim) (d : DecoOp) : Array Prim :=
  let k := g.k
  let (cw, ch, kp) := (fi g.cw * k, fi g.ch * k, g.kp)
  let kind := d.kind.toNat % 256
  let edge := if d.kind < 2 then d.d.toNat % 256 else 0
  let flags := d.flags.toNat % 256
  let (a, b, c) := (d.a.toNat % 65536, d.b.toNat % 65536, d.c.toNat % 65536)
  let h := if d.kind < 2 then 0 else d.d.toNat % 65536
  let e := d.e.toNat % 65536
  let t : Float32 := if flags % 2 = 1 then 2 else 1
  if kind = 0 then
    let y := if edge = 0 then fn a * ch + t / 2 else fn (a + 1) * ch - t / 2
    out.push (.line (fn b * cw).toBits y.toBits (fn (b + c) * cw).toBits y.toBits t.toBits d.color)
  else if kind = 1 then
    let x := if edge = 2 then fn a * cw + t / 2 else fn (a + 1) * cw - t / 2
    out.push (.line x.toBits (fn b * ch).toBits x.toBits (fn (b + c) * ch).toBits t.toBits d.color)
  else
    let (rx, ry, rw, rh) := (fn a * cw, fn b * ch, fn c * cw, fn h * ch)
    if kind = 3 then
      if e ≠ 0 then out.push (.sdf (bx rx ry rw rh) (fn e).toBits 0 d.color kp.toBits)
      else out.push (.rect (bx rx ry rw rh) d.color)
    else
      let top := flags / 2 % 2 = 1
      let bh := if top then rh + fn (2 * e + 2) else rh
      let out := if top then out.push (.clipPush (bx rx ry (rw + 1) rh)) else out
      let out :=
        if e ≠ 0 then out.push (.sdf (bx rx ry rw bh) (fn e).toBits t.toBits d.color kp.toBits)
        else outline out rx ry rw bh t d.color
      if top then out.push .clipPop else out

/-- The cell decorations as primitives, then the end of their run of boxes. -/
def lowerDecos (g : Geom) (ds : Array DecoOp) : Array Prim :=
  (ds.foldl (decoPrims g) #[]).push .sdfEnd

/-- The canvas as primitives: tile by tile (`ts`: six numbers for each tile, the source cells
`col row cols rows` and the destination point `x y`, at most `Ideil.UI.Draw.tileStore` tiles),
each moved by (`dx`, `dy`) hundredths of a point; with no tiles, the whole canvas at the
origin. -/
def lowerTiles (g : Geom) (ts : Array Nat) (dx dy : Int) : Array Prim :=
  if ts.isEmpty then
    let k := g.k
    #[.quad texCanvas (bx 0 0 (fn g.gw) (fn g.gh)) (bx 0 0 (fi g.gw * k) (fi g.gh * k))
      0xFFFFFFFF]
  else
    let n := min (ts.size / 6) Ideil.UI.Draw.tileStore
    (List.range n).foldl (init := #[]) fun out i =>
      let t (j : Nat) := (ts[6 * i + j]?.getD 0) % 4294967296
      blitAt g out (i32 (t 0)) (i32 (t 1)) (i32 (t 2)) (i32 (t 3))
        (t 4 * 100 + clamp32 dx) (t 5 * 100 + clamp32 dy)

/-- The cursor of the frame in `color`: at a cell (`cell`), 1 point wide below 2 device pixels a
point and 2 points wide above; else at a window point (`pt`), 2 points wide; else none. -/
def lowerCursor (g : Geom) (cell pt : Option (Nat × Nat)) (color : UInt32) : Array Prim :=
  let k := g.k
  match cell.filter (i32 ·.1 ≥ 0), pt with
  | some (c, r), _ =>
    #[.rect (bx (fi (i32 c * g.cw) * k) (fi (i32 r * g.ch) * k) (if k < 1 then 1 else 2)
      (fi g.ch * k)) color]
  | none, some (x, y) =>
    #[.rect (bx (fn (x % 4294967296)) (fn (y % 4294967296)) 2 (fi g.ch * k)) color]
  | none, none => #[]

/-! ### The image tabs -/

/-- One picture of the image tabs (`Backend.drawImage`): the picture `key` in the rectangle
(`x`, `y`, `w`, `h`), in cells, or in points with `scale` bit 15; at `scale` percent (bits 0 to 14;
0: fit the rectangle). -/
structure ImgOp where
  /-- The picture's key in the picture store. -/
  key : String
  /-- The left edge. -/
  x : Nat
  /-- The top edge. -/
  y : Nat
  /-- The width. -/
  w : Nat
  /-- The height. -/
  h : Nat
  /-- The scale in percent, and bit 15 for a rectangle in points. -/
  scale : Nat
  /-- Left, top and side before clipping a square image, in points. -/
  square? : Option (Int × Int × Nat) := none
deriving BEq, Inhabited

/-- The squares of VS Code's transparency grid behind a picture at `d` (8 points a square, on the
squares whose column and row add to an odd number), in the visible part from (`x0`, `y0`) to
(`x1`, `y1`) points from the picture's top-left, color `q`, after `out`. -/
def gridPrims (out : Array Prim) (d : Float32 × Float32 × Float32 × Float32)
    (x0 y0 x1 y1 : Float32) (q : UInt32) : Array Prim :=
  let (dx, dy, dw, dh) := d
  let n (a b : Float32) : Nat := LowerText.toNat ((b - a) / 8) + 2
  (List.range (n y0 y1)).foldl (init := out) fun out j =>
    let gy := y0 + fn (8 * j)
    if gy ≥ y1 then out else
    (List.range (n x0 x1)).foldl (init := out) fun out i =>
      let gx := x0 + fn (8 * i)
      if gx ≥ x1 || ((gx / 8).toInt32.toInt + (gy / 8).toInt32.toInt) % 2 != 1 then out
      else
        out.push (.rect (bx (dx + gx) (dy + gy) (if gx + 8 > dw then dw - gx else 8)
          (if gy + 8 > dh then dh - gy else 8)) q)

/-- The picture of `d` from the view `v` as primitives, after `out`: clipped to its rectangle,
centered in it, fit to it with its aspect kept or at its scale, over the transparency grid (light
squares when the clear color `clear` is light). Nothing when the view holds no pixels for it. -/
def imagePrims (g : Geom) (v : View) (clear : UInt32) (out : Array Prim) (d : ImgOp) :
    Array Prim :=
  let k := g.k
  let (cw, ch) := (fn g.cw * k, fn g.ch * k)
  let (x, y, w, h, scale) := (d.x % 65536, d.y % 65536, d.w % 65536, d.h % 65536, d.scale % 65536)
  let sc := scale % 32768
  let (ax, ay, aw, ah) := if scale ≥ 32768 then (fn x, fn y, fn w, fn h)
    else (fn x * cw, fn y * ch, fn w * cw, fn h * ch)
  match v.pictures[d.key]? with
  | some (id, iw, ih) =>
    if iw = 0 ∨ ih = 0 then out else
    let (tw, th) := (fn iw, fn ih)
    let s := if sc ≠ 0 then fn sc / 100 * k else if aw / tw < ah / th then aw / tw else ah / th
    let (dx, dy, dw, dh) := match d.square? with
      | some (left, top, side) => (fi left, fi top, fn side, fn side)
      | none => (ax + (aw - tw * s) / 2, ay + (ah - th * s) / 2, tw * s, th * s)
    let light := (clear >>> 24) % 256 + (clear >>> 16) % 256 + (clear >>> 8) % 256 > 384
    let q : UInt32 := if light then 0xE6E6E6FF else 0x141414FF
    let x0 : Float32 := if ax > dx then fi (8 * ((ax - dx) / 8).toInt32.toInt) else 0
    let y0 : Float32 := if ay > dy then fi (8 * ((ay - dy) / 8).toInt32.toInt) else 0
    let x1 := min dw (ax + aw - dx)
    let y1 := min dh (ay + ah - dy)
    let out := out.push (.clipPush (bx ax ay aw ah))
    let out := gridPrims out (dx, dy, dw, dh) x0 y0 x1 y1 q
    (out.push (.quad id (bx 0 0 tw th) (bx dx dy dw dh) 0xFFFFFFFF)).push .clipPop
  | none => out

/-- The image tabs' pictures as primitives. -/
def lowerImages (g : Geom) (v : View) (clear : UInt32) (ds : Array ImgOp) : Array Prim :=
  ds.foldl (imagePrims g v clear) #[]

/-! ### What a frame needs of the caches -/

/-- What the lowering of the chrome needs of the caches and the view `v` does not hold: glyphs,
text metrics (em and weight) and picture files. -/
structure Needs where
  /-- The glyphs. -/
  glyphs : Array Req := #[]
  /-- The text metrics, as (em, weight). -/
  metrics : Array (Nat × Nat) := #[]
  /-- The picture files, by path. -/
  pictures : Array String := #[]
  /-- The chrome that the needs are of: the geometry, the faces and the stored ops
  (`chromeNeeds`), so that they can be read again from a later view (`Needs.supply`). -/
  chrome : Geom × UInt32 × Array PxOp := ({}, 0, #[])
deriving Inhabited

/-- True if the needs are empty. -/
def Needs.isEmpty (n : Needs) : Bool :=
  n.glyphs.isEmpty && n.metrics.isEmpty && n.pictures.isEmpty

/-- The needs of the stored ops `ops` that the view `v` does not hold (`drawOp`). -/
def chromeNeeds (g : Geom) (faces : UInt32) (v : View) (ops : Array PxOp) : Needs :=
  let miss (rs : Array Req) := rs.filter fun r => !v.glyphs.contains r.tableKey
  ops.foldl (init := { chrome := (g, faces, ops) }) fun n op =>
    match op with
    | .text _ _ s size wt _ =>
      let n := { n with glyphs := n.glyphs ++ miss (LowerText.textNeeds s size wt g.kp) }
      if v.metrics.contains (CacheState.metricKey size wt) then n
      else { n with metrics := n.metrics.push (size, wt) }
    | .icon cp _ _ size _ =>
      if v.icons then
        { n with glyphs := n.glyphs ++ miss #[LowerText.iconReq cp.toUInt32 size g.kp] }
      else n
    | .glyph _ _ cp face size _ _ =>
      let fid := glyphFid faces face
      let r := glyphReq g cp fid size
      if fid < 0 ∨ r.size = 0 then n else { n with glyphs := n.glyphs ++ miss #[r] }
    | .image p .. => if v.pictures.contains p then n else { n with pictures := n.pictures.push p }
    | _ => n

/-- The needs `n` given to the caches by `give`, which changes what `get` reads (the atlas's count
of resets and the view): once, and again with the needs of the same chrome read from the new view
while a call emptied the glyph atlas (`Atlas.Cache.resets` grew), at most four calls in all. An
emptied atlas drops every glyph that the view held, also glyphs of the chrome that were not among
the needs; the chrome lowered after it would lack them, and its bytes would be kept
(`Store.needs`) until the next change. -/
def Needs.supply {m : Type → Type} [Monad m] (get : m (Nat × View)) (give : Needs → m Unit)
    (n : Needs) : m Unit := do
  let mut n := n
  for _ in [0:4] do
    if n.isEmpty then return
    let resets := (← get).1
    give n
    let (resets', v) ← get
    if resets' == resets then return
    let (g, faces, ops) := n.chrome
    n := chromeNeeds g faces v ops

/-- The masks (`false`) and pictures (`true`) that the stored ops `ops` and the image tabs `imgs`
draw, by key, in their order of draw: the chrome under the tiles, the image tabs, then the chrome
over the tiles. -/
def uses (ops : Array PxOp) (imgs : Array ImgOp) : Array (Bool × String) :=
  let marked := ops.findIdx? PxOp.isTiles
  let key : PxOp → Option (Bool × String)
    | .mask k .. => some (false, k)
    | .image p .. => some (true, p)
    | _ => none
  let (under, over) := match marked with
    | some i => ((ops.extract 0 i).filterMap key, (ops.extract (i + 1) ops.size).filterMap key)
    | none => (#[], ops.filterMap key)
  under ++ imgs.map (fun d => (true, d.key)) ++ over

/-! ### The frame -/

/-- The lowered parts of a frame. -/
structure Parts where
  /-- The chrome under the tiles. -/
  under : Array Prim := #[]
  /-- The canvas. -/
  tiles : Array Prim := #[]
  /-- The cell decorations. -/
  decos : Array Prim := #[]
  /-- The image tabs. -/
  images : Array Prim := #[]
  /-- The chrome over the tiles. -/
  over : Array Prim := #[]
  /-- The cursor. -/
  cursor : Array Prim := #[]
deriving Inhabited

/-- The primitives of a frame, in their order of draw. -/
def Parts.prims (p : Parts) : Array Prim :=
  p.under ++ p.tiles ++ p.decos ++ p.images ++ p.over ++ p.cursor

/-- The parts of a frame from its stored layers and the caches' view `v`. This is what
`Store.frame` gives the bytes of (with the parts that did not change from its cache). -/
def parts (g : Geom) (faces : UInt32) (v : View) (ops : Array PxOp) (ds : Array DecoOp)
    (ts : Array Nat) (dx dy : Int) (imgs : Array ImgOp) (clear : UInt32)
    (cell pt : Option (Nat × Nat)) (cursor : UInt32) : Parts :=
  let (under, over) := lowerChrome g faces v ops
  { under, over, tiles := lowerTiles g ts dx dy, decos := lowerDecos g ds,
    images := lowerImages g v clear imgs, cursor := lowerCursor g cell pt cursor }

/-- A value kept with the key it was made from. -/
structure Memo (κ α : Type) where
  /-- The key and the value. -/
  entry : Option (κ × α) := none
deriving Inhabited

/-- The value for `key`: the kept one when the key is the same (`true`), else `make ()`, kept. -/
def Memo.get {κ α : Type} [BEq κ] (m : Memo κ α) (key : κ) (make : Unit → α) :
    α × Memo κ α × Bool :=
  match m.entry with
  | some (k, v) =>
    if k == key then (v, m, true) else let v := make (); (v, ⟨some (key, v)⟩, false)
  | none => let v := make (); (v, ⟨some (key, v)⟩, false)

/-- The stored layers of the frame and the lowered parts kept from the last frame. -/
structure Store where
  /-- The chrome ops. -/
  ops : Array PxOp := Array.mkEmpty Ideil.UI.Draw.opStore
  /-- The pool bytes the ops' strings take (`PxOp.poolBytes`). -/
  pool : Nat := 0
  /-- The ops dropped after the last `chromeClear`: past `Ideil.UI.PxFrame.opMax` ops or
  `Ideil.UI.PxFrame.poolMax` pool bytes. -/
  dropped : Nat := 0
  /-- Changes at each change of `ops`. -/
  opsGen : Nat := 0
  /-- The cell decorations (at most 4096). -/
  decos : Array DecoOp := #[]
  /-- Changes at each change of `decos`. -/
  decoGen : Nat := 0
  /-- The canvas tiles (six numbers for each). -/
  tiles : Array Nat := #[]
  /-- The move of every tile, hundredths of a point (the test hook `guiTileShift`). -/
  shift : Int × Int := (0, 0)
  /-- The pictures of the image tabs (at most 64). -/
  images : Array ImgOp := #[]
  /-- Changes at each change of `images`. -/
  imgGen : Nat := 0
  /-- The clear color of the window (the theme's editor background), for the transparency
  grid. -/
  clear : UInt32 := 0
  /-- The cursor at a cell in this frame. -/
  cell : Option (Nat × Nat) := none
  /-- The cursor at a window point in this frame. -/
  point : Option (Nat × Nat) := none
  /-- The cursor color. -/
  cursorColor : UInt32 := 0
  /-- Bit `f` for each glyph face from 3 to 31 with a font file. -/
  faces : UInt32 := 0
  /-- The chrome's parts and the inputs they were lowered from (the generation of the ops, the
  geometry, the faces and the generation of the caches' view). -/
  chromeMemo : Memo (Nat × Geom × UInt32 × Nat) (ByteArray × ByteArray) := {}
  /-- The decorations' bytes and their inputs. -/
  decoMemo : Memo (Nat × Geom) ByteArray := {}
  /-- The canvas's bytes and their inputs. -/
  tileMemo : Memo (Array Nat × (Int × Int) × Geom) ByteArray := {}
  /-- The image tabs' bytes and their inputs (the generation of the images, the geometry, the
  generation of the caches' view and the clear color). -/
  imageMemo : Memo (Nat × Geom × Nat × UInt32) ByteArray := {}
  /-- The masks and pictures that the frame draws (`uses`), and the generations of the ops and the
  images. -/
  usesMemo : Memo (Nat × Nat) (Array (Bool × String)) := {}
  /-- The frames whose chrome was lowered (not taken from the cache). -/
  lowered : Nat := 0
deriving Inhabited

namespace Store

/-- The chrome ops forgotten (`Backend.chromeClear`). -/
def chromeClear (s : Store) : Store :=
  let ops := Array.mkEmpty Ideil.UI.Draw.opStore
  { s with ops, pool := 0, dropped := 0, opsGen := s.opsGen + 1 }

/-- One chrome op stored, or dropped and counted when the store is full. -/
def push (s : Store) (op : PxOp) : Store :=
  let n := op.poolBytes
  if s.ops.size ≥ Ideil.UI.PxFrame.opMax ∨ s.pool + n > Ideil.UI.PxFrame.poolMax then
    { s with dropped := s.dropped + 1 }
  else { s with ops := s.ops.push op, pool := s.pool + n, opsGen := s.opsGen + 1 }

/-- The decorations forgotten. -/
def decoClear (s : Store) : Store := { s with decos := #[], decoGen := s.decoGen + 1 }

/-- One decoration stored (at most 4096). -/
def deco (s : Store) (d : DecoOp) : Store :=
  if s.decos.size ≥ 4096 then s else { s with decos := s.decos.push d, decoGen := s.decoGen + 1 }

/-- The parts of the frame that the store's layers lower to for geometry `g` and the caches' view
`v` (`parts`). The bytes of `frame` are the bytes of these parts
(`IdeilProofs.Gui.Lower.frame_bytes`). -/
def parts (s : Store) (g : Geom) (v : View) : Parts :=
  Lower.parts g s.faces v s.ops s.decos s.tiles s.shift.1 s.shift.2 s.images s.clear s.cell s.point
    s.cursorColor

/-- The pictures of the image tabs replaced by `ds` (at most 64). -/
def setImages (s : Store) (ds : Array ImgOp) : Store :=
  { s with images := ds.extract 0 64, imgGen := s.imgGen + 1 }

/-- The chrome's needs of the caches when the chrome is lowered again in the next frame for `g`
and `v` (`chromeNeeds`); none when its bytes are kept. -/
def needs (s : Store) (g : Geom) (v : View) : Needs :=
  match s.chromeMemo.entry with
  | some (k, _) => if k == (s.opsGen, g, s.faces, v.gen) then {} else chromeNeeds g s.faces v s.ops
  | none => chromeNeeds g s.faces v s.ops

/-- The masks and pictures that the frame draws, in their order of draw (`uses`), and the store
with them kept until the ops or the images change. -/
def drawn (s : Store) : Array (Bool × String) × Store :=
  let (u, usesMemo, _) := s.usesMemo.get (s.opsGen, s.imgGen) fun _ => uses s.ops s.images
  (u, { s with usesMemo })

/-- The frame's start: no cursor yet. -/
def begin (s : Store) : Store := { s with cell := none, point := none }

/-- The bytes of the frame for geometry `g` and the caches' view `v` (`IdeilGui.encode` of
`parts`), and the store with the lowered parts kept. The chrome, the decorations, the tiles and the
image tabs are lowered again only when they, `g` or (for the chrome and the image tabs) the
generation of `v` changed. -/
def frame (s : Store) (g : Geom) (v : View) : ByteArray × Store :=
  let (ch, chromeMemo, hit) := s.chromeMemo.get (s.opsGen, g, s.faces, v.gen) fun _ =>
    let (u, o) := lowerChrome g s.faces v s.ops
    (encode u, encode o)
  let (dc, decoMemo, _) := s.decoMemo.get (s.decoGen, g) fun _ => encode (lowerDecos g s.decos)
  let (tl, tileMemo, _) := s.tileMemo.get (s.tiles, s.shift, g) fun _ =>
    encode (lowerTiles g s.tiles s.shift.1 s.shift.2)
  let (im, imageMemo, _) := s.imageMemo.get (s.imgGen, g, v.gen, s.clear) fun _ =>
    encode (lowerImages g v s.clear s.images)
  let b := ch.1 ++ tl ++ dc ++ im ++ ch.2
  let b := b ++ encode (lowerCursor g s.cell s.point s.cursorColor)
  let lowered := if hit then s.lowered else s.lowered + 1
  (b, { s with chromeMemo, decoMemo, tileMemo, imageMemo, lowered })

end Store

/-- `b` with its pixel chrome, its tiles and its cursor kept in the store `r` (`Store.push` and the
other changes of `Store`): what the native backend lowers at the end of each frame. A glyph face
also goes to `b` (its font is native) and is noted in the store. -/
def withStore (r : IO.Ref Store) (b : Backend) : Backend :=
  let st (f : Store → Store) : IO Unit := r.modify f
  { b with
    chromeClear := st (·.chromeClear)
    chromeStats := do let s ← r.get; return (s.ops.size, s.pool, s.dropped)
    drawUiText := fun x y t size col wt => st (·.push (.text x y t size wt col))
    drawRectPx := fun x y w h col => st (·.push (.fill x y w h 0 col))
    drawRoundRectPx := fun x y w h rad col => st (·.push (.fill x y w h rad col))
    strokeRectPx := fun x y w h rad t col => st (·.push (.stroke x y w h rad t col))
    drawLinePx := fun x0 y0 x1 y1 t col => st (·.push (.line x0 y0 x1 y1 t col))
    drawIcon := fun cp x y size col => st (·.push (.icon cp x y size col))
    clipPx := fun x y w h => st (·.push (.clip x y w h))
    unclipPx := st (·.push .unclip)
    chromeTilesMark := st (·.push .tiles)
    shadowPx := fun x y w h rad bl col => st (·.push (.shadow x y w h rad bl col))
    drawImagePx := fun p x y w h => st (·.push (.image p x y w h))
    drawBitmapSub := fun k x y col => st (·.push (.mask k x y col))
    drawSegSub := fun x0 y0 x1 y1 t col => st (·.push (.seg x0 y0 x1 y1 t col))
    drawRuleSub := fun x y w h col => st (·.push (.rule x y w h col))
    drawGlyphSub := fun x y ch face size m col => st (·.push (.glyph x y ch.toNat face size m col))
    drawTileSub := fun c rw cs rs x y => st (·.push (.tile c rw cs rs x y))
    shiftPx := fun dx dy => st (·.push (.shift dx dy))
    setTiles := fun ts => st ({ · with tiles := ts })
    drawCursor := fun c rw => st ({ · with cell := some (c, rw) })
    drawCursorPt := fun x y => st ({ · with point := some (x, y) })
    glyphFace := fun f p => do
      b.glyphFace f p
      if 3 ≤ f ∧ f < 32 then
        let bit : UInt32 := 1 <<< f.toUInt32
        st fun s => { s with faces := if p.isEmpty then s.faces &&& ~~~bit else s.faces ||| bit } }

end IdeilGui.Lower
