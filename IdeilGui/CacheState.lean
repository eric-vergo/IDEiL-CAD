/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import IdeilGui.Atlas
import IdeilGui.MaskStore
import IdeilGui.TexCmd

/-!
# The texture caches' state

Pure. The caches of the window (`IdeilGui.Caches`) as one value: the glyph atlas
(`IdeilGui.Atlas`), the store of the formulas' masks and the store of the pictures
(`IdeilGui.MaskStore`), the texture ids that they share (`IdeilGui.TexCmd.Ids`), and the text
metrics that CoreText gave. Each change here gives the new state and the texture commands that
carry it out on the native side.

The lowering of a frame (`IdeilGui.Lower`) reads only the `View` of the state: the glyph table,
the text metrics, the texture of each mask and picture, and a generation. Each change of the view
makes a new generation, so a frame that was lowered for an older generation is lowered again. A
use of a mask or a picture (`State.touch`) changes the order of eviction only, not the view.

## Main definitions

* `Req`: a glyph that the lowering needs, and its key in the table.
* `View`: what the lowering reads.
* `State`: the caches. Its constructor is private, so outside this module a state is made only by
  the operations below.
* `State.glyphs`: rasterized glyphs put in the atlas (`addRasters`); `State.clearAtlas`.
* `State.maskPut`, `State.picturePut`: a mask or a picture put, and the textures that its store
  dropped freed (`State.freeDropped`).
* `State.targetPut`, `State.pictureDrop`: a 3D target put among the pictures, and a picture let go.
* `State.metricsPut`, `State.setMono`, `State.setIcons`: the text metrics and the fonts in the view.
* `State.touch`, `State.touchAll`, `State.maskHas`, `State.pictureHas`, `State.maskNoBytes`:
  changes of the stores that leave the view as it is.
* `Op`, `OpGet`: the operations as plain data; `run`, `runGet`: the interpreters, the only changes
  of the caches of the window (`IdeilGui.Caches`), each proved to keep the view or make its
  generation larger (`IdeilProofs.Gui.Caches.run_view`, `runGet_view`).
-/

namespace IdeilGui.CacheState

open IdeilGui.TexCmd

/-- A glyph that the lowering needs: code point `cp` of font `fid` (0 the UI font, 1 the editor's,
2 the Codicons, 3 to 31 the glyph faces) at `size` device pixels per em (quarter pixels for the
glyph faces), rasterized at `k` device pixels per point, at `weight`. -/
structure Req where
  /-- The code point. -/
  cp : UInt32
  /-- The size: device pixels per em, or quarter pixels for a glyph face. -/
  size : Nat
  /-- Device pixels per point of the raster. -/
  k : Float32
  /-- The weight (400 regular, 700 bold). -/
  weight : Nat
  /-- The font. -/
  fid : Nat
deriving Inhabited

/-- The weight class of a key: 0 below 500, 1 below 650, else 2. -/
def weightClass (w : Nat) : Nat := if w ≥ 650 then 2 else if w ≥ 500 then 1 else 0

/-- The key of the glyph table for `r`, without its code point: the size, the weight class and
the font in one word. -/
def Req.key (r : Req) : UInt32 := ((r.size * 4 + weightClass r.weight) * 32 + r.fid).toUInt32

/-- The em of the raster of `r` in points: its size (a quarter of it for a glyph face) over `k`. -/
def Req.pt (r : Req) : Float32 :=
  (if r.fid ≥ 3 then r.size.toFloat32 / 4 else r.size.toFloat32) / r.k

/-- The key of `r` in the glyph table (`Atlas.keyOf`). -/
def Req.tableKey (r : Req) : UInt64 := Atlas.keyOf r.cp r.key

/-- The numbers of the editor font: its em in canvas pixels, and the height of its line box and
its ascent there (the bits of 32-bit floats). -/
structure Mono where
  /-- The em in canvas pixels (0: no editor font yet). -/
  em : Nat := 0
  /-- The height of the line box. -/
  box : Float32 := 0
  /-- The ascent. -/
  asc : Float32 := 0
deriving Inhabited

/-- What the lowering of a frame reads of the caches. -/
structure View where
  /-- The glyph table (`Atlas.Cache.table`). -/
  glyphs : Std.TreeMap UInt64 Atlas.Glyph := {}
  /-- `(size <<< 32) ||| weight` ↦ the line box and the ascent of the UI text at that em and
  weight (a weight of 1000 or more: the editor font). -/
  metrics : Std.TreeMap UInt64 (Float32 × Float32) := {}
  /-- Mask key ↦ its texture id, width and height. -/
  masks : Std.TreeMap String (UInt32 × Nat × Nat) := {}
  /-- Picture key or path ↦ its texture id, width and height (0 × 0 when it did not decode). -/
  pictures : Std.TreeMap String (UInt32 × Nat × Nat) := {}
  /-- The editor font. -/
  mono : Mono := {}
  /-- The Codicons font is loaded. -/
  icons : Bool := false
  /-- Changes at each change of the other fields. -/
  gen : Nat := 0
deriving Inhabited

/-- The glyph of `r`; the default glyph (no page, advance -1) when the table does not hold it. -/
def View.glyph (v : View) (r : Req) : Atlas.Glyph := v.glyphs[r.tableKey]?.getD {}

/-- The key of the text metrics of em `size` and `weight`. -/
def metricKey (size weight : Nat) : UInt64 := size.toUInt64 <<< 32 ||| weight.toUInt64

/-- The caches, with the texture ids they share. The constructor is private: outside this module a
state is the empty one (`{}`) or the result of the operations below, so every change of the caches
goes through them, and each of them changes the view only in a new generation
(`IdeilProofs.Gui.Caches`). -/
structure State where
  private mk ::
  /-- The glyph atlas. -/
  atlas : Atlas.Cache := {}
  /-- The masks of the formulas. -/
  masks : MaskStore.Store := {}
  /-- The pictures of the image tabs and of the chrome, by key or path. -/
  pictures : MaskStore.Store := MaskStore.pictures
  /-- The free texture ids. -/
  ids : Ids := {}
  /-- What the lowering reads. -/
  view : View := {}
deriving Inhabited

/-- The empty caches. -/
instance : EmptyCollection State := ⟨{}⟩

/-- The 32-bit word at byte `i` of `b`, least significant byte first (0 past the end). -/
def wordAt (b : ByteArray) (i : Nat) : UInt32 :=
  (b.get! i).toUInt32 ||| (b.get! (i + 1)).toUInt32 <<< 8 ||| (b.get! (i + 2)).toUInt32 <<< 16 |||
    (b.get! (i + 3)).toUInt32 <<< 24

/-- A 32-bit word read as a signed number. -/
def signed (w : UInt32) : Int := if w < 0x80000000 then w.toNat else (w.toNat : Int) - 2 ^ 32

/-- `v` changed by `f`, in a new generation. -/
def View.bump (v : View) (f : View → View) : View := { f v with gen := v.gen + 1 }

/-- `s` with the textures that its stores dropped freed: their commands added to `cmds`, their ids
given back and their keys taken out of the view, the masks first, one new generation for each. -/
def State.freeDropped (s : State) (cmds : Cmds) : State × Cmds :=
  let (fm, masks) := s.masks.takeFreed
  let (fp, pictures) := s.pictures.takeFreed
  let freed := fm ++ fp
  let view := fm.foldl (init := s.view) fun v (_, k) =>
    v.bump fun v => { v with masks := v.masks.erase k }
  let view := fp.foldl (init := view) fun v (_, k) =>
    v.bump fun v => { v with pictures := v.pictures.erase k }
  ({ s with masks, pictures, view, ids := freed.foldl (fun ids (i, _) => ids.give i) s.ids },
    freed.foldl (fun cmds (i, _) => cmds.free i) cmds)

/-- `s` with the picture `img` (as `rlImageDecode` gives it; empty when it did not decode) put under
`key`, sampled by `filter`, and the commands. The key gets a texture id also when the picture did
not decode: the lowering then draws nothing for it, and Lean does not decode it again. -/
def State.picturePut (s : State) (key : String) (img : ByteArray) (filter : UInt32 := bilinear) :
    State × Cmds :=
  let (id?, ids) := s.ids.take
  let id := id?.getD 0
  let (w, h) := if img.size < 8 then (0, 0) else ((wordAt img 0).toNat, (wordAt img 4).toNat)
  let pictures := s.pictures.put key 0 (id != 0) id
  if pictures.refused != s.pictures.refused then ({ s with pictures }, {}) else
  let (s, cmds) := State.freeDropped { s with pictures, ids } {}
  let cmds :=
    if img.size < 8 then cmds
    else ((cmds.new id w.toUInt32 h.toUInt32 rgba8 (img.extract 8 img.size)).filter id filter).clamp
      id
  ({ s with view := s.view.bump fun v => { v with pictures := v.pictures.insert key (id, w, h) } },
    cmds)

/-- `s` with a 3D target of `w × h` texels put among the pictures under `key`, the commands that
make it (`TexCmd.Cmds.target`), and its texture id (0 when the store refused the key or no id was
free). The 3D pass draws into it (`IdeilGui.Pass3D.Draw.target`), and a frame shows it as any
picture of the store, by its key. A target held under `key` already is let go first, with its
texture. -/
def State.targetPut (s : State) (key : String) (w h : Nat) : State × Cmds × UInt32 :=
  let (id?, ids) := s.ids.take
  let id := id?.getD 0
  let pictures := s.pictures.put key 0 (id != 0 && w > 0 && h > 0) id
  if pictures.refused != s.pictures.refused then ({ s with pictures }, {}, 0) else
  let (s, cmds) := State.freeDropped { s with pictures, ids } {}
  ({ s with view := s.view.bump fun v => { v with pictures := v.pictures.insert key (id, w, h) } },
    cmds.target id w.toUInt32 h.toUInt32, id)

/-- `s` with the picture `key` let go (a 3D target whose view closed), its texture freed, and the
commands. Nothing changes when the store does not hold `key`. -/
def State.pictureDrop (s : State) (key : String) : State × Cmds :=
  State.freeDropped { s with pictures := s.pictures.drop key } {}

/-- `s` with the RGBA pixels `px` (`w × h`) put as the mask `key` (`MaskStore.Store.put`), the
commands, and the texture id of the mask (0 when the store refused it). -/
def State.maskPut (s : State) (key : String) (px : ByteArray) (w h : Nat) : State × Cmds × UInt32 :=
  let n := w * h * 4
  let (id?, ids) := s.ids.take
  let id := id?.getD 0
  let masks := s.masks.put key n (px.size ≥ n && n > 0 && id != 0) id
  if masks.refused != s.masks.refused then ({ s with masks }, {}, 0) else
  let (s, cmds) := State.freeDropped { s with masks, ids } {}
  let px := if px.size == n then px else px.extract 0 n
  let cmds := (((cmds.new id w.toUInt32 h.toUInt32 rgba8 px).filter id bilinear).clamp id)
  ({ s with view := s.view.bump fun v => { v with masks := v.masks.insert key (id, w, h) } },
    cmds, id)

/-- The words of the requests `rs` for the native rasterizer (`IdeilGui.CacheNative.rlGlyphRaster`):
for each, the code point, its em in points and `k` (the bits of 32-bit floats), the weight and
the font. -/
def rasterReq (rs : Array Req) : ByteArray :=
  rs.foldl (init := ByteArray.emptyWithCapacity (20 * rs.size)) fun b r =>
    ([r.cp, r.pt.toBits, r.k.toBits, r.weight.toUInt32, r.fid.toUInt32] : List UInt32).foldl
      (fun (b : ByteArray) (w : UInt32) =>
        (((b.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push
        (w >>> 24).toUInt8) b

/-- The atlas `atlas` and the texture ids `ids` with the glyphs `rs` added (`Atlas.Cache.add`), as
the native rasterizer gave them in `out` (for each request: whether a font has it, the advance's
bits, the width, the height, the signed offsets of the bitmap, the count of the bytes of the mask
(`w × h`, or 0 for a blank glyph), then those bytes and zeros to a whole word), and the commands. A
request that the table holds already, or that `out` does not cover, changes nothing. -/
def addRasters (atlas : Atlas.Cache) (ids : Ids) (rs : Array Req) (out : ByteArray) :
    Atlas.Cache × Ids × Cmds := Id.run do
  let mut atlas := atlas
  let mut ids := ids
  let mut cmds : Cmds := {}
  let mut i := 0
  for r in rs do
    if i + 28 > out.size then break
    let w (j : Nat) := wordAt out (i + 4 * j)
    let n := (w 6).toNat
    let ras : Atlas.Raster :=
      { ok := w 0 != 0, adv := w 1, w := (w 2).toNat, h := (w 3).toNat, ox := signed (w 4),
        oy := signed (w 5), mask := out.extract (i + 28) (i + 28 + n) }
    i := i + 28 + (n + 3) / 4 * 4
    if atlas.table.contains r.tableKey then continue
    let (a, d, c) := atlas.add r.cp r.key ras ids
    cmds := ⟨cmds.bytes ++ c.bytes⟩
    atlas := a
    ids := d
  return (atlas, ids, cmds)

/-- `s` with the glyphs `rs` put in the atlas, as the native rasterizer gave them in `out`
(`addRasters`), and the commands. The view takes the atlas's table in a new generation. -/
def State.glyphs (s : State) (rs : Array Req) (out : ByteArray) : State × Cmds :=
  let (atlas, ids, cmds) := addRasters s.atlas s.ids rs out
  ({ s with atlas, ids, view := s.view.bump fun v => { v with glyphs := atlas.table } }, cmds)

/-- `s` with the atlas emptied (a glyph face changed), and the commands. -/
def State.clearAtlas (s : State) : State × Cmds :=
  let (atlas, ids, cmds) := s.atlas.clear s.ids
  ({ s with atlas, ids, view := s.view.bump fun v => { v with glyphs := atlas.table } }, cmds)

/-- `s` with the text metrics of the (em, weight) pairs `ks` in the view, as CoreText gave them in
`out` (for each pair, the line box and the ascent in points, the bits of two 32-bit floats), in a
new generation. -/
def State.metricsPut (s : State) (ks : Array (Nat × Nat)) (out : ByteArray) : State :=
  { s with view := s.view.bump fun v => { v with metrics := Id.run do
      let mut m := v.metrics
      for i in [0:ks.size] do
        let (sz, wt) := ks[i]!
        m := m.insert (metricKey sz wt)
          (Float32.ofBits (wordAt out (8 * i)), Float32.ofBits (wordAt out (8 * i + 4)))
      return m } }

/-- `s` with the editor font's numbers `mono` in the view, in a new generation. -/
def State.setMono (s : State) (mono : Mono) : State :=
  { s with view := s.view.bump fun v => { v with mono } }

/-- `s` with the view's mark of the Codicons font set to `ok`, in a new generation. -/
def State.setIcons (s : State) (ok : Bool) : State :=
  { s with view := s.view.bump fun v => { v with icons := ok } }

/-- `s` with the mask `key` held without bytes (its texture could not be made:
`MaskStore.Store.noBytes`). The view does not change. -/
def State.maskNoBytes (s : State) (key : String) : State :=
  { s with masks := s.masks.noBytes key }

/-- True if the mask store of `s` holds `key`, and `s` with the use noted (`MaskStore.Store.has`).
The view does not change. -/
def State.maskHas (s : State) (key : String) : Bool × State :=
  let (b, masks) := s.masks.has key
  (b, { s with masks })

/-- True if the picture store of `s` holds `key`, and `s` with the use noted. The view does not
change. -/
def State.pictureHas (s : State) (key : String) : Bool × State :=
  let (b, pictures) := s.pictures.has key
  (b, { s with pictures })

/-- `s` with a use of the mask `key` (`picture` false) or of the picture `key` noted. The view
does not change. -/
def State.touch (s : State) (picture : Bool) (key : String) : State :=
  if picture then { s with pictures := s.pictures.touch key }
  else { s with masks := s.masks.touch key }

/-- `s` with a use of each mask (`false`) and picture (`true`) of `uses` noted, in their order
(`State.touch`). The view does not change. -/
def State.touchAll (s : State) (uses : Array (Bool × String)) : State :=
  uses.foldl (fun s (p, k) => s.touch p k) s

/-! ### The operations as data

Every change of the caches of the window is a value of `Op` or `OpGet`, carried out by `run` or
`runGet`. The fields of their constructors are plain data: no state and no function, so an
operation cannot carry an older state back into the caches. -/

/-- A change of the caches that gives no value: one constructor per operation of `State` that
returns only the new state, with that operation's arguments other than the state. -/
inductive Op where
  /-- `State.metricsPut`: the text metrics of the pairs `ks`, as CoreText gave them in `out`. -/
  | metricsPut (ks : Array (Nat × Nat)) (out : ByteArray)
  /-- `State.setMono`: the editor font's numbers. -/
  | setMono (mono : Mono)
  /-- `State.setIcons`: whether the Codicons font is loaded. -/
  | setIcons (ok : Bool)
  /-- `State.maskNoBytes`: the mask `key` held without bytes. -/
  | maskNoBytes (key : String)
  /-- `State.touch`: a use of the mask (`picture` false) or picture `key`. -/
  | touch (picture : Bool) (key : String)
  /-- `State.touchAll`: the uses `uses`, in their order. -/
  | touchAll (uses : Array (Bool × String))

/-- A change of the caches that gives a value of type `α` beside the new state: one constructor
per operation of `State` that returns a value, with that operation's arguments other than the
state. -/
inductive OpGet : Type → Type where
  /-- `State.glyphs`: the glyphs `rs` placed, as the native rasterizer gave them in `out`; the
  commands. -/
  | glyphs (rs : Array Req) (out : ByteArray) : OpGet Cmds
  /-- `State.clearAtlas`: the atlas emptied; the commands. -/
  | clearAtlas : OpGet Cmds
  /-- `State.freeDropped`: the textures that the stores dropped freed; `cmds` with their
  commands. -/
  | freeDropped (cmds : Cmds) : OpGet Cmds
  /-- `State.picturePut`: the picture `img` put under `key`, sampled by `filter`; the
  commands. -/
  | picturePut (key : String) (img : ByteArray) (filter : UInt32) : OpGet Cmds
  /-- `State.maskPut`: the pixels `px` (`w × h`) put as the mask `key`; the commands and the
  texture id. -/
  | maskPut (key : String) (px : ByteArray) (w h : Nat) : OpGet (Cmds × UInt32)
  /-- `State.targetPut`: a 3D target of `w × h` texels put under `key`; the commands and the
  texture id. -/
  | targetPut (key : String) (w h : Nat) : OpGet (Cmds × UInt32)
  /-- `State.pictureDrop`: the picture `key` let go; the commands. -/
  | pictureDrop (key : String) : OpGet Cmds
  /-- `State.maskHas`: whether the mask store holds `key`, the use noted. -/
  | maskHas (key : String) : OpGet Bool
  /-- `State.pictureHas`: whether the picture store holds `key`, the use noted. -/
  | pictureHas (key : String) : OpGet Bool

/-- `s` changed by the operation `op` (the operation of `State` that `op` names, with its
arguments). The reference of the caches of the window (`IdeilGui.Caches`) is written only with
`ST.Ref.modify` and `run op`, or with `ST.Ref.modifyGet` and `runGet op`. It is inlined, so a write
with a known operation compiles to that operation's call, with no value of `Op` made. -/
@[inline]
def run : Op → State → State
  | .metricsPut ks out, s => s.metricsPut ks out
  | .setMono mono, s => s.setMono mono
  | .setIcons ok, s => s.setIcons ok
  | .maskNoBytes key, s => s.maskNoBytes key
  | .touch picture key, s => s.touch picture key
  | .touchAll uses, s => s.touchAll uses

/-- The value that the operation `op` gives, and `s` changed by it (the operation of `State` that
`op` names, with its arguments), in the order of `ST.Ref.modifyGet`. -/
@[inline]
def runGet {α : Type} : OpGet α → State → α × State
  | .glyphs rs out, s => let (s, cmds) := s.glyphs rs out; (cmds, s)
  | .clearAtlas, s => let (s, cmds) := s.clearAtlas; (cmds, s)
  | .freeDropped cmds, s => let (s, cmds) := s.freeDropped cmds; (cmds, s)
  | .picturePut key img filter, s => let (s, cmds) := s.picturePut key img filter; (cmds, s)
  | .maskPut key px w h, s => let (s, cmds, id) := s.maskPut key px w h; ((cmds, id), s)
  | .targetPut key w h, s => let (s, cmds, id) := s.targetPut key w h; ((cmds, id), s)
  | .pictureDrop key, s => let (s, cmds) := s.pictureDrop key; (cmds, s)
  | .maskHas key, s => s.maskHas key
  | .pictureHas key, s => s.pictureHas key

end IdeilGui.CacheState
