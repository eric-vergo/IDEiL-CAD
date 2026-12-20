/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/

/-!
# Texture commands

Pure. The GUI's caches (`IdeilGui.Atlas`, `IdeilGui.MaskStore`) are in Lean, and the textures are
native (`c/ideil_r.h`). A cache decides what to make, fill and free. It writes each decision as a
command. The native side (`ideil_gui_tex_run` in `c/ideil_gui_imgmem.c`) carries out the commands
in order. It does not decide anything itself.

A command is a run of 32-bit words, least significant byte first, with its opcode first (`new` 1,
`update` 2, `free` 3, `filter` 4, `clamp` 5, `flush` 6, `target` 7). A command that has bytes
(`new`, `update`) has the count of the bytes, then the bytes, with zeros to the next whole word. A
command that names an id outside 2 to `maxId` does nothing.

Lean names each texture with an id (`Ids`). The native side keeps the table from an id to its
texture, and the frame's primitives name a texture by its id (`IdeilGui.Prim.quad`). The id
`canvasId` names the cell canvas, which the native side makes itself; `Ids` never gives it out.

## Main definitions

* `Cmds` and its commands: `new`, `update`, `free`, `filter`, `clamp`, `flush`, `target`.
* `Ids`: the free texture ids.
* `canvasId`: the id of the cell canvas.
-/

namespace IdeilGui.TexCmd

/-- The texel format of 8-bit red, green, blue and alpha (`IDEIL_R_RGBA8`). -/
def rgba8 : UInt32 := 0

/-- The texel format of 8-bit gray and alpha (`IDEIL_R_GRAY_ALPHA`). -/
def grayAlpha : UInt32 := 1

/-- Sampling by the nearest texel (`IDEIL_R_POINT`). -/
def point : UInt32 := 0

/-- Bilinear sampling (`IDEIL_R_BILINEAR`). -/
def bilinear : UInt32 := 1

/-- Trilinear sampling, with mipmaps that the native side makes once (`IDEIL_R_TRILINEAR`). -/
def trilinear : UInt32 := 2

/-- The largest texture id. The native table has the ids 2 to `maxId`; 0 names no texture and 1
is `canvasId`. -/
def maxId : UInt32 := 4095

/-- The id of the cell canvas (`g_canvas` of `c/ideil_gui.h`). The native side makes this texture
itself, and the texture table does not hold it. -/
def canvasId : UInt32 := 1

/-- A list of commands, as the bytes that the native side reads. -/
structure Cmds where
  /-- The words of the commands so far. -/
  bytes : ByteArray := ByteArray.empty
deriving Inhabited

namespace Cmds

/-- `c` with the word `w` added, least significant byte first. -/
def word (c : Cmds) (w : UInt32) : Cmds :=
  ⟨((((c.bytes.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push
    (w >>> 24).toUInt8)⟩

/-- `c` with the count of the bytes of `b`, then `b`, then zeros to the next whole word. -/
def blob (c : Cmds) (b : ByteArray) : Cmds := Id.run do
  let mut out := (c.word b.size.toUInt32).bytes ++ b
  for _ in [0:(4 - b.size % 4) % 4] do
    out := out.push 0
  return ⟨out⟩

/-- The texture `id` made new, `w × h` texels of format `fmt`, filled from `px` (rows from the
top), in place of the texture that `id` had. When `px` is empty, every texel is zero. When `px` has
fewer bytes than the texels need, or the native side cannot make the texture, `id` has no texture,
and `IdeilGui.CacheNative.rlTexRun` gives `id` back among the ids that it could not make. -/
def new (c : Cmds) (id w h fmt : UInt32) (px : ByteArray) : Cmds :=
  ((((c.word 1).word id).word w).word h |>.word fmt).blob px

/-- The texels (`x`, `y`, `w`, `h`) of texture `id` replaced by `px` (its format, rows from the
top). When `px` has fewer bytes than the texels need, nothing changes. -/
def update (c : Cmds) (id x y w h : UInt32) (px : ByteArray) : Cmds :=
  (((((c.word 2).word id).word x).word y).word w |>.word h).blob px

/-- Texture `id` freed: the native table holds no texture for `id` after it. -/
def free (c : Cmds) (id : UInt32) : Cmds := (c.word 3).word id

/-- Texture `id` sampled by filter `f` (`point`, `bilinear`, `trilinear`). -/
def filter (c : Cmds) (id f : UInt32) : Cmds := ((c.word 4).word id).word f

/-- The edges of texture `id` clamped. -/
def clamp (c : Cmds) (id : UInt32) : Cmds := (c.word 5).word id

/-- The queued draws sent to the GPU. A texture that a queued draw uses can be freed after it. -/
def flush (c : Cmds) : Cmds := c.word 6

/-- The texture `id` made new as a 3D target of `w × h` texels (RGBA8), in place of the texture
that `id` had: the 3D pass draws into it (`IdeilGui.Pass3D.Draw.target`), and a frame shows it
as any texture, by a quad. Its texels are undefined until the first draw. When the native side
cannot make it, `id` has no texture, and `IdeilGui.CacheNative.rlTexRun` gives `id` back among
the ids that it could not make. It is freed by `free`, as any texture. -/
def target (c : Cmds) (id w h : UInt32) : Cmds := (((c.word 7).word id).word w).word h

end Cmds

/-- The texture ids that are free: those below `next` that were given back, and every id from
`next` to `maxId`. The ids start after `canvasId`. -/
structure Ids where
  /-- The lowest id never taken. -/
  next : UInt32 := canvasId + 1
  /-- The ids given back. -/
  free : List UInt32 := []
deriving Inhabited

namespace Ids

/-- A free id, and the ids without it: the id given back last, else `next`. The result is `none`
when every id from `canvasId + 1` (2) to `maxId` is in use. -/
def take (s : Ids) : Option UInt32 × Ids :=
  match s.free with
  | i :: rest => (some i, { s with free := rest })
  | [] => if s.next ≤ maxId then (some s.next, { s with next := s.next + 1 }) else (none, s)

/-- The ids with `i` given back. The ids 0 and `canvasId` are not given back. -/
def give (s : Ids) (i : UInt32) : Ids :=
  if i == 0 || i == canvasId then s else { s with free := i :: s.free }

end Ids

end IdeilGui.TexCmd
