/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import IdeilGui.CacheState

/-!
# The font files that stay open (`ideil-native-test`)

`c/ideil_gui_ct.m` keeps an opened font file for the glyphs after the first one. The checks draw
glyphs through the entry points of the app, the setter of font 2 (`ideil_gui_icons_load`) and the
rasterizer (`ideil_gui_glyph_raster`), and compare their bytes:

1. another file for the font: the next glyph, of the same size and weight, is that of the new file;
   the first file again gives the first glyph again;
2. regular and bold, and two sizes, asked in turn, are each the same as before;
3. more sizes than the code keeps open: the first size is drawn again with the same bytes;
4. no file: the font gives no glyph, also at a size that was open.
-/

namespace FontFilesTest

open IdeilGui.CacheState

/-- Font 2 is the file at `path`; the result is 0 when there is no such file. -/
@[extern "ideil_gui_icons_load"] opaque setFont (path : @& String) : IO UInt8
/-- The glyphs of the requests, as `IdeilGui.CacheNative.rlGlyphRaster` gives them. -/
@[extern "ideil_gui_glyph_raster"] opaque raster (req : @& ByteArray) : IO ByteArray

/-- The bytes of `g` in font 2 at `size` pixels and `weight`. -/
def glyph (size : Nat := 24) (weight : Nat := 400) : IO ByteArray :=
  raster (rasterReq #[{ cp := 'g'.toNat.toUInt32, size, k := 1, weight, fid := 2 }])

/-- Whether the font has the glyph and its picture is not blank: the first and the last word of
the numbers before the picture. -/
def drawn (b : ByteArray) : Bool := wordAt b 0 == 1 && wordAt b 24 != 0

/-- Runs the checks. -/
def run (ck : String → Bool → String → IO Unit) : IO Unit := do
  let menlo := "/System/Library/Fonts/Menlo.ttc"
  let other := "/System/Library/Fonts/SFNSMono.ttf"
  ck "font files: the two fonts of the check are there"
    ((← setFont other) != 0 && (← setFont menlo) != 0) ""
  let first ← glyph
  ck "font files: a glyph is drawn" (drawn first) s!"{first.size} bytes"
  discard <| setFont other
  let second ← glyph
  ck "font files: another file is used from the next glyph on" (drawn second && second != first)
    s!"{first.size} and {second.size} bytes"
  discard <| setFont menlo
  ck "font files: the first file again gives the same glyph" ((← glyph) == first) ""
  let bold ← glyph (weight := 700)
  let large ← glyph (size := 25)
  ck "font files: regular, bold and another size are three glyphs"
    (drawn bold && drawn large && bold != first && large != first && bold != large) ""
  ck "font files: each of them in turn is the same as before"
    ((← glyph) == first && (← glyph (weight := 700)) == bold && (← glyph (size := 25)) == large &&
      (← glyph) == first) ""
  for size in [30:130] do discard <| glyph size
  ck "font files: the same glyph after a hundred other sizes" ((← glyph) == first) ""
  discard <| setFont ""
  ck "font files: without a file the font has no glyph" (!drawn (← glyph)) ""

end FontFilesTest
