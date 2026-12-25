/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean
import IdeilGui.Render
import IdeilGui.Stub
import Ideil.UI.TexMath
import LeanTests.Support.Check

/-!
# The sub-point primitive

Run from `LeanTests/Gui.lean`'s `main`. The sub-point chrome ops (`ChromeOp.rule`, `glyph`,
`tile`, `shift`; coordinates in hundredths of a point, signed) and `ChromeOp.translate`:

1. **The stub's calls** (`stubCalls`): each op reaches the backend with its exact coordinates,
   negative ones included; a `shift` of a whole-point op becomes `ui shift` before it, a `shift` of
   a sub-point op moves its fields; a frame of these ops is planned and drawn like any chrome.
2. **Translate, per constructor** (`translateEach`): one sample of every constructor of
   `ChromeOp`, their number read from the environment when this file is compiled
   (`chromeOpCtorCount`), so a constructor added later fails here until it has a sample and an
   expectation; for each, a whole-point move, a move wholly outside the window, one partly outside,
   and a half-point move.
3. **Bounds and the display list** (`displayList`): `ChromeOp.bounds`, `subWord`, and a TeX
   fraction's display list (two glyphs and the bar, a mirrored glyph, a dashed rule as dashes)
   expressed in these ops, as the editor back end for LeAnTeX maps one.
4. **The terminal** (`terminal`): a screen's chrome, sub-point ops included, leaves the cell diff
   unchanged.
5. **The 32-bit limits** (`limits`): a sub-point coordinate past what the back end's signed 32-bit
   words hold never wraps back into the window: `ChromeOp.fitSub` at the bound and one past it, a
   rule cut to it, `subWord` held at the word's ends, and a glyph millions of points away (where a
   kern or a raise of millions of em would put it, and where a formula's kern back does put it)
   drawn through `drawChrome` without that glyph; the layout cuts a kern forward to
   `TexMath.maxSizeEm` and rejects such a raise as too large.
-/

namespace LeanTests.SubPoint

open LeanTests.Support (Check)
open Ideil.Term IdeilGui

open Lean Elab Term in
/-- The number of `ChromeOp`'s constructors, read from the environment when this file is
compiled. -/
elab "chromeOpCtorCount" : term => do
  let some (.inductInfo i) := (← getEnv).find? ``Ideil.Term.ChromeOp
    | throwError "ChromeOp is not an inductive type"
  return mkNatLit i.ctors.length

/-- The constructor of an op, by name. The match has no wildcard: a new constructor stops this file
compiling until it is named here. -/
def ctorName : ChromeOp → String
  | .rect .. => "rect" | .stroke .. => "stroke" | .line .. => "line" | .text .. => "text"
  | .icon .. => "icon" | .clip .. => "clip" | .unclip => "unclip" | .tiles => "tiles"
  | .shadow .. => "shadow" | .image .. => "image" | .rule .. => "rule" | .glyph .. => "glyph"
  | .tile .. => "tile" | .shift .. => "shift" | .bitmap .. => "bitmap"
  | .seg .. => "seg"

/-- A colour for the samples. -/
def red : Color := .rgb 200 30 40

/-- The log of `ops` drawn on a fresh stub backend through `Render.drawChrome`. -/
def drawLog (ops : Array ChromeOp) : IO (Array String) := do
  let r ← Stub.new 80 24
  let b := Stub.backend r
  for op in ops do drawChrome b op
  Stub.take r

/-! ## 1. The stub's calls -/

/-- Each sub-point op as the stub logs it. -/
def stubCalls (check : Check) : IO Unit := do
  let l ← drawLog #[.rule (-150) 2050 300 7 red]
  check "stub: a rule keeps its signed hundredths" (l == #["ui rule -150 2050 300 7 c81e28ff"])
    s!"{l}"
  let l ← drawLog #[.seg (-50) 125 310 (-7) red 150, .shift 50 (-100) (.seg 0 125 100 125 red)]
  check "stub: a line keeps its signed hundredths and moves in its fields"
    (l == #["ui seg -50 125 310 -7 t150 c81e28ff", "ui seg 50 25 150 25 t100 c81e28ff"]) s!"{l}"
  let l ← drawLog #[.glyph 1234 (-56) 'x' 5 1452 red, .glyph 10 20 'b' 3 1000 red true 128]
  check "stub: glyphs with face, size, mirror and alpha"
    (l == #["ui glyph 1234 -56 78 f5 s1452 c81e28ff", "ui glyph 10 20 62 f3 s1000 c81e2880 mirror"])
    s!"{l}"
  let l ← drawLog #[.tile 2 3 40 10 25050 (-50)]
  check "stub: a tile at a sub-point origin" (l == #["ui tile 2 3 40 10 25050 -50"]) s!"{l}"
  let l ← drawLog #[.shift 50 (-25) (.rect 10 20 30 40 red)]
  check "stub: a shifted whole-point op is `ui shift` then the op"
    (l == #["ui shift 50 -25", "ui rect 10 20 30 40 c81e28ff"]) s!"{l}"
  let l ← drawLog #[.shift 50 (-25) (.shift 50 0 (.text 1 2 "ab" 13 red))]
  check "stub: shifts add up" (l == #["ui shift 100 -25", "ui text 1 2 13 400 c81e28ff \"ab\""])
    s!"{l}"
  let l ← drawLog #[.shift 50 50 (.rule 0 0 100 100 red), .shift 0 (-100) (.tile 0 0 1 1 0 0)]
  check "stub: a shifted sub-point op moves in its fields"
    (l == #["ui rule 50 50 100 100 c81e28ff", "ui tile 0 0 1 1 0 -100"]) s!"{l}"
  let l ← drawLog #[.shift (-10000) 0 (.rule 0 0 100 100 red), .shift (-1000) 0 (.clip 5 5 20 20)]
  check "stub: a shifted rule wholly outside is not drawn; a shifted clip is moved and cut"
    (l == #["ui clip 0 5 15 20"]) s!"{l}"
  let r ← Stub.new 80 24
  (Stub.backend r).glyphFace 7 "/fonts/KaTeX_Main-Regular.ttf"
  let l ← Stub.take r
  check "stub: a glyph face's font file" (l == #["glyph face 7 /fonts/KaTeX_Main-Regular.ttf"])
    s!"{l}"
  -- a whole frame: the chrome is planned and sent like any other
  let scr : Screen := { Screen.blank 4 2 with
    chrome := #[.rect 0 0 10 10 red, .tiles, .tile 0 0 4 2 50 50, .rule 100 200 300 4 red] }
  let r ← Stub.new 4 2
  let _ ← IdeilGui.frame (Stub.backend r) none scr
  let l ← Stub.take r
  let ui := l.filter (·.startsWith "ui ")
  check "stub: a frame sends the sub-point ops in order"
    (ui == #["ui clear", "ui rect 0 0 10 10 c81e28ff", "ui tiles-here", "ui tile 0 0 4 2 50 50",
      "ui rule 100 200 300 4 c81e28ff"]) s!"{ui}"
  let scr2 := { scr with chrome := scr.chrome.push (.glyph 0 0 'a' 0 1200 red) }
  let p := IdeilGui.plan (some scr) scr2
  check "stub: a changed sub-point op resends the chrome"
    (p.any (· == .chromeClear) && p.any (· == .chrome (.glyph 0 0 'a' 0 1200 red))) s!"{repr p}"
  check "stub: an unchanged frame sends no chrome"
    (!(IdeilGui.plan (some scr) scr).any (· == .chromeClear)) ""
  check "stub: the sample hook is off by default"
    (!(← IdeilGui.subPointSampleOn) && (IdeilGui.withSample false scr).chrome == scr.chrome &&
      IdeilGui.subPointSample.all (·.bounds.all fun (_, _, x1, y1) => x1 > 0 && y1 > 0)) ""

/-! ## 2. Translate, per constructor -/

/-- One sample of every constructor (`translateEach` checks that there is one of each). -/
def samples : Array ChromeOp := #[
  .rect 10 20 30 40 red 4, .stroke 10 20 30 40 red 2 4, .line 10 20 50 20 red 2,
  .text 10 20 "abc" 13 red 600, .icon 0xea60 10 20 16 red, .clip 10 20 30 40, .unclip, .tiles,
  .shadow 10 20 30 40 red 6 8, .image "/logo.png" 10 20 30 40, .rule 1000 2000 3000 4 red,
  .glyph 1000 2000 'x' 3 1452 red, .tile 0 0 40 10 1000 2000, .shift 50 50 (.rect 10 20 30 40 red),
  .bitmap "p0123" 1000 2000 1500 700 red, .seg 1000 2000 5025 2050 red 150]

/-- What `translate 3 4` gives for a sample: the same op 3 points right and 4 down. -/
def movedBy34 : ChromeOp → Option ChromeOp
  | .rect x y w h c r a => some (.rect (x + 3) (y + 4) w h c r a)
  | .stroke x y w h c t r a => some (.stroke (x + 3) (y + 4) w h c t r a)
  | .line x0 y0 x1 y1 c t a => some (.line (x0 + 3) (y0 + 4) (x1 + 3) (y1 + 4) c t a)
  | .text x y s n c w a => some (.text (x + 3) (y + 4) s n c w a)
  | .icon cp x y n c a => some (.icon cp (x + 3) (y + 4) n c a)
  | .clip x y w h => some (.clip (x + 3) (y + 4) w h)
  | .unclip => some .unclip
  | .tiles => some .tiles
  | .shadow x y w h c r b a => some (.shadow (x + 3) (y + 4) w h c r b a)
  | .image p x y w h => some (.image p (x + 3) (y + 4) w h)
  | .rule x y w h c a => some (.rule (x + 300) (y + 400) w h c a)
  | .seg x0 y0 x1 y1 c t a =>
    some (.seg (x0 + 300) (y0 + 400) (x1 + 300) (y1 + 400) c t a)
  | .glyph x y ch f n c m a => some (.glyph (x + 300) (y + 400) ch f n c m a)
  | .tile c r cs rs x y => some (.tile c r cs rs (x + 300) (y + 400))
  | .shift dx dy op => some (.shift (dx + 300) (dy + 400) op)
  | .bitmap k x y w h c a => some (.bitmap k (x + 300) (y + 400) w h c a)

/-- What a move wholly outside the window (`translate (-1000) (-1000)`) gives: nothing for a
drawing op; a `clip` stays (its `unclip` must match), empty; the marker and `unclip` stay; a
`tile`, whose size is the backend's, is moved. -/
def movedOut : ChromeOp → Option ChromeOp
  | .clip .. => some (.clip 0 0 0 0)
  | .unclip => some .unclip
  | .tiles => some .tiles
  | .tile c r cs rs x y => some (.tile c r cs rs (x - 100000) (y - 100000))
  | _ => none

/-- `translate` over one sample of every constructor. -/
def translateEach (check : Check) : IO Unit := do
  let names := samples.map ctorName
  check "translate: a sample of every constructor of ChromeOp"
    (names.toList.eraseDups.length == chromeOpCtorCount && samples.size == chromeOpCtorCount)
    s!"{chromeOpCtorCount} constructors, samples of {names}"
  for op in samples do
    let n := ctorName op
    check s!"translate {n}: by whole points" (op.translate 3 4 == movedBy34 op)
      s!"{repr (op.translate 3 4)}"
    check s!"translate {n}: wholly outside" (op.translate (-1000) (-1000) == movedOut op)
      s!"{repr (op.translate (-1000) (-1000))}"
    check s!"translate {n}: there and back"
      ((op.translate 3 4).bind (·.translate (-3) (-4)) == some op)
      s!"{repr ((op.translate 3 4).bind (·.translate (-3) (-4)))}"
  -- partly outside: kept, in a `shift` when its own fields cannot hold the place
  let partly : Array (ChromeOp × Option ChromeOp) := #[
    (.rect 10 20 30 40 red 4, some (.shift (-1500) 0 (.rect 10 20 30 40 red 4))),
    (.text 10 20 "abc" 13 red, some (.shift (-1500) 0 (.text 10 20 "abc" 13 red))),
    (.clip 10 20 30 40, some (.clip 0 20 25 40)),
    (.rule 1000 2000 3000 4 red, some (.rule (-500) 2000 3000 4 red)),
    (.glyph 1000 2000 'x' 3 1452 red, some (.glyph (-500) 2000 'x' 3 1452 red)),
    (.shift 50 50 (.rect 10 20 30 40 red), some (.shift (-1450) 50 (.rect 10 20 30 40 red)))]
  for (op, want) in partly do
    check s!"translate {ctorName op}: partly outside is kept" (op.translate (-15) 0 == want)
      s!"{repr (op.translate (-15) 0)}"
  -- half a point: whole-point ops in a `shift`, sub-point ops in their fields
  check "translateSub: half a point wraps a whole-point op"
    ((ChromeOp.rect 10 20 30 40 red).translateSub 50 (-50) ==
      some (.shift 50 (-50) (.rect 10 20 30 40 red))) ""
  check "translateSub: half a point moves a rule's fields"
    ((ChromeOp.rule 0 0 300 400 red).translateSub 50 (-50) == some (.rule 50 (-50) 300 400 red)) ""
  check "translateSub: a rule moved wholly above the window is dropped"
    ((ChromeOp.rule 0 0 300 40 red).translateSub 50 (-50)).isNone ""
  check "translateSub: a clip is widened to the whole points that hold it"
    ((ChromeOp.clip 10 20 30 40).translateSub 50 (-50) == some (.clip 10 19 31 41)) ""
  check "translateSub: two half points make a whole one, unwrapped"
    (((ChromeOp.rect 10 20 30 40 red).translateSub 50 50).bind (·.translateSub 50 50) ==
      some (.rect 11 21 30 40 red)) ""
  let g := ChromeOp.glyph 0 1000 'x' 3 1000 red
  check "translate: a glyph is dropped only beyond 4 em of its origin"
    ((g.translate 0 (-49)).isSome && (g.translate 0 (-50)).isNone) ""

/-! ## 3. Bounds and the display list -/

/-- A TeX display list's items in the shape LeAnTeX gives them (lengths in scaled points of the
formula's em: 655360 to the em) and the ops the editor's back end draws them with. -/
inductive Item where
  /-- A glyph of a KaTeX face at (x, y), its baseline origin, at `size` em. -/
  | glyph (face : Nat) (ch : Char) (x y size : Int) (mirrored : Bool := false)
  /-- A filled rectangle with its top-left at (x, y). -/
  | rule (x y w h : Int)

/-- An item as an op, for a formula at `emPt` hundredths of a point to the em with its origin at
(`ox`, `oy`) hundredths of a point: each length × `emPt` / 655360, rounded to the nearest
hundredth. -/
def Item.op (emPt ox oy : Int) (c : Color) : Item → ChromeOp
  | .glyph f ch x y size m =>
    .glyph (ox + scale x) (oy + scale y) ch (ChromeOp.faceFile + f) (scale size).toNat c m
  | .rule x y w h => .rule (ox + scale x) (oy + scale y) (scale w).toNat (scale h).toNat c
where
  /-- A length in scaled points of the em as hundredths of a point. -/
  scale (v : Int) : Int := (v * emPt + 327680) / 655360

/-- Bounds, the signed words, and a display list as ops. -/
def displayList (check : Check) : IO Unit := do
  check "bounds: a rule's are exact"
    ((ChromeOp.rule (-5) 7 10 3 red).bounds == some (-5, 7, 5, 10)) ""
  check "bounds: a glyph reaches 4 em from its origin"
    ((ChromeOp.glyph 100 200 'x' 0 50 red).bounds == some (-100, 0, 300, 400)) ""
  check "bounds: a clip, the marker and a tile have none"
    ([ChromeOp.clip 0 0 1 1, .unclip, .tiles, .tile 0 0 1 1 0 0].all (·.bounds.isNone)) ""
  check "sub point: subWord wraps negative values as two's complement"
    (subWord (-1) == 0xFFFFFFFF && subWord (-150) == 0xFFFFFF6A && subWord 2050 == 2050) ""
  -- `\frac{a}{b}` at 14.52 points to the em (12 pt text × 1.21), origin at (100, 300) points:
  -- KaTeX's numerator, bar and denominator (Main-Regular is face 0 of the list, Math-Italic 1)
  let em : Int := 655360
  let items := #[Item.glyph 1 'a' 0 (-450560) em, .rule 0 (-163840) 345000 26214,
    .glyph 1 'b' 0 450560 em, .glyph 0 'x' 900000 0 em true,
    .rule 0 600000 78643 26214, .rule 157286 600000 78643 26214]
  let ops := items.map (Item.op 1452 10000 30000 red)
  check "display list: glyphs and rules at their hundredths"
    (ops == #[.glyph 10000 29002 'a' 4 1452 red, .rule 10000 29637 764 58 red,
      .glyph 10000 30998 'b' 4 1452 red, .glyph 11994 30000 'x' 3 1452 red true,
      .rule 10000 31329 174 58 red, .rule 10348 31329 174 58 red]) s!"{repr ops}"
  let l ← drawLog ops
  check "display list: the stub draws each item once, in order"
    (l.size == ops.size && l[1]? == some "ui rule 10000 29637 764 58 c81e28ff" &&
      l[3]? == some "ui glyph 11994 30000 78 f3 s1452 c81e28ff mirror") s!"{l}"
  let moved := ops.filterMap (·.translate 5 (-300))
  check "display list: moved as a whole, an item above the window is dropped"
    (moved.size == ops.size - 1 &&
      moved[0]? == some (.glyph 10500 (-998) 'a' 4 1452 red)) s!"{repr moved}"

/-! ## 4. The terminal -/

/-- The terminal's frame is the cells': chrome, sub-point ops included, changes no update. -/
def terminal (check : Check) : IO Unit := do
  let a := (Screen.blank 6 2).putStr 0 0 "def x"
  let b := { a with chrome := #[.rule (-5) 0 100 100 red, .glyph 0 0 'x' 0 100 red,
    .tile 0 0 6 2 50 50, .shift 50 0 (.text 0 0 "y" 12 red)] }
  check "terminal: chrome ops change no cell update"
    ((Screen.diff a b).size == 0 && (Screen.full a).size == (Screen.full b).size) ""

/-! ## 5. The 32-bit limits -/

/-- Coordinates past the back end's signed 32-bit words are dropped or cut, never wrapped. -/
def limits (check : Check) : IO Unit := do
  let b := ChromeOp.subBound
  let g (x y : Int) : ChromeOp := .glyph x y 'b' 0 1452 red
  check "limits: a glyph at the bound is kept, one hundredth past it dropped, either side"
    ((ChromeOp.fitSub (g b (-b))).isSome && (ChromeOp.fitSub (g (b + 1) 0)).isNone &&
      (ChromeOp.fitSub (g 0 (-b - 1))).isNone && (ChromeOp.fitSub (g 4294968852 0)).isNone) ""
  check "limits: a rule across the whole range is cut to the bound; one wholly past it dropped"
    (ChromeOp.fitSub (.rule (-3 * b) 100 (6 * b).toNat 50 red) ==
        some (.rule (-b) 100 (2 * b).toNat 50 red) &&
      (ChromeOp.fitSub (.rule (b + 5) 0 10 10 red)).isNone &&
      (ChromeOp.fitSub (.rule 0 (-b - 20) 10 10 red)).isNone) ""
  check "limits: a tile, a mask and a shift past the bound are dropped; near ops are kept"
    ((ChromeOp.fitSub (.tile 0 0 1 1 (b + 1) 0)).isNone &&
      (ChromeOp.fitSub (.bitmap "k" 0 (2 * b) 10 10 red)).isNone &&
      (ChromeOp.fitSub (.shift (3 * b) 0 (.rect 0 0 1 1 red))).isNone &&
      (ChromeOp.fitSub (.shift 50 50 (.rule 0 0 100 100 red))).isSome &&
      ChromeOp.fitSub (.rect 1 2 3 4 red) == some (.rect 1 2 3 4 red)) ""
  check "limits: subWord holds a number past the word at its nearest end"
    (subWord 2147483648 == 0x7FFFFFFF && subWord 4294968852 == 0x7FFFFFFF &&
      subWord (-2147483649) == 0x80000000 && subWord (-2147483648) == 0x80000000 &&
      subWord 2147483647 == 0x7FFFFFFF) ""
  -- a glyph millions of points away, where a kern or a raise of millions of em would place it at
  -- 14.52 pt: 2957967 em is 2^32 + 788 hundredths, so a wrapped word would land near the origin;
  -- the last case is laid out from a formula (a kern back, which the layout does not cut)
  let d : Int := 2957967 * 1452
  let gl (ch : Char) (x y : Int) : ChromeOp := .glyph x y ch 0 1452 red
  let opsOf (tex : String) : Array ChromeOp := match Ideil.UI.TexMath.layout tex false with
    | .ok l => (l.sizedAt 1452 200).ops
    | .error _ => #[]
  let back := opsOf "a\\kern -2957967em b"
  let isFar : ChromeOp → Bool
    | .glyph x y .. => x.natAbs > b.toNat || y.natAbs > b.toNat
    | _ => false
  let mut bad : Array String := #[]
  for (name, ops) in [("right", #[gl 'a' 0 0, gl 'b' (d + 768) 0]), ("below", #[gl 'b' 0 d]),
      ("left", #[gl 'a' 0 0, gl 'b' (768 - d) 0]), ("a\\kern -2957967em b", back)] do
    let log ← drawLog ops
    -- the far `b` (code point 62 in the log) never reaches the back end; a near `a` does
    let drawn (cp : String) : Bool :=
      log.any fun e => e.startsWith "ui glyph " && (e.splitOn " ")[4]? == some cp
    if !ops.any isFar || drawn "62" || (ops.size == 2 && !drawn "61") then
      bad := bad.push s!"{name}: {repr ops} {log}"
  check "limits: a glyph millions of points away is not drawn (no wrapped coordinate)"
    bad.isEmpty s!"{bad}"
  -- the layout cuts a kern of millions of em to `maxSizeEm` (KaTeX's `maxSize`, which bounds a
  -- size from above only) and rejects a raise of millions of em as too large
  let bX := (opsOf "a\\kern 2957967em b").filterMap fun
    | .glyph x _ 'b' .. => some x
    | _ => none
  check "limits: a kern of millions of em lands at 100 em; such a raise is rejected"
    (opsOf "a\\kern 2957967em b" == opsOf "a\\kern 100em b" && bX.size == 1 &&
      bX.all (fun x => 100 * 1452 ≤ x && x < 101 * 1452) &&
      (opsOf "\\raisebox{-2957967em}{b}").isEmpty && !(opsOf "\\raisebox{-100em}{b}").isEmpty)
    s!"{bX} {repr (opsOf "\\raisebox{-2957967em}{b}")}"
  -- a shifted rule moved past the bound in its own fields is dropped too
  let l ← drawLog #[.shift (b - 10) 0 (.rule 100 0 50 50 red)]
  check "limits: a sub-point op moved past the bound by its shift is dropped" (l.isEmpty) s!"{l}"

/-- Every check of this module. -/
def run (check : Check) : IO Unit := do
  stubCalls check
  translateEach check
  displayList check
  terminal check
  limits check

end LeanTests.SubPoint
