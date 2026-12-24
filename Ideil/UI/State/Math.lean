/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.DisplayMap
import Ideil.UI.State.Access

/-!
# Math preview state

The view of the math preview on the active tab:

* if it applies (`mathActive`);
* which spans the caret, the selection and the diagnostics reveal;
* the formulas that LeAnTeX lays out (`texDrawn?`, `mathShown?`) and their errors;
* the display map (`lineMap`, `viewRows`, `editorCellOff?`, `mathBlockAt?`, `displaySpan?`). The
  display map changes buffer lines into screen rows when display math takes its own rows.

## Implementation notes

In the GUI, a formula that LeAnTeX draws takes the cells and rows of its laid-out size immediately,
in the frame that first shows it. A span that LeAnTeX rejects shows its source (KaTeX rejects it
with the same message). In two cases a concealed span shows a Unicode approximation
(`placeholderCells` wide, one block row for display math):

* in the terminal;
* in the GUI, for an inline formula that is too tall for its row at 1×.

## References

* `docs/design/math-renderer.md`: the display map.
* `docs/design/math-renderer.md`: the formulas LeAnTeX lays out.
* `docs/design/math-renderer.md`: LeAnTeX as the only engine.
-/

namespace Ideil.UI

open Ideil.Core

namespace State

/-- True if the math preview applies to the active tab. The setting is on, and the tab is a text tab
of a language with math (Lean, Markdown). -/
def mathActive (s : State) : Bool :=
  s.mathPreview && s.cur.kind == .text && Ideil.Lang.MathScan.DocLang.ofLang s.cur.lang != .none

/-- The ranges that reveal a math span besides the caret and the selection: the diagnostics and the
current find match. -/
def mathTouch (s : State) : Array (Pos × Pos) :=
  let ds := s.diagnostics.map fun d => (d.start, d.stop)
  match s.find?.bind fun f => if f.forPath != s.doc.path then none else f.currentMatch? with
  | some m => ds.push m
  | none => ds

/-- True if span `sp` shows its source (`spanRevealed` with the caret, selection, diagnostics, find
match and horizontal scroll of the active tab). -/
def revealed (s : State) (sp : Ideil.Lang.MathScan.MathSpan) : Bool :=
  spanRevealed sp s.buf.cur s.selection? s.mathTouch s.scrollCol

/-- The message of KaTeX as the hover and the block row show it. A message of KaTeX gets `KaTeX: `
one time (the messages of KaTeX itself start with `KaTeX parse error: `). A message of IDEiL itself
(a formula too large to draw, `TexMath.tooLarge`, which starts with `IDEiL: `) shows as it is. -/
def mathErrorText (e : String) : String :=
  if e.startsWith "IDEiL: " then e else
  let e := (e.dropPrefix? "KaTeX parse error: ").map (·.toString) |>.getD e
  let e := (e.dropPrefix? "KaTeX: ").map (·.toString) |>.getD e
  s!"KaTeX: {e}"

/-! ### Formulas LeAnTeX lays out -/

/-- At most this many formulas are kept laid out (`texCache`). Past this limit, only the formulas
that this frame must have are kept. -/
def texKeep : Nat := 4096

/-- True if LeAnTeX draws formulas: the GUI, with pixel geometry (the terminal shows the
approximation). -/
def mathLeanOn (s : State) : Bool := s.pxGeom.isSome

/-- The formulas' em in hundredths of a point: the editor font's size × 1.21 (KaTeX's
`font-size: 1.21em`). -/
def mathEm (s : State) : Nat := (s.pxGeom.map (·.fontPt)).getD 12 * 121

/-- The backing scale, in percent. -/
def mathDpi (s : State) : Nat := (s.pxGeom.map (·.dpi)).getD 100

/-- Formula `tex` as LeAnTeX lays it out: from `texCache`, else laid out now (with the measured
advances, `texAdv`, and the project's macros, `texMacros`). -/
def texLook (s : State) (tex : String) (display : Bool) : TexMath.Entry :=
  (s.texCache[TexMath.key tex display]?).getD
    (TexMath.layout tex display s.texAdv s.texMacros.defs)

/-- The layout of formula `tex` in the GUI, when LeAnTeX lays it out. A glyph that the faces of
LeAnTeX do not have gets the advance of the font that draws it. -/
def texDrawn? (s : State) (tex : String) (display : Bool) : Option TexMath.Laid :=
  if !s.mathLeanOn then none else
  match s.texLook tex display with
  | .ok l => some l
  | .error _ => none

/-- LeAnTeX's message for formula `tex` in the GUI when it rejects the formula (KaTeX's message
for it: KaTeX rejects the same formulas). -/
def texError? (s : State) (tex : String) (display : Bool) : Option String :=
  if !s.mathLeanOn then none else
  match s.texLook tex display with
  | .error m => some m
  | .ok _ => none

/-- The em that a formula is drawn at: that of the editor. An inline formula taller than its row and
a quarter row above and below is scaled down to fit them. -/
def texEmFor (s : State) (l : TexMath.Laid) (display : Bool) : Nat :=
  let em := s.mathEm
  match s.pxGeom with
  | some g =>
    let band := g.cellH * 3 / 2
    let ext := l.extent em
    if display || ext ≤ band || ext == 0 then em else max 1 (em * band / ext)
  | none => em

/-- True if an inline formula `h` points high must shrink below 70 % to fit its row on a 1× screen.
It is fitted into the row and a quarter row above and below (`texEmFor`). On a 1× screen, such a
formula is too small to read (a fraction is 6 pixels high), so the span keeps the Unicode
approximation. At 2×, the shrunk formula stays readable and is drawn. -/
def mathTooTall (s : State) (sp : Ideil.Lang.MathScan.MathSpan) (h : Nat) : Bool :=
  match s.pxGeom with
  | some g => !sp.display && g.dpi < 200 && h * 100 * 14 > g.cellH * 30
  | none => false

/-- How span `sp` is drawn in the GUI: the layout of LeAnTeX and the em (hundredths of a point) that
it is drawn at. The value is `none` (the approximation, or the source) for a formula that LeAnTeX
rejects. It is also `none` for an inline formula too tall for its row at 1× (`mathTooTall`). -/
def mathShown? (s : State) (sp : Ideil.Lang.MathScan.MathSpan) : Option (TexMath.Laid × Nat) := do
  let l ← s.texDrawn? sp.tex sp.display
  if s.mathTooTall sp ((l.extent s.mathEm + 99) / 100) then none
  else some (l, s.texEmFor l sp.display)

/-- KaTeX's message for span `sp` when LeAnTeX rejects it (the span shows its source,
squiggled). -/
def mathError? (s : State) (sp : Ideil.Lang.MathScan.MathSpan) : Option String :=
  s.texError? sp.tex sp.display

/-- Cells of `cellW` (points × 100) that `w` hundredths of a point take (at least 1). -/
def cellsOfPt100 (w cellW : Nat) : Nat := max 1 ((w + cellW - 1) / max cellW 1)

/-- The most rows that a formula takes. This applies to the block rows of a display formula in the
editor. It also applies to the rows of a formula in a pane (the Markdown preview, the infoview). A
taller formula is cut at this limit (`cutRows`), as a wide formula is cut at the pane. Thus the rows
of a pane stay bounded, whatever the height of a formula. -/
def mathRowsMax : Nat := 200

/-- `clip` (cells) cut to the rows `[y, y + h)`: what a formula taller than its rows is drawn
in. -/
def cutRows (clip : Option (Nat × Nat × Nat × Nat)) (y h : Nat) : Option (Nat × Nat × Nat × Nat) :=
  clip.map fun (cx, cy, cw, ch) =>
    let top := max cy y
    (cx, top, cw, min (cy + ch) (y + h) - min (min (cy + ch) (y + h)) top)

/-- The cells a concealed span takes: the width LeAnTeX laid it out at, else the Unicode
approximation's (`placeholderCells`). -/
def mathCells (s : State) (sp : Ideil.Lang.MathScan.MathSpan) : Nat :=
  if sp.display then 0 else
  match s.mathShown? sp, s.pxGeom with
  | some (l, em), some g => cellsOfPt100 (l.widthAt em) g.cellW
  | _, _ => placeholderCells sp

/-- The block rows that a display span takes below its line: the height that LeAnTeX laid it out at,
else one. -/
def mathBlockRows (s : State) (sp : Ideil.Lang.MathScan.MathSpan) : Nat :=
  match s.mathShown? sp, s.pxGeom with
  | some (l, em), some g => min mathRowsMax (cellsOfPt100 (l.extent em) g.cellH)
  | _, _ => 1

/-- The ops of the formula LeAnTeX draws for span `sp` (`none` when it does not draw it). -/
def mathSized? (s : State) (sp : Ideil.Lang.MathScan.MathSpan) : Option TexMath.Sized :=
  (s.mathShown? sp).map fun (l, em) => l.sizedAt em s.mathDpi

/-- The ops of formula `tex` when LeAnTeX draws it (a Markdown preview's: no span, no row fit). -/
def texSized? (s : State) (tex : String) (display : Bool) : Option TexMath.Sized :=
  (s.texDrawn? tex display).map fun l => l.sizedAt (s.texEmFor l display) s.mathDpi

/-- The cells after which formula `z` can break in a pane of cells `cellW` wide (points × 100).
These are its `breaks`, each in the cell that it falls in. A piece that ends there can reach into
the next cell, which is the end of its row. -/
def breakCells (z : TexMath.Sized) (cellW : Nat) : Array Nat :=
  z.breaks.map (· / max cellW 1)

/-- How a formula is drawn in a pane of cells (the Markdown preview, the messages of the infoview):

* `none` when the math preview is off;
* in the GUI, the key, cells and rows of the formula, and the cells after which it can break
  (`breakCells`), as LeAnTeX lays it out. For a formula that LeAnTeX rejects, `failed` with the
  message of LeAnTeX;
* `pending` in the terminal (the caller shows the source or its approximation). -/
def mathLook? (s : State) : Option Infoview.MathLook :=
  if !s.mathPreview then none else some fun tex display =>
    match s.pxGeom with
    | none => .pending
    | some g =>
      match s.texLook tex display with
      | .ok l =>
        let em := s.texEmFor l display
        let br := if display then #[] else breakCells (l.sizedAt em s.mathDpi) g.cellW
        .drawn (TexMath.key tex display) (cellsOfPt100 (l.widthAt em) g.cellW)
          (min mathRowsMax (cellsOfPt100 (l.extent em) g.cellH)) br
      | .error e => .failed e

/-- A fingerprint of what `mathLook?` answers: the geometry and the generation of the layouts of the
formulas (`mathGen`). A pane laid out with formulas is laid out again when the fingerprint changes.
-/
def mathSig (s : State) : UInt64 :=
  let g := s.pxGeom.getD { winW := 0, winH := 0, cellW := 0, cellH := 0 }
  mixHash (hash s.mathGen)
    (mixHash (hash g.fontPt) (mixHash (hash g.cellW) (mixHash (hash g.cellH) (hash g.dpi))))

/-- The formula LeAnTeX laid out (`z`) drawn in the cell rectangle `x y w h`, placed by `place`
(`FormulaDraw.place`), cut at `clip`, in the editor's foreground. -/
def texDraw (s : State) (z : TexMath.Sized) (x y w h place : Nat)
    (clip : Option (Nat × Nat × Nat × Nat)) : Ideil.Term.FormulaDraw :=
  { x, y, w, h, place, clip, width := z.width, ascent := z.ascent, descent := z.descent,
    ops := z.ops, masks := z.masks, color := s.theme.editor.fg, wants := z.missing }

/-- `scr` with the formulas of one row of a pane of cells (its `math` and `mathBlock` spans,
`Markdown.LB.math`, `Infoview.messageLines`). The row is on screen row `y`, its cell 0 is at column
`x0`, it is `w` cells wide, and it is cut at `clip`. LeAnTeX draws each formula one time, over its
no-break spaces:

* An inline formula broken over rows draws, on each row, the piece between its breaks
  (`TexMath.Sized.piece`), flush left. The `col` of the span is the first cell of the piece in the
  formula.
* A formula wider than what the row shows of it starts at its first cell (flush left). It is cut at
  the end of the row and at `clip`.

With `above` > 0, the row is that many rows above screen row `y`, out of the pane (`mathOverAbove`).
Then only its display formulas are drawn, from row `y` on, put in their full block
(`FormulaDraw.above`). -/
def mathOverRow (s : State) (scr : Ideil.Term.Screen) (spans : Array (Nat × Nat × SpanRef))
    (x0 y w : Nat) (clip : Option (Nat × Nat × Nat × Nat)) (above : Nat := 0) :
    Ideil.Term.Screen := Id.run do
  let mut scr := scr
  let cellW := (s.pxGeom.map (·.cellW)).getD 1
  for (c0, c1, ref) in spans do
    if let some key := ref.name? then
      let inl := ref.kind == "math"
      -- a row above the pane shows only the display blocks that reach into it
      if ref.isMath && c0 < w && (above == 0 || (!inl && ref.line > above)) then
        let (dx, dw) := (x0 + c0, min c1 w - c0)
        -- the block's rows, and those of them from row `y` on
        let full := if inl then 1 else max ref.line 1
        let dh := full - min full above
        -- the row's end and the pane: what a formula wider than its cells there is cut at
        let rowClip := clip.map fun (cx, cy, cw, ch) =>
          (cx, cy, min cw (x0 + w - min (x0 + w) cx), ch)
        match (TexMath.ofKey? key).bind fun (t, d) => s.texSized? t d with
        | some z =>
          -- the piece this row shows: from the break at its first cell to the break at its end
          let bs := z.breaks
          let atCell (c : Nat) : Option Nat := bs.find? (· / max cellW 1 == c)
          let xa := if !inl || ref.col == 0 then some 0 else atCell ref.col
          let xb := if inl then (atCell (ref.col + (c1 - c0))).getD z.width else z.width
          match xa with
          | some xa =>
            let whole := xa == 0 && xb == z.width
            let wide : Bool := decide (z.width > dw * cellW)
            let place := if !inl then 2 else if whole && !wide then 1 else 9
            let z := if whole then z else
              { z with ops := z.piece xa xb, width := xb - min xb xa }
            let cl := if wide || !whole then rowClip else clip
            -- a display formula taller than its rows (`mathRowsMax`) is cut at them
            let cellH := (s.pxGeom.map (·.cellH)).getD 1
            let cl := if !inl && z.ascent + z.descent > full * cellH then cutRows cl y dh else cl
            let d := { s.texDraw z dx y dw dh place cl with above }
            scr := { scr with formulas := scr.formulas.push d }
          | none => pure ()
        | none => pure ()
  return scr

/-- `scr` with some display formulas of a pane of cells. Their head row is above the first shown
row, but their block reaches into the view. These are the rows `first - k` for `k` from 1 to
`mathRowsMax - 1`, not below row `lowest` (the rows of the pane itself start there). Each row is
drawn by `mathOverRow` with `above := k` and its spans `spansAt` (the spans of the pane by row). The
first shown row is on screen row `y`, and the rows are cut at `clip`.

The span of a block is only on its head row (`mathBlock`, `line` its rows). Without this function, a
formula goes from view when its head row scrolls out, although its lower rows are still shown. At
most `mathRowsMax - 1` rows are examined, whatever the length of the pane. -/
def mathOverAbove (s : State) (scr : Ideil.Term.Screen)
    (spansAt : Nat → Array (Nat × Nat × SpanRef)) (first lowest x0 y w : Nat)
    (clip : Option (Nat × Nat × Nat × Nat)) : Ideil.Term.Screen := Id.run do
  let mut scr := scr
  for k in [1:mathRowsMax] do
    if first < lowest + k then break
    let sp := spansAt (first - k)
    if sp.any fun (_, _, ref) => ref.isMath && ref.kind != "math" && ref.line > k then
      scr := s.mathOverRow scr sp x0 y w clip (above := k)
  return scr

/-! ### Advances of other fonts' glyphs -/

/-- The characters of the formulas of frame `scr` whose advance in the font that draws them is not
measured yet (`FormulaDraw.wants`). Each comes one time, in the order of the first want. A set of
the characters seen keeps this linear in the wants. -/
def texWants (s : State) (scr : Ideil.Term.Screen) : Array (String × Char) :=
  (scr.formulas.foldl (init := (#[], ({} : Std.HashSet (String × Char)))) fun acc d =>
    d.wants.foldl (init := acc) fun (out, seen) k =>
      if s.texAdv.contains k || seen.contains k then (out, seen)
      else (out.push k, seen.insert k)).1

/-- `s` with the advances `got` measured (`texAdv`). The formulas laid out without one of them are
laid out again. They are dropped from `texCache`, and the layouts of the panes and of the hover
follow `mathGen`. The caller prepares the frame again. -/
def texMeasured (s : State) (got : Array ((String × Char) × Option Nat)) : State :=
  if got.isEmpty then s else
  let adv := got.foldl (fun m (k, v) => m.insert k v) s.texAdv
  let cache := s.texCache.filter fun _ e => match e with
    | .ok l => l.missing.isEmpty
    | .error _ => true
  { s with texAdv := adv, texCache := cache, mathGen := s.mathGen + 1, hoverFlow := none }

/-! ### The display map -/

/-- The display map of buffer line `line`, shown from buffer column `origin`. It is the identity
unless the math preview is active and the line ends spans. A span that LeAnTeX rejects shows its
source. A drawn span takes the cells of its laid-out width. `also` is also revealed (a vertical move
that lands in it). With the render limit off for the editor, a long line is the windowed identity
(`LineMap.identityAll`). -/
def lineMapAt (s : State) (line origin : Nat) (also : Option Ideil.Lang.MathScan.MathSpan := none) :
    LineMap :=
  let text := s.buf.getLine line
  -- the render limit turned off for this editor (`EditorDoc.renderAll`): a long line is drawn
  -- whole as the scroll reaches it, its formulas as source
  if s.cur.renderAll && Text.cutForView text then LineMap.identityAll line text origin else
  if !s.mathActive then LineMap.identity line text origin else
  let spans := s.cur.math.on line
  if spans.isEmpty then LineMap.identity line text origin else
  let touch := s.mathTouch
  let sel := s.selection?
  let cur := s.buf.cur
  LineMap.build line text spans origin (fun sp => spanRevealed sp cur sel touch origin ||
    (s.mathError? sp).isSome || also == some sp) s.mathCells

/-- The display map of buffer line `line` at the horizontal scroll of the editor. -/
def lineMap (s : State) (line : Nat) : LineMap := s.lineMapAt line s.scrollCol

/-- The block rows below line `l` (display math that ends on it, 0 when the preview is off). -/
def mathExtraRows (s : State) (l : Nat) : Nat :=
  if !s.mathActive then 0 else
  ((s.cur.math.on l).filter (·.display)).foldl (fun n sp => n + s.mathBlockRows sp) 0

/-- The editor's screen rows for a text area of `h` rows. -/
def viewRows (s : State) (h : Nat) : ViewRows :=
  let d := s.cur
  if !s.mathActive then
    ViewRows.build d.scrollLine h d.buf.lineCount (map := d.fold.map) (skip := d.scrollRow)
  else ViewRows.build d.scrollLine h d.buf.lineCount s.mathExtraRows d.fold.map d.scrollRow

/-- True if the active tab hides lines or shows rows between its lines. Then a screen row is not the
line `scrollLine` and that many lines more, and only `viewRows` tells which line it shows. -/
def folded (s : State) : Bool := !s.cur.fold.map.isEmpty

/-- The lines `[first, stop)` of which a text area of `h` rows shows some. All of them are on screen
in a tab that hides nothing. -/
def shownLines (s : State) (h : Nat) : Nat × Nat :=
  if !s.folded then (s.scrollLine, s.scrollLine + h) else
  let v := s.viewRows h
  (v.top, v.stopLine)

/-- The cell of buffer position `p` in a text area of `h` rows, as offsets
`(cells right of the left edge of the area, row)`. It is given when the line is on screen and `p` is
not left of the horizontal scroll (the caller checks the width). This is the one mapping behind the
cursor, `cellOf`, popups and menus. -/
def editorCellOff? (s : State) (h : Nat) (p : Pos) : Option (Nat × Nat) :=
  if p.col < s.scrollCol then none else
  if !s.mathActive && !s.folded then
    if p.line < s.scrollLine || p.line ≥ s.scrollLine + h then none else
    some ((s.lineMap p.line).toDisplay p.col, p.line - s.scrollLine)
  else
  (s.viewRows h).rowOf? p.line |>.map fun r => ((s.lineMap p.line).toDisplay p.col, r)

/-- Block row `k` (from 1) below line `l`: the display span that it shows, and the row in the block
of that span (from 0). -/
def mathBlockAt? (s : State) (l k : Nat) : Option (Ideil.Lang.MathScan.MathSpan × Nat) := Id.run do
  let mut acc := 0
  for sp in (s.cur.math.on l).filter (·.display) do
    let n := s.mathBlockRows sp
    if k ≤ acc + n then return some (sp, k - 1 - acc)
    acc := acc + n
  return none

/-- The display span shown on block row `k` (from 1) below line `l`. -/
def displaySpan? (s : State) (l k : Nat) : Option Ideil.Lang.MathScan.MathSpan :=
  (s.mathBlockAt? l k).map (·.1)

end State

end Ideil.UI
