/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Core.Buffer
import Ideil.Core.Text
import Ideil.Lang.MathScan
import Ideil.Lang.TexUnicode
import Ideil.Term.Width

/-!
# The display map of the editor (inline math preview)

Pure. Where the buffer columns and lines of the editor go on screen when the inline math preview
replaces formulas with their rendered images.

* `LineMap`: one visible line as segments from the horizontal scroll (`origin`, a buffer column) on.
  `text` runs are buffer columns drawn as text. `conceal` spans are drawn as `cells` cells of
  rendered math. `toDisplay` and `toBuffer` convert a buffer column to the cell offset from
  `origin`, and back. The identity map has one text segment (the math preview is off, or the line
  has no span). It calculates exactly what plain text layout calculates (`listWidth`,
  `listColAtWidth`, `listColNearest`).
* A line that is longer than the editor draws (`Ideil.Core.Text.renderLimit`, the
  `editor.stopRenderingLineAfter` of VS Code) is mapped from its drawn part only. It ends with the
  marker of VS Code (`overflowMark`). A column past that part is drawn after the marker. A cell
  past the marker stands for the end of the line (as VS Code puts the caret and a click there).
  Thus each pass over the map costs what a line of `renderLimit` codepoints costs.
* The user can turn the limit off for the editor (a press on the marker, `EditorDoc.renderAll`,
  the `stopRenderingLineAfter` of -1 of VS Code). Then such a line is drawn in full as the
  horizontal scroll gets to each part of it. The map holds a window of `2 * renderLimit`
  codepoints from `base`, the multiple of `renderLimit` at or before the scroll (`identityAll`).
  Thus a frame still costs what that window costs, for any length of the line.
* `Band`, `FoldMap`: the lines that are not drawn as plain lines. A band can hide its lines (a
  closed fold), and it can have rows above and below them (the header and the form of a row of the
  CAD layout).
* `ViewRows`: the screen rows of the editor from `scrollLine` on. A line that holds display math
  gets `extraRows` rows below it (one for each display span that ends on it). Without math and
  bands, each row is its own line (`rowAt r = (scrollLine + r, .text)`).
* `spanRevealed`: the rule that shows the source of a span. The caret is in it, or the
  selection, a diagnostic or the current find match touches it, or the horizontal scroll cuts it.

## References

* `docs/design/math-renderer.md`: the display map.
-/

namespace Ideil.UI

open Ideil.Core
open Ideil.Lang.MathScan (MathSpan)
open Ideil.Term (charWidth listWidth listColAtWidth listColNearest)

/-- A segment of a displayed line. -/
inductive Seg where
  /-- Buffer columns `[bufFrom, bufTo)` drawn as text. -/
  | text (bufFrom bufTo : Nat)
  /-- A concealed span, drawn as `cells` cells of rendered math. -/
  | conceal (span : MathSpan) (cells : Nat)
deriving BEq, Repr, Inhabited

/-- One line as displayed from buffer column `origin` on. -/
structure LineMap where
  /-- The 0-based buffer line. -/
  line : Nat
  /-- The segments from `origin` on, left to right. -/
  segs : Array Seg
  /-- The rows of display math below the line. -/
  extraRows : Nat := 0
  /-- The first buffer column shown (the `scrollCol` of the editor). -/
  origin : Nat := 0
  /-- The buffer column of `chars[0]`. It is 0, or, with the render limit off, the start of the
  drawn window (`identityAll`). -/
  base : Nat := 0
  /-- The characters of the drawn part of the line (`Ideil.Core.Text.shownPart`), from `base`. -/
  chars : Array Char := #[]
  /-- The length of the line in codepoints. It is more than `chars.size` when the line is cut at
  `Ideil.Core.Text.renderLimit` (`isCut`). -/
  len : Nat := 0
  /-- The cells of the marker drawn after the text of a cut line (`overflowMark`). It is 0 in other
  cases, and also for a line drawn in full with the render limit off. -/
  markCells : Nat := 0
deriving Inhabited

/-- The start and the end of the span as positions. -/
def spanRange (sp : MathSpan) : Pos × Pos := (⟨sp.line, sp.start⟩, ⟨sp.stopLine, sp.stop⟩)

/-- The cells that a concealed span takes when it is not drawn (the terminal). This is the width of
the approximation (at least 1) for inline math. It is nothing for a one-line display span, because
its block shows it. -/
def placeholderCells (sp : MathSpan) : Nat :=
  if sp.display then 0 else max 1 (listWidth (Ideil.Lang.TexUnicode.approx sp.tex).toList)

/-- True if a span shows its source. This is true when one of these is true:

* the caret is in `[start, stop]`;
* the selection intersects the span;
* a range in `touch` (diagnostics, the current find match) touches it;
* (for a one-line span) its start is left of the horizontal scroll `origin`. -/
def spanRevealed (sp : MathSpan) (caret : Pos) (sel : Option (Pos × Pos))
    (touch : Array (Pos × Pos)) (origin : Nat := 0) : Bool :=
  let (a, b) := spanRange sp
  (a ≤ caret && caret ≤ b) ||
  (match sel with | some (x, y) => x < b && a < y | none => false) ||
  touch.any (fun (x, y) => x ≤ b && a ≤ y) ||
  (sp.start < origin)

/-- The marker of VS Code after a line that it stops drawing (`mtkoverflow`). It is
`Show more (1.9 MB)` for a line of `len` codepoints, with the size of the part that is not drawn
(`Ideil.Core.Text.overflowCount`). -/
def overflowMark (len : Nat) : String :=
  s!"Show more ({Text.overflowCount (len - Text.renderLimit)})"

/-- The cells that `overflowMark` takes in the editor: its text and a blank on each side (VS Code
draws it as a button with padding). It is 0 for a line that is drawn in full. -/
def overflowCells (len : Nat) : Nat :=
  if len > Text.renderLimit then (overflowMark len).length + 2 else 0

namespace LineMap

/-- The identity map of `text` from `origin`: its drawn part (`Ideil.Core.Text.shownPart`). The
time to build it is proportional to that part. -/
def identity (line : Nat) (text : String) (origin : Nat) : LineMap :=
  let chars := (Text.shownPart text).toList.toArray
  let len := text.length
  { line, origin, chars, len, markCells := overflowCells len,
    segs := if origin < chars.size then #[.text origin chars.size] else #[] }

/-- The identity map of `text` from `origin` with the render limit off. It is a window of
`2 * renderLimit` codepoints from `base`, the multiple of `renderLimit` at or before `origin`. This
is more than any text area shows past `origin`. It has no marker. The time to build it is
proportional to the window (`Ideil.Core.Text.window`), for any length of the line. -/
def identityAll (line : Nat) (text : String) (origin : Nat) : LineMap :=
  let len := text.length
  if len ≤ Text.renderLimit then identity line text origin else
  let base := origin / Text.renderLimit * Text.renderLimit
  let chars := (Text.window text base (2 * Text.renderLimit)).toList.toArray
  let stop := base + chars.size
  { line, origin, base, chars, len,
    segs := if origin < stop then #[.text origin stop] else #[] }

/-- Builds the map of line `line` (text `text`) shown from `origin`. The one-line spans of `spans`
(those that end on the line) that are not `shown` are concealed in `cells sp` cells. Each display
span that ends on the line adds a row below it. -/
def build (line : Nat) (text : String) (spans : Array MathSpan) (origin : Nat)
    (shown : MathSpan → Bool) (cells : MathSpan → Nat := placeholderCells) : LineMap := Id.run do
  let chars := (Text.shownPart text).toList.toArray
  let len := chars.size
  let extraRows := (spans.filter (·.display)).size
  let mut segs : Array Seg := #[]
  let mut at_ := origin
  for sp in spans do
    if !sp.singleLine || sp.line != line || sp.start < at_ || sp.stop > len || shown sp then
      continue
    if sp.start > at_ then segs := segs.push (.text at_ sp.start)
    segs := segs.push (.conceal sp (cells sp))
    at_ := sp.stop
  if at_ < len then segs := segs.push (.text at_ len)
  return { line, segs, extraRows, origin, chars, len := text.length,
           markCells := overflowCells text.length }

/-- True if the map shows the line as plain text. -/
def isIdentity (m : LineMap) : Bool := m.segs.all fun | .text .. => true | .conceal .. => false

/-- True if the line is longer than the editor draws. Then its text stops after `chars`, and the
marker follows (`overflowMark`). -/
def isCut (m : LineMap) : Bool := m.markCells > 0

/-- The buffer column after the last character of `chars`. -/
def drawnEnd (m : LineMap) : Nat := m.base + m.chars.size

private def width (m : LineMap) (a b : Nat) : Nat := Id.run do
  let mut w := 0
  for i in [a:b] do w := w + charWidth (m.chars.getD (i - m.base) ' ')
  return w

/-- `toDisplay` over the drawn text: the cell offset of buffer column `bufCol`. Past the end of the
text, each column is one cell. -/
private def textDisplay (m : LineMap) (bufCol : Nat) : Nat := Id.run do
  let mut acc := 0
  for s in m.segs do
    match s with
    | .text a b =>
      if bufCol < b then return acc + m.width a (max a bufCol)
      acc := acc + m.width a b
    | .conceal sp cells =>
      if bufCol < sp.stop then return acc
      acc := acc + cells
  return acc + (bufCol - max m.drawnEnd m.origin)

/-- The cell offset (from `origin`) of buffer column `bufCol` (`bufCol ≥ origin`). Columns past the
end of the line count one cell each. A column in a concealed span maps to its first cell. On a cut
line (`isCut`), a column past the drawn text is drawn after the marker, at the end of what is
drawn. This is the visible range of VS Code for a column past `stopRenderingLineAfter`. -/
def toDisplay (m : LineMap) (bufCol : Nat) : Nat :=
  if m.isCut && bufCol > m.drawnEnd then m.textDisplay m.drawnEnd + m.markCells
  else m.textDisplay bufCol

/-- `toBuffer` over the drawn text: the buffer column under cell offset `dispCol`. Past the end of
the text, each cell is one column. -/
private def textBuffer (m : LineMap) (dispCol : Nat) (frac : Nat) : Nat := Id.run do
  let mut acc := 0
  let n := m.segs.size
  for h : k in [0:n] do
    match m.segs[k] with
    | .text a b =>
      let w := m.width a b
      if k + 1 == n || dispCol < acc + w then
        let cs := (m.chars.extract (a - m.base) (b - m.base)).toList
        let x := dispCol - acc
        let r :=
          if frac == 0 then listColAtWidth cs x else listColNearest cs (x * 100 + min frac 99)
        return a + (if k + 1 == n then r else min r (b - a))
      acc := acc + w
    | .conceal sp cells =>
      if dispCol < acc + cells then
        let pos := (dispCol - acc) * 100 + (if frac == 0 then 0 else min frac 99)
        return if 2 * pos < cells * 100 then sp.start else sp.stop
      acc := acc + cells
  return max m.drawnEnd m.origin + (dispCol - acc)

/-- The buffer column under cell offset `dispCol` (from `origin`).

* `frac = 0` (the terminal): the glyph that covers the cell.
* `frac > 0` (the GUI, the point in the cell in percent): the nearest glyph boundary.

A cell of a concealed span gives the start of the span on its left half, and its end on its right
half. Past the end, it gives the end plus the remaining cells. On a cut line (`isCut`), a cell past
the drawn text, with the marker, gives the end of the line. A click after the text of a line in VS
Code does the same. -/
def toBuffer (m : LineMap) (dispCol : Nat) (frac : Nat := 50) : Nat :=
  let c := m.textBuffer dispCol frac
  if m.isCut && c > m.drawnEnd then m.len else c

/-- The cells of the full displayed line from `origin`, with the marker of a cut line. -/
def cells (m : LineMap) : Nat := m.textDisplay (max m.drawnEnd m.origin) + m.markCells

/-- True if display cell `dispCol` (from `origin`) is on the marker of a cut line. A press there
turns the render limit off for the editor (`State.showWholeLines`). -/
def onMark (m : LineMap) (dispCol : Nat) : Bool :=
  m.isCut && (let a := m.textDisplay m.drawnEnd; a ≤ dispCol && dispCol < a + m.markCells)

end LineMap

/-! ## Folded lines, header rows and blocks -/

/-- The part of a line's group of rows that a screen row shows (`ViewRows`). -/
inductive RowPart where
  /-- The text of the line. -/
  | text
  /-- Row `k` (from 1) of the display math that ends on the line. -/
  | math (k : Nat)
  /-- Row `k` (from 0) of the header above the band that starts on the line (`Band.above`). -/
  | header (k : Nat)
  /-- Row `k` (from 0) of the block below the band of the line (`Band.below`). -/
  | block (k : Nat)
deriving Repr, BEq, DecidableEq, Inhabited

/-- A range of lines that is not drawn as plain lines: it can have rows above it (`above`), rows
below it (`below`), and its lines can be hidden (`shown = false`).

* A closed fold is a band of the lines after its head, hidden, with no rows of its own.
* A row of the CAD layout is a band with a header above it. Its lines are hidden when it is
  closed, and it has rows below it when it holds a form. -/
structure Band where
  /-- The first line of the band. -/
  first : Nat
  /-- The last line of the band. -/
  last : Nat
  /-- The rows above the first line (the header). -/
  above : Nat := 0
  /-- True if the lines of the band are drawn. -/
  shown : Bool := true
  /-- The rows below the last line (the inline block). -/
  below : Nat := 0
  /-- The rows of the document before the band, without the rows of display math. `FoldMap.ofBands`
  sets it. -/
  start : Nat := 0
deriving Repr, BEq, Inhabited

namespace Band

/-- The number of lines of the band. -/
def lines (b : Band) : Nat := b.last + 1 - b.first

/-- The rows that the band takes, without the rows of display math. -/
def size (b : Band) : Nat := b.above + (if b.shown then b.lines else 0) + b.below

/-- The row after the last row of the band. -/
def stop (b : Band) : Nat := b.start + b.size

/-- True if line `l` is in the band. -/
def holds (b : Band) (l : Nat) : Bool := b.first ≤ l && l ≤ b.last

end Band

/-- The bands of a document, sorted by line and disjoint (`FoldMap.ofBands`). A line in no band is
drawn as one row. The rows are counted without those of display math, which only the lines on
screen know.

Each row belongs to one drawn line or to one hidden band, its **owner**: the line itself, or the
first line of the band. A scroll position names an owner and a row of its group
(`EditorDoc.scrollLine`, `EditorDoc.scrollRow`), so it stays right when the rows above it change.
With no bands, each function here is the identity on lines. Each lookup is a binary search over the
bands, whatever the length of the document. -/
structure FoldMap where
  /-- The bands. -/
  bands : Array Band := #[]
deriving Repr, BEq, Inhabited

namespace FoldMap

/-- The map of the bands `bs`, sorted by line. A band that overlaps an earlier one, or that ends
before it starts, is dropped. -/
def ofBands (bs : Array Band) : FoldMap := Id.run do
  let mut out : Array Band := Array.mkEmpty bs.size
  let mut row := 0
  let mut line := 0
  for b in bs do
    if b.first < line || b.last < b.first then continue
    let b := { b with start := row + (b.first - line) }
    out := out.push b
    row := b.stop
    line := b.last + 1
  return { bands := out }

/-- True if no line is folded and no row is added. -/
def isEmpty (m : FoldMap) : Bool := m.bands.isEmpty

/-- How many bands of `m` satisfy `p`, which holds for a first part of them only. -/
def countWhile (m : FoldMap) (p : Band → Bool) : Nat := Id.run do
  let mut lo := 0
  let mut hi := m.bands.size
  while lo < hi do
    let mid := (lo + hi) / 2
    if p m.bands[mid]! then lo := mid + 1 else hi := mid
  return lo

/-- The last band that starts at or before line `l`. -/
def before? (m : FoldMap) (l : Nat) : Option Band :=
  if m.isEmpty then none else
  match m.countWhile (·.first ≤ l) with
  | 0 => none
  | k + 1 => m.bands[k]?

/-- The band that holds line `l`. -/
def bandAt? (m : FoldMap) (l : Nat) : Option Band := (m.before? l).filter (·.holds l)

/-- True if line `l` is not drawn. -/
def hides (m : FoldMap) (l : Nat) : Bool := (m.bandAt? l).any (!·.shown)

/-- The owner of line `l`: the line itself when it is drawn. Else it is the first line of its band
when the band has rows, and the line before the band when it has none (the head of a closed
fold). -/
def owner (m : FoldMap) (l : Nat) : Nat :=
  match m.bandAt? l with
  | some b => if b.shown then l else if b.size > 0 then b.first else b.first - 1
  | none => l

/-- The rows of the group of owner `l`, without those of display math. -/
def groupSize (m : FoldMap) (l : Nat) : Nat :=
  match m.bandAt? l with
  | some b =>
    if !b.shown then b.size
    else (if l == b.first then b.above else 0) + 1 + (if l == b.last then b.below else 0)
  | none => 1

/-- The rows before the group of owner `l`. -/
def groupRow (m : FoldMap) (l : Nat) : Nat :=
  match m.before? l with
  | none => l
  | some b =>
    if l > b.last then b.stop + (l - b.last - 1)
    else if !b.shown || l == b.first then b.start
    else b.start + b.above + (l - b.first)

/-- The offset of the text of line `l` in its group (0 for a hidden line). -/
def textOffset (m : FoldMap) (l : Nat) : Nat :=
  match m.bandAt? l with
  | some b => if b.shown && l == b.first then b.above else 0
  | none => 0

/-- The row of the text of line `l`. For a hidden line, it is the first row of its owner. -/
def lineRow (m : FoldMap) (l : Nat) : Nat :=
  let o := m.owner l
  m.groupRow o + (if o == l then m.textOffset l else 0)

/-- The owner of row `r` and the offset of the row in its group. -/
def atRow (m : FoldMap) (r : Nat) : Nat × Nat :=
  if m.isEmpty then (r, 0) else
  match m.countWhile (·.start ≤ r) with
  | 0 => (r, 0)
  | k + 1 =>
    let b := m.bands[k]!
    if r ≥ b.stop then (b.last + 1 + (r - b.stop), 0) else
    let o := r - b.start
    if !b.shown || o < b.above then (b.first, o) else
    let j := o - b.above
    if j < b.lines then (b.first + j, if j == 0 then b.above else 0)
    else (b.last, (if b.lines == 1 then b.above else 0) + 1 + (j - b.lines))

/-- The rows of a document of `n` lines. -/
def total (m : FoldMap) (n : Nat) : Nat :=
  match m.bands.back? with
  | none => n
  | some b => b.stop + (n - b.last - 1)

/-- The owner after owner `l`. -/
def next (m : FoldMap) (l : Nat) : Nat := Id.run do
  if m.isEmpty then return l + 1
  let mut l := match m.bandAt? l with
    | some b => if b.shown then l + 1 else b.last + 1
    | none => l + 1
  -- closed folds without rows have no owner of their own
  for _ in [0:m.bands.size] do
    match m.bandAt? l with
    | some b => if !b.shown && b.size == 0 then l := b.last + 1 else break
    | none => break
  return l

/-- The last line of the last owner, for `n` lines (`n > 0`): the deepest owner of a scroll. -/
def lastOwner (m : FoldMap) (n : Nat) : Nat := m.owner (n - min n 1)

end FoldMap

/-- The screen rows of the editor from `top` (`scrollLine`): `rows[r] = (line, part)`. The part is
the text of the line, a row of display math below it, or a row of the header or of the block of a
band (`Band`). -/
structure ViewRows where
  /-- The first owner shown (`scrollLine`). -/
  top : Nat := 0
  /-- The line and the part of each screen row. -/
  rows : Array (Nat × RowPart) := #[]
deriving Inhabited

namespace ViewRows

/-- The rows for a screen of `h` rows from line `top` of `lineCount` lines, with `extra l` rows of
display math below line `l`. With bands (`map`), the first `skip` rows of the group of `top` are
above the screen, and hidden lines take no row. -/
def build (top h lineCount : Nat) (extra : Nat → Nat := fun _ => 0) (map : FoldMap := {})
    (skip : Nat := 0) : ViewRows := Id.run do
  let mut rows : Array (Nat × RowPart) := Array.mkEmpty h
  if map.isEmpty then
    let mut l := top
    while rows.size < h && l < lineCount do
      rows := rows.push (l, .text)
      for k in [1:extra l + 1] do
        if rows.size < h then rows := rows.push (l, .math k)
      l := l + 1
    return { top, rows }
  let top := map.owner top
  let mut l := top
  let mut skip := skip
  while rows.size < h && l < lineCount do
    let band? := map.bandAt? l
    let shown := band?.all (·.shown)
    let above := match band? with | some b => if l == b.first then b.above else 0 | none => 0
    let below := match band? with
      | some b => if !shown || l == b.last then b.below else 0
      | none => 0
    for k in [skip:above] do
      if rows.size < h then rows := rows.push (l, .header k)
    skip := skip - min skip above
    if shown then
      if skip == 0 then
        rows := rows.push (l, .text)
        for k in [1:extra l + 1] do
          if rows.size < h then rows := rows.push (l, .math k)
      skip := skip - min skip 1
    for k in [skip:below] do
      if rows.size < h then rows := rows.push (l, .block k)
    skip := 0
    l := map.next l
  return { top, rows := if rows.size > h then rows.extract 0 h else rows }

/-- The line and the part on screen row `r`. -/
def rowAt (v : ViewRows) (r : Nat) : Option (Nat × RowPart) := v.rows[r]?

/-- The screen row of the text of line `line`, when it is on screen. -/
def rowOf? (v : ViewRows) (line : Nat) : Option Nat :=
  if line < v.top then none else v.rows.findIdx? (· == (line, .text))

/-- The rows that hold content. -/
def total (v : ViewRows) : Nat := v.rows.size

/-- One more than the last line that a row shows (`v.top` when there is none). -/
def stopLine (v : ViewRows) : Nat := match v.rows.back? with | some (l, _) => l + 1 | none => v.top

end ViewRows

end Ideil.UI
