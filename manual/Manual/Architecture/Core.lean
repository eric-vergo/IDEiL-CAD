/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import Manual.Meta
import Ideil.Term.Width
import Ideil.Term.Screen
import Ideil.Core.Buffer
import Ideil.Core.Undo
import Ideil.Core.Document
import Ideil.Core.SavedTab
import Ideil.UI.State.Doc
import Ideil.Project.Document
import Ideil.Core.Path
import Ideil.Core.Text
import Ideil.Core.Hex
import Ideil.Core.JsonDepth
import Ideil.Core.Invisible
import Ideil.Core.Url
import Ideil.Core.KeyValue
import Ideil.Core.Num
import Ideil.Core.Ident
import Ideil.Core.Version
import Ideil.Core.AppIdentity
import Ideil.Core.Color

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open IdeilManual

#doc (Manual) "The Text Core" =>
%%%
tag := "arch-core"
htmlSplit := .never
%%%

`Ideil.Core` is the bottom of IDEiL. It holds these items:

* the text buffer that each editor tab holds, and its undo history
* the rules to read and write a file
* the small helpers that the layers above share: paths, hexadecimal digits, the `key = value`
  settings format, identifier characters.

Each module here is pure Lean with no imports outside the core library. Thus another program can
use each module as it is. {api}`Ideil.Project.Document` applies the file rules to a real file. It
is a project service, because it does IO. The regular-expression engine is also in this directory.
It has its own chapter, {ref "arch-regex"}[Regular Expressions].

# Positions
%%%
tag := "arch-core-pos"
%%%

A {name}`Ideil.Core.Pos` is a 0-based line and a 0-based *codepoint* column. All of the code base
uses one unit for columns: codepoints. It does not use UTF-8 bytes or UTF-16 code units. The
buffer, the lexers, the math scanner, the regex engine, the answers of the engines and the screen
model all count in codepoints. The conversions to other units occur only at the edges:

* When an answer arrives, the engines change the UTF-16 positions of the language server into
  codepoints.
* When the terminal layer draws a line, it changes codepoints into display cells
  ({ref "arch-term"}[The Terminal Layer]).

The order of `Pos` is lexicographic (line first), with `Ord`, `LT` and `LE` instances. Thus a range
is a pair of positions, and `a ≤ b` means "`a` comes first in the text".

# The Buffer
%%%
tag := "arch-core-buffer"
%%%

A {name}`Ideil.Core.Buffer` is an array of lines without their newlines, a cursor and a *goal
column*. The goal column is the column to which vertical motion tries to go back. Thus a move down
through a short line and on to a long line keeps the original column. The invariant is that there
is always at least one line. {name}`Ideil.Core.Buffer.ofLines` changes an empty array into one empty
line, and each operation keeps the invariant.

Each operation is *total*. Before an operation uses a position that is out of range, it clamps the
position ({name}`Ideil.Core.Buffer.clamp`). A stale cursor can come from before the text became
shorter, or from an engine that sends a position about an older version. Such a cursor can never
cause a crash of the editor or an index out of bounds. It goes to the nearest real position.

Thus the cursor that the structure holds can be out of range for a short time.
{name}`Ideil.Core.Buffer.cur` is the clamped cursor, and the operations read it.

The operations are in three groups:

: Movement

  {name}`Ideil.Core.Buffer.moveLeft`, `moveRight`, `moveUp`, `moveDown`, `moveHome`, `moveEnd`,
  `pageUp`, `pageDown`, the start and the end of the document, and the word motions
  {name}`Ideil.Core.Buffer.wordLeft` / `wordRight`. Left and right go across line boundaries. Up and
  down keep the goal column.

: Editing

  {name}`Ideil.Core.Buffer.insertChar`, {name}`Ideil.Core.Buffer.insertText` (text that can
  contain newlines), `insertNewline`, {name}`Ideil.Core.Buffer.backspace` and `delete` (both join
  lines at a line boundary), and {name}`Ideil.Core.Buffer.deleteRange`. Each operation puts the
  cursor where a user of an editor expects it: after inserted text, or at the start of a deleted
  range.

  Each operation cuts the edited line with {name}`Ideil.Core.Text.splitAtCol`. Backspace and Delete
  use {name}`Ideil.Core.Text.takeCol` and {name}`Ideil.Core.Text.dropCol`, which give the parts on
  the two sides of the deleted character, each copied one time. On an ASCII line, the codepoint
  count of the line (a stored number) is equal to its byte count. Thus the column is the byte
  offset. Thus an edit on a line of millions of characters costs the copies of its bytes.

  On a different line, a walk finds the cut. The walk starts from the cut of the last edit on that
  line, or from the nearer end of the line.

  The buffer keeps that cut (`hint`, a {name}`Ideil.Core.Text.ColHint` that the edit at the caret
  makes). The hint holds its line, the position and the column, with a proof that the position is
  that cut. The reads at the caret (the completion prefix, the bracket match, the word) also walk
  from the hint. Thus a key in the middle of a long line walks only as far as the caret moved.
  IDEiL uses string equality to find if the hint is about the line in the question. The runtime
  first answers this with a pointer comparison.

  The buffer holds the hint as a `Squash`, and in the logic each two values of a `Squash` are equal.
  Thus no statement about a buffer sees the hint. {name}`Ideil.Core.Text.posOfCol` reads the hint
  only through the proof that its answer does not depend on the hint. The theorems state the edits
  as the character lists calculate them:

  * `IdeilProofs.Core.Text.splitAtCol_eq`, `takeCol_eq` and `dropCol_eq` show that the cuts are
    equal to these lists on each path and with each hint.
  * `posOfCol_eq` and `window_hint` show that a hint changes no position and no window.

: Ranges and words

  * {name}`Ideil.Core.Buffer.ordered`: a range in text order, clamped.
  * {name}`Ideil.Core.Buffer.textRange`: the text of a half-open range, with the lines joined by
    `\n`.
  * {name}`Ideil.Core.Buffer.wordAt`: the run of word or symbol characters around a column.
  * `selectAll`.

Each function returns a new buffer. In compiled code, the reference count of a buffer that is used
only
one time shows that its array is not shared. Thus Lean updates that buffer in place. Thus when you
type
into a long file, Lean does not copy the file. If something still references the old buffer, the
first edit copies the array of line pointers one time. The line strings themselves are shared.

```lean (name := coreBufferEx)
open Ideil.Core in
#eval
  let b := Buffer.ofString "theorem foo : True"
  let b := (b.setCursor ⟨0, 8⟩).insertText "my_"
  (b.toString, b.cur)
```

```leanOutput coreBufferEx
("theorem my_foo : True", { line := 0, col := 11 })
```

The cost model is simple on purpose:

* An edit in a line builds the string of that line again. Its cost is linear in the length of the
  line.
* An edit that adds or removes lines builds the array of line pointers again. Its cost is linear in
  the number of lines.
* `insertText` builds the array again only one time, for any number of inserted lines. Thus a paste
  of forty thousand lines is one linear step, not forty thousand linear steps.

Source files have thousands of lines, and almost never more than a few tens of thousands. For such
files this model is sufficiently fast, so IDEiL has no rope or piece table. In exchange, the buffer
is a plain structure that the tests can print, compare and serialize with no special code. The
tests use this in all places.

:::callout "note"
A *word* has three meanings in IDEiL, each on purpose:

* Word motions and `wordAt` use {name}`Ideil.Core.Buffer.isWordChar`. A word character is an ASCII
  letter or digit, or one of `_ ' ! ?`. A non-ASCII character is also a word character, if it is
  not white space and not in a short list of operators (`→ ∀ λ ⟨ ⊢ ∧ …`). Thus `h₁`, `α'` and `é`
  are words.
* Whole-word search uses {name}`Ideil.Core.isIdentChar`. This rule follows the identifiers of Lean
  more strictly (no Latin-1 letters, no `λ Π Σ`).
* Syntax highlighting uses the rule of the lexer, which is exactly the rule of Lean
  ({ref "arch-lang"}[Languages and Lexers]).

If one rule replaced the other two, users can see a change in at least one place. Thus each rule
stays as its callers expect it. The module docstring of {api}`Ideil.Core.Ident` has the full table
of the identifier predicates in the code base and the users of each predicate.
:::

{name}`Ideil.Core.Buffer.identWordAt?` is the identifier under the cursor. It is the `wordAt` run,
if the run contains only word characters and does not start with a digit. Go to definition and the
documentation lookup both use it.

# Undo and Redo
%%%
tag := "arch-core-undo"
%%%

{name}`Ideil.Core.Undo` is a stack of steps, newest first, and a redo stack. A step holds a change
and the cursor to give back. The change takes the lines after its edits back to the lines before
them ({name}`Ideil.Core.LineChange`). It holds the number of lines kept at the start and at the end,
and the lines between them. The editor records an edit with the {name}`Ideil.Core.LineDiff` that it
calculates for other purposes ({name}`Ideil.Core.LineDiff.of`, the lines that the edit kept at the
two ends).

Thus the step holds only the lines that the edit replaced. The step of a typed character holds one
line, for any size of the file.

The history does not share the line array of the buffer. Undo and redo build the array again from
the change, at the cost of an edit that changes the line count. Two limits keep the history
bounded:

* The two stacks together keep at most `max limit 1` steps (1000 by default).
* Each stack has a separate `lineBudget` (two million lines by default).

After an edit, Undo or Redo, the stack that receives a step keeps the newest complete steps
that fit. If the newest step alone exceeds the line budget, the stack keeps only that step.
This rule also applies when an edit extends a group. Thus you can undo a large deletion or
redo a large paste. A file of 500,001 lines keeps 1000 steps of typing.

The lines of a buffer are one array. An edit of an array that an earlier state still holds copies
the array. Thus an edit costs time that is linear in the number of lines. In a file of 500,001
lines of 70 characters, one copy takes about 3 ms, and a frame of a line break or of an undo makes
a few copies. A timing test keeps this cost within its bound
({file}`LeanTests/LargeFileEdits.lean`).

The theorems say these facts:

* An undo after an edit gives back exactly the buffer before the edit. This is true for a
  `LineDiff` that describes the edit, and {name Ideil.Core.LineDiff.of}`LineDiff.of` always gives
  one (`IdeilProofs.Core.LineDiff.of_valid`).
* An immediate Redo after Undo gives back the same lines. An immediate Undo after Redo
  gives back the same buffer. These results do not restore steps that the line budget removed.
* The undo of a grouped edit goes back to the start of the group.
* The total number of steps stays in its limit. The trim keeps the line budget or one step.

Each step also records the position of the cursor *after* the edit that it precedes. Undo restores
the text before the edit. Redo then puts the cursor after the edit that it does again, not at the
position of the cursor when you pressed undo.

{name}`Ideil.Core.Undo.recordGrouped` merges runs of small edits into one step, as other editors
do. An edit continues the open group when all of these conditions are true:

* It is of the same kind: typing or deleting. Other edits never make a group.
* It comes in `gapMs` (one second) after the previous edit.
* It is contiguous on the same line. It starts where the previous edit left the cursor. For typing,
  this is one column to the right. For deleting, it is one column to the left or the same column.

Thus a move of the cursor to a different position ends a group without other action.
{name}`Ideil.Core.Undo.breakGroup` closes a group explicitly. The editor calls it after a jump, a
replacement or a change of split.

```lean (name := coreUndoEx)
open Ideil.Core in
#eval Id.run do
  let mut b := Buffer.ofString ""
  let mut u : Undo := {}
  for (c, t) in [('a', 0), ('b', 100), ('c', 200)] do
    let b' := b.insertChar c
    let d := LineDiff.of b.lines b'.lines
    u := u.recordGrouped b d b'.cur .typing t
    b := b'
  let some (_, before) := u.undo b | return ("", 0)
  return (before.toString, u.past.length)
```

```leanOutput coreUndoEx
("", 1)
```

Three keystrokes in the gap are one undo step, and the undo of that step restores the empty
buffer.

# Files on Disk
%%%
tag := "arch-core-document"
%%%

{name}`Ideil.Core.Document` holds what the editor must remember about a file in addition to its
text. {name}`Ideil.Core.Document.load` and the saves apply these rules. They
are defined in {api}`Ideil.Project.Document`, which does the IO.

: The final newline

  Load removes one final `\n` and remembers it (`finalNewline`). Thus a file of N lines, each with
  a newline at its end, shows N lines, not N lines and one empty line. Save adds the newline again.
  An empty file has no final newline, and it stays empty when you save it. The final newline of the
  file at load or at the last save is `savedFinalNewline`. A document whose final newline is not
  `savedFinalNewline` has a change to save. A recovery copy also holds the final newline of its
  tab, and the restore is one undo step.

: Line endings

  The editor shows each `\n`, `\r\n` and lone `\r` as one line break, so the cursor columns and the
  search see no `\r`. The tab keeps the kind of each line end beside the lines
  ({name}`Ideil.Core.Separators`, {name}`Ideil.Core.Document.Layout`). An edit changes the lines and
  their line ends together, as one undo step. A save writes each line with its own line end
  ({name}`Ideil.Core.Document.Layout.payload`). Thus a save does not change the line ends that the
  user did not edit. An edit that a command makes can put a `\r` in a line. A save stops with a
  message when the file that it writes would have other lines than the editor shows.

  A document also has one sequence for new line ends, LF or CRLF (`crlf`). Load counts the
  line ends of the file ({name}`Ideil.Core.Document.eolCounts`). The sequence is CRLF when `\r\n`
  and a lone `\r` together are more than half of the line ends, and LF in all other cases. A
  file with no line end is LF. A new line gets this sequence, and so does a paste, a completion and
  a code action. Change End of Line Sequence converts each line end. Load never writes the file.

: The saved file and the live text

  {name}`Ideil.Core.Document.SavedTab` holds the bytes of the last read or save of the tab
  ({name}`Ideil.Core.Document.FileImage`) and the live lines with their line ends
  ({name}`Ideil.Core.Document.FileState`). The tab has a change to save only when a save would write
  other bytes than these. The comparison of an edit in one line costs the same for each length of
  the file. A save freezes the text before the write, and the answer of the write names the save, so
  an edit during the write stays a change. After a rename in the Explorer, the saved bytes are only
  a reference: IDEiL reads the file under its new name before it takes them as the file
  ({name}`Ideil.Core.Document.SavedTab.reread`). The theorems of
  {file}`proofs/IdeilProofs/Core/SavedTab.lean` state these rules for each sequence of events.

: The text that Lean reads

  Lean reads a file with `String.crlfToLf`: `\r\n` is a line end, and a `\r` that no `\n` follows
  is not. The engine gets the text of the buffer with `\n` line ends, and reads it the same way.
  When the file has no lone `\r`, the engine thus gets the text that Lean reads from the file. When
  the file has a lone `\r`, the buffer has a line end there, and Lean reads a different text. A read
  and a save then set `leanDiffers` ({name}`Ideil.Core.Document.Baseline.inputAgrees`). The tab has
  no change to save, but it cannot take the double tick
  ({name}`Ideil.UI.EditorDoc.checkSource?`, {ref "arch-engine"}[The Engine]), and the message line
  gives the reason. Change End of Line Sequence and a save make the two texts agree.

  A tab with no saved bytes (a new file, a file that is gone) has the rule of the pure document
  functions. The text of a save is a function of the lines, the final newline and the sequence
  ({name}`Ideil.Core.Document.encode`), and the tab has a change to save when one of them changes
  ({name}`Ideil.Core.Document.unsaved`). The theorems of
  {file}`proofs/IdeilProofs/Core/Document.lean` state that rule. The tests of
  {file}`LeanTests/LineEndings.lean` test the two rules on the tabs of the product.

: Changed on disk

  `mtime` and `node` are what was at the path at load or at the last save
  ({name}`Ideil.Core.Document.recorded`). This is the file, by its modification time, device, inode
  and size, or no file. `save` writes through {name}`Ideil.Rt.IO.writeChecked`, which follows the
  pure decision {name}`Ideil.Core.SaveStep.decide`:

  * It creates the file only where there is no file (an exclusive create).
  * It replaces only the recorded file (a swap of names, checked again).
  * If a different file is there, the answer is
    {name}`Ideil.Core.Document.SaveResult.changedOnDisk`, and nothing is written.

  An answer of Overwrite gives the file that the conflict found
  ({name}`Ideil.Core.Recorded.ofFound`). Thus IDEiL never loses an edit by another program without
  a message. This is also true for a file that came into view at a path that the tab knew as empty.

: Unreadable files

  A file that IDEiL cannot read opens as an empty buffer with `loadError` set. Examples are a file
  that is not UTF-8, a directory, or a file with no permission. IDEiL refuses to save such a buffer.
  Thus IDEiL never replaces a file that it did not read with an empty file.

The pure halves of these rules are separate functions. {name}`Ideil.Core.Document.decode` makes
the buffer of a file text: it counts the line ends one time
({name}`Ideil.Core.Document.eolCounts`), and gives the sequence
({name}`Ideil.Core.Document.EolCounts.majorityCrlf`, which {name}`Ideil.Core.Document.detectCrlf`
also uses), the text with `\n` line ends ({name}`Ideil.Core.Document.toLfWith`, which
{name}`Ideil.Core.Document.toLf` also uses) and the lines ({name}`Ideil.Core.Document.parse`).
{name}`Ideil.Core.Document.encode` makes a text with one sequence of line ends from a buffer. The
engine gets this text with LF. {name}`Ideil.Core.Document.decodeLayout` and
{name}`Ideil.Core.Document.Layout.payload` change a file text into lines with their line ends and
back. Thus you can do tests on the functions that the product uses, without a file. This file has
two `\r\n` line ends and one `\n`, so a new line gets CRLF, and a save writes the bytes of the file:

```lean (name := coreDocEx)
open Ideil.Core in
#eval
  let raw := "a\r\nb\nc\r\n"
  let x := Document.decode raw
  let back := (Document.decodeLayout raw true).payload
  (x.buf.lines, x.finalNewline, x.crlf, x.leanDiffers,
    back.toOption == some raw)
```

```leanOutput coreDocEx
(#["a", "b", "c"], true, true, false, true)
```

`load` and `save` make their file system calls through {api}`Ideil.Rt.IO`
({ref "arch-rt"}[The Runtime Layer]), not through `IO.FS` of the toolchain. For this reason they
are in {api}`Ideil.Project.Document`, above the runtime. The record and the pure halves of the
rules stay here, below all other layers.

# Shared Helpers
%%%
tag := "arch-core-helpers"
%%%

The remaining modules are small. Each module exists because more than one layer used the same
function, and private copies can become different over time. Each module states its contract
precisely. This includes the places where two functions that look similar must stay different.

: {api}`Ideil.Core.Path` — paths as text

  Pure path arithmetic with no access to the file system. The arguments put the *subject first*
  (`relTo? p root` is `p` relative to `root`), so that dot notation reads naturally. There are two
  normalizations on purpose:

  * {name}`Ideil.Core.Path.normPath` is purely textual. It keeps a `..` that it cannot apply (the
    rule of the file tree).
  * {name}`Ideil.Core.Path.normPathRooted` removes a leading `..`, and keeps `..` at the root at the
    root (the rule of the project setup).

  In the same way, `relTo?` answers `none` outside the root and at the root itself (the rule of
  git). {name}`Ideil.Core.Path.relToOr` falls back to the path itself (the rule of the file tree).

: {api}`Ideil.Core.Text` — strings

  Padding, `takeWithin`, {name}`Ideil.Core.Text.plural`, `leadingSpaces` (which reads only the
  leading blanks) and `oneLine`. `takeWithin` gives the longest prefix whose widths fit a budget.
  The caller gives the width function, so the same code measures terminal cells and GUI points.
  Lengths are in codepoints, if no width function is given.

  The limits for very long lines are here:

  * {name}`Ideil.Core.Text.renderLimit`: 10,000 codepoints are drawn, as in
    `editor.stopRenderingLineAfter` of VS Code.
  * {name}`Ideil.Core.Text.tokenLimit`: 20,000. A longer line is not tokenized (`tooLongToLex`).

  The helpers that read only what is shown are also here. They are `shownPart`, `cutForView`,
  `window` (by bytes on an ASCII line), `lineEndFrom`, `cutLongLines` and `overflowCount`. The last
  one gives the size text of the marker.

: {api}`Ideil.Core.Hex` — hexadecimal digits

  {name}`Ideil.Core.Hex.hexVal?` and the formatters. Each caller has a contract for the output case:

  * Theme files, the color picker and percent-encoding print upper case
    ({name}`Ideil.Core.Hex.hexByteUpper`, `rgbHexUpper`).
  * Cache file names and test logs print lower case ({name}`Ideil.Core.Hex.hexLower`).

  Both cases name files on disk or are compared byte for byte, so neither case can change.

: {api}`Ideil.Core.CodeWords` — the words of a line of Lean code

  {name}`Ideil.Core.codeOfLine` cuts a line at its `--` comment, and {name}`Ideil.Core.codeWords`
  gives the words that are left. The tests for a command such as `#cad` in a text that is not parsed
  read them. When one line cannot tell, a word is kept.

: {api}`Ideil.Core.Url` — percent-decoding

  {name}`Ideil.Core.Url.percentDecode` decodes `%HH` as bytes and then decodes the bytes as UTF-8.
  Thus `%E2%80%99` is `’`. It answers `none` for a malformed escape or for UTF-8 that is not valid.
  `+` is not a space. The site server and the relative links of the Markdown preview share it.

: {api}`Ideil.Core.JsonDepth` — the nesting cap for JSON

  One scan over the bytes of a JSON text counts how deep its arrays and objects nest. A bracket in
  a string does not count. The scan stops at the first level past
  {name}`Ideil.Core.JsonDepth.maxDepth` (512). The real files nest about ten levels deep. The JSON
  readers of the project ({api}`Ideil.Project.JsonCap`) refuse such a text immediately, before a
  parser runs.

: {api}`Ideil.Core.KeyValue` — the settings format

  The parts of the line-based `key = value` format that the configuration, session and theme files
  share:

  * `#` comments and blank lines are skipped.
  * A byte-order mark is ignored.
  * Booleans are written `on` / `off`. {name}`Ideil.Core.KeyValue.parseBool?` also reads
    `true`/`false`/`1`/`0`.

  The formats are different in one rule, which is a parameter of
  {name}`Ideil.Core.KeyValue.splitKV?`: whether a value can itself contain `=`.

: {api}`Ideil.Core.Num`, {api}`Ideil.Core.Ident`, {api}`Ideil.Core.Version`

  * {name}`Ideil.Core.clampTo` clamps a value to a closed range. When the range is empty, the lower
    bound wins.
  * The identifier predicate {name}`Ideil.Core.isIdentChar`, and the identifier under the cursor.
  * {name}`Ideil.version`, the version string that the binaries print.

: {api}`Ideil.Core.Invisible` — bidirectional and invisible characters

  {name}`Ideil.Core.Invisible.kind?` classifies the characters that make text read differently from
  what Lean reads: the bidirectional controls and the invisible format characters. The screen draws
  each one as its one-cell marker ({name}`Ideil.Core.Invisible.markerOf`).
  {name}`Ideil.Term.charWidth` gives them one cell, and this includes U+034F, U+115F and U+3164.

  {name}`Ideil.Core.Invisible.visibleName` writes a name for the quit dialog and the message line.
  Each character that two names can show alike becomes its code, for example `⟨U+200B⟩`. These
  characters include the combining marks and the unassigned and private-use code points. Their
  ranges are in {api}`Ideil.Core.CharClass`, which {file}`scripts/gen-casefold.py` generates from
  the Unicode data with the case folding table.

  {name}`Ideil.Core.Invisible.Scan` keeps the counts for each line of a document, for the Problems
  row of a file that holds such characters. It reads again only the lines that changed. For a line
  changed in place, the count starts from the line that it replaced
  ({name}`Ideil.Core.Invisible.lineCountAfter`). The shared start and end are compared at memory
  speed, and only the part between them is read.

  A byte check ({name}`Ideil.Core.Invisible.mayHold`, on the lead bytes
  `C2 CD D8 E1 E2 E3 EF F3`) passes over lines without such characters with one read of their
  bytes. A C0 control or DEL shows as its glyph from the Control Pictures block of Unicode
  ({name}`Ideil.Core.Invisible.controlShown`), and a tab shows as a blank. This is the same as
  `editor.renderControlCharacters` of VS Code. {name Ideil.Term.Screen.safeChar}`Screen.safeChar`
  applies the two rules to each cell and to each text that the app did not write.

: {api}`Ideil.Core.Color` — color science

  The arithmetic that the theme designer uses. An 8-bit color ({name}`Ideil.Core.Color.Rgb`) goes
  to linear light and to the OKLab of Björn Ottosson, and back. It also goes to the polar form of
  OKLab, OKLCH (lightness, chroma, hue in degrees), and back.

  {name}`Ideil.Core.Color.gamutMap` brings an OKLCH color inside sRGB as CSS Color 4 does it. It
  does a binary search on chroma, at the same lightness and hue. It searches for a color whose
  clipped version is in the just-noticeable difference 0.02 (ΔE OK) of it. The result is always
  inside sRGB. {name}`Ideil.Core.Color.relLum` and {name}`Ideil.Core.Color.contrast` are the
  relative luminance and the contrast ratio of WCAG 2 (no APCA).

  {name}`Ideil.Core.Color.solveL` finds a lightness for a given hue and chroma. At this lightness, a
  color first gets to a contrast target on the lighter or the darker side of a background. It
  tests the rounded 8-bit color, so the answer is also correct when written as hex. It tells you
  when even white or black does not get to the target.

  A simulation of color blindness applies a 3×3 matrix in linear light
  ({name}`Ideil.Core.Color.simulateWith`). The matrices themselves are not included
  ({name}`Ideil.Core.Color.simulate?` answers `none`), because the published values have no stated
  terms of use. The theme designer has no view for color blindness.

```lean (name := corePathEx)
open Ideil.Core in
#eval
  let p : System.FilePath := "../a/./b"
  ((Path.normPath p).toString,
   (Path.normPathRooted p).toString,
   Path.relTo? "/w/src/A.lean" "/w",
   Url.percentDecode "it%E2%80%99s%20here")
```

```leanOutput corePathEx
("../a/b", "a/b", some "src/A.lean", some "it’s here")
```

# Testing
%%%
tag := "arch-core-tests"
%%%

The unit suite (`ideil-test`, {file}`LeanTests/Unit.lean`) covers the core with these tests:

* buffer edits and motions through the reducer
* the round trips of the final newline and of the end-of-line sequence (LF, CRLF, mixed, a lone
  `\r`)
* an empty file that stays empty
* a file that is not text. The editor opens no tab for it.

The overwrite dialog that a `changedOnDisk` answer opens has its own stub tests
({file}`LeanTests/DialogsMouse.lean`). The runtime suite checks the UTF-8 error that names the
incorrect byte.

The shared helpers have their own suite ({file}`LeanTests/SharedHelpers.lean`). It fixes the rules
that this chapter calls deliberate:

* the two path normalizations on the same inputs
* the two `relTo` functions
* the output case of each hex formatter
* the rule of each settings format about `=` in a value.

Thus a future clean-up cannot merge them by accident.

The color core has its own suite ({file}`LeanTests/ThColor.lean`). It holds these tests:

* published OKLab values of the sRGB primaries and white
* known WCAG ratios
* seeded property tests of the round trips, the gamut mapping and the lightness solver.

 See {ref "arch-testing"}[The Test System].

# Modules
%%%
tag := "arch-core-modules"
%%%

: {api}`Ideil.Core.Buffer`

  `Pos` and `Buffer`: lines, cursor, goal column. Movement, editing, ranges and words.

: {api}`Ideil.Core.Undo`

  The undo stack of line changes, its limits, and edit grouping.

: {api}`Ideil.Core.Document`

  The document record. The pure halves of the final-newline and end-of-line rules.

: {api}`Ideil.Core.Separators`, {api}`Ideil.Core.FileState`, {api}`Ideil.Core.SavedTab`

  The line ends of a file, one tag for each line or one for the whole file. The saved bytes of a tab
  against its live text. The reads, saves and renames of a tab, as events.

: {api}`Ideil.Core.SaveCheck`

  What a save can do. The decision uses what the tab recorded of its file and what is at the path
  now ({name}`Ideil.Core.SaveStep.decide`).

: {api}`Ideil.Project.Document` (a project service)

  Load and save with the rules for the final newline, the end-of-line sequence, a file changed on
  disk and an unreadable file.

: {api}`Ideil.Core.Path`, {api}`Ideil.Core.Text`, {api}`Ideil.Core.Hex`, {api}`Ideil.Core.Url`

  Textual paths, strings, hexadecimal digits, percent-decoding.

: {api}`Ideil.Core.KeyValue`, {api}`Ideil.Core.Num`, {api}`Ideil.Core.Ident`,
{api}`Ideil.Core.Version`

  The `key = value` settings format, clamping, identifier characters, the version string.

: {api}`Ideil.Core.AppIdentity`

  The identity of the app: its name, the name of its bundle, the bundle identifier, its executable
  and the folder name of its settings and caches. The paths of the settings, caches and the
  bundle use these names.

: {api}`Ideil.Core.Invisible`

  Bidirectional and invisible characters: their class, marker and name, and the scan of each
  document.

: {api}`Ideil.Core.Color`

  OKLab and OKLCH, gamut mapping, WCAG 2 contrast, the lightness solver, the machinery of a
  simulation of color blindness (no matrices).

: {api}`Ideil.Core.Regex`

  The regular-expression engine: {ref "arch-regex"}[Regular Expressions].
