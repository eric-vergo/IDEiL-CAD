/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.Core.Buffer
import Ideil.Core.LineDiff
import Ideil.Core.Separators
import Ideil.Core.SaveCheck
import Ideil.Core.TextOrigin

/-!
# Documents

What IDEiL knows about the file of a buffer, and the pure conversions between file text and buffer
text. `Ideil.Project.Document` loads and saves files (`Document.load`, `Document.savePending`,
`Document.saveImage`).

When IDEiL loads a file, it removes one final `\n` and records it in `finalNewline`. Thus, a file of
N lines, each with a newline at its end, shows N lines. A save adds the newline again. See
`docs/design/editor-buffer.md`.

The tab of a file keeps every line end: `Layout` records each boundary beside the lines, and its
`payload` makes the text of a save. It checks that a read of this text preserves the visible lines,
the final newline and each physical boundary. `Baseline` compares the payload with an independent
read or successful write (`Ideil.Core.SavedTab`).

The second form of a text is uniform: one sequence for every line end (`encode`). The engine gets it
with `\n`. The change test of a tab without a saved image compares lines, the final newline and
the sequence (`unsaved`). It cannot distinguish mixed sequences with the same majority.

The record carries these rules:

* One sequence for new line ends (`crlf`): `\r\n` (CRLF) or `\n` (LF). A load
  takes the sequence that most line ends of the file use (`detectCrlf`; a lone `\r` counts with
  CRLF, and a file without a line end is LF). Change End of Line Sequence converts every line end.
  A load never writes the file.
* Lean reads a file with `String.crlfToLf`: `\r\n` is a line end, and a `\r` that no `\n` follows
  is not. `leanDiffers` is true when Lean reads the file as a different text than the text of the
  buffer: after a load or a save of a file that has such a `\r`. No check of the buffer's text then
  counts for the file (`Ideil.UI.EditorDoc.checkSource?`).
* `mtime` and `node` are what IDEiL saw of the file at load or at the last save (`recorded`). That
  is its modification time, device, inode and size, or no file at all (`mtime` none). `save` writes
  only when the path holds that file, or nothing (`Ideil.Core.SaveStep.decide`). If a different file
  is in its place, that is a conflict, and the editor asks about it.
* A file that IDEiL cannot read (not UTF-8, a directory, no permission) opens as an empty buffer
  with `loadError` set. IDEiL refuses to save it.
* A save keeps an empty file that exists empty.
-/

namespace Ideil.Core

/-- What IDEiL knows about the file of a buffer. This is its path, its conventions for line ends and
the final newline, its modification time, and its load error. -/
structure Document where
  /-- The file's path. -/
  path : System.FilePath
  /-- Name shown in the status bar (path relative to the cwd when inside it). -/
  displayName : String := path.toString
  /-- True if the file ends in `\n` (new files have `true` by default). -/
  finalNewline : Bool := true
  /-- The final newline of the file at load or at the last save (`finalNewline` then). A document
  whose `finalNewline` differs from it has a change to save, as a changed line does. -/
  savedFinalNewline : Bool := true
  /-- True if the file existed when it was loaded. -/
  existed : Bool := false
  /-- True if the buffer has changes that are not saved. -/
  dirty : Bool := false
  /-- True if the end-of-line sequence is `\r\n` (CRLF), false for `\n` (LF). A load takes the
  sequence that most line ends of the file use (`detectCrlf`); a new file has LF. -/
  crlf : Bool := false
  /-- The end-of-line sequence of the file at load or at the last save (`crlf` then). A document
  whose `crlf` differs from it has a change to save, as a changed line is. -/
  savedCrlf : Bool := false
  /-- True if Lean reads the file, as it was at load or at the last save, as a different text than
  the text of the buffer then (`Decoded.leanDiffers`, `encodeDiffers`). A document with this mark
  has a change to save (`unsaved`). -/
  leanDiffers : Bool := false
  /-- Modification time at load / last save (`none`: no file was there, or the tab saw it go). -/
  mtime : Option (Nat × Nat) := none  -- (seconds, nanoseconds) from `Ideil.Rt.IO.stat`
  /-- `(device, inode, size)` of the file at load / last save, when known (`recorded`). -/
  node : Option (Nat × Nat × Nat) := none
  /-- Where the text comes from: the physical path at which it was read, or to which it was last
  saved, with the digest of the file's text then. The value is `none` for a text that no file gave
  (a new file), and its place is `nowhere` when IDEiL cannot tell the path. A symbolic link in
  `path` can lead to another file later, and the text of the tab can stay. Thus
  workspace trust asks about this place and about the place to which `path` leads now
  (`Ideil.Project.Trust.forText`). An edit does not change it. Only a new reading of the file or a
  save does. -/
  readAt : Option TextOrigin := none
  /-- The reason why IDEiL did not load the file. IDEiL never saves such a document. -/
  loadError : Option String := none
deriving Inhabited

namespace Document

/-- Splits file text into a buffer and a flag that is true if the text ends with a newline. An empty
file has no final newline (thus, it stays empty when it is saved). -/
def parse (text : String) : Buffer × Bool :=
  if text.endsWith "\n" then
    let b := Buffer.ofString text
    (Buffer.ofLines b.lines.pop, true)
  else
    (Buffer.ofString text, false)

/-- The line ends of a text by kind. -/
structure EolCounts where
  /-- The `\n` that follow no `\r`. -/
  lf : Nat := 0
  /-- The `\r\n` pairs. -/
  crlf : Nat := 0
  /-- The `\r` that no `\n` follows. -/
  cr : Nat := 0
deriving Repr, BEq, Inhabited

/-- The line ends of the UTF-8 bytes `b` by kind, from byte `i` on, with the counts so far
(`lf`, `crlf`, `cr`). -/
@[specialize] def eolCountsFrom (b : ByteArray) (i lf crlf cr : Nat) : EolCounts :=
  if h : i < b.size then
    let x := b[i]
    if x == 10 then eolCountsFrom b (i + 1) (lf + 1) crlf cr
    else if x == 13 then
      if h' : i + 1 < b.size then
        if b[i + 1] == 10 then eolCountsFrom b (i + 2) lf (crlf + 1) cr
        else eolCountsFrom b (i + 1) lf crlf (cr + 1)
      else eolCountsFrom b (i + 1) lf crlf (cr + 1)
    else eolCountsFrom b (i + 1) lf crlf cr
  else { lf, crlf, cr }
termination_by b.size - i

/-- The line ends of `text` by kind. The function reads each byte of the text one time. -/
def eolCounts (text : String) : EolCounts := eolCountsFrom text.toUTF8 0 0 0 0

/-- True if the end-of-line sequence of a text with the line ends `c` is `\r\n`. This is the rule
of VS Code: CRLF when `\r\n` and lone `\r` together are more than half of the line ends, LF
otherwise, and LF when the text has no line end (a new or empty file, and a file of one line). -/
def EolCounts.majorityCrlf (c : EolCounts) : Bool :=
  2 * (c.crlf + c.cr) > c.lf + c.crlf + c.cr

/-- True if the end-of-line sequence of `text` is `\r\n` (`EolCounts.majorityCrlf` of its line
ends). -/
def detectCrlf (text : String) : Bool := (eolCounts text).majorityCrlf

/-- `toLf text` when `c` is `eolCounts text`. The value is `text` itself when it has no `\r`, and
`text.crlfToLf` (the text that Lean reads) when each `\r` is before a `\n`. With a lone `\r`, it is
`text.crlfToLf` with each `\r` that stays changed to `\n`. -/
def toLfWith (c : EolCounts) (text : String) : String :=
  if c.crlf + c.cr == 0 then text
  else if c.cr == 0 then text.crlfToLf
  else text.crlfToLf.map fun ch => if ch == '\r' then '\n' else ch

/-- File text as the buffer sees it: each `\r\n` and each lone `\r` becomes `\n`. A text without
`\r` is given back as it is. -/
def toLf (text : String) : String := toLfWith (eolCounts text) text

/-- A file text as a document holds it (`decode`). -/
structure Decoded where
  /-- The lines of the text (`toLf`, `parse`). -/
  buf : Buffer
  /-- True if the text ends in a line end. -/
  finalNewline : Bool
  /-- True if the end-of-line sequence of the text is `\r\n` (`detectCrlf`). -/
  crlf : Bool
  /-- True if the text has a `\r` that no `\n` follows. Lean does not read such a `\r` as a line
  end, and `buf` has a line end there. When this is false, the text of `buf` with its final newline
  is `String.crlfToLf` of the file text, which is the text that Lean reads. -/
  leanDiffers : Bool

/-- File text as a buffer, with its final newline (`parse`), its end-of-line sequence
(`detectCrlf`) and the mark of a text that Lean reads differently (`Decoded.leanDiffers`). The line
ends are counted one time (`eolCounts`). -/
def decode (text : String) : Decoded :=
  let c := eolCounts text
  let (buf, finalNewline) := parse (toLfWith c text)
  { buf, finalNewline, crlf := c.majorityCrlf, leanDiffers := c.cr != 0 }

/-- The end-of-line sequence that a tab with the sequence `current` takes from a copy of its text
(a recovery copy): that of `text` (`detectCrlf`) when it has a line end, and `current` if not. -/
def copyCrlf (text : String) (current : Bool) : Bool :=
  let c := eolCounts text
  if c == {} then current else c.majorityCrlf

/-- The lines of a file text as Lean and git count them: `\n` and `\r\n` end a line, and a `\r`
that no `\n` follows stays in its line (`String.crlfToLf`, `parse`). They are the lines of the
buffer of a document of this text that has no change to save. -/
def leanLines (text : String) : Array String := (parse text.crlfToLf).1.lines

/-- The document of a file at `path` that holds the text `x`. The end-of-line sequence of `x` is
that of the file. The document has a change to save when Lean reads the file as a different text
(`Decoded.leanDiffers`). -/
def Decoded.doc (x : Decoded) (path : System.FilePath) (displayName : String) : Document :=
  { path, displayName, finalNewline := x.finalNewline, savedFinalNewline := x.finalNewline,
    existed := true, crlf := x.crlf, savedCrlf := x.crlf, leanDiffers := x.leanDiffers,
    dirty := x.leanDiffers }

/-- The file text of buffer `b` with its final newline and end-of-line sequence: the lines of `b`
with the sequence between them (`\r\n` when `crlf`, and `\n` if not), and the sequence at the end
with `finalNewline`. This uniform conversion also gives the engine its LF text when `crlf` is
false. A trailing empty line and a hidden final newline can give identical text. -/
def encode (b : Buffer) (finalNewline crlf : Bool) : String :=
  let eol := if crlf then "\r\n" else "\n"
  let s := eol.intercalate b.lines.toList
  if finalNewline then s ++ eol else s

/-- True if Lean reads `encode b finalNewline crlf` as a different text than
`encode b finalNewline false`, the text with `\n` line ends that the engine gets. That is a CRLF
text in which a line that has a line end after it ends in `\r`: Lean reads the `\r\r\n` there as
`\r` and a line end. -/
def encodeDiffers (b : Buffer) (finalNewline crlf : Bool) : Bool :=
  crlf && b.lines.size.any fun i _ =>
    (finalNewline || i + 1 < b.lines.size) && b.lines[i].endsWith "\r"

/-- True if `d` has a change to save, when `linesDiffer` says if its lines differ from the saved
lines. The other changes are a final newline that is not that of the file (`savedFinalNewline`), an
end-of-line sequence that is not that of the file (`savedCrlf`), and a file that Lean reads as a
different text (`leanDiffers`). The lines, the final newline and the sequence make the text of the
uniform projection (`encode`). This test does not compare the original physical boundaries. -/
def unsaved (d : Document) (linesDiffer : Bool) : Bool :=
  linesDiffer || d.finalNewline != d.savedFinalNewline || d.crlf != d.savedCrlf || d.leanDiffers

/-- `d` after a save wrote `encode b d.finalNewline d.crlf` to its file. The final newline and the
end-of-line sequence of the file are those of `d`. The document has no change to save, unless Lean
reads the written text differently (`encodeDiffers`). -/
def saved (d : Document) (b : Buffer) : Document :=
  let differs := encodeDiffers b d.finalNewline d.crlf
  { d with existed := true, savedFinalNewline := d.finalNewline, savedCrlf := d.crlf,
           leanDiffers := differs, dirty := differs }

/-- What the document recorded of its file (`Recorded`). It is the file with its modification time
(and device, inode and size when known). It is no file when no time is recorded. -/
def recorded (d : Document) : Recorded :=
  match d.mtime with
  | some t => .file { mtime := t, node := d.node }
  | none => .absent

/-- `d` with `r` recorded as its file (`recorded`). -/
def withRecorded (d : Document) (r : Recorded) : Document :=
  match r with
  | .file s => { d with mtime := some s.mtime, node := s.node }
  | .absent => { d with mtime := none, node := none }

/-- `d` with the file `id` recorded. -/
def withFile (d : Document) (id : FileId) : Document := d.withRecorded (.file id.stamp)

/-- The value of `readAt` for a text whose place IDEiL cannot tell. No file has this path, and
workspace trust refuses such a text. -/
def nowhere : System.FilePath := "/"

/-- `path` relative to `cwd` if it lies inside it, else unchanged. -/
def relativeName (cwd path : System.FilePath) : String :=
  let pre := cwd.toString ++ "/"
  let p := path.toString
  if p.startsWith pre then String.ofList (p.toList.drop pre.length) else p

/-- Visible lines, physical boundaries and the independent preference for a new line end. -/
structure Layout where
  /-- A nonempty array of visible lines without their line ends. -/
  lines : Array String
  /-- True when the last line ends in a hidden boundary. -/
  finalNewline : Bool
  /-- True when Enter inserts CRLF. -/
  crlf : Bool
  /-- One tag after each line except an unterminated final line. -/
  separators : Separators

/-- Reads all line ends. With `hideFinal` false the last boundary leaves a visible empty line. -/
def decodeLayout (text : String) (hideFinal : Bool) : Layout :=
  let s := LineScan.read text
  let finalNewline := hideFinal && !s.lines.isEmpty && s.tail.isEmpty
  let lines := if finalNewline then s.lines else s.lines.push s.tail
  { lines, finalNewline, crlf := detectCrlf text, separators := s.ends }

namespace Layout

/-- True for a nonempty buffer with exactly one tag per boundary. -/
def aligned (x : Layout) : Bool :=
  !x.lines.isEmpty && x.separators.size == x.lines.size - 1 + x.finalNewline.toNat

/-- The physical state of this layout. -/
def endings (x : Layout) : Endings := ⟨x.separators, x.finalNewline, x.crlf⟩

/-- Applies the boundary changes in text edit order. The resulting lines must have the
corresponding number of boundaries. The returned changes pair with the inverse text edit. -/
def editEnds (x : Layout) (lines : Array String) (changes : List EndChange) :
    Option (Layout × List EndChange) := do
  guard x.aligned
  let (e, back) ← x.endings.run changes
  let y : Layout := ⟨lines, e.finalNewline, e.crlf, e.tags⟩
  guard y.aligned
  return (y, back)

private def change (x : Layout) (start count : Nat) (ins : Separators) : EndChange :=
  ⟨start, count, ins, x.finalNewline, x.crlf⟩

private def preferred (x : Layout) : Separator := if x.crlf then .crlf else .lf

/-- The boundary change for a selection from line `start` into line `stop`.
The boundary after the suffix stays in place, including a hidden final newline. -/
def selection (x : Layout) (start stop : Nat) (ins : Separators) : Option EndChange :=
  if x.aligned && start ≤ stop && stop < x.lines.size then
    some (x.change start (stop - start) ins)
  else none

private def result (x : Layout) (c : EndChange) : Separators :=
  x.separators.splice c.start c.count c.ins

/-- Changes the boundaries in a visible selection. A cut cannot consume a hidden final newline.
The caller applies the corresponding change to the lines in the same transaction. -/
def cut (x : Layout) (start stop : Nat) (ins : Separators) : Option Separators :=
  (x.selection start stop ins).map x.result

/-- Splits a visible line using the insertion preference. -/
def split (x : Layout) (line : Nat) : Option Separators :=
  x.cut line line (.uniform x.preferred 1)

/-- Joins a visible line with its successor. -/
def join (x : Layout) (line : Nat) : Option Separators :=
  x.cut line (line + 1) (.uniform .lf 0)

/-- Replaces a visible span with the literal boundaries of the inserted text. -/
def replace (x : Layout) (start stop : Nat) (text : String) : Option Separators :=
  x.cut start stop (LineScan.read text).ends

/-- Copies lines in `[start, stop)`. At an unterminated end of file the new connection
uses the insertion preference. -/
def copyBlock (x : Layout) (start stop : Nat) : Option EndChange :=
  let s := x.separators
  if !x.aligned || start > stop || stop > x.lines.size then none
  else if start = stop then some (x.change (min stop s.size) 0 (.uniform .lf 0))
  else if stop ≤ s.size then some (x.change stop 0 (s.slice start stop))
  else some (x.change s.size 0 ((Separators.uniform x.preferred 1).append (s.slice start s.size)))

/-- Duplicates visible lines in `[start, stop)`. An empty range has no effect. -/
def duplicate (x : Layout) (start stop : Nat) : Option Separators :=
  (x.copyBlock start stop).map x.result

/-- Deletes whole lines in `[start, stop)`. An unterminated last line takes the preceding
boundary. Deleting all lines leaves one empty line without a final newline. -/
def eraseBlock (x : Layout) (start stop : Nat) : Option EndChange :=
  let n := x.separators.size
  if !x.aligned || start > stop || stop > x.lines.size then none
  else if start = 0 && stop = x.lines.size then
    some ⟨0, n, .uniform .lf 0, false, x.crlf⟩
  else some (x.change (min stop n - (stop - start)) (stop - start) (.uniform .lf 0))

/-- Exchanges two nonempty adjacent blocks. At an unterminated end of file, the line
that leaves the last position takes the boundary of the line that enters that position. -/
def swapBlocks (x : Layout) (start pivot stop : Nat) : Option EndChange :=
  let s := x.separators
  if !x.aligned || start ≥ pivot || pivot ≥ stop || stop > x.lines.size then none
  else
    let right := s.slice pivot stop
    let ins := if stop ≤ s.size then right.append (s.slice start pivot)
      else (right.append (s.slice (pivot - 1) pivot)).append (s.slice start (pivot - 1))
    some (x.change start (min stop s.size - start) ins)

/-- Sets the hidden final newline. An existing boundary keeps its physical value. -/
def setFinal (x : Layout) (on : Bool) : Option EndChange :=
  if !x.aligned then none
  else if on = x.finalNewline then some (x.change x.separators.size 0 (.uniform .lf 0))
  else some ⟨x.lines.size - 1, x.finalNewline.toNat, .uniform x.preferred on.toNat, on, x.crlf⟩

/-- Why a layout has no safe file payload. -/
inductive Failure where
  /-- The buffer is empty or the boundary count is incorrect. -/
  | misaligned
  /-- A CR and LF across an empty line would fuse on reload. -/
  | fusion
  /-- A line contains a literal CR or LF that changes the layout on reload. -/
  | embedded
deriving Repr, DecidableEq

/-- True if this LF would combine with the preceding CR across an empty line. -/
def collision (lines : Array String) (ends : Array Separator) (i : Nat) (e : Separator) : Bool :=
  i > 0 && e == .lf && ends[i - 1]? == some .cr && lines[i]? == some ""

/-- An optional edit for a collision. Change only each affected LF to CRLF, adding one byte.
The caller must request this edit explicitly and check the proposed layout with `payload`. -/
def repair (x : Layout) : Layout :=
  let es := x.separators.values
  let fixed := es.mapIdx fun i e => if collision x.lines es i e then .crlf else e
  { x with separators := .explicit fixed }

/-- True for identical visible lines, boundary positions and kinds, independent of preference. -/
def agrees (x y : Layout) : Bool :=
  sameLines x.lines y.lines && x.finalNewline == y.finalNewline &&
    x.separators.values == y.separators.values

/-- Produces file text only when reloading with the same EOF convention gives the same layout.
This whole-file operation belongs in a save or recovery task. It never repairs a layout. -/
def payload (x : Layout) : Except Failure String :=
  if !x.aligned then .error .misaligned
  else
    let es := x.separators.values
    let text := Separators.render "" x.lines.toList es.toList
    if x.agrees (decodeLayout text x.finalNewline) then .ok text
    else if es.size.any fun i h => collision x.lines es i es[i] then .error .fusion
    else .error .embedded

/-- The LF projection after the engine applies its own CRLF normalization. -/
def engineText (x : Layout) : String :=
  (encode { lines := x.lines } x.finalNewline false).crlfToLf

end Layout

/-- A successful read or write supplies this text independently of the current editor layout. -/
structure Baseline where
  /-- The exact acknowledged UTF-8 text. -/
  text : String

/-- Only a successful write supplies a new baseline. A failed write keeps the existing one. -/
def Baseline.afterWrite (b : Baseline) (written : Option String) : Baseline :=
  match written with
  | some text => { text }
  | none => b

/-- Whole-file comparison with acknowledged text. An invalid layout always needs attention. -/
def Baseline.dirty (b : Baseline) (x : Layout) : Bool :=
  match x.payload with
  | .ok text => text != b.text
  | .error _ => true

/-- Compares normalized checker inputs. Agreement alone does not certify a live check. -/
def Baseline.inputAgrees (b : Baseline) (x : Layout) : Bool :=
  x.engineText == b.text.crlfToLf

end Document

end Ideil.Core
