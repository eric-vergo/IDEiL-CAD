/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.CommandRows
import Ideil.UI.DisplayMap
import Std.Data.HashMap

/-!
# What a tab folds

`Folding` is the part of an open tab (`EditorDoc.fold`) that says which of its lines are hidden.
There are two ways to hide lines, and one is in use at a time:

* **folds**: ranges that the user closed in an ordinary file. The first line of a range, its head,
  stays on screen;
* **rows**: the CAD layout. The whole file is cut into rows (`CommandRows`). Each row has a header,
  and its lines are on screen only when it is open.

Both only hide lines on the screen. The text, the undo history and all positions are those of the
document. `Folding.map` is the display map of what is hidden (`FoldMap`).

`Folding.afterText` follows each change of the text. A fold moves with its lines, and opens when a
hidden line changes. The rows are read again around the change, and each keeps whether it is open.

What a header shows besides the text comes from others (`RowFact`): the operation, its values and
its state. It is found by the name of the row, never by a position, so it cannot be shown on a
wrong row after an edit.
-/

namespace Ideil.UI

open Ideil.Core

/-- The meaning of the state word of a header, which gives its color. -/
inductive RowTone where
  /-- Ordinary (built). -/
  | plain
  /-- Dim (suppressed, not checked). -/
  | muted
  /-- Something to look at (out of date, approximate). -/
  | warn
  /-- A refusal or an error. -/
  | bad
  /-- A statement that a checker accepted. Only the owner of that statement sets it. -/
  | proved
deriving Repr, BEq, DecidableEq, Inhabited

/-- What a header shows of its row. Every part is optional: a row without facts shows the keyword
and the name of its command. -/
structure RowHeader where
  /-- The codicon of the operation, by name (`Ideil.UI.Codicon`). It is empty for the icon of the
  kind of the command. -/
  icon : String := ""
  /-- The name. It is empty for the name in the text. -/
  name : String := ""
  /-- The words after the name, dim (`radius 1/4`). -/
  detail : String := ""
  /-- Shorter words in the place of `detail`, for a header without room for it: `volume about 7.8`
  for a closed form. It is empty when there are none; then `detail` is cut. -/
  short : String := ""
  /-- The state word at the right end (`built`, `refused`). -/
  state : String := ""
  /-- The color of the state word. -/
  tone : RowTone := .plain
  /-- True if the name is struck through (a suppressed feature). -/
  struck : Bool := false
  /-- The steps by which the row is indented (a theorem under its part). -/
  indent : Nat := 0
  /-- Lines shown under the header of an open row (the volume, the reason of a refusal). -/
  notes : Array String := #[]
  /-- Lines shown under the header also while the row is closed: why a command on the row was
  refused, or that the picture ends here. -/
  said : Array String := #[]
  /-- Lines for the pointer alone: why the state word is what it is. -/
  why : Array String := #[]
deriving Repr, BEq, Inhabited

/-- What the engine or another part of the app says of the row named `key`. -/
structure RowFact where
  /-- The name of the row (`FoldRow.key`): the declared name as written, or `#cad` and its term. -/
  key : String
  /-- What the header shows. -/
  header : RowHeader
  /-- The `EditorDoc.editGen` of the text that `header.state` is about. When the text has another
  one, the state word is shown as `out of date`. The value `none` is for a state that does not
  depend on the text. A state with the tone `RowTone.proved` always depends on it: without a
  generation, it goes away at the next edit. -/
  gen? : Option Nat := none
deriving Repr, BEq, Inhabited

/-- One row of the CAD layout. -/
structure FoldRow where
  /-- What the text says of it. -/
  found : CommandRows.Found
  /-- True if its lines are on screen. -/
  isOpen : Bool := false
  /-- The screen rows of the block below it (a form); 0 without one. -/
  blockRows : Nat := 0
deriving Repr, BEq, Inhabited

namespace FoldRow

/-- The first line. -/
def first (r : FoldRow) : Nat := r.found.first
/-- The last line. -/
def last (r : FoldRow) : Nat := r.found.last
/-- True if line `l` is in the row. -/
def holds (r : FoldRow) (l : Nat) : Bool := r.first ≤ l && l ≤ r.last

/-- The name by which others speak of the row: the declared name as written, or for a `#` command
the word and the rest of its line. -/
def key (r : FoldRow) : String :=
  match r.found.kind with
  | .hash => if r.found.name.isEmpty then r.found.word else s!"{r.found.word} {r.found.name}"
  | _ => r.found.name

end FoldRow

/-- The last press that opened or closed a row by its header, for the second press of a double click
(`State.headerPress?`). -/
structure RowPress where
  /-- The index of the row. -/
  row : Nat
  /-- True if the row was open before the press. -/
  wasOpen : Bool
  /-- The cell of the press. -/
  cell : Nat × Nat
  /-- The first row on screen before the press, and the part of it above the screen. -/
  scroll : Nat × Nat
deriving Repr, BEq, Inhabited

/-- What a tab hides (see the module docstring). -/
structure Folding where
  /-- The closed folds: the head and the last hidden line of each, sorted by head. A fold can be
  inside another. -/
  folds : Array (Nat × Nat) := #[]
  /-- True if the tab is shown as rows. -/
  rowsOn : Bool := false
  /-- The rows of the text. They are kept while the tab is shown as plain text, so that the rows
  that were open are open again. -/
  rows : Array FoldRow := #[]
  /-- The screen rows of a header. -/
  headerRows : Nat := 1
  /-- The names of rows that were closed until an edit made their lines part of another row, or put
  lines of an open row into them (an open comment does both). When the edit is taken back, they are
  closed again. -/
  shut : Array String := #[]
  /-- The cells of the text area, for the lines under a header. -/
  cols : Nat := 80
  /-- What others say of the rows. -/
  facts : Array RowFact := #[]
  /-- The caret position that stands for a row, closed or open: the keyboard is with the header of
  the row (`State.atHeader`). A caret in a hidden line that is not at this position opens what hides
  the line (`State.revealCaret`). -/
  parked? : Option Pos := none
  /-- The anchor of a selection that began at a header (`State.picksRows`). -/
  rowAnchor? : Option Pos := none
  /-- The results of the `#cad` commands: the index of the row, the volume, and its label
  (`State.fitResults`). -/
  results : Array (Nat × String × String) := #[]
  /-- The words of the headers of open rows that have no room in one line, by the index of the row:
  they are shown whole under the header (`Folding.longDetail?`). -/
  tails : Array (Nat × String) := #[]
  /-- The last press on a header, until the text changes. -/
  pressed? : Option RowPress := none
  /-- The row that an undo or a redo opened, by its index. It closes again with the next change of
  the text, unless the person opened or closed it or went into its code (`Folding.modifyRow`,
  `State.settleRestored`). -/
  undoOpened? : Option Nat := none
  /-- The first and the last row that the last undo or redo changed, by their indices: the painters
  light them up until the next key, press or command (`State.settleRestored`). -/
  lit? : Option (Nat × Nat) := none
  /-- The display map of the hidden lines (`Folding.remap`). -/
  map : FoldMap := {}
deriving Inhabited

namespace Folding

/-- True if the tab hides nothing and follows no rows. -/
def isPlain (f : Folding) : Bool := f.folds.isEmpty && f.rows.isEmpty

/-- The bands of the closed folds `folds` (sorted by head): the hidden lines of the outer ones. -/
def bandsOf (folds : Array (Nat × Nat)) : Array Band := Id.run do
  let mut out : Array Band := #[]
  for (head, last) in folds do
    match out.back? with
    | some b =>
      if head ≤ b.last then
        -- inside another fold, or crossing its end
        if last > b.last then out := out.set! (out.size - 1) { b with last }
      else out := out.push { first := head + 1, last, shown := false }
    | none => out := out.push { first := head + 1, last, shown := false }
  return out

/-- The fact of each row: the one with its key. Of several rows with one key, the `k`-th takes the
`k`-th fact. -/
def rowFacts (f : Folding) : Array (Option RowFact) := Id.run do
  if f.facts.isEmpty then return Array.replicate f.rows.size none
  let mut byKey : Std.HashMap String (List RowFact) := {}
  for x in f.facts.reverse do byKey := byKey.insert x.key (x :: byKey.getD x.key [])
  let mut out := Array.mkEmpty f.rows.size
  for r in f.rows do
    match byKey.getD r.key [] with
    | x :: rest =>
      out := out.push (if r.key.isEmpty then none else some x)
      byKey := byKey.insert r.key rest
    | [] => out := out.push none
  return out

/-- The lines of text `t`, cut between words, for `cols` cells. -/
def wrap (t : String) (cols : Nat) : Array String := Id.run do
  let cols := max cols 20
  let mut out := #[]
  for para in t.splitOn "\n" do
    let mut line := ""
    for w in para.splitOn " " do
      if line.isEmpty then line := w
      else if line.length + 1 + w.length ≤ cols then line := s!"{line} {w}"
      else out := out.push line; line := w
    unless line.isEmpty do out := out.push line
  return out

/-- The words after the name in the header of row `i`, which is `r` with the fact `x?`, when one
line has no room for them beside the name and the state. The room is an estimate from the number of
characters: words that are a little too long can still end in `…`. -/
def longDetail? (f : Folding) (i : Nat) (r : FoldRow) (x? : Option RowFact) : Option String :=
  let h : RowHeader := (x?.map (·.header)).getD {}
  let name := if h.name.isEmpty then r.key else h.name
  let (detail, state) := match f.results.find? (·.1 == i) with
    | some (_, value, label) => (value, label)
    | none =>
      let plain := h.detail.isEmpty && r.found.kind == CommandRows.Kind.setup
      (if plain then r.found.name else h.detail, h.state)
  -- (the chevron, the icon, the ends, and a mark or `out of date`)
  let need := 12 + 2 * h.indent + name.length + detail.length + max state.length 11
  -- (the font of a drawn header, which has two rows, is narrower than a cell)
  let need := if f.headerRows > 1 then need * 85 / 100 else need
  if detail.isEmpty || need ≤ f.cols then none else some detail

/-- The words of the header of row `i` that are shown under it (`tails`), while the row is open. -/
def tailOf? (f : Folding) (i : Nat) : Option String :=
  if f.rows[i]?.any (·.isOpen) then (f.tails.find? (·.1 == i)).map (·.2) else none

/-- The notes shown under the header of row `i`, which is `r` with the fact `x?`, one for each
screen row: the words that the header has no room for, then all notes when the row is open, and
while it is closed those of a refusal and `RowHeader.said`. -/
def notesOf (f : Folding) (i : Nat) (r : FoldRow) (x? : Option RowFact) : Array String :=
  let notes := match x? with
    | none => #[]
    | some x => x.header.said ++
      if !r.isOpen && x.header.tone != .bad then #[] else x.header.notes
  ((f.tailOf? i).toArray ++ notes).flatMap (wrap · (f.cols - min f.cols 6))

/-- `f` with its display map computed from what it hides. -/
def remap (f : Folding) : Folding :=
  if !f.rowsOn then { f with map := FoldMap.ofBands (bandsOf f.folds) } else
  let xs := f.rowFacts
  let tails := f.rows.zipIdx.filterMap fun (r, i) =>
    if r.isOpen then (f.longDetail? i r (xs[i]?.getD none)).map (i, ·) else none
  let f := { f with tails }
  { f with map := FoldMap.ofBands (f.rows.mapIdx fun i r =>
      { first := r.first, last := r.last,
        above := f.headerRows + (f.notesOf i r (xs[i]?.getD none)).size,
        shown := r.isOpen, below := r.blockRows }) }

/-- The index of the row that holds line `l`. -/
def rowIdx? (f : Folding) (l : Nat) : Option Nat := Id.run do
  let mut lo := 0
  let mut hi := f.rows.size
  while lo < hi do
    let mid := (lo + hi) / 2
    if f.rows[mid]!.first ≤ l then lo := mid + 1 else hi := mid
  if lo == 0 then return none
  return if f.rows[lo - 1]!.holds l then some (lo - 1) else none

/-- The ends `a` (the anchor) and `c` (the caret) of a selection in the text `lines`, so that it has
whole rows of what is closed. An end in a closed row goes to the start or to the end of the row,
away from the other end. With both ends in one closed row, the selection is that row. -/
def wholeRows (f : Folding) (lines : Array String) (a c : Pos) : Pos × Pos :=
  if !f.rowsOn || a == c then (a, c) else
  let out (p : Pos) (start : Bool) : Pos :=
    if !f.map.hides p.line then p else
    match (f.rowIdx? p.line).bind (f.rows[·]?) with
    | none => p
    | some r => if start then ⟨r.first, 0⟩ else ⟨r.last, (lines.getD r.last "").length⟩
  let forward := a < c
  (out a forward, out c !forward)

/-- The indices of the rows that the selection from `x` to `y` (in order) has a part of, as the
first and the one after the last. A row that the selection only touches at an end is not one of
them. -/
def rowsIn (f : Folding) (lines : Array String) (x y : Pos) : Nat × Nat := Id.run do
  let some i := f.rowIdx? x.line | return (0, 0)
  let some j := f.rowIdx? y.line | return (0, 0)
  let atEnd := f.rows[i]?.any fun r =>
    x.line == r.last && x.col ≥ (lines.getD x.line "").length
  let atStart := f.rows[j]?.any fun r => y.line == r.first && y.col == 0
  return (if atEnd && i < j then i + 1 else i, if atStart && i < j then j else j + 1)

/-- The folds `folds` after an edit that `d` describes (`old` lines before it, `new` after). A
fold after the edit moves with its lines. A fold opens when one of its hidden lines changed, when a
line came between them, or when the number of lines at its head changed. -/
def moveFolds (folds : Array (Nat × Nat)) (d : LineDiff) (old new : Nat) :
    Array (Nat × Nat) :=
  let stop := old - d.suf          -- the changed lines are `[d.pre, stop)`
  let same := old == new
  folds.filterMap fun (h, l) =>
    if l < d.pre then some (h, l)
    else if stop ≤ h && d.pre ≤ h then some (h + new - old, l + new - old)
    else if same && d.pre == h && stop == h + 1 then some (h, l)
    else none

/-- The rows after an edit that `d` describes, for the text `lines` (`old` lines before it). A row
is open when a line of it that did not change was on screen. A row of changed lines is open when
the row where the edit starts was open. -/
def moveRows (rows : Array FoldRow) (lines : Array String) (d : LineDiff) (old : Nat)
    (shut : Array String := #[]) : Array FoldRow × Array String := Id.run do
  let (fs, kept, tail) := CommandRows.rescan (rows.map (·.found)) old lines d
  let n := lines.size
  let stop := old - d.suf
  let newStop := n - d.suf
  let home := ((rows.filter (·.first ≤ d.pre)).back?).getD default
  let mut shut := shut
  let mut out : Array FoldRow := Array.mkEmpty fs.size
  for h : i in [0:fs.size] do
    let f := fs[i]
    if i < kept then out := out.push { rows[i]! with found := f }
    else if i + tail ≥ fs.size then
      out := out.push { rows[rows.size + i - fs.size]! with found := f }
    else
      -- the unchanged lines `[a, b]` of the new row, as lines of the old text
      let meets (r : FoldRow) (a b : Nat) : Bool := a ≤ b && r.first ≤ b && a ≤ r.last
      let from? (p : FoldRow → Bool) : Option FoldRow := rows.find? fun r => p r &&
        ((d.pre > 0 && meets r f.first (min f.last (d.pre - 1))) ||
          (f.last ≥ newStop && meets r (max f.first newStop + stop - newStop)
            (f.last + stop - newStop)))
      let changed := f.first ≤ max (newStop - 1) d.pre && d.pre ≤ f.last
      let isOpen := (from? (·.isOpen)).isSome || (changed && home.isOpen)
      -- the block stays below the row that has its first line
      let sameStart (r : FoldRow) : Bool := if r.first < d.pre then r.first == f.first
        else r.first ≥ stop && r.first + newStop == f.first + stop
      let blockRows := ((from? fun r => r.blockRows > 0 && sameStart r).map (·.blockRows)).getD 0
      let row : FoldRow := { found := f, isOpen, blockRows }
      if row.isOpen && !changed && shut.contains row.key then
        shut := shut.erase row.key
        out := out.push { row with isOpen := false }
      else out := out.push row
  -- the closed rows that are gone, or open only because of the lines that they took
  let mid := out.extract kept (out.size - tail)
  for r in rows.extract kept (rows.size - tail) do
    if !r.isOpen && !r.key.isEmpty && !shut.contains r.key &&
        !mid.any (fun q => q.key == r.key && !q.isOpen) then shut := shut.push r.key
  return (out, shut)

/-- `f` without the states that no edit may leave standing: a fact that says `RowTone.proved` and
names no text that it is about (`RowFact.gen?`). -/
def dropUndated (f : Folding) : Folding :=
  let undated (x : RowFact) : Bool := x.header.tone == .proved && x.gen?.isNone
  if !f.facts.any undated then f else
  { f with facts := f.facts.map fun x =>
      if undated x then { x with header := { x.header with state := "", tone := .plain } }
      else x }

/-- `f` after the text changed from `old` to `new`. It costs nothing for a tab that folds
nothing. -/
def afterText (f : Folding) (old new : Array String) : Folding :=
  if f.isPlain && f.facts.isEmpty || sameLines old new then f else
  let rows := match f.undoOpened? with
    | some i => f.rows.modify i ({ · with isOpen := false })
    | none => f.rows
  let f := { f.dropUndated with rows, pressed? := none, undoOpened? := none, lit? := none }
  if f.isPlain then f else
  let d := LineDiff.of old new
  let (rows, shut) := if f.rows.isEmpty then (#[], #[]) else
    moveRows f.rows new d old.size f.shut
  remap { f with folds := moveFolds f.folds d old.size new.size, rows, shut }

/-- `f` with the rows of the text `lines`, all closed. -/
def withRows (f : Folding) (lines : Array String) : Folding :=
  remap { f with rows := (CommandRows.scan lines).map fun r => { found := r } }

/-- `f` with row `i` changed by `g`, as the user asked for it. -/
def modifyRow (f : Folding) (i : Nat) (g : FoldRow → FoldRow) : Folding :=
  let key := (f.rows[i]?.map (·.key)).getD ""
  remap { f with rows := f.rows.modify i g, shut := f.shut.erase key,
                 undoOpened? := f.undoOpened?.filter (· != i) }

/-- `f` with line `l` on screen: the row or the folds that hide it are open. -/
def reveal (f : Folding) (l : Nat) : Folding :=
  if !f.map.hides l then f else
  if f.rowsOn then
    match f.rowIdx? l with
    | some i => f.modifyRow i ({ · with isOpen := true })
    | none => f
  else remap { f with folds := f.folds.filter fun (h, last) => !(h < l && l ≤ last) }

end Folding

end Ideil.UI
