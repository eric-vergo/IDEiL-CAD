/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.State.Fold
import Ideil.UI.State.Engine

/-!
# The headers of the rows on screen

`State.rowsShown` gives what the CAD layout draws in place of plain lines: for each row that is on
screen, its place and the content of its header (`RowView`). The painter of the pixel GUI
(`PxRows`), that of the terminal (`View.Editor`) and the named targets read it.

The content comes from three places:

* the text: the name, the keyword, and the word `sorry`;
* the facts that others gave (`RowFact`): the icon, the values, the state;
* the diagnostics of the lines of the row. They show on the header whether the row is open or
  closed, so nothing hidden is without a sign;
* the check of the file (`State.rowCheck`): a row that Lean has not checked says so.
-/

namespace Ideil.UI

/-- A row on screen: its place and what its header shows. -/
structure RowView where
  /-- The index of the row in `Folding.rows`. -/
  idx : Nat
  /-- The row. -/
  row : FoldRow
  /-- The first screen row that shows a part of it. -/
  from_ : Nat
  /-- The screen row after the last one that shows a part of it. -/
  to : Nat
  /-- The rows of its group above `from_`: how far its top is above the screen. -/
  cut : Nat
  /-- True if its last screen row is not on screen. -/
  goesOn : Bool
  /-- True if the caret is in the row, or the selection has a part of it. -/
  selected : Bool
  /-- True if the selection has a part of the row: typing or Delete would change it. The painters
  mark such a row more strongly than that of the caret. -/
  inSelection : Bool := false
  /-- What the header shows, complete: a part without a fact has the text's own words. -/
  header : RowHeader
  /-- The lines under the header, one for each screen row. -/
  notes : Array String
  /-- The errors in the lines of the row. -/
  errors : Nat
  /-- The warnings in the lines of the row. -/
  warnings : Nat
  /-- True if the row has the word `sorry`, or a warning says so. -/
  hasSorry : Bool
  /-- What the check of the file does not say yet of the row (`State.rowCheck`). -/
  check : String := ""
deriving Inhabited

namespace RowView

/-- The header of a row without a fact, from its text. -/
def plainHeader (r : FoldRow) : RowHeader :=
  match r.found.kind with
  | .setup => { icon := "settings-gear", name := "File setup", detail := r.found.name }
  | .hash => { icon := "eye", name := r.key }
  | .decl =>
    let icon := if r.found.word == "theorem" || r.found.word == "lemma" then "law"
      else "symbol-misc"
    if r.found.name.isEmpty then { icon := "code", name := r.found.word }
    else { icon, name := r.found.name, detail := r.found.word }

/-- The header of row `r` with the fact `x?`, for the text of generation `gen`. A state that is
about an older text is shown as out of date. -/
def headerOf (r : FoldRow) (x? : Option RowFact) (gen : Nat) : RowHeader :=
  let p := plainHeader r
  match x? with
  | none => p
  | some x =>
    let h := x.header
    let h := { h with icon := if h.icon.isEmpty then p.icon else h.icon,
                      name := if h.name.isEmpty then p.name else h.name,
                      detail := if h.detail.isEmpty then p.detail else h.detail }
    if !h.state.isEmpty && x.gen?.any (· != gen) then
      { h with state := "out of date", tone := .warn } else h

end RowView

namespace State

/-- The words for a row whose last line is `last` when Lean has not checked it as it is now:
`checking` from the line that the engine is at, `Lean stopped`, or `not checked`. They are empty
when the check of this text is done with the row, also when the tab is not the followed one now.
They never say that something is right. -/
def rowCheck (s : State) : Nat → String :=
  let all (t : String) : Nat → String := fun _ => t
  match (s.verdictOf s.cur).engine, s.tabCheck? s.active with
  | none, _ | some (.none, _), _ | _, none => all "not checked"
  | _, some c => match c with
    | .checking _ => match s.cur.progressLine with
      | some p => fun last => if last < p then "" else "checking"
      | none => all "checking"
    | .stopped => all "Lean stopped"
    | .readOnly _ | .restricted | .outdated => all "not checked"
    | .unconfirmed _ | .noProject _ => all "not confirmed"
    | _ => all ""

/-- The rows of the CAD layout on a screen of `h` rows, from the top. Empty for a tab shown as plain
text. -/
def rowsShown (s : State) (h : Nat) : Array RowView := Id.run do
  if !s.asRows then return #[]
  let f := s.cur.fold
  let v := s.viewRows h
  let facts := f.rowFacts
  -- the diagnostics by row
  let mut marks : Array (Nat × Nat × Bool) := Array.replicate f.rows.size (0, 0, false)
  for d in s.shownDiags s.cur s.diagnostics do
    if d.severity == .info then continue
    let sorry_ := d.severity == .warning && (d.message.splitOn "declaration uses").length > 1
    if let some i := f.rowIdx? d.start.line then
      marks := marks.modify i fun (e, w, x) =>
        if d.severity == .error then (e + 1, w, x)
        else if sorry_ then (e, w, true)
        else (e, w + 1, x)
  let sel? := s.selectedRow?
  let (from_, to) := match s.selection? with
    | some (x, y) => f.rowsIn s.buf.lines x y
    | none => (0, 0)
  let check := s.rowCheck
  let mut out : Array RowView := #[]
  for h : r in [0:v.rows.size] do
    let (line, part) := v.rows[r]
    let some i := f.rowIdx? line | continue
    if out.back?.any (·.idx == i) then
      out := out.modify (out.size - 1) ({ · with to := r + 1 })
    else
      let row := f.rows[i]!
      let x? := facts[i]?.getD none
      let (errors, warnings, bySorry) := marks[i]!
      let cut := match part with
        | .header k => k
        | _ => 1
      let inSelection := from_ ≤ i && i < to
      out := out.push
        { idx := i, row, from_ := r, to := r + 1, cut, goesOn := false, inSelection
          selected := inSelection || sel? == some i, check := check row.last
          header := RowView.headerOf row x? s.cur.editGen, notes := f.notesOf row x?, errors,
          warnings, hasSorry := bySorry || row.found.hasSorry }
  -- the last one goes on when the row below the screen is its own
  if let some b := out.back? then
    if b.to ≥ h then
      let more := (s.viewRows (h + 1)).rowAt h
      if more.any fun (line, _) => f.rowIdx? line == some b.idx then
        out := out.modify (out.size - 1) ({ · with goesOn := true })
  return out

/-- The row under screen row `r` of the text area and the part of it that is there, when the tab is
shown as rows. -/
def rowPartAt? (s : State) (r : Nat) : Option (Nat × RowPart) := do
  if !s.asRows then none
  let (line, part) ← (s.viewRows (r + 1)).rowAt r
  let i ← s.cur.fold.rowIdx? line
  return (i, part)

end State

end Ideil.UI
