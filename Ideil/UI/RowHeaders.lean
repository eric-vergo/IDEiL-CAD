/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.Chrome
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
  closed, so nothing hidden is without a sign. The first line of the result of a `#cad` command
  shows too, with its label as the state word;
* the mark of a theorem, which is that of the gutter (`Chrome.declMark`) and has the same rules;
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
  /-- True if the keyboard is with the header (`State.atHeader`) in the editor that has the focus:
  the painters draw a ring around the header. -/
  focused : Bool := false
  /-- True if the last undo or redo changed the row (`Folding.lit?`): the painters light it up. -/
  lit : Bool := false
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
  /-- True for a theorem with the mark `MarkKind.proved` in the gutter now. -/
  ticked : Bool := false
  /-- What the check of the file does not say yet of the row (`State.rowCheck`). -/
  check : String := ""
  /-- Lines for the pointer: why the state word is what it is. -/
  why : Array String := #[]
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
    if !x.gen?.any (· != gen) then h
    else if h.state.isEmpty then p
    else { p with state := "out of date", tone := .warn }

/-- What starts the label of the volume in the first line of a `#cad` result, the words of
`State.quotesCadResult`. -/
private def resultLabels : Array String :=
  #[", exact, not proved", ", approximate", ", computed bounds, ", ", guaranteed"]

/-- The first line of the message `t` of a `#cad` command in two parts: the volume, and its label
with what follows. The two are drawn at the two ends of a header, so that a header without room cuts
the volume and keeps the label. Bounds in brackets behind the label go with the volume, since the
label and the name of the row have the room first. `none` for a line without a label. -/
def resultParts? (t : String) : Option (String × String) :=
  let line := (t.takeWhile (· != '\n')).toString
  let cut (l : String) : Option (String × String) :=
    match line.splitOn l with
    | a :: b :: rest =>
      -- A quoted body name can itself contain any of the label words.
      if a.contains '"' then none else some (a, (l.drop 2).toString ++ l.intercalate (b :: rest))
    | _ => none
  let found := (resultLabels.filterMap cut).foldl (init := none) fun best x =>
    match best with
    | some y => if x.1.length < y.1.length then some x else best
    | none => some x
  found.map fun (value, label) =>
    let (value, label) := match label.dropPrefix? "exact, not proved (≈ " with
      | some rest =>
        match rest.toString.splitOn ")" with
        | d :: t :: more => (s!"{value} ≈ {d}", "exact, not proved" ++ ")".intercalate (t :: more))
        | _ => (value, label)
      | none => (value, label)
    match label.splitOn " (" with
    | [l, bounds] => if bounds.contains '±' && bounds.endsWith ")" then
        (s!"{value} ({bounds}", l) else (value, label)
    | _ => (value, label)

/-- The digits `t` of a decimal with at most `places` digits after the point, rounded to the nearest
one, and without zeros at the end. `none` when `t` is no decimal. -/
def rounded? (t : String) (places : Nat) : Option String := do
  let sign := if t.startsWith "-" then "-" else ""
  let [whole, part] := (t.drop sign.length).toString.splitOn "." | none
  guard (!whole.isEmpty && !part.isEmpty && (whole ++ part).all Char.isDigit)
  let trimmed (w p : String) : String :=
    let p := (p.dropEndWhile (· == '0')).toString
    sign ++ if p.isEmpty then w else s!"{w}.{p}"
  if part.length ≤ places then return trimmed whole part
  let n := ((whole ++ (part.take places).toString).toNat?).getD 0
  let up := (part.toList[places]?).any (· ≥ '5')
  let digits := toString (if up then n + 1 else n)
  let digits := "".pushn '0' (places + 1 - digits.length) ++ digits
  return trimmed (digits.dropEnd places).toString (digits.drop (digits.length - places)).toString

/-- The volume `value` of a result in fewer words, for a header without room for all of them: the
closed form gives way to its decimal, rounded to two places and with the word "about", and bounds in
brackets go. It is empty when there is nothing shorter, or when two places would say 0. -/
def shortValue (value : String) : String := Id.run do
  let line := match value.splitOn " (" with
    | a :: _ :: _ => if value.endsWith ")" && (value.splitOn "±").length > 1 then a else value
    | _ => value
  let some (lead, rest) := match line.splitOn "volume " with
      | a :: b :: more => some (s!"{a}volume ", "volume ".intercalate (b :: more))
      | _ => none
    | return ""
  let decimal? := match rest.splitOn " ≈ " with
    | [_, x] => some x
    | [x] => if x.startsWith "about " then some (x.drop "about ".length).toString else none
    | _ => none
  let some x := decimal? | return if line == value then "" else line
  let number := match rounded? x 2 with
    | some n => if n == "0" || n == "-0" then x else n
    | none => x
  let out := s!"{lead}about {number}"
  return if out.length < value.length then out else ""

/-- The header `h` of a row with the result `t?` of its `#cad` command. A part whose bodies have no
volume together has a result without a label: its first line says why, and the header has no state
then. -/
def withResult (h : RowHeader) (t? : Option String) : RowHeader :=
  match t?.bind resultParts?, t? with
  | some (value, label), result =>
    -- A sum carries its bounds beside the value, a single solid on the following line.
    let why := if label != "approximate" || !value.contains "volume about " then h.why
      else if value.contains '±' ||
          result.any (fun t =>
            (t.dropWhile (· != '\n')).startsWith "\n       (computed bounds, ") then
        h.why.push "Read the interval with its own label."
      else h.why.push "No error bound is given for this decimal."
    { h with detail := value, short := shortValue value, state := label, why }
  | none, some t =>
    let line := (t.takeWhile (· != '\n')).toString
    { h with detail := line, short := (line.takeWhile (· != ',')).toString }
  | none, none => h

/-- The reason `t` for the word "approximate" as the pointer says it. Of a long one only the part
before its details stands there, with the place of the rest: the message has the curves and the
functions that it is about. -/
def briefReason (t : String) : String :=
  if t.length ≤ 160 then t else
  let (names, rest) := match t.splitOn ": " with
    | a :: b :: more => if a.startsWith "In " then (a ++ ": ", ": ".intercalate (b :: more))
      else ("", t)
    | _ => ("", t)
  match rest.splitOn ": " with
  | a :: _ :: _ => s!"{names}{a}. (The details are in the Problems list.)"
  | _ => t

end RowView

namespace State

/-- True when the gutter of the tab has the tick for the theorem of row `r` now. -/
private def ticked (s : State) (r : FoldRow) : Bool :=
  r.found.kind == .decl && (r.found.word == "theorem" || r.found.word == "lemma") &&
    (Chrome.declMark s r.found.head).any (·.2 == .proved)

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

/-- A change of the CAD input can precede the editor's next diagnostic. -/
private def staleCadRows (s : State) : Bool :=
  s.allDocs.any fun d => d.kind == .cad s.cur.doc.path &&
    (d.cad.outOfDate || d.cad.listed != some d.cad.version ||
      d.cad.srcGen != some (s.cur.uid, s.cur.editGen))

/-- `s` with the results of the `#cad` commands in `Folding.results`, in both editor groups: a
result that the header of an open row has no room for is shown under it. -/
def fitResults (s : State) : State :=
  let one (s : State) : State := Id.run do
    if !s.asRows then return s
    let f := s.cur.fold
    let mut out := #[]
    if !s.staleCadRows && s.diagnostics.any (fun d => d.severity == .info && isCadResult d) then
      for (d, own) in (s.shownDiags s.cur s.diagnostics).zip s.diagnostics do
        if d.severity == .info && isCadResult own then
          if let some i := f.rowIdx? d.start.line then
            if let some x := RowView.resultParts? d.message then
              if f.rows[i]?.any (·.isOpen) then out := out.push (i, x)
    if out == f.results then return s
    return s.modifyFold fun f => ({ f with results := out } : Folding).remap
  let s := one s
  if s.isSplit then (one s.swapped).swapped else s

/-- The rows of the CAD layout on a screen of `h` rows, from the top. Empty for a tab shown as plain
text. -/
def rowsShown (s : State) (h : Nat) : Array RowView := Id.run do
  if !s.asRows then return #[]
  let f := s.cur.fold
  let v := s.viewRows h
  let facts := f.rowFacts
  let stale := s.staleCadRows
  -- the diagnostics by row, but for the reasons of an "approximate", which ask for nothing
  let mut marks : Array (Nat × Nat × Bool) := Array.replicate f.rows.size (0, 0, false)
  -- the results of the `#cad` commands, with the words that `shownDiags` puts before them
  let mut results : Array (Nat × String) := #[]
  let mut reasons : Array (Nat × String) := #[]
  for (d, own) in (s.shownDiags s.cur s.diagnostics).zip s.diagnostics do
    if d.severity == .info then
      if !stale && isCadResult own then
        if let some i := f.rowIdx? d.start.line then results := results.push (i, d.message)
      continue
    if saysWhyApproximate own then
      if let some i := f.rowIdx? d.start.line then reasons := reasons.push (i, d.message)
      continue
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
      let own := (reasons.filter (·.1 == i)).map (·.2)
      let cut := match part with
        | .header k => k
        | _ => 1
      let inSelection := from_ ≤ i && i < to
      let old := x?.any fun x => x.gen?.any (· != s.cur.editGen)
      let result? := if old then none else (results.find? (·.1 == i)).map (·.2)
      let header := RowView.withResult (RowView.headerOf row x? s.cur.editGen) result?
      -- (beside another label than "approximate" such a warning says something of its own)
      let quiet := header.state.startsWith "approximate" ||
        (header.state.isEmpty && result?.isSome)
      let warnings := if quiet then warnings else warnings + own.size
      out := out.push
        { idx := i, row, from_ := r, to := r + 1, cut, goesOn := false, inSelection
          selected := inSelection || sel? == some i, check := check row.last, ticked := s.ticked row
          focused := sel? == some i && s.focus == .editor && s.atHeader
          lit := f.lit?.any fun (a, b) => a ≤ i && i ≤ b
          why := header.why ++ if quiet then own.map RowView.briefReason else #[]
          header := if (f.tailOf? i).isSome then { header with detail := "", short := "" }
            else header
          notes := if old then #[] else f.notesOf i row x?, errors, warnings,
          hasSorry := bySorry || row.found.hasSorry }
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
