/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanTests.EditDiff
import LeanTests.LargeFileChrome
import LeanTests.PixelHitPath
import LeanTests.PaneScroll

/-!
# Folded lines and rows in the editor

What a tab hides (`Ideil.UI.Folding`) against models that are slow and plain:

* **map**: each lookup of `FoldMap` against the list of all rows of a document, for random bands;
* **rows**: `CommandRows.scan` covers each line once, and `CommandRows.rescan` after a random edit
  gives what `scan` gives;
* **edits**: the same random events in a tab with folds, in a tab shown as rows and in a plain tab.
  The text, the caret, the selection and the undo history are the same after each event. In the tab
  shown as rows, a selection has no closed row in part.

`IDEIL_CODE_FOLDING_BENCH=1 ideil-gui-test` prints the time of a keystroke and of a frame in a file
of some thousand lines: plain, as rows, and with one row open.
-/

namespace LeanTests.CodeFolding

open Ideil.Core Ideil.Term Ideil.UI IdeilGui
open LeanTests.Support
open EditDiff (Rng)

/-! ## The map against the list of rows -/

/-- Random bands over `n` lines, in order, with gaps. -/
def randomBands (r : Rng) (n : Nat) : Rng × Array Band := Id.run do
  let mut r := r
  let mut out := #[]
  let mut l := 0
  while l < n do
    let (r1, gap) := r.below 4
    let (r2, len) := r1.below 5
    let (r3, above) := r2.below 3
    let (r4, below) := r3.below 3
    let (r5, open_) := r4.below 2
    r := r5
    let first := l + gap
    let last := first + len
    if last ≥ n then break
    -- a closed band without rows needs a line above it: the head of the fold
    let above := if open_ == 0 && above == 0 && below == 0 && gap == 0 then 1 else above
    out := out.push { first, last, above, below, shown := open_ == 1 : Band }
    l := last + 1
  return (r, out)

/-- All rows of a document of `n` lines with `bands`, by the definition: the owner, the offset in
its group, and the part. -/
def modelRows (bands : Array Band) (n : Nat) : Array (Nat × Nat × RowPart) := Id.run do
  let mut out : Array (Nat × RowPart) := #[]
  for l in [0:n] do
    match bands.find? (·.holds l) with
    | none => out := out.push (l, .text)
    | some b =>
      if l == b.first then
        for k in [0:b.above] do out := out.push (l, .header k)
      if b.shown then out := out.push (l, .text)
      if l == b.last then
        for k in [0:b.below] do out := out.push (if b.shown then l else b.first, .block k)
  let mut res := #[]
  let mut at_ := 0
  let mut prev := n
  for (l, p) in out do
    at_ := if l == prev then at_ + 1 else 0
    prev := l
    res := res.push (l, at_, p)
  return res

/-- The map's functions against `modelRows`. -/
def mapChecks (check : Check) (runs : Nat := 300) : IO Unit := do
  let mut r : Rng := ⟨7⟩
  let mut bad : Array String := #[]
  for run in [0:runs] do
    let (r1, n0) := r.below 40
    let n := n0 + 1
    let (r2, bands) := randomBands r1 n
    r := r2
    let m := FoldMap.ofBands bands
    let model := modelRows bands n
    let say (what : String) : String := s!"run {run}, {n} lines, {repr bands}: {what}"
    if m.total n != model.size then bad := bad.push (say s!"total {m.total n}, {model.size}")
    for i in [0:model.size] do
      let (l, k, part) := model[i]!
      if m.atRow i != (l, k) then bad := bad.push (say s!"atRow {i} = {m.atRow i}, not {(l, k)}")
      if m.groupRow l + k != i then bad := bad.push (say s!"groupRow {l}")
      if part == .text && m.lineRow l != i then bad := bad.push (say s!"lineRow {l}")
      if m.owner l != l then bad := bad.push (say s!"owner {l} = {m.owner l}")
      -- the rows of the screen from this position are the model's
      let (_, h) := r.below 12
      let v := ViewRows.build l (h + 1) n (map := m) (skip := k)
      let want := (model.extract i (i + h + 1)).map fun (l, _, p) => (l, p)
      if v.rows != want then
        bad := bad.push (say s!"rows from {i}, {h + 1} high: {repr v.rows}, not {repr want}")
    for l in [0:n] do
      let hidden := !(model.any fun (x, _, p) => x == l && p == .text)
      if m.hides l != hidden then bad := bad.push (say s!"hides {l}")
      let own := m.owner l
      if hidden && !(model.any (·.1 == own)) && own != 0 then
        bad := bad.push (say s!"the owner {own} of the hidden line {l} has no row")
  check "folding: the map of random bands agrees with the list of rows" bad.isEmpty
    (bad.getD 0 "")
  check "folding: a document without bands has its lines as rows"
    (let m : FoldMap := {}
     (List.range 50).all fun i => m.atRow i == (i, 0) && m.lineRow i == i && m.next i == i + 1 &&
       m.owner i == i && !m.hides i) ""

/-! ## The rows of a text -/

/-- Lines that a random file is made of: heads, code, comments that stay open, strings. -/
def pieces : Array String := #["", "", "import Mathlib", "open LeanKernel", "namespace A", "end A",
  "/-- The base.", "text -/", "/-- One line. -/", "/-! A title. -/", "/- open", "-/", "-- note",
  "def base : Solid := block 2 1 1", "  block 1 1 1", "  sorry", "@[cad_proves base]", "@[simp,",
  "  norm_cast]", "theorem t : 1 = 1 := by", "  rfl", "#cad base", "#eval \"/- no\"", "private",
  "noncomputable def hole2 :=", "  let s := \"open", "string\"", "instance : Inhabited Nat := ⟨0⟩",
  "example : True := trivial", "set_option maxHeartbeats 1 in", "  -- sorry", "  exact sorry_1",
  "open Nat in theorem hid : 1 = 2 := by sorry", "open Nat in",
  "mutual", "end", "structure P where", "  x : Nat", "variable (n : Nat)", "/-", "x -/ def a := 1"]

/-- A random text of up to `n` lines. -/
def randomLines (r : Rng) (n : Nat) : Rng × Array String := Id.run do
  let (r1, k) := r.below n
  let mut r := r1
  let mut out := #[]
  for _ in [0:k + 1] do
    let (r1, i) := r.below pieces.size
    r := r1
    out := out.push pieces[i]!
  return (r, out)

/-- What is wrong with `rows` as the rows of `n` lines: they must follow one another. -/
def gap? (rows : Array CommandRows.Found) (n : Nat) : Option String := Id.run do
  let mut next := 0
  for f in rows do
    if f.first != next || f.last < f.first || f.head < f.first || f.last < f.head then
      return some s!"{repr f} where line {next} comes next"
    next := f.last + 1
  return if next == n then none else some s!"{next} of {n} lines"

/-- `scan` and `rescan` over random texts and edits. -/
def rowChecks (check : Check) (runs : Nat := 3000) : IO Unit := do
  let mut r : Rng := ⟨11⟩
  let mut gaps : Array String := #[]
  let mut differ : Array String := #[]
  for _ in [0:runs] do
    let (r1, a) := randomLines r 40
    let (r2, mid) := randomLines r1 6
    let (r3, i) := r2.below (a.size + 1)
    let (r4, k) := r3.below 5
    r := r4
    let b := a.extract 0 i ++ mid ++ a.extract (i + k) a.size
    let old := CommandRows.scan a
    let want := CommandRows.scan b
    if let some g := gap? want b.size then gaps := gaps.push s!"{g}\n{b}"
    let (got, pre, tail) := CommandRows.rescan old a.size b (LineDiff.of a b)
    if got != want then
      differ := differ.push s!"{pre} kept, {tail} at the end\nold {a}\nnew {b}\n\
        got {repr got}\nnot {repr want}"
  check "folding: the rows of random texts cover each line once" gaps.isEmpty (gaps.getD 0 "")
  check "folding: the rows read again around an edit are those of the whole text" differ.isEmpty
    s!"{differ.size} differ; {differ.getD 0 ""}"
  let rows := CommandRows.scan #["import A", "", "open B", "", "/-- Doc. -/", "@[simp]",
    "def base : S :=", "  block 1", "", "-- a note", "theorem t (h : a) : b := by", "  sorry", "",
    "#cad base  -- shown", "end B"]
  check "folding: what the rows of a small file are"
    (rows.map (fun f => (f.first, f.last, f.word, f.name)) ==
        #[(0, 3, "import", "import, open"), (4, 8, "def", "base"), (9, 12, "theorem", "t"),
          (13, 13, "#cad", "base"), (14, 14, "end", "end")] &&
      rows.map (·.hasSorry) == #[false, false, true, false, false]) s!"{repr rows}"

/-! ## A tab that hides lines against a plain one -/

/-- A file of `n` features, each of four lines, and a theorem after each fourth. -/
def modelFile (n : Nat) : Array String := Id.run do
  let mut out := #["import CadView", "", "open LeanKernel CadView", ""]
  for i in [0:n] do
    out := out ++ #[s!"/-- Feature {i} of the part. -/", s!"def part{i} : Solid :=",
      s!"  block 2 1 1 - (cylinder (1/{i + 2}) 2).translate {i} 0 0", ""]
    if i % 4 == 3 then
      out := out ++ #[s!"@[cad_proves part{i}]", s!"theorem part{i}_vol : {i} = {i} := by",
        "  rfl", ""]
  return out

/-- `s` with its active tab shown as rows, those of `open_` open. -/
def asRows (s : State) (open_ : Nat → Bool := fun _ => false) : State :=
  s.modifyFold fun f =>
    let f := ({ f with rowsOn := true, headerRows := 2 } : Folding).withRows s.buf.lines
    ({ f with rows := f.rows.mapIdx fun i r => { r with isOpen := open_ i } } : Folding).remap

/-- The time of a keystroke's frame in a file of some thousand lines, plain and folded. -/
def bench : IO Unit := do
  let lines := modelFile 1000
  let plain := PixelHitPath.scene 1440 900 #["/w/a.lean"]
    (text := "\n".intercalate lines.toList)
  say (.ofString s!"code folding: {lines.size} lines")
  let row (name : String) (s : State) (p : Pos) : IO Unit := do
    let s := PixelHitPath.settle ({ s with nowMs := 1000 }.setBuf (s.buf.setCursor p)).ensureVisible
    let mut st := s
    let mut keys := #[]
    let mut frames := #[]
    let mut now := 2000
    for i in [0:200] do
      let (s', t) ← LargeFileChrome.keyFrameOf st now (if i % 2 == 0 then .char 'x' else .backspace)
      st := s'
      keys := keys.push t
      now := now + 60
    for i in [0:100] do
      let r := 20 + i
      let (_, t) ← timeOf do
        let s' ← IO.lazyPure fun _ => (st.setTopRow r 0).prepareFrame
        let h := VM.Hit.Map.of s'
        let scr ← IO.lazyPure fun _ => screenOf s' h.l
        if scr.cells.size == 0 then IO.println "no cells"
      frames := frames.push t
    let mut enters := #[]
    for i in [0:100] do
      let (s', t) ← LargeFileChrome.keyFrameOf st now (if i % 2 == 0 then .enter else .backspace)
      st := s'
      enters := enters.push t
      now := now + 60
    say note!"  {name}: a character {(Span.median keys).usText} µs, Enter \
      {(Span.median enters).usText} µs, a scrolled frame {(Span.median frames).usText} µs"
  let at_ : Pos := ⟨2006, 20⟩
  row "plain" plain at_
  row "rows, all open" (asRows plain fun _ => true) at_
  let i := ((asRows plain).cur.fold.rowIdx? 2006).getD 0
  row "rows, one open" (asRows plain (· == i)) at_
  row "folds, every feature but one" (plain.modifyFold fun f =>
    ({ f with folds := (Array.range 1000).filterMap fun k =>
        let h := 5 + 4 * k
        if h == 2005 || h + 2 ≥ lines.size then none else some (h, h + 2) } : Folding).remap) at_
  let (_, t) ← timeOfPure fun _ => (CommandRows.scan lines).size
  say note!"  reading the rows of the whole file: {t.usText} µs"

/-- What is wrong with the hidden lines of `s`, if anything: the rows must be those of its text, and
a hidden caret must stand for its closed row. -/
def broken? (s : State) : Option String :=
  let f := s.cur.fold
  let n := s.buf.lineCount
  let want := CommandRows.scan s.buf.lines
  if !f.rows.isEmpty && f.rows.map (·.found) != want then
    some s!"the rows are not those of the text: {repr (f.rows.map (·.found))}"
  else if f.map.bands.any fun b => b.last ≥ n then some s!"a band after the end: {repr f.map}"
  else if f.folds.any fun (h, l) => l ≥ n || l ≤ h then some s!"a fold after the end: {f.folds}"
  else if s.caretHidden && f.parked? != some s.buf.cur then
    some s!"the caret {repr s.buf.cur} is hidden, parked at {repr f.parked?}"
  else none

/-- The events of the walk: what changes text, and what goes through the history. -/
def walkEvent (r : Rng) : Rng × Event := Id.run do
  let (r, k) := r.below 18
  let (r, i) := r.below pieces.size
  let (r, c) := EditDiff.pick r #['x', '-', '/', ' ', '#', 'd', '"']
  let cmdOf (c : Command) : Event := .app (.command c)
  return (r, match k with
    | 0 | 1 | 2 => .key (.char c) {}
    | 3 | 4 => .key .enter {}
    | 5 | 6 => .key .backspace {}
    | 7 => .key .delete {}
    | 8 => .key (.paste (pieces[i]! ++ "\n" ++ pieces[(i * 7 + 3) % pieces.size]! ++ "\n")) {}
    | 9 => .key (.paste pieces[i]!) {}
    | 10 | 11 | 12 | 13 => cmdOf .undo
    | 14 => cmdOf .redo
    | 15 => cmdOf .moveLineDown
    | 16 => cmdOf .duplicateLine
    | _ => cmdOf .toggleComment)

/-- True if the selection of `s` has a closed row in part. -/
def cutsRow (s : State) : Bool := s.selection?.any fun (x, y) =>
  s.asRows && s.cur.fold.rows.any fun r =>
    let (a, b) : Pos × Pos := (⟨r.first, 0⟩, ⟨r.last, (s.buf.getLine r.last).length⟩)
    !r.isOpen && a < y && x < b && (a < x || y < b)

/-- The same events in a plain tab and in one that hides lines (`rows`: shown as rows, else with
folds). Between two events, the second one folds and unfolds at random, and both carets go to one
place. The text, the caret and the history must stay the same. -/
def walk (check : Check) (rows : Bool) (seed : UInt64) (runs steps : Nat) : IO Unit := do
  let mut r : Rng := ⟨seed⟩
  let mut bad : Array String := #[]
  for run in [0:runs] do
    let (r1, text) := randomLines r 60
    r := r1
    let start := guiDoc "/w/a.lean" ("\n".intercalate text.toList)
    let mut plain := start
    let mut s := if rows then start.setRowMode true else start
    let mut now := 1000
    for i in [0:steps] do
      -- fold something
      let (r1, what) := r.below 8
      let (r2, x) := r1.below (max s.cur.fold.rows.size 1)
      let (r3, l) := r2.below s.buf.lineCount
      let (r4, c) := r3.below 12
      let (r5, wide) := r4.below 5
      r := r5
      s := if rows then
          match what with
          | 0 => (cmd s .foldAll).1
          | 1 => (cmd s .unfoldAll).1
          | 2 => ((cmd s .toggleRows).1 |> fun t => (cmd t .toggleRows).1)
          | 3 | 4 | 5 => s.pressRow x
          | _ => s
        else
          match what with
          | 0 => (cmd s .foldAll).1
          | 1 => (cmd s .unfoldAll).1
          | 2 | 3 | 4 | 5 => s.foldAt l
          | _ => s
      if let some w := broken? s then bad := bad.push s!"run {run}, step {i}, folding: {w}"; break
      -- a caret in both, sometimes with a selection
      let p : Pos := s.buf.clamp ⟨l, c⟩
      let put (t : State) : State :=
        let t := (t.setCursorAt p).setAnchor
          (if wide == 0 then some (t.buf.clamp ⟨l + 2, 3⟩) else none)
        t.ensureVisible
      s := put s
      plain := put plain
      if rows then
        -- movements with Shift, over closed rows too; then the ends of the whole rows in both
        let (r1, k) := r.below 5
        let (r2, i) := r1.below 6
        r := r2
        if wide ≤ 1 then
          for j in [0:k] do
            let key : Key := #[.down, .up, .left, .right, .down, .pageUp][(i + j * j) % 6]!
            s := (evs s [.key key { shift := true }]).1
        if cutsRow s then
          bad := bad.push s!"run {run}, step {i}: {repr s.selection?} has a closed row in part"
          break
        plain := plain.modifyDoc fun d => { d with buf := d.buf.setCursor s.buf.cur
                                                   anchor := s.anchor }
      let (r6, e) := walkEvent r
      r := r6
      now := now + 2000
      s := (evs s [.tick now, e]).1
      plain := (evs plain [.tick now, e]).1
      -- (a caret that stands for a row is at the head of the row)
      let same := s.buf.lines == plain.buf.lines &&
        (s.atHeader || s.buf.cur == plain.buf.cur) &&
        s.undo.past.length == plain.undo.past.length &&
        s.undo.future.length == plain.undo.future.length &&
        (s.anchor == plain.anchor || (rows && !cutsRow s))
      if !same then
        bad := bad.push s!"run {run}, step {i}, {repr e} at {repr p}: caret {repr s.buf.cur} and \
          {repr plain.buf.cur}\n{s.buf.lines}\n{plain.buf.lines}"
        break
      if let some w := broken? s then
        bad := bad.push s!"run {run}, step {i}, after {repr e} at {repr p}: {w}\n{s.buf.lines}"
        break
      -- what a frame draws of it: only lines on screen, in order, the caret's among them
      let v := s.viewRows (max s.editorRows 1)
      let ls := v.rows.filterMap fun (l, part) => if part == .text then some l else none
      if ls.any s.cur.fold.map.hides || (ls.zip (ls.extract 1 ls.size)).any fun (a, b) => a ≥ b then
        bad := bad.push s!"run {run}, step {i}: hidden lines on screen"; break
      if !s.caretHidden && !ls.contains s.buf.cur.line then
        bad := bad.push s!"run {run}, step {i}, after {repr e}: the caret is not on screen"; break
    if bad.size > 3 then break
  check s!"folding: random edits and undos in a tab with {if rows then "rows" else "folds"} do \
    what they do in a plain tab" bad.isEmpty (bad.getD 0 "")

/-! ## Clicks and keys -/

/-- `s` after a left press at the middle of the named target `name`, settled. The value is `none`
when no target has the name. -/
def click? (s : State) (name : String) : Option State := do
  let (_, r) ← (PxTargets.targets s).find? (·.1 == name)
  let m := PaneScroll.at_ s .press (r.x + r.w / 2) (r.y + r.h / 2)
  return PixelHitPath.settle (evs s [.mouse m, .mouse { m with kind := .release }]).1

/-- The rows as a user has them: closed at first, opened and closed by clicks, edited in place. -/
def rowClicks (check : Check) : IO Unit := do
  let lines := modelFile 12
  let s0 := PixelHitPath.scene 1440 900 #["/w/a.lean"] (text := "\n".intercalate lines.toList)
  let s := PixelHitPath.run1 s0 .toggleRows
  let drawn (s : State) : List String := s.linesOnScreen
  check "rows: all closed at first, no code on screen" (s.asRows && (drawn s).isEmpty)
    s!"{drawn s}"
  let names := (PxTargets.targets s).map (·.1) |>.filter (·.startsWith "row:")
  check "rows: each command has a header" (names.contains "row:part0" &&
    names.contains "row:part3_vol" && names.contains "row:import, open") s!"{names}"
  let some a := click? s "row:part1" | check "rows: a click finds the header" false ""
  let head := (lines.idxOf? "def part1 : Solid :=").getD 0
  check "rows: a click opens the row and shows its code"
    (drawn a == ["/-- Feature 1 of the part. -/", "def part1 : Solid :=", lines[head + 1]!, ""] &&
      a.buf.cur == ⟨head, 0⟩ && a.selectedRow? == some 2) s!"{drawn a} {repr a.buf.cur}"
  let b := typed (evs a [.key .enter {}, .key .endKey {}, .key .enter {}]).1 "-- new"
  check "rows: the code of an open row is edited in place"
    (b.buf.getLine (head + 1) == "  -- new" && b.buf.lineCount == lines.size + 1 &&
      (b.cur.fold.rows.filter (·.isOpen)).size == 1) s!"{b.buf.getLine (head + 1)}"
  let some two := click? (PixelHitPath.settle b) "row:part2"
    | check "rows: the next header" false ""
  check "rows: each row opens by itself" ((two.cur.fold.rows.filter (·.isOpen)).map (·.key) ==
    #["part1", "part2"]) ""
  let some c := click? two "row:part1" | check "rows: the header of an open row" false ""
  check "rows: another click closes the row, and the caret stands for it"
    ((c.cur.fold.rows.filter (·.isOpen)).map (·.key) == #["part2"] && c.selectedRow? == some 2 &&
      c.caretHidden) ""
  let d := typed c "z"
  check "rows: a letter at a closed row changes nothing and opens nothing"
    (d.buf.lines == c.buf.lines && d.caretHidden && d.undo.past.length == c.undo.past.length) ""
  let u := (cmd (cmd (PixelHitPath.run1 c .foldAll) .undo).1 .undo).1
  check "rows: undo goes over the same document" (u.buf.lines == s0.buf.lines) ""
  let text := PixelHitPath.run1 c .toggleRows
  check "rows: the Lean text is the same document, with every line"
    (!text.asRows && !text.folded && text.buf.lines == c.buf.lines &&
      text.cur.undo.past.length == c.cur.undo.past.length) ""
  let again := PixelHitPath.run1 text .toggleRows
  check "rows: back from the text, the open rows are open"
    ((again.cur.fold.rows.filter (·.isOpen)).map (·.key) == #["part2"]) ""
  -- keys: up and down over closed headers, right opens
  let k0 := s.selectRow 0
  let k2 := (keys k0 [.down, .down]).1
  check "rows: Down goes from header to header" (k2.selectedRow? == some 2 && k2.caretHidden) ""
  let k3 := (keys k2 [.right]).1
  check "rows: Right opens the row" (!k3.caretHidden && k3.selectedRow? == some 2) ""
  let k4 := (keys k3 [.down, .down, .down, .up]).1
  check "rows: from the header of an open row Down goes to the next header"
    (k4.selectedRow? == some 4 && k4.atHeader) s!"{repr k4.selectedRow?}"
  -- the ways into closed code open it
  let target := (lines.idxOf? "def part9 : Solid :=").getD 0
  let g := (s.setCursorAt ⟨target, 4⟩).ensureVisible
  check "rows: a jump into a closed row opens it" (!g.caretHidden &&
    (drawn g).contains "def part9 : Solid :=") s!"{drawn g}"
  let sel := s.selectRow 10
  check "rows: a jump to the very place of the caret opens its closed row"
    (sel.caretHidden && !(sel.jumpTo sel.buf.cur).1.caretHidden) ""
  let diag : Diag := { start := ⟨target, 4⟩, stop := ⟨target, 9⟩, severity := .error,
                       message := "it does not fit" }
  let e := s.modifyDoc fun d => { d with diagnostics := #[diag] }
  let shown := (e.rowsShown 200).filter (·.errors > 0)
  check "rows: an error in closed code shows on its header"
    (shown.map (·.row.key) == #["part9"]) s!"{shown.map (·.row.key)}"
  let n := PixelHitPath.run1 e .nextDiag
  check "rows: Next Problem opens the row" (!n.caretHidden && n.buf.cur.line == target) ""
  -- a writer
  let w := (s.writeRanges #[{ start := ⟨head, 0⟩, stop := ⟨head, 0⟩,
                              newText := "def other : Solid :=\n  block 1 1 1\n\n" }]).1
  check "rows: a written feature is a new closed row, and nothing opens"
    (w.cur.fold.rows.size == s.cur.fold.rows.size + 1 && w.cur.fold.rows.all (!·.isOpen) &&
      (broken? w).isNone) s!"{broken? w}"
  -- an open comment takes the rows after it, and gives them back closed
  let o := typed (evs a [.key .enter {}, .key .home {}]).1 "/-"
  let o := (evs o [.key .backspace {}, .key .backspace {}]).1
  check "rows: a comment opened and taken back leaves the closed rows closed"
    ((o.cur.fold.rows.filter (·.isOpen)).map (·.key) == #["part1"])
    s!"{(o.cur.fold.rows.filter (·.isOpen)).map (·.key)}"
  -- facts and a block
  let refused : RowHeader := { icon := "symbol-misc", detail := "block 2 1 1", state := "refused",
                               tone := .bad, notes := #["the hole is outside the solid"] }
  let f := s.setRowFacts "/w/a.lean"
    #[{ key := "part1", gen? := some s.cur.editGen, header := refused }]
  let v := (f.rowsShown 100)[2]!
  check "rows: a refused row shows its reason when it is closed"
    (v.header.state == "refused" && v.notes == #["the hole is outside the solid"] &&
      f.cur.fold.map.total f.buf.lineCount == s.cur.fold.map.total s.buf.lineCount + 1) ""
  let old := f.modifyDoc fun d => { d with editGen := d.editGen + 1 }
  check "rows: a state about an older text is out of date"
    ((old.rowsShown 100)[2]!.header.state == "out of date") ""
  let bl := PixelHitPath.settle (s.setRowBlock (some (2, 200)))
  check "rows: a block below a row has its place"
    ((PxRows.blockPlace? bl).any fun b => b.h ≥ 190 && b.w > 200) s!"{repr (PxRows.blockPlace? bl)}"

/-- Folds in an ordinary file: the commands, the gutter, the mark after the head. -/
def foldClicks (check : Check) : IO Unit := do
  let src := "namespace A\n\n/- one\ntwo -/\ndef a : Nat :=\n  let x := 1\n  x\n\n\
    structure P where\n  x : Nat\n\nend A\ndef z := 1"
  let s := PixelHitPath.scene 1440 900 #["/w/a.lean"] (text := src)
  let s := s.modifyDoc fun d => { d with symbols := Outline.symbols .lean d.buf.lines }
  check "folds: the ranges of a small file" (s.foldRanges == #[(0, 11), (2, 3), (4, 6), (8, 9)])
    s!"{s.foldRanges}"
  let a := PixelHitPath.run1 (s.setCursorAt ⟨5, 3⟩) .fold
  check "folds: Fold closes the range around the caret, which goes to the end of the head"
    (a.cur.fold.folds == #[(4, 6)] && a.buf.cur == ⟨4, 14⟩) s!"{a.cur.fold.folds}"
  let d := (keys a [.down]).1
  check "folds: Down goes over the hidden lines" (d.buf.cur.line == 7) ""
  check "folds: Right at the end of the head goes over them too"
    ((keys a [.right]).1.buf.cur == ⟨7, 0⟩) ""
  check "folds: Left after them goes to the end of the head"
    ((keys (a.setCursorAt ⟨7, 0⟩) [.left]).1.buf.cur == ⟨4, 14⟩) ""
  let j := (a.setCursorAt ⟨5, 3⟩).ensureVisible
  check "folds: a jump into hidden text unfolds it" (!j.folded) ""
  let t := (a.setCursorAt ⟨0, 0⟩)
  let t := typed (evs t [.key .enter {}]).1 "x"
  check "folds: an edit above moves the fold with its lines" (t.cur.fold.folds == #[(5, 7)])
    s!"{t.cur.fold.folds}"
  -- the mark after the head, and the chevron
  let l := layout a
  let x := (a.foldMark? 4).getD 0
  let press (s : State) (col row : Nat) : State :=
    (evs s [.mouse { kind := .press, button := .left, col, row }]).1
  check "folds: a click on the mark after the head unfolds"
    (a.foldMark? 4 == some 15 && !(press a (l.text.x + x + 1) (l.text.y + 4)).folded) s!"{x}"
  let c := press s (l.gutter.x + l.gutter.w - 2) (l.text.y + 4)
  check "folds: a click on the chevron folds" (c.cur.fold.folds == #[(4, 6)]) ""
  let all := PixelHitPath.run1 s .foldAll
  check "folds: Fold All and Unfold All"
    (all.linesOnScreen == ["namespace A", "def z := 1"] &&
      !(PixelHitPath.run1 all .unfoldAll).folded) s!"{all.linesOnScreen}"
  check "folds: a tab that folds nothing draws what it drew" ((render s s.cols s.rows).cells ==
    (render (PixelHitPath.run1 all .unfoldAll |>.setCursorAt s.buf.cur |>.prepareFrame)
      s.cols s.rows).cells) ""

/-- The checks of this module. -/
def run (check : Check) : IO Unit := do
  mapChecks check
  rowChecks check
  walk check true 3 60 60
  walk check false 5 60 60
  rowClicks check
  foldClicks check

end LeanTests.CodeFolding
