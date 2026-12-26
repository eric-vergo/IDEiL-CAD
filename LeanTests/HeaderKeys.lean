/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanTests.ClosedRows

/-!
# The keyboard at the header of a row

After a click on a header the keys are for the row, open or closed, and no key changes its code. The
tests click and press as a user does:

* **still**: each key and command of the text, at the header of an open and of a closed row, changes
  neither the text nor the history, and the keyboard stays with the header;
* **ways**: the arrows go from header to header and close and open rows. Enter, a click in the code
  and a jump lead into the code, and Esc leads back;
* **undo**: undo and redo open the row that changed and keep the keyboard with a header. The rows
  that changed are lit until the next key or press, and a row that an undo opened closes with the
  next change, unless the user went into its code;
* **random**: random clicks, keys and commands in a tab shown as rows. What is typed in the code
  gives the text of a plain tab, and what is typed at a header changes nothing.

`IDEIL_HEADER_KEYS_RUNS` sets the number of random runs.
-/

namespace LeanTests.HeaderKeys

open Ideil.Core Ideil.Term Ideil.UI IdeilGui
open LeanTests.Support LeanTests.CodeFolding LeanTests.ClosedRows
open EditDiff (Rng)

/-- The scene of `ClosedRows` with the row `two` open or closed after clicks on its header. -/
def scenes (check : Check) : IO (List (String × State)) := do
  let closed ← scene check
  -- (a press later than a double click)
  let some opened := click? (PixelHitPath.settle (evs closed [.tick 5000]).1) "row:two"
    | check "header keys: a header to click" false ""; return []
  check "header keys: a click opens the row, and the keyboard is with its header"
    (opened.atHeader && !opened.caretHidden && opened.selectedRow? == some 2 &&
      opened.focus == .editor) ""
  return [("closed", closed), ("open", opened)]

/-- The rings around a header that the painter makes. -/
def rings (s : State) : Nat := Id.run do
  let mut n := 0
  for op in PxRows.ops s do
    let mut op := op
    for _ in [0:4] do
      if let .shift _ _ o := op then op := o
    if let .stroke _ _ _ _ _ 2 _ := op then n := n + 1
  return n

/-- The text cursor drawn in the editor. -/
def caretDrawn (s : State) : Bool := (editorCaret? s (layout s)).isSome

/-- Keys and commands of the text that change nothing at a header. -/
def textEvents : List (String × Event) :=
  let c (x : Command) : Event := .app (.command x)
  [("a letter", .key (.char 'x') {}), ("a space", .key (.char ' ') {}),
    ("a backslash", .key (.char '\\') {}), ("Tab", .key .tab {}),
    ("Backspace", .key .backspace {}), ("Delete", .key .delete {}),
    ("a paste", .key (.paste "a\nb") {}), ("Cut", c .cut), ("Select All", c .selectAll),
    ("Cmd-A", .key (.ctrl 'a') {}), ("Cmd-X", .key (.ctrl 'x') {}), ("F2", .key (.fn 2) {}),
    ("Shift-Enter", .key .enter { shift := true }), ("Cmd-/", .key (.ctrl '/') {}),
    ("Duplicate Line", c .duplicateLine), ("Move Line Down", c .moveLineDown),
    ("Move Line Up", c .moveLineUp), ("Indent", c .indentLines),
    ("Toggle Line Comment", c .toggleComment), ("Delete Word Left", c .deleteWordLeft),
    ("Delete Word Right", c .deleteWordRight), ("an input method's replacement", .replace 1),
    ("Home", .key .home {}), ("End", .key .endKey {})]

/-- No key of the text does anything at a header, alone or after Cmd-A. -/
def still (check : Check) (name : String) (s : State) : IO Unit := do
  check s!"header keys: {name}: a ring around the header, and no text cursor"
    (rings s == 1 && !caretDrawn s) s!"{rings s}"
  for (what, e) in textEvents do
    let t := (evs s [e]).1
    check s!"header keys: {name}: {what} changes nothing"
      (t.buf.lines == lines && t.undo.past.length == s.undo.past.length && t.atHeader &&
        t.selectedRow? == some 2 && t.selection?.isNone) s!"{t.message} {t.buf.lines}"
  let t := typed (evs s [.key (.ctrl 'a') {}]).1 "flange"
  check s!"header keys: {name}: Cmd-A and a name leave the file as it is"
    (t.buf.lines == lines && t.atHeader &&
      (t.message.splitOn "Enter goes into the code").length == 2)
    t.message

/-- The ways between headers and code. -/
def ways (check : Check) (closed opened : State) : IO Unit := do
  let isOpen (s : State) (i : Nat) : Bool := s.cur.fold.rows[i]?.any (·.isOpen)
  let k (s : State) (ks : List Key) : State := (keys s ks).1
  for (name, s) in [("closed", closed), ("open", opened)] do
    check s!"header keys: {name}: Up and Down go to the headers beside"
      ((k s [.up]).selectedRow? == some 1 && (k s [.up]).atHeader &&
        (k s [.down]).selectedRow? == some 3 && (k s [.down]).atHeader &&
        (k s [.down, .up]).selectedRow? == some 2 && (k s [.down, .up]).atHeader) ""
    check s!"header keys: {name}: they stop at the first and the last row"
      ((k s [.up, .up, .up, .up]).selectedRow? == some 0 &&
        (k s [.down, .down, .down, .down]).selectedRow? == some 4) ""
    let r := k s [.right]
    let l := k s [.left]
    check s!"header keys: {name}: Right opens and Left closes, and the header keeps the keyboard"
      (isOpen r 2 && r.atHeader && !isOpen l 2 && l.atHeader && l.selectedRow? == some 2) ""
    let e := k s [.enter]
    check s!"header keys: {name}: Enter goes into the code"
      (isOpen e 2 && !e.atHeader && caretDrawn e && rings e == 0 && e.buf.lines == lines) ""
    check s!"header keys: {name}: … where a letter is typed"
      ((typed e "x").buf.getLine 10 == "xdef two : Nat :=") ((typed e "x").buf.getLine 10)
    let b := k e [.down, .esc]
    check s!"header keys: {name}: Esc in the code goes back to the header"
      (b.atHeader && b.selectedRow? == some 2 && isOpen b 2) ""
    let sel := (evs e [sh .right]).1
    check s!"header keys: {name}: Esc first ends a selection in the code"
      (!(k sel [.esc]).atHeader && (k sel [.esc]).selection?.isNone &&
        (k sel [.esc, .esc]).atHeader) ""
    -- a place that a command leads to, also the very place that stands for the row
    let j := (s.jumpTo ⟨10, 0⟩).1
    check s!"header keys: {name}: a jump to the start of the row goes into the code"
      (!j.atHeader && !j.caretHidden && caretDrawn j) ""
    let g := (cmd s .gotoLine).1
    let g := k (typed g "11") [.enter]
    check s!"header keys: {name}: Go to Line goes into the code"
      (g.overlay.isNone && !g.atHeader && !g.caretHidden && g.buf.cur == ⟨10, 0⟩)
      s!"{repr g.buf.cur} {g.message}"
    let g := k (typed (cmd s .gotoLine).1 "15") [.esc]
    check s!"header keys: {name}: Go to Line that was left goes back to the header"
      (g.overlay.isNone && g.atHeader && g.selectedRow? == some 2) s!"{repr g.buf.cur}"
    let f := typed (cmd s .find).1 "def two"
    check s!"header keys: {name}: Find goes into the code"
      (!f.atHeader && !f.caretHidden && f.buf.lines == lines) ""
    let bad : Diag := { start := ⟨10, 0⟩, stop := ⟨10, 3⟩, severity := .error, message := "no" }
    let d := (cmd (s.modifyDoc fun d => { d with diagnostics := #[bad] }) .nextDiag).1
    check s!"header keys: {name}: Next Problem goes into the code"
      (!d.atHeader && !d.caretHidden) ""
  -- a click in the code, at the very place of the caret
  let l := layout opened
  let row := ((opened.viewRows l.text.h).rowOf? 10).getD 0
  let m : Mouse := { kind := .press, button := .left, col := l.text.x, row := l.text.y + row }
  let c := (evs opened [.mouse m, .mouse { m with kind := .release }]).1
  check "header keys: a click in the code goes into it"
    (!c.atHeader && caretDrawn c && c.buf.cur == ⟨10, 0⟩) s!"{repr c.buf.cur}"
  -- several rows
  check "header keys: Shift-Down at the header of an open row selects none of its code"
    (evs opened [sh .down]).1.atHeader ""
  let two := (evs closed [sh .down]).1
  check "header keys: selected rows are rows: Esc goes back to a header"
    (two.picksRows && (k two [.esc]).atHeader) ""
  let next := (evs (closed.openRow 3 |>.selectRow 2) [sh .left, .key .delete {}, .key .delete {}]).1
  check "header keys: after Delete of a row the keyboard is with the header of the next, open one"
    (next.atHeader && next.buf.lines == without 9 12) s!"{next.buf.lines}"
  -- the words that the header has no room for
  let wide := "/-- d -/\ndef part : Nat :=\n  1\n\ndef lid : Nat := 2"
  let s := PixelHitPath.run1 (PixelHitPath.scene 700 700 #["/w/a.lean"] (text := wide)) .toggleRows
  let long := "cut: block 12 × 34 × 56, " ++ ", ".intercalate (List.replicate 12 "radius 1234")
  let s := s.setRowFacts "/w/a.lean" #[{ key := "part", header := { detail := long } },
    { key := "lid", header := { detail := "radius 2" } }]
  let o := PixelHitPath.settle (evs (s.openRow 0 |>.openRow 1) [.tick 1]).1
  let v := o.rowsShown 60
  check "header keys: an open row shows the words whole that its header has no room for"
    (" ".intercalate (v[0]!.notes.toList) == long && v[0]!.header.detail.isEmpty)
    s!"{v[0]!.notes} {o.cur.fold.cols}"
  check "header keys: … and only those"
    (v[1]!.notes.isEmpty && v[1]!.header.detail == "radius 2") ""
  let c := PixelHitPath.settle (evs (o.closeRow 0) [.tick 2]).1
  check "header keys: a closed row keeps its one line" ((c.rowsShown 60)[0]!.notes.isEmpty) ""

/-- Undo and redo at a header. -/
def undo (check : Check) (closed opened : State) : IO Unit := do
  let isOpen (s : State) (i : Nat) : Bool := s.cur.fold.rows[i]?.any (·.isOpen)
  let edit : UITextEdit := { start := ⟨15, 8⟩, stop := ⟨15, 9⟩, newText := "7" }
  for (name, s) in [("closed", closed), ("open", opened)] do
    -- a change of `three` that another part of the app writes while the header of `two` is selected
    let w := (s.writeRanges #[edit]).1
    check s!"header keys: {name}: a written change leaves the keyboard with its header"
      (w.buf.getLine 15 == "  block 7" && w.atHeader && w.selectedRow? == some 2 && !isOpen w 3) ""
    let u := (keys w [.ctrl 'z']).1
    check s!"header keys: {name}: undo opens the row that changed, and is at its header"
      (u.buf.lines == lines && isOpen u 3 && u.selectedRow? == some 3 && u.atHeader)
      s!"{repr u.selectedRow?} {u.message}"
    let r := (cmd (u.closeRow 3) .redo).1
    check s!"header keys: {name}: … and so does redo"
      (r.buf.getLine 15 == "  block 7" && isOpen r 3 && r.atHeader && r.selectedRow? == some 3) ""
    let t := (keys u [.delete, .backspace, .char 'x']).1
    check s!"header keys: {name}: the keys after an undo change no text" (t.buf.lines == lines) ""
    let q := (w.undoQuiet).1
    check s!"header keys: {name}: the undo of a gesture opens nothing"
      (q.buf.lines == lines && !isOpen q 3 && q.atHeader && q.selectedRow? == some 2) ""
  -- a change of each of three rows, then undo and redo of all: at most one row is open for it
  -- (the number in the body of row 1, 2 or 3)
  let put (i : Nat) : UITextEdit :=
    { start := ⟨3 + 4 * i, 8⟩, stop := ⟨3 + 4 * i, 9⟩, newText := "7" }
  let shown (s : State) : Array Nat :=
    (Array.range s.cur.fold.rows.size).filter (isOpen s)
  let lit (s : State) : Array Nat :=
    ((s.rowsShown 200).filter (·.lit)).map (·.idx)
  let w := [1, 2, 3].foldl (init := closed) fun s i => (s.writeRanges #[put i]).1
  let w := (keys w [.up]).1
  check "header keys: written changes open and light nothing"
    ((shown w).isEmpty && (lit w).isEmpty && w.buf.lines != lines) s!"{shown w} {lit w}"
  for viaKey in [true, false] do
    let mut s := w
    for (c, k, order) in [(Command.undo, Key.ctrl 'z', [3, 2, 1]),
        (.redo, .ctrl 'y', [1, 2, 3]), (.undo, .ctrl 'z', [3, 2, 1])] do
      for i in order do
        s := if viaKey then (keys s [k]).1 else (cmd s c).1
        check s!"header keys: a run of undo and redo (keys: {viaKey}) shows row {i} alone"
          (shown s == #[i] && lit s == #[i] && s.selectedRow? == some i && s.atHeader)
          s!"open {shown s}, lit {lit s}, {repr s.selectedRow?}"
    check "header keys: … and gives the text back" (s.buf.lines == lines) ""
  let u := (keys w [.ctrl 'z']).1
  let still := (evs u [.tick 9000]).1
  check "header keys: the light stays without a key" (lit still == #[3]) ""
  let k := (keys u [.up]).1
  check "header keys: the next key puts the light out, and the row stays open"
    ((lit k).isEmpty && shown k == #[3]) s!"{lit k} {shown k}"
  let e := (u.writeRanges #[{ put 1 with newText := "9" }]).1
  check "header keys: another change of the text closes the row that the undo opened"
    ((shown e).isEmpty && (lit e).isEmpty) s!"{shown e}"
  -- the row stays open for a user who went into its code, or opened it
  let c := (keys u [.enter]).1
  check "header keys: Enter goes into the code of the row that an undo opened" (!c.onHeader) ""
  let c := (keys c [.esc, .ctrl 'z']).1
  check "header keys: … and the row stays open after the next undo" (shown c == #[2, 3])
    s!"{shown c}"
  let c := (keys (keys w [.ctrl 'z', .left, .right]).1 [.ctrl 'z']).1
  check "header keys: a row that the user closed and opened stays open" (shown c == #[2, 3])
    s!"{shown c}"
  let c := (cmd (cmd w .undo).1 .unfoldAll).1
  let c := (cmd c .undo).1
  check "header keys: after Open All, an undo closes nothing"
    ((shown c).size == c.cur.fold.rows.size) s!"{shown c}"
  -- in the code, undo stays there
  let t := typed (keys opened [.enter]).1 "x"
  let u := (keys t [.ctrl 'z']).1
  check "header keys: undo in the code stays in the code" (u.buf.lines == lines && !u.atHeader) ""

/-- Random clicks and keys against a plain tab. -/
def random (check : Check) (seed : UInt64) (runs steps : Nat) : IO Unit := do
  let mut r : Rng := ⟨seed⟩
  let mut bad : Array String := #[]
  let mut atHeaders := 0
  let mut inCode := 0
  for run in [0:runs] do
    let start := PixelHitPath.scene 1200 900 #["/w/a.lean"] (text := src)
    let mut plain := start
    let mut s := PixelHitPath.run1 start .toggleRows
    let mut now := 10000
    let mut said : Array String := #[]
    for i in [0:steps] do
      let (r1, what) := r.below 10
      let (r2, x) := r1.below (max s.cur.fold.rows.size 1)
      let (r3, y) := r2.below textEvents.length
      let (r4, z) := r3.below 12
      let (r5, twice) := r4.below 4
      r := r5
      now := now + 2000
      s := (evs s [.tick now]).1
      plain := (evs plain [.tick now]).1
      let before := s
      let undoing : Option Command :=
        if what == 8 then some (if z < 9 then .undo else .redo) else none
      let ev : Event := match undoing with
        | some c => .app (.command c)
        | none => match what with
          | 0 => .tick (now + 1)
          | 1 | 2 | 3 | 4 => (textEvents.getD y ("", .tick now)).2
          | 9 => .key #[.left, .right, .up, .down, .left, .right][z % 6]! { shift := true }
          | _ => .key #[.up, .down, .left, .right, .enter, .esc, .enter, .down, .pageDown, .pageUp,
              .ctrlHome, .ctrlEnd][z]! {}
      said := said.push s!"{if what == 0 then s!"click {x}" else (repr ev).pretty}"
      if what == 0 then
        s := PixelHitPath.settle s
        if let some row := s.cur.fold.rows[x]? then
          s := (s.selectRow x).revealRow x
          s := (click? (PixelHitPath.settle s) s!"row:{row.key}").getD s
          if !s.atHeader then
            bad := bad.push s!"run {run}: a click is not at the header: {said}"; break
          if twice == 0 then s := (keys s [.enter]).1
        continue
      let picks := before.picksRows && (ev matches .key .delete _ | .key .backspace _ |
        .app (.command .deleteWordLeft) | .app (.command .deleteWordRight))
      s := (evs s [ev]).1
      if undoing.isSome || !before.onHeader || picks then
        -- the plain tab has the same caret and selection
        plain := (evs (plain.modifyDoc fun d =>
          { d with buf := d.buf.setCursor before.buf.cur, anchor := before.anchor }) [ev]).1
        inCode := inCode + 1
      else
        atHeaders := atHeaders + 1
        if s.buf.lines != before.buf.lines || s.undo.past.length != before.undo.past.length then
          bad := bad.push s!"run {run}, step {i}: a header let the text change: {said}\n\
            {s.buf.lines}"
          break
      if s.overlay.isSome || plain.overlay.isSome then
        s := { s with overlay := none }
        plain := { plain with overlay := none }
      if s.buf.lines != plain.buf.lines then
        bad := bad.push s!"run {run}, step {i}: {said}\n{s.buf.lines}\n{plain.buf.lines}"; break
      if let some w := broken? s <|> unseen? s then
        bad := bad.push s!"run {run}, step {i}: {said}: {w}"; break
      if undoing.isSome && before.onHeader && s.buf.lines != before.buf.lines && !s.atHeader then
        bad := bad.push s!"run {run}, step {i}: undo left the header: {said}"; break
    if bad.size > 3 then break
  check "header keys: random clicks and keys give the text of a plain tab, or change nothing"
    bad.isEmpty (bad.getD 0 "")
  check "header keys: the random keys came to headers and to code"
    (atHeaders > runs * steps / 10 && inCode > runs * steps / 10) s!"{atHeaders} {inCode}"

/-- The checks of this module. -/
def run (check : Check) : IO Unit := do
  let [(_, closed), (_, opened)] ← scenes check | return
  still check "closed" closed
  still check "open" opened
  ways check closed opened
  undo check closed opened
  let runs := ((← IO.getEnv "IDEIL_HEADER_KEYS_RUNS").bind (·.toNat?)).getD 60
  random check 11 runs 60

end LeanTests.HeaderKeys
