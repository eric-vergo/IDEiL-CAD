/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import IdeilGui.Loop
import Ideil.Core.FileState
import Ideil.Edit.Indent
import Ideil.Edit.LineOps
import Ideil.Project.Document
import Ideil.Project.Search
import Ideil.UI.EngineBridge
import LeanTests.PhysicalCopies
import LeanTests.ExactDocument
import LeanTests.ExactPublication
import LeanTests.SavedTab
import LeanTests.Support.Check
import LeanTests.Support.Events
import LeanTests.Support.Mouse
import LeanTests.Support.TempDir

/-!
# File bytes and editor line endings

The uniform conversion wrappers and their simulation tests exercise `Document.decode`,
`Document.encode` and `Document.saved`. The editor keeps a separate physical layout. Its dirty
flag compares file bytes. A lone carriage return can leave these bytes unchanged while making
Lean read different text. The editor checks this condition separately.

The command tests exercise the status item, conversion, notices and recovery. The disk tests
cover checked writes, exact publication and mixed separators in recovery copies.
-/

namespace LineEndings

open Ideil.Core Ideil.Term Ideil.UI
open LeanTests.Support (Check evs keys cmd)
open LeanTests.Support.Mouse (press release)

/-- The GUI state with the VS Code chrome on one tab of `raw` (as a load of that file makes it). -/
def gui (raw : String) (cols := 140) (rows := 40) : State :=
  let x := Document.decode raw
  let p : System.FilePath := "/tmp/ideil-line-endings/sample.lean"
  let d : EditorDoc := ({ buf := x.buf, doc := x.doc p "sample.lean" } : EditorDoc).withLang
  let s : State := { State.ofDoc d cols rows with isGui := true, engineLabel := "engine: -",
                                                  checkLabel := "check: -" }
  ((s.initTheme {}).withBar none |>.withChrome (some "on")).ensureVisible

/-- The open quick pick of `s`, if there is one. -/
def pick? (s : State) : Option QuickPickState :=
  match s.overlay with | some (.quickPick q) => some q | _ => none

/-- True if the status text of `s` shows `item`. -/
def shows (s : State) (item : String) : Bool := ((statusText s).splitOn item).length > 1

/-- 1. Files on disk. -/
def files (check : Check) : IO Unit := LeanTests.Support.withRtTempDir fun dir => do
  let saveBack (name raw : String) : IO (Document × Buffer × String) := do
    let p := dir / name
    IO.FS.writeFile p raw
    let (d, b) ← Document.load p
    match ← d.save b with
    | .saved _ => return (d, b, ← IO.FS.readFile p)
    | .changedOnDisk _ => return (d, b, "<conflict>")
  let (d, b, after) ← saveBack "mostly-crlf.lean" "a\nb\r\nc\r\n"
  check "files: mostly CRLF, the first line LF: CRLF, no CR in the lines, saved CRLF for every line"
    (d.crlf && d.savedCrlf && b.lines == #["a", "b", "c"] && after == "a\r\nb\r\nc\r\n")
    s!"{d.crlf} {b.lines} {repr after}"
  let mut same := #[]
  for (name, raw) in [("lf.lean", "a\nb\n"), ("crlf.lean", "a\r\nb\r\n"),
      ("nofinal.lean", "a\r\nb"), ("empty.lean", ""), ("one.lean", "x")] do
    let (_, _, after) ← saveBack name raw
    if after != raw then same := same.push s!"{name}: {repr after}"
  check "files: LF, CRLF, no final newline, empty and one line are saved byte for byte"
    same.isEmpty s!"{same}"
  -- a load writes nothing: the bytes and the modification time stay
  let p := dir / "mixed.lean"
  IO.FS.writeFile p "a\r\nb\nc\r\n"
  let t0 ← Ideil.Rt.IO.mtime? p
  let (d, b) ← Document.load p
  let t1 ← Ideil.Rt.IO.mtime? p
  check "files: opening a file with mixed line ends changes nothing on disk"
    (t0 == t1 && (← IO.FS.readFile p) == "a\r\nb\nc\r\n" && d.crlf && b.lines.size == 3)
    s!"{t0} {t1}"

/-- 2. The status item and the command. -/
def statusItem (check : Check) : IO Unit := do
  let g0 := gui "def a := 1\r\ndef b := 2\r\n"
  check "status: a CRLF tab shows CRLF" (shows g0 "CRLF  {} ") (statusText g0)
  let some (c, w) := RunChrome.eolItemCols g0
    | check "status: the end-of-line item's cells" false (statusText g0)
  let row := (layout g0).status.y
  check "status: the item under its cells is the end-of-line item"
    (RunChrome.statusHit g0 (c + w / 2) == some .eol) s!"{c} {w}"
  let (g1, _) := evs g0 [press (c + w / 2) row, release (c + w / 2) row]
  let labels := (pick? g1).map fun q => q.items.map (·.label)
  let current := (pick? g1).bind fun q =>
    (q.filtered[q.sel]?).bind fun (i, _) => q.items[i]?.map (·.label)
  check "status: a press on it opens the pick of LF and CRLF, CRLF current and selected"
    (labels == some #["LF", "CRLF"] && current == some "CRLF" &&
      ((pick? g1).any fun q => q.items.any fun it => it.label == "CRLF" && it.detail == "current"))
    s!"{labels} {current}"
  let (g2, _) := cmd g1 (.setEol false)
  check "status: LF chosen: the tab is LF, dirty, and the bar shows LF"
    (!g2.doc.crlf && g2.doc.dirty && shows g2 "  LF  {} " && g2.buf.lines == g0.buf.lines)
    (statusText g2)
  let (g3, _) := cmd g2 (.setEol true)
  check "status: CRLF chosen again: clean, the bar shows CRLF" (g3.doc.crlf && !g3.doc.dirty)
    (statusText g3)
  check "command: the palette lists Change End of Line Sequence, not its rows"
    (Command.all.contains .changeEol && Command.changeEol.title == "Change End of Line Sequence" &&
      (Command.setEol true).hidden) ""
  let ro := g0.modifyDoc fun d => { d with readOnly := true }
  let (r1, _) := cmd ro (.setEol false)
  check "command: a read-only tab keeps its sequence" (r1.doc.crlf && !r1.doc.dirty) r1.message

/-- 3. Edits in a CRLF tab. -/
def edits (check : Check) : IO Unit := do
  let g0 := gui "def a := 1\r\ndef b := 2\r\n"
  let g0 := g0.setBuf (g0.buf.setCursor ⟨0, 3⟩)
  let (g1, _) := keys g0 [.char 'x', .enter]
  check "edits: a typed character and a line break: dirty, still CRLF, no CR in the lines"
    (g1.doc.dirty && g1.doc.crlf && g1.buf.lines.size == 3 &&
      g1.buf.lines.all fun l => !l.contains '\r') s!"{g1.buf.lines}"
  check "edits: the cursor column counts no CR (after the line break: line 2, column 1)"
    (g1.buf.cur == ⟨1, 0⟩) s!"{repr g1.buf.cur}"
  let (g2, _) := cmd (cmd g1 .undo).1 .undo
  check "edits: Undo back to the saved text: clean, CRLF"
    (!g2.doc.dirty && g2.doc.crlf && sameLines g2.buf.lines g0.buf.lines) s!"{g2.buf.lines}"
  let (g3, _) := cmd g2 .redo
  check "edits: Redo: dirty again, CRLF" (g3.doc.dirty && g3.doc.crlf) s!"{g3.buf.lines}"
  check "edits: the text a save writes has CRLF for every line"
    (Document.encode g3.buf g3.doc.finalNewline g3.doc.crlf ==
      String.intercalate "\r\n" g3.buf.lines.toList ++ "\r\n") ""
  let m := gui "a\r\nb\nc\r\n"
  check "edits: a file with mixed line ends opens clean, as CRLF" (!m.doc.dirty && m.doc.crlf) ""

/-! ## What Lean reads -/

/-- Each text of exactly `n` characters over `cs`. -/
def textsOf (cs : List Char) : Nat → List String
  | 0 => [""]
  | n + 1 => (textsOf cs n).flatMap fun t => cs.map fun c => t.push c

/-- Constructor calls and patterns for the uniform document API. -/
private def constructors : Bool :=
  let d : Document :=
    ⟨"x", "x", true, true, true, false, false, false, false, none, none, none, none⟩
  let a := Document.mk "x" "x" true true true false false false false none none none none
  let b : Document.Decoded := ⟨{}, true, false, false⟩
  let c := Document.Decoded.mk {} true false false
  let e : Document.Decoded :=
    { buf := { lines := #["x", "y"] }, finalNewline := true, crlf := false, leanDiffers := false }
  let ⟨_, _, nl, _, _, _, _, _, _, _, _, _, _⟩ := d
  let ⟨_, finalNewline, crlf, _⟩ := b
  nl == a.finalNewline && finalNewline == c.finalNewline && crlf == c.crlf &&
    Document.encode e.buf e.finalNewline e.crlf == "x\ny\n"

private def cycleEnds (x : Document.Layout) (lines : Array String)
    (changes : List (Option EndChange)) (raw : String) (finalNewline crlf : Bool) : Bool :=
  let check := do
    let cs ← changes.mapM id
    let (y, back) ← x.editEnds lines cs
    let (z, redo) ← y.editEnds x.lines back
    let (w, _) ← z.editEnds lines redo
    return y.payload.toOption == some raw && y.finalNewline == finalNewline && y.crlf == crlf &&
      z.agrees x && z.crlf == x.crlf && w.agrees y && w.crlf == y.crlf
  check.getD false

private def blockCycles (_ : Unit) : Bool := Id.run do
  let x := { Document.decodeLayout "a\rb\nc\r\nd" true with crlf := false }
  let b : Buffer := { lines := x.lines }
  let some (down, _) := Ideil.Edit.LineOps.moveLinesDown b 1 2 | return false
  let some (up, _) := Ideil.Edit.LineOps.moveLinesUp b 2 3 | return false
  let (dup, _) := Ideil.Edit.LineOps.duplicateLines b 2 3
  return cycleEnds x down.lines [x.swapBlocks 1 3 4] "a\rd\r\nb\nc" false false &&
    cycleEnds x up.lines [x.swapBlocks 1 2 4] "a\rc\r\nd\nb" false false &&
    cycleEnds x dup.lines [x.copyBlock 2 4] "a\rb\nc\r\nd\nc\r\nd" false false &&
    cycleEnds x #["a", "b"] [x.eraseBlock 2 4] "a\rb" false false &&
    cycleEnds x x.lines [x.setFinal true] "a\rb\nc\r\nd\n" true false &&
    (x.swapBlocks 1 1 3).isNone && (x.swapBlocks 1 3 5).isNone &&
    (x.eraseBlock 2 1).isNone && (x.eraseBlock 3 5).isNone &&
    (x.editEnds x.lines [⟨4, 0, .uniform .lf 0, false, false⟩]).isNone &&
    (x.editEnds x.lines [⟨0, 1, .uniform .lf 0, false, false⟩]).isNone

private def enterAfterPreference (raw : String) (crlf : Bool) (expected : String) : Bool :=
  Id.run do
    let s := Document.FileState.load raw true
    let p := s.prefer crlf
    let b : Buffer := { lines := p.current.lines, cursor := ⟨0, 2⟩ }
    let edited := Ideil.Edit.Indent.insertNewline b
    let some separators := p.current.split b.cur.line | return false
    let x := { p.current with lines := edited.lines, separators }
    return !p.dirty && p.current.agrees s.current && (p.rebuild x).dirty &&
      x.payload.toOption == some expected

private def savedCycles (_ : Unit) : Bool := Id.run do
  let original := "x\rx\nx\r\n"
  let s := Document.FileState.load original true
  let b : Buffer := { lines := s.current.lines, cursor := ⟨1, 1⟩ }
  let typed := b.insertChar 'λ'
  let t := s.replaceLine 1 (typed.getLine 1)
  if !t.dirty || !sameLines typed.lines t.current.lines || t.saved.baseline.text != original then
    return false
  let restored := t.replaceLine 1 (typed.backspace.getLine 1)
  if restored.dirty || (restored.prefer (!s.current.crlf)).dirty then return false
  let .ok image := Document.FileImage.prepare t.current | return false
  let later := (t.replaceLine 2 "later").replaceLine 0 "other"
  let failed := later.acknowledge none
  let written := later.acknowledge (some image)
  if failed.saved.baseline.text != original || !failed.dirty || !written.dirty ||
      !written.current.agrees later.current || !written.saved.layout.agrees t.current ||
      written.saved.baseline.text != "x\rxλ\nx\r\n" then return false
  let partialUndo := written.replaceLine 0 "x"
  let undo := partialUndo.replaceLine 2 "x"
  if !partialUndo.dirty || undo.dirty || !(undo.replaceLine 2 "later").dirty then return false
  let fusion := s.replaceLine 1 ""
  if !fusion.dirty || !(Document.FileImage.prepare fusion.current matches .error .fusion) then
    return false
  let crlf := Document.FileState.load "a\r\n" true
  let ambiguous := { crlf.current with lines := #["a\r"], separators := .uniform .lf 1 }
  if !(crlf.rebuild ambiguous).dirty ||
      !(Document.FileImage.prepare ambiguous matches .error .embedded) then return false
  let expanded := { crlf.current with separators := .explicit #[.crlf] }
  if (crlf.rebuild expanded).dirty then return false
  let shifted := Document.decodeLayout "x\nx\rx\r\n" true
  let moved := s.rebuild shifted
  if !moved.dirty || (moved.rebuild s.current).dirty then return false
  let exposed := s.rebuild (Document.decodeLayout original false)
  let malformed := { s.current with separators := .uniform .lf 0 }
  return !exposed.dirty && (exposed.replaceLine 3 "a").dirty && (s.rebuild malformed).dirty &&
    !(s.replaceLine s.current.lines.size "ignored").dirty &&
    !(Document.FileState.load "" false |>.prefer true).dirty

private def cacheAgrees (raw : String) (hide : Bool) : Bool := Id.run do
  let s := Document.FileState.load raw hide
  if s.dirty || (s.rebuild (Document.decodeLayout raw (!hide))).dirty then return false
  for i in [:s.current.lines.size] do
    let t := s.replaceLine i ""
    let u := t.replaceLine i "a"
    let v := u.replaceLine i s.current.lines[i]!
    if t.dirty != s.saved.baseline.dirty t.current ||
        u.dirty != s.saved.baseline.dirty u.current || v.dirty then return false
  return true

/-- File payloads for cuts between identical lines, literal replacements and invalid counts. -/
def boundaryFaults (_ : Unit) : Array String := Id.run do
  let mut bad := #[]
  if !enterAfterPreference "by\nend" true "by\r\n  \nend" ||
      !enterAfterPreference "by\r\nend" false "by\n  \r\nend" then
    bad := bad.push "Enter after preference change"
  if !savedCycles () then bad := bad.push "saved file transitions"
  let invalid : Endings := ⟨.uniform .lf 0, true, false⟩
  let clear : EndChange := ⟨0, 0, .uniform .lf 0, false, false⟩
  if (invalid.run []).isSome then bad := bad.push "missing initial boundary"
  if (invalid.run [clear]).isSome then bad := bad.push "undo to a missing boundary"
  if (invalid.step clear).isSome then bad := bad.push "invalid single cut"
  if !constructors then bad := bad.push "constructors"
  let x := Document.decodeLayout "x\nx\r\nx\r" true
  if !blockCycles () then bad := bad.push "block undo and redo"
  if !cycleEnds x x.lines [x.swapBlocks 0 1 3] "x\r\nx\rx\n" true x.crlf ||
      !cycleEnds x #["x", "x"] [x.eraseBlock 0 1] "x\r\nx\r" true x.crlf ||
      !cycleEnds x #["x", "x"] [x.eraseBlock 2 3] "x\nx\r\n" true x.crlf ||
      !cycleEnds x #[""] [x.eraseBlock 0 3] "" false x.crlf ||
      !cycleEnds x x.lines [x.setFinal false] "x\nx\r\nx" false x.crlf then
    bad := bad.push "repeated line boundaries"
  if !cycleEnds x x.lines [some ⟨0, 0, .uniform .lf 0, true, !x.crlf⟩]
      "x\nx\r\nx\r" true (!x.crlf) then
    bad := bad.push "preference only"
  let cuts := [x.selection 1 2 (.uniform .lf 0), x.selection 0 0 (.uniform .cr 1),
    some ⟨3, 0, .uniform .lf 0, true, !x.crlf⟩]
  if !cycleEnds x #["", "x", "xx"] cuts "\rx\nxx\r" true (!x.crlf) then
    bad := bad.push "compound cuts and preference"
  let s := x.separators
  let file := fun (ends : Option Separators) (lines : Array String) =>
    ends.bind fun separators => { x with separators, lines }.payload.toOption
  if file (some s) x.lines != some "x\nx\r\nx\r" then bad := bad.push "mixed file"
  if file (some s) #["x", "x"] != none || file (some s) #["x", "x", "x", "x"] != none then
    bad := bad.push "inconsistent boundary count"
  if file ({ x with crlf := false }.split 1) #["x", "", "x", "x"] != some "x\n\nx\r\nx\r" then
    bad := bad.push "enter with LF"
  if file (x.join 0) #["xx", "x"] != some "xx\r\nx\r" then bad := bad.push "join"
  if file (x.duplicate 1 2) #["x", "x", "x", "x"] != some "x\nx\r\nx\r\nx\r" then
    bad := bad.push "duplicate"
  let y := { Document.decodeLayout "a\r\nb\nc" true with crlf := true }
  if (x.split 3).isSome || (x.join 2).isSome || (x.replace 1 3 "").isSome ||
      (y.replace 2 1 "x").isSome || (y.duplicate 3 3) != some y.separators ||
      (y.duplicate 1 4).isSome || (y.duplicate 2 1).isSome || (y.split 5).isSome then
    bad := bad.push "invalid cut or empty duplicate"
  let z := (y.duplicate 1 3).bind fun separators =>
    { y with separators, lines := #["a", "b", "c", "b", "c"] }.payload.toOption
  if z != some "a\r\nb\nc\r\nb\nc" then bad := bad.push "duplicate at EOF"
  let r := x.replace 0 2 "x\r\nx\n"
  if file r x.lines != some "x\r\nx\nx\r" then bad := bad.push "same majority"
  if file (r.map (·.splice 0 2 (s.removed 0 2))) x.lines != some "x\nx\r\nx\r" then
    bad := bad.push "inverse"
  if file (x.replace 1 2 "λ\rβ\n") #["x", "λ", "β", "x"] != some "x\nλ\rβ\nx\r" then
    bad := bad.push "literal span"
  if !({ x with lines := #["x\r", "x\r", "x"] }.payload matches .error .embedded) then
    bad := bad.push "literal carriage return"
  let a := Document.decodeLayout "a\rb\nc\r\nd\re\n" true
  let cut := { a with lines := #["a", "", "c", "d", ""] }
  if !(cut.payload matches .error .fusion) ||
      cut.repair.payload.toOption != some "a\r\r\nc\r\nd\r\r\n" then
    bad := bad.push "collision"
  let b : Document.Baseline := ⟨"x\nx\r\nx\r"⟩
  let changed := Document.decodeLayout "x\r\nx\nx\r" true
  if b.dirty x || b.inputAgrees x || !b.dirty changed || !(b.afterWrite none).dirty changed ||
      (b.afterWrite (some "x\r\nx\nx\r")).dirty changed ||
      b.dirty (Document.decodeLayout b.text false) then
    bad := bad.push "baseline"
  for n in List.range 10 do
    for raw in textsOf ['a', '\r', '\n'] n do
      for hideFinal in [true, false] do
        if n ≤ 5 && !cacheAgrees raw hideFinal then return bad.push s!"comparison {repr raw}"
        let a := Document.decodeLayout raw hideFinal
        if a.payload.toOption != some raw then return bad.push s!"round trip {repr raw}"
  return bad

/-- The text the engine gets of buffer `b`, as Lean reads it. -/
def leanOf (b : Buffer) (finalNewline : Bool) : String :=
  (EngineBridge.textOf b finalNewline).crlfToLf

/-- 4a. Every short file text: one implementation, VS Code's buffer, and the mark exactly when
Lean reads another text. The value is the first texts that fail each check. It takes `()`, so the
program computes it in the check that uses it and not when it starts. -/
def decodeFaults (_ : Unit) : Array String := Id.run do
  let mut bad := #[]
  for n in List.range 10 do
    for raw in textsOf ['a', '\r', '\n'] n do
      let x := Document.decode raw
      let text := EngineBridge.textOf x.buf x.finalNewline
      let vscode := (raw.replace "\r\n" "\n").replace "\r" "\n"
      let d := x.doc "/tmp/x.lean" "x.lean"
      let fault :=
        if text != vscode then some "the buffer is not VS Code's"
        else if text != Document.toLf raw then some "the buffer is not toLf"
        else if x.crlf != Document.detectCrlf raw then some "the sequence is not detectCrlf"
        else if x.leanDiffers != (text.crlfToLf != raw.crlfToLf) then
          some "the mark is not exact"
        else if !x.leanDiffers && (text != raw.crlfToLf || x.buf.lines != Document.leanLines raw)
          then some "without the mark, the buffer is not Lean's reading"
        else if d.dirty != x.leanDiffers || d.leanDiffers != x.leanDiffers || d.crlf != d.savedCrlf
          then some "the document"
        else none
      if let some why := fault then
        if bad.size < 5 then bad := bad.push s!"{repr raw}: {why}"
  return bad

/-- 4b. Every small buffer, final newline and sequence: the mark after a save is exact. It takes
`()`, so the program computes it in the check that uses it and not when it starts. -/
def encodeFaults (_ : Unit) : Array String := Id.run do
  let lines := ["", "a", "\r", "a\r", "\ra", "\r\r"]
  let mut bad := #[]
  for n in [1, 2, 3] do
    for ls in (List.range n).foldl (fun acc _ => acc.flatMap fun xs => lines.map (xs.push ·))
        [(#[] : Array String)] do
      for nl in [false, true] do
        for crlf in [false, true] do
          let b := Buffer.ofLines ls
          let written := Document.encode b nl crlf
          let d := ({ path := "/tmp/x.lean", finalNewline := nl, crlf, dirty := true } :
            Document).saved b
          let differs := leanOf b nl != written.crlfToLf
          if d.leanDiffers != differs || d.dirty != differs || d.savedCrlf != crlf ||
              (!crlf && written != EngineBridge.textOf b nl) then
            if bad.size < 5 then bad := bad.push s!"{ls} {nl} {crlf}: {repr written}"
  return bad

/-- The operations of `walkFaults`. -/
inductive Op where
  /-- The character `x` typed. -/
  | char
  /-- A line break typed. -/
  | enter
  /-- Undo. -/
  | undo
  /-- Redo. -/
  | redo
  /-- The sequence LF chosen. -/
  | lf
  /-- The sequence CRLF chosen. -/
  | crlf
  /-- A paste of a text with a `\r`. -/
  | paste
  /-- An edit that puts a `\r` at the end of the first line. -/
  | crEnd
  /-- Save. -/
  | save
deriving Repr, Inhabited

/-- `s` with its file text `disk` after `op`, through the reducer (`crEnd`: an edit that puts a
`\r` at the end of the first line, as a command that edits the buffer can). A save writes what
`Document.encode` gives and records it as the shell does (`Document.saved`, `State.markSaved`). -/
def Op.apply (s : State) (disk : String) : Op → State × String
  | .char => ((keys s [.char 'x']).1, disk)
  | .enter => ((keys s [.enter]).1, disk)
  | .undo => ((cmd s .undo).1, disk)
  | .redo => ((cmd s .redo).1, disk)
  | .lf => ((cmd s (.setEol false)).1, disk)
  | .crlf => ((cmd s (.setEol true)).1, disk)
  | .paste => ((keys s [.paste "q\rz"]).1, disk)
  | .crEnd => ((s.edit fun b => { b with lines := b.lines.modify 0 (· ++ "\r") }).1, disk)
  | .save => (s.markSaved (s.doc.saved s.buf), Document.encode s.buf s.doc.finalNewline s.doc.crlf)

/-- The operations of `walkFaults`, in order. -/
def Op.all : List Op := [.char, .enter, .undo, .redo, .lf, .crlf, .paste, .crEnd, .save]

/-- The faults of each sequence of at most `depth` more operations on `s` with the file text
`disk`, reached by the operations `path` (the last first): after each operation, a tab that is not
dirty holds the text that Lean reads from its file. At most five faults are kept. -/
def walkFrom (raw : String) : Nat → State → String → List Op → Array String → Array String
  | 0, _, _, _, bad => bad
  | depth + 1, s, disk, path, bad =>
    Op.all.foldl (init := bad) fun bad op =>
      let (s', disk') := op.apply s disk
      let bad := if !s'.doc.dirty && leanOf s'.buf s'.doc.finalNewline != disk'.crlfToLf &&
          bad.size < 5 then
        bad.push s!"{repr raw} {repr (op :: path).reverse}: {s'.buf.lines} over {repr disk'}"
      else bad
      walkFrom raw depth s' disk' (op :: path) bad

/-- A terminal state on one tab of `raw` (as a load of that file makes it). -/
def plain (raw : String) : State :=
  let x := Document.decode raw
  State.ofDoc ({ buf := x.buf, doc := x.doc "/tmp/ideil-line-endings/sample.lean" "sample.lean" } :
    EditorDoc).asLoaded.withLang 80 24

/-- 4c. Every sequence of at most five operations on a tab of a CRLF file, of at most four on a
tab of an LF file and of a file with a lone `\r`, and of at most three on a tab of each other file
text (`walkFrom`). It takes `()`, so the program computes it in the check that uses it and not when
it starts. -/
def walkFaults (_ : Unit) : Array String :=
  let deep := walkFrom "a\r\nb\r\n" 5 (plain "a\r\nb\r\n") "a\r\nb\r\n" [] #[]
  let deep := ["a\nb\n", "a\rb\n"].foldl (init := deep) fun bad raw =>
    walkFrom raw 4 (plain raw) raw [] bad
  ["a\r\nb\n", "a\r\r\n", "a\n\r", "a\r", "a", ""].foldl (init := deep) fun bad raw =>
    walkFrom raw 3 (plain raw) raw [] bad

/-- 4. What Lean reads. -/
def leanReading (check : Check) : IO Unit := do
  let bad := decodeFaults ()
  check "lean reading: each file text of at most nine characters over a, CR and LF: one \
      implementation, VS Code's buffer, and the mark exactly when Lean reads another text"
    bad.isEmpty s!"{bad}"
  let bad := encodeFaults ()
  check "lean reading: each small buffer saved with each sequence: the mark is exact"
    bad.isEmpty s!"{bad}"
  let bad := walkFaults ()
  check "lean reading: after each of at most four operations (five on a CRLF file), a tab that \
      is not dirty holds the text Lean reads from its file" bad.isEmpty s!"{bad}"
  -- the five operations on a CRLF file after which only the mark of the saved text keeps the tab
  -- unsaved: a `\r` put at a line end, a save (Lean reads `\r\r\n` as `\r` and a line end), an
  -- undo, then LF and CRLF chosen. The lines are the saved lines and the sequence is that of the
  -- file, but the file holds the `\r`
  let (s5, disk5) := [Op.crEnd, .save, .undo, .lf, .crlf].foldl
    (init := (plain "a\r\nb\r\n", "a\r\nb\r\n")) fun (s, disk) op => op.apply s disk
  check "lean reading: a CRLF file saved with a carriage return at a line end, then Undo, LF and \
      CRLF: the tab still has a change to save"
    (s5.doc.dirty && s5.doc.leanDiffers && s5.doc.crlf && s5.doc.savedCrlf &&
      s5.buf.lines == #["a", "b"] && disk5 == "a\r\r\nb\r\n" &&
      leanOf s5.buf s5.doc.finalNewline != disk5.crlfToLf)
    s!"{s5.doc.dirty} {s5.doc.leanDiffers} {s5.buf.lines} {repr disk5}"
  -- what the buffer holds beyond its file (`EditorDoc.holdsChange`, the rule of the recovery
  -- copies): nothing after a load, a reload or a save that left the tab unsaved for Lean's reading
  -- alone; an edit, until it is undone
  let cr := plain "a\rb\n"
  let typed := (keys cr [.char 'x']).1
  let (saved2, _) := [Op.crEnd, .save].foldl
    (init := (plain "a\r\nb\r\n", "a\r\nb\r\n")) fun (s, disk) op => op.apply s disk
  let reloaded :=
    let x := Document.decode "a\rc\n"
    RunDisk.reloadDoc typed.cur (x.doc "/tmp/ideil-line-endings/sample.lean" "sample.lean") x.buf
  check "lean reading: a tab unsaved for Lean's reading alone holds no change of its own after a \
      load, a save and a reload; an edit is one until it is undone, a chosen sequence is one"
    (cr.doc.dirty && !cr.cur.holdsChange && typed.cur.holdsChange &&
      !(cmd typed .undo).1.cur.holdsChange && (cmd cr (.setEol true)).1.cur.holdsChange &&
      saved2.doc.dirty && !saved2.cur.holdsChange &&
      (cmd saved2 .undo).1.cur.holdsChange &&
      reloaded.doc.dirty && !reloaded.holdsChange && reloaded.buf.lines == #["a", "c"])
    s!"{cr.cur.holdsChange} {typed.cur.holdsChange} {saved2.cur.holdsChange} {reloaded.holdsChange}"
  -- files on disk
  LeanTests.Support.withRtTempDir fun dir => do
    let p := dir / "cr.lean"
    IO.FS.writeFile p "theorem t : 1 = 1 := by\r  rfl\n"
    let t0 ← Ideil.Rt.IO.mtime? p
    let (d, b) ← Document.load p
    check "lean reading: a file with a lone CR loads with a change to save, and keeps its bytes \
        and its time"
      (d.dirty && d.leanDiffers && b.lines == #["theorem t : 1 = 1 := by", "  rfl"] &&
        (← Ideil.Rt.IO.mtime? p) == t0 &&
        (← IO.FS.readFile p) == "theorem t : 1 = 1 := by\r  rfl\n")
      s!"{d.dirty} {b.lines}"
    match ← d.save b with
    | .saved d' =>
      let (d2, b2) ← Document.load p
      check "lean reading: its save writes the line end; the saved and the loaded document have \
          no change to save"
        (!d'.dirty && !d'.leanDiffers && !d2.dirty && !d2.leanDiffers &&
          (← IO.FS.readFile p) == "theorem t : 1 = 1 := by\n  rfl\n" &&
          sameLines b.lines b2.lines)
        s!"{d'.dirty} {d2.dirty}"
    | .changedOnDisk _ => check "lean reading: the save of a file with a lone CR" false "conflict"
    let q := dir / "crline.lean"
    IO.FS.writeFile q "a\r\nb\r\n"
    let (d, b) ← Document.load q
    let b := { b with lines := #["a\r", "b"] }
    match ← d.save b with
    | .saved d' =>
      let s := ((gui "a\r\nb\r\n").modifyDoc (·.withText b)).markSaved d'
      check "lean reading: a CRLF document one of whose lines ends in CR keeps a change to save \
          after its save, and the message says why"
        (d'.dirty && d'.leanDiffers && (← IO.FS.readFile q) == "a\r\r\nb\r\n" &&
          (s.message.splitOn "a line ends in a carriage return").length == 2) s.message
    | .changedOnDisk _ => check "lean reading: the save of a line that ends in CR" false "conflict"
    -- Replace in Files does not write a file that a save changes elsewhere
    let root := dir / "tree"
    IO.FS.createDirAll root
    IO.FS.writeFile (root / "r.lean") "-- one\r-- two one\n"
    IO.FS.writeFile (root / "k.lean") "-- one\r\n-- two\n-- three\r\n"
    let (hits, _) ← Ideil.Project.Search.searchFiles root { text := "one" }
    let (files, n, skipped) ←
      Ideil.Project.Search.replaceOnDiskReport root hits "1" { text := "one" }
    check "lean reading: Replace in Files leaves a file with a lone CR as it is, with the reason, \
        and preserves mixed line ends in the other file"
      (hits.size == 3 && files == 1 && n == 1 &&
        (← IO.FS.readFile (root / "r.lean")) == "-- one\r-- two one\n" &&
        (← IO.FS.readFile (root / "k.lean")) == "-- 1\r\n-- two\n-- three\r\n" &&
        skipped.map (·.why) == #["a carriage return without a line feed"])
      s!"{hits.size} {files} {n} {skipped.map (·.why)}"
  -- the notices
  let raw := "-- note\rtheorem t : 1 = 2 := by decide\n"
  let g := (gui raw).modifyDoc (·.readText raw)
  let two := { g with docs := #[(gui "a\n").cur, g.cur], active := 0 }
  let (shown, _) := cmd two .nextTab
  check "lean reading: a byte-clean tab warns that Lean reads its lone CR differently"
    (!g.doc.dirty && shown.active == 1 &&
      shown.message == State.loneCrMessage "sample.lean" &&
      (shown.message.splitOn "a carriage return without a line feed is shown as a line end, but \
        Lean does not read it as one").length == 2 &&
      (cmd shown .prevTab).1.message != shown.message) shown.message
  -- a read-only tab of such a file: no save of it can rewrite the line ends, and the notice does
  -- not say that one will
  let ro := { two with docs := two.docs.modify 1 fun d => { d with readOnly := true } }
  let (roShown, _) := cmd ro .nextTab
  check "lean reading: a read-only tab whose file has a lone CR says why, and names no save"
    (roShown.readOnly && !roShown.doc.dirty &&
      (roShown.message.splitOn "Lean does not read it as one").length == 2 &&
      (roShown.message.splitOn "read-only").length == 2 &&
      (roShown.message.splitOn "save rewrites").length == 1) roShown.message
  -- the reason stays where the sequence is chosen: the row of the tab's sequence in the pick
  let reasonOf (s : State) : String :=
    ((RunEol.items s).find? (·.label == RunEol.name s.doc.crlf)).elim "" (·.detail)
  let picked := match (RunEol.openPick g).overlay with
    | some (.quickPick q) => (q.filtered[q.sel]?.bind fun (i, _) => q.items[i]?).map (·.label)
    | _ => none
  check "lean reading: the pick of the sequences says why Lean reads a lone CR differently \
      on the row of its sequence, which stays selected"
    (reasonOf (gui "a\n") == "current" &&
      (reasonOf g).startsWith "current" &&
      ((reasonOf g).splitOn "a carriage return without a line feed").length == 2 &&
      ((reasonOf roShown).splitOn "a carriage return without a line feed").length == 2 &&
      picked == some (RunEol.name g.doc.crlf)) s!"{reasonOf g}; {picked}"
  let (e1, _) := keys g [.char 'x']
  let (e2, _) := cmd e1 .undo
  let (e3, _) := cmd (cmd g (.setEol true)).1 (.setEol false)
  check "lean reading: Undo restores lone CR bytes, explicit conversion changes them"
    (sameLines e2.buf.lines g.buf.lines && !e2.doc.dirty && e3.doc.dirty) ""
  let b : Backup :=
    { kind := .file, path := g.doc.path.toString,
      text := "-- note\ntheorem t : 1 = 2 := by decide\n" }
  let fresh := (gui "a\n").restoreFresh
    { backup := b, copy := "", disk := some "-- note\rtheorem t : 1 = 2 := by decide\n",
      diskMtime := some (1, 0) }
  check "lean reading: the disk baseline stays clean despite a lone CR before recovery"
    (!fresh.doc.dirty && fresh.doc.leanDiffers && fresh.buf.lines.size == 2) s!"{fresh.buf.lines}"

/-- 5. A recovery copy restored by the command, and the lines of git. -/
def recoveryAndGit (check : Check) : IO Unit := do
  let g := gui "a\nb\n"
  let p := g.doc.path
  let (r1, _) := g.restoreRecovery p (some "a\r\nc\r\n")
  check "recovery: Restore from Recovery Copy gives the tab the copy's CRLF and its lines"
    (r1.doc.crlf && r1.doc.dirty && r1.buf.lines == #["a", "c"] &&
      Document.encode r1.buf r1.doc.finalNewline r1.doc.crlf == "a\r\nc\r\n") s!"{r1.buf.lines}"
  let (r2, _) := g.restoreRecovery p (some "a\r\nb\r\n")
  check "recovery: a copy with the tab's lines and another sequence changes the sequence"
    (r2.doc.crlf && r2.doc.dirty && sameLines r2.buf.lines g.buf.lines) r2.message
  let (r3, _) := g.restoreRecovery p (some "a\nb\n")
  check "recovery: a copy with the tab's lines and its sequence matches the buffer"
    (!r3.doc.dirty && (r3.message.splitOn "matches the buffer").length == 2) r3.message
  let (r4, _) := (gui "a\r\nb\r\n").restoreRecovery p (some "one line")
  check "recovery: a copy without a line end keeps the tab's sequence"
    (r4.doc.crlf && r4.buf.lines == #["one line"]) s!"{r4.doc.crlf}"
  let ro := g.modifyDoc fun d => { d with readOnly := true }
  let (r5, _) := ro.restoreRecovery p (some "a\r\nc\r\n")
  check "recovery: a read-only tab keeps its sequence and its lines"
    (!r5.doc.crlf && !r5.doc.dirty && sameLines r5.buf.lines g.buf.lines) r5.message
  check "git: the lines of a HEAD text are counted as git and Lean count them"
    (Document.leanLines "a\rb\r\nc\n" == #["a\rb", "c"] &&
      Document.leanLines "a\nb" == #["a", "b"] && Document.leanLines "" == #[""]) ""

/-! ## The final newline -/

/-- The text that a save of `s` writes (`Document.encode`). -/
def written (s : State) : String := Document.encode s.buf s.doc.finalNewline s.doc.crlf

/-- `s` after a start restored the recovery copy `text` into its tab (`State.restoreTab`), and if
it restored it. The copy was written while the file was `disk`, as the tab loaded it: the copy and
the file have one modification time, so there is no notice of a change on disk. -/
def restoreAtStart (s : State) (disk text : String) : State × Bool :=
  let b : Backup := { kind := .file, path := (s.absPath s.doc.path).toString, mtime := s.doc.mtime,
                      text }
  s.restoreTab { backup := b, copy := "", disk := some disk, diskMtime := s.doc.mtime }

/-- The line end of the sequence of `s`. -/
def eolOf (s : State) : String := if s.doc.crlf then "\r\n" else "\n"

/-- `t` without the line end at its end, or with `x` at its end when it has none. -/
def cutEnd (t : String) : String :=
  if t.endsWith "\r\n" then (t.dropEnd 2).toString
  else if t.endsWith "\n" || t.endsWith "\r" then (t.dropEnd 1).toString
  else t ++ "x"

/-- The operations of `copyWalkFaults`: the operations of `walkFaults` that a recovery copy meets,
and recovery copies of the file brought back at a start and by the command. -/
inductive CopyOp where
  /-- An operation of `walkFaults`. -/
  | op (o : Op)
  /-- A start that restores a copy of the file with `x` and a line end typed at its end, as a
  hot exit keeps an edit at the end of the file. -/
  | startEdit
  /-- A start that restores a copy of the file with a line end more at its end, as a hot exit keeps
  a line break typed at the end of a file that has no final newline. -/
  | startBreak
  /-- A start that restores a copy of the file without the line end at its end, as a copy written
  before the file got its final newline (or with `x` at its end when the file has no line end
  there). -/
  | startCut
  /-- Restore from Recovery Copy, with a copy of the file with a line end more at its end. -/
  | commandBreak
  /-- Restore from Recovery Copy, with a copy of the file without the line end at its end. -/
  | commandCut
deriving Repr, Inhabited

/-- `s` with its file text `disk` after `op`, through the reducer. -/
def CopyOp.apply (s : State) (disk : String) : CopyOp → State × String
  | .op o => o.apply s disk
  | .startEdit => ((restoreAtStart s disk (disk ++ "x" ++ eolOf s)).1, disk)
  | .startBreak => ((restoreAtStart s disk (disk ++ eolOf s)).1, disk)
  | .startCut => ((restoreAtStart s disk (cutEnd disk)).1, disk)
  | .commandBreak => ((s.restoreRecovery s.doc.path (some (disk ++ eolOf s))).1, disk)
  | .commandCut => ((s.restoreRecovery s.doc.path (some (cutEnd disk))).1, disk)

/-- The operations of `copyWalkFaults`, in order. -/
def CopyOp.all : List CopyOp :=
  [.op .char, .op .enter, .op .undo, .op .redo, .op .lf, .op .save, .startEdit, .startBreak,
    .startCut, .commandBreak, .commandCut]

/-- The faults of each sequence of at most `depth` more operations of `CopyOp.all` on `s` with the
file text `disk`, reached by the operations `path` (the last first). After each operation, a tab
that is not dirty holds the text that Lean reads from its file, and a save of it writes the text
that was loaded or saved (`Document.encode` of the file as a load decodes it: the file's bytes, with
each line end in the one sequence of the document). At most five faults are kept. -/
def copyWalkFrom (raw : String) : Nat → State → String → List CopyOp → Array String →
    Array String
  | 0, _, _, _, bad => bad
  | depth + 1, s, disk, path, bad =>
    CopyOp.all.foldl (init := bad) fun bad op =>
      let (s', disk') := op.apply s disk
      let x := Document.decode disk'
      let fault := !s'.doc.dirty && (leanOf s'.buf s'.doc.finalNewline != disk'.crlfToLf ||
        written s' != Document.encode x.buf x.finalNewline x.crlf)
      let bad := if fault && bad.size < 5 then
        bad.push s!"{repr raw} {repr (op :: path).reverse}: {s'.buf.lines} \
          {s'.doc.finalNewline} over {repr disk'}"
      else bad
      copyWalkFrom raw depth s' disk' (op :: path) bad

/-- 6a. Every sequence of at most four operations of `CopyOp.all` on a tab of each of seven file
texts (with and without a final newline, empty, CRLF, a trailing empty line). It takes `()`, so the
program computes it in the check that uses it and not when it starts. -/
def copyWalkFaults (_ : Unit) : Array String :=
  ["abc", "abc\n", "", "a\r\nb", "a\r\nb\r\n", "a\n\n", "\n"].foldl (init := #[]) fun bad raw =>
    copyWalkFrom raw 4 (plain raw) raw [] bad

/-- 6. The final newline through a recovery copy: the start's restore and Restore from Recovery
Copy, both directions of the change, Undo, Redo and Save, with recovery on and off. -/
def finalNewline (check : Check) : IO Unit := do
  let bad := copyWalkFaults ()
  check "final newline: after each of at most four operations among edits, Undo, Redo, Save and \
      recovery copies, a tab that is not dirty holds the text Lean reads from its file, and its \
      save writes the text that was loaded or saved" bad.isEmpty s!"{bad}"
  -- a line break typed at the end of a file without a final newline, kept by hot exit: the start
  -- restores it as an empty last line, which Undo removes and Redo brings back
  let (r, ok) := restoreAtStart (plain "abc") "abc" "abc\n"
  check "final newline: a copy that differs from its file only by a line end at its end is \
      restored: dirty, the copy's text, the line end an empty last line"
    (ok && r.doc.dirty && written r == "abc\n" && r.buf.lines == #["abc", ""])
    s!"{ok} {r.doc.dirty} {repr (written r)} {r.buf.lines}"
  let (u, _) := cmd r .undo
  let (rd, _) := cmd u .redo
  check "final newline: Undo gives the file back (clean, a save writes its bytes, the engine gets \
      them); Redo gives the copy back (dirty)"
    (!u.doc.dirty && written u == "abc" && EngineBridge.textOf u.buf u.doc.finalNewline == "abc" &&
      rd.doc.dirty && written rd == "abc\n")
    s!"{u.doc.dirty} {repr (written u)} {rd.doc.dirty} {repr (written rd)}"
  let (e, ok) := restoreAtStart (plain "") "" "\n"
  check "final newline: an empty file and a copy of one line end: restored, Undo gives the empty \
      file back"
    (ok && e.doc.dirty && written e == "\n" && !(cmd e .undo).1.doc.dirty &&
      written (cmd e .undo).1 == "") s!"{ok} {repr (written e)}"
  -- the sequence of a false double tick: an edit and a line break at the end of a file without a
  -- final newline, kept by hot exit; after Undo the tab is clean only on the file's own text,
  -- which is what the engine gets
  let src := "import Lean\nopen Lean\nrun_cmd do\n" ++
    "  unless (← getFileMap).source.endsWith \"\\n\" do\n" ++
    "    throwError \"missing final newline\"\ntheorem t : True := trivial"
  let (r, ok) := restoreAtStart (plain src) src (src ++ "X\n")
  let (u, _) := cmd r .undo
  check "final newline: an edit and a line end at the end of a file without a final newline, \
      restored and undone: the engine gets the file's text, without a final newline"
    (ok && r.doc.dirty && (u.doc.dirty || EngineBridge.textOf u.buf u.doc.finalNewline == src))
    s!"{ok} {u.doc.dirty} {repr (EngineBridge.textOf u.buf u.doc.finalNewline)}"
  check "final newline: and that tab is clean, as the file it holds"
    (!u.doc.dirty && written u == src) s!"{u.doc.dirty} {repr (written u)}"
  let crlfTab := plain "a\r\nb"
  let (k, ok) := restoreAtStart crlfTab "a\r\nb" "a\r\nb\r\n"
  let (ku, _) := cmd k .undo
  check "final newline: a CRLF file without a final newline and a copy with one: restored with \
      CRLF; Undo gives the file's bytes back"
    (ok && k.doc.crlf && written k == "a\r\nb\r\n" && !ku.doc.dirty && written ku == "a\r\nb")
    s!"{ok} {repr (written k)} {repr (written ku)}"
  -- the other direction: a copy without the final newline that the file has now (the file got
  -- it after the copy was written)
  let full := plain "abc\n"
  let (c, ok) := restoreAtStart full "abc\n" "abc"
  check "final newline: a copy without the file's final newline is restored: dirty, the copy's \
      text, and a new version of the text (nothing said of the file's text is said of it)"
    (ok && c.doc.dirty && written c == "abc" && c.cur.editGen != full.cur.editGen)
    s!"{ok} {c.doc.dirty} {repr (written c)}"
  let (cu, _) := cmd c .undo
  check "final newline: Undo restores the hidden newline and clears the modification mark"
    (!cu.doc.dirty && written cu == "abc\n") cu.message
  let (cs, disk) := Op.save.apply c "abc\n"
  let (ce, _) := keys cs [.char 'y']
  let (ceu, _) := cmd ce .undo
  check "final newline: its save writes the copy's text, and the tab is clean; an edit and Undo \
      after the save bring the tab back to the text written, clean"
    (!cs.doc.dirty && disk == "abc" && ce.doc.dirty && !ceu.doc.dirty && written ceu == "abc")
    s!"{cs.doc.dirty} {repr disk} {ce.doc.dirty} {ceu.doc.dirty} {repr (written ceu)}"
  -- a file that Lean reads differently (a lone carriage return) is unsaved from its load; a copy
  -- that differs from it only by the final newline is still a change it holds, so the start
  -- restores it and a hot exit keeps a copy of it
  let (lc, ok) := restoreAtStart (plain "a\rb\n") "a\rb\n" "a\nb"
  check "final newline: a file with a lone carriage return and a copy without its final newline: \
      restored, and the tab holds the change (a quit keeps a copy of it)"
    (ok && lc.doc.dirty && written lc == "a\nb" && lc.cur.holdsChange)
    s!"{ok} {lc.doc.dirty} {repr (written lc)} {lc.cur.holdsChange}"
  let (cx, ok) := restoreAtStart full "abc\n" "abcX"
  let (cxu, _) := cmd cx .undo
  check "final newline: a copy with an edit and without the final newline: Undo restores the lines \
      and the final newline in one step"
    (ok && !cxu.doc.dirty && cxu.buf.lines == #["abc"] && written cxu == "abc\n")
    s!"{ok} {cxu.doc.dirty} {cxu.buf.lines}"
  -- Restore from Recovery Copy
  let p := (plain "a\nb").doc.path
  let (m1, _) := (plain "a\nb").restoreRecovery p (some "a\nb\n")
  check "final newline: Restore from Recovery Copy of a copy with one line end more than the file \
      restores it (it does not match the buffer), and Undo gives the file back"
    (m1.doc.dirty && written m1 == "a\nb\n" && !(cmd m1 .undo).1.doc.dirty &&
      written (cmd m1 .undo).1 == "a\nb") m1.message
  let (m2, cs2) := (plain "a\nb\n").restoreRecovery p (some "a\nb")
  check "final newline: Restore from Recovery Copy of a copy without the file's final newline: \
      dirty, the copy's text, a new version of the text, and the engine is told"
    (m2.doc.dirty && written m2 == "a\nb" && m2.cur.editGen != (plain "a\nb\n").cur.editGen &&
      cs2.any (· matches .docChanged)) m2.message
  -- recovery off: the line break typed at the end, Undo, Redo, Save, Undo
  let t := plain "abc"
  let t := t.setBuf (t.buf.setCursor ⟨0, 3⟩)
  let (t1, _) := keys t [.enter]
  let (t2, _) := cmd t1 .undo
  let (t3, _) := cmd t2 .redo
  let (t4, d4) := Op.save.apply t3 "abc"
  let (t5, _) := cmd t4 .undo
  check "final newline: without a copy, a line break typed at the end of a file without a final \
      newline: dirty; Undo clean on the file's bytes; Redo dirty; Save writes it and is clean; \
      Undo after the save is dirty"
    (t1.doc.dirty && written t1 == "abc\n" && !t2.doc.dirty && written t2 == "abc" &&
      t3.doc.dirty && d4 == "abc\n" && !t4.doc.dirty && t5.doc.dirty && written t5 == "abc")
    s!"{t1.doc.dirty} {t2.doc.dirty} {t3.doc.dirty} {repr d4} {t4.doc.dirty} {t5.doc.dirty}"

/-- The checks of this module. -/
def run (check : Check) : IO Unit := do
  check "a rename keeps the byte comparison and invalidates pending writes and check permission"
    (← LeanTests.PhysicalCopies.rename) ""
  check "recovery copy preserves mixed bytes and editor EOF view"
    (← LeanTests.PhysicalCopies.roundTrip) ""
  check "recovery headers accept absent flags and reject malformed views"
    (LeanTests.PhysicalCopies.header ()) ""
  check "tab publication preserves intervening edits and rejects stale replies"
    (LeanTests.SavedTab.publication ()) "saved text or publication state differs"
  let published ← LeanTests.ExactPublication.run
  check "shell saves and project replacement preserve exact bytes" published.isEmpty
    (reprStr published)
  let exactFaults ← LeanTests.ExactDocument.run
  check "checked saves preserve exact bytes and reject stale writes"
    exactFaults.isEmpty (reprStr exactFaults)
  let faults := boundaryFaults ()
  check "line ends survive exact cuts and both final newline layouts"
    faults.isEmpty (reprStr faults)
  files check
  statusItem check
  edits check
  leanReading check
  recoveryAndGit check
  finalNewline check

end LineEndings
