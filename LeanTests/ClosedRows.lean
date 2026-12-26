/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanTests.CodeFolding
import LeanTests.ScrollbarPoints
import LeanTests.ReplaceInFilesDialog
import LeanTests.SharedSettingsFolder

/-!
# Code that a closed row hides: selections, edits from elsewhere, and what the header says

A tab shown as rows hides the code of its closed rows. These tests act as a user does, and look at
what the user can see:

* **selections**: a selection has each closed row whole or not at all, and the header of each row
  that it has a part of is marked before a key changes the text;
* **edits with their own places**: Replace All, Replace in Files, a restored copy, a reverted hunk,
  a code action and a rename change the text while the caret stands for a closed row. When the text
  did not change, no message says that it did, and no recovery copy is removed;
* **signs**: what the header of a closed row, and the head line of a closed fold, say of the code
  that is hidden;
* **bar**: a press on the scroll bar beside the rows of a CAD document scrolls them, and opens,
  moves and selects none.
-/

namespace LeanTests.ClosedRows

open Ideil.Core Ideil.Term Ideil.UI IdeilGui
open LeanTests.Support LeanTests.CodeFolding

/-- Three definitions, each with a doc comment, and a command. -/
def lines : Array String := #["import CadView", "", "open LeanKernel", "",
  "/-- The base plate. -/", "@[simp]", "def one : Nat :=", "  block 1", "",
  "/-- The hole. -/", "def two : Nat :=", "  block 2", "",
  "/-- The lid. -/", "def three : Nat :=", "  block 3", "", "#cad three", ""]

/-- The text of `lines`. -/
def src : String := "\n".intercalate lines.toList

/-- `lines` with the lines `[a, b]` replaced by `new`. -/
def without (a b : Nat) (new : String := "") : Array String :=
  lines.extract 0 a ++ #[new] ++ lines.extract (b + 1) lines.size

/-- The tab of `src` as rows, all closed, with the row `two` selected by two clicks. -/
def scene (check : Check) : IO State := do
  let s := PixelHitPath.run1 (PixelHitPath.scene 1200 900 #["/w/a.lean"] (text := src)) .toggleRows
  let some a := click? s "row:two" | check "closed rows: a header to click" false ""; return s
  let some c := click? a "row:two" | check "closed rows: a header to click again" false ""; return s
  check "closed rows: the scene has `two` closed and selected"
    (c.caretHidden && c.selectedRow? == some 2 && c.cur.fold.rows.all (!·.isOpen)) ""
  return c

/-- The keys of the rows whose header is marked as a part of the selection. -/
def marked (s : State) : Array String :=
  ((s.rowsShown 200).filter (·.inSelection)).map (·.row.key)

/-- The fills of the cards of a selection that the painter makes. -/
def fills (s : State) : Nat := Id.run do
  let mut n := 0
  for op in PxRows.ops s do
    let mut op := op
    for _ in [0:4] do
      if let .shift _ _ o := op then op := o
    if let .rect _ _ _ _ _ _ a := op then if a == 96 then n := n + 1
  return n

/-- A key with Shift. -/
def sh (k : Key) : Event := .key k { shift := true }

/-- A closed row that the selection has in part, or that it has without a mark on its header. -/
def unseen? (s : State) : Option String := Id.run do
  let some (x, y) := s.selection? | return none
  let f := s.cur.fold
  let shown := s.rowsShown (f.map.total s.buf.lineCount + 1)
  for h : i in [0:f.rows.size] do
    let r := f.rows[i]
    let stop : Pos := ⟨r.last, (s.buf.getLine r.last).length⟩
    if !s.asRows || r.isOpen || y ≤ ⟨r.first, 0⟩ || stop ≤ x then continue
    if (⟨r.first, 0⟩ : Pos) < x || y < stop then
      return some s!"{r.key} is selected in part: {repr x} to {repr y}"
    if shown.any fun v => v.idx == i && !v.inSelection then return some s!"{r.key} has no mark"
  return none

/-- Selections over closed rows: what is marked before the key, and what the key then changes. -/
def selections (check : Check) (c : State) : IO Unit := do
  let del : Event := .key .delete {}
  let x : Event := .key (.char 'x') {}
  let table : List (String × List Event × Event × Array String × Array String) := [
    ("Shift-Left, Delete", [sh .left], del, #["two"], without 9 12),
    ("Shift-Right, Backspace", [sh .right], .key .backspace {}, #["two"], without 9 12),
    ("Shift-Down, Shift-Up, Delete", [sh .down, sh .up], del, #["two"], without 9 12),
    ("Shift-Up, Delete", [sh .up], del, #["one", "two"], without 4 12),
    ("Shift-Down, a letter", [sh .down], x, #["two", "three"], lines),
    ("Shift-Down, Shift-Left, Delete", [sh .down, sh .left], del, #["two"], without 9 12),
    ("Shift-Up, Shift-Right, Delete", [sh .up, sh .right], del, #["two"], without 9 12),
    ("Shift-Up twice, Shift-Down, Delete", [sh .up, sh .up, sh .down], del, #["one", "two"],
      without 4 12),
    ("Select All, a letter", [.app (.command .selectAll)], x, #[], lines),
    ("Shift-Down, a paste", [sh .down], .key (.paste "y") {}, #["two", "three"], lines),
    ("Shift-Down, Cut", [sh .down], .app (.command .cut), #["two", "three"], lines),
    ("into the code, Select All, a letter", [.key .enter {}, .app (.command .selectAll)], x,
      #["import, open", "one", "two", "three", "#cad three"], #["x"]),
    ("into the code, Select All, Cut", [.key .enter {}, .app (.command .selectAll)],
      .app (.command .cut), #["import, open", "one", "two", "three", "#cad three"], #[""])]
  for (name, before, key, marks, after) in table do
    let s := (evs c before).1
    check s!"closed rows: {name}: each row of the selection is marked" (marked s == marks)
      s!"{marked s}"
    check s!"closed rows: {name}: a card is filled for each marked row"
      (fills (PixelHitPath.settle s) == marks.size) s!"{fills (PixelHitPath.settle s)}"
    let t := (evs s [key]).1
    check s!"closed rows: {name}: whole rows change, and only the marked ones"
      (s.buf.lines == lines && t.buf.lines == after && (broken? t).isNone) s!"{t.buf.lines}"
    check s!"closed rows: {name}: one undo brings the text back"
      ((cmd t .undo).1.buf.lines == lines) ""
  check "closed rows: the caret's row alone is not marked as selected text"
    ((marked c).isEmpty && fills c == 0 && (c.rowsShown 60).any fun v => v.selected) ""
  let d := (evs c [sh .left, del]).1
  check "closed rows: after a row is deleted no other row opens"
    (d.cur.fold.rows.all (!·.isOpen) && d.caretHidden) ""
  let o := (cmd (evs (c.selectRow 4) [sh .right]).1 .outdentLines).1
  check "closed rows: a command over a selected row that changes nothing opens nothing"
    (o.buf.lines == lines && o.caretHidden && (broken? o).isNone && marked o == #["#cad three"])
    s!"{broken? o} {marked o} {o.buf.lines}"
  -- an edit from elsewhere in a tab with folds: a fold does not hide the caret then
  let g := (PixelHitPath.scene 1200 900 #["/w/a.lean"] (text := src)).setFolds #[(10, 11)]
  let g := (cmd g .selectAll).1
  let g := (g.editRanges #[{ start := ⟨2, 0⟩, stop := ⟨2, 0⟩, newText := "x" }]
    (some ⟨11, 3⟩)).1
  check "folds: an edit that puts the caret into a closed fold opens the fold"
    (!g.caretHidden && (broken? g).isNone) s!"{broken? g}"
  -- copy takes whole rows too
  let (_, cs) := cmd (evs c [sh .left]).1 .copy
  check "closed rows: Copy takes the whole row"
    (cs.any fun | .setClipboard t => t == "/-- The hole. -/\ndef two : Nat :=\n  block 2\n"
                | _ => false) ""
  -- the pointer: Shift-click on a header, and a drag over a closed card between two open ones
  let some (_, r) := (PxTargets.targets c).find? (·.1 == "row:one")
    | check "closed rows: the header of `one`" false ""
  let m := PaneScroll.at_ c .press (r.x + r.w / 2) (r.y + r.h / 2)
  let p := (evs c [.mouse { m with mods := { shift := true } }]).1
  check "closed rows: Shift-click on a header takes the rows up to it"
    (marked p == #["one", "two"] && p.cur.fold.rows.all (!·.isOpen)) s!"{marked p}"
  let o := PixelHitPath.settle ((c.openRow 1).openRow 3)
  let l := layout o
  let v := o.viewRows l.text.h
  let at_ (kind : MouseKind) (line : Nat) : Event :=
    .mouse { kind, button := .left, col := l.text.x + 4, row := l.text.y + (v.rowOf? line).getD 0 }
  let g := (evs o [at_ .press 7, at_ .drag 15]).1
  check "closed rows: a drag from `one` to `three` marks the closed `two` between them"
    (marked g == #["one", "two", "three"] && (unseen? g).isNone) s!"{marked g} {unseen? g}"
  let e := (evs g [at_ .release 15, del]).1
  check "closed rows: … and Delete takes it with the rest"
    (e.buf.lineCount == lines.size - 8 && !e.buf.lines.contains "def two : Nat :=")
    s!"{e.buf.lines}"
  -- rows out of sight are counted in words, which go away with the selection
  let long := PixelHitPath.run1 (PixelHitPath.scene 1200 500 #["/w/a.lean"]
    (text := "\n".intercalate (modelFile 60).toList)) .toggleRows
  let all := (cmd (long.enterRow 3) .selectAll).1
  check "closed rows: Select All says that rows out of sight are selected"
    (all.message.startsWith s!"{long.cur.fold.rows.size - 1} closed rows are selected" &&
      (all.message.splitOn "not on screen").length == 2) all.message
  check "closed rows: … and the words go away with the selection"
    ((keys all [.esc]).1.hiddenSelectionText.isEmpty && (keys all [.esc]).1.message.isEmpty)
    (keys all [.esc]).1.message
  check "closed rows: a selection on screen needs no words" ((evs c [sh .left]).1.message.isEmpty)
    (evs c [sh .left]).1.message
  -- in the terminal the header has the background of the selection
  let t := State.ofDoc { buf := Buffer.ofLines lines, doc := { path := "/w/a.lean" } } 100 30
  let t := (evs ((cmd t .toggleRows).1.selectRow 2) [sh .down]).1
  let l := layout t
  let scr := frame t
  let v := t.viewRows l.text.h
  let bg (line : Nat) : Color :=
    (scr.get (l.text.y + (v.rowOf? line <|> v.rows.findIdx? (·.1 == line)).getD 0)
      (l.text.x + 20)).style.bg
  check "closed rows: the terminal marks each row of the selection"
    (bg 9 == t.theme.selection.bg && bg 13 == t.theme.selection.bg &&
      bg 4 != t.theme.selection.bg) ""

/-- Edits that have their own places, with the caret at the closed row `two`. -/
def placedEdits (check : Check) (c : State) : IO Unit := do
  let stays (name : String) (s : State) : IO Unit :=
    check s!"closed rows: {name}: the caret stays at its row, and no row opens"
      (s.caretHidden && s.cur.fold.rows.all (!·.isOpen) && (broken? s).isNone)
      s!"{repr s.buf.cur} {repr s.selectedRow?} {broken? s}"
  let balls := lines.map (·.replace "block" "ball")
  let find (s : State) : State :=
    let s := (cmd s .findReplace).1
    match s.find? with
    | some f => (s.setFind { f with query := "block", replacement := "ball" }).findRefresh
    | none => s
  let g := (find c).selectRow 2
  let r := (cmd g .replaceAll).1
  check "closed rows: Replace All replaces in closed code, as its message says"
    (r.buf.lines == balls && r.message.startsWith "Replaced 3 occurrences") s!"{r.message}"
  stays "Replace All" r
  let ro := g.modifyDoc fun d => { d with readOnly := true }
  let r := (cmd ro .replaceAll).1
  check "closed rows: Replace All in a read-only tab claims nothing"
    (r.buf.lines == lines && (r.message.splitOn "Replaced").length == 1) r.message
  -- Replace in Files, the whole way, with this file open and another on the disk
  withRtTempDir fun root => do
    let (a, b) := (root / "a.lean", root / "b.lean")
    IO.FS.writeFile a src
    IO.FS.writeFile b "def b := block\n"
    let (doc, buf) ← Document.load a
    let st : State := { docs := #[(({ buf, doc } : EditorDoc)).withLang], cols := 160, rows := 40,
                        tree := FileTree.ofRoot root.toString "/" }
    let shell ← shellDrive { st := (cmd st .toggleRows).1.selectRow 2 }
      #[.app (.command .findInFiles)]
    let shell ← shellDrive shell (ReplaceInFilesDialog.typing "block" ++ #[.key .enter {}])
    let shell ← ReplaceInFilesDialog.openConfirm shell false "ball"
    let shell ← shellDrive shell #[.key .enter {}]
    check "closed rows: Replace in Files changes the open file and the one on the disk"
      (shell.st.message == "Replaced 4 matches in 2 files" &&
        shell.st.buf.lines.filter (·.contains "block") == #[] &&
        (← IO.FS.readFile b) == "def b := ball\n") s!"{shell.st.message} {shell.st.buf.lines}"
    stays "Replace in Files" shell.st
  -- a tab whose text does not take the edit is named, and not counted
  let hit : SearchHit := { (default : SearchHit) with path := "/w/a.lean" }
  let (_, _, n, f, failed) := ro.replaceInBufs #[(0, #[hit])] "ball"
  check "closed rows: Replace in Files counts no file whose text did not change"
    (n == 0 && f == 0 && failed.map (·.path.toString) == #["/w/a.lean"]) s!"{n} {f} {repr failed}"
  -- the recovery copy
  let copy := "-- the only copy of my work\ndef mine := 1\n"
  let r := (c.restoreRecovery "/w/a.lean" (some copy)).1
  check "closed rows: Restore from Recovery Copy brings the text of the copy"
    (r.buf.lines.toList.take 2 == ["-- the only copy of my work", "def mine := 1"] &&
      r.message.startsWith "Restored a.lean" && (broken? r).isNone) s!"{r.buf.lines} {r.message}"
  check "closed rows: … and one undo takes it back" ((cmd r .undo).1.buf.lines == lines) ""
  let item : RestoreItem :=
    { backup := { kind := .file, path := "/w/a.lean", root := "/w", time := 1, text := copy }
      copy := "/r/1", disk := some src }
  let r := c.applyBackups #[item] #[]
  check "closed rows: the copies of a start are restored into a tab shown as rows"
    (r.buf.lines.contains "def mine := 1" && r.restoredCopies == #["/r/1"])
    s!"{r.buf.lines} {r.restoredCopies}"
  let (r, ok) := (c.modifyDoc fun d => { d with readOnly := true }).restoreTab item
  check "closed rows: a copy whose text the tab does not take is not counted as restored"
    (!ok && r.buf.lines == lines && r.cur.restored.isNone) r.message
  -- a hunk of `two` reverted
  let hunk : Hunk := { newStart := 12, newCount := 1, oldCount := 1 }
  let h := { c.modifyDoc fun d => { d with gitHunks := some #[hunk] } with
              revertHunk? := some ("/w/a.lean", 11) }
  let head := "\n".intercalate (lines.set! 11 "  block 9").toList
  let r := (evs h [.app (.gitShown "/w/a.lean" (some head))]).1
  check "closed rows: Revert hunk changes closed code"
    (r.buf.lines == lines.set! 11 "  block 9" && r.message.startsWith "Hunk reverted")
    s!"{r.buf.lines} {r.message}"
  let r := (evs (h.modifyDoc fun d => { d with readOnly := true })
    [.app (.gitShown "/w/a.lean" (some head))]).1
  check "closed rows: Revert hunk that changed nothing says so"
    (r.buf.lines == lines && r.message.startsWith "Hunk not reverted") r.message
  -- a rename and a code action
  let es : Array UITextEdit := #[{ start := ⟨14, 4⟩, stop := ⟨14, 9⟩, newText := "lid" },
    { start := ⟨17, 5⟩, stop := ⟨17, 10⟩, newText := "lid" }]
  let named := (lines.set! 14 "def lid : Nat :=").set! 17 "#cad lid"
  for readOnly in [false, true] do
    let c := c.modifyDoc fun d => { d with readOnly }
    let id : Nat := 7
    let req : NavRequest := { id, kind := .rename "lid", pos := c.buf.cur, path := "/w/a.lean" }
    let q := { c with navReq? := some req }
    let r := (evs (q.applyEngineUpdate { renameEdits := some (id, some es) }) [.tick 2000]).1
    check s!"closed rows: a rename in closed code, read-only {readOnly}"
      (if readOnly then r.buf.lines == lines && r.message.startsWith "Not renamed"
        else r.buf.lines == named && r.message.startsWith "Renamed 2 occurrences")
      s!"{r.buf.lines} {r.message}"
    let ca : UICodeAction := { (default : UICodeAction) with title := "lid", edits := es }
    let q := c.modifyDoc fun d => { d with codeActions := some (c.buf.cur.line, d.editGen, #[ca]) }
    let r := (q.applyCodeAction 0).1
    check s!"closed rows: a code action in closed code, read-only {readOnly}"
      (if readOnly then r.buf.lines == lines && r.message.startsWith "Not applied"
        else r.buf.lines == named && r.message == "Applied: lid") s!"{r.buf.lines} {r.message}"
  -- the commands of the caret still change nothing
  for (name, e) in [("a letter", Event.key (.char 'x') {}), ("Enter", .key .enter {}),
      ("Backspace", .key .backspace {}), ("Delete", .key .delete {}), ("Tab", .key .tab {}),
      ("a paste", .key (.paste "a\nb") {}), ("Duplicate Line", .app (.command .duplicateLine)),
      ("Move Line Down", .app (.command .moveLineDown)),
      ("Toggle Line Comment", .app (.command .toggleComment)),
      ("Delete Word Left", .app (.command .deleteWordLeft)),
      ("an input method's replacement", .replace 1)] do
    let r := (evs c [e]).1
    check s!"closed rows: {name} at a closed row changes nothing" (r.buf.lines == lines) ""

/-- A tab on the new file `file` with the text `src`, shown as rows, with the third row selected. -/
def onFile (file : System.FilePath) : IO Shell := do
  IO.FS.writeFile file src
  let (doc, buf) ← Document.load file
  let st : State := { docs := #[(({ buf, doc } : EditorDoc)).withLang], cols := 160, rows := 40 }
  return { st := (cmd st .toggleRows).1.selectRow 2 }

/-- Restore from Recovery Copy, with and without an edit that comes before the answer, for a copy of
the same file and for a copy of a text that was read elsewhere. No text is lost: the edit is in the
tab or one Undo away, and the text of the copy is in the tab, in the file, or still in the copy. A
copy that is only named when its file is opened stays at a save. -/
def recoveryCopies (check : Check) : IO Unit := withTempDir fun tmp => do
  let saved ← Ideil.Project.Recovery.dirOverride.get
  let mine := "def mine := 1"
  let has (sh : Shell) (t : String) : Bool := sh.st.buf.lines.any fun l => (l.splitOn t).length > 1
  try
    let root ← Ideil.Project.ConfigDir.canonical tmp.toString
    for (late, elsewhere) in [(false, false), (true, false), (false, true), (true, true)] do
      let how := s!"(late edit {late}, read elsewhere {elsewhere})"
      let rdir := tmp / s!"recover{late}{elsewhere}"
      Ideil.Project.Recovery.dirOverride.set (some rdir)
      SharedSettingsFolder.startOn SharedSettingsFolder.hostA
      let file := tmp / s!"r{late}{elsewhere}.lean"
      let sh ← onFile file
      let canon ← Ideil.Project.Recovery.canonicalOf file
      let copy ← SharedSettingsFolder.plant (rdir / "old") canon root (mine ++ "\n") 9
      if elsewhere then
        let b : Backup := { kind := .file, path := canon, root, time := 9, text := mine ++ "\n",
                            place := some (tmp / "other.lean").toString }
        IO.FS.writeFile copy b.encode
      let sh ← runJob {} sh (.readRecovery file)
      -- an edit that comes before the answer
      let sh ← if late then
          applyEvents {} {} sh #[.key .enter {}, .key (.char 'Q') {}]
        else pure sh
      check s!"closed rows: the late edit is in the tab {how}" (has sh "Q" == late) ""
      let sh ← shellDrive sh #[]
      let took := has sh mine
      check s!"closed rows: the copy is taken unless Undo could not bring the late edit back {how}"
        (took == !(late && elsewhere)) sh.st.message
      let back ← shellDrive sh #[.key (.ctrl 'z') {}]
      check s!"closed rows: the late edit is in the tab or one Undo away {how}"
        (!late || has sh "Q" || has back "Q") s!"{sh.st.buf.lines} {back.st.buf.lines}"
      let sh ← if took && late then shellDrive back #[.key (.ctrl 'y') {}] else pure sh
      let sh ← shellDrive sh #[.key (.ctrl 's') {}]
      let inFile := ((← IO.FS.readFile file).splitOn mine).length > 1
      check s!"closed rows: a save removes the copy only when its text is in the file {how}"
        (inFile == took && (← copy.pathExists) == !took) sh.st.message
      let after ← shellDrive sh #[.key (.ctrl 'z') {}]
      check s!"closed rows: after the save the late edit is still there {how}"
        (!late || has sh "Q" || has after "Q") s!"{after.st.buf.lines}"
    -- a copy that the message of the opened file names, and that nobody loads
    let rdir := tmp / "recoverNamed"
    Ideil.Project.Recovery.dirOverride.set (some rdir)
    SharedSettingsFolder.startOn SharedSettingsFolder.hostA
    let file := tmp / "named.lean"
    let sh ← onFile file
    let canon ← Ideil.Project.Recovery.canonicalOf file
    let copy ← SharedSettingsFolder.plant (rdir / "old") canon root (mine ++ "\n") 9
    let said ← openMessage sh.st.doc ""
    let typed := #[Event.key .enter {}, .key (.char 'Q') {}, .key (.ctrl 's') {}]
    let sh ← shellDrive sh typed
    check "closed rows: a save keeps a copy that a message named and nobody loaded"
      ((said.splitOn "Recovery copy from a crash").length > 1 && has sh "Q" && !sh.st.doc.dirty &&
        (← copy.pathExists)) s!"{said} | {sh.st.message}"
    let sh ← shellDrive (← runJob {} sh (.readRecovery file)) #[]
    let sh ← shellDrive sh #[.key (.ctrl 's') {}]
    check "closed rows: … and removes it once the tab took it"
      (has sh mine && !(← copy.pathExists)) sh.st.message
    let copy ← SharedSettingsFolder.plant (rdir / "old") canon root (mine ++ "Q\n") 9
    discard <| openMessage sh.st.doc ""
    let sh ← shellDrive (← onFile file) #[]
    let text := mine ++ "Q\n"
    let sh := { sh with st := (cmd sh.st .toggleRows).1 }
    let sh := { sh with st := (sh.st.restoreRecovery file (some text)).1 }
    let sh ← shellDrive sh #[.key (.ctrl 's') {}]
    check "closed rows: … or once the file has the text of the copy"
      ((← IO.FS.readFile file) == text && !(← copy.pathExists)) sh.st.message
  finally
    Ideil.Project.Recovery.dirOverride.set saved

/-- What a header and a head line say of hidden code. -/
def signs (check : Check) (c : State) : IO Unit := do
  -- a command with its scope on one line
  let one := CommandRows.scan #["import A", "open Nat in theorem hid : 1 = 2 := by sorry", "",
    "set_option maxHeartbeats 1 in", "@[simp] theorem low : a := by", "  sorry", "open B", "#cad x"]
  check "signs: a scope before a command belongs to the row of the command"
    (one.map (fun r => (r.first, r.last, r.word, r.name, r.hasSorry)) ==
      #[(0, 0, "import", "import", false), (1, 2, "theorem", "hid", true),
        (3, 5, "theorem", "low", true), (6, 6, "open", "open", false),
        (7, 7, "#cad", "x", false)]) s!"{repr one}"
  -- the check of the file
  let words (s : State) : Array String := (s.rowsShown 200).map (·.check)
  let c := c.modifyDoc fun d => { d with uid := 7 }
  let said (run : EngineRun) (line? : Option Nat) : State :=
    { c.modifyDoc fun d => { d with progressLine := line? } with
      board := Board.ofRows #[{ path := "/w/a.lean", uid := c.cur.uid,
                                verdict := { engine := some (run, c.cur.editGen) } }] }
  check "signs: a row that no engine has checked says so" ((words c).all (· == "not checked"))
    s!"{words c}"
  check "signs: from the line of the engine down, the rows say `checking`"
    (words (said .busy (some 10)) == #["", "", "checking", "checking", "checking"])
    s!"{words (said .busy (some 10))}"
  check "signs: with an engine that stopped, each row says so"
    ((words (said .stopped none)).all (· == "Lean stopped")) s!"{words (said .stopped none)}"
  check "signs: a finished check of this text needs no word"
    ((words (said .ready none)).all (· == ""))
    s!"{words (said .ready none)}"
  -- a fact that says `proved` without its text
  let proved : RowHeader := { state := "proved", tone := .proved }
  let f := c.setRowFacts "/w/a.lean" #[{ key := "one", header := proved }]
  let states (s : State) : Array String := (s.rowsShown 200).map (·.header.state)
  let e := (f.writeRanges #[{ start := ⟨11, 2⟩, stop := ⟨11, 2⟩, newText := "x" }]).1
  check "signs: an undated `proved` goes away with an edit"
    ((states f).contains "proved" && !(states e).contains "proved") s!"{states e}"
  -- undo at a closed row
  let u := (evs c [.key .enter {}, .key (.char 'x') {}]).1
  let u := (cmd u .foldAll).1
  let u := (cmd (u.selectRow 4) .undo).1
  check "signs: an undo opens the closed row that it changed"
    (u.buf.lines == lines && !u.caretHidden && u.selectedRow? == some 2) s!"{repr u.selectedRow?}"
  -- a file read again
  let x := Document.decode (src.replace "block" "ball")
  let r := c.modifyDoc fun d => RunDisk.reloadDoc d (x.doc "/w/a.lean" "a.lean") x.buf
  check "signs: after the file is read again the caret stands for its closed row"
    (r.caretHidden && (broken? r).isNone && r.selectedRow? == some 2) s!"{broken? r}"
  let x := Document.decode ("\n\n-- a\n" ++ src)
  let r := c.modifyDoc fun d => RunDisk.reloadDoc d (x.doc "/w/a.lean" "a.lean") x.buf
  let head? := do (← r.cur.fold.rows[← r.selectedRow?]?).found.head
  check "signs: … also when its line is inside another closed row now"
    (r.caretHidden && (broken? r).isNone && head? == some r.buf.cur.line)
    s!"{broken? r} {repr r.buf.cur} {head?}"
  -- a double click
  for wasOpen in [false, true] do
    let s := if wasOpen then PixelHitPath.settle (c.openRow 2) else c
    let some (_, t) := (PxTargets.targets s).find? (·.1 == "row:two")
      | check "signs: the header of `two`" false ""
    let m := PaneScroll.at_ s .press (t.x + t.w / 2) (t.y + t.h / 2)
    let up (s : State) : State := (evs s [.mouse { m with kind := .release }]).1
    let a := up (evs s [.mouse m]).1
    check s!"signs: the header passes the click count on (open {wasOpen})"
      (s.headerPress? m == some (2, 1) && a.headerPress? { m with clicks := 2 } == some (2, 2)) ""
    let b := up (evs a [.mouse { m with clicks := 2 }]).1
    let isOpen (s : State) : Bool := s.cur.fold.rows[2]?.any (·.isOpen)
    check s!"signs: a double click leaves the row as it was (open {wasOpen})"
      (isOpen a == !wasOpen && isOpen b == wasOpen && b.cur.topRow == s.cur.topRow &&
        b.selectedRow? == some 2) ""
    let d := (evs b [.mouse { m with clicks := 3 }]).1
    check s!"signs: a third press changes nothing (open {wasOpen})" (isOpen d == wasOpen) ""
  -- the scroll position comes back too: a row at the lower end of the screen opens and scrolls
  let s := PixelHitPath.run1 (PixelHitPath.scene 1200 500 #["/w/a.lean"]
    (text := "\n".intercalate (modelFile 60).toList)) .toggleRows
  let l := layout s
  let some v := (s.rowsShown (l.text.h - 1)).filter (·.cut == 0) |>.back?
    | check "signs: a row at the lower end" false ""
  let m : Mouse := { kind := .press, button := .left, col := l.text.x + 10,
                     row := l.text.y + v.from_ }
  let a := (evs s [.mouse m, .mouse { m with kind := .release }]).1
  let b := (evs a [.mouse { m with clicks := 2 }]).1
  let isOpen (s : State) : Bool := s.cur.fold.rows[v.idx]?.any (·.isOpen)
  check "signs: a double click gives the scroll position back"
    (isOpen a && !isOpen b && a.cur.topRow > s.cur.topRow && b.cur.topRow == s.cur.topRow)
    s!"{v.row.key}: {s.cur.topRow} {a.cur.topRow} {b.cur.topRow}"
  -- a long line ends inside the border of its card
  let wide := PixelHitPath.scene 1200 900 #["/w/a.lean"]
    (text := "def a := \"" ++ "".pushn 'q' 400 ++ "\"")
  let s := PixelHitPath.settle ((PixelHitPath.run1 wide .toggleRows).openRow 0)
  let l := layout s
  let scr := frame s
  let col? := (List.range (l.text.x + l.text.w)).find? fun x =>
    (List.range l.text.h).any fun y => (scr.get (l.text.y + y) x).ch == '»'
  check "signs: a line that is cut ends inside the border of its card"
    (col? == some (l.text.x + l.text.w - 4)) s!"{col?} of {l.text.x + l.text.w}"
  -- a closed fold in an ordinary file
  let s := PixelHitPath.scene 1200 900 #["/w/a.lean"] (text := src)
  let bad : Diag := { start := ⟨11, 2⟩, stop := ⟨11, 7⟩, severity := .error, message := "no fit" }
  let s := (s.modifyDoc fun d => { d with diagnostics := #[bad] }).setFolds #[(10, 11)]
  check "signs: an error in a closed fold marks its head line"
    (s.gutterMarker? 10 == some (.diag bad) && (PxGutter.targets s).any (·.1 == "gutter.mark:11") &&
      (s.gutterMarker? 9).isNone) s!"{repr (s.gutterMarker? 10)}"
  check "signs: an open one does not" (((s.setFolds #[]).gutterMarker? 10).isNone) ""

/-- The document of `s` with a CAD view that knows each `def` of it as a feature: its rows can be
taken by the header (`State.featureRowMouse`). -/
def withFeatures (s : State) : State :=
  let src := s.cur.doc.path
  let features := s.cur.fold.rows.filterMap fun r =>
    if r.key.startsWith "part" && !r.key.endsWith "_vol" then
      some { decl := r.key.toName, name := r.key, span := ⟨⟨0, 0⟩, ⟨0, 0⟩⟩ : Cad.Feature }
    else none
  let view : EditorDoc :=
    { kind := .cad src
      cad := { version := 1, srcGen := some (s.cur.uid, s.cur.editGen)
               parts := { list? := some { version := 1, features } } } }
  PixelHitPath.settle { s with docs := s.docs.push view }

/-- The scroll bar beside the rows: a press on it is for no row. -/
def bar (check : Check) : IO Unit := do
  let text := "\n".intercalate (modelFile 60).toList
  let closed := withFeatures (PixelHitPath.run1
    (PixelHitPath.scene 1200 900 #["/w/a.lean"] (text := text)) .toggleRows)
  -- all that a press on a header changes; the scroll position is none of it
  let same (s t : State) : Bool :=
    let keys (s : State) := s.cur.fold.rows.map fun r => (r.key, r.isOpen)
    t.buf.lines == s.buf.lines && keys t == keys s && t.selectedRow? == s.selectedRow? &&
      t.buf.cur == s.buf.cur && t.rowDrag?.isNone && t.message == s.message &&
      (t.form?.map (reprStr ·.values)) == (s.form?.map (reprStr ·.values)) &&
      t.overlay.isNone && t.cur.editGen == s.cur.editGen
  let ev := ScrollbarPoints.ev
  let form := match Cad.Ops.table[0]? with
    | some o =>
      let s := (closed.openForm (Form.ofOp o) closed.cur.doc.path (target? := some "part1")).1
      -- (the event after the opening brings the form into view, as in the window)
      PixelHitPath.runE s [.resize s.cols s.rows]
    | none => closed
  check "bar: a form in a row" (form.formHost? == some (.row false)) ""
  for (name, s) in [("closed rows", closed), ("one row open", PixelHitPath.settle
      (closed.openRow 2)), ("a form in a row", form)] do
    let some sl := ScrollbarPoints.slider? s .editor | check s!"bar: {name}: a bar" false ""
    let x := sl.thumb.x + sl.thumb.w / 2
    let y := sl.thumb.y + sl.thumb.h / 2
    let far := y + sl.band.h / 3
    let header (y : Nat) : Bool := (s.rowPartAt? ((ScrollbarPoints.at_ s .press x y).row -
      (layout s).text.y)).any (·.2 matches .header _)
    -- a height of the thumb and one of the track at which a header stands beside the bar
    let find (a b : Nat) : Nat := ((List.range (b - a)).find? (header <| a + ·)).getD 0 + a
    let onThumb := find (y - 20) (sl.thumb.y + sl.thumb.h)
    let inTrack := find far (sl.band.y + sl.band.h)
    check s!"bar: {name}: a header stands beside the thumb and beside the track"
      (header onThumb && header inTrack) s!"{onThumb} {inTrack}"
    let a := ev s .press x onThumb
    let b := ev a .drag x (onThumb + 40)
    let c := ev b .drag x (onThumb + 120)
    let d := ev c .release x (onThumb + 120)
    check s!"bar: {name}: the thumb pulled scrolls the list, and changes no row"
      (a.cur.topRow == s.cur.topRow && b.cur.topRow > s.cur.topRow && c.cur.topRow > b.cur.topRow &&
        d.cur.topRow == c.cur.topRow && [a, b, c, d].all (same s) && d.drag.isNone)
      s!"{[a, b, c, d].map (·.cur.topRow)} {[a, b, c, d].map (same s)} {d.message}"
    let t := ev s .press x inTrack
    let u := ev t .release x inTrack
    check s!"bar: {name}: a press in the track goes there, and changes no row"
      (t.cur.topRow > s.cur.topRow && u.cur.topRow == t.cur.topRow && [t, u].all (same s))
      s!"{t.cur.topRow} {u.cur.topRow} {same s t} {same s u}"
    let twice := (evs u [.mouse { ScrollbarPoints.at_ u .press x inTrack with clicks := 2 }]).1
    check s!"bar: {name}: nor by a second press there" (same s twice && twice.sbDrag?.isSome) ""
    let right := (evs s [.mouse { ScrollbarPoints.at_ s .press x onThumb with
      button := .right }]).1
    check s!"bar: {name}: a right press on it opens the menu of no row" (same s right) ""
    -- the end of the bar is the last row, and the thumb stays under the pointer on the way
    let e := ev (ev s .press x onThumb) .drag x (sl.band.y + sl.band.h + 40)
    check s!"bar: {name}: its end is the last row" (e.cur.topRow == e.cur.lastTopRow)
      s!"{e.cur.topRow} of {e.cur.lastTopRow}"
    let bad := ScrollbarPoints.dragSweep s .editor
    check s!"bar: {name}: the thumb stays under the pointer" (bad == some #[])
      s!"{bad.map (·.extract 0 3)}"
    let bad := ScrollbarPoints.trackPresses s .editor
    check s!"bar: {name}: a press in the track centres the thumb" (bad == some #[])
      s!"{bad.map (·.extract 0 3)}"
  -- a row that is dragged can be let go over the bar, and a drag whose end was missed is over
  let some v := (closed.rowsShown closed.editorRows).find? (·.row.key == "part2")
    | check "bar: a row to drag" false ""
  let some (_, r) := (PxTargets.targets closed).find? (·.1 == s!"row:{v.row.key}")
    | check "bar: its header" false ""
  let some sl := ScrollbarPoints.slider? closed .editor | check "bar: a bar" false ""
  let (x, y) := (r.x + r.w / 2, r.y + r.h / 2)
  let held := ev (ev closed .press x y) .drag x (y - 72)
  check "bar: a row is taken by its header" (held.rowDrag?.any (·.over?.isSome)) held.message
  let over := ev held .drag (sl.band.x + sl.band.w / 2) (y - 72)
  check "bar: over the bar the drag of a row goes on"
    (over.rowDrag?.any (·.over?.isSome) && over.cur.topRow == held.cur.topRow) over.message
  let pressed := ev held .press (sl.thumb.x + sl.thumb.w / 2) (sl.thumb.y + 5)
  let pulled := ev pressed .drag (sl.thumb.x + sl.thumb.w / 2) (sl.thumb.y + 65)
  check "bar: after a missed release the thumb is pulled, and not the row"
    (pulled.rowDrag?.isNone && pulled.cur.topRow > held.cur.topRow) pulled.message

/-- The checks of this module. -/
def run (check : Check) : IO Unit := do
  let c ← scene check
  selections check c
  placedEdits check c
  bar check
  recoveryCopies check
  signs check c

end LeanTests.ClosedRows
