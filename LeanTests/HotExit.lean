/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import IdeilGui.Stub
import IdeilGui.Loop
import Ideil.Project.Recovery
import LeanTests.Support.TempDir
import LeanTests.Support.Check
import LeanTests.Support.Events
import Ideil.UI.Panel

/-!
# Recovery copies that survive a power cut, restored at the next start; quitting without a prompt

Run from `LeanTests/Gui.lean`'s `main`:

1. **The copy's text** (`Backup.encode`, `Backup.decode`): a copy reads back as written, for each
   kind; a damaged or hostile copy is refused with a reason and never read (the fuzz target
   `recovery-copy` draws many more).
2. **The durable write** (`Rt.IO.writeDurable`): the copy is written under a temporary name, flushed
   to the disk itself, renamed into place; a failure at each step (a stand-in for the flush,
   `TestHooks.durableStandIn`) leaves the earlier copy whole and no temporary file; a leftover
   temporary file of a crash is never read as a copy.
3. **Restore** (`State.applyBackups`, pure): a file's copy over its reopened tab, a copy whose
   file changed on disk, one whose file is gone, an untitled tab's, the scratchpad's; tab places,
   the notices, the active tab, a tab with unsaved changes of its own kept.
4. **Quit**: no prompt while copies are kept (the quit keeps them), the prompt back with
   `askToSaveOnQuit`, the close button never held up.
5. **End to end in the shell** (the GUI loop on the stub backend): edits in a saved file, a new
   file and the scratchpad are copied by tasks after the delay; a quit without a prompt; a new
   start (`initialState`) brings all three back with their notices; a save removes a copy, and a
   tab closed with Discard removes its copy.

The end-to-end runs with real processes (SIGKILL, a restart, a damaged copy, twenty buffers, a
restricted folder) are `tests/pty/test_hot_exit.py` (terminal) and `tests/gui/app-flows.sh hotexit`
(GUI, hidden).
-/

namespace LeanTests.HotExit

open Ideil.UI Ideil.Core Ideil.Term LeanTests.Support IdeilGui

/-! ## 1. The copy's text -/

/-- A file copy as the shell writes one. -/
def fileCopy : Backup :=
  { kind := .file, path := "/p/A.lean", root := "/p", time := 1794593781,
    mtime := some (1794000000, 5), group := 1, index := 2, line := 3, col := 4,
    text := "def a := 1\n-- ünïcode ⟨⟩\n" }

/-- Copies of each kind read back as written; hostile ones are refused. -/
def textChecks (check : Check) : IO Unit := do
  let cases : Array Backup := #[fileCopy, { fileCopy with mtime := none, text := "" },
    { kind := .untitled, path := "untitled-2.lean", text := "x\r\ny" },
    { kind := .scratch, root := "/p q/r=s", text := "#eval 1" }]
  check "copy text: each kind reads back as written"
    (cases.all fun b => (Backup.ofText b.encode).toOption == some b) ""
  let e := fileCopy.encode
  let untitledA : Backup := { kind := .untitled, path := "a", text := "x" }
  let refuse (t : String) : Bool := (Backup.ofText t).toOption.isNone
  let hostile : Array (String × String) := #[
    ("no first line", (e.drop Backup.magic.length).toString),
    ("another first line", "IDEiL recovery copy 2" ++ (e.drop Backup.magic.length).toString),
    ("a byte cut off", (e.dropEnd 1).toString),
    ("a byte too many", e ++ "x"),
    ("a relative path", e.replace "path = /p/A.lean" "path = p/A.lean"),
    ("a path with ..", e.replace "path = /p/A.lean" "path = /p/../A.lean"),
    ("a control character", e.replace "path = /p/A.lean" "path = /p/A\x1b.lean"),
    ("an unknown kind", e.replace "kind = file" "kind = folder"),
    ("a key twice", e.replace "kind = file" "kind = file\nkind = file"),
    ("a bad number", e.replace "time = 1794593781" "time = -1"),
    ("a huge number", e.replace "time = 1794593781" "time = 123456789012345678901234"),
    ("group 2", e.replace "tab = 1 2" "tab = 2 2"),
    ("an untitled name with /", untitledA.encode.replace "path = a" "path = a/b"),
    ("no header end", Backup.magic ++ "\nkind = file"),
    ("empty", "")]
  for (what, t) in hostile do
    check s!"copy text: refused: {what}" (refuse t) t.quote
  -- text that is not UTF-8, and a header longer than the limit
  let bad := (fileCopy.headerFor 2).toUTF8 ++ ByteArray.mk #[0xff, 0xfe]
  check "copy text: refused: a text that is not UTF-8" ((Backup.decode bad).toOption.isNone) ""
  let long := Backup.magic ++ "\n" ++ String.ofList (List.replicate Backup.maxHeaderBytes 'x') ++
    "\n\n"
  check "copy text: refused: a header over the limit" (refuse long) ""
  check "copy text: an unknown key of a later IDEiL is skipped"
    ((Backup.ofText (e.replace "kind = file" "kind = file\ncolour = blue")).toOption ==
      some fileCopy) ""

/-! ## 2. The durable write -/

/-- The file mode of `p` (`stat -f %Lp`). -/
def modeOf (p : System.FilePath) : IO String := do
  let some o ← Ideil.Rt.IO.runUngated
    { cmd := "stat", args := #["-f", "%Lp", p.toString] } | return "?"
  return o.stdout.trimAscii.toString

/-- `writeDurable` with a stand-in that throws at `step`: `none` when it threw, else whether it
says the folder's entry was flushed. -/
def failingAt (step : String) (p : System.FilePath) (text : String) : IO (Option Bool) := do
  Ideil.Rt.TestHooks.durableStandIn.set (some fun s =>
    if s == step then throw (IO.userError s!"stand-in: power cut at {s}") else pure ())
  try
    return some (← Ideil.Rt.IO.writeDurable p text.toUTF8)
  catch _ => return none
  finally Ideil.Rt.TestHooks.durableStandIn.set none

/-- The temporary files of writes beside `p` (none may be left). -/
def tempsBeside (p : System.FilePath) : IO (Array String) := do
  let some d := p.parent | return #[]
  let base := p.fileName.getD ""
  return (← Ideil.Rt.IO.listDir d).filter (Ideil.Rt.IO.isDurableTemp base)

/-- The write path, a step at a time. -/
def durableChecks (check : Check) : IO Unit := withTempDir fun tmp => do
  let d := tmp / "recover"
  Ideil.Project.Recovery.ensureDir d
  let p := d / "c"
  -- the real flush, on a file and on the folder
  Ideil.Project.Recovery.write p "one\n"
  check "durable: written, flushed, renamed (mode 0600, no temporary file left)"
    ((← IO.FS.readFile p) == "one\n" && (← modeOf p) == "600" &&
      (← tempsBeside p).isEmpty) (← modeOf p)
  -- the order of the steps
  let steps ← IO.mkRef (#[] : Array String)
  Ideil.Rt.TestHooks.durableStandIn.set (some fun s => steps.modify (·.push s))
  discard <| Ideil.Rt.IO.writeDurable p "two\n".toUTF8
  Ideil.Rt.TestHooks.durableStandIn.set none
  check "durable: the data flushed, then renamed, then the folder's entry flushed"
    ((← steps.get) == #["data", "rename", "dir"]) s!"{← steps.get}"
  for step in #["data", "rename"] do
    let r ← failingAt step p "three\n"
    check s!"durable: a failure at {step}: reported, the earlier copy whole, no temporary file"
      (r.isNone && (← IO.FS.readFile p) == "two\n" && (← tempsBeside p).isEmpty)
      s!"{r} {(← IO.FS.readFile p).quote}"
  -- after the rename the copy is the new one, even when the folder's flush fails: said as such
  let r ← failingAt "dir" p "four\n"
  check "durable: a failure at the folder's flush: the copy already the new one, said as not \
      flushed (no error: the old contents are gone)"
    (r == some false && (← IO.FS.readFile p) == "four\n") s!"{r}"
  -- two writes of one file never share a temporary name
  let t1 ← Ideil.Rt.IO.durableTemp p
  let t2 ← Ideil.Rt.IO.durableTemp p
  check "durable: every write has its own temporary name" (t1 != t2) s!"{t1} {t2}"
  -- a temporary file at the name a write is given is never written through or replaced
  IO.FS.writeFile t1 "someone else's\n"
  let threw ← try discard (Ideil.Rt.IO.writeDurable p "five\n".toUTF8 (some t1)); pure false
    catch _ => pure true
  check "durable: an existing file at the temporary name is refused, not written"
    (threw && (← IO.FS.readFile t1) == "someone else's\n" && (← IO.FS.readFile p) == "four\n") ""
  IO.FS.removeFile t1
  -- a crash between the write and the rename leaves a temporary file: never read as a copy
  IO.FS.writeFile (d / ".c.1-0.tmp") "half"
  let names := (← Ideil.Project.Recovery.scan d).map (·.1.fileName.getD "")
  check "durable: a crash's leftover temporary file is not read as a copy" (names == #["c"])
    s!"{names}"
  -- the folder holds this user's files only
  check "durable: the recovery folder is 0700" ((← modeOf d) == "700") (← modeOf d)
  -- a damaged copy set aside never replaces one set aside before, and is never deleted
  let x := d / "x"
  IO.FS.writeFile x "second damaged\n"
  IO.FS.writeFile (x.toString ++ ".bad") "first damaged\n"
  if let some o ← Ideil.Project.Recovery.ours? x then Ideil.Project.Recovery.setAside o
  check "set aside: an earlier .bad is kept, the copy takes the next free name"
    ((← IO.FS.readFile (x.toString ++ ".bad")) == "first damaged\n" &&
      (← IO.FS.readFile (x.toString ++ ".2.bad")) == "second damaged\n" && !(← x.pathExists))
    ""
  let y := d / "y"
  IO.FS.writeFile y "damaged\n"
  IO.setAccessRights d { user := { read := true, execution := true } }
  if let some o ← Ideil.Project.Recovery.ours? y then Ideil.Project.Recovery.setAside o
  IO.setAccessRights d { user := { read := true, write := true, execution := true } }
  check "set aside: a copy that cannot be renamed stays where it is (never deleted)"
    ((← IO.FS.readFile y) == "damaged\n") ""
  IO.FS.removeFile y
  -- a leftover temporary file of a write that never finished goes once it is old
  let old := d / ".c.5-0.tmp"
  IO.FS.writeFile old "half"
  if let some o ← Ideil.Project.Recovery.ours? old then
    Ideil.Project.Recovery.dropStaleTemp o ((← Ideil.Project.Recovery.nowSeconds) + 3600)
  let young := d / ".c.6-0.tmp"
  IO.FS.writeFile young "half"
  if let some o ← Ideil.Project.Recovery.ours? young then
    Ideil.Project.Recovery.dropStaleTemp o (← Ideil.Project.Recovery.nowSeconds)
  check "durable: an old leftover temporary file is removed, a young one (a write in progress) kept"
    (!(← old.pathExists) && (← young.pathExists)) ""
  IO.FS.removeFile young
  -- the copy of a file named like a temporary file (`notes.tmp`) is a copy: an old one stays
  let tmpNamed := d / "0123456789abcdef-notes.tmp"
  IO.FS.writeFile tmpNamed "a copy\n"
  discard <| IO.Process.output
    { cmd := "touch", args := #["-t", "202001010000", tmpNamed.toString] }
  let saved ← Ideil.Project.Recovery.dirOverride.get
  Ideil.Project.Recovery.dirOverride.set (some d)
  try discard <| Ideil.Project.Recovery.loadFor "/p"
  finally Ideil.Project.Recovery.dirOverride.set saved
  check "durable: an old copy of a file whose name ends in .tmp is never removed as a leftover"
    ((← IO.FS.readFile tmpNamed) == "a copy\n") ""
  IO.FS.removeFile tmpNamed
  -- what a copy costs the writing task (the delay before a copy is chosen against it)
  let small := String.ofList (List.replicate 1000 'x')
  let big := String.ofList (List.replicate 7000000 'y')
  let time (t : String) (n : Nat) : IO Nat := do
    let mut ts := #[]
    for _ in [0:n] do
      let t0 ← IO.monoNanosNow
      Ideil.Project.Recovery.write p t
      ts := ts.push ((← IO.monoNanosNow) - t0)
    return (ts.qsort (· < ·))[n / 2]! / 1000
  IO.println s!"durable copy write (median): 1 KB {← time small 9} µs, 7 MB {← time big 3} µs"

/-! ## 3. Restore -/

/-- A state with the text tabs `docs` (the first active) under the root `/p`. -/
def stateWith (docs : Array EditorDoc) : State :=
  { docs, active := 0, tree := { root := "/p", cwd := "/p" }, backupsOn := true }

/-- A tab of the file `path` holding `text` as loaded from disk at `mtime`. -/
def diskTab (path text : String) (mtime : Option (Nat × Nat) := some (1, 0)) : EditorDoc :=
  let (buf, nl) := Document.parse text
  ({ buf, doc := { path, finalNewline := nl, savedFinalNewline := nl, existed := true,
                    mtime } } : EditorDoc).withLang

/-- The pure restore. -/
def restoreChecks (check : Check) : IO Unit := do
  let item (b : Backup) (disk : Option String) (m : Option (Nat × Nat)) : RestoreItem :=
    { backup := b, copy := s!"/r/{b.path}", disk, diskMtime := m, stamp := "14:32" }
  let a := diskTab "/p/A.lean" "def a := 1\n"
  let s := stateWith #[a, diskTab "/p/B.lean" "def b := 1\n"]
  let fa : Backup := { kind := .file, path := "/p/A.lean", root := "/p", mtime := some (1, 0),
                       index := 1, line := 0, col := 3, text := "def a := 2\n" }
  let fc : Backup := { fa with path := "/p/C.lean", mtime := some (1, 0), index := 2,
                               text := "-- changed\n" }
  let fg : Backup := { fa with path := "/p/Gone.lean", index := 4, text := "-- gone\n" }
  let un : Backup := { kind := .untitled, path := "untitled-3.lean", root := "/p", index := 0,
                       text := "scratch work\n" }
  let sc : Backup := { kind := .scratch, root := "/p", text := "#check Nat" }
  let items := #[item fa (some "def a := 1\n") (some (1, 0)),
    item fc (some "-- newer on disk\n") (some (9, 0)), item fg none none, item un none none,
    item sc none none]
  let r := s.applyBackups items #["x-bad: no header"]
  let names := r.docs.map (·.doc.path.toString)
  check "restore: tabs in their places (untitled first, C after A, the gone one last)"
    (names == #["untitled-3.lean", "/p/A.lean", "/p/C.lean", "/p/B.lean", "/p/Gone.lean"])
    s!"{names}"
  let tab (n : String) : EditorDoc := (r.docs.find? (·.doc.path.toString == n)).getD default
  check "restore: the reopened tab holds the copy's text, modified, with its notice"
    ((tab "/p/A.lean").buf.lines == #["def a := 2"] && (tab "/p/A.lean").doc.dirty &&
      (tab "/p/A.lean").restored == some "Restored unsaved changes from 14:32") ""
  check "restore: one undo brings back the file's text"
    (({ r with active := 1 }.doUndo).1.cur.buf.lines == #["def a := 1"]) ""
  check "restore: a file changed on disk keeps the copy's text and says so; a save would ask"
    ((tab "/p/C.lean").buf.lines == #["-- changed"] &&
      ((tab "/p/C.lean").restored.getD "").endsWith
        "the file changed on disk since (a save asks before overwriting it)" &&
      (tab "/p/C.lean").doc.mtime == some (1, 0)) s!"{(tab "/p/C.lean").restored}"
  check "restore: a gone file comes back as an unsaved tab of its path"
    ((tab "/p/Gone.lean").buf.lines == #["-- gone"] && !(tab "/p/Gone.lean").doc.existed &&
      ((tab "/p/Gone.lean").restored.getD "").endsWith
        "the file is no longer on disk (a save writes it again)") ""
  check "restore: an untitled tab comes back with its name, unsaved"
    ((tab "untitled-3.lean").untitled && (tab "untitled-3.lean").doc.dirty &&
      (tab "untitled-3.lean").restored == some "Restored unsaved text from 14:32") ""
  check "restore: the scratchpad's input comes back, with a row saying so"
    (r.scratch.input == "#check Nat" &&
      r.scratch.rows.any (·.text == "Restored the unsent input from 14:32")) ""
  check "restore: the tab that was active stays active" (r.cur.doc.path.toString == "/p/A.lean")
    r.cur.doc.path.toString
  check "restore: the message counts them, says the active tab's notice and the refused copy"
    (r.message == "Restored 5 unsaved buffers from recovery copies; Restored unsaved changes \
      from 14:32; 1 recovery copy could not be read and was set aside as .bad \
      (x-bad: no header)") r.message
  check "restore: the copies restored go to the shell"
    (r.restoredCopies.size == 5) s!"{r.restoredCopies}"
  check "restore: a restored tab's label carries its mark while unsaved"
    ((tab "/p/A.lean").tabLabel == " A.lean*↺ " && (tab "/p/A.lean").pxTabName == "A.lean ↺")
    (tab "/p/A.lean").tabLabel
  let saved := ({ r with active := 1 }.markSaved (tab "/p/A.lean").doc).cur
  check "restore: a save drops the notice" saved.restored.isNone ""
  -- a tab with unsaved changes of this session keeps them
  let mine := stateWith #[{ diskTab "/p/A.lean" "mine\n" with doc := { a.doc with dirty := true } }]
  let r2 := mine.applyBackups #[item fa (some "def a := 1\n") (some (1, 0))] #[]
  check "restore: a tab with unsaved changes of its own keeps them"
    (r2.cur.buf.lines == #["mine"] && r2.restoredCopies.isEmpty) ""
  -- a tab that is unsaved only because Lean reads its file differently (a lone carriage return)
  -- holds no change: it takes the copy of an earlier session's edit
  let crText := "def a := 1\rdef b := 2\n"
  let crTab : EditorDoc :=
    let x := Document.decode crText
    ({ buf := x.buf, doc := { x.doc "/p/A.lean" "A.lean" with mtime := some (1, 0) } } :
      EditorDoc).asLoaded.withLang
  let crCopy (text : String) : RestoreItem :=
    item { fa with text, line := 0, col := 0 } (some crText) (some (1, 0))
  let edited := crCopy "-- kept def a := 1\ndef b := 2\n"
  let r3 := (stateWith #[crTab]).applyBackups #[edited] #[]
  check "restore: a tab unsaved only by a lone carriage return of its file takes the copy"
    (crTab.doc.dirty && !crTab.holdsChange &&
      r3.cur.buf.lines == #["-- kept def a := 1", "def b := 2"] && r3.cur.holdsChange &&
      r3.restoredCopies.size == 1 && r3.message.startsWith "Restored 1 unsaved buffer")
    s!"{r3.cur.buf.lines} {r3.restoredCopies} {r3.message}"
  check "restore: one undo of it brings back the lines of the file, and the tab stays unsaved"
    ((r3.doUndo).1.cur.buf.lines == #["def a := 1", "def b := 2"] && (r3.doUndo).1.cur.doc.dirty &&
      !(r3.doUndo).1.cur.holdsChange) ""
  -- no tab of the file is open: the tab that the copy opens takes it too
  let r4 := (stateWith #[diskTab "/p/B.lean" "def b := 1\n"]).applyBackups #[edited] #[]
  check "restore: the tab that a copy opens for a file with a lone carriage return takes the copy"
    ((r4.docs.find? (·.doc.path.toString == "/p/A.lean")).any fun d =>
      d.buf.lines == #["-- kept def a := 1", "def b := 2"] && d.restored.isSome)
    s!"{r4.docs.map (·.buf.lines)}"
  -- a copy with the text of such a file holds no change: nothing is restored, the tab says why
  -- it is unsaved
  let r5 := (stateWith #[crTab]).applyBackups #[crCopy "def a := 1\ndef b := 2\n"] #[]
  check "restore: a copy with the lines and the sequence of the file restores nothing"
    (r5.restoredCopies.isEmpty && r5.cur.restored.isNone && r5.cur.doc.dirty &&
      (r5.message.splitOn "Restored").length == 1) r5.message
  -- an edit of this session in such a tab is its own buffer: it keeps it
  let typed := ((stateWith #[crTab]).edit fun b => b.insertChar 'x').1
  let r6 := typed.applyBackups #[edited] #[]
  check "restore: such a tab with an edit of this session keeps it"
    (typed.cur.holdsChange && r6.cur.buf.lines == #["xdef a := 1", "def b := 2"] &&
      r6.restoredCopies.isEmpty) s!"{r6.cur.buf.lines}"
  -- as does one whose end-of-line sequence this session changed (the lines are those of the file)
  let seq := (stateWith #[crTab]).modifyDoc (RunEol.withEol · true)
  let r7 := seq.applyBackups #[edited] #[]
  check "restore: such a tab with a sequence that this session chose keeps it"
    (seq.cur.holdsChange && r7.cur.buf.lines == #["def a := 1", "def b := 2"] &&
      r7.cur.doc.crlf && r7.restoredCopies.isEmpty) s!"{r7.cur.buf.lines}"
  -- a copy whose end-of-line sequence is not that of the file: the tab takes the sequence, which
  -- is a change to save though the lines are those of the file
  let lfTab := diskTab "/p/A.lean" "def a := 1\ndef b := 2\n"
  let r8 := (stateWith #[lfTab]).applyBackups
    #[item { fa with text := "def a := 1\r\ndef b := 2\r\n" } (some "def a := 1\ndef b := 2\n")
      (some (1, 0))] #[]
  check "restore: a copy with the lines of the file and another sequence gives the tab that \
      sequence, unsaved"
    (r8.cur.doc.crlf && r8.cur.doc.dirty && r8.cur.buf.lines == #["def a := 1", "def b := 2"] &&
      r8.restoredCopies.size == 1 && r8.cur.restored.isSome)
    s!"{r8.cur.doc.crlf} {r8.cur.doc.dirty} {r8.restoredCopies}"
  -- a CRLF file with a copy of an edit: the tab keeps CRLF
  let crlfTab : EditorDoc :=
    let x := Document.decode "def a := 1\r\ndef b := 2\r\n"
    ({ buf := x.buf, doc := { x.doc "/p/A.lean" "A.lean" with mtime := some (1, 0) } } :
      EditorDoc).asLoaded.withLang
  let r9 := (stateWith #[crlfTab]).applyBackups
    #[item { fa with text := "-- kept def a := 1\r\ndef b := 2\r\n" }
      (some "def a := 1\r\ndef b := 2\r\n") (some (1, 0))] #[]
  check "restore: a CRLF file's copy with an edit restores into a CRLF tab"
    (r9.cur.doc.crlf && r9.cur.buf.lines == #["-- kept def a := 1", "def b := 2"] &&
      r9.restoredCopies.size == 1) s!"{r9.cur.buf.lines}"
  -- a lone Welcome tab gives its place
  let w := ({ docs := #[{ kind := .welcome, doc := { path := "<Welcome>" } }],
              tree := { root := "/p", cwd := "/p" } } : State).applyBackups #[item un none none] #[]
  check "restore: a lone Welcome tab gives its place"
    (w.docs.size == 1 && w.cur.untitled) s!"{w.docs.map (·.doc.path)}"
  -- switching to a restored tab shows its notice
  let sw := ({ r with active := 3 }.switchTab 0).1
  check "restore: switching to a restored tab shows its notice"
    (sw.message == "Restored unsaved text from 14:32") sw.message

/-! ## 4. Quit -/

/-- The quit rules. -/
def quitChecks (check : Check) : IO Unit := do
  let t := diskTab "/p/A.lean" "x\n"
  let on := stateWith #[{ t with doc := { t.doc with dirty := true } }]
  let (s1, c1) := Command.quit.run on
  check "quit: with copies kept, no prompt; the copies kept"
    (c1.contains .quit && s1.quitKeeps && s1.dialog?.isNone) ""
  let (s2, c2) := Command.quit.run { on with backupsOn := false }
  check "quit: without copies (recovery off) the prompt as before"
    (!c2.contains .quit && s2.mode == .confirmQuit && !s2.quitKeeps) ""
  let ask := { on with configSaved := { askToSaveOnQuit := some true } }
  let (s3, c3) := Command.quit.run ask
  check "quit: askToSaveOnQuit = on brings the prompt back" (!c3.contains .quit &&
    s3.mode == .confirmQuit && (s3.dialog?.map (·.buttons.size)) == some 3) ""
  let (s4, c4) := update ask .closeRequest
  check "quit: the close button (a quit request from the system too) never waits on a dialog"
    (c4.contains .quit && s4.quitKeeps && s4.dialog?.isNone) ""
  let (s5, c5) := update { on with backupsOn := false } .closeRequest
  check "quit: the close button without copies asks as before"
    (!c5.contains .quit && s5.mode == .confirmQuit) ""
  let cfg : UIConfig := { askToSaveOnQuit := some true }
  check "quit: the setting reads and writes back"
    ((UIConfig.ofText "askToSaveOnQuit = on\n").askToSaveOnQuit == some true &&
      (UIConfig.ofText cfg.toText).askToSaveOnQuit == some true) ""

/-! ## 5. End to end in the shell -/

/-- The copies in `d`, decoded, by kind name and text. -/
def copiesIn (d : System.FilePath) : IO (Array (String × String)) := do
  let r ← Ideil.Project.Recovery.scan d
  return (r.filterMap fun (_, b) => b.toOption.map fun b => (Backup.kindName b.kind, b.text)).qsort
    (·.1 < ·.1)

/-- Edit a saved file, a new file and the scratchpad; quit; start again. -/
def shellChecks (check : Check) : IO Unit := withTempDir fun tmp => do
  let saved ← Ideil.Project.Recovery.dirOverride.get
  let rdir := tmp / "recover"
  Ideil.Project.Recovery.dirOverride.set (some rdir)
  try
    let proj := tmp / "proj"
    IO.FS.createDirAll proj
    let file := proj / "a.lean"
    IO.FS.writeFile file "def a := 1\n"
    let st0 ← initialState #[file] "" 60 12
    check "shell: copies are kept (a recovery folder, recovery on)" st0.backupsOn ""
    let tr ← Stub.new 60 12
    let tb := Stub.backend tr
    let some sh ← step tb {} { st := st0 } | check "shell: first step" false ""; return
    tr.keys.set #[.char 'x']
    let some sh ← step tb {} sh | check "shell: edit step" false ""; return
    -- a new file with text, and the scratchpad's input
    let (st, _) := Command.newFile.run sh.st
    let st := { (st.modifyDoc fun d => { d with buf := Buffer.ofString "new text" }) with
                scratch := st.scratch.setInput "#eval 2" }
    let some sh ← step tb {} { sh with st, changed := true } | check "shell: new" false ""; return
    check "shell: nothing written before the delay" ((← copiesIn rdir).isEmpty) ""
    let some sh ← step tb {} { sh with recoverDue := some 0 } | check "shell: due" false ""; return
    waitRecoveryWrites
    let got ← copiesIn rdir
    check "shell: a copy of the saved file, the new file and the scratchpad, written by tasks"
      (got == #[("file", "xdef a := 1\n"), ("scratch", "#eval 2"), ("untitled", "new text\n")])
      s!"{got}"
    check "shell: the project folder holds only the user's file"
      ((← proj.readDir).map (·.fileName) == #["a.lean"]) ""
    -- the quit key: no prompt, the copies stay
    tr.keys.set #[.ctrl 'q']
    let r ← step tb {} sh
    check "shell: the quit key quits at once with unsaved buffers" r.isNone ""
    check "shell: the quit kept the three copies" ((← copiesIn rdir).size == 3) ""
    check "shell: the file on disk is untouched" ((← IO.FS.readFile file) == "def a := 1\n") ""
    -- the next start (another instance: the one that quit no longer runs)
    Ideil.Project.Recovery.startOver
    let st1 ← initialState #[file] "" 60 12
    let tab (p : String) : Option EditorDoc := st1.allDocs.find? (·.doc.path.toString == p)
    check "shell: the next start restores the saved file's changes, with its notice"
      (((tab file.toString).map fun d => (d.buf.lines, d.doc.dirty, d.restored.isSome)) ==
        some (#["xdef a := 1"], true, true)) s!"{st1.allDocs.map (·.doc.path)}"
    check "shell: … the new file, unsaved, with its notice"
      (((tab "untitled-1.lean").map fun d => (d.buf.lines, d.untitled, d.restored.isSome)) ==
        some (#["new text"], true, true)) ""
    check "shell: … and the scratchpad's input" (st1.scratch.input == "#eval 2") ""
    check "shell: … and says so" (st1.message.startsWith "Restored 3 unsaved buffers") st1.message
    -- the restored copies are the new shell's: a save removes the file's
    let some sh ← step tb {} { st := st1 } | check "shell: restart step" false ""; return
    let i := (sh.st.docs.findIdx? (·.doc.path == file)).getD 0
    let st := (sh.st.switchTab i).1
    let some sh ← step tb {} { sh with st } | check "shell: switch" false ""; return
    tr.keys.set #[.ctrl 's']
    let some sh ← step tb {} sh | check "shell: save step" false ""; return
    let some sh ← step tb {} { sh with recoverDue := some 0 }
      | check "shell: step after a save" false ""; return
    waitRecoveryWrites
    check "shell: a save removes the file's copy"
      (((← copiesIn rdir).map (·.1)) == #["scratch", "untitled"]) s!"{← copiesIn rdir}"
    -- the untitled tab closed with Discard: its copy goes
    let j := (sh.st.docs.findIdx? (·.untitled)).getD 0
    let (st, _) := sh.st.closeTabNow j
    let some sh ← step tb {} { sh with st } | check "shell: close step" false ""; return
    let some _ ← step tb {} { sh with recoverDue := some 0 }
      | check "shell: step after a close" false ""; return
    waitRecoveryWrites
    check "shell: a tab closed without saving loses its copy"
      (((← copiesIn rdir).map (·.1)) == #["scratch"]) s!"{← copiesIn rdir}"
  finally
    Ideil.Project.Recovery.dirOverride.set saved

/-- Every check of this file. -/
def run (check : Check) : IO Unit := do
  textChecks check
  durableChecks check
  restoreChecks check
  quitChecks check
  shellChecks check

end LeanTests.HotExit
