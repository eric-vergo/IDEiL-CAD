/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.App.Commands
import LeanTests.DocumentIdentity
import LeanTests.KeptEngines
import LeanTests.WorkspaceTrust

/-!
# The Lean files that the user made here are trusted without a question

The checks use the reducer and the shell as the program does (`Window`): keys and commands go in,
the jobs of trust answer, and the disk has the files. "A question" is the trust prompt on the
screen. "Runs" is the decision that each start of an engine asks (`Ideil.Project.Trust.forText`).

1. **Own files** (`made`): New Part, New File with its save, and New File of the Explorer. No
   question, also after the window was closed and the file opened again, and after more saves.
2. **Files of somebody else** (`changed`): the file was changed, replaced by another file, by a
   link, or copied to another name while the app was closed. A save of such a text does not make it
   an own one.
3. **What would run with it** (`company`): a lakefile above the file, by its real place and by a
   link, and a file next to it that it imports.
4. **The user's word** (`word`): Stop Trusting, a remembered Stay restricted, and a store that is
   not there.
5. **The text of the tab** (`tabs`, `history`, `unread`): the disk has the recorded text again, and
   the tab has that of somebody else, from a recovery copy, because it stayed open, or by Undo and
   Redo after a save. Records that cannot be read, and a link in their place.
6. **The record** (`lines`): its lines, and what a tampered one says.
-/

namespace LeanTests.OwnFiles

open Ideil.Core Ideil.Project Ideil.Term Ideil.UI
open LeanTests.DocumentIdentity (linkTo)
open LeanTests.KeptEngines (withText)
open LeanTests.Support (Check withTempDir)
open LeanTests.WorkspaceTrust (withMode)

/-! ## A window -/

/-- A window on the folder `root`, with trust on and nothing open. -/
def window (root : System.FilePath) : Shell :=
  { st := { cols := 120, rows := 40, trust := { enabled := true },
            tree := FileTree.ofRoot root root } }

/-- `sh` after `cs` and the answers of their jobs, at most `fuel` of them. -/
partial def answered (sh : Shell) (cs : Array Cmd) (fuel : Nat := 60) : IO Shell := do
  let sh ← runCmds {} {} sh cs
  let some t := sh.jobs[0]? | return sh
  if fuel == 0 then return sh
  let sh := { sh with jobs := sh.jobs.extract 1 sh.jobs.size }
  match ← IO.wait t with
  | .ok e =>
    let (st, cs) := update sh.st e
    answered { sh with st } cs (fuel - 1)
  | .error _ => answered sh #[] (fuel - 1)

/-- `sh` after the event `e`. -/
def event (sh : Shell) (e : Event) : IO Shell := do
  let (st, cs) := update sh.st e
  answered { sh with st } cs

/-- `sh` after the command `c`, as the command palette runs it. -/
def command (sh : Shell) (c : Command) : IO Shell := do
  let (st, cs) := c.run sh.st
  answered { sh with st } cs

/-- `sh` after the answer `name` to the question for a path that `c` asks, and the next tick: the
trust of a file that is new on the disk is asked for then. -/
def named (sh : Shell) (c : Command) (name : String) : IO Shell := do
  let sh ← command sh c
  let sh := { sh with st := { sh.st with overlay := match sh.st.overlay with
    | some (.quickPick q) => some (.quickPick { q with query := name })
    | o => o } }
  let sh ← event sh (.key .enter)
  event sh (.tick 1000)

/-- A new window on `root` in which the user opens `file`. -/
def opened (root file : System.FilePath) : IO Shell := do
  let sh ← answered (window root) #[.openFile file]
  event sh (.tick 1000)

/-- `sh` after the user changed the text to `t` and saved it. The last line break of `t` is the one
that the file has at its end. -/
def saved (sh : Shell) (t : String) : IO Shell :=
  command { sh with st := withText sh.st ((t.dropSuffix "\n").toString) } .save

/-- True if the trust prompt is on the screen. -/
def asks (sh : Shell) : Bool := !sh.st.trust.prompting.isEmpty && sh.st.overlay.isSome

/-- True if an engine can elaborate the text of the active tab now. -/
def runs (sh : Shell) : IO Bool :=
  return (← Trust.forText sh.st.doc.path sh.st.doc.readAt) == .trusted

/-- What a check says when it fails. -/
def look (sh : Shell) : IO String :=
  return s!"asks {asks sh}, runs {← runs sh}, {sh.st.doc.path}, dirty {sh.st.doc.dirty}, \
    message {sh.st.message.quote}, subjects {repr (sh.st.trust.doc?.map (·.subjects))}"

/-- Runs `act` on an empty folder and with an empty trust store that is not in it. -/
def inFolder (act : System.FilePath → System.FilePath → IO Unit) : IO Unit :=
  withTempDir fun tmp => do
    let tmp ← IO.FS.realPath tmp
    IO.FS.createDirAll (tmp / "work")
    withMode (.store (some (tmp / "home" / "trust"))) (act (tmp / "work") (tmp / "home" / "trust"))

/-- Nobody is asked, and the text runs. -/
def free (check : Check) (what : String) (sh : Shell) : IO Unit := do
  check s!"own files: {what}: no question, and it runs"
    (!asks sh && sh.st.trust.restricted.isEmpty && (← runs sh)) (← look sh)

/-- The question comes, and nothing runs before the answer. -/
def questioned (check : Check) (what : String) (sh : Shell) : IO Unit := do
  check s!"own files: {what}: the question comes, and nothing runs"
    (asks sh && !(← runs sh)) (← look sh)

/-- A part `Part1.lean` in `dir`, made with New Part, its window closed again. -/
def part (dir : System.FilePath) : IO System.FilePath := do
  discard <| named (window dir) .cadNewPart "Part1.lean"
  return dir / "Part1.lean"

/-! ## 1. Own files -/

/-- The files that the user makes here. -/
def made (check : Check) : IO Unit := do
  inFolder fun dir store => do
    let sh ← named (window dir) .cadNewPart "Part1.lean"
    let file := dir / "Part1.lean"
    check "own files: New Part wrote the file, and the trust file itself has no record"
      ((← file.pathExists) && !(← store.pathExists) && sh.st.doc.path == file) (← look sh)
    free check "New Part" sh
    free check "New Part, closed and opened again" (← opened dir file)
    let sh ← saved sh "import CadView\n\n#eval 1\n"
    check "own files: the save wrote the file"
      ((← IO.FS.readFile file) == "import CadView\n\n#eval 1\n") (← look sh)
    free check "saved once more" sh
    let again ← opened dir file
    free check "saved once more, closed and opened again" again
    free check "saved in the second window" (← saved again "#eval 2\n")
    free check "saved in the second window and opened again" (← opened dir file)
    let two := withText again.st "#eval 3\n"
    free check "Save All" (← command { again with st := two } .saveAll)
    free check "Save All, opened again" (← opened dir file)
  inFolder fun dir _ => do
    let sh ← command (window dir) .newFile
    let sh ← named { sh with st := withText sh.st "#eval 1\n" } .save "notes/New.lean"
    check "own files: a save into a folder that is not there writes nothing"
      (!(← (dir / "notes" / "New.lean").pathExists) && (← Trust.ownEntries).isEmpty) (← look sh)
    let sh ← named sh .save "New.lean"
    check "own files: New File is written by its save" (sh.st.doc.path == dir / "New.lean" &&
      !sh.st.doc.dirty) (← look sh)
    free check "New File and its save" sh
    free check "New File and its save, opened again" (← opened dir (dir / "New.lean"))
  inFolder fun dir _ => do
    discard <| answered (window dir) #[.io (.createFile (dir / "Tree.lean"))]
    free check "New File of the Explorer" (← opened dir (dir / "Tree.lean"))
    IO.FS.writeFile (dir / "There.lean") ""
    discard <| answered (window dir) #[.io (.createFile (dir / "There.lean"))]
    questioned check "New File of the Explorer where a file is" (← opened dir (dir / "There.lean"))

/-! ## 2. Files of somebody else -/

/-- What another program did to the file while the app was closed. -/
def changed (check : Check) : IO Unit := do
  inFolder fun dir _ => do
    let file ← part dir
    let own ← IO.FS.readFile file
    IO.FS.writeFile file (own ++ "#eval 1\n")
    let sh ← opened dir file
    questioned check "changed while the app was closed" sh
    let sh ← saved { sh with st := sh.st.dialogClose } "#eval 2\n"
    check "own files: a save does not make a foreign text an own one"
      ((← IO.FS.readFile file) == "#eval 2\n" && !(← runs sh)) (← look sh)
    questioned check "a foreign text that was saved here, opened again" (← opened dir file)
    IO.FS.writeFile file own
    free check "the recorded text is back" (← opened dir file)
  inFolder fun dir _ => do
    let file ← part dir
    IO.FS.writeFile (dir / "Other.lean") "#eval 1\n"
    IO.FS.rename (dir / "Other.lean") file
    questioned check "replaced by another file" (← opened dir file)
  inFolder fun dir _ => do
    let file ← part dir
    IO.FS.writeFile (dir / "Other.lean") (← IO.FS.readFile file)
    questioned check "a copy under another name" (← opened dir (dir / "Other.lean"))
    IO.FS.removeFile file
    linkTo "Other.lean" file
    questioned check "replaced by a link to that copy" (← opened dir file)
  inFolder fun dir _ => do
    -- the file changes while it is open: the next look at the disk reads it
    let file ← part dir
    let sh ← opened dir file
    IO.FS.writeFile file "#eval 1\n"
    check "own files: changed while it is open, nothing runs from then on" (!(← runs sh))
      (← look sh)
    let sh ← answered sh #[.checkDisk true false]
    check "own files: the text that was read then does not run either"
      (sh.st.buf.lines[0]! == "#eval 1" && !(← runs sh)) (← look sh)
    let sh ← saved sh "#eval 2\n"
    check "own files: nor after a save" (!(← runs sh)) (← look sh)

/-! ## 3. What would run with it -/

/-- A lakefile above the file, links, and imports of files next to it. -/
def company (check : Check) : IO Unit := do
  inFolder fun dir _ => do
    let file ← part dir
    IO.FS.writeFile (dir / "lakefile.lean") "import Lake\nopen Lake DSL\npackage p\n"
    let sh ← opened dir file
    questioned check "a lakefile beside it" sh
    check "own files: the question is about the project"
      (sh.st.trust.prompting.any fun t => t.kind == .lakeRoot && t.path == dir.toString) (← look sh)
    IO.FS.removeFile (dir / "lakefile.lean")
    free check "the lakefile is gone" (← opened dir file)
  inFolder fun dir _ => do
    let file ← part dir
    let proj := dir / "proj"
    IO.FS.createDirAll proj
    IO.FS.writeFile (proj / "lakefile.toml") "name = \"proj\"\n"
    linkTo "../Part1.lean" (proj / "Way.lean")
    questioned check "through a link in a project" (← opened dir (proj / "Way.lean"))
    let inside := (← named (window proj) .cadNewPart "In.lean").st
    check "own files: New Part in a project that is not trusted: the question comes"
      (!inside.trust.prompting.isEmpty) s!"{repr inside.trust.prompting}"
    linkTo "proj/In.lean" (dir / "Out.lean")
    questioned check "through a link from outside into a project" (← opened dir (dir / "Out.lean"))
    linkTo "Part1.lean" (dir / "Same.lean")
    free check "through a link next to it" (← opened dir (dir / "Same.lean"))
    check "own files: the file itself still runs" (← runs (← opened dir file)) ""
  inFolder fun dir _ => do
    let file ← part dir
    let sh ← opened dir file
    IO.FS.writeFile (dir / "Helper.lean") "#eval 1\n"
    free check "a file beside it that it does not import" (← opened dir file)
    let sh ← saved sh "import CadView\nimport Helper\n"
    check "own files: an import of a file beside it, saved: nothing runs" (!(← runs sh)) (← look sh)
    questioned check "an import of a file beside it" (← opened dir file)
    IO.FS.removeFile (dir / "Helper.lean")
    IO.FS.writeFile (dir / "CadView.olean") ""
    questioned check "a compiled file beside it with the name of an import" (← opened dir file)
    IO.FS.removeFile (dir / "CadView.olean")
    free check "nothing beside it with the name of an import" (← opened dir file)

/-! ## 4. The user's word -/

/-- Stop Trusting, Stay restricted, and a store that is not there. -/
def word (check : Check) : IO Unit := do
  inFolder fun dir _ => do
    let file ← part dir
    let sh ← opened dir file
    let covers := sh.st.trust.subjects.flatMap (·.records)
    check "own files: Manage Trust names the file as what Stop Trusting takes back"
      (covers == #[file.toString]) s!"{covers}"
    let sh ← answered sh #[.io (.revokeTrust covers)]
    check "own files: Stop Trusting takes it back" (!(← runs sh) && (← Trust.ownEntries).isEmpty)
      (← look sh)
    questioned check "after Stop Trusting" (← opened dir file)
  inFolder fun dir _ => do
    let file ← part dir
    check "own files: Stop Trusting of the folder" (← Trust.revoke dir) ""
    questioned check "after Stop Trusting of its folder" (← opened dir file)
  inFolder fun dir store => do
    let file := dir / "Part1.lean"
    IO.FS.writeFile file "#eval 1\n"
    let sh ← opened dir file
    discard <| answered sh #[.io (.rememberRestricted #[file.toString])]
    let sh ← opened dir file
    check "own files: a foreign file that stays restricted" (!asks sh && !(← runs sh)) (← look sh)
    IO.FS.removeFile file
    let sh ← named (window dir) .cadNewPart file.toString
    free check "New Part where a restricted file was" sh
    IO.FS.writeFile (store.toString ++ ".restricted") s!"{file}\n"
    let sh ← opened dir file
    check "own files: a remembered Stay restricted counts more than the record" (!(← runs sh))
      (← look sh)
  inFolder fun dir _ => withMode (.store none) do
    let sh ← named (window dir) .cadNewPart "Part1.lean"
    questioned check "with no store" sh

/-! ## 5. The text of the tab -/

/-- Runs `act` with a recovery folder of its own. -/
def withCopies (act : IO Unit) : IO Unit := withTempDir fun tmp => do
  let ref := Ideil.Project.Recovery.dirOverride
  let before ← ref.get
  ref.set (some (tmp / "recover"))
  try act finally
    ref.set before
    Ideil.Project.Recovery.startOver

/-- `sh` with the text `t` that is not saved. The app writes its recovery copy, and its window ends
without a save. -/
def ended (sh : Shell) (t : String) : IO Unit := do
  let sh := { sh with st := withText sh.st.dialogClose t }
  for w in ← wantedCopies sh.st do writeCopyLater w
  waitRecoveryWrites
  Ideil.Project.Recovery.startOver

/-- A new window on `root` as the next start makes it, with the recovery copies of the folder. The
last tab that they gave is the active one. -/
def started (root : System.FilePath) : IO Shell := do
  let (items, bad) ← Ideil.Project.Recovery.loadFor root.toString
  let sh := window root
  let st := (sh.st.applyBackups items bad).dialogClose
  event { sh with st := (st.switchTab (st.docs.size - 1)).1 } (.tick 1000)

/-- A text of somebody else. -/
def foreign : String := "#eval 6 * 7 -- of somebody else"

/-- The disk has the recorded text, and the tab has one that came from somewhere else. -/
def tabs (check : Check) : IO Unit := do
  for menu in [true, false] do
    let how := if menu then "Restore from Recovery Copy" else "the next start"
    inFolder fun dir _ => withCopies do
      let file ← part dir
      let own ← IO.FS.readFile file
      IO.FS.writeFile file foreign
      ended (← opened dir file) (foreign ++ " and more")
      IO.FS.writeFile file own
      let sh ← if menu then do
          let sh ← opened dir file
          check "own files: the recorded text runs before a copy is restored" (← runs sh)
            (← look sh)
          command { sh with st := sh.st.dialogClose } .restoreRecovery
        else started dir
      check s!"own files: {how}: a foreign text over the recorded one does not run"
        (sh.st.buf.lines == #[foreign ++ " and more"] && !(← runs sh)) (← look sh)
      let sh ← command { sh with st := sh.st.dialogClose } .save
      -- (the file changed after the copy: the next start says so, and `Overwrite` saves over it)
      let sh ← if !sh.st.doc.dirty then pure sh
        else
          let (st, cs) := State.dialogRun Command.run sh.st .overwrite
          answered { sh with st } cs
      check s!"own files: {how}: nor after its save"
        ((← IO.FS.readFile file).startsWith foreign && !(← runs sh)) (← look sh)
      questioned check s!"{how}, saved, opened again" (← opened dir file)
    inFolder fun dir _ => withCopies do
      let file ← part dir
      ended (← opened dir file) "#eval 1"
      let sh ← if menu then do command (← opened dir file) .restoreRecovery else started dir
      check s!"own files: {how}: the user's own text runs"
        (sh.st.buf.lines == #["#eval 1"] && (← runs sh)) (← look sh)
      free check s!"{how}: the user's own text, saved" (← command sh .save)
      free check s!"{how}: the user's own text, saved, opened again" (← opened dir file)
  inFolder fun dir _ => withCopies do
    let file ← part dir
    let sh ← opened dir file
    let some w := (← wantedCopies (withText sh.st "#eval 1"))[0]?
      | check "own files: an edited file has a copy" false ""; return
    check "own files: a copy has the digest of its file"
      (w.head.digest == some (Ideil.Rt.sha256Bytes (← IO.FS.readBinFile file))) s!"{repr w.head}"
    let old := { w.head with digest := none, text := "#eval 1\n" }
    let sh ← event sh (.app (.recoveryImage file old))
    check "own files: a copy without a digest does not count as own"
      (sh.st.buf.lines == #["#eval 1"] && !(← runs sh)) (← look sh)
    let whole := { w.head with text := "#eval 1\n" }
    let odd := Backup.ofText (whole.encode.replace "digest = " "digest = X")
    check "own files: a digest that is no sha256 reads as none"
      (whole.digest.isSome && odd.toOption == some { whole with digest := none }) s!"{repr odd}"
  -- two copies of one file: the older one opens as a document without a name
  inFolder fun dir _ => withCopies do
    let file ← part dir
    IO.FS.writeFile file foreign
    ended (← opened dir file) (foreign ++ " 1")
    ended (← opened dir file) (foreign ++ " 2")
    let sh ← started dir
    let ofForeign (d : EditorDoc) := d.isUntitled && d.buf.lines.any (·.startsWith foreign)
    let some i := sh.st.docs.findIdx? ofForeign
      | check "own files: the older of two copies has a tab" false (← look sh); return
    let sh := { sh with st := (sh.st.dialogClose.switchTab i).1 }
    check "own files: the copy of that tab has its origin too"
      ((← wantedCopies sh.st).all (·.head.place.isSome)) ""
    let sh ← named sh .save "Kept.lean"
    check "own files: a foreign text saved as a new file is not the user's own"
      ((← (dir / "Kept.lean").pathExists) && !(← runs sh)) (← look sh)
    questioned check "that new file, opened again" (← opened dir (dir / "Kept.lean"))
  -- the tab stays open
  inFolder fun dir _ => do
    let file ← part dir
    let own ← IO.FS.readFile file
    IO.FS.writeFile file foreign
    let sh ← opened dir file
    let sh := { sh with st := withText sh.st.dialogClose (foreign ++ " and more") }
    IO.FS.writeFile file own
    check "own files: a foreign text that is edited, and the recorded one is back: nothing runs"
      (!(← runs sh)) (← look sh)
    let sh ← answered sh #[.checkDisk true false]
    check "own files: nor after a look at the disk"
      (sh.st.buf.lines == #[foreign ++ " and more"] && !(← runs sh)) (← look sh)
    let sh ← command sh .save
    let (st, cs) := sh.st.dialogRun Command.run .overwrite
    let sh ← answered { sh with st } cs
    check "own files: nor when it overwrites the file"
      ((← IO.FS.readFile file).startsWith foreign && !(← runs sh)) (← look sh)
    questioned check "a foreign text that overwrote the recorded one" (← opened dir file)
  -- an engine keeps the origin of the text that it got before a save
  inFolder fun dir _ => do
    let file ← part dir
    let sh ← opened dir file
    let before := sh.st.doc.readAt
    let sh ← saved sh "#eval 1\n"
    let runs' : IO Bool := return (← Trust.forText file before) == .trusted
    check "own files: an engine that has the text before a save goes on"
      (before != sh.st.doc.readAt && (← runs')) s!"{before}"
    discard <| Trust.revoke file
    check "own files: and not after Stop Trusting" (!(← runs')) ""
    discard <| named (window dir) .cadNewPart "Part2.lean"
    check "own files: nor when another file has a record" (!(← runs')) ""

/-- Undo and Redo bring texts back that the tab had before a save. -/
def history (check : Check) : IO Unit := do
  let back (sh : Shell) (what : String) (t : String) : IO Unit := do
    check s!"own files: {what}: does not run" (sh.st.buf.lines.contains t && !(← runs sh))
      (← look sh)
  -- the user deletes the line of somebody else and saves: the file has the recorded text again
  for c in [Command.undo, Command.redo] do
    inFolder fun dir _ => do
      let how := if c == .undo then "Undo" else "Redo"
      let file ← part dir
      let own ← IO.FS.readFile file
      IO.FS.writeFile file (own ++ foreign ++ "\n")
      let sh ← opened dir file
      let mine := { sh with st := withText sh.st.dialogClose (own.dropEnd 1).toString }
      let sh ← if c == .undo then pure mine else do
        command { mine with st := withText mine.st (own ++ foreign) } .undo
      let sh ← command sh .save
      check s!"own files: before {how}: the file has the recorded text"
        ((← IO.FS.readFile file) == own && !(sh.st.buf.lines.contains foreign)) (← look sh)
      let sh ← command { sh with st := sh.st.dialogClose } c
      back sh s!"{how} to a text of somebody else after a save" foreign
      let sh ← command { sh with st := sh.st.dialogClose } .save
      back sh s!"{how} to a text of somebody else, saved again" foreign
      questioned check s!"{how} to a text of somebody else, saved, opened again" (← opened dir file)
  -- a recovery copy of a text of somebody else, undone, saved, and redone
  inFolder fun dir _ => withCopies do
    let file ← part dir
    let own ← IO.FS.readFile file
    IO.FS.writeFile file foreign
    ended (← opened dir file) (foreign ++ " and more")
    IO.FS.writeFile file own
    let sh ← opened dir file
    let sh ← command { sh with st := sh.st.dialogClose } .restoreRecovery
    let sh ← command { sh with st := sh.st.dialogClose } .undo
    let sh ← command { sh with st := sh.st.dialogClose } .save
    let sh ← command { sh with st := sh.st.dialogClose } .redo
    back sh "a recovery copy, Undo, Save, Redo" (foreign ++ " and more")
    let sh ← command { sh with st := sh.st.dialogClose } .save
    back sh "a recovery copy, Undo, Save, Redo, Save" (foreign ++ " and more")
    questioned check "a recovery copy, Undo, Save, Redo, Save, opened again" (← opened dir file)
  -- the same bytes at a new place (the folder was moved) do not give the digest back
  let origin (p d : String) : Ideil.Core.TextOrigin := { place := p, digest := some d }
  let taken := Ideil.Core.TextOrigin.taken
  check "own files: a tab without a digest gets none from a reading that keeps its history"
    (taken (some { place := "/a" }) (some (origin "/b" "d")) == some { place := "/b" } &&
      taken none (some (origin "/b" "d")) == some { place := "/b" } &&
      taken (some (origin "/a" "d")) (some (origin "/b" "d")) == some (origin "/b" "d")) ""
  -- the user's own texts: Undo and Redo across saves
  inFolder fun dir _ => do
    let file ← part dir
    let mut sh ← opened dir file
    for t in ["#eval 1\n", "#eval 2\n", "#eval 3\n"] do sh ← saved sh t
    for c in [Command.undo, .undo, .undo, .redo, .redo, .save, .undo, .save, .redo] do
      sh ← command sh c
      free check s!"own texts across saves, {c.title}" sh
    free check "own texts across saves, opened again" (← opened dir file)

/-- Records that cannot be read, and a link in their place. -/
def unread (check : Check) : IO Unit := do
  inFolder fun dir store => do
    let file ← part dir
    let own : System.FilePath := store.toString ++ ".own"
    let sh ← opened dir file
    let mode (m : String) : IO Unit := discard <| IO.Process.output
      { cmd := "/bin/chmod", args := #[m, own.toString] }
    mode "000"
    let sh ← answered sh #[.io (.revokeTrust #[file.toString])]
    check "own files: Stop Trusting says that it failed when the record cannot be read"
      (sh.st.message.startsWith "Could not remove the trust") sh.st.message
    if ← own.pathExists then mode "600"
    questioned check "the record could be read again later" (← opened dir file)
  inFolder fun dir store => do
    let file ← part dir
    let own : System.FilePath := store.toString ++ ".own"
    IO.FS.rename own (dir / "other")
    linkTo (dir / "other").toString own
    let text ← IO.FS.readFile (dir / "other")
    questioned check "the record is a link" (← opened dir file)
    discard <| named (window dir) .cadNewPart "Part2.lean"
    check "own files: nothing is written through a link to a record"
      ((← IO.FS.readFile (dir / "other")) == text) ""

/-! ## 6. The record -/

/-- The lines of the record. -/
def lines (check : Check) : IO Unit := do
  let d (c : Char) : String := "".pushn c 64
  let a : OwnFile := { path := "/w/a b.lean", digest := d 'a' }
  let b : OwnFile := { path := "/w/b.lean", digest := d 'b' }
  let text := Ideil.UI.OwnFiles.add (Ideil.UI.OwnFiles.add "" a) b
  let parse := Ideil.UI.OwnFiles.parse
  check "own files: a record reads back as itself, also with a blank in the name"
    (parse text == #[a, b]) text.quote
  check "own files: a path with a line break, a blank at its end or no root has no record"
    (#["/w/a\n/w/b.lean", "/w/b ", "w/b.lean", "/w/"].all fun p =>
      Ideil.UI.OwnFiles.add "" { a with path := p } == "") ""
  check "own files: a line without a whole sha256 is none"
    ((parse s!"{(d 'a').drop 1} /w/b.lean\n /w/b.lean\n/w/b.lean\n{d 'G'} /w/b.lean\n").isEmpty &&
      !Ideil.UI.OwnFiles.holds #[{ b with digest := "" }] b.path "") ""
  let new := { a with digest := d 'c' }
  check "own files: while a file is written both texts count, then only the new one"
    (parse (Ideil.UI.OwnFiles.add text new) == #[a, b, new] &&
      parse (Ideil.UI.OwnFiles.only (Ideil.UI.OwnFiles.add text new) new) == #[b, new]) ""
  check "own files: a folder is forgotten with its files, and not a sibling"
    (parse (Ideil.UI.OwnFiles.forget text "/w") == #[] &&
      parse (Ideil.UI.OwnFiles.forget text "/w/b") == #[a, b]) ""
  let many := (List.range (Ideil.UI.OwnFiles.maxLines + 5)).foldl
    (fun rs i => rs.push { a with path := s!"/w/{i}" }) #[]
  check "own files: the record keeps the newest files"
    ((parse (Ideil.UI.OwnFiles.render many)).size == Ideil.UI.OwnFiles.maxLines &&
      (parse (Ideil.UI.OwnFiles.render many)).back? == many.back?) ""
  inFolder fun dir store => do
    let file ← part dir
    let own : System.FilePath := store.toString ++ ".own"
    let text ← IO.FS.readFile own
    IO.FS.writeFile own (text.replace "Part1" "Part2")
    questioned check "a record of another path" (← opened dir file)
    IO.FS.removeFile own
    questioned check "no record" (← opened dir file)
    linkTo store.toString own
    IO.FS.writeFile store text
    questioned check "a record that is the trust file under another name" (← opened dir file)

/-- Runs the checks of this module, reporting each through `check`. -/
def run (check : Check) : IO Unit := do
  lines check
  made check
  changed check
  company check
  word check
  tabs check
  history check
  unread check

end LeanTests.OwnFiles
