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
5. **The record** (`lines`): its lines, and what a tampered one says.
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

/-- `sh` after the answer `name` to the question for a path that `c` asks. -/
def named (sh : Shell) (c : Command) (name : String) : IO Shell := do
  let sh ← command sh c
  let sh := { sh with st := { sh.st with overlay := match sh.st.overlay with
    | some (.quickPick q) => some (.quickPick { q with query := name })
    | o => o } }
  event sh (.key .enter)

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

/-! ## 5. The record -/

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

end LeanTests.OwnFiles
