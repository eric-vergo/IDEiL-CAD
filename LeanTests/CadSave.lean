/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.App.Commands
import LeanTests.PixelHitPath
import LeanTests.Support.TempDir

/-!
# Saving a part while its picture has the keyboard

The CAD layout shows one part twice: its text and its picture. The checks edit a file on the disk,
give the keyboard to the picture, to a row's header or to a form, and then save as a user does,
through the reducer and the shell: the file has the text, no message says that the picture is no
file, and the keyboard stays where it was. The same for the first save of a new part, a file that
another program changed, the question before a part closes, and the export.
-/

namespace LeanTests.CadSave

open Ideil.Core Ideil.Term Ideil.UI
open LeanTests.Support (Check withTempDir)

/-- What the parts begin with. -/
def lines : String := "import CadView\n\nopen LeanKernel Solid\n\ndef base : Res Solid := \
  .ok (block (vec 0 0 0) (vec 4 2 1))\n\n#cad base\n"

/-- `sh` after the commands `cs` of the reducer. Jobs in the background are left alone. -/
def ran (sh : Shell) (cs : Array Cmd) : IO Shell := do
  let sh ← runCmds {} {} sh cs
  return { sh with st := PixelHitPath.settle sh.st }

/-- `sh` after the event `e`. -/
def event (sh : Shell) (e : Event) : IO Shell := do
  let (st, cs) := update sh.st e
  ran { sh with st } cs

/-- `sh` after the command `c`. -/
def command (sh : Shell) (c : Command) : IO Shell := do
  let (st, cs) := c.run sh.st
  ran { sh with st } cs

/-- `sh` after the button `a` of the open dialog. -/
def answer (sh : Shell) (a : DialogAction) : IO Shell := do
  let (st, cs) := sh.st.dialogRun Command.run a
  ran { sh with st } cs

/-- The key of Save. -/
def saveKey : Event := .key (.ctrl 's') { ctrl := true, cmd := true }

/-- A window in the CAD layout on the file `file`, whose text the user changed by an `x` in front.
The text has the keyboard. -/
def edited (file : System.FilePath) : IO Shell := do
  let s := PixelHitPath.scene 1440 900 #["/w/notes.md"]
  let s := { s with isGui := true }
  let sh ← ran { st := s } #[.openFile file]
  let sh ← command sh .cadLayout
  let sh := { sh with st := sh.st.setBuf (sh.st.buf.setCursor ⟨0, 0⟩) }
  -- (typed text goes into the code of a row that is open)
  let sh ← command sh .unfoldAll
  let sh ← event sh (.key .enter {})
  event sh (.key (.char 'x') {})

/-- The text beside or in the focused column. -/
def text (sh : Shell) : EditorDoc := (Ribbon.text? sh.st).getD default

/-- What a check says when it fails. -/
def look (sh : Shell) : String :=
  s!"focus {sh.st.activeGroup}, {sh.st.cur.doc.path}, message {sh.st.message.quote}, dirty \
    {(text sh).doc.dirty}, dialog {repr (sh.st.dialog?.map (·.title))}"

/-- True if the file `file` has the text of the part, which is saved, and nothing was refused. -/
def isSaved (sh : Shell) (file : System.FilePath) : IO Bool := do
  let t := text sh
  let refused := (sh.st.message.splitOn "Not saved").length > 1 ||
    (sh.st.message.splitOn "not a file").length > 1
  return !refused && !t.doc.dirty && t.doc.path == file && (← IO.FS.readFile file) == "x" ++ lines

/-- Runs `act` on a file with a part. -/
def withPart (act : System.FilePath → IO Unit) : IO Unit :=
  withTempDir fun dir => do
    let file := (← IO.FS.realPath dir) / "Part1.lean"
    IO.FS.writeFile file lines
    act file

/-- The save itself. -/
def saving (check : Check) : IO Unit := do
  withPart fun file => do
    let sh ← edited file
    check "cad save: the change is in the text and not on the disk yet"
      ((text sh).doc.dirty && (← IO.FS.readFile file) == lines) (look sh)
    let sh ← command sh .focusGroup2
    check "cad save: the picture has the keyboard" sh.st.cur.kind.isCad (look sh)
    let sh ← event sh saveKey
    check "cad save: the key of Save in the picture saves the part, and the picture keeps the \
      keyboard" ((← isSaved sh file) && sh.st.cur.kind.isCad) (look sh)
  withPart fun file => do
    let sh ← command (← edited file) .foldAll
    let sh ← event sh saveKey
    check "cad save: the key of Save on a closed row saves the part" (← isSaved sh file) (look sh)
  for picture in [false, true] do
    withPart fun file => do
      let sh ← edited file
      let sh ← if picture then command sh .focusGroup2 else pure sh
      let some op := Ideil.Core.Cad.Ops.find? "cylinder"
        | check "cad save: the operation of a cylinder" false ""
      let sh := { sh with st := PixelHitPath.settle (sh.st.openForm (Form.ofOp op) file).1 }
      check "cad save: a form is open" sh.st.form?.isSome (look sh)
      let sh ← event sh saveKey
      check s!"cad save: the key of Save in a form (picture: {picture}) saves the part, and the \
        form stays" ((← isSaved sh file) && sh.st.form?.isSome) (look sh)

/-- A new part that has no file yet, and a file that changed outside. -/
def naming (check : Check) : IO Unit := do
  withPart fun file => do
    let sh ← edited file
    let named := (file.parent.getD ".") / "Second.lean"
    -- the same text as a tab without a name
    let sh := { sh with st := sh.st.modifyDoc fun d => { d.detachFile with untitled := true } }
    let sh ← command sh .focusGroup2
    let sh ← command sh .save
    let asked := match sh.st.overlay with | some (.quickPick _) => true | _ => false
    check "cad save: a part without a name asks for it from the picture" asked (look sh)
    let sh := { sh with st := sh.st.dialogClose }
    let sh ← ran sh #[.saveAs named .absent]
    check "cad save: Save As from the picture writes the text under the name"
      ((← named.pathExists) && !(text sh).untitled && (← isSaved sh named) &&
        sh.st.cur.kind.isCad) (look sh)
  for overwrite in [true, false] do
    withPart fun file => do
      let sh ← command (← edited file) .focusGroup2
      IO.FS.writeFile file "someone else\n"
      let sh ← event sh saveKey
      check "cad save: a file that changed outside is asked about, not overwritten"
        (sh.st.dialog?.isSome && (← IO.FS.readFile file) == "someone else\n") (look sh)
      let sh ← answer sh (if overwrite then .overwrite else .revert)
      if overwrite then
        check "cad save: Overwrite from the picture writes the text" (← isSaved sh file) (look sh)
      else
        check "cad save: Revert from the picture takes the file's text"
          ((text sh).buf.lines[0]! == "someone else" && !(text sh).doc.dirty &&
            (← IO.FS.readFile file) == "someone else\n") (look sh)

/-- The questions before the part or the window closes, and the export. -/
def leaving (check : Check) : IO Unit := do
  withPart fun file => do
    let sh ← command (← edited file) .focusGroup2
    let sh ← command sh .closeTab
    check "cad save: Close Tab in the picture asks about the part with its name"
      (sh.st.dialog?.any fun d =>
        ((" ".intercalate (d.title :: d.body.toList)).splitOn "Part1.lean").length > 1) (look sh)
    let sh ← answer sh .save
    check "cad save: Save in that question writes the part and closes it"
      ((← IO.FS.readFile file) == "x" ++ lines &&
        !sh.st.allDocs.any (·.doc.path == file)) (look sh)
  withPart fun file => do
    let sh ← command (← edited file) .focusGroup2
    let sh ← command sh .quit
    check "cad save: Quit in the picture asks about the part" sh.st.dialog?.isSome (look sh)
    let sh ← answer sh .saveAll
    check "cad save: Save All in that question writes the part"
      ((← IO.FS.readFile file) == "x" ++ lines) (look sh)
  withPart fun file => do
    for beside in [false, true] do
      let sh ← edited file
      let sh ← if beside then command sh .focusGroup2 else pure sh
      let src := (Ribbon.picture? sh.st).isSome
      let st := sh.st.modifyCad file fun p =>
        { p with
          solids := #[{ decl := `base }], listed := some p.version, pick := some `base
          dueAt := none, dueGen := none
          scene := some { id := 1, version := p.version, decl := `base, scene := {} } }
      let sh ← command { sh with st := PixelHitPath.settle st } .cadExportStep
      let (folder, name) := match sh.st.form? with
        | some f => (f.values.text "folder", f.values.text "name")
        | none => ("", "")
      check s!"cad save: Export STEP (picture: {beside}) offers the folder and the name of the part"
        (src && some name == file.fileStem && some folder == file.parent.map (·.toString))
        s!"{folder} {name} {look sh}"

/-- Runs the checks of this module, reporting each through `check`. -/
def run (check : Check) : IO Unit := do
  saving check
  naming check
  leaving check

end LeanTests.CadSave
