/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import IdeilGui.Menu
import LeanTests.CadSave
import LeanTests.EditDiff
import LeanTests.PaneScroll

/-!
# A question about unsaved work is not answered by asking again

IDEiL asks before it closes a tab with unsaved work, before it quits, and before a save writes over
a file that it does not know. A person presses a key two times or holds it, and clicks two times.
None of that may lose the work. The tests press the keys as a user does, on files on the disk:

* **again**: with each question open, each key, click and request that asks again comes once and
  forty times. The text stays in its tab, the files stay as they are, and nothing quits;
* **answers**: the buttons, Enter and Esc still answer, and another command closes the question
  without an answer;
* **behind**: a job that closes tabs behind the question, or puts another dialog in its place, does
  not change what the answer is about;
* **random**: random runs of all of these never lose the text.
-/

namespace LeanTests.UnsavedQuestions

open Ideil.Core Ideil.Term Ideil.UI
open LeanTests.Support (Check withTempDir)
open LeanTests.CadSave (event answer command ran)

/-- The text that the user typed in front of the file, which must not be lost. -/
def mine : String := "mine "

/-- A key with Command held, as the menu bar and the window give it. -/
def cmdKey (c : Char) : Event := .key (.ctrl c) { ctrl := true, cmd := true }

/-- `sh` after the events `es`. -/
def events (sh : Shell) (es : List Event) : IO Shell := es.foldlM event sh

/-- A left press and its release in the middle of the target `name`. -/
def click (sh : Shell) (name : String) (clicks : Nat := 1) : IO Shell := do
  let some r := PxTargets.find? sh.st name | return sh
  let m := PaneScroll.at_ sh.st .press (r.x + r.w / 2) (r.y + r.h / 2)
  events sh [.mouse { m with clicks }, .mouse { m with kind := .release, clicks }]

/-- A window with the files `a.lean`, `b.lean` and `c.lean` of the folder `dir`. The user typed
`mine` into `b.lean`, which is the active tab. With `copies`, a quit keeps recovery copies. -/
def window (dir : System.FilePath) (copies : Bool := false) : IO Shell := do
  for n in ["a", "b", "c"] do IO.FS.writeFile (dir / s!"{n}.lean") s!"def {n} := 1\n"
  let s := PixelHitPath.scene 1440 900 #["/w/notes.md"]
  let s := { s with isGui := true, backupsOn := copies }
  let sh ← ran { st := s } (#["a", "b", "c"].map fun n => .openFile (dir / s!"{n}.lean"))
  let i := (sh.st.docs.findIdx? (·.tabName == "b.lean")).getD 0
  let (st, cs) := sh.st.switchTab i
  let sh ← ran { sh with st := { st with focus := .editor } } cs
  events sh (mine.toList.map fun c => .key (.char c) {})

/-- What a check says when it fails. -/
def look (sh : Shell) : String :=
  s!"tabs {sh.st.allDocs.map (·.tabName)}, dialog {repr (sh.st.dialog?.map (·.title))}, mode \
    {repr sh.st.mode}, message {sh.st.message.quote}, quit {sh.quit}"

/-- True if the text of the user is in an open tab, unsaved. -/
def held (sh : Shell) : Bool :=
  sh.st.allDocs.any fun d => d.doc.dirty && (d.buf.lines.getD 0 "").startsWith mine

/-- True if `b.lean` on the disk is what the user opened. -/
def untouched (dir : System.FilePath) : IO Bool :=
  return (← IO.FS.readFile (dir / "b.lean")) == "def b := 1\n"

/-- What asks for a close, a quit or a save, by name: keys, menu items, clicks and the window. -/
def requests : List (String × (Shell → IO Shell)) :=
  [("Cmd-W", (event · (cmdKey 'w'))), ("Cmd-Q", (event · (cmdKey 'q'))),
    ("Cmd-S", (event · (cmdKey 's'))), ("Ctrl-W", (event · (.key (.ctrl 'w') { ctrl := true }))),
    ("the menu's Close Tab", (event · (.app (.command .closeTab)))),
    ("the menu's Quit", (event · (.app (.command .quit)))),
    ("the close button of the window", (event · .closeRequest)),
    ("a click on the × of the tab", (click · "tab.close:b.lean")),
    ("a double click on the × of the tab", fun sh => do
      click (← click sh "tab.close:b.lean") "tab.close:b.lean" 2),
    ("a click on another tab", (click · "tab:a.lean")),
    ("a click in the text", fun sh =>
      let m := PaneScroll.at_ sh.st .press 700 500
      events sh [.mouse m, .mouse { m with kind := .release }]),
    ("a letter", (event · (.key (.char 'd') {})))]

/-- True for the requests that ask IDEiL to quit. -/
def isQuit (name : String) : Bool :=
  ["Cmd-Q", "the menu's Quit", "the close button of the window"].contains name

/-- Each request, once and held, while the question of a close or of a quit is open. -/
def again (check : Check) : IO Unit := withTempDir fun tmp => do
  let dir ← IO.FS.realPath tmp
  for (first, ask) in requests.filter fun (n, _) =>
      ["Cmd-W", "the menu's Close Tab", "a click on the × of the tab", "Cmd-Q",
        "the close button of the window"].contains n do
    let sh ← ask (← window dir)
    check s!"unsaved: {first} asks" (sh.st.dialog?.isSome && held sh && !sh.quit) (look sh)
    for (name, act) in requests do
      -- (Save All is the one answer that a key gives: it loses nothing)
      if isQuit first && name == "Cmd-S" then continue
      for n in [1, 40] do
        let mut t := sh
        for _ in [0:n] do t ← act t
        check s!"unsaved: {first}, then {name} {n} times: nothing is lost"
          (held t && !t.quit && (← untouched dir) &&
            t.st.docs.size == sh.st.docs.size) (look t)
        -- a request to close or a click leaves the question as it is
        unless isQuit name do
          check s!"unsaved: {first}, then {name} {n} times: the question stays"
            (t.st.dialog?.map (·.body) == sh.st.dialog?.map (·.body)) (look t)
  -- with recovery copies, a quit request keeps the work without a question
  for (name, _) in requests.filter (isQuit ·.1) do
    let sh ← event (← window dir (copies := true)) (cmdKey 'w')
    let (st, cs) := match name with
      | "Cmd-Q" => update sh.st (cmdKey 'q')
      | "the menu's Quit" => update sh.st (.app (.command .quit))
      | _ => update sh.st .closeRequest
    check s!"unsaved: with copies, {name} at the question of a close quits and keeps the work"
      (cs.contains .quit && st.quitKeeps && held { sh with st }) (look { sh with st })

/-- A save over a file that changed on the disk, and Save As onto a file that is there. -/
def overFiles (check : Check) : IO Unit := withTempDir fun tmp => do
  let dir ← IO.FS.realPath tmp
  let theirs := "someone else\n"
  let saves : List (String × Event) := [("Cmd-S", cmdKey 's'), ("the menu's Save",
    .app (.command .save)), ("Ctrl-S", .key (.ctrl 's') { ctrl := true })]
  for (name, e) in saves do
    for n in [1, 40] do
      let sh ← window dir
      IO.FS.writeFile (dir / "b.lean") theirs
      let sh ← event sh e
      check s!"unsaved: {name} on a file that changed asks" sh.st.dialog?.isSome (look sh)
      let sh ← events sh (List.replicate n e)
      check s!"unsaved: … and {name} {n} more times writes nothing over it"
        ((← IO.FS.readFile (dir / "b.lean")) == theirs && held sh && sh.st.dialog?.isSome) (look sh)
      -- closed without an answer: the next save asks again
      let sh ← events sh [.key .esc {}, e]
      check s!"unsaved: … nor does {name} after Esc"
        ((← IO.FS.readFile (dir / "b.lean")) == theirs && sh.st.dialog?.isSome) (look sh)
      let sh ← answer sh .overwrite
      check s!"unsaved: … and the button Overwrite writes"
        ((← IO.FS.readFile (dir / "b.lean")) == mine ++ "def b := 1\n" && !held sh) (look sh)
  -- a save that the file system refuses leaves no permission to overwrite behind
  let sh ← window dir
  IO.FS.writeFile (dir / "b.lean") theirs
  let sh ← event sh (cmdKey 's')
  IO.FS.removeFile (dir / "b.lean")
  IO.FS.createDir (dir / "b.lean")
  let sh ← answer sh .overwrite
  IO.FS.removeDir (dir / "b.lean")
  IO.FS.writeFile (dir / "b.lean") theirs
  let sh ← event sh (cmdKey 's')
  check "unsaved: after a save that failed, the next one asks again"
    ((← IO.FS.readFile (dir / "b.lean")) == theirs && held sh) (look sh)
  -- Save As
  let other := dir / "d.lean"
  IO.FS.writeFile other "def d := 1\n"
  let sh ← window dir
  let sh := { sh with st := sh.st.modifyDoc fun d => { d.detachFile with untitled := true } }
  let sh ← ran sh #[.saveAs other .absent]
  check "unsaved: Save As onto a file that is there asks" sh.st.dialog?.isSome (look sh)
  let sh ← events sh (List.replicate 40 (cmdKey 's'))
  let sh ← events sh (List.replicate 40 (.key .enter {}))
  check "unsaved: … and neither Cmd-S nor Enter replaces the file"
    ((← IO.FS.readFile other) == "def d := 1\n" && held sh) (look sh)

/-- The answers. -/
def answers (check : Check) : IO Unit := withTempDir fun tmp => do
  let dir ← IO.FS.realPath tmp
  let asked := do event (← window dir) (cmdKey 'w')
  let sh ← events (← asked) [.key .esc {}]
  check "unsaved: Esc keeps the tab" (held sh && sh.st.dialog?.isNone && sh.st.mode == .normal)
    (look sh)
  let sh ← events (← asked) [.key .tab {}, .key .enter {}]
  check "unsaved: Tab and Enter discard, and close that tab alone"
    (!held sh && sh.st.docs.size == 3 && (← untouched dir) &&
      !sh.st.docs.any (·.tabName == "b.lean")) (look sh)
  let sh ← click (← asked) "dialog.button:Discard"
  check "unsaved: a click on Discard does the same"
    (!held sh && sh.st.docs.size == 3 && (← untouched dir)) (look sh)
  let sh ← events (← asked) [.app (.command .toggleSidebar)]
  check "unsaved: another command of the menu closes the question without an answer"
    (held sh && sh.st.dialog?.isNone && sh.st.mode == .normal) (look sh)
  let sh ← events (← asked) [.key .enter {}]
  check "unsaved: Enter saves and closes"
    ((← IO.FS.readFile (dir / "b.lean")) == mine ++ "def b := 1\n" && sh.st.docs.size == 3)
    (look sh)
  let msg := ((← asked).st.message)
  check "unsaved: the message line names Enter, Tab and Esc"
    (msg == "Unsaved changes in b.lean. Enter saves, Tab and Enter discard, Esc cancels") msg

/-- What happens behind an open question. -/
def behind (check : Check) : IO Unit := withTempDir fun tmp => do
  let dir ← IO.FS.realPath tmp
  let gone (n : String) : Event := .app (.pathDeleted (dir / s!"{n}.lean") true)
  -- a tab before it goes away: the question is still about `b.lean`
  let sh ← events (← window dir) [cmdKey 'w', gone "a"]
  check "unsaved: a tab before it closes: the question stays"
    (held sh && sh.st.dialog?.isSome && sh.st.mode matches .confirmClose _) (look sh)
  let sh ← events sh [.key .tab {}, .key .enter {}]
  check "unsaved: … and Discard closes the tab that it named"
    (!sh.quit && sh.st.docs.any (·.tabName == "c.lean") &&
      !sh.st.docs.any (·.tabName == "b.lean")) (look sh)
  -- its own tab goes away: the question goes with it, and no answer quits
  let sh ← events (← window dir) [cmdKey 'w', gone "b", .key .tab {}, .key .enter {}]
  check "unsaved: the question goes away with its tab" (sh.st.dialog?.isNone && !sh.quit) (look sh)
  -- a quit question stays one
  let sh ← events (← window dir) [cmdKey 'q', gone "a", cmdKey 'q']
  check "unsaved: a quit question stays one when a tab closes behind it"
    (sh.st.quitDialogOpen && held sh && !sh.quit) (look sh)
  -- another dialog in its place
  let sh ← events (← window dir) [cmdKey 'w', .app (.pathTrashFailed (dir / "c.lean") "no Trash")]
  check "unsaved: a dialog that comes over the question has its own meaning"
    (sh.st.mode == .normal && sh.st.dialog?.any (·.title == "Delete")) (look sh)
  let sh ← events sh [cmdKey 'w', cmdKey 'w', .key .enter {}]
  check "unsaved: … and Cmd-W there does nothing" (held sh && sh.st.docs.size == 4) (look sh)
  let (st, cs) := { sh.st with mode := .normal }.dialogRun Command.run .discard
  check "unsaved: Discard without a question discards nothing"
    (cs.isEmpty && held { sh with st }) s!"{repr cs}"

/-- The same in the CAD layout, with a form open: its values are not written yet. -/
def withForm (check : Check) : IO Unit := CadSave.withPart fun file => do
  let sh ← CadSave.edited file
  let some op := Ideil.Core.Cad.Ops.find? "cylinder"
    | check "unsaved: the operation of a cylinder" false ""
  let sh := { sh with st := PixelHitPath.settle (sh.st.openForm (Form.ofOp op) file).1 }
  let sh ← event sh (.key (.char '2') {})
  let kept (t : Shell) : Bool := (CadSave.text t).doc.dirty && !t.quit &&
    (CadSave.text t).buf.lines.getD 0 "" == "ximport CadView"
  check "unsaved: a form is open over the unsaved part" (sh.st.form?.isSome && kept sh)
    (CadSave.look sh)
  for (name, e) in [("Cmd-W", cmdKey 'w'), ("the menu's Close Tab", .app (.command .closeTab)),
      ("Cmd-Q", cmdKey 'q'), ("the close button of the window", Event.closeRequest)] do
    for n in [2, 40] do
      let t ← events sh (List.replicate n e)
      check s!"unsaved: with a form open, {name} {n} times loses nothing"
        (kept t && (← IO.FS.readFile file) == CadSave.lines) (CadSave.look t)

/-- Random requests and answers other than Discard and Save: the text is always in its tab. -/
def random (check : Check) (seed : UInt64) (runs : Nat) : IO Unit := withTempDir fun tmp => do
  let dir ← IO.FS.realPath tmp
  let keys : List (String × (Shell → IO Shell)) := requests.filter (·.1 != "Cmd-S") ++
    [("Esc", (event · (.key .esc {}))),
      ("a deleted file", (event · (.app (.pathDeleted (dir / "a.lean") true)))),
      ("another dialog", (event · (.app (.pathTrashFailed (dir / "c.lean") "no Trash"))))]
  let mut g : EditDiff.Rng := ⟨seed⟩
  let mut bad : Option String := none
  let start ← window dir
  for run in [0:runs] do
    let mut sh := start
    let mut said : Array String := #[]
    for _ in [0:12] do
      let (g', k) := g.below keys.length
      g := g'
      let some (name, act) := keys[k]? | continue
      said := said.push name
      sh ← act sh
      if !(held sh) || sh.quit then
        bad := some s!"run {run}: {said}: {look sh}"; break
    if bad.isSome then break
  check s!"unsaved: {runs} random runs lose nothing" (bad.isNone && (← untouched dir))
    (bad.getD "")

/-- Every check of this module. -/
def run (check : Check) : IO Unit := do
  again check
  overFiles check
  answers check
  behind check
  withForm check
  random check 20261225 60

end LeanTests.UnsavedQuestions
