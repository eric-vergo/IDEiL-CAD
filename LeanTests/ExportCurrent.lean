/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import LeanTests.CadPrint
import LeanTests.CadPreview

/-!
# An export is of one text, one session and one request

Run from `LeanTests/StubUnits.lean` (alone: `IDEIL_TEST_UNITS=LeanTests.ExportCurrent.run`). Each
case runs for Export STEP and for Export for Printing.

* `edited`: an edit while the files are made, while the question is open, and after Write; a late
  answer beside a newer request; another session.
* `bodies`: a body that was ticked is gone or has another name, one is new, one is hidden, and there
  is no picture.
* `written`: the same through the shell, with a real session whose worker is a stand-in and files on
  the disk.
* `progress`: a feature that times out, Cancel followed by another OK, and a Write queued while
  the form of a cylinder asks for a preview. Each successful export reaches the file on the disk.
-/

namespace LeanTests.ExportCurrent

open Ideil.Core Ideil.Term
open Ideil.UI
open Ideil.Engine Ideil.Engine.Protocol
open LeanTests.CadPrint (window on write)
open LeanTests.Support (Check)

/-- The document of `CadPrint.window`. -/
def src : System.FilePath := "/w/a.lean"

/-- The two commands, with the word for each check. -/
def commands : List (String × Command) :=
  [("step", .cadExportStep), ("3mf", .cadExportPrint)]

/-- True when `t` has the words `w`. -/
def has (t w : String) : Bool := (t.splitOn w).length > 1

/-- The view. -/
def pane (s : State) : Cad.Pane := ((s.allDocs.find? (·.kind.isCad)).map (·.cad)).getD {}

/-- What the form says. -/
def line (s : State) : String := (s.form?.map (·.status.say)).getD "no form"

/-- What the open dialog says, empty without one. -/
def dialog (s : State) : String :=
  (s.dialog?.map fun d => "\n".intercalate (d.title :: d.body.toList)).getD ""

/-- The words that the user has before them. -/
def told (s : State) : String := s!"[{line s}] [{dialog s}] [{s.message}]"

/-- True when the open dialog has a button that writes files. -/
def offers (s : State) : Bool :=
  s.dialog?.any fun d => d.buttons.any fun (_, a) => a matches .printSave ..

/-- The job that the view asks its worker for. -/
def job? (s : State) : Option Cad.PrintJob :=
  match (pane s).next? with
  | some (.print _ j) => some j
  | _ => none

/-- True when the view asks for files to be written. -/
def saves (s : State) : Bool := (pane s).next? matches some (.printSave ..)

/-- The shell sends what the view asks for, as the request `n`. -/
def sent (s : State) (n : Nat) : State :=
  s.modifyCad src fun p => match p.next? with
    | some a => p.asked n a 0
    | none => p

/-- The answer `r` for the change `serial` as the request `n` of the session `sid`. -/
def answer (s : State) (n serial : Nat) (r : Cad.PrintEnd) (sid : Nat := 15) : State :=
  (update s (.app (.cadPrinted src sid n serial r))).1

/-- `s` after an edit of the document in its text tab, and the event after it. -/
def edit (s : State) : State :=
  let go (t : State) : State := (t.editRanges #[⟨⟨0, 0⟩, ⟨0, 0⟩, "-- "⟩] none).1
  let s := if s.cur.kind == .text then go s else (go s.swapped).swapped
  (update s (.tick (s.nowMs + 1))).1

/-- The view with the picture of its text as it is now, a part with the bodies `names`. -/
def drawn (s : State) (names : Array String) : State :=
  let s := (update s (.tick (s.nowMs + 1000))).1
  s.modifyCad src fun p =>
    let shape : Cad.Shape :=
      { bodies := names.map fun n => { name := n, shown := n, state := .drawn } }
    { p with
      solids := #[{ decl := `base }], listed := some p.version, pick := some `base
      scene := some { id := p.version + 1, version := p.version, decl := `base, scene := shape } }

/-- The files that a worker made. -/
def files : Cad.PrintEnd :=
  .made #[{ path := "/w/old.step", bytes := 684, brief := #[], words := #[] }]

/-- An edit, another session and late answers, at each stage of an export. -/
def edited (check : Check) : IO Unit := do
  for (w, c) in commands do
    let first := window #["core", "arm"] |>.modifyCad src ({ · with sid := 15 })
    let s := write (CadLayoutUI.run1 first c) "name" "lid"
    let ok := sent (on s "form.ok") 9
    let n := (pane ok).writings
    check s!"export {w}: OK asks the worker, and its answer is offered"
      ((job? ok).isSome && offers (answer ok 9 n files)) (told ok)
    -- while the files are made
    let e := edit ok
    check s!"export {w}: an edit while the files are made stops the export with a sentence"
      ((job? e).isNone && has (line e) "the text was changed" && has (line e) "Nothing was written")
      (told e)
    check s!"export {w}: the form keeps what was typed"
      (e.form?.any (·.values.text "name" == "lid")) (told e)
    let late := answer e 9 n files
    check s!"export {w}: the files of the text before the edit are not offered"
      (!offers late && (pane late).asking.isNone && late.form?.isSome) (told late)
    check s!"export {w}: OK waits for the picture of the new text"
      ((job? (on e "form.ok")).isNone) (told (on e "form.ok"))
    -- a newer request of the new text, the answer to the old one still out
    let newer := on (drawn e #["core", "arm"]) "form.ok"
    check s!"export {w}: OK exports the new text" ((job? newer).isSome) (told newer)
    let m := (pane newer).writings
    let old := answer newer 9 n files
    check s!"export {w}: a late answer leaves the newer request alone"
      (!offers old && (job? old).isSome && old.form?.any (·.writing?.isSome)) (told old)
    check s!"export {w}: and the newer one ends as usual"
      (m != n && offers (answer (sent old 10) 10 m files)) (told old)
    -- the same number of the change from elsewhere
    check s!"export {w}: an answer of another session or request with the same number is refused"
      (!offers (answer ok 9 n files (sid := 14)) && !offers (answer ok 8 n files)) ""
    -- while the question is open
    let asked := answer ok 9 n files
    let e := edit asked
    check s!"export {w}: an edit while the question is open takes it back with a sentence"
      (offers asked && !offers e && has (dialog e) "the text was changed") (told e)
    check s!"export {w}: Enter then writes nothing"
      (!saves (Support.evs e [.key .enter {}]).1) (told e)
    -- after Write
    let go := (Support.evs asked [.key .enter {}]).1
    check s!"export {w}: Write asks for the files to be written" (saves go) (told go)
    let e := edit go
    check s!"export {w}: an edit before the writing begins stops it with a sentence"
      (!saves e && has (told e) "the text was changed") (told e)
    let e := edit (sent go 10)
    let kept := answer e 10 n (.saved #["/w/old.step"])
    check s!"export {w}: files that were being written at an edit are told to be of the text before"
      (has kept.message "old.step: written" && has kept.message "before the last change")
      kept.message
    let none_ := answer e 10 n (.refused "stopped")
    check s!"export {w}: when none was written the dialog says why"
      (has (dialog none_) "the text was changed" && has (dialog none_) "No file was written.")
      (told none_)
    -- another session of the worker
    let other (s : State) : State :=
      (update (s.modifyCad src ({ · with sid := 16, asking := none })) (.tick (s.nowMs + 1))).1
    check s!"export {w}: a worker that starts again stops the export with a sentence"
      ((job? (other ok)).isNone && has (line (other ok)) "started again") (told (other ok))
    check s!"export {w}: and takes the question back"
      (!offers (other asked) && has (dialog (other asked)) "started again") (told (other asked))
    let kept := answer (other (sent go 10)) 10 n (.saved #["/w/old.step"])
    check s!"export {w}: files that the session before wrote to the end are told"
      (has kept.message "old.step: written" && (pane kept).printing.isNone) (told kept)
    -- what the document imports is another one: a new version of the same text
    let again := (update (ok.modifyCad src (·.again)) (.tick (ok.nowMs + 1))).1
    check s!"export {w}: a change of what the file imports stops the export"
      ((job? again).isNone && has (line again) "imports") (told again)

/-- `s` with the bodies `names` in its picture, of the same text. -/
def withBodies (s : State) (names : Array String) : State :=
  s.modifyCad src fun p =>
    { p with scene := p.scene.map fun sc => { sc with
        scene := { sc.scene with bodies := names.map fun n => { name := n, shown := n,
                                                                state := .drawn } } } }

/-- The choice `option` in the field `field`. -/
def pick (s : State) (field option : String) : State :=
  on (on s s!"form.choice:{field}") s!"form.option:{field}.{option}"

/-- The bodies of the part change while the form is open. -/
def bodies (check : Check) : IO Unit := do
  for (w, c) in commands do
    -- core and cap are ticked, arm is not, and a name is typed
    let s := pick (CadLayoutUI.run1 (window #["core", "arm", "cap"]) c) "bodies" "chosen"
    let s := write (on s s!"form.check:{CadPrint.bodyId "arm"}") "name" "lid"
    check s!"export {w}: the two ticked bodies are exported"
      ((job? (on s "form.ok")).any (·.only == #["core", "cap"])) (told s)
    let keeps (s : State) : Bool := s.form?.any fun f =>
      f.values.text "name" == "lid" && f.values.text "folder" == "/w"
    -- one that was ticked is gone
    let gone := on (withBodies s #["core", "arm"]) "form.ok"
    check s!"export {w}: a ticked body that is gone stops the export, with its name"
      ((job? gone).isNone && has (line gone) "No longer there: “cap”" && keeps gone) (told gone)
    check s!"export {w}: OK once more exports what the form shows then"
      ((job? (on gone "form.ok")).any (·.only == #["core"])) (told (on gone "form.ok"))
    -- renamed
    let renamed := on (withBodies s #["core", "arm", "lid"]) "form.ok"
    check s!"export {w}: a ticked body with a new name stops the export, with both names"
      ((job? renamed).isNone && has (line renamed) "“cap”" && has (line renamed) "“lid”" &&
        keeps renamed) (told renamed)
    let ticked := on renamed s!"form.check:{CadPrint.bodyId "lid"}"
    check s!"export {w}: the new name is not ticked until the user does it"
      ((job? (on renamed "form.ok")).any (·.only == #["core"]) &&
        (job? (on ticked "form.ok")).any (·.only == #["core", "lid"])) (told ticked)
    -- added, also when all bodies are chosen
    let more := on (withBodies s #["core", "arm", "cap", "pin"]) "form.ok"
    check s!"export {w}: a new body stops the export and is not ticked"
      ((job? more).isNone && has (line more) "New: “pin”" &&
        (job? (on more "form.ok")).any (·.only == #["core", "cap"])) (told more)
    let all := CadLayoutUI.run1 (window #["core", "arm", "cap"]) c
    let fewer := on (withBodies all #["core", "arm"]) "form.ok"
    check s!"export {w}: All 3 is not an export of two"
      ((job? fewer).isNone && has (line fewer) "“cap”" &&
        (job? (on fewer "form.ok")).any (·.bodies == 2)) (told fewer)
    let one := on (withBodies s #["core"]) "form.ok"
    check s!"export {w}: a part that has one body now is exported after a look"
      ((job? one).isNone && keeps one && (job? (on one "form.ok")).any (·.only.isEmpty)) (told one)
    let turned := on (withBodies s #["cap", "core", "arm"]) "form.ok"
    check s!"export {w}: the same bodies in another order stop nothing"
      ((job? turned).any (·.only == #["cap", "core"])) (told turned)
    -- those in the picture
    let hidden := (window #["core", "arm", "cap"]).modifyCad src (·.withHidden #["arm"])
    let two := CadLayoutUI.run1 hidden c
    let other := on (two.modifyCad src (·.withHidden #["arm", "cap"])) "form.ok"
    check s!"export {w}: “those in the picture” stops when the picture shows others"
      ((job? (on two "form.ok")).any (·.only == #["core", "cap"]) && (job? other).isNone &&
        has (line other) "other bodies" &&
        (job? (on other "form.ok")).any (·.only == #["core"])) (told other)
    check s!"export {w}: what is hidden does not matter to the bodies that are ticked"
      ((job? (on (s.modifyCad src (·.withHidden #["core"])) "form.ok")).any
        (·.only == #["core", "cap"])) ""
    -- no picture
    let without (s : State) : State := s.modifyCad src ({ · with scene := none })
    check s!"export {w}: without a picture there is no export, and the form says so"
      ((job? (on (without s) "form.ok")).isNone && (job? (on (without all) "form.ok")).isNone &&
        has (line (on (without all) "form.ok")) "not drawn" && keeps (on (without s) "form.ok"))
      (told (on (without all) "form.ok"))

/-! ## Through the shell -/

/-- What the stand-in worker puts into a file, for the text of the version `v`. -/
def content (threeMf : Bool) (v : Nat) : ByteArray :=
  if threeMf then ⟨#[0x50, 0x4b, 3, 4]⟩ ++ s!"text {v}".toUTF8
  else s!"ISO-10303-21; text {v}".toUTF8

/-- The stand-in gives the files of an export once `free` is true. For a feature state, `late`
gives the transport's timeout result so that the session itself ends the worker. -/
def opener (w : CadView.Worker) (free : IO.Ref Bool) (stamp : IO.Ref UInt64)
    (late := false) : App.CadOpener :=
  fun path v text readAt? => do
    let s ← CadView.opener w false {} path v text readAt?
    let make (v : Nat) (dir : System.FilePath) (threeMf : Bool) : IO (Except String Resp) := do
      LeanTests.Support.waitUntil free.get 10000 1
      let b := content threeMf v
      let sha256 := Ideil.Rt.sha256Bytes b
      IO.FS.writeBinFile (dir / s!"{sha256}.{if threeMf then "3mf" else "step"}") b
      let step? := if threeMf then none else some { places := 7 }
      return .ok (.cadPrints v #[{ body := "", sha256, triangles := 12, step? }])
    return { s with start := fun p => do
      let (e, h) ← s.start p
      let run ← w.starts.get
      let imported : LoadedModules := { importAt := run, imported := true, stamp := ← stamp.get }
      let eng := { e with
        status := do return { (← e.status) with imported? := some run }
        loadedModules := pure (some imported), inputs := fun _ => pure (.unchanged 1) }
      let call (req : Req) (ms : Nat) : IO (Except String Resp) := do
        match req with
        | .cadStep v _ dir .. => make v dir false
        | .cadPrint v _ dir _ threeMf .. => make v dir threeMf
        | .cadFeatures v => return .ok (.cadFeatures (CadPreview.featuresIn v (← w.given.get).2))
        | .cadState v d =>
          if late then return .error Supervised.noAnswerError
          return .ok (.cadState v d (.built .approximate #[]))
        | .cadEdit v a =>
          match CadPreview.write v (← w.given.get).2 a with
          | .ok edits => return .ok (.cadEdits edits)
          | .error why => return .ok (.error why)
        | _ => h.call req ms
      return (eng, { h with call }) }

/-- One pass of the shell: what the views ask for is sent. -/
def pass (sh : Shell) : IO Shell := App.Cad.sync sh

/-- An event through the reducer. -/
def event (sh : Shell) (f : State → State) : Shell := { sh with st := CadView.settle (f sh.st) }

/-- An edit of the sample in the left group. -/
def editText (s : State) : State :=
  let s := (s.swapped.editRanges #[⟨⟨0, 0⟩, ⟨0, 0⟩, "-- "⟩] none).1.swapped
  (Support.evs s [.tick (s.nowMs + 1)]).1

/-- The exports with files on the disk. -/
def written (check : Check) : IO Unit := LeanTests.Support.withTempDir fun dir => do
  for (w, c) in commands do
    let folder := dir / w
    IO.FS.createDirAll folder
    let path := folder / (if w == "step" then "plate.step" else "plate.3mf")
    let there : IO Bool := path.pathExists
    let free ← IO.mkRef true
    let stamp ← IO.mkRef (1 : UInt64)
    let text ← CadView.sampleText
    let worker ← CadView.Worker.new
    let begin_ : IO Shell := do
      let s := CadView.settle (Support.cmd (CadView.start text) .cadViewSide).1
      let sh ← CadView.pump { st := s, cadOpen? := some (opener worker free stamp) }
      let sh := event sh fun s => (Support.cmd s c).1
      return event sh fun s => write (write s "folder" folder.toString) "name" "plate"
    let ok (sh : Shell) : Shell := event sh (on · "form.ok")
    let enter (sh : Shell) : Shell := event sh fun s => (Support.evs s [.key .enter {}]).1
    -- A worker restart outside an export must not reset failed requests.
    let idle ← begin_
    let version := (pane idle.st).version
    let previous ← worker.starts.get
    for l in idle.cadLive do
      l.session.endWorker "a request ended"
      discard l.session.solids
    let idle ← pass idle
    check s!"export {w}: a restart outside an export leaves the version alone"
      ((← worker.starts.get) > previous && (pane idle.st).version == version) (told idle.st)
    App.Cad.closeAll idle
    -- The next worker sees a different scene at the same document version.
    let sh ← begin_
    let starts ← worker.starts.get
    let first := ((pane sh.st).scene.map (·.worker)).getD 0
    let oldHash := (pane sh.st).scene.map (·.scene.sceneHash)
    let block := CadView.blockScene .approximate
    worker.scene?.set (some (CadView.Scene.encode { block with edges := block.edges.pop }))
    for l in sh.cadLive do l.session.endWorker "the imports changed"
    let sh ← CadView.pump (ok sh)
    check s!"export {w}: a different drawing on restart cannot export the old picture"
      ((← worker.starts.get) > starts && !offers sh.st && !(← there) &&
        (← sh.cadLive.allM fun l => return (← l.prints.get).isNone)) (told sh.st)
    check s!"export {w}: the form explains the changed picture"
      (has (line sh.st) "started again" &&
        (pane sh.st).scene.any fun sc => some sc.scene.sceneHash != oldHash) (told sh.st)
    let sh ← CadView.pump (ok sh)
    check s!"export {w}: after the new picture another OK works"
      (offers sh.st && (pane sh.st).scene.any (·.worker > first)) (told sh.st)
    App.Cad.closeAll sh
    worker.scene?.set none
    -- A change of imports need not affect the drawing.
    let sh ← begin_
    let same := (pane sh.st).scene.map (·.scene.sceneHash)
    stamp.set 2
    for l in sh.cadLive do l.session.endWorker "the imports changed"
    let sh ← CadView.pump (ok sh)
    check s!"export {w}: changed imports refuse even a matching drawing"
      (!offers sh.st && !(← there) && has (line sh.st) "picture and imports" &&
        (pane sh.st).scene.any fun sc => some sc.scene.sceneHash == same) (told sh.st)
    let sh ← CadView.pump (ok sh)
    check s!"export {w}: OK works with the new imports" (offers sh.st) (told sh.st)
    App.Cad.closeAll sh
    -- an edit while the files are made
    free.set false
    let sh ← pass (ok (← begin_))
    check s!"export {w}, on disk: the files are being made" (sh.jobs.size == 1) (told sh.st)
    let sh ← pass (event sh editText)
    free.set true
    let sh ← CadView.pump sh
    check s!"export {w}, on disk: an edit stops them, and no late answer opens the question"
      (!offers sh.st && has (line sh.st) "the text was changed" && !(← there)) (told sh.st)
    check s!"export {w}, on disk: nothing is kept of them"
      (← sh.cadLive.allM fun l => return (← l.prints.get).isNone) ""
    -- the new text, from the same form, up to the question
    let sh := event sh fun s => (Support.evs s [.tick (s.nowMs + 1000)]).1
    let sh ← CadView.pump (ok (← CadView.pump sh))
    check s!"export {w}, on disk: OK again makes them of the new text" (offers sh.st) (told sh.st)
    -- an edit after Write, before the shell has sent it
    let sh2 ← CadView.pump (event (enter sh) editText)
    check s!"export {w}, on disk: an edit right after Write leaves no file"
      (!(← there) && has (told sh2.st) "the text was changed") (told sh2.st)
    App.Cad.closeAll sh2
    -- an edit that comes when the request to write is on its way
    let sh ← CadView.pump (ok (← begin_))
    let some l := sh.cadLive[0]? | check s!"export {w}, on disk: a session" false ""
    let v := (pane sh.st).version
    let serial := (pane sh.st).writings
    let some (_, x, _) ← l.prints.get | check s!"export {w}, on disk: files await Write" false ""
    let other ← App.Cad.answer l (.printSave v (serial + 1) #[.ofFound .absent]) 90
      (some { x with serial := serial + 1 })
    check s!"export {w}, on disk: a request of another export writes nothing and takes nothing"
      (!(← there) && (← l.prints.get).isSome &&
        other matches .app (.cadPrinted _ _ _ _ (.refused ..))) ""
    let wrong ← App.Cad.answer l (.printSave v (serial + 1) #[.ofFound .absent]) 90 (some x)
    check s!"export {w}, on disk: wrong serial on the save command leaves the files alone"
      (!(← there) && (← l.prints.get).isSome &&
        wrong matches .app (.cadPrinted _ _ _ _ (.refused ..))) ""
    let changed ← App.Cad.answer l (.printSave v serial #[.file default]) 90 (some x)
    check s!"export {w}, on disk: a different replacement guard cannot spend the files"
      (!(← there) && (← l.prints.get).isSome &&
        changed matches .app (.cadPrinted _ _ _ _ (.refused ..))) ""
    l.stopped.set true
    let r ← App.Cad.answer l (.printSave v serial #[.ofFound .absent]) 91 (some x)
    check s!"export {w}, on disk: the edit is seen right before the first file is written"
      (!(← there) && match r with
        | .app (.cadPrinted _ _ _ _ (.refused why _)) => has why "the text was changed"
        | _ => false) ""
    App.Cad.closeAll sh
    -- the session is closed and another one takes its place
    free.set false
    let sh ← pass (ok (← begin_))
    for l in sh.cadLive do l.session.close
    free.set true
    let sh ← CadView.pump sh
    check s!"export {w}, on disk: a worker that starts again stops the export"
      (!offers sh.st && (pane sh.st).next?.isNone && has (line sh.st) "started again" &&
        !(← there)) (told sh.st)
    -- The worker's check of its imports reports a change after the question opens.
    let imports ← CadView.pump (ok (← begin_))
    worker.refusal?.set (some "the imported module changed")
    let imports ← CadView.pump (enter imports)
    worker.refusal?.set none
    check s!"export {w}: changed imports stop the write at the last check"
      (!(← there) && has (told imports.st) "imported module changed") (told imports.st)
    App.Cad.closeAll imports
    -- Cancel while the worker is making the files. Reopen immediately, before
    -- the answer to the cancelled request comes back through the reducer.
    let sh ← CadView.pump sh
    free.set false
    let sh ← pass (ok sh)
    let starts ← worker.starts.get
    Support.waitCheck check s!"export {w}: preparation really started before Cancel"
      (sh.cadLive.anyM fun l => return (← l.session.inFlight.get).isSome) 5000 1
    let sh ← pass (event sh (on · "form.cancel"))
    check s!"export {w}, on disk: Cancel leaves no form, no question and no file"
      (!offers sh.st && sh.st.form?.isNone && !(← there) &&
        (← sh.cadLive.allM fun l => return (← l.session.running.get).isNone)) (told sh.st)
    let sh := ok (event sh fun s =>
      write (write (Support.cmd s c).1 "folder" folder.toString) "name" "plate")
    free.set true
    let sh ← CadView.pump sh
    check s!"export {w}: the first OK after Cancel offers the new files in the same view"
      ((← worker.starts.get) > starts && offers sh.st && !(← there)) (told sh.st)
    let v := (pane sh.st).version
    let sh ← CadView.pump (enter sh)
    let got ← if ← there then IO.FS.readBinFile path else pure .empty
    check s!"export {w}, on disk: without an edit Write writes the file of this text"
      (got == content (w == "3mf") v && has sh.st.message "written") (told sh.st)
    -- another program changes the file while the question to replace it is open
    let sh ← CadView.pump (ok (← CadView.pump (event sh fun s =>
      write (write (Support.cmd s c).1 "folder" folder.toString) "name" "plate")))
    let asks := has (dialog sh.st) "already exists"
    IO.FS.writeFile path "another program's"
    let sh ← CadView.pump (event sh fun s => (Support.evs s [.key .left {}, .key .enter {}]).1)
    check s!"export {w}, on disk: a file that another program changed after the question stays"
      (asks && (← IO.FS.readFile path) == "another program's" && has (dialog sh.st) "changed on")
      (told sh.st)
    App.Cad.closeAll sh

/-- Brings the answers of the present jobs through the reducer. No new request is sent. -/
private def answers (sh : Shell) : IO Shell := do
  let mut out := { sh with jobs := #[] }
  for t in sh.jobs do
    let e ← IO.ofExcept (← IO.wait t)
    out := event out fun s => (update s e).1
  return out

/-- A slow feature state before OK and before Write, and Write queued beside a form's preview. -/
def progress (check : Check) : IO Unit := Support.withTempDir fun dir => do
  for (w, c) in commands do
    let free ← IO.mkRef true
    let stamp ← IO.mkRef (1 : UInt64)
    let worker ← CadView.Worker.new
    let start (late : Bool) : IO Shell := do
      let s := CadView.settle (Support.cmd (CadView.start CadPreview.text) .cadViewSide).1
      CadView.pump { st := s, cadOpen? := some (opener worker free stamp late) }
    let request (sh : Shell) : IO Shell := do
      let s := sh.st.cadWantStates CadView.samplePath #[`plate]
      check s!"export {w}: the next background request is for the plate"
        ((pane s).next? == some (.state (pane s).version `plate)) (told s)
      pass { sh with st := s }
    let ok (sh : Shell) (name : String) : Shell :=
      let sh := event sh fun s => (Support.cmd s c).1
      let sh := event sh fun s => write (write s "folder" dir.toString) "name" name
      event sh (on · "form.ok")
    let enter (sh : Shell) : Shell := event sh fun s => (Support.evs s [.key .enter {}]).1
    let path (name : String) := dir / s!"{name}.{w}"
    let arrived (sh : Shell) (name : String) (v : Nat) : IO Bool := do
      unless ← (path name).pathExists do return false
      return (← IO.FS.readBinFile (path name)) == content (w == "3mf") v &&
        (pane sh.st).printing.isNone && (pane sh.st).asking.isNone &&
        (← sh.cadLive.allM fun l => return (← l.prints.get).isNone)
    let timedOut (sh : Shell) : IO Bool := do
      return (pane sh.st).stateFailure? `plate == some Cad.Pane.lateState &&
        (← sh.cadLive.anyM fun l => return (← l.session.running.get).isNone)
    -- Ask again in the same view after Refresh clears the failure of this feature.
    let mut view ← start true
    for name in ["first", "second", "waiting"] do
      let sh ← request view
      let sh := if name == "waiting" then ok sh name else sh
      if name == "waiting" then
        check s!"export {w}: OK waits for the outstanding state"
          ((pane sh.st).asking.isSome && (job? sh.st).isSome) (told sh.st)
      let sh ← answers sh
      check s!"export {w} {name}: a late state ended the worker" (← timedOut sh) (told sh.st)
      let starts ← worker.starts.get
      let v := (pane sh.st).version
      let sh ← CadView.pump (if name == "waiting" then sh else ok sh name)
      check s!"export {w} {name}: the first OK after a late state offers files"
        (offers sh.st && (← worker.starts.get) > starts && !(← (path name).pathExists) &&
          (pane sh.st).stateFailure? `plate == some Cad.Pane.lateState) (told sh.st)
      let sh ← CadView.pump (enter sh)
      check s!"export {w} {name}: Write reaches disk" (← arrived sh name v) (told sh.st)
      view ← if name == "waiting" then pure sh else
        CadView.pump (event sh fun s =>
          (Support.cmd (s.cadWantStates CadView.samplePath #[]) .cadRefresh).1)
    App.Cad.closeAll view
    -- This time the worker ends while the files await confirmation.
    let sh ← CadView.pump (ok (← start true) "late")
    let sh ← answers (← request sh)
    check s!"export {w}: a late state ends the worker while Write is offered"
      (offers sh.st && (← timedOut sh)) (told sh.st)
    let sh ← CadView.pump (enter sh)
    check s!"export {w}: Write explains the stopped worker and how to try again"
      (!(← (path "late").pathExists) && has (told sh.st) "worker stopped" &&
        has (told sh.st) "Export again" && (pane sh.st).printing.isNone &&
        (← sh.cadLive.allM fun l => return (← l.prints.get).isNone)) (told sh.st)
    App.Cad.closeAll sh
    -- Leave a feature state awaiting delivery. Write queues behind it.
    let sh ← CadView.pump (ok (← start false) "queued")
    let sh ← request sh
    let sh := enter sh
    let p := pane sh.st
    check s!"export {w}: Write has to wait for the state"
      (sh.jobs.size == 1 && p.asking.isSome && saves sh.st && !(← (path "queued").pathExists))
      (told sh.st)
    let other := ok sh "other"
    check s!"export {w}: a second OK cannot replace the waiting Write"
      (saves other.st && (pane other.st).writings == p.writings &&
        has (told other.st) "already in progress") (told other.st)
    let sh := event sh fun s =>
      (Support.evs (CadPreview.openHole "1/4" s) [.tick s.nowMs, .tick (s.nowMs + 1)]).1
    let preview := pane sh.st
    check s!"export {w}: opening the cylinder asks for a preview while Write waits"
      (preview.writings > p.writings && preview.writing?.any (·.use == .keep) &&
        preview.printing.any (·.of.serial == p.writings)) (told sh.st)
    let sh ← answers sh
    let ready := pane sh.st
    check s!"export {w}: the original Write can be sent ahead of the preview"
      (saves sh.st && (App.Cad.dispatchPrint? sh.st CadView.samplePath ready.sid).any
          (fun (x, _) => x.serial == p.writings)) (told sh.st)
    let sh ← answers (← pass sh)
    check s!"export {w}: Write finishes and the preview leaves the document alone"
      ((← arrived sh "queued" p.version) && CadPreview.source sh.st == CadPreview.text &&
        !(← (path "other").pathExists)) (told sh.st)
    let sh ← answers (← pass sh)
    check s!"export {w}: the preview then gets its own edits"
      ((pane sh.st).written?.any fun a => a.serial == preview.writings && a.result.isOk)
      (told sh.st)
    App.Cad.closeAll sh

/-- Runs the checks of this module, reporting each through `check`. -/
def run (check : Check) : IO Unit := do
  edited check
  bodies check
  CadView.withSceneFolder check do
    written check
    progress check

end LeanTests.ExportCurrent
