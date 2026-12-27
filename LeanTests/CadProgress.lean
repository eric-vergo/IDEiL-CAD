/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import LeanTests.CadPreview

/-!
# A part whose bodies come one after the other, as a user sees it

Run from `LeanTests/StubUnits.lean` (alone: `IDEIL_TEST_UNITS=LeanTests.CadProgress.run`). The
stand-in CAD worker of `LeanTests.CadPreview` has a part of 27 bodies, and the test says how many of
them are drawn by now.

* while no body is there, the view says how long it waits, and offers Stop;
* the bodies that are drawn are shown while the others come, with their number;
* Stop: the bodies stay, the worker ends, nothing is asked by itself, and the status says what is
  missing and what helps; Refresh View goes on with the missing bodies;
* the limit counts from the last body: a worker that delivers goes on, one that does not is ended;
* an edit is not held up, and no body of the older text is shown as current;
* after a change of the text the part before it stays, says so, can be turned and not picked, and
  goes as a whole when the first new body is there; Stop leaves it, a refusal ends it; it is there
  too when a sketch or a step was shown in between;
* the preview shows the bodies as they come, OK works at any time, and the worker of the preview
  goes on as that of the view.
-/

namespace LeanTests.CadProgress

open Ideil.Core Ideil.Term Ideil.UI
open Ideil.Project
open LeanTests.CadPreview
open LeanTests.CadView (samplePath)
open LeanTests.CadPointer (pane)
open LeanTests.CadViewGpu (has)
open LeanTests.Support (Check cmd evs)

/-- The document whose part has 27 bodies. -/
def cellsText : String := text.replace "#cad plate" s!"{holeLead}1/4\n\n#cad plate"

/-- A bench whose part of several bodies has none yet, and the part. -/
def bench (cfg : CadWorker.Config := {}) : IO (Bench × Cells) := do
  let c : Cells := { ready := ← IO.mkRef 0, unknown := ← IO.mkRef true }
  let b : Bench := {
    all := ← IO.mkRef #[], hang := ← IO.mkRef false, slow := ← IO.mkRef false
    crash := ← IO.mkRef false, cells? := some c, cfg }
  return (b, c)

/-- How many bodies the view shows for its text, and how many are to come. -/
def drawn? (s : State) : Option (Nat × Nat) := do
  let p := pane s
  let o ← p.scene.filter (·.version == p.version)
  return (o.scene.bodies.size - o.scene.coming, o.scene.coming)

/-- The status row of the view. -/
def status (s : State) : String := RunCad.statusText (pane s)

/-- The number of requests for scenes that the worker `m` had. -/
def asked (m : Session1) : IO Nat := return (← m.scenes.get).size

/-- `w` after the command `c`. -/
def press (w : LeanTests.CadPreview.World) (c : Command) : LeanTests.CadPreview.World :=
  w.act fun s => (cmd s c).1

private def viewing (check : Check) : IO Unit := do
  let (b, c) ← bench
  let w ← b.open cellsText
  let w ← w.until fun s => (pane s).waitSecs ≥ 5
  check "cad progress: while no body is there, the view says how long it waits"
    (has (status w.sh.st) "computing the edges… 5 s" && (pane w.sh.st).canStop) (status w.sh.st)
  c.unknown.set false
  c.ready.set 5
  let w ← w.until fun s => drawn? s == some (5, 22)
  check "cad progress: the bodies that are drawn are shown, with their number"
    (drawn? w.sh.st == some (5, 22) && has (status w.sh.st) "drawing the bodies… 5 of 27" &&
      (pane w.sh.st).drawingText?.any (·.startsWith "Drawing: 5 of 27 bodies")) (status w.sh.st)
  c.ready.set 9
  let w ← w.until fun s => drawn? s == some (9, 18)
  check "cad progress: the next ones join them" (drawn? w.sh.st == some (9, 18)) (status w.sh.st)
  -- Stop
  let w := press w .cadStop
  let w ← w.pass 500
  let s := status w.sh.st
  check "cad progress: after Stop the bodies stay, and the status says what is missing"
    (drawn? w.sh.st == some (9, 18) && has s "Stopped: 9 of 27 bodies are drawn" &&
      has s "Refresh View goes on with the rest" && has s "Keep Bodies" &&
      has s "Missing: cell10, cell11, cell12 and 15 more." && !(pane w.sh.st).canStop) s
  let me ← b.nth 0
  let some session ← me.session.get | throw (IO.userError "no session")
  check "cad progress: and its worker is ended"
    ((← session.drawing.get).isNone &&
      (← session.ended.get).any (·.why == "the drawing was stopped")) ""
  let n ← asked me
  let w ← w.pass 3000
  check "cad progress: nothing is drawn by itself after that" ((← asked me) == n)
    s!"{← asked me}, {n}"
  c.ready.set 27
  let w := press w .cadRefresh
  check "cad progress: Refresh View keeps what is drawn" (drawn? w.sh.st == some (9, 18))
    (status w.sh.st)
  let w ← w.until fun s => drawn? s == some (27, 0)
  check "cad progress: and goes on to the whole part"
    (drawn? w.sh.st == some (27, 0) && (pane w.sh.st).halted?.isNone) (status w.sh.st)
  App.Cad.closeAll w.sh

private def editing (check : Check) : IO Unit := do
  let (b, c) ← bench
  c.unknown.set false
  c.ready.set 4
  let w ← (← b.open cellsText).until fun s => drawn? s == some (4, 23)
  let v := (pane w.sh.st).version
  let w := w.act fun s =>
    let edit (s : State) := (s.editRanges #[⟨⟨0, 0⟩, ⟨0, 0⟩, "-- a note\n"⟩] none).1
    if s.cur.kind == .text then edit s else (edit s.swapped).swapped
  c.ready.set 6
  let w ← w.until fun s => (pane s).version > v && (drawn? s).any (·.1 == 6)
  let texts ← (← b.nth 0).texts.get
  check "cad progress: an edit does not wait for the bodies, and its own bodies come"
    ((pane w.sh.st).version > v && (drawn? w.sh.st).any (·.1 == 6) &&
      ((← (← b.nth 0).starts.get) ≥ 2 || texts.back?.any (·.startsWith "-- a note")))
    (status w.sh.st)
  App.Cad.closeAll w.sh

private def limit (check : Check) : IO Unit := do
  let (b, c) ← bench { bodyWaitMs := 700 }
  c.unknown.set false
  c.ready.set 1
  let mut w ← (← b.open cellsText).until fun s => drawn? s == some (1, 26)
  -- a body in less than the limit, for much longer than the limit
  let began ← IO.monoMsNow
  for i in [2:9] do
    IO.sleep 250
    c.ready.set i
    w ← w.until fun s => drawn? s == some (i, 27 - i) || (pane s).halted?.isSome
  let ms := (← IO.monoMsNow) - began
  check "cad progress: a worker that delivers goes on for longer than the limit"
    (ms > 1400 && drawn? w.sh.st == some (8, 19) && (pane w.sh.st).halted?.isNone)
    s!"{ms} ms, {status w.sh.st}"
  w ← w.until fun s => (pane s).halted?.isSome
  let s := status w.sh.st
  check "cad progress: without a further body it ends, in plain words, and the bodies stay"
    (drawn? w.sh.st == some (8, 19) && has s "This took too long: 8 of 27 bodies are drawn" &&
      has s "Refresh View" && !has s " ms" && !has s "worker" &&
      (RunCad.workerText? (pane w.sh.st)).all (!has · " ms")) s
  App.Cad.closeAll w.sh

/-- `s` after `f` on the group with the CAD view (`cad`), or on the one with the text. -/
private def onTab (cad : Bool) (f : State → State) (s : State) : State :=
  if s.cur.kind.isCad == cad then f s else (f s.swapped).swapped

/-- `s` with the radius `a` of the document's hole changed to `b`. -/
private def resize (a b : String) : State → State :=
  onTab false fun s => s.modifyDoc fun d =>
    d.withText (Buffer.ofString (("\n".intercalate d.buf.lines.toList).replace
      (holeLead ++ a) (holeLead ++ b)))

private def before (check : Check) : IO Unit := do
  let (b, c) ← bench
  let w ← b.open cellsText
  let w ← w.pass 3000
  check "cad progress: a file that was just opened has no part before the change"
    ((pane w.sh.st).shownScene?.isNone && !has (status w.sh.st) Cad.Pane.beforeText)
    (status w.sh.st)
  c.unknown.set false
  c.ready.set 27
  let w ← w.until fun s => drawn? s == some (27, 0) && (pane s).next?.isNone
  let old := (pane w.sh.st).scene.map (·.scene.sceneHash)
  -- another size, whose bodies take their time
  c.unknown.set true
  c.ready.set 0
  let w := w.act (resize "1/4" "1/8")
  let early := w.sh.st.cadBodyRows samplePath
  check "cad progress: an edit clears body states even before the version advances"
    ((pane w.sh.st).dueAt.isSome && early.size == 27 &&
      early.all (fun r => r.state == .coming && r.message.isEmpty)) (status w.sh.st)
  let w ← w.until fun s => (pane s).waitSecs ≥ 3
  let p := pane w.sh.st
  check "cad progress: after a change the part before it stays, out of date, and says so"
    (p.showsBefore && p.shownScene?.map (·.scene.sceneHash) == old && drawn? w.sh.st == none &&
      status w.sh.st == s!"{Cad.Pane.beforeText}, computing… 3 s" &&
      p.drawingText? == some (status w.sh.st) && p.canStop) (status w.sh.st)
  let rows := w.sh.st.cadBodyRows samplePath
  check "cad progress: nothing that is known of it is said: its bodies, faces, words of the worker"
    (rows.size == 27 && rows.all (fun r => r.state == .coming && r.message.isEmpty) &&
      (RunCad.missingText p).isEmpty && (RunCad.workerText? p).isNone && p.shownLinks?.isNone)
    s!"{rows.size} {RunCad.workerText? p}"
  -- the pointer: it is turned, not picked
  let at_ : Cad.At := { src := samplePath, x := 100, y := 100, u := 0, v := 0, pt := 1 }
  let mouse (k : MouseKind) (s : State) : State :=
    ((s.cadSelectMouse at_ { kind := k, button := .left, col := 0, row := 0 }).map (·.1)).getD s
  let pressed := onTab true (mouse .press) w.sh.st
  check "cad progress: a press on an old picture cannot pick on a later release"
    (pane pressed).sel.hold.isNone ""
  let clicked := onTab true (mouse .release) pressed
  check "cad progress: a click on it picks nothing and says why"
    ((pane clicked).sel.shown.isEmpty && has clicked.message "can be turned, not picked")
    clicked.message
  let turned := onTab true (fun s => (cmd s .cadTop).1) w.sh.st
  check "cad progress: it is seen from another side, and stays"
    ((pane turned).showsBefore && (pane turned).camera.dir.z != p.camera.dir.z) ""
  -- Stop and Refresh View
  let w := press w .cadStop
  let w ← w.pass 500
  check "cad progress: Stop leaves it, and the status says so"
    ((pane w.sh.st).showsBefore && !(pane w.sh.st).canStop &&
      status w.sh.st == s!"Stopped. {Cad.Pane.beforeText} is shown. Refresh View computes the \
        new one.") (status w.sh.st)
  let w := press w .cadRefresh
  let w ← w.until fun s => (pane s).waitSecs ≥ 2
  check "cad progress: it is there after Refresh View too"
    ((pane w.sh.st).showsBefore && has (status w.sh.st) "computing…") (status w.sh.st)
  -- the first new bodies
  c.unknown.set false
  c.ready.set 5
  let w ← w.until fun s => (drawn? s).isSome
  let p := pane w.sh.st
  check "cad progress: it goes as a whole when the first new bodies are there"
    (drawn? w.sh.st == some (5, 22) && !p.outOfDate &&
      p.scene.any (·.scene.bodies.all fun b => b.state == .coming || b.triCount > 0) &&
      has (status w.sh.st) "drawing the bodies… 5 of 27") (status w.sh.st)
  c.ready.set 27
  let w ← w.until fun s => drawn? s == some (27, 0) && (pane s).next?.isNone
  -- another part in between, as a sketch or an earlier step in a form
  let show_ (d? : Option Lean.Name) (s : State) : State := s.cadShowPart samplePath d?
  let same := show_ none (show_ (some `step) w.sh.st)
  check "cad progress: back from another step, the picture of the same text is there, current"
    (drawn? same == some (27, 0) && !(pane same).outOfDate) (status same)
  c.unknown.set true
  let w := w.act (show_ (some `step))
  let w := w.act (resize "1/8" "1/4")
  check "cad progress: another step does not show the part before the change"
    (pane w.sh.st).shownScene?.isNone (status w.sh.st)
  let w := w.act (show_ none)
  let w ← w.until fun s => (pane s).waitSecs ≥ 2
  check "cad progress: back in the part after a change of the text, the part before it is there"
    ((pane w.sh.st).showsBefore && has (status w.sh.st) Cad.Pane.beforeText) (status w.sh.st)
  -- a refusal of the new text
  let refused := w.sh.st.modifyCad samplePath ({ · with asking := some 900 })
  let p := pane refused
  let some ask := p.next? | check "cad progress: a request" false ""
  let refused := (refused.cadFailedMsg samplePath p.sid 900 ask "no such radius" false).1
  check "cad progress: a refusal of the new text ends it, with the reason"
    ((pane refused).shownScene?.isNone && (pane refused).kept.isEmpty &&
      (RunCad.workerText? (pane refused)).any (has · "no such radius")) (status refused)
  App.Cad.closeAll w.sh

private def preview (check : Check) : IO Unit := do
  let (b, c) ← bench
  let w ← (← b.open text).until fun s =>
    (pane s).shownScene?.any (·.divisions ≥ Cad.settledDivisions)
  let w := w.act (openHole "1/4")
  let w ← w.pass 1500
  check "cad progress: the form says that the preview is being made" (has (said w.sh.st) "preview")
    (said w.sh.st)
  c.unknown.set false
  c.ready.set 5
  let w ← w.until fun s => (tried? s).isSome
  check "cad progress: the preview shows the bodies as they come, and OK works"
    ((tried? w.sh.st).any (·.scene.scene.coming == 22) && okOn w.sh.st &&
      has (said w.sh.st) "5 of 27 bodies" && shows w "Preview, not written" &&
      shows w "5 of 27 bodies") (said w.sh.st)
  let old := (pane w.sh.st).version
  -- OK in the middle of it
  let trial ← b.nth 1
  let starts ← trial.starts.get
  let w := w.act fun s => (evs s [.key .enter {}]).1
  let w ← w.until fun s => s.form?.isNone
  check "cad progress: OK writes the feature without waiting for the other bodies"
    (radiusOf (source w.sh.st) == some "1/4" && (← c.ready.get) == 5) (source w.sh.st)
  let w ← w.until fun s => (pane s).version > old && (drawn? s).any (·.1 == 5)
  check "cad progress: the bodies of the preview are the picture of the feature"
    (drawn? w.sh.st == some (5, 22) && !(pane w.sh.st).outOfDate) (status w.sh.st)
  let live ← b.live
  check "cad progress: the worker of the preview goes on, and it is the only one"
    (live.size == 1 && live.all (·.id == trial.id) && (← trial.starts.get) == starts)
    s!"{live.size} workers, {← trial.starts.get} starts"
  c.ready.set 27
  let w ← w.until fun s => drawn? s == some (27, 0)
  check "cad progress: the rest of the bodies follows" (drawn? w.sh.st == some (27, 0))
    (status w.sh.st)
  -- the text below the command is in the hands of that worker too
  check "cad progress: and that worker has the whole text of the document"
    ((← trial.texts.get).back? == some (source w.sh.st)) ""
  -- Cancel in the middle of a preview ends its worker, and the part stays
  c.ready.set 3
  let w := w.act (openHole "1/2")
  let w ← w.until fun s => (tried? s).isSome
  let w := w.act fun s => (evs s [.key .esc {}]).1
  let w ← w.pass 500
  check "cad progress: Cancel ends the worker of the preview, and the part is the picture again"
    ((← b.live).size == 1 && (tried? w.sh.st).isNone && drawn? w.sh.st == some (27, 0) &&
      radiusOf (source w.sh.st) == some "1/4") s!"{(← b.live).size}"
  -- OK for a preview that is complete
  c.ready.set 27
  let w := w.act (openHole "3/8")
  let w ← w.until isSettled
  let trial ← b.nth ((← b.all.get).size - 1)
  let old := (pane w.sh.st).version
  let w := w.act fun s => (evs s [.key .enter {}]).1
  let w ← w.until fun s => s.form?.isNone && (pane s).version > old && drawn? s == some (27, 0)
  let live ← b.live
  check "cad progress: after OK for a whole preview its worker goes on too, with all its bodies"
    (radiusOf (source w.sh.st) == some "3/8" && drawn? w.sh.st == some (27, 0) &&
      live.size == 1 && live.all (·.id == trial.id) && (← trial.starts.get) == 1)
    s!"{live.size} workers, {status w.sh.st}"
  -- OK without a change: the view goes on with what it has, and the next form opens at once
  let w ← w.until fun s => (s.cadFeaturesNow? samplePath).isSome
  let old := (pane w.sh.st).version
  let before := source w.sh.st
  let w := w.act (openHole "3/8")
  let w ← w.until isSettled
  let w := w.act fun s => (evs s [.key .enter {}]).1
  let w ← w.until fun s => s.form?.isNone
  let mut known := (w.sh.st.cadFeaturesNow? samplePath).isSome
  let mut w := w
  for _ in [0:20] do
    w ← w.pass 50
    known := known && (w.sh.st.cadFeaturesNow? samplePath).isSome
  let live ← b.live
  check "cad progress: after OK without a change nothing is read again"
    (known && source w.sh.st == before && (pane w.sh.st).version == old &&
      drawn? w.sh.st == some (27, 0) && live.size == 1 && live.all (·.id == trial.id))
    s!"features known {known}, version {old} to {(pane w.sh.st).version}, {live.size} workers"
  App.Cad.closeAll w.sh
  check "cad progress: no worker stays" ((← b.live).isEmpty) ""

/-- The checks. -/
def run (check : Check) : IO Unit := LeanTests.CadView.withSceneFolder check do
  viewing check
  editing check
  limit check
  before check
  preview check

end LeanTests.CadProgress
