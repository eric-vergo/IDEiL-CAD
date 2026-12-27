/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.App.CadPreview
import LeanTests.CadViewGpu
import LeanTests.CadPointer
import LeanTests.FeatureOps.World

/-!
# The preview of an operation, as a user sees it

Run from `LeanTests/StubUnits.lean` (alone: `IDEIL_TEST_UNITS=LeanTests.CadPreview.run`). A plate is
open with its CAD view, and the form of a cylinder that is cut out of it. The shell's bridges talk
to stand-in CAD workers that write the change into the text and give the scenes of leancad's own
mesh, and the frames run on the stub backend. The checks read the state, the composed frame, the
commands of the 3D pass, and what each worker was asked.

* the preview comes by itself, coarse and then settled; the picture says that it is one, and the
  wall of the new hole is drawn in the colour of a cut;
* the document, its undo history, its place in the view, and what its own worker holds stay as they
  are; the text of the preview goes to another worker, and only one such worker runs;
* typing: nothing is asked before the pause, what was shown goes at the first key, and an answer
  about older values changes nothing;
* a refusal of the kernel, and one of the writer, are said and turn OK off;
* a worker that ends, one that takes too long, and a folder that is not trusted leave OK working;
* the text edited meanwhile, another tab, Escape and OK; no worker stays;
* `Diff.of`: an addition, a cut, both, nothing.

The unit `written`, in the window of `LeanTests.LoftMode`, takes the real writer and the real
handlers of the CAD worker instead of the stand-ins: a hole, values that leancad refuses, and parts
with `sorry`, an axiom or unsafe code, which get no picture.
-/

namespace LeanTests.CadPreview

open Ideil.Core Ideil.Term Ideil.UI
open Ideil.Project
open Ideil.Engine Ideil.Engine.Protocol
open LeanTests.CadView (settle samplePath start)
open LeanTests.CadPointer (pane)
open LeanTests.CadViewGpu (gpuFrame has newStub draws)
open LeanTests.Support (Check cmd evs typed)
open LeanKernel (vec)
open LeanKernel.Solid (block cylinder)
open IdeilGui

/-! ## The stand-in workers -/

/-- The document. -/
def text : String := "open LeanKernel Solid

/-- The plate. -/
def plate : Solid := block (vec 0 0 0) (vec 4 2 (1 / 2))

#cad plate

theorem after : True := trivial
"

/-- The mark of the stand-in writer in the text that it writes, before the radius. -/
def holeLead : String := "def hole : Solid := «radius» "

/-- The radius of the hole in `text`, when it has one. -/
def radiusOf (text : String) : Option String :=
  (text.splitOn "\n").reverse.findSome? fun l =>
    if l.startsWith holeLead then some (l.drop holeLead.length).toString else none

/-- The solid of `text`. -/
def solidIn (text : String) : LeanKernel.Solid :=
  let plate := block (vec 0 0 0) (vec 4 2 (1 / 2))
  match (radiusOf text).bind Form.number? with
  | some r => plate \ cylinder (vec 2 1 (-1)) (vec 2 1 1) r
  | none => plate

/-- The scene of `solid` as the worker writes it. -/
def bytesOf (solid : LeanKernel.Solid) (deviation : Float) : Except String ByteArray := do
  let b ← (LeanKernel.Brep.make solid).mapError (·.why)
  let sc := CadView.Cad.Mesh.sceneOf b deviation
  let shape := LeanTests.Support.CadModel.withParts (App.Cad.shapeOf sc)
  return CadView.Scene.encode { sc with
    faces := sc.faces.mapIdx fun i f => { f with surface := (shape.faces.getD i {}).surface } }

/-- One session of a stand-in worker. -/
structure Session1 where
  /-- `Session.id`. -/
  id : Nat
  /-- The text it was opened with. -/
  opened : String
  /-- Every text given to its engine. -/
  texts : IO.Ref (Array String)
  /-- The requests for scenes: version and divisions. -/
  scenes : IO.Ref (Array (Nat × Nat))
  /-- How often its worker was started. -/
  starts : IO.Ref Nat
  /-- The session. -/
  session : IO.Ref (Option CadWorker.Session)

/-- A part of several bodies, which a stand-in worker draws one after the other: a row of `total`
small blocks for a text with a hole, whose radius is their width. -/
structure Cells where
  /-- How many bodies the part has. -/
  total : Nat := 27
  /-- How many of them are drawn by now, the first ones. -/
  ready : IO.Ref Nat
  /-- True while the bodies of the part are not known yet. -/
  unknown : IO.Ref Bool

/-- The scene of the cells for the width `r`, for a view that has the bodies with the keys `have_`:
the bodies from number `ready` on are to come. -/
def Cells.sceneOf (total ready : Nat) (r : String) (have_ : Array (UInt64 × UInt64)) :
    Except String CadView.Scene := do
  let width := (Form.number? r).getD 1
  let mut bodies := #[]
  let mut parts := #[]
  for i in [0:total] do
    let body : CadView.Scene.Body := { name := s!"cell{i + 1}", key := (i.toUInt64 + 1, hash r) }
    if have_.contains body.key then
      bodies := bodies.push { body with state := .kept }
      parts := parts.push {}
    else if i ≥ ready then
      bodies := bodies.push { body with state := .pending }
      parts := parts.push {}
    else
      let at_ : Rat := i
      let b ← (LeanKernel.Brep.make (block (vec at_ 0 0) (vec (at_ + width) 1 1))).mapError (·.why)
      let sc := CadView.Cad.Mesh.sceneOf b 0.01
      bodies := bodies.push { body with
        divisions := 1, deviation := sc.deviation, vertices := sc.vertexCount
        faces := sc.faces.size, edges := sc.edges.size }
      parts := parts.push sc
  return .join bodies parts

/-- The stand-ins of a test. -/
structure Bench where
  /-- Every session opened, in order. -/
  all : IO.Ref (Array Session1)
  /-- While true, a scene with a hole is not answered until the worker is ended. -/
  hang : IO.Ref Bool
  /-- While true, a worker that starts gives no answer. -/
  slow : IO.Ref Bool
  /-- While true, the next change ends the worker of the document. -/
  crash : IO.Ref Bool
  /-- The part of several bodies that a text with a hole stands for, if it does. -/
  cells? : Option Cells := none
  /-- The limits of the sessions. -/
  cfg : CadWorker.Config := {}

/-- What the stand-in writer answers to `e` about `text`. The radii 77 and 88 stand for values that
the writer refuses. -/
def write (v : Nat) (text : String) (e : Ideil.Core.Cad.FeatureEdit) :
    Except String CadEdits := do
  let .insert m .. := e | throw "the stand-in only inserts"
  let r := ((m.args.find? (·.param == "r")).map (·.text)).getD ""
  if r == "77" then throw "leancad does not know this radius"
  -- (the text has it already)
  if radiusOf text == some r then
    return { version := v, title := "hole is as it was", select := "", note := "", edits := #[] }
  let ls := (text.splitOn "\n").toArray
  let line := (ls.findIdx? (·.startsWith "#cad")).getD 0
  let at_ : Ideil.Engine.Pos := ⟨line, 0⟩
  return { version := v, title := "New feature hole", select := "", note := ""
           edits := #[{ range := ⟨at_, at_⟩, oldText := "", newText := s!"{holeLead}{r}\n\n" }] }

/-- The features that a worker finds in `text`: the plate, in its command. -/
def featuresIn (v : Nat) (text : String) : Ideil.Core.Cad.Features :=
  let lines := (text.splitOn "\n").toArray
  match lines.findIdx? (·.startsWith "def plate") with
  | none => { version := v }
  | some i =>
    let span := ⟨⟨i, 0⟩, ⟨i, (lines.getD i "").length⟩⟩
    { version := v
      commands := #[{ span, kind := .feature, name := "plate", features := #[0] }]
      features := #[{ decl := `plate, name := "plate", span }] }

/-- Opens a session of a stand-in, as the shell does for a view and for a preview. -/
def Bench.opener (b : Bench) (trusted : Bool := true) : App.CadOpener :=
  fun src v text readAt? => do
    let gate (_ : Option Ideil.Core.TextOrigin) : IO (Ideil.Rt.Permit .engine) :=
      if trusted then LeanTests.Support.permit .engine else
        throw (IO.userError "Restricted Mode: this folder is not trusted")
    let s ← CadWorker.Session.openFor src v text readAt? gate b.cfg
    let me : Session1 := {
      id := s.id, opened := text, texts := ← IO.mkRef #[text], scenes := ← IO.mkRef #[]
      starts := ← IO.mkRef 0, session := ← IO.mkRef none }
    let w ← LeanTests.CadView.Worker.new
    let start : IO (Engine × Supervised.Handle) := do
      me.starts.modify (· + 1)
      let ended ← IO.mkRef false
      while (← b.slow.get) && !(← me.session.get).isNone do
        if let some s ← me.session.get then if ← s.closed.get then break
        IO.sleep 2
      let (eng, h) ← w.start
      let eng := { eng with update := fun v t => do me.texts.modify (·.push t); eng.update v t }
      let gone : IO (Except String Resp) := return .error "the worker ended"
      let call (req : Req) (ms : Nat) : IO (Except String Resp) := do
        let (_, t) ← w.given.get
        match req with
        | .cadScene v _ _ n have_ _ =>
          me.scenes.modify (·.push (v, n))
          if let (some c, some r) := (b.cells?, radiusOf t) then
            if ← c.unknown.get then return .ok (.error CadView.Scene.workingText)
            match Cells.sceneOf c.total (← c.ready.get) r have_ with
            | .error e => return .ok (.error e)
            | .ok sc =>
              w.scene?.set (some (CadView.Scene.encode sc))
              return ← h.call req ms
          if (radiusOf t).isSome then
            while (← b.hang.get) && !(← ended.get) do IO.sleep 2
            if ← ended.get then return ← gone
          if radiusOf t == some "66" then return .ok (.error "the kernel refused the part") else
          match bytesOf (solidIn t) (4 / n.toFloat) with
          | .error e => return .ok (.error e)
          | .ok bytes => w.scene?.set (some bytes); h.call req ms
        | .cadState v d =>
          return .ok (.cadState v d (if radiusOf t == some "66" then
            .refused "the cylinder is larger than the plate" "cut" none
            else .built .approximate #[]))
        | .cadFeatures v => return .ok (.cadFeatures (featuresIn v t))
        | .cadEdit v e =>
          if ← b.crash.get then
            b.crash.set false
            ended.set true
            return ← gone
          match write v t e with
          | .ok es => return .ok (.cadEdits es)
          | .error e => return .ok (.error e)
        | _ => h.call req ms
      return (eng, { h with call, kill := fun _ => ended.set true, hasEnded := ended.get })
    let s := { s with
      start := fun _ => start, settingsWarning? := return none, changed? := return false }
    me.session.set (some s)
    b.all.modify (·.push me)
    return s

/-- The session that was opened as number `i`, from zero. -/
def Bench.nth (b : Bench) (i : Nat) : IO Session1 := do
  match (← b.all.get)[i]? with
  | some m => return m
  | none => throw (IO.userError s!"no session {i} was opened")

/-- The sessions that are not closed. -/
def Bench.live (b : Bench) : IO (Array Session1) := do
  (← b.all.get).filterM fun m => do
    match ← m.session.get with
    | some s => return !(← s.closed.get)
    | none => return false

/-! ## The app -/

/-- The app of a test. -/
structure World where
  /-- The shell. -/
  sh : Shell
  /-- The backend. -/
  gui : Stub.Rec
  /-- What the 3D pass keeps. -/
  held : CadGpu.Held := {}
  /-- The last draw of the 3D pass. -/
  last : Option Pass3D.Draw := none

/-- `ms` milliseconds of the app: ticks of 50, each with the bridges, the answers and a frame. -/
def World.pass (w : World) (ms : Nat) : IO World := do
  let mut w := w
  for _ in [0:max 1 (ms / 50)] do
    w := { w with sh := { w.sh with st := settle (evs w.sh.st [.tick (w.sh.st.nowMs + 50)]).1 } }
    let sh ← App.CadPreview.sync (← App.Cad.sync w.sh)
    let mut jobs := #[]
    let mut rest := #[]
    for t in sh.jobs do
      if ← IO.hasFinished t then jobs := jobs.push t else rest := rest.push t
    w := { w with sh := { sh with jobs := rest } }
    for t in jobs do
      if let .ok e ← IO.wait t then
        w := { w with sh := { w.sh with st := settle (update w.sh.st e).1 } }
    let (s, held, cmds) ← gpuFrame w.gui w.held w.sh.st
    let last := (draws cmds).back?.orElse fun _ => w.last
    w := { w with sh := { w.sh with st := s }, held, last }
    IO.sleep 1
  return w

/-- Time passes until `p` holds, at most two minutes of the app's time. -/
def World.until (w : World) (p : State → Bool) : IO World := do
  let mut w := w
  for _ in [0:2400] do
    if p w.sh.st then break
    w ← w.pass 50
    IO.sleep 2
  return w

/-- `w` after `f`, as an event: with what follows each event. -/
def World.act (w : World) (f : State → State) : World :=
  let s := settle (f w.sh.st)
  { w with sh := { w.sh with st := settle (update s (.tick s.nowMs)).1 } }

/-- The words of the form's state line. -/
def said (s : State) : String := ((s.form?.map (·.status.say))).getD "no form"

/-- True while OK works. -/
def okOn (s : State) : Bool := s.form?.any (·.status.ok)

/-- The preview that the picture shows. -/
def tried? (s : State) : Option Cad.Tried := s.trialShown? (pane s)

/-- The preview is there and settled. -/
def isSettled (s : State) : Bool :=
  (tried? s).any fun r => r.scene.divisions ≥ Cad.settledDivisions

/-- The text of the document's tab. -/
def source (s : State) : String :=
  ((s.allDocs.find? fun d => d.kind == .text && d.doc.path == samplePath).map fun d =>
    "\n".intercalate d.buf.lines.toList).getD ""

/-- Opens the form of a cylinder cut out of the plate, with the radius `r`. -/
def openHole (r : String) (s : State) : State :=
  let preset : Form.Values := #[("p", .vector #["2", "1", "-1"]), ("q", .vector #["2", "1", "1"]),
    ("r", .text r), ("result", .choice "cut"), ("input", .picks #[Form.named .feature "plate"])]
  match Cad.Ops.find? "cylinder" with
  | some o => (s.openForm (Form.ofOp o true) samplePath none preset).1
  | none => s

/-- `s` with the radius typed anew. -/
def retype (r : String) (s : State) : State :=
  let i := ((s.form?.bind fun f => f.spec.fields.findIdx? (·.id == "r"))).getD 0
  let s := s.modifyForm fun f => { f.focusOn (.at i) with focused := true }
  typed (evs s [.key (.ctrl 'a') {}]).1 r

/-- The colours in which the 3D pass draws spans of faces, without their brightness. -/
def spanColours (w : World) : Array UInt32 :=
  (w.last.map fun d => d.faces.map (·.color &&& 0xFFFFFF00)).getD #[]

/-- True if the composed frame has the words `t` in a row of its cells or over the picture. -/
def shows (w : World) (t : String) : Bool :=
  let scr := LeanTests.CadView.frame w.sh.st
  LeanTests.CadView.shows scr t || scr.chrome.any fun
    | .text _ _ u .. => has u t
    | _ => false

/-- An app with the document `text` and its CAD view, whose workers are those of `b`. -/
def Bench.open (b : Bench) (text : String) : IO World := do
  let s := settle (cmd (start text) .cadViewSide).1
  return { sh := { st := s, cadOpen? := some b.opener }, gui := ← newStub }

/-- The app with the plate and its view, settled, and its bench. -/
def world (trusted : Bool := true) : IO (Bench × World) := do
  let b : Bench := {
    all := ← IO.mkRef #[], hang := ← IO.mkRef false, slow := ← IO.mkRef false
    crash := ← IO.mkRef false }
  let s := settle (cmd (start text) .cadViewSide).1
  let w : World := { sh := { st := s, cadOpen? := some (b.opener trusted) }, gui := ← newStub }
  let w ← w.until fun s => (pane s).shownScene?.any (·.divisions ≥ Cad.settledDivisions) ||
    (pane s).restricted.isSome
  return (b, w)

/-! ## The checks -/

private def first (check : Check) : IO Unit := do
  let (b, w0) ← world
  check "cad preview: the plate is shown, and one worker runs"
    ((pane w0.sh.st).gpuShown?.isSome && (← b.live).size == 1) (RunCad.statusText (pane w0.sh.st))
  let before := w0.sh.st
  let w ← (w0.act (openHole "1/4")).until (tried? · |>.isSome)
  let s := w.sh.st
  check "cad preview: it comes by itself, and the form says that nothing is written"
    (said s == "Preview. Nothing is written yet." && okOn s) (said s)
  let w ← w.until isSettled
  let w ← w.pass 100
  let s := w.sh.st
  let me := (← b.all.get)[1]?
  let asked ← me.elim (pure #[]) (·.scenes.get)
  check "cad preview: the coarse scene is asked for first, and each scene once"
    (asked.map (·.2) == #[Cad.coarseDivisions, Cad.settledDivisions]) s!"{asked}"
  let r := (tried? s).getD { scene := default }
  let walls := r.marks.filterMap fun
    | (.face i, .cut) => (r.scene.scene.faces[i]?).map (·.surface)
    | _ => none
  check "cad preview: the wall of the hole is marked as cut, and nothing as added"
    (!walls.isEmpty && walls.all (· == "cylinder") && r.marks.all (·.2 == .cut))
    s!"{repr r.marks}"
  let cut := ThemePalette.wordIn (Palette.ofTheme s.theme) Cad.Mark.cut.color 0
  check "cad preview: the GPU's pass draws those faces in the colour of a cut"
    (spanColours w == #[cut &&& 0xFFFFFF00]) s!"{spanColours w}"
  check "cad preview: the picture says what it is, on it and under it"
    (shows w "Preview, not written" && shows w "cut away" && shows w "Preview: what OK would write"
      && !shows w "CAD worker:") ""
  check "cad preview: the document, its undo and its file are as before"
    (source s == text && s.allDocs.all (fun d => d.undo.past.isEmpty) && !s.dirty) (source s)
  let p := pane s
  let p0 := pane before
  check "cad preview: the view of the document keeps its solid, its text and its answers"
    (p.pick == p0.pick && p.text == p0.text && p.version == p0.version && p.failed.isEmpty &&
      (p.scene.map (·.id)) == (p0.scene.map (·.id)) && p.camera.half == p0.camera.half) ""
  let docTexts ← (← b.nth 0).texts.get
  check "cad preview: the document's worker never gets the text of the preview"
    (docTexts.all fun t => (radiusOf t).isNone) ""
  let texts ← me.elim (pure #[]) (·.texts.get)
  check "cad preview: its own worker gets it, without what stands after the last solid"
    (texts.back?.any (fun t => radiusOf t == some "1/4" && !has t "theorem after")) s!"{texts}"
  check "cad preview: two workers run, one of them for the preview" ((← b.live).size == 2) ""
  -- Escape: the picture of the document, and no worker
  let w ← (w.act fun s => (evs s [.key .esc {}]).1).pass 150
  let s := w.sh.st
  check "cad preview: Escape brings back the picture of the document"
    (s.form?.isNone && s.trial?.isNone && (tried? s).isNone && (pane s).gpuShown?.isSome &&
      (spanColours w).isEmpty && shows w RunCad.gpuText) ""
  check "cad preview: and ends the worker of the preview" ((← b.live).size == 1) ""
  App.Cad.closeAll w.sh
  check "cad preview: no worker is left" ((← b.live).isEmpty) ""

private def typing (check : Check) : IO Unit := do
  let (b, w) ← world
  let w ← (w.act (openHole "1/4")).until isSettled
  let count := do return (← b.nth 1).scenes.get
  let had := (← (← count)).size
  let texts := (← (← b.nth 1).texts.get).size
  let w := w.act (retype "3")
  check "cad preview: at the first key the older preview goes"
    ((tried? w.sh.st).isNone && has (said w.sh.st) "Working on the preview") (said w.sh.st)
  let w ← w.pass 100
  let w := w.act fun s => typed s "/8"
  let w ← w.pass 100
  check "cad preview: nothing is asked while the user types"
    ((← (← count)).size == had && (← (← b.nth 1).texts.get).size == texts) ""
  let w ← w.until isSettled
  let now ← (← b.nth 1).texts.get
  check "cad preview: after the pause the last values are tried, and only those"
    (now.size == texts + 1 && now.back?.bind radiusOf == some "3/8") s!"{now.map radiusOf}"
  -- a newer value while the worker still computes
  b.hang.set true
  let w ← (w.act (retype "1/8")).until fun s =>
    s.trial?.any fun t => t.asking.isSome && radiusOf t.text == some "1/8" &&
      t.solids?.any (·.1 == t.version)
  let w ← w.pass 100
  let w := w.act (retype "1/2")
  let w ← w.pass 1200
  b.hang.set false
  let w ← w.until isSettled
  let last ← (← b.nth 1).texts.get
  check "cad preview: a newer value takes the place of a preview that is being made"
    (last.back?.bind radiusOf == some "1/2" && said w.sh.st == "Preview. Nothing is written yet." &&
      (← b.live).size == 2) s!"{last.map radiusOf} {said w.sh.st}"
  let gone := w.sh.st.trial?.map fun t => update w.sh.st (.app (.cadSceneRead samplePath t.sid 1
    (t.version - 1) `plate { scene := {} }))
  check "cad preview: an answer about older values changes nothing"
    (gone.any fun (s, _) => (tried? s).map (·.scene.id) == (tried? w.sh.st).map (·.scene.id)) ""
  App.Cad.closeAll w.sh

private def refusals (check : Check) : IO Unit := do
  let (b, w) ← world
  let done (s : State) : Bool := s.form?.any fun f =>
    f.previewNow?.any fun p => p != .working && p != .built
  let w ← (w.act (openHole "66")).until done
  check "cad preview: a refusal of the kernel is said with its reason, and OK is off"
    (said w.sh.st == "Refused: cut: the cylinder is larger than the plate." && !okOn w.sh.st)
    (said w.sh.st)
  check "cad preview: the picture stays that of the document"
    ((tried? w.sh.st).isNone && (pane w.sh.st).gpuShown?.isSome) ""
  let w ← (w.act (retype "77")).until fun s => has (said s) "does not know"
  check "cad preview: so is a refusal of the writer"
    (said w.sh.st == "Refused: leancad does not know this radius." && !okOn w.sh.st) (said w.sh.st)
  let w ← (w.act (retype "1/4")).until isSettled
  check "cad preview: other values are tried again" (okOn w.sh.st) (said w.sh.st)
  b.crash.set true
  let w ← (w.act (retype "3/8")).until done
  check "cad preview: a worker that ends is no refusal, and OK works"
    (has (said w.sh.st) "No preview: " && okOn w.sh.st && source w.sh.st == text) (said w.sh.st)
  let w ← (w.act (retype "1/2")).until isSettled
  check "cad preview: the next values get a preview again" (okOn w.sh.st) (said w.sh.st)
  -- a trial that does not end
  b.hang.set true
  let w ← (w.act (retype "3/8")).until done
  check "cad preview: after the limit it is given up with a sentence, and OK works"
    (has (said w.sh.st) "it was not done after 60 s" && okOn w.sh.st) (said w.sh.st)
  let w ← w.pass 100
  check "cad preview: and its worker is ended" ((← b.live).size == 1) ""
  b.hang.set false
  let w ← (w.act (retype "1/4")).until isSettled
  check "cad preview: the next values get another worker" (okOn w.sh.st && (← b.live).size == 2)
    (said w.sh.st)
  App.Cad.closeAll w.sh
  let (b, w) ← world (trusted := false)
  let w ← (w.act (openHole "1/4")).until done
  let w ← w.pass 100
  let sent ← (← b.all.get).foldlM (fun n m => return n + (← m.starts.get)) 0
  check "cad preview: in a folder that is not trusted nothing runs, and the form says why"
    (has (said w.sh.st) "Restricted Mode" && sent == 0) s!"{said w.sh.st} {sent}"
  App.Cad.closeAll w.sh

private def slowStart (check : Check) : IO Unit := do
  let (b, w) ← world
  b.slow.set true
  let w ← (w.act (openHole "1/4")).pass (Cad.Trial.limitMs + 2000)
  check "cad preview: while its worker starts, a preview is awaited longer than the limit"
    ((tried? w.sh.st).isNone && w.sh.st.form?.any (·.previewNow? == some .working)) (said w.sh.st)
  b.slow.set false
  let w ← w.until isSettled
  check "cad preview: after a slow start the settled picture still comes"
    (isSettled w.sh.st && okOn w.sh.st) (said w.sh.st)
  App.Cad.closeAll w.sh

private def around (check : Check) : IO Unit := do
  let (b, w) ← world
  let w ← (w.act (openHole "1/4")).until isSettled
  -- the text changes meanwhile
  let edited := w.act fun s =>
    let i := (s.docs.findIdx? (·.kind == .text)).getD 0
    if s.docs.any (·.kind == .text) then
      ({ s with active := i }.editRanges #[⟨⟨0, 0⟩, ⟨0, 0⟩, "-- a note\n"⟩] none).1
    else (s.swapped.editRanges #[⟨⟨0, 0⟩, ⟨0, 0⟩, "-- a note\n"⟩] none).1.swapped
  check "cad preview: an edit of the text takes the preview away" ((tried? edited.sh.st).isNone) ""
  let edited ← edited.until isSettled
  let last ← (← b.nth 1).texts.get
  check "cad preview: and it is made again for the new text, which stays as it was typed"
    (isSettled edited.sh.st && last.back?.any (·.startsWith "-- a note") &&
      source edited.sh.st == "-- a note\n" ++ text) (said edited.sh.st)
  -- OK while it is being made: it waits for the preview, then the answer is given
  let w := edited.act (retype "3/8")
  let w := w.act fun s => (evs s [.key .enter {}]).1
  check "cad preview: OK waits for the preview" (w.sh.st.form?.isSome) ""
  let w ← w.until (·.form?.isNone)
  check "cad preview: and follows it" (w.sh.st.formAnswer?.any (·.values?.isSome)) (said w.sh.st)
  check "cad preview: OK writes what the preview showed, as one undo step"
    (radiusOf (source w.sh.st) == some "3/8" && w.sh.st.allDocs.any (·.undo.past.length == 2))
    (source w.sh.st)
  let w ← w.pass 100
  check "cad preview: after OK its worker is ended" ((← b.live).size == 1) ""
  -- another form at once
  let w ← (w.act (openHole "1/4")).until isSettled
  let next := w.act (openHole "1/2")
  check "cad preview: a new form never shows the preview of the one before"
    ((tried? next.sh.st).isNone) ""
  let next ← next.until isSettled
  let texts ← (← b.live).mapM (·.texts.get)
  check "cad preview: it gets its own" ((texts.back?.bind (·.back?)).bind radiusOf == some "1/2") ""
  -- the view closed under the form
  let shut := next.act fun s =>
    match s.docs.findIdx? (·.kind.isCad) with
    | some i => (s.closeTabNow i).1
    | none => match s.swapped.docs.findIdx? (·.kind.isCad) with
      | some i => (s.swapped.closeTabNow i).1
      | none => s
  let shut ← shut.pass 200
  check "cad preview: without a CAD view there is no preview and no worker"
    (shut.sh.st.trial?.isNone && (← b.live).isEmpty) s!"{(← b.live).size}"
  App.Cad.closeAll shut.sh

/-- What `Diff.of` says of two solids: the marks of the faces, and whether nothing changed. -/
private def diffOf (a b : LeanKernel.Solid) (da db : Float) : Option (Array Cad.Mark × Bool) := do
  let sa ← (LeanTests.Support.CadModel.shapeOfSolid a da).toOption
  let sb ← (LeanTests.Support.CadModel.shapeOfSolid b db).toOption
  let r := Cad.Diff.of sa sb
  return (r.marks.filterMap fun (p, m) => if p matches .face _ then some m else none, r.same)

private def differences (check : Check) : IO Unit := do
  let plate := block (vec 0 0 0) (vec 4 2 (1 / 2))
  let hole := cylinder (vec 2 1 (-1)) (vec 2 1 1) (1 / 4)
  let boss := cylinder (vec 1 1 (1 / 4)) (vec 1 1 1) (1 / 4)
  let drilled := plate \ hole
  let go (name : String) (a b : LeanKernel.Solid) (ok : Array Cad.Mark × Bool → Bool) :
      IO Unit := do
    let r := diffOf a b 0.004 0.016
    check s!"cad preview: {name}" (r.any ok) s!"{repr r}"
  go "a solid that stays the same, coarse beside fine, has no difference" drilled drilled (·.2)
  go "a hole is a cut" plate drilled fun (m, _) => !m.isEmpty && m.all (· == .cut)
  go "a hole that is filled is added" drilled plate fun (_, same) => !same
  go "a boss is added" plate (plate ∪ boss) fun (m, _) => !m.isEmpty && m.all (· == .added)
  go "both at once" plate (drilled ∪ boss) fun (m, _) =>
    m.contains .added && m.contains .cut
  go "a plate that is shorter is cut at its end" plate (block (vec 0 0 0) (vec 3 2 (1 / 2)))
    fun (m, _) => m == #[.cut]

/-! ## With the worker's own handlers -/

open LeanTests.LoftMode (T) in
/-- The failures with the real writer and the real handlers. -/
def failures (env : Lean.Environment) : IO (Array String) := do
  let out ← IO.mkRef #[]
  let check (name : String) (ok : Bool) : T Unit := do
    LeanTests.Support.tried name ok
    unless ok do out.modify (·.push s!"{name}: {said (← get).st}\n{← LeanTests.LoftMode.text}")
  let vec (x y z : String) : Form.Value := .vector #[x, y, z]
  let part (plate : String) : String := s!"open LeanKernel Solid\n\n{plate}\n\n#cad plate\n"
  let hole : T Unit := do
    modify fun w => { w with st := (w.st.openOperation "cylinder").1 }
    LeanTests.FeatureOps.fill "p" (vec "2" "1" "-1")
    LeanTests.FeatureOps.fill "q" (vec "2" "1" "1")
    LeanTests.FeatureOps.fill "r" (.text "1/4")
    LeanTests.FeatureOps.fill "result" (.choice "cut")
    LeanTests.LoftMode.rest
  -- (a split needs the sketcher)
  let good := "import SketchView\n" ++
    part "def plate : Res Solid := .ok (block (vec 0 0 0) (vec 4 2 (1/2)))"
  LeanTests.LoftMode.within (draws := true) (tries := true) env good do
    hole
    -- (this window draws so roughly that nothing small is marked)
    check "the preview shows the part with the hole" (isSettled (← get).st &&
      (tried? (← get).st).any (·.scene.scene.faces.any (·.surface == "cylinder")))
    check "and the text stays" ((← LeanTests.LoftMode.text) == good)
    LeanTests.FeatureOps.fill "r" (.text "10")
    LeanTests.LoftMode.rest
    check "a cut that leaves nothing is no refusal, and is said"
      (has (said (← get).st) "Nothing is left" && okOn (← get).st && (tried? (← get).st).isNone)
    -- a split takes nothing away: two bodies, and the marks say only which of them is inside
    LeanTests.FeatureOps.press "form.cancel"
    modify fun w => { w with st := (w.st.openOperation "split").1 }
    LeanTests.FeatureOps.fill "by" (.choice "point")
    LeanTests.FeatureOps.fill "point" (vec "2" "0" "0")
    LeanTests.FeatureOps.fill "normal" (vec "1" "0" "0")
    LeanTests.LoftMode.rest
    check "a split shows its bodies, and which is inside" (isSettled (← get).st &&
      (tried? (← get).st).any fun r => r.marks.all (·.2 == .inside) && !r.same &&
        (r.scene.scene.bodies.map (·.color)).toList.eraseDups.length == 2 &&
        r.scene.scene.coming == 0 && has (RunCadPreview.statusText r) "Yellow is the inside" &&
        !has (RunCadPreview.statusText r) "cut away")
    let seen := (tried? (← get).st).map fun r =>
      s!"{repr r.marks} {r.scene.scene.bodies.size} {r.scene.scene.coming} {r.same}"
    check s!"one of them is marked as inside ({seen})"
      ((tried? (← get).st).any (·.marks.size == 6))
    check "and the text stays with it too" ((← LeanTests.LoftMode.text) == good)
  -- an earlier feature is changed: the picture shows the end of the part
  let soft := part ("def plate : Res Solid := .ok (block (vec 0 0 0) (vec 4 2 (1/2)))\n\n" ++
    "def soft : Res Solid := do (← plate).filleted (fun p => p.x == 4 && p.y == 2) (1/8)")
    |>.replace "#cad plate" "#cad soft"
  LeanTests.LoftMode.within (draws := true) (tries := true) env soft do
    let p ← LeanTests.LoftMode.pane
    let some fs := p.parts.of? p.version | throw (IO.userError "no features")
    let some f := fs.features.find? (·.name == "plate") | throw (IO.userError "no plate")
    let .ok (spec, values) := RunFeatureOps.editForm fs f | throw (IO.userError "no form")
    modify fun w =>
      { w with st := (w.st.openForm spec LeanTests.LoftMode.src (some "plate") values).1 }
    LeanTests.FeatureOps.fill "hi" (vec "4" "2" "1")
    LeanTests.LoftMode.rest
    check "a change of an earlier feature shows the end of the part" (isSettled (← get).st &&
      (tried? (← get).st).any fun r => r.marks.any (·.2 == .added) &&
        r.scene.scene.faces.any (·.surface == "cylinder"))
    LeanTests.FeatureOps.fill "hi" (vec "4" "1/16" "1")
    LeanTests.LoftMode.rest
    check "a refusal of the kernel is said, turns OK off and shows no preview"
      (has (said (← get).st) "Refused: " && !okOn (← get).st && (tried? (← get).st).isNone)
    check "and the text stays that of the user" ((← LeanTests.LoftMode.text) == soft)
  for (what, plate) in [("sorry", "def plate : Res Solid := sorry"),
      ("an axiom", "axiom side : Rat\n\nnoncomputable def plate : Res Solid := \
        .ok (block (vec 0 0 0) (vec side 2 1))"),
      ("unsafe code", "unsafe def plate : Res Solid := .ok (block (vec 0 0 0) (vec 4 2 1))")] do
    LeanTests.LoftMode.within (draws := true) (tries := true) env (part plate) do
      hole
      check s!"a part with {what} gets no picture" ((tried? (← get).st).isNone &&
        !has (said (← get).st) "Preview. ")
  out.get

/-- The preview with the real writer and handlers of the CAD worker. -/
def written (check : Check) : IO Unit :=
  LeanTests.Support.inHeader check "cad preview, written" failures

private def outlines (check : Check) : IO Unit := do
  -- the wall of a hole through a plate, from the side and along its axis
  let r : Option (Array FloatArray × Array FloatArray × Nat) := do
    let sh ← (LeanTests.Support.CadModel.shapeOfSolid (solidIn (holeLead ++ "1/4")) 0.004).toOption
    let f ← sh.faces.find? (·.surface == "cylinder")
    return (sh.outline f ⟨0, 1, 0⟩, sh.outline f ⟨0, 0, -1⟩, f.triCount)
  -- the height of all lines together: the plate is 1/2 thick, so two sides have 1
  let height (ls : Array FloatArray) : Float :=
    ls.foldl (fun h l => h + (l.get! 2 - l.get! 5).abs) 0
  check "cad preview: from the side the wall of a hole shows its two sides through the part"
    (r.any fun (side, _, _) => (height side - 1).abs < 0.05)
    s!"{r.map fun (a, b, n) => (height a, a.size, height b, b.size, n)}"
  check "cad preview: and along its axis only its rims"
    (r.any fun (_, top, _) => !top.isEmpty && height top < 1e-6)
    s!"{r.map fun (_, b, _) => (height b, b.size)}"

/-- Runs the checks of this module, reporting each through `check`. -/
def run (check : Check) : IO Unit := LeanTests.CadView.withSceneFolder check do
  differences check
  outlines check
  first check
  typing check
  refusals check
  slowStart check
  around check

end LeanTests.CadPreview
