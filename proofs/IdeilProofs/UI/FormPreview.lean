/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.Update

/-!
# A delayed preview at the boundary between forms

The view and its trial have separate workers. The form's OK request can finish while
the trial worker still owes the form a picture. Both event orders matter.
-/

namespace IdeilProofs.FormPreview

open Ideil.Core Ideil.UI

/-- Closing a form clears the trial before the next frame. The drawing uses the document's
pane again and a late worker message cannot restore a preview through the trial handler. -/
theorem closedTrial :
  ∀ (s : State) (m : AppMsg) (p : Ideil.UI.Cad.Pane),
    s.closeForm.trial? = none ∧ s.closeForm.trialMsg? m = none ∧
    s.closeForm.trialShown? p = none ∧ s.closeForm.cadDrawn p = p := by
  intro s m p
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- A failed shape or feature-state request from an earlier stage releases its request slot
without touching the form, except for a refusal to run the worker. A new text version
also excludes all earlier failures, including after the next shape starts. -/
theorem earlierFailure :
  ∀ (s : State) (t : Ideil.UI.Cad.Trial) (src : System.FilePath) (n : Nat)
    (a : Ideil.UI.Cad.Ask) (why : String) (restricted : Bool),
    s.trial? = some t → t.sid ≠ 0 → t.asking = some n →
    (a.version ≠ t.version ∨
      (restricted = false ∧ (a matches .scene .. | .state ..) = true ∧ t.stage ≠ .shape)) →
    s.trialMsg? (.cadFailed src t.sid n a why restricted) =
      some ({ s with trial? := some { t with asking := none } }, #[]) := by
  intro s t src n a why restricted trial live pending stale
  let cleared := { s with
    trial? := s.trial?.map fun (v : Ideil.UI.Cad.Trial) => { v with asking := none } }
  have hc : cleared = { s with trial? := some { t with asking := none } } := by
    simp only [cleared, trial, Option.map_some]
  have nonzero : (t.sid == 0) = false := by simp [live]
  rw [← hc]
  simp only [State.trialMsg?, trial, bind, Option.bind, pending, nonzero, bne_self_eq_false,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  split
  · rw [ite_eq_left]
    · rfl
    · apply Bool.or_eq_true_iff.mpr
      rcases stale with old | ⟨ordinary, shape, inactive⟩
      · exact .inl (bne_iff_ne.mpr old)
      · have outside : (t.stage != .shape) = true := by
          cases h : t.stage <;> first | rfl | exact False.elim (inactive h)
        subst restricted
        exact .inr (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, shape⟩, outside⟩)
  · rfl

/-- The source shared by the view, form and trial. -/
private def src : System.FilePath := "/work/Part.lean"

/-- A Block form and its source tab. The document worker already knows the feature. -/
private def start : State :=
  let raw := "def block1 := LeanKernel.Solid.block ⟨0,0,0⟩ ⟨10,10,10⟩\n#cad block1\n"
  let tab := ({ uid := 7, doc := { path := src } } : EditorDoc).readText raw
  let gen := (tab.uid, tab.editGen)
  let op := (Ideil.Core.Cad.Ops.find? "block").getD default
  let fs : Ideil.Core.Cad.Features :=
    { version := 1, features := #[{ decl := `block1, name := "block1", span := default }] }
  let view : EditorDoc :=
    { uid := 8, kind := .cad src
      cad :=
        { src, sid := 23, version := 1, srcGen := some gen, parts := { list? := some fs }
          text := raw, solids := #[{ decl := `block1 }], pick := some `block1, listed := some 1 } }
  let s : State := { isGui := true, docs := #[view, tab] }
  (s.openForm (Form.ofOp op true "block1") src (some "block1")).1

/-- Give the trial worker a session and a pending request, as the shell does. -/
private def asked (s : State) (n : Nat) : State :=
  { s with trial? := s.trial?.map fun t => { t with sid := 41, asking := some n } }

/-- A successful document worker reply with no changes to the file. -/
private def noChanges (s : State) (n : Nat) : State :=
  let t := s.modifyCad src fun p => { p with asking := some n }
  (t.update (.app (.cadEdits src 23 n n { version := 1, edits := #[] }))).1

/-- The first preview has reached its coarse scene request. -/
private def trial : State :=
  let started := (start.update (.tick 1)).1
  let placed := (started.update (.tick 2)).1
  let changed := noChanges placed 1
  let listed := ((asked changed 2).update (.app (.cadListed src 41 2 2 #[{ decl := `block1 }]))).1
  asked listed 3

/-- Confirm twice while the preview is pending to request the real write. -/
private def pending : State :=
  let once := (trial.update (.key .enter {})).1
  (once.update (.key .enter {})).1

#guard trial.trialAsk? matches some (.scene 2 `block1 _)
#guard trial.formHasKeys && trial.form?.any fun f => !f.touched && f.problem?.isNone
#guard pending.form?.any fun f => f.gen == 0 && f.writing? == some (2, false)
#guard pending.cur.cad.writing?.any fun w => w.use == .write && (w.edit matches .change ..)

/-- The coarse triangle supplied by the trial worker for the original Block. -/
private def reply : AppMsg :=
  .cadSceneRead src 41 3 2 `block1
    { scene :=
        { sceneHash := "block-scene"
          verts := ⟨#[0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1]⟩
          tris := #[0, 1, 2] }
      divisions := Ideil.UI.Cad.coarseDivisions }

/-- A completed write, before the preview or the next tick. -/
private def closed : State := noChanges pending 2

/-- Replace the closed form without an intervening tick in the reducer. -/
private def reopened : State :=
  (closed.update (.app (.openOperation "cylinder"))).1

/-- The form reports success and the trial holds the supplied triangle. -/
private def shown (s : State) : Bool :=
  s.trial?.any (fun t => t.shown?.any (·.scene.scene.sceneHash == "block-scene")) &&
    ((s.form?.bind (·.previewNow?)) matches some .built)

#guard pending.form?.any fun f => f.spec.op == "block" && f.gen == 0
#guard pending.trialAsk? matches some (.scene 2 `block1 _)
#guard shown (pending.update (.app reply)).1
#guard closed.form?.isNone
#guard reopened.form?.any fun f => f.spec.op == "cylinder" && f.gen == 0
#guard reopened.form?.bind (·.previewNow?) matches some .working
#guard !shown (reopened.update (.app reply)).1
#guard (reopened.update (.app reply)).1.form?.bind (·.previewNow?) matches some .working

/-- A failed scene prompts a request for the reason from the worker. -/
private def waiting : State :=
  let bad := AppMsg.cadFailed src 41 3 (.scene 2 `block1 Ideil.UI.Cad.coarseDivisions)
    "No scene" false
  asked (trial.update (.app bad)).1 4

/-- An ordinary failure of the request for the feature state. -/
private def lost : AppMsg := .cadFailed src 41 4 (.state 2 `block1) "Worker closed" false

/-- A valid field edit delivered before that failure in the same batch. -/
private def edited : State :=
  let ticked := (waiting.update (.tick 5)).1
  (ticked.update (.key (.char '2') {})).1

/-- The failure arrives while the new field value waits for its edits. -/
private def failsLate : State := (edited.update (.app lost)).1

#guard waiting.trialAsk? matches some (.state 2 `block1)
#guard (waiting.update (.app lost)).1.form?.bind (·.previewNow?) matches some (.unfinished _)
#guard edited.form?.any fun f => f.touched && f.gen == 1 && f.problem?.isNone
#guard edited.trial?.any fun t => t.asking == some 4 && (t.stage matches .due _)
#guard failsLate.trial?.any (·.asking.isNone)

#guard failsLate.form?.bind (·.previewNow?) matches some .working
#guard failsLate.trial?.any fun t => t.stage matches .due _

/-- The worker follows its coarse scene with the settled one. Its next ask number
is assigned the same way as in App.CadPreview.sync. The last job is the unchanged
write. The shell can present the resulting state before the next tick. -/
private def coarse : State := (pending.update (.app reply)).1

/-- The shell dispatches the settled scene request after the coarse one. -/
private def requested : State :=
  { coarse with trial? := coarse.trial?.map fun t => { t with asking := some 4 } }

/-- The same triangle delivered for the settled request. -/
private def settledReply : AppMsg :=
  match reply with
  | .cadSceneRead file sid _ v d scene =>
    .cadSceneRead file sid 4 v d { scene with divisions := Ideil.UI.Cad.settledDivisions }
  | m => m

/-- The trial has the settled scene and no pending picture. -/
private def settled : State := (requested.update (.app settledReply)).1

/-- The result available for presentation at the end of the batch. -/
private def finalFrame : State := noChanges settled 2

/-- The pane selected for drawing includes the supplied trial triangle. -/
private def drawsPreview (s : State) : Bool :=
  (s.cadDrawn s.cur.cad).scene.any (·.scene.sceneHash == "block-scene")

#guard coarse.trialAsk? == some (.scene 2 `block1 Ideil.UI.Cad.settledDivisions)
#guard shown settled && drawsPreview settled
#guard settled.trial?.any fun t => t.stage == .rest && t.asking.isNone
#guard finalFrame.form?.isNone && finalFrame.cur.cad.scene.isNone
#guard !drawsPreview (finalFrame.update (.tick 2)).1

#guard (finalFrame.trialShown? finalFrame.cur.cad).isNone
#guard !drawsPreview finalFrame
#guard !drawsPreview (finalFrame.update (.app settledReply)).1

/-- A current refusal is shown. A refusal for the old generation cannot reject the new
one. A different worker or request cannot release this worker's request slot. -/
private def refused : AppMsg :=
  .cadStated src 41 4 2 `block1 (.refused "invalid block" "block" none)

#guard (waiting.update (.app refused)).1.form?.bind (·.previewNow?) matches some (.refused _)
#guard (waiting.update (.app refused)).1.form?.any fun f => !f.status.ok
#guard (edited.update (.app refused)).1.form?.bind (·.previewNow?) matches some .working
#guard (edited.update (.app refused)).1.trial?.any (·.asking.isNone)
#guard edited.trialMsg? (.cadFailed src 42 4 (.state 2 `block1) "lost" false) matches none
#guard
  let e := AppMsg.cadFailed src 41 3 (.state 2 `block1) "lost" false
  (edited.update (.app e)).1.trial?.any (·.asking == some 4)

/-- The new document worker reply may arrive before the old state answer. The new
shape already has another version even though the old request is still pending. -/
private def nextEdits : State :=
  (edited.update (.tick (10 + Ideil.UI.Cad.Trial.pauseMs))).1

/-- The next edit reply replaces the low corner’s first coordinate. -/
private def movedCorner (s : State) : State :=
  let t := s.modifyCad src fun p => { p with asking := some 2 }
  let i := "def block1 := LeanKernel.Solid.block ⟨".length
  let es : Ideil.Core.Cad.FeatureEdits :=
    { version := 1
      edits := #[{ start := ⟨0, i⟩, stop := ⟨0, i + 1⟩, oldText := "0", newText := "2" }] }
  (t.update (.app (.cadEdits src 23 2 2 es))).1

/-- The next shape starts while the previous state request is still pending. -/
private def nextShape : State := movedCorner nextEdits

#guard nextEdits.trial?.any fun t => t.asking == some 4 && t.stage == .edits 2
#guard nextShape.trial?.any fun t => t.asking == some 4 && t.stage == .shape && t.version == 3
#guard nextShape.trial?.any fun t => t.text.contains "⟨2,0,0⟩"
#guard (nextShape.update (.app lost)).1.trial?.any fun t => t.asking.isNone && t.stage == .shape
#guard (nextShape.update (.app lost)).1.form?.bind (·.previewNow?) matches some .working

/-- The next edit advances through a new list and a new scene. The same session can
continue, but both answers carry the new version and fresh request numbers. -/
private def resumed : State :=
  let s := (failsLate.update (.tick (10 + Ideil.UI.Cad.Trial.pauseMs))).1
  let s := movedCorner s
  let listed := AppMsg.cadListed src 41 5 3 #[{ decl := `block1 }]
  let s := ((asked s 5).update (.app listed)).1
  asked s 6

#guard resumed.trialAsk? matches some (.scene 3 `block1 _)
#guard
  match reply with
  | .cadSceneRead file sid _ _ d scene =>
    let msg := AppMsg.cadSceneRead file sid 6 3 d scene
    let s := (resumed.update (.app msg)).1
    shown s && s.trial?.any (fun t => t.shown?.any (·.scene.version == 3))
  | _ => false

/-- Invoke the generic Apply action directly. The Block form has no Apply button. -/
private def pressApply (s : State) : State :=
  match s.form? with
  | none => s
  | some f =>
    let (f, act) := f.press .apply
    (s.formAct f act).1

/-- A successful Apply keeps the session for the next generation. -/
private def applied : State := noChanges (pressApply (pressApply trial)) 2

#guard applied.form?.any fun f => f.gen == 1 && f.writing?.isNone
#guard applied.trial?.any (·.sid == 41)
#guard (trial.update (.key .esc {})).1.form?.isNone
#guard (trial.update (.key .esc {})).1.trial?.isNone

/-- When the old write closes the form in a job, the next input follows a tick. -/
private def afterTick : State :=
  let t := (closed.update (.tick 10)).1
  (t.update (.app (.openOperation "cylinder"))).1

#guard afterTick.form?.any fun f => f.spec.op == "cylinder" && f.gen == 0
#guard !shown (afterTick.update (.app reply)).1
#guard (afterTick.update (.app reply)).1.form?.bind (·.previewNow?) matches some .working

/-- The user switches straight from an untouched form to another operation. The previous
scene request is still in flight. A tick, the command and a completed job are in the
order in which the shell delivers them. -/
private def replacing : State :=
  let s := (trial.update (.tick 4)).1
  (s.update (.app (.command (.cadOperation "cylinder")))).1

/-- A scene request that exceeded the drawing limit. -/
private def expired : AppMsg :=
  .cadFailed src 41 3 (.scene 2 `block1 Ideil.UI.Cad.coarseDivisions)
    Ideil.UI.Cad.Pane.lateDrawing false

/-- The previous timeout delivered to the replacement form. -/
private def later : State := (replacing.update (.app expired)).1

#guard replacing.form?.any fun f => f.spec.op == "cylinder" && f.gen == 1
#guard replacing.form?.bind (·.previewNow?) matches some .working
#guard !shown (replacing.update (.app reply)).1

#guard replacing.trial?.any fun t => t.sid == 0 && t.asking.isNone
#guard later.trial?.any fun t => !t.stopped
#guard later.form?.bind (·.previewNow?) matches some .working

/-- Scene failures take the same path as failed states. The current timeout is
visible, the old timeout after a new value is ignored. -/
private def newer : State :=
  let ticked := (trial.update (.tick 5)).1
  (ticked.update (.key (.char '2') {})).1

#guard (trial.update (.app expired)).1.trial?.any (·.stopped)
#guard (trial.update (.app expired)).1.form?.bind (·.previewNow?) matches some (.unfinished _)
#guard newer.trial?.any fun t => t.asking == some 3 && (t.stage matches .due _)
#guard (newer.update (.app expired)).1.form?.bind (·.previewNow?) matches some .working
#guard (newer.update (.app expired)).1.trial?.any fun t => !t.stopped && t.asking.isNone

/-- A worker asks for the list even while the first edit waits. A normal list
failure records a reason. A refusal to run this worker must still stop it. -/
private def warm : State := asked (start.update (.tick 1)).1 1

/-- The worker refuses to run and the form shows that the preview could not finish. -/
private def denied (s : State) (n : Nat) (a : Ideil.UI.Cad.Ask) : Bool :=
  let t := (s.update (.app (.cadFailed src 41 n a "Restricted" true))).1
  t.trial?.any (·.stopped) && ((t.form?.bind (·.previewNow?)) matches some (.unfinished _))

#guard warm.trialAsk? matches some (.list 1)
#guard
  let s := (warm.update (.app (.cadFailed src 41 1 (.list 1) "No list" false))).1
  s.trial?.any fun t => t.asking.isNone && t.why?.isSome && !t.stopped
#guard denied warm 1 (.list 1)
#guard denied edited 4 (.state 2 `block1)
#guard denied newer 3 (.scene 2 `block1 Ideil.UI.Cad.coarseDivisions)

end IdeilProofs.FormPreview
