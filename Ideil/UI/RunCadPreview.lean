/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.CadDrawn
import Ideil.UI.FormEdit
import Ideil.UI.RunFeatureOps

/-!
# The preview of an operation

What keeps the preview of the open form (`Cad.Trial`) in step with the form and the document.

* `State.trialFollow` runs after every event. A change of the values or of the document drops what
  is shown. After a pause it asks the document's worker for the edits of the change, with
  `Cad.EditUse.keep`, so that nothing is written, and hands the text that they give to the
  worker of the trial.
* `State.trialMsg?` takes the answers of that worker. A scene becomes the picture, and the form gets
  its word: built, refused by the kernel with its reason, or given up (`State.formPreview`).

Every stop of the work but a refusal leaves OK working: a trust that refuses the folder, a worker
that ended, a trial that takes too long. A form that closed has no trial, and its worker ends
(`Ideil.UI.App.CadPreview.sync`).

## References

* `docs/design/form.md`: the form and its preview.
* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.UI

open Ideil.Core Ideil.Term

namespace RunCadPreview

/-- What the form says when there is no picture to show a preview in. -/
def noViewText : String := "the CAD view of this file is not open."

/-- What the form says when the text of the trial shows no solid. -/
def noSolidText : String := "the text shows no solid."

/-- What the form says when the solid of the trial is empty. -/
def nothingText : String := RunCadTree.nothingText

/-- What the form says when the preview shows no change and no boundary tells more. -/
def unchangedText : String := "It changes nothing that the preview can show."

/-- The sign between the part and the solid of the form `f` of a new feature, which is empty for a
feature with another change, and the place of the feature in `fs` that it starts from. It is `none`
for a feature that is a part of its own and for a change of a feature. -/
def signed? (fs : Cad.Features) (f : Form) : Option (String × Option Nat) := do
  if f.target?.isSome then none
  let o ← Cad.Ops.find? f.spec.op
  let vs := f.values
  let sign? : Option String := match o.shape with
    | .joins sign => some sign
    | .changes => none
    | .makes => if !o.sign.isEmpty then some o.sign else
      Cad.Ops.placing.findSome? fun d => match d.kind with
        | .choice os => (os.find? (·.id == vs.choice d.id)).map (·.text)
        | _ => none
  if o.shape matches .makes && !sign?.any (!·.isEmpty) then none
  return (sign?.getD "",
    (vs.picks "input")[0]?.bind fun p => (FormEdit.feature? fs p.label).toOption)

/-- The new feature of the form `f` as the text of the trial declares it, when its boundary says
whether it does anything: with a sign, in the namespace of the feature that it starts from. -/
def judge? (fs : Cad.Features) (f : Form) : Option Lean.Name := do
  let split := f.spec.op == "split" && (f.values.picks "only").isEmpty
  if split then
    if let some target := f.target? then return target.toName
  let (sign, start?) ← signed? fs f
  if sign.isEmpty && !split then none
  let start ← fs.features[← start?]?
  let name := (f.values.text FormEdit.nameId).trimAscii.toString
  if name.isEmpty then none
  let inside : Lean.Name := match start.decl with
    | .str p _ => p
    | _ => .anonymous
  return inside ++ name.toName

/-- What the form `f` of a new feature says when it does nothing to the part, `fs` being the
features of the document. `judged?` is what the boundaries say (`Cad.Trial.judged?`), which is sure
and goes before the picture; `same` is true when the preview shows no change. -/
def idleText? (fs : Cad.Features) (f : Form) (judged? : Option Cad.Built) (same : Bool) :
    Option String := do
  if f.spec.op == "split" && (f.values.picks "only").isEmpty then
    if let some names := judged?.bind RunCadTree.skipped? then
      return s!"Split leaves {names} unchanged."
  let (sign, start?) ← signed? fs f
  if let some (.built _ _ effect) := judged? then
    match effect with
    | .nothing => return nothingText
    | .sameAs of =>
      if (start?.bind (fs.features[·]?)).any fun i => of.contains i.decl then
        if let some why := RunCadTree.idleText? sign then return why
    | .untold | .overlap .. | .mixed .. => pure ()
  if !same then none
  if let (some i, some last) := (start?, (RunFeatureOps.shownBy fs).back?) then
    if i != last then
      let name (i : Nat) : String := (fs.features[i]?.map (·.name)).getD ""
      return s!"The part does not get it: it starts from {name i}, and the part ends with \
        {name last}. Choose {name last} as its feature."
  -- (a new feature with another boundary changes the part, also when the picture misses a face)
  if judged? matches some (.built ..) then none
  return unchangedText

/-- What the form says when the GPU does not draw the scene of the preview. -/
def noPassText (why : String) : String := s!"{why}."

/-- What the form says of a part that leancad refused before the change too. -/
def beforeText (why : String) : String := s!"the part was refused before this change ({why})."

/-- What Lean says of a definition with an error. -/
def brokenText : String := "Lean finds an error in the part with these values"

/-- The refusal `why` of the operation `op`, in the feature `origin?` when it is another one. -/
def refusedText (why op : String) (origin? : Option Lean.Name) : String :=
  let why := RunCad.shownWords why
  let why := if op.isEmpty then why else s!"{op}: {why}"
  match origin? with
  | some n => s!"{why} (in {RunCad.shownWords (toString n)})"
  | none => why

end RunCadPreview

namespace State

open RunCadPreview

/-! ### The course of a trial -/

/-- `s` with its trial changed by `f`. -/
private def modifyTrial (s : State) (f : Cad.Trial → Cad.Trial) : State :=
  { s with trial? := s.trial?.map f }

/-- The trial ends with the word `word` for the form. With `stop` its worker is ended. What is shown
stays only after `.built` and `.idle`. -/
private def trialEnd (s : State) (word : Form.Preview) (stop : Bool := false) :
    State × Array Cmd :=
  match s.trial?.bind (·.aim?) with
  | none => (s, #[])
  | some aim =>
    let s := s.modifyTrial fun t =>
      let shown? := if word matches .built | .idle _ then t.shown? else none
      let t := { t with stage := .rest, shown?, okAt? := none }
      if stop then { t with stopped := true, sid := 0, asking := none, ready := false } else t
    let s := match s.trial? with
      | some t => match t.shown? with
        | some r => if r.scene.scene.coming == 0 then s else
          s.modifyCad t.src fun p => p.fitVisible r.scene.scene
        | none => s
      | none => s
    s.formPreview aim.form word

/-- The word for the form about the picture of the trial: that it is there, or that the feature does
nothing. -/
private def trialWord (s : State) : Form.Preview := Id.run do
  let (some t, some f) := (s.trial?, s.form?) | return .built
  let some fs := s.cadFeaturesNow? f.src | return .built
  return ((idleText? fs f t.judged? (t.shown?.any (·.same))).map .idle).getD .built

/-- The place of the solid shown among the solids of the document's view, and their number. -/
private def shownPlace (p : Cad.Pane) : Nat × Nat :=
  let ss := p.solids.filter (!·.sketch)
  ((ss.findIdx? (some ·.decl == p.pick)).getD ss.size, ss.size)

/-- The feature that the open form makes or changes, while the picture shows the feature that it
starts from (`State.inputPeek?`): the preview is then of that one feature, and not of the whole
part. -/
private def peekedFeature? (s : State) : Option Lean.Name := do
  let k ← s.inputPeek?
  let f ← s.form?.filter (·.src == k.src)
  match f.target? with
  | some t =>
    let fs ← (← s.paneOf? k.src).parts.list?
    return (← fs.features.find? (·.decl.toString == t)).decl
  | none =>
    let name := f.values.text FormEdit.nameId
    if name.isEmpty then none else match k.shown with
      | .str space _ => some (.str space name)
      | _ => none

/-- The next request to the worker of the trial. -/
def trialAsk? (s : State) : Option Cad.Ask := do
  let t ← s.trial?
  let (i, n) := shownPlace ((s.paneOf? t.src).getD {})
  t.next? (s.peekedFeature? <|> t.solid? i n)

/-- The values are tried now: the document's worker is asked for the edits. -/
private def trialStart (s : State) (f : Form) (p : Cad.Pane) : State × Array Cmd :=
  if let some why := p.restricted then s.trialEnd (.unfinished (RunCad.shownWords why)) else
  match s.featureTab? f.src, s.formEdit f.answer with
  | .error why, _ => s.trialEnd (.unfinished why)
  | _, .error why => s.trialEnd (.refused (f.explained why))
  | .ok _, .ok edit =>
    let (s, c) := s.writeFeature f.src edit .keep
    let serial := ((s.paneOf? f.src).map (·.writings)).getD 0
    (s.modifyTrial ({ · with stage := .edits serial, since := s.nowMs }), c)

/-- The document's worker answered for the change `serial`, or the change was given up: the text
goes to the worker of the trial. -/
private def trialEdits (s : State) (p : Cad.Pane) (serial : Nat) : State × Array Cmd :=
  match p.written?.filter (·.serial == serial) with
  | some { result := .ok _, .. } =>
    match s.tentative? p.src with
    | some text => (s.modifyTrial fun t =>
        { t.step "edits" s.nowMs with
          version := t.version + 1, text := Cad.trialText text, readAt := p.readAt
          textAt := s.nowMs, limitFrom := s.nowMs, why? := none, stage := .shape
          judge? := do judge? (← s.cadFeaturesNow? p.src) (← s.form?)
          judged? := none }, #[.redraw])
    | none => s.trialEnd (.unfinished RunCad.changeDroppedText)
  | some { result := .error why, .. } =>
    s.trialEnd (if why.startsWith RunCad.lostLead || why == RunCad.changeDroppedText then
      .unfinished why else .refused ((s.form?.map (·.explained why)).getD why))
  | none =>
    if p.writing?.any (·.serial == serial) then (s, #[]) else
    s.trialEnd (.unfinished RunCad.changeDroppedText)

/-- Update hook: the trial of the open form follows its values and the document, one step for each
call. Without a form that wants a preview there is no trial. -/
def trialFollow (s : State) : State × Array Cmd := Id.run do
  let some f := s.form?.filter (·.spec.previews)
    | return (if s.trial?.isSome then { s with trial? := none } else s, #[])
  let open_ := f.problem?.isNone && f.previewNow? matches some .working | some (.drawing ..)
  let tab? := s.allDocs.find? fun d => d.kind == .text && d.doc.path == f.src
  let (some p, some tab) := (s.paneOf? f.src, tab?)
    | let s := { s with trial? := none }
      return if open_ then s.formPreview f.gen (.unfinished noViewText) else (s, #[])
  let t := (s.trial?.filter (·.src == f.src)).getD
    { src := f.src, text := Cad.trialText p.text, readAt := p.readAt }
  let aim : Cad.Trial.Aim := { form := f.gen, doc := (tab.uid, tab.editGen) }
  if t.aim? != some aim then
    -- other values, or another text: what is shown is of the past
    let typed := t.aim?.any (·.form != f.gen) && (f.textAt? f.focus).isSome
    let at_ := s.nowMs + if typed then Cad.Trial.pauseMs else 0
    let stage := if f.problem?.isSome then .rest else .due at_
    let moved := t.aim?.any (·.form == f.gen)
    let t := { t with
      aim? := some aim, stage, shown? := none, movedAt := s.nowMs, steps := #[], okAt? := none
      stopped := false }
    let s := { s with trial? := some t }
    -- (the word was about the document before its change)
    let s := if moved then { s with form? := some { f with preview? := none } } else s
    return (s, #[.redraw])
  -- OK waits for a short time only
  if t.stage != .rest then
    match f.waiting?, t.okAt? with
    | none, some _ => return ({ s with trial? := some { t with okAt? := none } }, #[])
    | some _, none => return ({ s with trial? := some { t with okAt? := some s.nowMs } }, #[])
    | some _, some at_ =>
      if s.nowMs > at_ + Cad.Trial.okWaitMs then
        return s.trialEnd (.unfinished Cad.Trial.okText)
    | none, none => pure ()
  match t.stage with
  | .rest =>
    -- the pass said that it does not draw the scene
    if let some r := t.shown? then
      if let some n := p.gpu.filter fun n => n.scene == r.scene.id && !n.why.isEmpty then
        return s.trialEnd (.unfinished (noPassText n.why))
    -- (a value was wrong when the trial began, and is right now without a change of the values)
    if open_ then return ({ s with trial? := some { t with stage := .due s.nowMs } }, #[.redraw])
    return (s, #[])
  | .due at_ =>
    if s.nowMs < at_ || p.dueAt.isSome || p.srcGen != some aim.doc ||
        p.writing?.any (·.use == .write) then return (s, #[])
    if p.restricted.isNone && (s.cadFeaturesNow? f.src).isNone then
      -- the change is made from the features of the present text
      if let some (_, why) := p.failed.find? fun (a, _) =>
          a == .list p.version || a == .features p.version then
        return s.trialEnd (.unfinished (RunCad.shownWords why))
      if s.nowMs > at_ + Cad.Trial.startMs then
        return s.trialEnd (.unfinished (Cad.Trial.lateText Cad.Trial.startMs))
      return (s, #[])
    return s.trialStart f p
  | .edits serial =>
    if s.nowMs > t.since + Cad.Trial.startMs then
      return s.trialEnd (.unfinished (Cad.Trial.lateText Cad.Trial.startMs)) true
    return s.trialEdits p serial
  | .shape =>
    let limit := if t.ready then Cad.Trial.limitMs else Cad.Trial.startMs
    if s.nowMs > t.limitFrom + limit then
      -- (a coarse picture that is there stays)
      let s := s.modifyTrial (·.step "late" s.nowMs)
      return s.trialEnd (if t.shown?.isSome then s.trialWord else
        .unfinished (Cad.Trial.lateText limit)) true
    if let some r := t.shown? then
      if let some n := p.gpu.filter fun n => n.scene == r.scene.id && !n.why.isEmpty then
        return s.trialEnd (.unfinished (noPassText n.why))
    return (s, #[])

/-- The marks of the scene `sc` while the form makes a split: the faces of the bodies on the inside,
by their names. A split by several tools marks nothing: nearly every body of it lies inside one of
them, and the colors of the bodies tell more. `none` for every other form. -/
private def splitMarks? (s : State) (sc : Cad.Shape) : Option (Array (Cad.Part × Cad.Mark)) := do
  let f ← s.form?
  let .ok edit := s.formEdit f.answer | none
  let name ← match edit with
    | .insert m name .. => if m.op == "split" then some name else none
    | .change name m => if m.op == "split" then some name else none
    | _ => none
  let last := ((name.splitOn ".").getLast?).getD name
  -- (one tool makes `last.inside` and `last.outside`; several give each body the names of its own
  -- sides, as in `last.up.right` and `last.core`)
  let side? (b : Cad.BodyPart) : Option String :=
    let parts := b.name.splitOn "."
    ((parts.drop (parts.idxOf last)).drop 1).head?
  if sc.bodies.any fun b => (side? b).any fun side => side != "inside" && side != "outside" then
    return #[]
  let marks := (Array.range sc.faces.size).filterMap fun i => do
    let b ← sc.bodyOf? (.face i)
    if (sc.bodies[b]?).any (side? · == some "inside") then
      some (Cad.Part.face i, Cad.Mark.inside) else none
  if marks.isEmpty then none else some marks

/-- The worker of the trial gave the scene `msg` of `decl`: it becomes the picture. -/
private def trialScene (s : State) (t : Cad.Trial) (p : Cad.Pane) (decl : Lean.Name)
    (msg : Cad.SceneMsg) : State × Array Cmd :=
  let (n, coming) := (msg.scene.bodies.size, msg.scene.coming)
  -- the time counts from the last body
  let s := if coming > 0 then s.modifyTrial ({ · with limitFrom := s.nowMs }) else s
  -- the bodies that are drawn stay until the finer scene has all of them
  if coming > 0 && t.shown?.any (·.scene.scene.coming == 0) then (s, #[]) else
  if coming == 0 && !msg.scene.hasTriangles then s.trialEnd (.idle nothingText) else
  let id := p.scenes + 1
  let scene : Cad.SceneData :=
    -- (a body that is hidden in the view stays so)
    { id, version := t.version, decl, scene := msg.scene.hiding p.hidden
      divisions := msg.divisions }
  let s := s.modifyCad t.src fun p =>
    -- A preview is another view of the same part. Keep a manual framing.
    let p := if t.shown?.isNone && !p.manualFrame then { p with fitted := false } else p
    { p with scenes := id }.fitScene scene.scene
  let split? := s.splitMarks? msg.scene
  let shown? := some
    { scene, marks := split?.getD msg.marks, same := split?.isNone && msg.same : Cad.Tried }
  if coming > 0 then
    let s := s.modifyTrial fun t =>
      { (if t.shown?.isNone then t.step "first" s.nowMs else t) with shown? }
    s.formPreview ((t.aim?.map (·.form)).getD 0) (.drawing (n - coming) n) else
  if msg.divisions ≥ Cad.settledDivisions then
    let s := s.modifyTrial ({ ·.step "settled" s.nowMs with shown? })
    s.trialEnd s.trialWord
  else
    let s := s.modifyTrial ({ ·.step "coarse" s.nowMs with shown? })
    -- (the word waits for the state of the new feature)
    if t.unjudged then (s, #[.redraw]) else
    s.formPreview ((t.aim?.map (·.form)).getD 0) s.trialWord

/-- When a preview goes away, resume automatic fitting if the user has not moved.
The document scene may have changed or may still be on the way. -/
def afterPreview (s before : State) : State := Id.run do
  let some t := before.trial? | return s
  if t.shown?.isNone then return s
  if s.trial?.any (fun u => u.src == t.src && u.shown?.isSome) then return s
  return s.modifyCad t.src fun p =>
    if p.manualFrame then p else
    let p := { p with fitted := false }
    if p.picksSketch then
      match p.sketch.data? with
      | some d => { p with camera := p.cameraAt d, fitted := true }
      | none => p
    else match p.shownScene? with
    | some sc => (p.fitScene sc.scene).refreshOverlay
    | none => p

/-- The worker said `b` of the new feature: the form gets its word. -/
private def trialJudged (s : State) (t : Cad.Trial) (b : Cad.Built) : State × Array Cmd :=
  let s := s.modifyTrial ({ ·.step "judged" s.nowMs with judged? := some b })
  s.formPreview ((t.aim?.map (·.form)).getD 0) s.trialWord

/-- The worker of the trial failed on the request `ask`. -/
private def trialFailed (s : State) (t : Cad.Trial) (ask : Cad.Ask) (why : String)
    (restricted : Bool) : State × Array Cmd :=
  let words := RunCad.shownWords why
  if restricted then s.trialEnd (.unfinished words) true else
  if Cad.Pane.isHalt why then
    s.trialEnd (if t.shown?.any (·.scene.scene.coming == 0) then s.trialWord else
      .unfinished Cad.Trial.lateBodyText) true else
  if t.shown?.isSome && ask matches .state .. then s.trialJudged t .notChecked else
  match ask with
  | .scene .. =>
    -- a finer scene that fails leaves the coarse one
    if t.shown?.isSome then
      let s := s.modifyTrial fun t => { t.step "kept" s.nowMs with why? := some words }
      s.trialEnd s.trialWord
    else (s.modifyTrial ({ · with why? := some words }), #[])
  | .state .. => s.trialEnd (.unfinished (t.why?.getD words))
  | _ =>
    if t.stage == .shape then s.trialEnd (.unfinished words) else
    (s.modifyTrial ({ · with why? := some words }), #[])

/-- The state `b` of the solid of a trial whose scene failed. -/
private def trialState (s : State) (t : Cad.Trial) (p : Cad.Pane) (b : Cad.Built) :
    State × Array Cmd :=
  match b with
  | .refused why op origin? =>
    let before := p.parts.stopped?.isSome || p.failed.any fun (a, _) => match a with
      | .scene v d _ => v == p.version && p.pick == some d
      | _ => false
    let own := origin?.any fun n => s.form?.any fun f => f.target?.any fun d => toString n == d
    if before && origin?.isSome && !own then
      s.trialEnd (.unfinished (beforeText (refusedText why op origin?)))
    else s.trialEnd (.refused (refusedText why op origin?))
  | .broken => s.trialEnd (.refused brokenText)
  | _ => s.trialEnd (.unfinished (t.why?.getD noSolidText))

/-- The message `m` when it is an answer of the worker of the trial; `none` for every other message.
An answer about an older text only ends the wait for it. While the next edits are pending,
the text version can still match a scene or state failure from an earlier trial. -/
def trialMsg? (s : State) (m : AppMsg) : Option (State × Array Cmd) := do
  let t ← s.trial?
  let (sid, n) ← match m with
    | .cadListed _ sid n .. | .cadSceneRead _ sid n .. | .cadSceneWaits _ sid n ..
    | .cadStated _ sid n ..
    | .cadFailed _ sid n .. => some (sid, n)
    | _ => none
  if sid == 0 || sid != t.sid then none
  if t.asking != some n then return (s, #[])
  let s := s.modifyTrial ({ · with asking := none })
  let some p := s.paneOf? t.src | return (s, #[])
  return match m with
  | .cadListed _ _ _ v ss =>
    if v != t.version then (s, #[]) else
    let s := s.modifyTrial fun t => { t.step "list" s.nowMs with
      solids? := some (v, ss), ready := true
      -- (the start of the worker does not count for the limit)
      limitFrom := if t.ready then t.limitFrom else s.nowMs }
    if t.stage == .shape && !ss.any (!·.sketch) then s.trialEnd (.unfinished noSolidText)
    else (s, #[.redraw])
  | .cadSceneRead _ _ _ v d sc =>
    if v != t.version || t.stage != .shape then (s, #[]) else s.trialScene t p d sc
  | .cadSceneWaits .. => (s.modifyTrial ({ · with limitFrom := s.nowMs }), #[])
  | .cadStated _ _ _ v decl b =>
    if v != t.version || t.stage != .shape then (s, #[]) else
    if t.shown?.isSome then
      s.trialJudged t (if t.judge? == some decl then b else .notChecked)
    else s.trialState t p b
  | .cadFailed _ _ _ a why r =>
    -- The list can be requested before a shape starts. A refusal to run the worker
    -- applies to the whole session for the current text.
    if a.version != t.version ||
        (!r && (a matches .scene .. | .state ..) && t.stage != .shape) then
      (s, #[])
    else s.trialFailed t a why r
  | _ => (s, #[])

end State

end Ideil.UI
