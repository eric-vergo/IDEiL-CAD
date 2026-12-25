/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Core.TextOrigin
import Ideil.UI.CadFeatures
import Ideil.UI.CadPane

/-!
# The preview of an operation, in the state

While the form of an operation is open, the picture of the part shows what OK would make. A
`Trial` holds what that takes: the text that the document would have (`State.tentative?`), what a
CAD worker of its own answers for that text, and the scene that the picture shows meanwhile. The
document, its CAD view and the answers of its own worker are not touched by it.

A trial is about one generation of the values of the form and one of the document
(`Trial.Aim`). When either moves on, what is shown is dropped at once, and an answer for the
older values changes nothing: the text has a new version, and answers name theirs.

## Main definitions

* `Ideil.UI.Cad.Trial`, `Ideil.UI.Cad.Trial.Stage`: the trial and how far it is.
* `Ideil.UI.Cad.Trial.next?`: the next request to its worker.
* `Ideil.UI.Cad.trialText`: the part of a text that the worker needs.

## References

* `docs/design/form.md`: the form and its preview.
-/

namespace Ideil.UI.Cad

/-- The text `src` up to the end of its last `#cad` command: what stands after it, such as theorems
about the part, does not change the solid. The end of the command is taken to be the next line that
starts at the margin. -/
def trialText (src : String) : String := Id.run do
  let lines := (src.splitOn "\n").toArray
  let marks := commandLines lines
  let some last := (Array.range lines.size).reverse.find? (marks.getD · false) | return src
  let mut stop := last + 1
  while stop < lines.size && (match lines[stop]!.toList with
      | [] => true
      | c :: _ => c.isWhitespace) do stop := stop + 1
  return "\n".intercalate (lines.extract 0 stop).toList ++ "\n"

namespace Trial

/-- What a trial is about. -/
structure Aim where
  /-- The generation of the values (`Form.gen`). -/
  form : Nat
  /-- The document's tab and edit generation. -/
  doc : Nat × Nat
  deriving Repr, BEq, Inhabited

/-- How far a trial is. -/
inductive Stage where
  /-- Nothing is tried: the values are not complete, or there is an end already. -/
  | rest
  /-- The values changed; they are tried at this `State.nowMs`. -/
  | due (at_ : Nat)
  /-- The document's worker computes the edits of the change with this number
  (`Writing.serial`). -/
  | edits (serial : Nat)
  /-- The worker of the trial has the text, or gets it. -/
  | shape
  deriving Repr, BEq, Inhabited

end Trial

/-- What the picture shows in a preview. -/
structure Tried where
  /-- The scene, with the edges that went (`Diff.Result.shape`). -/
  scene : SceneData
  /-- What was added and cut away. -/
  marks : Array (Part × Mark) := #[]
  /-- True when the solid is the same as before. -/
  same : Bool := false
  deriving Inhabited

/-- The preview of the open form. -/
structure Trial where
  /-- The document. -/
  src : System.FilePath
  /-- The version of `text`: one more for each new text. -/
  version : Nat := 1
  /-- The text for the worker. -/
  text : String := ""
  /-- The place at which the document was read (`Pane.readAt`). -/
  readAt : Option Ideil.Core.TextOrigin := none
  /-- When `text` was made (`State.nowMs`). -/
  textAt : Nat := 0
  /-- When the time for the text began (`State.nowMs`): with `textAt`, or with the first answer of a
  new worker. -/
  limitFrom : Nat := 0
  /-- What is tried, `none` before the first values. -/
  aim? : Option Trial.Aim := none
  /-- How far it is. -/
  stage : Trial.Stage := .rest
  /-- When the work on the present values began (`State.nowMs`). -/
  since : Nat := 0
  /-- The session of the worker (`Pane.sid`), `0` for none. -/
  sid : Nat := 0
  /-- The number of the request whose answer has not come. -/
  asking : Option Nat := none
  /-- True once the worker answered for a text: it has the imports. -/
  ready : Bool := false
  /-- The solids of the text, with their version. -/
  solids? : Option (Nat × Array Solid) := none
  /-- Why the worker gave no scene for the present text. -/
  why? : Option String := none
  /-- What the picture shows, for the present values only. -/
  shown? : Option Tried := none
  /-- The new feature in the text whose boundary says whether it does anything (`Cad.Effect`). -/
  judge? : Option Lean.Name := none
  /-- What the worker said of `judge?`; `.notChecked` when it could not say. -/
  judged? : Option Ideil.Core.Cad.Built := none
  /-- When the values or the document moved on last (`State.nowMs`). -/
  movedAt : Nat := 0
  /-- The steps done since then, each with its milliseconds after `movedAt`. -/
  steps : Array (String × Nat) := #[]
  /-- When OK was pressed while the values were being tried (`State.nowMs`). -/
  okAt? : Option Nat := none
  /-- True after a trial that took too long: its worker is ended, and the next values get another
  one. -/
  stopped : Bool := false
  deriving Inhabited

namespace Trial

/-- The time without a change of a typed value before it is tried, in milliseconds. -/
def pauseMs : Nat := 250

/-- How long a trial may take before it is given up, in milliseconds. -/
def limitMs : Nat := 60000

/-- How long OK waits for the trial, in milliseconds. After that the change is written, and what is
wrong with it stands in its row. -/
def okWaitMs : Nat := 3000

/-- What the form says when OK did not wait any longer. -/
def okText : String := "the check is not done yet."

/-- `limitMs` while the worker still reads the imports and the text of the document. -/
def startMs : Nat := 90000

/-- How long a request about an older text may go on before the worker is ended for it, in
milliseconds: a request that is nearly done costs less than a new worker. -/
def graceMs : Nat := 400

/-- `t` with the step `name` done at `now`. -/
def step (t : Trial) (name : String) (now : Nat) : Trial :=
  { t with steps := t.steps.push (name, now - t.movedAt) }

/-- The steps of the trial in words, such as `edits=310 coarse=520`. -/
def stepsText (t : Trial) : String :=
  " ".intercalate (t.steps.map fun (n, ms) => s!"{n}={ms}").toList

/-- What the form says after a trial whose next body took too long. -/
def lateBodyText : String := "the next body took too long."

/-- What the form says after a trial that took too long. -/
def lateText (ms : Nat) : String := s!"it was not done after {ms / 1000} s."

/-- The solid to show of those of the text: the one at the place `at_` when there are as many as in
the document (`count`), else the last. -/
def solid? (t : Trial) (at_ count : Nat) : Option Lean.Name := do
  let (v, ss) ← t.solids?
  if v != t.version then none
  let ss := ss.filter (!·.sketch)
  if ss.size == count then if let some s := ss[at_]? then return s.decl
  return (← ss.back?).decl

/-- True while the worker is still to say whether the new feature does anything. -/
def unjudged (t : Trial) : Bool := t.judge?.isSome && t.judged?.isNone

/-- The next request to the worker of the trial: the solids of its text, the coarse scene of
`decl?`, the state of the new feature (`judge?`) and then the settled scene. After a scene that
failed it asks for the state of the solid, which tells a refusal of the kernel from everything
else. -/
def next? (t : Trial) (decl? : Option Lean.Name) : Option Ask := do
  if t.stopped then none
  if !t.solids?.any (·.1 == t.version) then
    if t.why?.isSome then none
    return .list t.version
  if t.stage != .shape then none
  let d ← decl?
  if t.why?.isSome then return .state t.version d
  match t.shown? with
  | none => return .scene t.version d coarseDivisions
  | some r =>
    if r.scene.scene.coming > 0 then return .scene t.version d r.scene.divisions
    if t.unjudged then return .state t.version (← t.judge?)
    if r.scene.divisions < settledDivisions then return .scene t.version d settledDivisions
    none

end Trial

end Ideil.UI.Cad
