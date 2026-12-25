/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import CadView.Cad.MeasureBind

/-!
# Selection of a CAD report

The host checks authorization and freshness independently. The ordinary result can veto a
measurement. The measuring program can also veto it. An exact presentation requires current
kernel acceptance, a complete answer, both boundary checks and the final scan.

## Main definitions

* `CadView.Cad.Measure.accept?`: retain only bytes of a complete reply and its key.
* `CadView.Cad.Measure.select`: select the outcome and the angle marks for the scan.

## Tags

CAD, measurement, exactness
-/

namespace CadView.Cad.Measure

open LeanKernel

/-- A cache entry. It has no environment, permission, label or equality verdict. -/
structure Completed where
  private mk ::
  /-- The full payload, for byte comparison after a new binding. -/
  key : ByteArray
  private attempt : Attempt
  private response : ByteArray

/-- The data retained for this reply, including the three attempt numbers. -/
def Completed.size (c : Completed) : Nat := c.key.size + 24 + c.response.size

/-- Check a response after the host has verified the program, the dedicated pipes, EOF, exit
status and authorization. The host must discard stale attempts before retaining their results. -/
def accept? (bound : BoundRequest) (a : Attempt) (bytes : ByteArray) : Option Completed := do
  let _ ← replyOf? a bound.request bytes
  return ⟨bound.bytes, a, bytes⟩

/-- A current result requires a new binding, including on a cache hit. -/
abbrev Confirmation := Except Failure (BoundRequest × Completed)

/-- A warning for an independently completed measurement that lacks confirmation. -/
def Failure.words : Failure → String
  | .origin => "The compiler could not confirm the origin of the CAD command."
  | .unavailable => "The verified CAD measuring program was unavailable."
  | .data => "The CAD command could not encode or read the recipe within its data limits."
  | .budget => "The numbers are computed, and Lean could not confirm within its memory limit \
      that they belong to this term. Nothing in the file has to be changed for this."
  | .recipe => "Lean could not confirm that this recipe is the value of the term."
  | .angle i => s!"Lean could not confirm the value of CAD angle {i + 1}."
  | .timeout => "The numbers are computed, and Lean could not confirm within the time limit \
      that they belong to this term. Nothing in the file has to be changed for this."
  | .memory => "The CAD measuring program needed more memory than #cad gives it."
  | .checking => "Lean still checks that the recipe is the value of the term. When that has ended, \
      this message changes by itself."
  | .split => "leancad finds the boundary of a body to tell whether a split goes through it. \
      Lean's kernel does not work that out, so it is not confirmed that these recipes are the \
      bodies of \
      this part."
  | .reply => "The CAD command did not receive a complete, comparable report for these inputs."

/-- The report to render, before the host checks that publication is still allowed. -/
structure Selection where
  private mk ::
  /-- Render this entire outcome, including all of its counts, texts, marks and bounds. -/
  outcome : Outcome
  /-- Marks for the original eligible expressions. Only a row with `some .exact` can clear
  that expression in a new scan. Missing rows never clear a hit. -/
  marks : Array (Option Exactness)
  /-- Specific reason when the command can use only the ordinary approximate value. -/
  failure : Option Failure
  /-- True when the structured reports or corresponding angle marks differ. -/
  differs : Bool
  /-- Keep the ordinary boundary warnings too when the clean report differs. -/
  otherWord : Option KernelWord
  /-- Keep the ordinary comparison warning too when the clean report differs. -/
  otherBounds : Option BoundsCheck
  private eligible : Bool

/-- The presentation of the selected measurement. The caller must complete the current scan
with all remaining hits, including calls hidden inside definitions or blocked by a lemma.
A refusal, boundary failure or contradiction has no presentation. -/
def Selection.label? (s : Selection) (scanAllows : Bool) : Option Scene.Label :=
  match s.outcome with
  | .measured .. => some (if scanAllows && s.eligible then .exact else .approximate)
  | .refused .. | .failed .. | .counted .. | .contradicted .. => none

private def stop (o : Outcome) : Selection := ⟨o, #[], none, false, none, none, false⟩

private def keepWeak : Option Exactness → Option Exactness
  | some .exact => none
  | m => m

private def combine (old : Option Exactness) (fresh : Exactness) : Option Exactness :=
  if old == some .rounded || fresh == .rounded then some .rounded
  else if old == some .approximate || fresh == .approximate then some .approximate
  else if old == some .exact && fresh == .exact then some .exact
  else none

private def checked (confirmation : Confirmation) : Except Failure Reply := do
  let (bound, done) ← confirmation
  unless done.key == bound.bytes do throw .reply
  let some reply := replyOf? done.attempt bound.request done.response | throw .reply
  return reply

/-- Choose only between completed computations. An ordinary refusal wins before any attempt
to use a reply. A clean refusal wins even if the ordinary measurement cannot be compared.
Use the indices of the eligible angles in request order. A weaker mark from either source
remains a reason to weaken the label. Disagreement between comparable reports requires a
warning and selects all the fields of the clean report together. -/
def select (ordinary : Outcome) (marks : Array (Option Exactness)) (confirmation : Confirmation) :
    Selection := Id.run do
  let .measured _ old comparison := ordinary | return stop ordinary
  let fallback := fun why =>
    Selection.mk ordinary (marks.map keepWeak) (some why) false none none false
  let fresh := checked confirmation
  if let .error why := fresh then return fallback why
  let .ok r := fresh | return fallback .reply
  let .measured _ word _ := r.outcome | return stop r.outcome
  unless marks.size == r.marks.size do return fallback .reply
  let some left := comparable? ordinary | return fallback .reply
  let some right := comparable? r.outcome | return fallback .reply
  let merged := marks.zipWith combine r.marks
  let differs := left != right || marks != r.marks.map some
  let eligible := old.exact && word.exact && merged.all (· == some .exact)
  return ⟨r.outcome, merged, none, differs, if differs && !old.exact then some old else none,
    if differs then some comparison else none, eligible⟩

end CadView.Cad.Measure
