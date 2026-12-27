/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.RunCadPreview

/-!
# Lifetime of the preview worker's requests

After closing a form, no trial can claim an application message for its old preview.
-/

namespace IdeilProofs.FormPreview

open Ideil.UI

/-- Closing a form clears the trial before the next frame. The drawing uses the document's
pane again and a late worker message cannot restore a preview through the trial handler. -/
def ClosedTrial : Prop :=
  ∀ (s : State) (m : AppMsg) (p : Ideil.UI.Cad.Pane),
    s.closeForm.trial? = none ∧ s.closeForm.trialMsg? m = none ∧
    s.closeForm.trialShown? p = none ∧ s.closeForm.cadDrawn p = p

/-- A failed shape or feature-state request from an earlier stage releases its request slot
without touching the form, except for a refusal to run the worker. A new text version
also excludes all earlier failures, including after the next shape starts. -/
def EarlierFailure : Prop :=
  ∀ (s : State) (t : Ideil.UI.Cad.Trial) (src : System.FilePath) (n : Nat)
    (a : Ideil.UI.Cad.Ask) (why : String) (restricted : Bool),
    s.trial? = some t → t.sid ≠ 0 → t.asking = some n →
    (a.version ≠ t.version ∨
      (restricted = false ∧ (a matches .scene .. | .state ..) = true ∧ t.stage ≠ .shape)) →
    s.trialMsg? (.cadFailed src t.sid n a why restricted) =
      some ({ s with trial? := some { t with asking := none } }, #[])

end IdeilProofs.FormPreview
