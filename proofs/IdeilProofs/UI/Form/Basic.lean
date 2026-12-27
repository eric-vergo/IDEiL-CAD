/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.Form.Basic

/-!
# An OK that waits while a form names its picks

An OK that is pressed before the names of the picks are there waits in the form. When the names
come, `Form.keepOk` decides what becomes of it.

The theorem is about that decision, for any two forms. It does not cover the shell, which sends the
OK that waited (tested in `LeanTests/CadForm.lean`), nor the view that draws the note.

## Main statement

* `IdeilProofs.UI.Form.keepOk_waiting_or_note`: the OK goes on waiting, or the note asks for it
  again.
-/

namespace IdeilProofs.UI.Form

open Ideil.UI

/-- Naming the picks never drops an OK that waits without a word: it goes on waiting in a form
without a wrong or missing value, or the note of the form ends with the request to press it
again. -/
theorem keepOk_waiting_or_note (f g : Form) {again : Bool} (h : f.waiting? = some again) :
    (f.keepOk g).waiting? = some again ∧ g.problem?.isNone = true ∨
      ∃ why, (f.keepOk g).note = why ++ Form.okAgainText := by
  unfold Form.keepOk
  rw [h]
  dsimp only
  split
  · next hc =>
    simp only [Bool.and_eq_true] at hc
    exact .inl ⟨rfl, hc.2⟩
  · exact .inr ⟨_, rfl⟩

end IdeilProofs.UI.Form
