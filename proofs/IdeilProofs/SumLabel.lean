/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import CadView.Cad.SeveralReport

/-!
# The label of a sum of volumes

## Main statement

* `IdeilProofs.Editor.sumDisclaimer` places the warning about a sum of bounds on the first line of
  the message.
-/

namespace IdeilProofs.Editor

open CadView.Cad

private theorem toldAdded (r : BodyRow) : r.told.added = r.added := by
  unfold BodyRow.told
  repeat' split
  all_goals rfl

private theorem volumeDisclaimer (value : Array BodyRow → Option (CadView.Scene.Label × Enclosed))
    (rows : Array BodyRow) (m : Meets) (a : VolumeBounds)
    (hs : 1 < rows.size) (hb : (totalWith value rows m).told.bounds = .found a true) :
    ∃ before after, (totalWith value rows m).told.volume =
      before ++ "computed bounds, not proved" ++ after := by
  have ha : (totalWith value rows m).told.added = true := by
    rw [toldAdded]
    cases m with
    | apart => simp [totalWith, hs]
    | _ => simp [totalWith, BodyRow.told] at hb
  have hw : ∃ s, boundsWords { a with about := .loft } true =
      "computed bounds, not proved" ++ s := by
    simp [boundsWords, boundsLabel, LeanKernel.Tight.standing,
      show ∀ s : String, toString s = s from fun _ => rfl]
    split
    · exact ⟨", for a recipe marked " ++ toString a.mark, by simp [← String.append_assoc]⟩
    · split
      · exact ⟨", for a recipe that can hold rounded numbers", by simp⟩
      · exact ⟨"", by simp⟩
  obtain ⟨suffix, hw⟩ := hw
  generalize (totalWith value rows m).told = r at *
  have str (s : String) : toString s = s := rfl
  cases hv : r.value? with
  | none =>
    simp [BodyRow.volume, BodyRow.forDisplay, hb, ha, hv, hw, str]
    exact ⟨boundsNumbers a ++ ", ", suffix ++ (if r.why = "" then "" else " (" ++ r.why ++ ")"),
      by simp only [String.append_assoc]⟩
  | some p =>
    obtain ⟨l, v⟩ := p
    simp [BodyRow.volume, BodyRow.forDisplay, hb, ha, hv, hw, str]
    split
    · exact ⟨boundsNumbers a ++ ", ", suffix, String.append_assoc.symm⟩
    · exact ⟨valueText l v ++ " (" ++ boundsNumbers a ++ ", ", suffix ++ ")",
        by simp only [String.append_assoc]⟩

/-- If the total for several bodies shows confirmed bounds, the first line must say that the
sum is unproved. The sum cannot silently inherit the label of one body in place of this warning.
The statement concerns the presence of the warning, not every other word on that line. It holds
whatever `value` gives as the sum of the volumes. The command's first line is
`CadView.Cad.totalText`, which is `totalTextWith` with `CadView.Cad.totalValue`. -/
theorem sumDisclaimer (value : Array BodyRow → Option (CadView.Scene.Label × Enclosed))
    (rows : Array BodyRow) (m : Meets) (a : VolumeBounds) (hs : 1 < rows.size)
    (hb : (totalWith value rows m).told.bounds = .found a true) :
    ∃ pre post, totalTextWith value rows m = pre ++ "computed bounds, not proved" ++ post := by
  obtain ⟨p, q, h⟩ := volumeDisclaimer value rows m a hs hb
  have hn : (totalWith value rows m).told.hasNumber = true := by simp [BodyRow.hasNumber, hb]
  refine ⟨CadView.Cad.count rows.size "body" "bodies" ++ ", volume " ++ p, q, ?_⟩
  simp [totalTextWith, hn, h, show ∀ s : String, toString s = s from fun _ => rfl,
    String.append_assoc]

/-- The same for the first line that the command shows. -/
example (rows : Array BodyRow) (m : Meets) (a : VolumeBounds) (hs : 1 < rows.size)
    (hb : (total rows m).told.bounds = .found a true) :
    ∃ pre post, totalText rows m = pre ++ "computed bounds, not proved" ++ post :=
  sumDisclaimer totalValue rows m a hs hb

/-! ### Inputs that satisfy the hypotheses -/

private def row (name : String) : BodyRow :=
  { name,
    bounds := .found { lo := 1, hi := 2, cells := 1, reached := false, about := .recipe } true }

#guard (totalWith totalValue #[row "a", row "b"] (.apart .exact)).told.bounds matches .found _ true

end IdeilProofs.Editor
