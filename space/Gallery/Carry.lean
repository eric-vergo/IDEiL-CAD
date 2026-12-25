/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Proofs.FeatureShapes

/-!
# A theorem about two parts, carried over to their features

A part that is written with the word `feature` has the recipe of its step, with names for its faces
beside it. leancad's proofs carry a theorem about one step over to the feature
(`LeanKernel.feature_carries_regular`). This file does it for a theorem about two parts at once,
such as a peg and its plate.

## Main statements

* `Gallery.features_carry`: what holds of the closed solids of two steps that the kernel accepts
  holds of those of the two features.
-/

open LeanKernel

namespace Gallery

/-- Where the kernel accepts two steps, it accepts the two features, and what holds of the closed
solids of the steps holds of those of the features. That a step gives a solid without a refusal is
decided by computing it. -/
theorem features_carry {P : Set Space → Set Space → Prop} {x y : Res Solid} (f g : String)
    (hx : x.toOption.any (·.refusal?.isNone) = true) (hy : y.toOption.any (·.refusal?.isNone) =
    true) (h : ∃ s t, x = .ok s ∧ y = .ok t ∧ s.no = none ∧ t.no = none ∧ P s.regular t.regular) :
    ∃ s t, feature x f = .ok s ∧ feature y g = .ok t ∧ s.no = none ∧ t.no = none ∧
      P s.regular t.regular := by
  obtain ⟨s, t, hs, ht, ns, nt, p⟩ := h
  obtain ⟨s', es, ns', e⟩ := feature_carries_regular (P := (· = s.regular)) f hx ⟨s, hs, ns, rfl⟩
  obtain ⟨t', et, nt', e'⟩ := feature_carries_regular (P := (· = t.regular)) g hy ⟨t, ht, nt, rfl⟩
  exact ⟨s', t', es, et, ns', nt', by rwa [e, e']⟩

end Gallery
