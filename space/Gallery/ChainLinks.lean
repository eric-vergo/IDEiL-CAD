/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView
import Gallery.Carry
import Proofs.Assembly.Examples

/-!
# Two links of a chain

Two equal round rings, each through the hole of the other. The theorem holds the first still and
lets the second move: `g` gives its place at each time from 0 to 1. The second moves as a rigid
body, without a jump, and never overlaps the first. Then at no time is there a plane with one link
on each side (`Separated`).
-/

open LeanKernel Solid Assembly Set

namespace Gallery.ChainLinks

/-- A round link: a tube of radius 1 about a circle of radius 4. -/
def link : Res Solid := feature do return ring (vec 0 0 0) (vec 0 0 1) 4 1

/-- The next link, through the first. -/
def nextLink : Res Solid := feature do return ring (vec 4 0 0) (vec 0 1 0) 4 1

/-- The kernel accepts both links, and they do not overlap. The first is held still, and the second
is moved as a rigid body, continuously and without overlap: at no time is there a plane between
them. -/
@[cad_proves link, cad_proves nextLink]
theorem links_hold : ∃ s t, link = .ok s ∧ nextLink = .ok t ∧ s.no = none ∧ t.no = none ∧
    Disjoint (interior s.regular) (interior t.regular) ∧
    ∀ g : unitInterval → (Space ≃ᵃⁱ[ℝ] Space),
      Continuous (fun q : unitInterval × Space => g q.1 q.2) → (∀ x, g 0 x = x) →
      (∀ τ, Disjoint (interior s.regular) (interior (g τ '' t.regular))) →
      ∀ τ, ¬ Separated s.regular (g τ '' t.regular) :=
  features_carry (P := fun A B => Disjoint (interior A) (interior B) ∧
      ∀ g : unitInterval → (Space ≃ᵃⁱ[ℝ] Space),
        Continuous (fun q : unitInterval × Space => g q.1 q.2) → (∀ x, g 0 x = x) →
        (∀ τ, Disjoint (interior A) (interior (g τ '' B))) → ∀ τ, ¬ Separated A (g τ '' B))
    "link" "nextLink" (by decide +kernel) (by decide +kernel) Examples.Assembly.links_hold

/-- Both links in one picture, as two bodies. The theorem is about `link` and `nextLink`. -/
def chain : Res Bodies := feature do (← link).withBody (← nextLink)

#cad chain

end Gallery.ChainLinks
