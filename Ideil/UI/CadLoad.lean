/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
/-!
# Coarse and settled scenes

A view can ask for a coarse scene first and for the settled scene after it.

## Main definitions

* `Ideil.UI.Cad.Load`: the scenes to ask for, and how long the last settled one took.
* `Ideil.UI.Cad.Load.next?`: the next scene to ask for.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.UI.Cad

/-- The divisions of the longest side of the recipe box in a settled scene. -/
def settledDivisions : Nat := 1000

/-- How a view asks for the scenes of one solid. -/
structure Load where
  /-- The divisions of the scenes to ask for, coarse to fine. The last is the settled scene. -/
  steps : Array Nat := #[settledDivisions]
  /-- How long the last settled scene took, from the request to the answer. -/
  lastMs : Nat := 0
  deriving Repr, BEq, Inhabited

/-- The divisions to ask for next, when `have_` are those of the scene shown for this version. -/
def Load.next? (l : Load) (have_ : Option Nat) : Option Nat :=
  l.steps.find? fun d => have_.all (· < d)

/-- `l` after a settled scene that took `ms`. -/
def Load.settled (l : Load) (ms : Nat) : Load := { l with lastMs := ms }

end Ideil.UI.Cad
