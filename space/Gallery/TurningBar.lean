/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView
import Gallery.Carry
import Proofs.Assembly.Examples

/-!
# A bar that turns in a window

A bar stands in the middle of a square window and turns about its own axis, the z axis. In the wide
window it touches at no angle. In the narrow window it is clear as it is drawn, and hits when it
turns. A picture shows one angle, and the theorems are about all of them.

`turn 0 (vec 0 0 1).toSpace θ` is the turn by the angle `θ` about the z axis. The solids are closed,
so `Disjoint` says that they do not even touch.
-/

open LeanKernel Solid Assembly Set

namespace Gallery.TurningBar

private theorem halves : (9 / 2 : Surd) = .ofRat (9 / 2) := by decide +kernel

private theorem neg_halves : (-9 / 2 : Surd) = -.ofRat (9 / 2) := by decide +kernel

/-- A bar with the sides 6 and 8. -/
def bar : Res Solid := feature do return block (vec (-3) (-4) 0) (vec 3 4 2)

/-- A plate with a square window that is 12 wide. -/
def wide : Res Solid := feature do
  return block (vec (-8) (-8) 0) (vec 8 8 2) \ block (vec (-6) (-6) (-1)) (vec 6 6 3)

/-- A plate with a square window that is 9 wide. -/
def narrow : Res Solid := feature do
  return block (vec (-8) (-8) 0) (vec 8 8 2) \
    block (vec (-9 / 2) (-9 / 2) (-1)) (vec (9 / 2) (9 / 2) 3)

/-- The kernel accepts the bar and the plate; the bar turns about its own axis in the wide window
and touches the plate at no angle. -/
@[cad_proves bar, cad_proves wide]
theorem bar_turns : ∃ s t, bar = .ok s ∧ wide = .ok t ∧ s.no = none ∧ t.no = none ∧
    ∀ θ, Disjoint (turn 0 (vec 0 0 1).toSpace θ '' s.regular) t.regular :=
  features_carry (P := fun A B => ∀ θ, Disjoint (turn 0 (vec 0 0 1).toSpace θ '' A) B) "bar" "wide"
    (by decide +kernel) (by decide +kernel) Examples.Assembly.bar_turns

/-- The kernel accepts the bar and the plate; the bar is clear of the narrow window as it is drawn,
and at some angle it is not. -/
@[cad_proves bar, cad_proves narrow]
theorem bar_sticks : ∃ s t, bar = .ok s ∧ narrow = .ok t ∧ s.no = none ∧ t.no = none ∧
    Disjoint s.regular t.regular ∧
    ∃ θ, ¬ Disjoint (turn 0 (vec 0 0 1).toSpace θ '' s.regular) t.regular :=
  features_carry (P := fun A B => Disjoint A B ∧
      ∃ θ, ¬ Disjoint (turn 0 (vec 0 0 1).toSpace θ '' A) B) "bar" "narrow"
    (by decide +kernel) (by decide +kernel) (by
      rw [halves, neg_halves]; exact Examples.Assembly.bar_sticks)

/-- The bar in the wide window, in one picture. The theorems are about `bar`, `wide` and `narrow`.
-/
def barInWide : Res Solid := feature do return (← wide) ∪ (← bar)

#cad barInWide

/-- The bar in the narrow window, in one picture. -/
def barInNarrow : Res Solid := feature do return (← narrow) ∪ (← bar)

#cad barInNarrow

end Gallery.TurningBar
