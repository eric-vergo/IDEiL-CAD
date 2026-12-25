/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView
import Gallery.Carry
import Proofs.Assembly.Examples

/-!
# Pegs and holes

Square pegs and a plate with a round hole, round pegs and a plate with a square hole.

* `StandsThrough g L T peg plate hole`: the peg, moved by the rigid motion `g`, stands lengthwise
  through the hole. One end is on each side of the plate, and the two do not overlap.
* `SlidesThrough g T peg plate hole`: the peg, held in the position `g`, is pushed along the axis of
  the hole from one side of the plate to the other. It overlaps the plate nowhere on the way, and it
  does not turn, tilt or move sideways.

What no theorem here says: whether a longer peg that is too large can be worked through by a
slanting push, or by a peg that tilts, turns or moves sideways on the way. That is open.
-/

open LeanKernel Solid Assembly Set

namespace Gallery.Pegs

private theorem tenths : (71 / 10 : Surd) = .ofRat (71 / 10) := by decide +kernel

private theorem hundredths : (601 / 100 : Surd) = .ofRat (601 / 100) := by decide +kernel

/-- A plate, 2 thick, with a round hole of diameter 10. -/
def bored : Res Solid := feature do
  return block (vec (-8) (-8) 0) (vec 8 8 2) \ cylinder (vec 0 0 (-1)) (vec 0 0 3) 5

/-- What was drilled out of `bored`. -/
def drill : Solid := cylinder (vec 0 0 (-1)) (vec 0 0 3) 5

/-- A square peg of side 7 and length 20. -/
def peg : Res Solid := feature do return block (vec 0 0 0) (vec 7 7 20)

/-- A square peg of side 7.1 and length 20. -/
def bigPeg : Res Solid := feature do return block (vec 0 0 0) (vec (71 / 10) (71 / 10) 20)

/-- A square peg of side 7.1 that is only 6 long. -/
def shortPeg : Res Solid := feature do return block (vec 0 0 0) (vec (71 / 10) (71 / 10) 6)

/-- The kernel accepts the peg and the plate; the peg can stand lengthwise through the round hole,
and there is a position from which it slides straight through. -/
@[cad_proves peg, cad_proves bored]
theorem peg_fits : ∃ s t, peg = .ok s ∧ bored = .ok t ∧ s.no = none ∧ t.no = none ∧
    (∃ g, StandsThrough g 20 2 s.regular t.regular drill.regular) ∧
    ∃ g, SlidesThrough g 2 s.regular t.regular drill.regular :=
  features_carry (P := fun A B => (∃ g, StandsThrough g 20 2 A B drill.regular) ∧
      ∃ g, SlidesThrough g 2 A B drill.regular) "peg" "bored"
    (by decide +kernel) (by decide +kernel) Examples.Assembly.peg_fits

/-- The kernel accepts the peg and the plate; the peg of side 7.1 stands lengthwise through the
round hole in no position, and from no position does a push along the axis of the hole take it
through. -/
@[cad_proves bigPeg, cad_proves bored]
theorem peg_too_large : ∃ s t, bigPeg = .ok s ∧ bored = .ok t ∧ s.no = none ∧ t.no = none ∧
    (¬ ∃ g, StandsThrough g 20 2 s.regular t.regular drill.regular) ∧
    ¬ ∃ g, SlidesThrough g 2 s.regular t.regular drill.regular :=
  features_carry (P := fun A B => (¬ ∃ g, StandsThrough g 20 2 A B drill.regular) ∧
      ¬ ∃ g, SlidesThrough g 2 A B drill.regular) "bigPeg" "bored"
    (by decide +kernel) (by decide +kernel) (by
      rw [tenths]; exact Examples.Assembly.peg_too_large)

/-- The kernel accepts the short peg and the plate; the peg stands lengthwise through the round hole
in no position, and yet there is a position from which it slides straight through. -/
@[cad_proves shortPeg, cad_proves bored]
theorem short_peg_passes : ∃ s t, shortPeg = .ok s ∧ bored = .ok t ∧ s.no = none ∧ t.no = none ∧
    (¬ ∃ g, StandsThrough g 6 2 s.regular t.regular drill.regular) ∧
    ∃ g, SlidesThrough g 2 s.regular t.regular drill.regular :=
  features_carry (P := fun A B => (¬ ∃ g, StandsThrough g 6 2 A B drill.regular) ∧
      ∃ g, SlidesThrough g 2 A B drill.regular) "shortPeg" "bored"
    (by decide +kernel) (by decide +kernel) (by
      rw [tenths]; exact Examples.Assembly.short_peg_passes)

#cad bored

#cad peg

#cad bigPeg

#cad shortPeg

/-- A plate, 2 thick, with a square hole that is 12 wide. -/
def window : Res Solid := feature do
  return block (vec (-8) (-8) 0) (vec 8 8 2) \ block (vec (-6) (-6) (-1)) (vec 6 6 3)

/-- What was cut out of `window`. -/
def punch : Solid := block (vec (-6) (-6) (-1)) (vec 6 6 3)

/-- A round peg of diameter 12 and length 20. -/
def rod : Res Solid := feature do return cylinder (vec 0 0 0) (vec 0 0 20) 6

/-- A round peg of diameter 12.02 and length 20. -/
def bigRod : Res Solid := feature do return cylinder (vec 0 0 0) (vec 0 0 20) (601 / 100)

/-- The kernel accepts the round peg and the plate; the peg can stand lengthwise through the square
hole, and there is a position from which it slides straight through. -/
@[cad_proves rod, cad_proves window]
theorem rod_fits : ∃ s t, rod = .ok s ∧ window = .ok t ∧ s.no = none ∧ t.no = none ∧
    (∃ g, StandsThrough g 20 2 s.regular t.regular punch.regular) ∧
    ∃ g, SlidesThrough g 2 s.regular t.regular punch.regular :=
  features_carry (P := fun A B => (∃ g, StandsThrough g 20 2 A B punch.regular) ∧
      ∃ g, SlidesThrough g 2 A B punch.regular) "rod" "window"
    (by decide +kernel) (by decide +kernel) Examples.Assembly.rod_fits

/-- The kernel accepts the round peg and the plate; the peg of diameter 12.02 stands lengthwise
through the square hole in no position, and from no position does a push along the axis of the hole
take it through. -/
@[cad_proves bigRod, cad_proves window]
theorem rod_too_large : ∃ s t, bigRod = .ok s ∧ window = .ok t ∧ s.no = none ∧ t.no = none ∧
    (¬ ∃ g, StandsThrough g 20 2 s.regular t.regular punch.regular) ∧
    ¬ ∃ g, SlidesThrough g 2 s.regular t.regular punch.regular :=
  features_carry (P := fun A B => (¬ ∃ g, StandsThrough g 20 2 A B punch.regular) ∧
      ¬ ∃ g, SlidesThrough g 2 A B punch.regular) "bigRod" "window"
    (by decide +kernel) (by decide +kernel) (by
      rw [hundredths]; exact Examples.Assembly.rod_too_large)

#cad window

#cad rod

#cad bigRod

end Gallery.Pegs
