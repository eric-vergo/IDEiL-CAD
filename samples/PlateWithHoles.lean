/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

/-!
# A plate with two holes

A plate of 4 by 2 by 1/2 with two round holes of radius 1/4 through it. leancad measures it in
closed form, and `#cad` labels the values "exact, not proved": the volume is `4 - 1/16·π` and the
area `22 + 1/4·π`. The link (`cad_proves`) lets `#cad` show the theorem's statement. Only
the mark beside the theorem says whether IDEiL's re-check accepted it.
-/

open LeanKernel Solid

/-- The plate: a block with two cylinders taken out of it. -/
def plate : Solid :=
  cuts (block (vec 0 0 0) (vec 4 2 (1 / 2)))
    [cylinder (vec 1 1 (-1)) (vec 1 1 1) (1 / 4), cylinder (vec 3 1 (-1)) (vec 3 1 1) (1 / 4)]

/-- The plate holds the centre of the block between its holes. -/
@[cad_proves plate]
theorem plate_holds_centre : plate.holds (vec 2 1 (1 / 4)) = true := by
  decide +kernel

#cad plate
