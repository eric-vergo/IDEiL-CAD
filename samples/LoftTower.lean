/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

/-!
# The kinds of a loft, from the CAD view

A square, a square above it turned by an eighth of a turn, and a smaller square at the top. Open the
CAD view, hold the right button over the loft and choose: how its corners are matched, whether its
skin is smooth or straight, and how the skin leaves the lowest and the highest outline.
-/

open LeanKernel

/-- Three squares at rising heights, the second one turned. -/
def squares : List Loft.Outline :=
  [.square 40 0, (Loft.Outline.square 30 30).turned 45, .square 20 60]

/-- The loft that the CAD view shows. -/
def tower : Res Loft :=
  Loft.through squares

#cad tower
