/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

open LeanKernel

/-- Three squares at rising heights, the second one turned. -/
def squares : List Loft.Outline :=
  [.square 40 0, (Loft.Outline.square 30 30).turned 45, .square 20 60]

/-- The loft that the CAD view shows. -/
def tower : Res Loft :=
  Loft.through squares

#cad tower
