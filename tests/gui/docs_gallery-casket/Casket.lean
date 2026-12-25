/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

open LeanKernel Solid

/-- A box with a closed cavity: a block 4 by 4 by 3, with walls 1 thick. -/
def casket : Res Solid := feature do
  return block (vec 0 0 0) (vec 4 4 3) \ block (vec 1 1 1) (vec 3 3 2)

/-- The box, cut in half for a picture. The theorem is about `casket`. -/
def halved : Res Solid := feature do return (← casket) \ block (vec 2 (-1) (-1)) (vec 5 5 4)

#cad halved
