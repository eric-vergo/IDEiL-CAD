/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

open LeanKernel Solid

/-- A bar with the sides 6 and 8. -/
def bar : Res Solid := feature do return block (vec (-3) (-4) 0) (vec 3 4 2)

/-- A plate with a square window that is 9 wide. -/
def narrow : Res Solid := feature do
  return block (vec (-8) (-8) 0) (vec 8 8 2) \
    block (vec (-9 / 2) (-9 / 2) (-1)) (vec (9 / 2) (9 / 2) 3)

/-- The bar in the narrow window, in one picture. -/
def barInNarrow : Res Solid := feature do return (← narrow) ∪ (← bar)

#cad barInNarrow
