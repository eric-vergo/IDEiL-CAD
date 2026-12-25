/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

open LeanKernel Solid

/-- A bar with the sides 6 and 8. -/
def bar : Res Solid := feature do return block (vec (-3) (-4) 0) (vec 3 4 2)

/-- A plate with a square window that is 12 wide. -/
def wide : Res Solid := feature do
  return block (vec (-8) (-8) 0) (vec 8 8 2) \ block (vec (-6) (-6) (-1)) (vec 6 6 3)

/-- The bar in the wide window, in one picture. The theorems are about `bar`, `wide` and `narrow`.
-/
def barInWide : Res Solid := feature do return (← wide) ∪ (← bar)

#cad barInWide
