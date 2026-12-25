/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

open LeanKernel Solid

/-- A plate, 2 thick, with a round hole of diameter 10. -/
def bored : Res Solid := feature do
  return block (vec (-8) (-8) 0) (vec 8 8 2) \ cylinder (vec 0 0 (-1)) (vec 0 0 3) 5

#cad bored
