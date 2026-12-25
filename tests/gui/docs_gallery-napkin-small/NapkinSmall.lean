/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

open LeanKernel Solid

/-- A ball of radius 13/3, drilled through the center with radius 5/3. -/
def small : Res Solid := feature do
  return ball (vec 0 0 0) (13 / 3) \ cylinder (vec 0 0 (-13 / 3)) (vec 0 0 (13 / 3)) (5 / 3)

#cad small
