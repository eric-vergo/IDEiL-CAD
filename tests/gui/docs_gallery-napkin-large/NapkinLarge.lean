/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

open LeanKernel Solid

/-- A ball of radius 5, drilled through the center with radius 3. -/
def large : Res Solid := feature do
  return ball (vec 0 0 0) 5 \ cylinder (vec 0 0 (-5)) (vec 0 0 5) 3

#cad large
