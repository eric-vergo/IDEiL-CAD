/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

open LeanKernel Solid

/-- What two rods of radius 3 and length 10 share, which cross at a right angle in their middles. -/
def shared : Res Solid := feature do
  return cylinder (vec (-5) 0 0) (vec 5 0 0) 3 ∩ cylinder (vec 0 (-5) 0) (vec 0 5 0) 3

#cad shared
