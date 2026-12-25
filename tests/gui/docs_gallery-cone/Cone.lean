/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

open LeanKernel Solid

/-- A cone of radius 3 and height 6. -/
def cone : Res Solid := feature do return frustum (vec 0 0 (-3)) (vec 0 0 3) 3 0

#cad cone
