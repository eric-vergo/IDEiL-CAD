/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

open LeanKernel Solid

/-- A rectangle from 3 to 5 beside the axis, with a round side towards the axis, revolved. -/
def bushing : Res Solid := feature do
  revolvePath (3, -1) [.to (5, -1), .to (5, 1), .to (3, 1), .arc (3, 0) true (3, -1)]

#cad bushing
