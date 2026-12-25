/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

open LeanKernel Solid

/-- The circle about `(1, 0)` through `(2, 0)`, revolved about the z axis, which it touches. -/
def horn : Res Solid := feature do revolvePath (2, 0) [.arc (1, 0) true (2, 0)]

#cad horn
