/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

open LeanKernel Solid

/-- The O-ring: a circle of radius 1 with its center 3 from the z axis, revolved about this axis. -/
def oring : Res Solid := feature do revolvePath (4, 0) [.arc (3, 0) true (4, 0)]

#cad oring
