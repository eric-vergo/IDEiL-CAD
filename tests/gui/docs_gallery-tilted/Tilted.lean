/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

open LeanKernel Solid

/-- An O-ring: the circle about `(3, 0)` through `(4, 0)`, revolved about the z axis. -/
def oring : Res Solid := feature do revolvePath (4, 0) [.arc (3, 0) true (4, 0)]

/-- The O-ring about a slanting axis: the line through `(1, 2, 3)` along `(1, 2, 2)`. -/
def tilted : Res Solid := feature do
  (← oring).placed (vec 1 2 3) (vec (2 / 3) (-2 / 3) (1 / 3)) (vec (2 / 3) (1 / 3) (-2 / 3))
    (vec (1 / 3) (2 / 3) (2 / 3))

#cad tilted
