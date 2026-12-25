/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

open LeanKernel Solid

/-- A block 8 by 6 by 4, about the origin. -/
def stock : Res Solid := feature do return block (vec (-4) (-3) (-2)) (vec 4 3 2)

/-- The block, cut by the plane at the height 1. -/
def lid : Res Bodies := feature do (← stock).split (.plane (vec 0 0 1) (vec 0 0 1))

/-- The two bodies, cut by a cone about the z axis, with the radius 1 at the height -1 and the
radius 3 at the height 3, which is above the block. -/
def core : Res Bodies := feature do
  (← lid).split (.revolved (0, -1) [.to (1, -1), .to (3, 3), .to (9, 3)])

#cad core
