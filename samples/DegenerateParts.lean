/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

/-!
# Parts with a degenerate surface

leancad refuses a shape whose surface is not a surface of its kind, and a shape of no size along
one direction. Each `#cad` below shows the error at the refused shape itself: a rib of no
thickness, a ring whose disc does not reach its axis, and a cut drawn up from three points on a
line.
-/

open LeanKernel Solid

/-- A plate of 4 by 2 by 1/2. -/
def plate : Solid := block (vec 0 0 0) (vec 4 2 (1 / 2))

#cad plate ∪ block (vec 2 0 (1 / 2)) (vec 2 2 3)

#cad plate ∪ ring (vec 2 1 0) (vec 0 0 1) (-2) 1

#cad plate \ extrude [(0, 0), (1, 0), (2, 0)] 0 1
