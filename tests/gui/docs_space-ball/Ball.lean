/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

open LeanKernel

/-- The unit ball: the points with `x² + y² + z² ≤ 1`. -/
def unitBall : Solid :=
  Solid.ball (vec 0 0 0) 1

#cad unitBall
