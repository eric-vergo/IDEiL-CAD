/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

/-!
# A ball with two grooves

A ball less two rings that cross each other. leancad has no exact curve for two rings, and a tracer
in floating point looks for it. `#cad` gives bounds on the volume from the recipe alone.
-/

open LeanKernel Solid

/-- A ball with two ring-shaped grooves that cross. -/
def groovedBall : Solid :=
  (ball (vec 0 0 0) 2 \ ring (vec 0 0 0) (vec 0 0 1) 2 (1 / 2)) \
    ring (vec 0 0 0) (vec 1 0 0) 2 (1 / 2)

#cad groovedBall
