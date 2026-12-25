/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

open LeanKernel Solid

/-- The shaft of the diameter `d`, 30 long, whose lower end is at the height `z`. -/
def shaftOf (d z : Surd) : Solid := cylinder (vec 0 0 z) (vec 0 0 (z + 30)) (d * .ofRat (1 / 2))

/-- The plate, 12 thick, with a hole of the diameter `D`. -/
def plateOf (D : Surd) : Solid :=
  block (vec (-20) (-20) 0) (vec 20 20 12) \
    cylinder (vec 0 0 (-1)) (vec 0 0 (12 + 1)) (D * .ofRat (1 / 2))

/-- One shaft and one plate in the tolerances, for a picture: 9.99 in 10.01. -/
def runningShaft : Res Solid := feature do
  return plateOf (1001 / 100) ∪ shaftOf (999 / 100) (-10)

#cad runningShaft
