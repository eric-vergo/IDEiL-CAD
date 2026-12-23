/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

open LeanKernel Solid

/-- A block of 40 by 30 by 10. -/
def base : Solid :=
  block (vec 0 0 0) (vec 40 30 10)

/-- The block with a hole of radius 6. -/
def drilled : Solid :=
  base \ cylinder (vec 20 15 (-1)) (vec 20 15 11) 6

/-- The part, with a chamfer of 3 along an edge. -/
def plate : Solid :=
  drilled ∩ halfSpace (vec 1 0 1) 47

#cad plate
