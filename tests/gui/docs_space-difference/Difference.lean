/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

open LeanKernel

/-- The part of a cube of side 2 that is outside a ball about
one of its corners. -/
def cornerCut : Solid :=
  Solid.block (vec 0 0 0) (vec 2 2 2)
    \ Solid.ball (vec 2 0 2) 1

#cad cornerCut
