/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

open LeanKernel Solid

/-- A square peg of side 7 and length 20. -/
def peg : Res Solid := feature do return block (vec 0 0 0) (vec 7 7 20)

#cad peg
