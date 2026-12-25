/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

open LeanKernel Solid

/-- A lens: what two balls of radius 5, whose centers are 8 apart, have in common. -/
def lens : Res Solid := feature do return ball (vec 0 0 0) 5 ∩ ball (vec 0 0 8) 5

#cad lens
