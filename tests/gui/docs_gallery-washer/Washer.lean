/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

open LeanKernel Solid

/-- A washer: the rectangle from 3 to 5 out from the axis and from 0 to 1 up, revolved. -/
def washer : Res Solid := feature do return revolve [(3, 0), (5, 0), (5, 1), (3, 1)]

#cad washer
