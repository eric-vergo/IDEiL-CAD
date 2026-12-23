/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

open LeanKernel

/-- The points at most 1/2 from a circle of radius 1. -/
def torus : Solid :=
  Solid.ring (vec 0 0 0) (vec 0 0 1) 1 (1 / 2)

#cad torus
