/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

/-!
# A part that leancad refuses

A bracket whose hole is drilled with a cylinder of no length: leancad refuses that cylinder, and
`#cad` shows the error at the cylinder itself, not at the whole part.
-/

open LeanKernel Solid

/-- The bracket's plate and its upright. -/
def bracket : Solid := block (vec 0 0 0) (vec 4 2 (1 / 2)) ∪ block (vec 0 0 0) (vec (1 / 2) 2 3)

#cad bracket \ (cylinder (vec 2 1 (-1)) (vec 2 1 1) (1 / 4) ∪
  cylinder (vec (-1) 1 2) (vec (-1) 1 2) (1 / 4))
