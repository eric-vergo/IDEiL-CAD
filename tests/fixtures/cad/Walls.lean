/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

/-!
# Solids that leancad does not measure, and shells that leave no hollow

The bounds on the volume of a ring end at the time limit, so their numbers are not in this file
(`Bounds.lean` has such a ring).
-/

open LeanKernel Solid

set_option cad.timeout 600000 -- so that no message depends on how long the check of a recipe takes

/-- A block of side 10. -/
def cube : Solid := block (vec 0 0 0) (vec 10 10 10)

/-- The top of it. -/
def top : Surf → Bool := facing (vec 0 0 1) 10

-- a ring cut through its tube: the counts of its boundary, and the reason why there is no volume
set_option cad.bounds false in
#cad ring (vec 0 0 0) (vec 0 0 1) 4 1 ∩ halfSpace (vec 1 0 0) 4

-- a ring cut through its hole: leancad does not tell the number of its faces
set_option cad.bounds false in
#cad ring (vec 0 0 0) (vec 0 0 1) 4 1 ∩ halfSpace (vec 1 0 0) 1

-- a wall that fills the block, warned of at the call
#cad cube.shell 6 top

#cad cube.shell 6 top >>= (·.moved (vec 1 0 0))

#cad cube.hollowed 6 top

-- a wall that leaves a hollow
#cad cube.shell 1 top

/-- A shell in a definition, in the steps of a `do` block. -/
def pot (t : Surd) : Res Solid := do
  let wall := t + 1
  let b ← (pure cube : Res Solid)
  let s ← b.shell wall top
  s.moved (vec 0 0 1)

#cad pot 5

#cad pot 1

-- a call in a branch is not looked at
#cad if 1 < 2 then pure cube else cube.shell 6 top
