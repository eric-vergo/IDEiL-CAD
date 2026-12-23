/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

/-!
# The whole messages of `#cad` for lofts

The word of leancad's theorem where it is about the loft, the word for outlines whose numbers were
rounded, the weaker word with its reason for another loft, the note for a number that can be
rounded, and a loft with a solid, which no theorem is about.
-/

open LeanKernel CadView

set_option cad.timeout 600000 -- so that no message depends on how long a computation takes

set_option cad.timeout 600000 -- so that no message depends on how long the computation takes

-- a theorem is about it
#cad Loft.through [.square 40 0, .square 20 40]

-- the corners of a regular outline of seven sides are rounded
#cad Loft.through [.regular 7 40 0, .regular 7 25 40]

/-- An outline that its author marks as rounded. -/
def near : Loft.Outline := (Loft.Outline.square 20 40).withMark .rounded

#cad Loft.through [.square 40 0, near]

-- the loft of `drawn`, and a definition of the file for its smart unfolding that has the outline
-- without the mark: the mark is that of `drawn`
def drawn (_ : Nat) : Res Loft := Loft.through [.square 40 0, near]
open Lean Elab Term in
elab "drawn_match% " t:term : term => do
  let e ← elabTermEnsuringType t Cad.Measure.loftType
  synthesizeSyntheticMVarsNoPostponing
  return Meta.markSmartUnfoldingMatchAlt (← instantiateMVars e)
def drawn._sunfold (_ : Nat) : Res Loft :=
  drawn_match% (Loft.through [.square 40 0, .square 20 40])
#cad drawn 0

-- a smooth skin through three outlines
#cad Loft.through [.square 40 0, .square 20 40, .square 30 80]

-- directions from the centres tell which places are joined, with exact and with rounded corners
#cad Loft.through [.square 40 0, .circle 15 40]
#cad Loft.through [.square 40 0, .regular 7 25 40]

-- no theorem is about a skin that leans at an end
#cad Loft.through [.square 40 0, .square 20 40] (above := .leaning 20)

-- a corner by an angle that can be rounded
#cad Loft.through [.square 40 0, .square (10 * (degrees 20).1) 40]

-- with a solid
#cad (Loft.through [.square 40 0, .square 20 40]).built ∪ Solid.block (vec 0 0 0) (vec 1 1 1)
