/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

/-!
# Lofts

A loft is a solid with a skin through outlines at rising heights. One call makes every kind:
`Loft.through`, with the choices `skin`, `matching`, `below` and `above`, each by name. `#cad` gives
bounds on the volume of a loft, and the CAD view draws it. leancad has no exact volume of a loft and
no area.
-/

open LeanKernel

/-- A square, a circle above it and a hexagon at the top. -/
def outlines : List Loft.Outline := [.square 40 0, .circle 15 40, .regular 6 25 80]

#cad Loft.through outlines

#cad Loft.through outlines (skin := .straight)

/-- The skin leaves the square upright, and leans out at the hexagon. -/
def vase : Res Loft := Loft.through outlines (below := .square) (above := .leaning 20 (hold := 8))

#cad vase

/-- A square to a square turned by an eighth of a turn; `first` is the corner that corner 0
goes to. -/
def twisted (first : Nat) : Res Loft :=
  Loft.through [.square 40 0, (Loft.Outline.square 30 40).turned 45]
    (matching := .starting [0, first])

#cad twisted 0

/-- The vase with a flange below, and a hole bored through both from the top. -/
def bored : Loft.Built :=
  (vase.built ∪ Solid.block (vec (-30) (-30) (-5)) (vec 30 30 5)) \
    Solid.cylinder (vec 0 0 (-6)) (vec 0 0 90) 5

#cad bored

-- What does not fit is refused, with leancad's reason at the call.
#cad Loft.through outlines (skin := .straight) (below := .square)
