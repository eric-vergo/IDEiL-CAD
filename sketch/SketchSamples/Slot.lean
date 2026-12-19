/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Sketch

/-!
# A slot

Two half circles of radius 5 about `M = (0, 0)` and `N = (30, 0)`, joined by two straight sides
that touch both. Nothing says the sides are horizontal: each side is the line that touches both
circles, which the solver finds as one construction step for its two ends (`Sketch.Step.touch`),
and the choices say that the lower side's ends are south of the centres and the upper side's ends
north. The area is `30 · 10 + π · 5² = 300 + 25π`.
-/

namespace SketchSamples

open Sketch.Build

/-- A slot 40 long and 10 wide, its centres 30 apart. -/
def slot : Sketch := sketch do
  let m ← point "M"
  let n ← point "N"
  let a ← point "A"
  let b ← point "B"
  let c ← point "C"
  let d ← point "D"
  let axis ← line "axis" m n
  let rightEnd ← arc "right end" n a b
  let upper ← segment "upper" b c
  let leftEnd ← arc "left end" m c d
  let lower ← segment "lower" d a
  fix m 0 0
  horizontal axis
  distance m n 30
  radius rightEnd 5
  equalRadius leftEnd rightEnd
  tangent lower rightEnd
  tangent lower leftEnd
  tangent upper rightEnd
  tangent upper leftEnd
  east n m
  south a n
  south d m
  north b n
  north c m

end SketchSamples
