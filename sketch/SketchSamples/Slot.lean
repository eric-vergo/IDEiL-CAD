/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Sketch

/-!
# A slot

Two half circles of radius 5 about `C1 = (0, 0)` and `C2 = (30, 0)`, joined by two straight sides
that touch both. Nothing says the sides are horizontal: each side is the line that touches both
circles, which the solver finds as one construction step for its two ends (`Sketch.Step.touch`),
and the choices say that the lower side's ends are south of the centres and the upper side's ends
north. The area is `30 · 10 + π · 5² = 300 + 25π`.
-/

namespace SketchSamples

open Sketch.Build

/-- A slot 40 long and 10 wide, its centres 30 apart. -/
def slot : Sketch := sketch do
  let c1 ← point "C1"
  let c2 ← point "C2"
  let p1 ← point "P1"
  let p2 ← point "P2"
  let p3 ← point "P3"
  let p4 ← point "P4"
  let axis ← line "axis" c1 c2
  let rightEnd ← arc "right end" c2 p1 p2
  let upper ← segment "upper" p2 p3
  let leftEnd ← arc "left end" c1 p3 p4
  let lower ← segment "lower" p4 p1
  fix c1 0 0
  horizontal axis
  distance c1 c2 30
  radius rightEnd 5
  equalRadius leftEnd rightEnd
  tangent lower rightEnd
  tangent lower leftEnd
  tangent upper rightEnd
  tangent upper leftEnd
  east c2 c1
  south p1 c2
  south p4 c1
  north p2 c2
  north p3 c1

end SketchSamples
