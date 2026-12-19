/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Sketch

/-!
# A plate with a rounded corner

A plate 40 wide and 20 high, its lower left corner `A` at the origin, whose upper right corner is
rounded by an arc of radius 5. The arc's centre `O` is 5 from the right edge and 5 from the top
edge, on the side of the plate: `O = (35, 15)`. The arc runs counter-clockwise from `T1 = (40, 15)`,
where it touches the right edge, to `T2 = (35, 20)`, where it touches the top edge. The area is
`40 · 20 - (25 - 25π/4) = 775 + 25π/4`.
-/

namespace SketchSamples

open Sketch.Build

/-- A 40 by 20 plate with its upper right corner rounded to radius 5. -/
def filletedPlate : Sketch := sketch do
  let a ← point "A"
  let b ← point "B"
  let t1 ← point "T1"
  let o ← point "O"
  let t2 ← point "T2"
  let d ← point "D"
  let bottom ← segment "AB" a b
  let right ← segment "BT1" b t1
  let corner ← arc "fillet" o t1 t2
  let top ← segment "T2D" t2 d
  let leftEdge ← segment "DA" d a
  fix a 0 0
  horizontal bottom
  distance a b 40
  vertical leftEdge
  distance d a 20
  vertical right
  horizontal top
  radius corner 5
  tangent right corner
  tangent top corner
  east b a
  north d a
  west o b
  south o d

end SketchSamples
