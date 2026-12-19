/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Sketch

/-!
# A triangle from its three sides

The corner `A` is at the origin and the side `AB` lies along the `x` axis, with `B` east of
`A`. The sides are 5, 3 and 4 long, so the corner `C`, north of `A`, is at `(16/5, 12/5)`: the
circle of radius 4 about `A` meets the circle of radius 3 about `B` there and at its mirror image
below the axis, which the choice `north C A` leaves out.
-/

namespace SketchSamples

open Sketch.Build

/-- A triangle with sides 5, 3 and 4: `A = (0, 0)`, `B = (5, 0)`, `C = (16/5, 12/5)`. -/
def triangle : Sketch := sketch do
  let a ← point "A"
  let b ← point "B"
  let c ← point "C"
  let ab ← segment "AB" a b
  let _ ← segment "BC" b c
  let _ ← segment "CA" c a
  fix a 0 0
  horizontal ab
  distance a b 5
  distance b c 3
  distance c a 4
  east b a
  north c a

end SketchSamples
