/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Sketch

/-!
# A chain of tangent arcs

A profile whose upper edge runs from a straight edge into two arcs of radius 10 that turn in
opposite directions, each touching the edge or arc before it: an S-curve. The corners are
`A = (0, 0)`, `F = (60, 0)`, `E = (60, 30)` and `D = (40, 30)`; the first arc turns
counter-clockwise about `O2 = (40, 20)` from `D` to `C = (30, 20)`, the second clockwise about
`O1 = (20, 20)` from `C` to `B = (20, 10)`, and the profile closes through `G = (0, 10)`. The
quarter circles cut and add the same area, so the area is exactly 1200.
-/

namespace SketchSamples

open Sketch.Build

/-- A profile with an S-curve of two tangent arcs of radius 10. -/
def tangentChain : Sketch := sketch do
  let a ← point "A"
  let f ← point "F"
  let e ← point "E"
  let d ← point "D"
  let o2 ← point "O2"
  let c ← point "C"
  let o1 ← point "O1"
  let b ← point "B"
  let g ← point "G"
  let base ← segment "AF" a f
  let side ← segment "FE" f e
  let top ← segment "ED" e d
  let upper ← arc "upper arc" o2 d c
  let lower ← arc "lower arc" o1 c b (ccw := false)
  let step ← segment "BG" b g
  let back ← segment "GA" g a
  let level ← line "level" o2 c
  fix a 0 0
  horizontal base
  distance a f 60
  vertical side
  distance f e 30
  horizontal top
  distance e d 20
  radius upper 10
  tangent top upper
  horizontal level
  radius lower 10
  touches upper lower
  horizontal step
  tangent step lower
  vertical back
  east f a
  north e f
  west d e
  south o2 d
  west c o2
  west o1 c
  south b o1

end SketchSamples
