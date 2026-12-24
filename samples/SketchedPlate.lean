/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView
import SketchView

/-!
# A plate with two holes from one sketch

A rectangle with two circles in it. The circles are holes, because they lie inside the outline. A
third circle is construction: it is in the sketch and not in the plate. The boss on the plate has
its own sketch, which lies in the plane of the top face.
-/

open LeanKernel Solid Sketch.Build

/-- The outline of the plate, 40 by 20, with holes of radius 3 and 4. -/
def outline : Sketch := sketch do
  let a ← point "A"
  let b ← point "B"
  let c ← point "C"
  let d ← point "D"
  let m ← point "M"
  let n ← point "N"
  let ab ← segment "AB" a b
  let bc ← segment "BC" b c
  let cd ← segment "CD" c d
  let da ← segment "DA" d a
  let left ← circle "left" m
  let right ← circle "right" n
  let around ← circle "around" n
  construction around
  fix a 0 0
  horizontal ab
  vertical bc
  horizontal cd
  vertical da
  distance a b 40
  distance b c 20
  east b a
  north c b
  fix m 10 10
  fix n 30 10
  radius left 3
  radius right 4
  radius around 7

#sketch outline

/-- The plate, 5 thick. Its faces are `plate.AB`, `plate.left`, `plate.top` and so on. -/
def plate : Res Solid := feature do outline.extrude 0 5

#cad plate

/-- A disc of radius 2 between the holes. The drawing on a face starts at the point of its plane
that is nearest to the origin. -/
def spot : Sketch := sketch do
  let c ← point "C"
  let rim ← circle "rim" c
  fix c 19 10
  radius rim 2

/-- A boss that stands on the plate. -/
def boss : Res Solid := feature do
  spot.extrude 0 3 (plane := ← (← plate).faceFrame (.face "plate.top"))

/-- The plate with its boss. -/
def part : Res Solid := feature do return (← plate) ∪ (← boss)

#cad part
