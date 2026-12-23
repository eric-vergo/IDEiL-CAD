import SketchView
import CadView

/- A loose file with a sketch and the solid made from it. The app carries both libraries. -/

open LeanKernel Sketch.Build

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

/-- A point at a fixed distance, free to turn. -/
def loose : Sketch := sketch do
  let m ← point "M"
  let n ← point "N"
  fix m 0 0
  distance m n 30
  place n 28 5

#sketch slot
#sketch loose

/-- The slot, two high, or a refused part when the sketch does not solve. -/
def slotSolid : Solid := match slot.solve with
  | .ok sol => match sol.extrude 0 2 with
    | .ok s => s
    | .error _ => Solid.refused default
  | .error _ => Solid.refused default

#cad slotSolid
