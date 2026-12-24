/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView
import SketchView

/-!
# A torus from a sketch

A circle and a line beside it, in the upright plane of x and z. The circle, revolved about the line,
is an O-ring. In the CAD view the sketch and the solid are both in the list. Change the radius or the
distance, and the solid follows.
-/

open LeanKernel Solid Sketch.Build

/-- A circle of radius 2, its centre 5 to the right of a line. -/
def plan : Sketch := sketch do
  let o ← point "O"
  let top ← point "top"
  let c ← point "C"
  let axis ← line "axis" o top
  let ring ← circle "ring" c
  fix o 0 0
  fix top 0 1
  distanceTo c axis 5
  place c 5 0
  radius ring 2

#sketch plan

/-- The O-ring: the circle, turned once about the line. -/
def oring : Res Solid := feature do plan.revolve (.line "axis") (plane := .xz)

#cad oring

/-- A quarter of the O-ring, with a flat face at its `start` and one at its `end`. -/
def elbow : Res Solid := feature do plan.revolve (.line "axis") 90 (plane := .xz)

#cad elbow
