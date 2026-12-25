/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView
import SketchView

open LeanKernel Solid Sketch.Build

/-- A circle of radius 1, its center 3 to the right of a line. -/
def plan : Sketch := sketch do
  let o ← point "O"
  let top ← point "top"
  let c ← point "C"
  let _ ← line "axis" o top
  let ring ← circle "ring" c
  fix o 0 0
  fix top 0 1
  fix c 3 0
  radius ring 1

/-- The O-ring: the circle of the sketch, revolved about the line. -/
def oring : Res Solid := feature do plan.revolve (.line "axis") (plane := .xz)

#cad oring
