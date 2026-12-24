/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView
import SketchView

/-!
# A cut drawn as an open sketch

An open chain of a line, an arc and a line. It bounds nothing, so it makes no solid. Revolved about
an axis it is a surface, and that surface splits a cube, once about each of x, y and z. The chain is
carried on straight at its ends, so it goes through the whole cube.
-/

open LeanKernel Solid Sketch.Build

/-- The chain: out from the axis at the height 5, round a bend of radius 4, and down. The segment
from the centre of the bend is construction: it says where the bend ends. -/
def chain : Sketch := sketch do
  let a ← point "A"
  let b ← point "B"
  let c ← point "C"
  let d ← point "D"
  let o ← point "O"
  let _ ← segment "flat" a b
  let _ ← arc "bend" o b c false
  let _ ← segment "rim" c d
  let level ← segment "OC" o c
  construction level
  fix a 0 5
  fix b 6 5
  fix o 6 1
  horizontal level
  east c o
  fix d 10 (-20)

#sketch chain

/-- A cube about the origin. -/
def cube : Res Solid := feature do return block (vec (-15) (-15) (-15)) (vec 15 15 15)

/-- The cube cut about the z axis. -/
def aboutZ : Res Bodies := feature do (← cube).split (← chain.revolveCutter .y (plane := .xz))

/-- The parts cut again, about the y axis. -/
def aboutY : Res Bodies := feature do (← aboutZ).split (← chain.revolveCutter .y (plane := .xy))

/-- The parts cut again, about the x axis: the plane of x and y with the drawing turned, so that up
in the sketch is along x. -/
def aboutX : Res Bodies := feature do
  (← aboutY).split (← chain.revolveCutter .y (plane := .turned .xy (-1)))

/-- What the first cut leaves around the turned surface. -/
def outer : Res Solid := do (← aboutZ).body "aboutZ.inside"

#cad outer

/-- What the first cut takes out. -/
def core : Res Solid := do (← aboutZ).body "aboutZ.outside"

#cad core

/-- What all three cuts leave around the turned surfaces. leancad has bounds for its volume and no
closed form, because two of the bends meet in curves that no square roots describe. -/
def leftOver : Res Solid := do
  (← aboutX).body "aboutZ.inside.aboutY.inside.aboutX.inside"

set_option cad.timeout 200000 in
#cad leftOver
