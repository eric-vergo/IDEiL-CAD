/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView
import SketchView

/-!
# A cut drawn as an open sketch

An open chain of a line, an arc and a line. It bounds nothing, so it makes no solid. Revolved about
an axis it is a surface, and that surface splits a cube, once about each of x, y and z, as the cuts
of a turning puzzle do. The chain is carried on straight at its outer end, so it goes through the
whole cube.
-/

open LeanKernel Solid Sketch.Build

/-- The chain: flat from the axis at the height 12, round an arc of radius 13 about the origin, and
flat again at the height 5. The segment from the origin to the end of the arc is construction: it is
no edge of the chain. -/
def chain : Sketch := sketch do
  let a ← point "A"
  let b ← point "B"
  let c ← point "C"
  let d ← point "D"
  let o ← point "O"
  let _ ← segment "cap" a b
  let _ ← arc "ball" o b c false
  let flat ← segment "flat" c d
  let arm ← segment "OC" o c
  construction arm
  fix o 0 0
  fix a 0 12
  fix b 5 12
  fix d 20 5
  horizontal flat
  east c o

#sketch chain

/-- A cube of side 30 about the origin. -/
def cube : Res Solid := feature do return block (vec (-15) (-15) (-15)) (vec 15 15 15)

/-- The cube cut about the z axis. -/
def aboutZ : Res Bodies := feature do (← cube).split (← chain.revolveCutter .y (plane := .xz))

/-- The parts cut again, about the y axis. -/
def aboutY : Res Bodies := feature do (← aboutZ).split (← chain.revolveCutter .y (plane := .xy))

/-- The parts cut again, about the x axis: the plane of x and y with the drawing turned, so that up
in the sketch is along x. -/
def aboutX : Res Bodies := feature do
  (← aboutY).split (← chain.revolveCutter .y (plane := .turned .xy (-1)))

/-- The layer that the first cut takes off. -/
def layer : Res Solid := do (← aboutZ).body "aboutZ.inside"

#cad layer

/-- What the first cut leaves. -/
def below : Res Solid := do (← aboutZ).body "aboutZ.outside"

#cad below

/-- A corner of the cube, which all three cuts take off, hollow where the ball was. -/
def corner : Res Solid := do
  (← aboutX).body "aboutZ.inside.aboutY.inside.aboutX.inside"

#cad corner
