/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Sketch
import CadView

/-!
# Features made of sketches

A circle revolved about a line beside it, all the way round and by a quarter turn, a rectangle with
a round hole, extruded, and the same plate from a sketch with freedom left. The values of all are
exact, not proved, and the last has a remark that its places are taken as drawn.
-/

open LeanKernel Sketch.Build

/-- A circle of radius 2, its centre 5 from a line. -/
def ring : Sketch := sketch do
  let o ← point "O"
  let top ← point "top"
  let c ← point "C"
  let _ ← line "axis" o top
  let r ← circle "ring" c
  fix o 0 0
  fix top 0 1
  fix c 5 0
  radius r 2

/-- A torus. -/
def oring : Res Solid := feature do ring.revolve (.line "axis") (plane := .xz)

#cad oring

/-- A quarter of it. -/
def elbow : Res Solid := feature do ring.revolve (.line "axis") 90 (plane := .xz)

#cad elbow

/-- A rectangle 4 by 3 with a hole of radius 1. Without its last corner it has freedom left. -/
def outline (whole : Bool) : Sketch := sketch do
  let a ← point "A"
  let b ← point "B"
  let c ← point "C"
  let d ← point "D"
  let m ← point "M"
  let _ ← segment "AB" a b
  let _ ← segment "BC" b c
  let _ ← segment "CD" c d
  let _ ← segment "DA" d a
  let hole ← circle "hole" m
  fix a 0 0
  fix b 4 0
  fix c 4 3
  if whole then fix d 0 3 else place d 0 3
  fix m 2 (3 / 2)
  radius hole 1

/-- The plate. -/
def plate : Res Solid := feature do (outline true).extrude 0 2

#cad plate

/-- The plate of the sketch with freedom left. -/
def loose : Res Solid := feature do (outline false).extrude 0 2

#cad loose
