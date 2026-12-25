/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Sketch
import SketchProofs.Cutters

/-!
# Two cubes split by sketches

A cube cut about three axes by a chain with an arc, the part of `samples/SketchedCut.lean`, and a
cube of side 54 cut six times by one open chain of three segments, turned about each axis from both
sides. For each, one line proves that the bodies are together the cube, that no two of them have an
interior point in common, and that their volumes add up to its volume.

The proofs read the text of the part and solve no sketch. So they do not say that the part is
accepted, how many bodies it has, or that none of them is empty.
-/

namespace SplitSamples

open LeanKernel LeanKernel.Solid Sketch.Build

/-! ### A chain with an arc, about three axes -/

/-- The chain: out from the axis at the height 5, round a bend of radius 4, and down. -/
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

/-- A cube about the origin. -/
def cube : Res Solid := feature do return block (vec (-15) (-15) (-15)) (vec 15 15 15)

/-- The cube cut about the z axis. -/
def aboutZ : Res Bodies := feature do (← cube).split (← chain.revolveCutter .y (plane := .xz))

/-- The parts cut again, about the y axis. -/
def aboutY : Res Bodies := feature do (← aboutZ).split (← chain.revolveCutter .y (plane := .xy))

/-- The parts cut again, about the x axis. -/
def aboutX : Res Bodies := feature do
  (← aboutY).split (← chain.revolveCutter .y (plane := .turned .xy (-1)))

/-- The bodies divide the cube. -/
theorem aboutX_divides : aboutX.Divides cube := by split_chain

/-! ### Six cuts by one sketch -/

/-- The profile of the six cuts: flat, down a slope, and flat again. -/
def profile : Sketch := sketch do
  let a ← point "A"
  let b ← point "B"
  let c ← point "C"
  let d ← point "D"
  let _ ← segment "middle" a b
  let _ ← segment "slope" b c
  let _ ← segment "rim" c d
  fix a 0 10
  fix b 8 10
  fix c 12 8
  fix d 30 8

/-- A cube of side 54 about the origin. -/
def whole : Res Solid := feature do return block (vec (-27) (-27) (-27)) (vec 27 27 27)

/-- The cut at the top. -/
def top : Res Bodies := feature do (← whole).split (← profile.revolveCutter .y (plane := .xz))

/-- The cut at the bottom. -/
def bottom : Res Bodies := feature do
  (← top).split (← profile.revolveCutter .y (plane := .turned .xz 2))

/-- The cut at the back. -/
def back : Res Bodies := feature do (← bottom).split (← profile.revolveCutter .y (plane := .xy))

/-- The cut at the front. -/
def front : Res Bodies := feature do
  (← back).split (← profile.revolveCutter .y (plane := .turned .xy 2))

/-- The cut at the right. -/
def right : Res Bodies := feature do
  (← front).split (← profile.revolveCutter .y (plane := .turned .xy (-1)))

/-- The cut at the left, the last one. -/
def left : Res Bodies := feature do
  (← right).split (← profile.revolveCutter .y (plane := .turned .xy))

/-- The bodies divide the cube. -/
theorem left_divides : left.Divides whole := by split_chain

/-! ### A sketch carried straight through -/

/-- The cube split by the chain with an arc, carried straight through it. -/
def through : Res Bodies := feature do (← cube).split (← chain.extrudeCutter)

/-- The bodies divide the cube. -/
theorem through_divides : through.Divides cube := by split_chain

end SplitSamples
