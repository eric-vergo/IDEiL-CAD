/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Sketch
import SketchProofs.Cutters

/-!
# A cube split by sketches

A cube of side 54 is cut by one open chain of three segments, turned about each axis from both
sides: six times, one cut after another (`left`), and from all six sides in one step (`pieces`). It
is also cut once by the same chain carried straight through. For each of the three, one line proves
that the bodies are together the cube, that no two of them have an interior point in common, and
that their volumes add up to its volume.

Of `pieces`, four bodies are kept (`printed`). These are not together the cube: one line proves that
they lie in it, that no two have an interior point in common, and that their volumes add up to at
most its volume.

The proofs read the text of the part and solve no sketch. So they do not say that the part is
accepted, how many bodies it has, or that none of them is empty.
-/

namespace SplitSamples

open LeanKernel LeanKernel.Solid Sketch.Build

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

/-! ### The same six cuts in one step -/

/-- The cube cut from all six sides in one step. -/
def pieces : Res Bodies := feature do (← whole).splitEach (← profile.revolveCutters .y)

/-- Four of its bodies. -/
def printed : Res Bodies := feature do
  (← pieces).keep ["pieces.up", "pieces.up.right", "pieces.up.right.back", "pieces.core"]

/-- The bodies divide the cube. -/
theorem pieces_divides : pieces.Divides whole := by split_chain

/-- The four bodies lie in the cube, no two have an interior point in common, and their volumes add
up to at most its volume. They are not said to be the whole cube. -/
theorem printed_within : printed.Within whole := by split_chain

/-! ### A sketch carried straight through -/

/-- The cube split by the profile, carried straight through it. -/
def through : Res Bodies := feature do (← whole).split (← profile.extrudeCutter)

/-- The bodies divide the cube. -/
theorem through_divides : through.Divides whole := by split_chain

end SplitSamples
