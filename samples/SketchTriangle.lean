/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import SketchView

/-!
# A sketch to draw on

A triangle with a fixed corner and a horizontal side. The other two corners are free, and the
`place` lines say where they are drawn. In the CAD view, drag a corner: the numbers of its `place`
line follow.
-/

open LeanKernel Sketch.Build

/-- A triangle with three degrees of freedom left. -/
def triangle : Sketch := sketch do
  let a ← point "A"
  let b ← point "B"
  let c ← point "C"
  let ab ← segment "AB" a b
  let bc ← segment "BC" b c
  let ca ← segment "CA" c a
  fix a 0 0
  horizontal ab
  place b 4 0
  place c 1 3

#sketch triangle
