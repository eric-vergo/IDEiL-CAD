/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import CadView
import SketchNumeric

/-!
# A polygon from the approximate solver

The equal legs of a right triangle with hypotenuse 5 require simultaneous placement.
The approximate extrusion rounds both legs to 3.536 and has height 1.
-/

open LeanKernel Sketch.Build set_option cad.bounds false

/-- The triangle has no first construction step after the origin. -/
def isosceles : Sketch := sketch do
  let a ← point "A"
  let b ← point "B"
  let c ← point "C"
  let ab ← segment "AB" a b
  let ac ← segment "AC" a c
  let _ ← segment "BC" b c
  fix a 0 0
  horizontal ab
  vertical ac
  distance b c 5
  equalLength ab ac
  east b a
  north c a

/-- The solid of the nearby polygon, or a refusal. -/
def nearby : Solid :=
  match Sketch.Numeric.extrude isosceles #[0, 0, 3, 0, 0, 4] 0 1 with
  | .ok part => part
  | .error why => .refused { why }

#cad nearby
