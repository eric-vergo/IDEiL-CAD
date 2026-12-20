/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

/-!
# A copy of leancad other than the app's

The test gives this file a copy of leancad's modules in which `LeanKernel.Draw.four`, which writes a
number as four bytes, writes five, compiled in the package `leancad` as a project that requires
leancad compiles it. The app's programs, and the worker that loads leancad's library as a plugin,
hold the compiled code of the app's own leancad under the same symbols, and Lean's interpreter runs
that code: four bytes. Lean's logic gives `fourSize` the value five. The label is approximate, with
the module named.
-/

open LeanKernel Solid

/-- Five in Lean's logic with the copy of leancad that the test gives. -/
def fourSize : Rat := (LeanKernel.Draw.four 7).size

example : fourSize = 5 := by decide

#cad block (vec 0 0 0) (vec (Surd.ofRat fourSize) 1 1)
