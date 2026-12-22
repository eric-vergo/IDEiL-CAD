/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

/-!
# A definition under a name of Lake

Lake's library holds a function `Lake.zpad`, which pads a number with zeros. The worker of the app
loads that library, so its compiled code runs Lake's function in the place of this file's
definition of the same name. Lean's logic gives `padSize` the value two; the worker computes
three. The label is approximate in every process, with the reason.
-/

open LeanKernel Solid

/-- The digits of `n + len`, never inlined. -/
@[noinline] def Lake.zpad (n len : Nat) : String := toString (n + len)

/-- Two in Lean's logic: the length of `"10"`. -/
def padSize : Rat := (Lake.zpad 7 3).length

example : padSize = 2 := by decide

#cad block (vec 0 0 0) (vec (Surd.ofRat padSize) 1 1)
