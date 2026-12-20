/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView
import UncheckedBound

/-!
# A term that relies on a theorem of an imported module that Lean's kernel did not check

The size read past the end is not evaluated; the size read on a true bound is exact, not proved.
-/

open LeanKernel Solid

#cad block (vec 0 0 0) (vec (Surd.ofRat importedPastEnd) 1 1)

#cad block (vec 0 0 0) (vec (Surd.ofRat importedLast) 1 1)
