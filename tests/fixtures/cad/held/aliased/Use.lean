/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Probe
import CadView

/-!
# A size of a module compiled in a package whose symbols begin with those of `cadview`

`probeSize` is three in Lean's logic; a process that holds the app's `CadView` runs its private
`le32` in the place of the module's definition of the same symbol and computes two. The label is
approximate, with the symbol named.
-/

open LeanKernel Solid

example : probeSize = 3 := by decide

#cad block (vec 0 0 0) (vec (Surd.ofRat (probeSize : Rat)) 1 1)
