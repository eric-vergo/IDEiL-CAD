/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Probe
import CadView

/-!
# A size of a module compiled in the app's own package

`widthSize` is three in Lean's logic; the app's engines run their own `String.displayWidth` in
the place of the module's and compute two. The label is approximate, with the package named.
-/

open LeanKernel Solid

example : widthSize = 3 := by decide

#cad block (vec 0 0 0) (vec (Surd.ofRat (widthSize : Rat)) 1 1)
