/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView
import ExportedCode

/-!
# Terms that use declarations of an imported module exported under a symbol

A size of the module that uses its exported definition is approximate, and so is a definition of
this file under whose symbol a constant of the module is exported.
-/

open LeanKernel Solid

#cad block (vec 0 0 0) (vec (Surd.ofRat importedSize) 1 1)

/-- Nine. -/
def victimSize : Rat := 9

#cad block (vec 0 0 0) (vec (Surd.ofRat victimSize) 1 1)
