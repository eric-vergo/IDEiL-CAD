/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView
import RefusedHidden

/-!
# A term that relies on a declaration of an imported module that the kernel refused

The size read past the end on its strength is not evaluated.
-/

open LeanKernel Solid

#cad block (vec 0 0 0) (vec (Surd.ofRat (importedThreeSizes[4]'importedRefusedFalse.elim)) 1 1)
