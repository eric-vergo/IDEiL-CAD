/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView
import Initial

/-!
# Constants that an initialization of an imported module sets

The compiled values of these constants come from initializations that Lean runs at import, not
from their values: the terms' volumes are 1 and, for the opaque constant, not one that Lean's
logic gives; the code gives 2, 6 and 10. Each label is approximate.
-/

open LeanKernel Solid

#cad block (vec 0 0 0) (vec (Surd.ofRat initDefSize) 1 1)

#cad block (vec 0 0 0) (vec (Surd.ofRat initSize) 1 3)

#cad block (vec 0 0 0) (vec (Surd.ofRat initThrough) 1 5)
