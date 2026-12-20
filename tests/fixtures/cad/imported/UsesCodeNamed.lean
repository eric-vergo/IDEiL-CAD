/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView
import CodeNamed

/-!
# A term while an imported module holds a declaration under the name of the compiler's code

No term is evaluated, also one made only of leancad's constructors.
-/

open LeanKernel Solid

#cad block (vec 0 0 0) (vec 1 1 1)
