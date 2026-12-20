/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView
import GeneratedIndex

/-!
# Terms that use the constructor indices of an imported module

Both sizes, and an equality of the imported enumeration written in the term, are approximate: the
module keeps only the last value of the `implemented_by` of each index.
-/

open LeanKernel Solid

#cad block (vec 0 0 0) (vec (Surd.ofRat hourSize) 1 1)

#cad block (vec 0 0 0) (vec (Surd.ofRat turnSize) 1 1)

#cad block (vec 0 0 0) (vec (if Hour.am = Hour.pm then 1 else 2) 1 1)
