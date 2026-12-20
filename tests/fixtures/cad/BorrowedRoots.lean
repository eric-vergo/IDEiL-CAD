/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView
import LeanKernel.Borrowed
import Lean.Borrowed

/-!
# Modules of a project under the first components of trusted modules

Each size comes from a module of a project whose first component is that of leancad's kernel or of
Lean's own library (`tests/fixtures/cad/borrowed`). Its code was compiled while a lemma that rests
on `sorry` was in force, and gives a half where the value is two. Neither module is one that
`#cad` trusts, so the scan looks into both, finds each lemma, and evaluates neither term.
-/

open LeanKernel Solid

#cad block (vec 0 0 0) (vec (Surd.ofRat kernelLikeSize) 1 3)

#cad block (vec 0 0 0) (vec (Surd.ofRat leanLikeSize) 1 5)
