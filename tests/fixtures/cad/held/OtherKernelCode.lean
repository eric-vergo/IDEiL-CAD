/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

/-!
# A copy of leancad whose declarations are the app's, with other compiled code

The test gives this file a copy of leancad's modules in which `LeanKernel.Draw.adler`, a checksum,
is implemented by `LeanKernel.Draw.crc`, another checksum: the declarations are those of the app's
leancad, and compiled code runs `crc` in the place of `adler`. Lean's logic gives `adlerSize` the
value two, and the copy's compiled code computes one. The label is approximate, with the module
named.
-/

open LeanKernel Solid

/-- One more than the remainder by three of the checksum of one byte: two in Lean's logic. -/
def adlerSize : Rat := ((LeanKernel.Draw.adler ⟨#[1]⟩).toNat % 3 + 1 : Nat)

#cad block (vec 0 0 0) (vec (Surd.ofRat adlerSize) 1 1)
