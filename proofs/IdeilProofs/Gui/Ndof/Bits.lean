/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import IdeilGui.Ndof.Bits

/-!
# Signed and unsigned controller fields

The extractor `IdeilGui.Ndof.bits` reads one field of an integer word. The field can start
at any bit. The bits before it and after it can have any value. The signed range uses two's
complement. The statement concerns the word after byte assembly. It does not cover the report
descriptor or the order of the bytes.

## Main statements

* `IdeilProofs.Gui.Ndof.Bits.round_trip`: extraction after packing gives each value in range.
-/

namespace IdeilProofs.Gui.Ndof.Bits

open IdeilGui.Ndof (bits)

/-- Pack a value between arbitrary low and high bits. A negative value uses two's complement. -/
def pack (low high offset width : Nat) (value : Int) : Nat :=
  let raw := if value < 0 then ((2 ^ width : Nat) + value).toNat else value.toNat
  low % 2 ^ offset + 2 ^ offset * (raw + 2 ^ width * high)

/-- Extraction after packing gives every value in the signed or unsigned range of the field. -/
def RoundTrip : Prop :=
  ∀ (low high offset width : Nat) (signed : Bool) (value : Int),
    (if signed then -((2 ^ width : Nat) : Int) ≤ 2 * value ∧ 2 * value < ((2 ^ width : Nat) : Int)
     else 0 ≤ value ∧ value < ((2 ^ width : Nat) : Int)) →
    bits (pack low high offset width value) offset width signed = value

end IdeilProofs.Gui.Ndof.Bits
