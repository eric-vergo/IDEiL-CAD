/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/

/-!
# Fields of a multi-axis controller

Bit zero is the low bit of the first byte. The field is a two's complement integer if the
logical minimum in the report descriptor is negative.
-/

namespace IdeilGui.Ndof

/-- Read `width` bits from `word` at `offset`. Use the high bit as a sign bit if `signed`. -/
def bits (word offset width : Nat) (signed : Bool) : Int :=
  let modulus := 2 ^ width
  let raw := word / 2 ^ offset % modulus
  if signed && 2 * raw ≥ modulus then (raw : Int) - modulus else raw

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

end IdeilGui.Ndof
