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

end IdeilGui.Ndof
