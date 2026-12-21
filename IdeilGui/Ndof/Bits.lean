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

/-- Reading the field of a packed word gives the original value throughout its range. -/
theorem round_trip : RoundTrip := by
  intro low high offset width signed value h
  have hp : 0 < 2 ^ offset := Nat.pow_pos (by decide)
  have hn : 0 < 2 ^ width := Nat.pow_pos (by decide)
  dsimp only [bits, pack]
  rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (Nat.mod_lt _ hp),
    Nat.zero_add, Nat.add_mul_mod_self_left]
  cases signed <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;>
    split <;> rw [Nat.mod_eq_of_lt (by omega)] <;>
    simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, decide_eq_true_eq,
      ↓reduceIte] <;> (try split) <;> omega

end IdeilGui.Ndof
