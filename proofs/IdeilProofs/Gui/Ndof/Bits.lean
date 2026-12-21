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

/-- For every offset, width and choice of surrounding bits, `bits` reads the value that
`pack` puts in the field if it fits the selected signed or unsigned range. This is a property
of the integer word after byte assembly. -/
theorem round_trip :
  ∀ (low high offset width : Nat) (signed : Bool) (value : Int),
    (if signed then -((2 ^ width : Nat) : Int) ≤ 2 * value ∧ 2 * value < ((2 ^ width : Nat) : Int)
     else 0 ≤ value ∧ value < ((2 ^ width : Nat) : Int)) →
    bits (pack low high offset width value) offset width signed = value := by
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

-- A signed minimum at an offset that crosses a byte boundary.
example : bits (pack 127 19 7 16 (-32768)) 7 16 true = -32768 :=
  round_trip 127 19 7 16 true (-32768) (by decide)

end IdeilProofs.Gui.Ndof.Bits
