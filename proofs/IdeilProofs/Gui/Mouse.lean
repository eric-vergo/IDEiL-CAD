/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import IdeilGui.Mouse
import IdeilProofs.Support

/-!
# The packed mouse words

These are properties of `IdeilGui.Mouse.decode`. This function changes the words that the C layer
packs for each mouse event (the native view's queue, `c/ideil_native_pointer.c`, and
`c/ideil_gui_words.c`) into editor events. The packer is in C. Thus `header` models it here, with
the same expression over the same bits as the C code (`kind | button << 3 | mousemods(m) |
amount << 8`). The modifiers are as `mousemods` sets them, and each field is in its range. The
results are these:

* The decoder gives back each field that the C side packed. These are the kind, the button (none
  for a motion), the modifiers, the wheel size, and the cell that holds the pointer.
* The two words of one scroll event over the two axes become one event on the larger axis. The
  size on the other axis goes in `cross`.
* The decoder takes out a "pointer left" word and reports it.

The proofs are by hand, over the bits of `UInt32`, because the rule of the package bans
`bv_decide`. It is not proved that the C code calculates what `header` states. This agreement is
read from the source. The floating-point size that the C side rounds (`hund`) is an input of the
model.

## Main statements

* `IdeilProofs.Gui.Mouse.decode_header`: one packed event decodes to its fields.
* `IdeilProofs.Gui.Mouse.decode_pair`: a scroll event over the two axes decodes to one event on
  the larger axis.
* `IdeilProofs.Gui.Mouse.takeLeft_left`: a "pointer left" word is removed and reported.
-/

namespace IdeilProofs.Gui.Mouse

open IdeilGui.Mouse Ideil.Term
open IdeilProofs.Support

/-- The modifier bits as the C side packs them (`mousemods`, from the modifiers of the event). Bit
5 is Shift, bit 6 is Ctrl or Cmd, and bit 7 is Alt (Option). -/
def modBits (shift ctrl alt : Bool) : UInt32 :=
  (if shift then 32 else 0) ||| (if ctrl then 64 else 0) ||| (if alt then 128 else 0)

/-- A mouse event's header word as the C side packs it: `kind | button << 3 | mods | amount << 8`.
For a wheel event, `amount` is its size in hundredths of a step, in bits 8 to 23. For the other
kinds, it is 0. -/
def header (kind button : UInt32) (shift ctrl alt : Bool) (amount : UInt32) : UInt32 :=
  kind ||| button <<< 3 ||| modBits shift ctrl alt ||| amount <<< 8

/-- The modifier bits as a number. -/
private theorem modBits_toNat (s c a : Bool) :
    (modBits s c a).toNat = 32 * s.toNat + 64 * c.toNat + 128 * a.toNat := by
  cases s <;> cases c <;> cases a <;> decide

/-- A left shift that does not overflow multiplies. -/
private theorem shl_toNat (x : UInt32) (n : Nat) (hn : n < 32) (hx : x.toNat * 2 ^ n < 2 ^ 32) :
    (x <<< n.toUInt32).toNat = x.toNat * 2 ^ n := by
  rw [UInt32.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.toUInt32, UInt32.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 32), Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hx]

/-- The header word as a number: its fields at their places. -/
private theorem header_toNat (k b amt : UInt32) (s c a : Bool) (hk : k.toNat < 8)
    (hb : b.toNat < 4) (ha : amt.toNat < 65536) :
    (header k b s c a amt).toNat =
      k.toNat + 8 * b.toNat + 32 * s.toNat + 64 * c.toNat + 128 * a.toNat + 256 * amt.toNat := by
  have hb3 := shl_toNat b 3 (by omega) (by omega)
  have ha8 := shl_toNat amt 8 (by omega) (by omega)
  simp only [Nat.reducePow] at hb3 ha8
  simp only [header, UInt32.toNat_or, modBits_toNat]
  rw [show (3 : UInt32) = (3 : Nat).toUInt32 from rfl,
    show (8 : UInt32) = (8 : Nat).toUInt32 from rfl, hb3, ha8]
  have hs := Bool.toNat_le s
  have hc := Bool.toNat_le c
  have hl := Bool.toNat_le a
  rw [or_eq_add (x := k.toNat) (y := b.toNat * 8) (n := 3) (by omega) (by omega)]
  rw [or_eq_add (x := k.toNat + b.toNat * 8) (n := 5) (by omega) (by omega)]
  rw [or_eq_add (y := amt.toNat * 256) (n := 8) (by omega) (by omega)]
  omega

/-- The fields `decode` reads of a word whose number is a header's, plus `pairBit` when `p`. -/
private theorem fields (H k b amt : UInt32) (s c a p : Bool) (hk : k.toNat < 8)
    (hb : b.toNat < 4) (ha : amt.toNat < 65536)
    (hN : H.toNat = k.toNat + 8 * b.toNat + 32 * s.toNat + 64 * c.toNat + 128 * a.toNat +
      256 * amt.toNat + 2 ^ 25 * p.toNat) :
    H &&& 7 = k ∧ (H >>> 3) &&& 3 = b ∧ H.toNat >>> 8 &&& 65535 = amt.toNat ∧
      (H &&& 32 != 0) = s ∧ (H &&& 64 != 0) = c ∧ (H &&& 128 != 0) = a ∧
      (H &&& pairBit != 0) = p := by
  have hs := Bool.toNat_le s
  have hc := Bool.toNat_le c
  have hl := Bool.toNat_le a
  have hp := Bool.toNat_le p
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_and, show (7 : UInt32).toNat = 2 ^ 3 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hN]
    omega
  · apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_and, UInt32.toNat_shiftRight, show (3 : UInt32).toNat = 2 ^ 2 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, show (2 ^ 2 - 1) % 32 = 3 from rfl,
      Nat.shiftRight_eq_div_pow, hN]
    omega
  · rw [show (65535 : Nat) = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow, hN]
    simp only [Nat.reducePow]
    omega
  · exact bit_eq H 32 5 rfl s (by rw [hN]; cases s <;> cases c <;> cases a <;> simp <;> omega)
  · exact bit_eq H 64 6 rfl c (by rw [hN]; cases s <;> cases c <;> cases a <;> simp <;> omega)
  · exact bit_eq H 128 7 rfl a (by rw [hN]; cases s <;> cases c <;> cases a <;> simp <;> omega)
  · exact bit_eq H pairBit 25 rfl p (by rw [hN]; cases p <;> simp <;> omega)

/-- One packed event decodes to one editor event. The packed event is its header and the `x`, `y`
of the pointer in canvas pixels. The editor event has these values that were packed:

* the kind;
* the button (none for a motion, kind 5);
* the modifiers;
* the wheel size (for the four wheel kinds).

The event is at the cell that holds the pointer. The fields are in their ranges (kind below 8,
button below 4, size below 2¹⁶), as the C side packs them. -/
theorem decode_header (k b amt x y : UInt32) (s c a : Bool) (hk : k.toNat < 8)
    (hb : b.toNat < 4) (ha : amt.toNat < 65536) (cw ch : Nat) (kind : MouseKind)
    (hkind : kindOf k = some kind) :
    decode cw ch #[header k b s c a amt, x, y] =
      #[{ kind, button := if k = 5 then .none else buttonOf b, col := x.toNat / max cw 1,
          row := y.toNat / max ch 1, mods := { shift := s, ctrl := c, alt := a },
          amount := if k = 3 ∨ k = 4 ∨ k = 6 ∨ k = 7 then amt.toNat else 0 }] := by
  obtain ⟨f7, fb, fa, b5, b6, b7, -⟩ := fields _ k b amt s c a false hk hb ha
    (by rw [header_toNat k b amt s c a hk hb ha]; simp)
  have h52 : ¬(k = 5 ∧ k = 2) := fun ⟨h5, h2⟩ => by rw [h5] at h2; exact absurd h2 (by decide)
  simp [decode, f7, fb, fa, b5, b6, b7, pairedAt, hkind, h52, or_assoc]

/-- Take the two words of one scroll event that moved the two axes. These are the vertical word,
and then the horizontal word with `pairBit`, as `ideil_gui_drain_wheel` packs them. They decode to
one event. The event is on the horizontal axis if that axis moved further, and on the vertical
axis if not. The size on the other axis goes in `cross`. -/
theorem decode_pair (kv kh av ah x y : UInt32) (s c a : Bool) (hv : kv = 3 ∨ kv = 4)
    (hh : kh = 6 ∨ kh = 7) (hav : av.toNat < 65536) (hah : ah.toNat < 65536) (cw ch : Nat)
    (kindV kindH : MouseKind) (hkv : kindOf kv = some kindV) (hkh : kindOf kh = some kindH) :
    decode cw ch #[header kv 3 s c a av, x, y, header kh 3 s c a ah ||| pairBit, x, y] =
      let ev (kind : MouseKind) (amount cross : Nat) : Mouse :=
        { kind, col := x.toNat / max cw 1, row := y.toNat / max ch 1,
          mods := { shift := s, ctrl := c, alt := a }, amount, cross }
      #[if ah.toNat > av.toNat then ev kindH ah.toNat av.toNat
        else ev kindV av.toNat ah.toNat] := by
  have hkv8 : kv.toNat < 8 := by rcases hv with rfl | rfl <;> decide
  have hkh8 : kh.toNat < 8 := by rcases hh with rfl | rfl <;> decide
  obtain ⟨f7, fb, fa, b5, b6, b7, -⟩ := fields _ kv 3 av s c a false hkv8 (by decide) hav
    (by rw [header_toNat kv 3 av s c a hkv8 (by decide) hav]; simp)
  have hH := header_toNat kh 3 ah s c a hkh8 (by decide) hah
  simp only [show (3 : UInt32).toNat = 3 from rfl] at hH
  have hs := Bool.toNat_le s
  have hc := Bool.toNat_le c
  have hl := Bool.toNat_le a
  obtain ⟨g7, gb, ga, c5, c6, c7, gp⟩ :=
    fields (header kh 3 s c a ah ||| pairBit) kh 3 ah s c a true hkh8 (by decide) hah (by
      rw [UInt32.toNat_or, hH, or_eq_add (n := 25) (by omega) (by decide),
        show pairBit.toNat = 2 ^ 25 from rfl]
      simp only [Bool.toNat_true, show (3 : UInt32).toNat = 3 from rfl])
  have hbv : buttonOf 3 = .none := rfl
  have gp' : ¬((header kh 3 s c a ah ||| pairBit) &&& pairBit = 0) := by simpa using gp
  have ga' : ((header kh 3 s c a ah).toNat ||| pairBit.toNat) >>> 8 &&& 65535 = ah.toNat := by
    simpa [UInt32.toNat_or] using ga
  rcases hv with rfl | rfl <;> rcases hh with rfl | rfl <;>
    simp [decode, f7, fb, fa, b5, b6, b7, g7, gb, ga', c5, c6, c7, gp', pairedAt, hkv, hkh, hbv,
      show List.range' 0 2 = [0, 1] from rfl]

/-- When the window moved under a pointer that did not move, the C side packs a word (kind 5 with
`leftBit`, no modifiers or position). The decoder takes this word out of the batch and reports it.
-/
theorem takeLeft_left :
    takeLeft #[header 5 3 false false false 0 ||| leftBit, 0, 0] = (#[], true) := by
  have h7 : (header 5 3 false false false 0 ||| leftBit) &&& 7 = 5 := by decide
  have hl : ¬((header 5 3 false false false 0 ||| leftBit) &&& leftBit = 0) := by decide
  simp [takeLeft, h7, hl]

-- The statements are not vacuous: a right-button press with Shift at pixel (130, 41) in 10 × 20
-- cells is a press of the right button at cell (13, 2) (evaluated).
#guard
  decode 10 20 #[header 0 1 true false false 0, 130, 41] ==
    #[{ kind := .press, button := .right, col := 13, row := 2, mods := { shift := true } }]
-- A trackpad event of 0.3 steps down and 1.2 steps right is one event to the right.
#guard
  decode 10 20 #[header 4 3 false false false 30, 0, 0,
    header 7 3 false false false 120 ||| pairBit, 0, 0] ==
    #[{ kind := .wheelRight, col := 0, row := 0, amount := 120, cross := 30 }]

end IdeilProofs.Gui.Mouse
