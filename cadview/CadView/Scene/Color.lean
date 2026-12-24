/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView.Scene.Basic

/-!
# The colors of bodies as text

A file gives a color to a body of a part in the command that shows it, as a word (`red`) or as six
hexadecimal digits after `#` (`#cc3322`). This file reads and writes that text. A color is a number
of three bytes, red, green and blue, `0xRRGGBB`.

## Main definitions

* `CadView.Scene.colorWords`: the words, with their colors.
* `CadView.Scene.colorOf?`: the color of a text.
* `CadView.Scene.colorText`: the text of a color.
* `CadView.Scene.defaultColor`: the color of a body to which the file gives none.
-/

namespace CadView.Scene

/-- The words for colors. They are the ones that a palette of a program offers, in its order. -/
def colorWords : Array (String × UInt32) := #[
  ("red", 0xC8342B), ("orange", 0xF07A1A), ("yellow", 0xF2C81E), ("green", 0x2F9E4F),
  ("blue", 0x2B62C4), ("white", 0xF2F2EE), ("purple", 0x8A4FBF), ("cyan", 0x25B0C2),
  ("pink", 0xE27AAE), ("brown", 0x8C5A3A), ("gray", 0x8D949C), ("black", 0x2C2E33)]

-- The value of a hexadecimal digit.
private def digit? (c : Char) : Option UInt32 :=
  if '0' ≤ c && c ≤ '9' then some (c.val - '0'.val)
  else if 'a' ≤ c && c ≤ 'f' then some (c.val - 'a'.val + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.val - 'A'.val + 10)
  else none

/-- The color that the text `t` stands for: a word of `colorWords`, or `#` and six hexadecimal
digits. -/
def colorOf? (t : String) : Option UInt32 :=
  match t.toList with
  | '#' :: ds => if ds.length != 6 then none else
      ds.foldlM (init := 0) fun n c => (digit? c).map (n * 16 + ·)
  | _ => (colorWords.find? (·.1 == t)).map (·.2)

/-- The six hexadecimal digits of the color `c`. -/
def hexDigits (c : UInt32) : String :=
  let ds := Nat.toDigits 16 (c &&& 0xFFFFFF).toNat
  String.ofList (List.replicate (6 - ds.length) '0' ++ ds)

/-- The text of the color `c`: its word when it has one, else its digits. `colorOf?` reads it. -/
def colorText (c : UInt32) : String :=
  let c := c &&& 0xFFFFFF
  match colorWords.find? (·.2 == c) with
  | some (w, _) => w
  | none => "#" ++ hexDigits c

/-- The colors of the bodies to which a file gives none, in the order of the bodies. Neighbors in
the list are clearly different, and none is near the orange of a selected face. -/
def defaultColors : Array UInt32 :=
  #[0x7FB2E5, 0xF0D264, 0x86C98A, 0xE08FB4, 0xB9A3E3, 0x5FC4BD, 0xC9A27C, 0xD5DBE1, 0x5C86C4,
    0xA9BF4B, 0xA8637A, 0x7E8A97]

/-- The color of the body at the place `i` when the file gives it none (`defaultColors`, from the
start again after the last). -/
def defaultColor (i : Nat) : UInt32 := defaultColors[i % defaultColors.size]!

/-- The color that each of `bodies` is drawn in, `0xRRGGBB`. -/
def colorsOf (bodies : Array Body) : Array UInt32 :=
  bodies.mapIdx fun i b => b.color.getD (defaultColor i)

end CadView.Scene
