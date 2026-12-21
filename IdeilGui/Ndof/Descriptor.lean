/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import IdeilGui.Ndof.Bits

/-!
# HID report descriptors

Read short items. Only input fields advance the position in an input report. Keep the
positions of padding and vendor fields but give them no action. Resolve local usage pages
when the local item occurs, including extended usages.
-/

namespace IdeilGui.Ndof

/-- Maximum descriptor length in bytes, also the native limit. -/
def descriptorLimit := 4096

/-- Maximum input payload in bytes, excluding a report number. -/
def payloadLimit := 256

/-- Maximum fields in the table, including padding. -/
def fieldLimit := 1024

/-- Maximum count in one item and length of one expanded usage list. -/
def countLimit := 256

/-- Maximum depth of either stack. -/
def depthLimit := 16

/-- The bits of one control at an offset from the low bit of the first data byte. -/
structure Field where
  /-- Usage page in the high half and usage in the low half. Zero for padding. -/
  usage : Nat
  /-- Position in bits. -/
  offset : Nat
  /-- Width in bits. -/
  width : Nat
  /-- The logical minimum is negative. -/
  signed : Bool
  /-- A list of button numbers in a button array report. -/
  numbers : Bool

/-- The input part of one report number. -/
structure Layout where
  /-- Report number, zero if the device does not use report numbers. -/
  id : Nat
  /-- Length in bits including padding. -/
  size : Nat := 0
  /-- Fields in descriptor order. -/
  fields : Array Field := #[]

/-- Assemble the first byte as the least significant one. -/
def word (bytes : ByteArray) : Nat := Id.run do
  let mut result := 0
  for i in [0:bytes.size] do
    result := result * 256 + (bytes[bytes.size - i - 1]?.getD 0).toNat
  return result

private structure Globals where
  page : Nat := 0
  width : Nat := 0
  count : Nat := 0
  id : Nat := 0
  signed : Bool := false

private structure Parser where
  g : Globals := {}
  stack : List Globals := []
  depth : Nat := 0
  usages : Array Nat := #[]
  first : Option Nat := none
  layouts : Array Layout := #[]
  total : Nat := 0

/-- Allocate the fields of an Input item after checking both the table and the payload. -/
private def input (s : Parser) (flags : Nat) : Option Parser := do
  let g := s.g
  let idx := s.layouts.findIdx (·.id == g.id)
  let layout := s.layouts[idx]?.getD { id := g.id }
  let size := layout.size + g.width * g.count
  guard (size ≤ payloadLimit * 8 && s.total + g.count ≤ fieldLimit)
  guard (s.layouts.all fun l => (l.id == 0) == (g.id == 0))
  let mut fields := layout.fields
  for i in [0:g.count] do
    let usage := s.usages[i]?.getD (s.usages.back?.getD (g.page * 65536))
    let numbers := (g.id == 28 || g.id == 29) && g.width == 16 && usage / 65536 == 9
    let data := flags % 2 == 0 && (flags / 2 % 2 == 1 || numbers)
    fields := fields.push ⟨if data then usage else 0, layout.size + i * g.width,
      g.width, g.signed, numbers && data⟩
  let next := { layout with size, fields }
  let layouts := if idx < s.layouts.size then s.layouts.set! idx next else s.layouts.push next
  return { s with layouts, total := s.total + g.count }

/-- Consume a short item. Main items clear local state. -/
private def item (s : Parser) (tag n v : Nat) : Option Parser := do
  let g := s.g
  let usage := if n == 4 then v else g.page * 65536 + v
  match tag with
  | 4 =>
    guard (n > 0 && v ≤ 65535)
    return { s with g := { g with page := v } }
  | 20 =>
    guard (n > 0)
    return { s with g := { g with signed := v ≥ 2 ^ (8 * n - 1) } }
  | 116 =>
    guard (v > 0 && v ≤ 32)
    return { s with g := { g with width := v } }
  | 132 =>
    guard (n == 1 && v > 0)
    return { s with g := { g with id := v } }
  | 148 =>
    guard (v > 0 && v ≤ countLimit)
    return { s with g := { g with count := v } }
  | 164 =>
    guard (n == 0 && s.stack.length < depthLimit)
    return { s with stack := g :: s.stack }
  | 180 =>
    let h :: rest := s.stack | none
    guard (n == 0)
    return { s with stack := rest, g := h }
  | 8 =>
    guard (n > 0 && s.first.isNone && s.usages.size < countLimit)
    return { s with usages := s.usages.push usage }
  | 24 =>
    guard (n > 0 && s.first.isNone)
    return { s with first := some usage }
  | 40 =>
    let lo ← s.first
    guard (n > 0 && lo ≤ usage && lo / 65536 == usage / 65536)
    guard (s.usages.size + (usage - lo + 1) ≤ countLimit)
    let mut usages := s.usages
    for u in [lo:usage + 1] do usages := usages.push u
    return { s with usages, first := none }
  | 160 =>
    guard (n == 1 && s.depth < depthLimit && s.first.isNone)
    return { s with depth := s.depth + 1, usages := #[] }
  | 192 =>
    guard (n == 0 && s.depth > 0 && s.first.isNone)
    return { s with depth := s.depth - 1, usages := #[] }
  | 128 | 144 | 176 =>
    guard (n > 0 && s.depth > 0 && g.width > 0 && g.count > 0 && s.first.isNone)
    let next ← if tag == 128 then input s v else some s
    return { next with usages := #[] }
  -- Logical maximum, physical limits, units, designators and string indices.
  | 36 | 52 | 68 | 84 | 100 | 56 | 72 | 88 | 120 | 136 | 152 =>
    guard (n > 0)
    return s
  | _ => none

/-- Read a descriptor. Refuse long, reserved, incomplete or excessive items and open stacks. -/
def parse (bytes : ByteArray) : Option (Array Layout) := do
  guard (bytes.size ≤ descriptorLimit)
  let mut s : Parser := {}
  let mut i := 0
  for _ in [0:bytes.size] do
    if i == bytes.size then break
    let tag := (← bytes[i]?).toNat
    let n := if tag % 4 == 3 then 4 else tag % 4
    guard (i + 1 + n ≤ bytes.size)
    s ← item s (tag - tag % 4) n (word (bytes.extract (i + 1) (i + 1 + n)))
    i := i + 1 + n
  guard (s.depth == 0 && s.stack.isEmpty && s.first.isNone && s.usages.isEmpty && s.total > 0)
  return s.layouts

end IdeilGui.Ndof
