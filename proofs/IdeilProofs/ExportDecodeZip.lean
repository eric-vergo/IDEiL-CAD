/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Codex (OpenAI)
-/
import CadView.Cad.Print.ThreeMf

/-!
# Reading the stored model in an exported 3MF archive

This reader uses the lengths in the three local headers, independently of the writer. It reads the
entry name and payload from the bytes. It does not check the central directory or the checksums.
-/

namespace IdeilProofs.ExportDecode

open CadView.Cad.Print

/-- A little-endian 32-bit number, as a natural number. -/
def little (a b c d : UInt8) : Nat :=
  a.toNat + 256 * b.toNat + 65536 * c.toNat + 16777216 * d.toNat

/-- Read the name and stored data of one local ZIP entry, leaving the remaining bytes. -/
def entry? (xs : List UInt8) : Option (List UInt8 × List UInt8 × List UInt8) := do
  let 0x50 :: 0x4b :: 3 :: 4 :: rest := xs | none
  let a :: b :: c :: d :: fields := rest.drop 14 | none
  let i :: j :: k :: l :: body := fields.drop 4 | none
  let n := i.toNat + 256 * j.toNat
  let payload := body.drop (n + (k.toNat + 256 * l.toNat))
  let size := little a b c d
  return (body.take n, payload.take size, payload.drop size)

/-- The model bytes from the third stored entry of an archive in the exporter's layout. -/
def modelBytes (b : ByteArray) : Option ByteArray := do
  let (_, _, rest) ← entry? b.data.toList
  let (_, _, rest) ← entry? rest
  let (name, data, _) ← entry? rest
  if name = "3D/3dmodel.model".toUTF8.data.toList then some data.toByteArray else none

/-- Every successful 3MF export yields the entire model part upon reading the archive. -/
def ZipLaw : Prop :=
  ∀ (title note : String) (l : Array Named) (b : ByteArray),
    threeMf title note l = .ok b → modelBytes b = some (modelPart title note l)

end IdeilProofs.ExportDecode
