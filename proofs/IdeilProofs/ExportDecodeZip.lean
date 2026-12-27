/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import CadView.Cad.Print.ThreeMf

/-!
# Reading the stored model in an exported 3MF archive

This reader uses the lengths in the three local headers, independently of the writer. It reads the
entry name and payload from the bytes. It does not check the central directory or the checksums.

## Main statements

* `IdeilProofs.ExportDecode.zipLaw` recovers the model bytes of every successful 3MF archive.
* `IdeilProofs.ExportDecode.little_bytes` recovers unsigned 32-bit words in ZIP and binary STL.
* `IdeilProofs.ExportDecode.archive_example` exhibits a successful archive with two names.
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

/-- Reading the four bytes of a ZIP size or STL word recovers its unsigned value. -/
theorem little_bytes (n : UInt32) :
    n.toUInt8.toNat + 256 * (n >>> 8).toUInt8.toNat +
      65536 * (n >>> 16).toUInt8.toNat + 16777216 * (n >>> 24).toUInt8.toNat = n.toNat := by
  have h := n.toNat_lt
  simp only [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, UInt32.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  change n.toNat % 256 + 256 * (n.toNat / 256 % 256) +
    65536 * (n.toNat / 65536 % 256) + 16777216 * (n.toNat / 16777216 % 256) = n.toNat
  omega

/-- Reading the two bytes of a name length preserves all sixteen bits. -/
private theorem name_length (n : UInt16) :
    n.toUInt8.toNat + 256 * (n >>> 8).toUInt8.toNat = n.toNat := by
  have h := n.toNat_lt
  simp only [UInt16.toNat_toUInt8, UInt16.toNat_shiftRight, UInt16.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  change n.toNat % 256 + 256 * (n.toNat / 256 % 256) = n.toNat
  omega

/-- The local part of one loop iteration, definitionally equal to the private header
followed by the name and payload. The proof of `zip_layout` checks that equality. -/
private def store (out name data : ByteArray) : ByteArray :=
  let b := push32 out 0x04034b50
  let b := push16 (push16 (push16 (push16 (push16 b 20) 0x800) 0) 0) 0x21
  let b := push32 (push32 (push32 b (LeanKernel.Draw.crc data)) data.size.toUInt32)
    data.size.toUInt32
  push16 (push16 b name.size.toUInt16) 0 ++ name ++ data

/-- One complete local record without preceding bytes. -/
private def record (name data : ByteArray) : List UInt8 :=
  (store ByteArray.empty name data).data.toList

/-- The local record extends its input without overwriting the preceding bytes. -/
private theorem store_append (out name data : ByteArray) :
    (store out name data).data.toList = out.data.toList ++ record name data := by
  simp only [record, store, push16, push32, ByteArray.toList_data_append, ByteArray.data_push,
    Array.toList_push, List.append_assoc]
  rfl

/-- A stored entry ends exactly where the next one begins, whatever follows it. -/
private theorem read_record (name data : ByteArray) (tail : List UInt8)
    (hn : name.size < 2 ^ 16) (hd : data.size < 2 ^ 32) :
    entry? (record name data ++ tail) = some (name.data.toList, data.data.toList, tail) := by
  let i := name.size.toUInt16
  let a := data.size.toUInt32
  let n := i.toUInt8.toNat + 256 * (i >>> 8).toUInt8.toNat
  let s := little a.toUInt8 (a >>> 8).toUInt8 (a >>> 16).toUInt8 (a >>> 24).toUInt8
  have hn' : name.data.toList.length = n := by
    rw [Array.length_toList, ByteArray.size_data, show n = i.toNat from name_length i]
    exact (Nat.mod_eq_of_lt hn).symm
  have hd' : data.data.toList.length = s := by
    rw [Array.length_toList, ByteArray.size_data, show s = a.toNat from little_bytes a]
    exact (Nat.mod_eq_of_lt hd).symm
  let xs := name.data.toList ++ (data.data.toList ++ tail)
  simp only [record, store, push16, push32, ByteArray.toList_data_append, ByteArray.data_push,
    Array.toList_push, List.append_assoc]
  change some (xs.take n, (xs.drop n).take s, (xs.drop n).drop s) = _
  unfold xs
  rw [List.take_left' hn', List.drop_left' hn', List.take_left' hd', List.drop_left' hd']

/-- The central directory and end record contribute only a suffix of the file. -/
private theorem suffix (out directory : ByteArray) (n : UInt16) :
    let b := push16 (push16 (push16 (push16 (push32 (out ++ directory) 0x06054b50) 0) 0) n) n
    let b := push16 (push32 (push32 b directory.size.toUInt32) out.size.toUInt32) 0
    ∃ tail, b.data.toList = out.data.toList ++ tail := by
  simp only [push16, push32, ByteArray.toList_data_append, ByteArray.data_push,
    Array.toList_push, List.append_assoc]
  exact ⟨_, rfl⟩

/-- The writer's length guard bounds each payload. The three fixed UTF-8 names fit
the shorter name fields independently of this guard. -/
private theorem zip_layout (types links model b : ByteArray)
    (h : zip #[("[Content_Types].xml", types), ("_rels/.rels", links),
        ("3D/3dmodel.model", model)] = .ok b) :
    modelBytes b = some model := by
  let xs := #[("[Content_Types].xml", types), ("_rels/.rels", links),
    ("3D/3dmodel.model", model)]
  have list : xs.toList = [("[Content_Types].xml", types), ("_rels/.rels", links),
      ("3D/3dmodel.model", model)] := rfl
  change zip xs = .ok b at h
  unfold zip at h
  dsimp only at h
  split at h
  · contradiction
  rename_i bound
  simp only [Bool.or_eq_true, decide_eq_true_eq, ← Array.foldl_toList, list, List.foldl_cons,
    List.foldl_nil, maxArchive] at bound
  have ht : types.size < 2 ^ 32 := by omega
  have hl : links.size < 2 ^ 32 := by omega
  have hm : model.size < 2 ^ 32 := by omega
  let t := "[Content_Types].xml".toUTF8
  let l := "_rels/.rels".toUTF8
  let m := "3D/3dmodel.model".toUTF8
  let start := store (store (store ByteArray.empty t types) l links) m model
  have parts : ∃ tail, b.data.toList = start.data.toList ++ tail := by
    simp only [← Array.forIn_toList, list, List.forIn_cons, List.forIn_nil, pure_bind] at h
    have hb := Except.ok.inj h
    rw [← hb]
    exact suffix start _ _
  obtain ⟨tail, parts⟩ := parts
  simp only [start, store_append, ByteArray.data_empty, List.nil_append, List.append_assoc] at parts
  unfold modelBytes
  rw [parts, read_record t types _ (by decide) ht]
  simp only [Option.bind_eq_bind, Option.bind_some, read_record l links _ (by decide) hl,
    read_record m model _ (by decide) hm]
  rw [ite_eq_left (show m.data.toList = "3D/3dmodel.model".toUTF8.data.toList from rfl)]
  exact congrArg some (ByteArray.ext (by simp))

/-- Reading the third local entry of every successful export recovers all its model bytes. -/
theorem zipLaw (title note : String) (l : Array Named) (b : ByteArray)
    (h : threeMf title note l = .ok b) :
    modelBytes b = some (modelPart title note l) := by
  unfold threeMf at h
  exact zip_layout _ _ _ _ h

set_option maxRecDepth 8192 in
/-- Two distinct names can occur in a successful archive. This witnesses the writer
and reader interface alone, independently of mesh validation. -/
theorem archive_example :
    ∃ b, threeMf "a" "b" #[{ name := "A", shell := {} }, { name := "B", shell := {} }] =
      .ok b := by
  unfold threeMf zip
  dsimp only
  split
  · rename_i h
    refine False.elim ?_
    revert h
    simp only [modelPart, xmlText, String.foldl_eq_foldl_toList,
      Std.Legacy.Range.forIn_eq_forIn_range', Nat.toString_eq_ofList_toDigits]
    decide
  · exact ⟨_, rfl⟩

end IdeilProofs.ExportDecode
