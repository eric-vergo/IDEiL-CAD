/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Codex (OpenAI)
-/
import IdeilProofs.ExportDecodeZip

/-!
# The objects of 3MF and the facets of binary STL

The 3MF reader takes object names in document order, including repetitions. It accepts the
attribute order of the exporter. Its result concerns object declarations only. The build list,
geometry and material references are separate questions.

Binary STL records a face count and oriented facets. The reader checks the two zero attribute
bytes per facet and requires the payload to end at the announced count. It keeps all twelve
32-bit words of each facet so floating-point comparisons do not lose bit patterns.
-/

namespace IdeilProofs.ExportDecode

open CadView.Cad.Print

/-- Expand the four entities the exporter uses in an XML attribute. -/
def entities : List Char → List Char
  | '&' :: 'a' :: 'm' :: 'p' :: ';' :: cs => '&' :: entities cs
  | '&' :: 'l' :: 't' :: ';' :: cs => '<' :: entities cs
  | '&' :: 'g' :: 't' :: ';' :: cs => '>' :: entities cs
  | '&' :: 'q' :: 'u' :: 'o' :: 't' :: ';' :: cs => '"' :: entities cs
  | c :: cs => c :: entities cs
  | [] => []

/-- Read the third quoted value of an object tag after its opening angle bracket. -/
def objectName (tag : List Char) : Option String := do
  unless "object ".toList.isPrefixOf tag do none
  let name ← (tag.splitOn '"')[5]?
  return String.ofList (entities name)

/-- Inspect each opening angle bracket. Only object tags contribute names. -/
def objects : List Char → List String
  | [] => []
  | c :: cs =>
    if c = '<' then (objectName cs).toList ++ objects cs else objects cs

/-- Object names from the UTF-8 text of the model entry in a 3MF archive. -/
def readThreeMf (b : ByteArray) : Option (List String) := do
  let model ← String.fromUTF8? (← modelBytes b)
  return objects model.toList

/-- The name after replacing characters excluded by the writer. -/
def normalized (name : String) : String :=
  String.ofList (name.toList.map fun c =>
    if c.toNat < 32 ∨ c.toNat = 0xfffe ∨ c.toNat = 0xffff then '?' else c)

/-- Reading the archive gives exactly one object name per named shell in source order. -/
def ThreeMfLaw : Prop :=
  ∀ (title note : String) (l : Array Named) (b : ByteArray),
    threeMf title note l = .ok b →
      readThreeMf b = some (l.toList.map fun x => normalized x.name)

/-- Read a fixed number of little-endian words and leave the remaining bytes. -/
def words? : Nat → List UInt8 → Option (List Nat × List UInt8)
  | 0, bs => some ([], bs)
  | n + 1, a :: b :: c :: d :: bs => do
    let (ws, rest) ← words? n bs
    return (little a b c d :: ws, rest)
  | _, _ => none

/-- Read exactly the announced number of ordinary 50-byte STL facets. -/
def faces? : Nat → List UInt8 → Option (List (List Nat))
  | 0, [] => some []
  | 0, _ => none
  | n + 1, bs => do
    let (ws, 0 :: 0 :: rest) ← words? 12 bs | none
    return ws :: (← faces? n rest)

/-- Decode a binary STL file from the count field after the 80-byte header. -/
def readStl (b : ByteArray) : Option (List (List Nat)) := do
  let a :: b :: c :: d :: bs := b.data.toList.drop 80 | none
  faces? (little a b c d) bs

/-- The bit patterns of the three 32-bit coordinates of a point or vector. -/
def coords (p : LeanKernel.F3) : List UInt32 :=
  [p.x.toFloat32.toBits, p.y.toFloat32.toBits, p.z.toFloat32.toBits]

/-- The normal followed by all three corners in their given order. -/
def face (s : Shell) (t : Nat × Nat × Nat) : List UInt32 :=
  let (p, q, r) := s.corners t
  coords (CadView.Cad.Mesh.unit (doubled p q r)) ++ coords p ++ coords q ++ coords r

/-- All oriented facets in shell and triangle order. -/
def facets (l : Array Shell) : List (List UInt32) :=
  l.toList.flatMap fun s => s.tris.toList.map (face s)

/-- Whenever the count fits the field, every normal and oriented facet is read back in order. -/
def StlLaw : Prop :=
  ∀ (l : Array Shell), (facets l).length < 2 ^ 32 →
    readStl (stl l) = some ((facets l).map fun f => f.map UInt32.toNat)

/-- Changing every body name leaves all STL bytes unchanged. -/
def StlNameLoss : Prop :=
  ∀ (l : Array Named) (f : String → String),
    stl ((l.map fun x => { x with name := f x.name }).map Named.shell) =
      stl (l.map Named.shell)

end IdeilProofs.ExportDecode
