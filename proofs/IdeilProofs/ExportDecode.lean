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

/-! ## Binary STL -/

/-- No STL reader can recover names discarded by projection onto the shells. -/
theorem stlNameLoss : StlNameLoss := by
  intro l f
  simp [Array.map_map, Function.comp_def]

/-- Bytes of one word in the order used by binary STL. -/
private def octets (n : UInt32) : List UInt8 :=
  [n.toUInt8, (n >>> 8).toUInt8, (n >>> 16).toUInt8, (n >>> 24).toUInt8]

/-- Reading a run of words leaves the suffix intact. -/
private theorem read_words (ws : List UInt32) (bs : List UInt8) :
    words? ws.length (ws.flatMap octets ++ bs) = some (ws.map UInt32.toNat, bs) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.length_cons, List.flatMap_cons, octets,
      List.cons_append, List.nil_append]
    rw [words?, ih, little_bytes]
    rfl

/-- Record framing, including the attribute count. -/
private def facetBytes (ws : List UInt32) : List UInt8 := ws.flatMap octets ++ [0, 0]

/-- Reading any sequence of complete facet records recovers all twelve fields of each. -/
private theorem read_records (fs : List (List UInt32)) (h : ∀ f ∈ fs, f.length = 12) :
    faces? fs.length (fs.flatMap facetBytes) = some (fs.map fun f => f.map UInt32.toNat) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have hw := read_words f (0 :: 0 :: fs.flatMap facetBytes)
    rw [h f (by simp)] at hw
    rw [List.length_cons, List.flatMap_cons, facetBytes, List.append_assoc]
    change faces? (fs.length + 1) (f.flatMap octets ++ 0 :: 0 :: fs.flatMap facetBytes) = _
    rw [faces?, hw]
    change (faces? fs.length (fs.flatMap facetBytes) >>= fun xs =>
      some (f.map UInt32.toNat :: xs)) = _
    rw [ih (fun g hg => h g (by simp [hg]))]
    rfl

/-- The content of a word write, independent of earlier bytes. -/
private theorem push_word (b : ByteArray) (n : UInt32) :
    (push32 b n).data.toList = b.data.toList ++ octets n := by
  simp [push32, ByteArray.push, octets, List.append_assoc]

/-- The fields of one face, in a buffer. -/
private def put (b : ByteArray) (s : Shell) (t : Nat × Nat × Nat) : ByteArray :=
  let (p, q, r) := s.corners t
  let vector (b : ByteArray) (v : LeanKernel.F3) :=
    push32 (push32 (push32 b v.x.toFloat32.toBits) v.y.toFloat32.toBits) v.z.toFloat32.toBits
  push16 (vector (vector (vector (vector b (CadView.Cad.Mesh.unit (doubled p q r))) p) q) r) 0

/-- The writer adds the normal and ordered vertices and the two attribute bytes. -/
private theorem put_record (b : ByteArray) (s : Shell) (t : Nat × Nat × Nat) :
    (put b s t).data.toList = b.data.toList ++ facetBytes (face s t) := by
  have byte (b : ByteArray) (n : UInt8) :
      (b.push n).data.toList = b.data.toList ++ [n] := Array.toList_push
  simp only [put, face, coords, push16, byte, push_word, List.append_assoc, facetBytes,
    List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rfl

/-- Folding a writer accumulates the bytes of each input in order. -/
private theorem fold_bytes {α : Type} (xs : List α) (b : ByteArray)
    (step : ByteArray → α → ByteArray) (data : α → List UInt8)
    (h : ∀ b x, (step b x).data.toList = b.data.toList ++ data x) :
    (xs.foldl step b).data.toList = b.data.toList ++ xs.flatMap data := by
  induction xs generalizing b with
  | nil => simp
  | cons x xs ih => simp [ih, h, List.append_assoc]

/-- The fixed padded header of the binary writer. -/
private def header : ByteArray := Id.run do
  let mut b := ByteArray.empty ++ "Binary STL, millimetres, written by IDEiL-CAD".toUTF8
  for _ in [b.size:stlHeader] do b := b.push 32
  return b

/-- The count and facet records in the actual output follow the padded header. -/
private theorem stl_payload (l : Array Shell) :
    (stl l).data.toList = header.data.toList ++
      octets (facets l).length.toUInt32 ++ (facets l).flatMap facetBytes := by
  let n := l.foldl (fun n s => n + s.tris.size) 0
  let step := fun b (s : Shell) => s.tris.foldl (fun b t => put b s t) b
  have hcount : n = (facets l).length := by
    suffices ∀ (xs : List Shell) (k : Nat), xs.foldl (fun n s => n + s.tris.size) k =
        k + (xs.flatMap fun s => s.tris.toList.map (face s)).length by
      simpa [n, facets] using this l.toList 0
    intro xs k
    induction xs generalizing k with
    | nil => simp
    | cons x xs ih => simp [ih, Nat.add_assoc]
  have hstep (b : ByteArray) (s : Shell) :
      (step b s).data.toList =
        b.data.toList ++ (s.tris.toList.map (face s)).flatMap facetBytes := by
    rw [List.flatMap_map]
    unfold step
    rw [← Array.foldl_toList]
    exact fold_bytes s.tris.toList b (fun b t => put b s t) (facetBytes ∘ face s)
      (fun b t => put_record b s t)
  have h := fold_bytes l.toList (push32 header n.toUInt32) step
    (fun s => (s.tris.toList.map (face s)).flatMap facetBytes) hstep
  rw [Array.foldl_toList, push_word, hcount] at h
  rw [facets, List.flatMap_assoc]
  have hstl : stl l = l.foldl step (push32 header n.toUInt32) := by
    simp only [stl, Array.forIn_pure_yield_eq_foldl, pure_bind, bind_pure]
    rfl
  rw [hstl, hcount]
  exact h

/-- The announced facet count and all normal and vertex words round-trip in order. -/
theorem stlLaw : StlLaw := by
  intro l h
  have hh : header.data.toList.length = 80 := by
    have pad (xs : List Nat) (b : ByteArray) :
        (xs.foldl (fun b _ => b.push 32) b).size = b.size + xs.length := by
      induction xs generalizing b with
      | nil => simp
      | cons x xs ih => simp [ih]; omega
    change header.size = _
    simp only [header, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
      bind_pure, Id.run_pure, pad, List.length_range']
    rfl
  have hn : ((facets l).length.toUInt32).toNat = (facets l).length :=
    Nat.mod_eq_of_lt h
  have hw : ∀ f ∈ facets l, f.length = 12 := by
    intro f hf
    obtain ⟨s, _, hs⟩ := List.mem_flatMap.mp hf
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hs
    rfl
  unfold readStl
  rw [stl_payload, List.append_assoc, ← hh, List.drop_left]
  simp only [octets, List.cons_append, List.nil_append, little_bytes, hn]
  exact read_records (facets l) hw

/-- With the same point table for both shells, joining the triangle arrays into one shell
preserves every byte. Even the number of shells cannot in general be recovered. -/
theorem stl_boundary_loss (points : Array LeanKernel.F3) (u v : Array (Nat × Nat × Nat)) :
    stl #[⟨points, u⟩, ⟨points, v⟩] = stl #[⟨points, u ++ v⟩] := by
  have h : facets #[⟨points, u⟩, ⟨points, v⟩] = facets #[⟨points, u ++ v⟩] := by
    let key := face ⟨points, #[]⟩
    change u.toList.map key ++ (v.toList.map key ++ []) = (u ++ v).toList.map key ++ []
    rw [Array.toList_append, List.map_append, List.append_nil, List.append_nil]
  rw [ByteArray.ext_iff, ← Array.toList_inj, stl_payload, stl_payload, h]

/-- A tetrahedron witnesses the nonempty readback law, independent of its coordinates. -/
theorem stl_example (a b c d : LeanKernel.F3) :
    let s : Shell := ⟨#[a, b, c, d], #[(0, 2, 1), (0, 1, 3), (0, 3, 2), (1, 2, 3)]⟩
    readStl (stl #[s]) = some (s.tris.toList.map fun t => (face s t).map UInt32.toNat) := by
  intro s
  exact stlLaw #[s] (show 4 < 2 ^ 32 by decide)

end IdeilProofs.ExportDecode
