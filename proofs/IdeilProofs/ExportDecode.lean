/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Codex (OpenAI), GPT-6.3 Astra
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

## Main statements

* `IdeilProofs.ExportDecode.declared` recovers numbered declarations from the archive.
* `IdeilProofs.ExportDecode.threeMfLaw` recovers the normalized names in order.
* `IdeilProofs.ExportDecode.threeMf_names` recovers the original names when their characters
  survive the writer's substitutions.
* `IdeilProofs.ExportDecode.stlLaw` recovers every facet when the count fits in 32 bits.
* `IdeilProofs.ExportDecode.stlNameLoss` and `IdeilProofs.ExportDecode.stl_boundary_loss`
  show why one binary STL file cannot determine the names or number of bodies.
* `IdeilProofs.ExportDecode.read_example` and `IdeilProofs.ExportDecode.stl_example` witness
  a successful two-object archive and a four-facet file.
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

/-- Read the declared identifier and name in the exporter's attribute order. -/
def declaration (tag : List Char) : Option (String × String) := do
  unless "object id=\"".toList.isPrefixOf tag do none
  let fields := tag.splitOn '"'
  let id ← fields[1]?
  let name ← fields[5]?
  return (String.ofList id, String.ofList (entities name))

/-- Object declarations encountered in the UTF-8 model. -/
def declarations : List Char → List (String × String)
  | [] => []
  | c :: cs =>
    if c = '<' then (declaration cs).toList ++ declarations cs else declarations cs

/-- Read identifier and normalized name pairs from an exported archive. -/
def readDeclarations (b : ByteArray) : Option (List (String × String)) := do
  let model ← String.fromUTF8? (← modelBytes b)
  return declarations model.toList

/-- Consecutive one-based identifiers, each paired with the name of that body. -/
def numbered (l : Array Named) : List (String × String) :=
  (List.range' 0 l.size).map fun i => (toString (i + 1), normalized l[i]!.name)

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
theorem stlNameLoss (l : Array Named) (f : String → String) :
    stl ((l.map fun x => { x with name := f x.name }).map Named.shell) =
      stl (l.map Named.shell) := by
  simp [Array.map_map, Function.comp_def]

/-- Bytes of one word in the order used by binary STL. -/
private def octets (n : UInt32) : List UInt8 :=
  [n.toUInt8, (n >>> 8).toUInt8, (n >>> 16).toUInt8, (n >>> 24).toUInt8]

/-- The four-byte identity in the form used by the binary reader. -/
private theorem little_octets (n : UInt32) :
    little n.toUInt8 (n >>> 8).toUInt8 (n >>> 16).toUInt8 (n >>> 24).toUInt8 = n.toNat :=
  little_bytes n

/-- Reading a run of words leaves the suffix intact. -/
private theorem read_words (ws : List UInt32) (bs : List UInt8) :
    words? ws.length (ws.flatMap octets ++ bs) = some (ws.map UInt32.toNat, bs) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.length_cons, List.flatMap_cons, octets,
      List.cons_append, List.nil_append]
    rw [words?, ih, little_octets]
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
theorem stlLaw (l : Array Shell) (h : (facets l).length < 2 ^ 32) :
    readStl (stl l) = some ((facets l).map fun f => f.map UInt32.toNat) := by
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
  simp only [octets, List.cons_append, List.nil_append, little_octets, hn]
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

/-! ## XML object names -/

/-- The character substitutions of the model format, before XML escaping. -/
private def visible (c : Char) : Char :=
  if c.toNat < 32 ∨ c.toNat = 0xfffe ∨ c.toNat = 0xffff then '?' else c

/-- The XML spelling of one character in the model. -/
private def spelling (c : Char) : List Char :=
  if c = '&' then ['&', 'a', 'm', 'p', ';']
  else if c = '<' then ['&', 'l', 't', ';']
  else if c = '>' then ['&', 'g', 't', ';']
  else if c = '"' then ['&', 'q', 'u', 'o', 't', ';']
  else [visible c]

/-- The actual XML writer concatenates these spellings. -/
private theorem xml_spelling (s : String) :
    (xmlText s).toList = s.toList.flatMap spelling := by
  unfold xmlText
  rw [String.foldl_eq_foldl_toList]
  let step := fun (out : String) (c : Char) =>
    if c == '&' then out ++ "&amp;" else if c == '<' then out ++ "&lt;"
    else if c == '>' then out ++ "&gt;" else if c == '"' then out ++ "&quot;"
    else if c.toNat < 32 || c.toNat == 0xFFFE || c.toNat == 0xFFFF then out.push '?'
    else out.push c
  have hstep (out : String) (c : Char) :
      (step out c).toList = out.toList ++ spelling c := by
    simp only [step, spelling, visible, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq, or_assoc]
    repeat' split
    all_goals simp only [String.toList_append, String.toList_push] <;> rfl
  have hall (xs : List Char) (init : String) :
      (xs.foldl step init).toList = init.toList ++ xs.flatMap spelling := by
    induction xs generalizing init with
    | nil => simp
    | cons x xs ih => simp [ih, hstep, List.append_assoc]
  exact hall s.toList ""

/-- Neither a quotation mark nor a tag opener can escape from an attribute. -/
private theorem xml_safe (s : String) :
    '<' ∉ (xmlText s).toList ∧ '"' ∉ (xmlText s).toList := by
  rw [xml_spelling]
  constructor
  all_goals
    intro h
    obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp h
    simp only [spelling, visible] at hc
    repeat' split at hc
    all_goals simp_all <;> subst c <;> contradiction

/-- Entity decoding of a non-entity character consumes exactly that character. -/
private theorem entities_plain (c : Char) (hc : c ≠ '&') (xs : List Char) :
    entities (c :: xs) = c :: entities xs := by
  rw [entities]
  all_goals intro cs h; exact False.elim (hc h)

/-- The decoder inverts the XML escapes, including a literal ampersand before an entity name. -/
private theorem xml_entities (s : String) :
    String.ofList (entities (xmlText s).toList) = normalized s := by
  rw [xml_spelling]
  unfold normalized
  change String.ofList (entities (s.toList.flatMap spelling)) =
    String.ofList (s.toList.map visible)
  congr 1
  generalize s.toList = xs
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatMap_cons, List.map_cons]
    by_cases ha : c = '&'
    · subst c
      change '&' :: entities (cs.flatMap spelling) = '&' :: cs.map visible
      rw [ih]
    by_cases hl : c = '<'
    · subst c
      change '<' :: entities (cs.flatMap spelling) = '<' :: cs.map visible
      rw [ih]
    by_cases hg : c = '>'
    · subst c
      change '>' :: entities (cs.flatMap spelling) = '>' :: cs.map visible
      rw [ih]
    by_cases hq : c = '"'
    · subst c
      change '"' :: entities (cs.flatMap spelling) = '"' :: cs.map visible
      rw [ih]
    have hv : visible c ≠ '&' := by
      unfold visible
      split <;> first | exact ha | decide
    simp only [spelling, ite_eq_right ha, ite_eq_right hl, ite_eq_right hg, ite_eq_right hq,
      List.cons_append, List.nil_append, entities_plain _ hv, ih]

/-- Digits cannot open a tag or end an attribute. -/
private theorem digit_safe (n : Nat) :
    '<' ∉ (toString n).toList ∧ '"' ∉ (toString n).toList := by
  rw [Nat.toString_eq_repr, Nat.toList_repr]
  constructor <;> intro h
  all_goals
    have h' := Nat.isDigit_of_mem_toDigits (by decide) (by decide) h
    contradiction

/-- Reading the name field of an object ignores both trailing attributes and following tags. -/
private theorem read_tag (n : Nat) (name : String) (cs : List Char) :
    let fields := ("object id=\"".toList ++ (toString n).toList ++
      "\" type=\"model\" name=\"".toList ++ (xmlText name).toList ++ '"' :: cs)
    objectName fields = some (normalized name) ∧
      declaration fields = some (toString n, normalized name) := by
  intro fields
  let first := "object id=".toList
  let second := " type=".toList
  let third := "model".toList
  let fourth := " name=".toList
  have h₁ : '"' ∉ first := by decide
  have h₂ : '"' ∉ second := by decide
  have h₃ : '"' ∉ third := by decide
  have h₄ : '"' ∉ fourth := by decide
  let tags := first ++ '"' :: ((toString n).toList ++ '"' :: (second ++
    '"' :: (third ++ '"' :: (fourth ++ '"' :: ((xmlText name).toList ++ '"' :: cs)))))
  have start : "object ".toList.isPrefixOf tags = true := by rfl
  have full : "object id=\"".toList.isPrefixOf tags = true := by rfl
  unfold fields
  simp only [List.append_assoc]
  change objectName tags = _ ∧ declaration tags = _
  unfold objectName declaration
  rw [start, full]
  unfold tags
  rw [List.splitOn_append_cons_self_of_not_mem h₁,
    List.splitOn_append_cons_self_of_not_mem (digit_safe n).2,
    List.splitOn_append_cons_self_of_not_mem h₂,
    List.splitOn_append_cons_self_of_not_mem h₃,
    List.splitOn_append_cons_self_of_not_mem h₄,
    List.splitOn_append_cons_self_of_not_mem (xml_safe name).2]
  change some (String.ofList (entities (xmlText name).toList)) = _ ∧
    some (String.ofList (toString n).toList, String.ofList (entities (xmlText name).toList)) = _
  rw [xml_entities, String.ofList_toList]
  exact ⟨rfl, rfl⟩

/-! ## Numeric fields -/

/-- Zero padding contains no tag opener. -/
private theorem padding_safe (n : Nat) : '<' ∉ ("".pushn '0' n).toList := by
  unfold String.pushn
  induction n with
  | zero => decide
  | succ n ih =>
    change '<' ∉ ((n.repeat (fun s : String => s.push '0') "").push '0').toList
    simp [ih]

/-- A decimal assembled from a sign and a padded integer cannot start a tag. -/
private theorem number_safe (x : Float) (p : Nat) (n : UInt64) :
    let a := toString n
    let ds := "".pushn '0' (p + 1 - a.length) ++ a
    let whole := (ds.dropEnd p).toString
    let tail := ((ds.takeEnd p).dropEndWhile (· == '0')).toString
    let sign := if x < 0 then "-" else ""
    '<' ∉ (if tail.isEmpty then sign ++ whole else s!"{sign}{whole}.{tail}").toList := by
  intro a ds whole tail sign
  have ha : '<' ∉ a.toList := (digit_safe n.toNat).1
  have hd : '<' ∉ ds.toList := by
    unfold ds
    rw [String.toList_append]
    exact fun h => (List.mem_append.mp h).elim (padding_safe _) ha
  have hw : '<' ∉ whole.toList := by
    change '<' ∉ (ds.dropEnd p).copy.toList
    rw [String.toList_copy_dropEnd]
    exact fun h => hd (List.mem_of_mem_take h)
  have ht : '<' ∉ tail.toList := by
    change '<' ∉ ((ds.takeEnd p).dropEndWhile (· == '0')).copy.toList
    intro h
    have hh : '<' ∈ (ds.takeEnd p).copy.toList := by
      rw [← String.Slice.dropEndWhile_append_takeEndWhile (pat := fun c : Char => c == '0'),
        String.toList_append]
      exact List.mem_append_left _ h
    rw [String.toList_copy_takeEnd] at hh
    exact hd (List.mem_of_mem_drop hh)
  have hs : '<' ∉ sign.toList := by
    unfold sign
    split <;> decide
  split
  · simp [hw, hs]
  · change '<' ∉ (sign ++ whole ++ "." ++ tail).toList
    simp [hs, hw, ht]

/-- The coordinate formatter cannot create an XML element for any loop result. -/
private theorem decimal_safe (x : Float) : '<' ∉ (decimalText x).toList := by
  have nonzero (a : Id (Nat × Float)) :
      '<' ∉ (Id.run do
        let z ← a
        let n := (x.abs * z.2).round.toUInt64
        let ds := "".pushn '0' (z.1 + 1 - (toString n).length) ++ toString n
        let whole := (ds.dropEnd z.1).toString
        let tail := ((ds.takeEnd z.1).dropEndWhile (· == '0')).toString
        let sign := if x < 0 then "-" else ""
        return if tail.isEmpty then sign ++ whole else s!"{sign}{whole}.{tail}").toList :=
    number_safe x a.1 (x.abs * a.2).round.toUInt64
  unfold decimalText
  by_cases h : (x.abs == 0) = true
  · simp only [ite_eq_left h]
    decide
  · simp only [ite_eq_right h]
    exact nonzero _

/-- Upper-case hexadecimal digits are not tag openers. -/
private theorem upper_safe (n : Nat) : '<' ≠ n.digitChar.toUpper := by
  by_cases h : n < 16
  · have all : ∀ m : Fin 16, '<' ≠ m.val.digitChar.toUpper := by decide
    exact all ⟨n, h⟩
  · rw [Nat.digitChar_eq_star.mpr (by omega)]
    decide

/-- The digit conversion never inserts a tag opener. -/
private theorem hex_safe (n k : Nat) (xs : List Char) (h : '<' ∉ xs.map Char.toUpper) :
    '<' ∉ (Nat.toDigitsCore 16 k n xs).map Char.toUpper := by
  induction k generalizing n xs with
  | zero => exact h
  | succ k ih =>
    rw [Nat.toDigitsCore]
    split
    · simp [upper_safe, h]
    · apply ih
      simp [upper_safe, h]

/-- A color value in a material declaration cannot introduce another element. -/
private theorem color_safe (c : UInt32) :
    let ds := (Nat.toDigits 16 (c.toNat % 2 ^ 24)).map Char.toUpper
    '<' ∉ (String.ofList (List.replicate (6 - ds.length) '0' ++ ds)).toList := by
  intro ds
  have h : '<' ∉ ds := hex_safe _ _ [] (by simp)
  simp [h]

/-! ## Segments of the model -/

/-- A segment of model text contributes these declarations, regardless of subsequent text. -/
private def Names (text : String) (ns : List (String × String)) : Prop :=
  ∀ tail, objects (text.toList ++ tail) = ns.map Prod.snd ++ objects tail ∧
    declarations (text.toList ++ tail) = ns ++ declarations tail

/-- A segment without an opening bracket adds no objects. -/
private theorem plain {s : String} (h : '<' ∉ s.toList) : Names s [] := by
  intro tail
  generalize s.toList = xs at *
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    have hx : x ≠ '<' := fun he => h (he ▸ List.mem_cons_self)
    rw [List.cons_append, objects, declarations, ite_eq_right hx, ite_eq_right hx]
    exact ih (fun ha => h (List.mem_cons_of_mem _ ha))

/-- A concatenation reads in sequence. -/
private theorem names_append {s t : String} {ns ms : List (String × String)} (hs : Names s ns)
    (ht : Names t ms) : Names (s ++ t) (ns ++ ms) := by
  intro tail
  rw [String.toList_append, List.append_assoc, (hs _).1, (ht _).1, (hs _).2, (ht _).2,
    List.map_append, List.append_assoc, List.append_assoc]
  exact ⟨rfl, rfl⟩

/-- Concatenating two inert segments still gives an inert segment. -/
private theorem plain_append {s t : String} (hs : Names s []) (ht : Names t []) :
    Names (s ++ t) [] := names_append hs ht

/-- A field between two constant fragments. -/
private theorem plain3 {s t u : String} (hs : Names s []) (ht : Names t []) (hu : Names u []) :
    Names (s ++ t ++ u) [] := plain_append (plain_append hs ht) hu

/-- A pair of fields separated by constant fragments. -/
private theorem plain5 {a b c d e : String} (ha : Names a []) (hb : Names b [])
    (hc : Names c []) (hd : Names d []) (he : Names e []) :
    Names (a ++ b ++ c ++ d ++ e) [] := plain3 (plain3 ha hb hc) hd he

/-- A triple of fields separated by constant fragments. -/
private theorem plain7 {a b c d e f g : String} (ha : Names a []) (hb : Names b [])
    (hc : Names c []) (hd : Names d []) (he : Names e []) (hf : Names f []) (hg : Names g []) :
    Names (a ++ b ++ c ++ d ++ e ++ f ++ g) [] := plain3 (plain5 ha hb hc hd he) hf hg

set_option maxHeartbeats 500000 in
/-- The opening tag contributes its identifier and the normalized name. -/
private theorem tag_names (n : Nat) (name suffix : String) (h : Names suffix []) :
    Names (s!"<object id=\"{n}\" type=\"model\" name=\"{xmlText name}\"{suffix}>")
      [(toString n, normalized name)] := by
  have non : Names ("object id=\"" ++ toString n ++ "\" type=\"model\" name=\"" ++
      xmlText name ++ "\"" ++ suffix ++ ">") [] :=
    by
      refine plain7 ?_ (plain (digit_safe n).1) ?_ (plain (xml_safe name).1) ?_ h ?_
      all_goals intro; exact ⟨rfl, rfl⟩
  let body := "object id=\"" ++ toString n ++ "\" type=\"model\" name=\"" ++
    xmlText name ++ "\"" ++ suffix ++ ">"
  intro cs
  have eq : ("<object id=\"" ++ toString n ++ "\" type=\"model\" name=\"" ++
      xmlText name ++ "\"" ++ suffix ++ ">").toList = '<' :: body.toList := by
    unfold body
    simp only [String.toList_append, List.append_assoc]
    rfl
  have tag : objectName (body.toList ++ cs) = some (normalized name) ∧
      declaration (body.toList ++ cs) = some (toString n, normalized name) := by
    unfold body
    simp only [String.toList_append, List.append_assoc]
    have htag := read_tag n name (suffix.toList ++ ">".toList ++ cs)
    simp only [List.append_assoc] at htag
    exact htag
  have full : (s!"<object id=\"{n}\" type=\"model\" name=\"{xmlText name}\"{suffix}>").toList =
      '<' :: body.toList := eq
  rw [full, List.cons_append, objects, declarations, tag.1, tag.2]
  exact ⟨congrArg (normalized name :: ·) (non cs).1,
    congrArg ((toString n, normalized name) :: ·) (non cs).2⟩

/-- An append to a byte buffer and its complete object-name contribution. -/
private def Segment (b : ByteArray) (ns : List (String × String)) (out : ByteArray) : Prop :=
  ∃ text : String, out = b ++ text.toUTF8 ∧ Names text ns

/-- The empty append contributes no objects. -/
private theorem unchanged (b : ByteArray) : Segment b [] b :=
  ⟨"", by simp, by intro; exact ⟨rfl, rfl⟩⟩

/-- Subsequent appends concatenate the object lists. -/
private theorem chain {b c d : ByteArray} {ns ms : List (String × String)} (h₁ : Segment b ns c)
    (h₂ : Segment c ms d) : Segment b (ns ++ ms) d := by
  obtain ⟨x, rfl, hx⟩ := h₁
  obtain ⟨y, rfl, hy⟩ := h₂
  exact ⟨x ++ y, by simp [ByteArray.append_assoc], names_append hx hy⟩

/-- A line feed is a single byte and is ignored by the tag scanner. -/
private theorem write_line {s : String} {ns : List (String × String)} (b : ByteArray)
    (h : Names s ns) :
    Segment b ns ((b ++ s.toUTF8).push 10) := by
  have eq (t : ByteArray) : t.push 10 = t ++ "\n".toUTF8 := by
    rw [ByteArray.ext_iff, ← Array.toList_inj, ByteArray.toList_data_append]
    exact Array.toList_push
  refine ⟨s ++ "\n", ?_, ?_⟩
  · rw [eq, ByteArray.append_assoc]
    rfl
  · have hn : Names "\n" [] := by intro; exact ⟨rfl, rfl⟩
    simpa using names_append h hn

/-- Adding a line with no new objects preserves the accumulated names. -/
private theorem add_line {b c : ByteArray} {ns : List (String × String)} {s : String}
    (h : Names s []) (h₁ : Segment b ns c) : Segment b ns ((c ++ s.toUTF8).push 10) := by
  simpa using chain h₁ (write_line c h)

/-- Mapping the body indices in the writer's loop visits exactly the input names. -/
private theorem index_names (l : Array Named) :
    (List.range' 0 l.size).map (fun i => normalized l[i]!.name) =
      l.toList.map (fun x => normalized x.name) := by
  apply List.ext_getElem (by simp)
  intro i hi _
  have h : i < l.size := by simpa using hi
  simp [getElem!_pos l i h]

/-! ## Reading the complete model -/

/-- A loop that always continues and emits no object declaration. -/
private theorem empty_loop {α : Type} {xs : List α} {b c : ByteArray}
    {ns : List (String × String)} {f : α → ByteArray → Id (ForInStep ByteArray)}
    (h : ∀ x b, ∃ d, f x b = .yield d ∧ Segment b [] d)
    (h₁ : Segment b ns c) : Segment b ns (forIn xs c f) := by
  induction xs generalizing c with
  | nil => exact h₁
  | cons x xs ih =>
    obtain ⟨d, hd, hs⟩ := h x c
    rw [List.forIn_cons, hd]
    exact ih (c := d) (by simpa using chain h₁ hs)

/-- A loop over vertices, triangles or colors cannot add objects when each line is inert. -/
private theorem empty_array {α : Type} {xs : Array α} {b c : ByteArray}
    {ns : List (String × String)} {f : α → ByteArray → Id (ForInStep ByteArray)}
    (h : ∀ x b, ∃ d, f x b = .yield d ∧ Segment b [] d)
    (h₁ : Segment b ns c) : Segment b ns (forIn xs c f) := by
  rw [← Array.forIn_toList]
  exact empty_loop h h₁

/-- The object loop carries both bytes and a material counter through all body indices. -/
private theorem body_loop {l : Array Named} {b c : ByteArray}
    {f : Nat → ByteArray × Nat → Id (ForInStep (ByteArray × Nat))}
    (h : ∀ i p, ∃ q, f i p = .yield q ∧
      Segment p.1 [(toString (i + 1), normalized l[i]!.name)] q.1)
    (h₁ : Segment b [] c) :
    Segment b (numbered l)
      (forIn (List.range' 0 l.size) (c, 0) f).1 := by
  have aux (xs : List Nat) (p : ByteArray × Nat) :
      Segment p.1 (xs.map fun i => (toString (i + 1), normalized l[i]!.name))
        (forIn xs p f).1 := by
    induction xs generalizing p with
    | nil => exact unchanged _
    | cons i xs ih =>
      obtain ⟨q, heq, hs⟩ := h i p
      rw [List.forIn_cons, heq]
      exact chain hs (ih q)
  exact chain h₁ (aux _ (c, 0))

/-- The value of a pure loop can be substituted into the next writer. -/
private theorem run_bind {α β : Type} (a : Id α) (f : α → Id β) :
    (a >>= f) = f a := rfl

/-- The characters in a natural number introduce no tags. -/
private theorem decimal_name (n : Nat) : Names (toString n) [] := plain (digit_safe n).1

set_option maxRecDepth 4096 in
/-- The XML bytes written in all passes through the actual model writer. -/
private theorem model_segment (title note : String) (l : Array Named) :
    Segment ByteArray.empty (numbered l) (modelPart title note l) := by
  simp only [modelPart, Id.run, run_bind, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  split
  all_goals
    apply add_line
    · intro; exact ⟨rfl, rfl⟩
    apply empty_loop
    · intro i b
      refine ⟨_, rfl, write_line _ ?_⟩
      refine plain3 ?_ (decimal_name (i + 1)) ?_
      all_goals intro; exact ⟨rfl, rfl⟩
    apply add_line
    · intro; exact ⟨rfl, rfl⟩
    apply body_loop
    · intro i p
      split
      all_goals
        refine ⟨_, rfl, ?_⟩
        apply add_line
        · intro; exact ⟨rfl, rfl⟩
        apply empty_array
        · rintro ⟨a, b, c⟩ buf
          refine ⟨_, rfl, write_line _ ?_⟩
          refine plain7 ?_ (decimal_name a) ?_ (decimal_name b) ?_ (decimal_name c) ?_
          all_goals intro; exact ⟨rfl, rfl⟩
        apply add_line
        · intro; exact ⟨rfl, rfl⟩
        apply empty_array
        · intro v buf
          refine ⟨_, rfl, write_line _ ?_⟩
          refine plain7 ?_ (plain (decimal_safe v.x)) ?_ (plain (decimal_safe v.y)) ?_
            (plain (decimal_safe v.z)) ?_
          all_goals intro; exact ⟨rfl, rfl⟩
        apply add_line
        · intro; exact ⟨rfl, rfl⟩
        apply write_line
        apply tag_names
        split
        · intro; exact ⟨rfl, rfl⟩
        · refine plain5 ?_ (decimal_name (l.size + 1)) ?_ (decimal_name p.2) ?_
          all_goals intro; exact ⟨rfl, rfl⟩
  · apply add_line
    · intro; exact ⟨rfl, rfl⟩
    apply empty_array
    · intro x b
      refine ⟨_, rfl, write_line _ ?_⟩
      refine plain5 ?_ (plain (xml_safe x.name).1) ?_ (plain (color_safe (x.color.getD 0))) ?_
      all_goals intro; exact ⟨rfl, rfl⟩
    apply add_line
    · refine plain3 ?_ (decimal_name (l.size + 1)) ?_
      all_goals intro; exact ⟨rfl, rfl⟩
    apply add_line
    · intro; exact ⟨rfl, rfl⟩
    apply add_line
    · intro; exact ⟨rfl, rfl⟩
    apply add_line
    · refine plain3 ?_ (plain (xml_safe note).1) ?_
      all_goals intro; exact ⟨rfl, rfl⟩
    apply add_line
    · refine plain3 ?_ (plain (xml_safe title).1) ?_
      all_goals intro; exact ⟨rfl, rfl⟩
    apply add_line
    · intro; exact ⟨rfl, rfl⟩
    apply add_line
    · intro; exact ⟨rfl, rfl⟩
    exact unchanged _
  · apply add_line
    · intro; exact ⟨rfl, rfl⟩
    apply add_line
    · intro; exact ⟨rfl, rfl⟩
    apply add_line
    · refine plain3 ?_ (plain (xml_safe note).1) ?_
      all_goals intro; exact ⟨rfl, rfl⟩
    apply add_line
    · refine plain3 ?_ (plain (xml_safe title).1) ?_
      all_goals intro; exact ⟨rfl, rfl⟩
    apply add_line
    · intro; exact ⟨rfl, rfl⟩
    apply add_line
    · intro; exact ⟨rfl, rfl⟩
    exact unchanged _

/-- The model reader recovers both identifiers and names in the same pass over declarations. -/
theorem declared (title note : String) (l : Array Named) (b : ByteArray)
    (hb : threeMf title note l = .ok b) :
    readDeclarations b = some (numbered l) := by
  obtain ⟨t, ht, hs⟩ := model_segment title note l
  have htext : String.fromUTF8? t.toByteArray = some t := by
    rw [String.fromUTF8?, dite_eq_left t.isValidUTF8]
    rfl
  unfold readDeclarations
  rw [zipLaw title note l b hb, ht, ByteArray.empty_append]
  have eq := (hs []).2
  simp only [List.append_nil, declarations] at eq
  simp [htext, eq]

/-- The archive reader and XML scanner recover the ordered names, after normalization. -/
theorem threeMfLaw (title note : String) (l : Array Named) (b : ByteArray)
    (hb : threeMf title note l = .ok b) :
    readThreeMf b = some (l.toList.map fun x => normalized x.name) := by
  obtain ⟨t, ht, hs⟩ := model_segment title note l
  have htext : String.fromUTF8? t.toByteArray = some t := by
    rw [String.fromUTF8?, dite_eq_left t.isValidUTF8]
    rfl
  unfold readThreeMf
  rw [zipLaw title note l b hb, ht, ByteArray.empty_append]
  have eq := (hs []).1
  simp only [List.append_nil, objects] at eq
  rw [numbered, List.map_map] at eq
  have names : objects t.toList = l.toList.map (fun x => normalized x.name) :=
    eq.trans (index_names l)
  simp [htext, names]

/-- If the writer need not replace any character, even names containing XML syntax
are read back verbatim in body order. -/
theorem threeMf_names (title note : String) (l : Array Named) (b : ByteArray)
    (hb : threeMf title note l = .ok b)
    (legal : ∀ x ∈ l.toList, ∀ c ∈ x.name.toList,
      32 ≤ c.toNat ∧ c.toNat ≠ 0xfffe ∧ c.toNat ≠ 0xffff) :
    readThreeMf b = some (l.toList.map Named.name) := by
  rw [threeMfLaw title note l b hb]
  apply congrArg some
  apply List.map_congr_left
  intro x hx
  have same : x.name.toList.map visible = x.name.toList.map id := by
    apply List.map_congr_left
    intro c hc
    obtain ⟨h₁, h₂, h₃⟩ := legal x hx c hc
    simp [visible, Nat.not_lt.mpr h₁, h₂, h₃]
  change String.ofList (x.name.toList.map visible) = x.name
  rw [same, List.map_id, String.ofList_toList]

/-- A successful two-object export and its decoded names witness the complete readback law. -/
theorem read_example :
    ∃ b, threeMf "a" "b" #[{ name := "A", shell := {} }, { name := "B", shell := {} }] =
      .ok b ∧ readThreeMf b = some ["A", "B"] := by
  obtain ⟨b, hb⟩ := archive_example
  exact ⟨b, hb, threeMfLaw _ _ _ _ hb⟩

end IdeilProofs.ExportDecode
