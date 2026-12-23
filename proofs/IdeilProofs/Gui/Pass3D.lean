/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import IdeilGui.Pass3D

/-!
# The encoding of the commands of the 3D pass

These are properties of `IdeilGui.Pass3D.encode`, the bytes of the commands of the 3D pass that the
GUI sends to the C side, and of `IdeilGui.Pass3D.decode`, which reads them back in Lean. The
statements are about the words: a float travels as the bits of a 32-bit float, so a NaN with a
payload and a negative zero come back as the same words.

The encoder writes the bytes that the spec `Cmd.bytes` gives, one command after the other. The
decoder gives back the commands of those bytes, when the counts of every upload and of every
draw's spans fit their words (`Cmd.Fits`). It is not proved that the C side
(`c/ideil_gui_pass3d.c`) reads the bytes as `decode` does. This agreement is read from the source,
and the test program `ideil-pass3d-test` draws with the bytes that `encode` writes.

The model of the C side's checks (`Model.run`) accepts a draw that is well formed, and a draw that
it accepts has no span past the mesh.

## Main statements

* `IdeilProofs.Gui.Pass3D.encode_data`: the bytes of `encode` are those of `Cmd.bytes`, in order.
* `IdeilProofs.Gui.Pass3D.decode_encode`: `decode` gives back the commands that `encode` wrote.
* `IdeilProofs.Gui.Pass3D.run_draw_done`: the model accepts a draw whose mesh is held, whose target
  is a 3D target, whose width is from 0 to 64 and whose spans fit the mesh.
* `IdeilProofs.Gui.Pass3D.span_le_of_run_draw_done`: every span of an accepted draw ends within the
  mesh.
-/

namespace IdeilProofs.Gui.Pass3D

open IdeilGui (putWord wordBytes readWord readWords)
open IdeilGui.Pass3D

/-- `putWord` appends the bytes of `wordBytes`. -/
private theorem putWord_data (b : ByteArray) (w : UInt32) :
    (putWord b w).data.toList = b.data.toList ++ wordBytes w := by
  simp [putWord, wordBytes]

/-- `putWords` appends the bytes of each word in order. -/
private theorem putWords_data (b : ByteArray) (ws : List UInt32) :
    (putWords b ws).data.toList = b.data.toList ++ ws.flatMap wordBytes := by
  induction ws generalizing b with
  | nil => simp [putWords]
  | cons w ws ih =>
    have := ih (putWord b w)
    simp only [putWords] at this
    simp [putWords, List.foldl, this, putWord_data]

/-- A fold of `putWord` over an array appends the bytes of its words in order. -/
private theorem foldl_putWord_data (b : ByteArray) (ws : Array UInt32) :
    (ws.foldl putWord b).data.toList = b.data.toList ++ ws.toList.flatMap wordBytes := by
  rw [← Array.foldl_toList]
  exact putWords_data b ws.toList

/-- `putAll` appends the bytes of the words of each record in order. -/
private theorem putAll_data {α : Type} (f : α → List UInt32) (b : ByteArray) (xs : Array α) :
    (putAll f b xs).data.toList = b.data.toList ++ (xs.toList.flatMap f).flatMap wordBytes := by
  unfold putAll
  rw [← Array.foldl_toList]
  induction xs.toList generalizing b with
  | nil => simp
  | cons x xs ih => simp [ih, putWords_data]

/-- `Cmd.put` appends the bytes of `Cmd.bytes`. -/
private theorem put_data (b : ByteArray) (c : Cmd) :
    (c.put b).data.toList = b.data.toList ++ c.bytes := by
  cases c <;> simp [Cmd.put, Cmd.bytes, Cmd.words, Draw.words, putWords_data, putAll_data,
    foldl_putWord_data]

/-- `Cmd.put` over a list of commands appends their bytes in order. -/
private theorem foldl_put (l : List Cmd) (b : ByteArray) :
    (l.foldl Cmd.put b).data.toList = b.data.toList ++ l.flatMap Cmd.bytes := by
  induction l generalizing b with
  | nil => simp
  | cons c l ih => simp [ih, put_data]

/-- The bytes of `encode cs` are the bytes `Cmd.bytes` of each command of `cs`, in order:
`(encode cs).data.toList = cs.toList.flatMap Cmd.bytes`. -/
theorem encode_data (cs : Array Cmd) :
    (encode cs).data.toList = cs.toList.flatMap Cmd.bytes := by
  rw [encode, ← Array.foldl_toList, foldl_put]
  simp [ByteArray.emptyWithCapacity]
  rfl

/-- `readWord` reads back the word whose bytes `wordBytes` gives, and leaves the bytes after
them. -/
private theorem readWord_wordBytes (w : UInt32) (r : List UInt8) :
    readWord (wordBytes w ++ r) = some (w, r) := by
  have hn : w.toNat < 2 ^ 32 := w.toNat_lt
  simp only [wordBytes, List.cons_append, List.nil_append, readWord, UInt32.toNat_toUInt8,
    UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  congr 2
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_ofNat', UInt32.reduceToNat, Nat.reduceMod, Nat.reducePow]
  omega

/-- `readWords` reads back as many words as were written. -/
private theorem readWords_flatMap (ws : List UInt32) (r : List UInt8) :
    readWords ws.length (ws.flatMap wordBytes ++ r) = some (ws, r) := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [readWords, readWord_wordBytes, ih]

/-- `readWords n` reads back `n` words written. -/
private theorem readWords_of_length (ws : List UInt32) (n : Nat) (h : ws.length = n)
    (r : List UInt8) : readWords n (ws.flatMap wordBytes ++ r) = some (ws, r) := by
  subst h
  exact readWords_flatMap ws r

/-- `readMany` reads back the records written, given a reader that reads back one. -/
private theorem readMany_flatMap {α : Type} (rd : List UInt8 → Option (α × List UInt8))
    (f : α → List UInt32) (hrd : ∀ x r, rd ((f x).flatMap wordBytes ++ r) = some (x, r))
    (xs : List α) (r : List UInt8) :
    readMany rd xs.length ((xs.flatMap f).flatMap wordBytes ++ r) = some (xs, r) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, List.flatMap_cons, List.flatMap_append, List.append_assoc]
    simp [readMany, hrd, ih]

/-- `readVertex` reads back a vertex. -/
private theorem readVertex_words (v : Vertex) (r : List UInt8) :
    readVertex (v.words.flatMap wordBytes ++ r) = some (v, r) := by
  unfold readVertex
  rw [readWords_of_length v.words 6 rfl r]
  rfl

/-- `readTri` reads back a triangle. -/
private theorem readTri_words (t : Tri) (r : List UInt8) :
    readTri (t.words.flatMap wordBytes ++ r) = some (t, r) := by
  unfold readTri
  rw [readWords_of_length t.words 3 rfl r]
  rfl

/-- `readPoint` reads back a point. -/
private theorem readPoint_words (p : Point) (r : List UInt8) :
    readPoint (p.words.flatMap wordBytes ++ r) = some (p, r) := by
  unfold readPoint
  rw [readWords_of_length p.words 3 rfl r]
  rfl

/-- `readSpan` reads back a span. -/
private theorem readSpan_words (s : Span) (r : List UInt8) :
    readSpan (s.words.flatMap wordBytes ++ r) = some (s, r) := by
  unfold readSpan
  rw [readWords_of_length s.words 3 rfl r]
  rfl

/-- A draw has 32 words between its code and the counts of its spans. -/
private theorem draw_head_length (d : Draw) : d.head.length = 32 := by
  simp [Draw.head, Style.words]

/-- `Draw.ofWords` makes a draw again from its first words, without its spans. -/
private theorem ofWords_head (d : Draw) :
    Draw.ofWords d.head = some { d with faces := #[], edges := #[] } := by
  obtain ⟨m, t, ⟨c, hc⟩, ⟨n, hn⟩, ⟨cl, f, e, h, w⟩, fs, es⟩ := d
  have hc' : c.toList.length = 16 := by simpa using hc
  have hn' : n.toList.length = 9 := by simpa using hn
  have hd : List.drop 25 (c.toList ++ (n.toList ++ [cl, f, e, h, w])) = [cl, f, e, h, w] := by
    rw [← List.append_assoc]
    exact List.drop_left' (by simp [hc', hn'])
  simp [Draw.head, Draw.ofWords, Style.words, Vector.toList, hc', hn', hd]

/-- A count below `2 ^ 32` survives its word. -/
private theorem toNat_toUInt32 (n : Nat) (h : n < UInt32.size) : n.toUInt32.toNat = n := by
  simp only [Nat.toUInt32]
  exact Nat.mod_eq_of_lt h

/-- A command of the 3D pass whose counts fit is read back from its bytes. -/
private theorem decodeOne_bytes (c : Cmd) (hc : c.Fits) (r : List UInt8) :
    decodeOne (c.bytes ++ r) = some (c, r) := by
  cases c with
  | free id => simp [decodeOne, readCmd, Cmd.bytes, Cmd.words, readWord_wordBytes]
  | draw d =>
    obtain ⟨h1, h2⟩ := hc
    have hf := readMany_flatMap readSpan Span.words readSpan_words d.faces.toList
    have he := readMany_flatMap readSpan Span.words readSpan_words d.edges.toList
    simp only [Array.length_toList] at hf he
    simp only [decodeOne, Cmd.bytes, Cmd.words, Draw.words, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, readWord_wordBytes]
    simp [readCmd, readWords_of_length d.head 32 (draw_head_length d), ofWords_head,
      readWord_wordBytes, toNat_toUInt32 _ h1, toNat_toUInt32 _ h2, hf, he]
  | upload id m =>
    obtain ⟨h1, h2, h3, h4⟩ := hc
    have hv := readMany_flatMap readVertex Vertex.words readVertex_words m.verts.toList
    have ht := readMany_flatMap readTri Tri.words readTri_words m.tris.toList
    have hp := readMany_flatMap readPoint Point.words readPoint_words m.points.toList
    have hs := readWords_flatMap m.segs.toList r
    simp only [decodeOne, Cmd.bytes, Cmd.words, List.flatMap_append, List.append_assoc,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, readWord_wordBytes]
    have hh := fun rest => readWords_of_length [id, m.verts.size.toUInt32, m.tris.size.toUInt32,
      m.points.size.toUInt32, m.segs.size.toUInt32] 5 rfl rest
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] at hh
    simp only [Array.length_toList] at hv ht hp hs
    simp [readCmd, readMesh, hh, toNat_toUInt32 _ h1, toNat_toUInt32 _ h2,
      toNat_toUInt32 _ h3, toNat_toUInt32 _ h4, hv, ht, hp, hs]

/-- The bytes of a command are not empty (its code comes first). -/
private theorem bytes_ne_nil (c : Cmd) : ∃ x xs, c.bytes = x :: xs := by
  cases c <;> exact ⟨_, _, rfl⟩

/-- `decodeList` reads back the commands of their bytes with enough fuel. -/
private theorem decodeList_flatMap (cs : List Cmd) (hf : ∀ c ∈ cs, c.Fits) (fuel : Nat)
    (hl : cs.length ≤ fuel) : decodeList fuel (cs.flatMap Cmd.bytes) = some cs := by
  induction cs generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons c cs ih =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hl; omega⟩
    obtain ⟨x, xs, hx⟩ := bytes_ne_nil c
    have e : decodeList (f + 1) ((c :: cs).flatMap Cmd.bytes) =
        (do
          let (q, r) ← decodeOne (c.bytes ++ cs.flatMap Cmd.bytes)
          let qs ← decodeList f r
          return q :: qs) := by
      rw [List.flatMap_cons, hx]; rfl
    rw [e, decodeOne_bytes c (hf c (by simp)) _]
    simp [ih (fun c h => hf c (by simp [h])) f (by simp at hl; omega)]

/-- The bytes of a list of commands are at least as many as the commands. -/
private theorem length_le_flatMap (cs : List Cmd) :
    cs.length ≤ (cs.flatMap Cmd.bytes).length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨x, xs, hx⟩ := bytes_ne_nil c
    rw [List.flatMap_cons, List.length_append, hx, List.length_cons, List.length_cons]
    omega

/-- For every array of commands `cs` whose uploads have fewer than `2 ^ 32` records in each of
their arrays, and whose draws have fewer than `2 ^ 32` spans of each kind (`∀ c ∈ cs, c.Fits`),
`decode (encode cs) = some cs`. -/
theorem decode_encode (cs : Array Cmd) (h : ∀ c ∈ cs, c.Fits) :
    decode (encode cs) = some cs := by
  have hs : (encode cs).size = (encode cs).data.toList.length := by
    rw [Array.length_toList]; rfl
  unfold decode
  rw [hs, encode_data,
    decodeList_flatMap cs.toList (fun c hc => h c (by simpa using hc)) _ (length_le_flatMap _)]
  simp

/-- The hypothesis of `decode_encode` can be met: an upload of a mesh with one vertex, one triangle,
two points and one segment fits, and so does every free and every draw with at most `maxSpans`
spans of each kind. -/
theorem fits_example (d : Draw) (hf : d.faces.size ≤ maxSpans) (he : d.edges.size ≤ maxSpans) :
    ∀ c ∈ #[Cmd.upload 1 ⟨#[default], #[default], #[default, default], #[0]⟩, .free 1, .draw d],
      c.Fits := by
  intro c hc
  simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hc
  simp only [maxSpans] at hf he
  rcases hc with rfl | rfl | rfl <;> simp [Cmd.Fits, UInt32.size] <;> omega

/-- A model `st` whose pass is available accepts the draw `d` and stays as it is, when it holds the
mesh `m` of `d`, the target of `d` is one of its 3D targets, the edge width of `d` is from 0 to 64,
and the face spans and the edge spans of `d` fit the triangles and the segments of `m`
(`spansFit`). -/
theorem run_draw_done (st : Model) (d : Draw) (m : HeldMesh) (hr : st.ready = true)
    (hm : st.meshes.find? (·.id == d.mesh) = some m) (ht : d.target ∈ st.targets)
    (hw : Float32.ofBits d.style.width ≥ 0 ∧ Float32.ofBits d.style.width ≤ 64)
    (hf : spansFit d.faces m.tris = true) (he : spansFit d.edges m.segs = true) :
    st.run (.draw d) = (.done, st) := by
  simp [Model.run, hr, hm, ht, hw, hf, he]

/-- Every span of `l` ends at `total` or before, when `spansFrom` accepts them. -/
private theorem le_of_spansFrom {total : Nat} {l : List Span} {k : Nat}
    (h : spansFrom total k l = true) : ∀ s ∈ l, s.first.toNat + s.count.toNat ≤ total := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih =>
    simp only [spansFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact h.1.2
    · exact ih h.2 s hs

/-- When the model `st` accepts the draw `d`, it holds a mesh `m` with the id that `d` names, and
every face span of `d` ends within the triangles of `m` and every edge span within its segments:
`first + count`, as natural numbers, is at most their number. -/
theorem span_le_of_run_draw_done (st : Model) (d : Draw) (h : (st.run (.draw d)).1 = .done) :
    ∃ m ∈ st.meshes, m.id = d.mesh ∧
      (∀ s ∈ d.faces, s.first.toNat + s.count.toNat ≤ m.tris) ∧
      ∀ s ∈ d.edges, s.first.toNat + s.count.toNat ≤ m.segs := by
  simp only [Model.run] at h
  split at h
  · simp at h
  split at h
  · simp at h
  rename_i m hm
  split at h
  · simp at h
  rename_i hb
  simp only [spansFit, Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_false',
    Bool.and_eq_true] at hb
  refine ⟨m, Array.mem_of_find?_eq_some hm, by simpa using Array.find?_some hm, ?_, ?_⟩
  · exact fun s hs => le_of_spansFrom hb.1.2.2 s (by simpa using hs)
  · exact fun s hs => le_of_spansFrom hb.2.2 s (by simpa using hs)

end IdeilProofs.Gui.Pass3D
