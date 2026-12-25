/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import IdeilGui.Prim

/-!
# The commands of the 3D pass

The CAD view draws a solid's triangles and edges with a depth buffer on the GPU. Lean decides what
is drawn and computes every number (`IdeilGui.Pass3DCamera`); the C side (`c/ideil_gui_pass3d.c`,
then the backend `c/ideil_r_metal_mesh.m` and `c/ideil_r_metal_3d.m`) reads the commands as bytes,
checks them and draws. There are three commands:

* `Cmd.upload`: a mesh is copied to the GPU once, under a mesh id that Lean gives
  (`IdeilGui.Pass3DMeshes`). Its vertices (a position and a normal each), its triangles (three
  vertex indices each, counter-clockwise seen from outside), the points of its edges, and its
  segments (a segment that holds `k` joins point `k` and point `k + 1`).
* `Cmd.free`: the GPU copy of a mesh is let go.
* `Cmd.draw`: a mesh drawn into a 3D target, with the camera's matrices, the style, and the runs of
  its triangles and segments that have a color of their own (`Span`, the marked faces and edges).
  This is all that a frame sends; it does not grow with the mesh.

## The encoding

Every value is a 32-bit word, little-endian (`IdeilGui.wordBytes`); a float is the bits of a
32-bit float (`Float32.toBits`), as in `IdeilGui.Prim`. A command is its code (1 upload, 2 free,
3 draw), then its words (`Cmd.words`). An upload has the mesh id and the counts of the vertices,
triangles, points and segments, then the records of each, in that order. A draw has 35 words
and three for each span: its code, the mesh id, the target's texture id, the 16 words of the clip
matrix and the 9 of the normal matrix (each by columns), the five words of the style, the counts of
the face spans and of the edge spans, then the face spans and the edge spans.

The C side answers each command with a code (`Answer`). It refuses, without drawing, a command
that does not fit what it holds: an index past the vertex count, a segment past the last point, a
count past the bytes given, a mesh id that it does not hold, a target that is not a 3D target, more
than `maxSpans` spans of a kind, a span past the mesh or one that starts before the end of the span
before it. The model of those checks is `Model` (the stub backend answers with it).

## Main definitions

* `Vertex`, `Tri`, `Point`, `Mesh`, `Style`, `Span`, `Draw`, `Cmd`: the commands.
* `Cmd.words`, `Cmd.bytes`: the encoding as a spec; `encode`: the bytes that the GUI sends.
* `decode`: the bytes read back (the tests and the proofs; the C side decodes for the product);
  `decodePrefix`: the whole commands that the C side answers.
* `Answer`, `Model`: the answers and the model of the C side's checks.
* `maxMeshes`, `capBytes`, `meshMaxBytes`: what the GPU holds at most; `maxSpans`, `spansFit`: the
  spans of a draw.
-/

namespace IdeilGui.Pass3D

/-- One vertex of a mesh: its position and its normal, as the bits of six 32-bit floats. The
position is in the mesh's own frame, already recentered (`IdeilGui.Pass3DCamera.vertexAt`). -/
structure Vertex where
  /-- The position's x (the bits of a 32-bit float). -/
  x : UInt32
  /-- The position's y. -/
  y : UInt32
  /-- The position's z. -/
  z : UInt32
  /-- The normal's x. -/
  nx : UInt32
  /-- The normal's y. -/
  ny : UInt32
  /-- The normal's z. -/
  nz : UInt32
deriving Repr, BEq, DecidableEq, Inhabited

/-- A triangle: the indices of its three vertices, counter-clockwise seen from outside. -/
structure Tri where
  /-- The first vertex. -/
  a : UInt32
  /-- The second vertex. -/
  b : UInt32
  /-- The third vertex. -/
  c : UInt32
deriving Repr, BEq, DecidableEq, Inhabited

/-- A point of an edge, as the bits of three 32-bit floats in the mesh's frame. -/
structure Point where
  /-- Its x. -/
  x : UInt32
  /-- Its y. -/
  y : UInt32
  /-- Its z. -/
  z : UInt32
deriving Repr, BEq, DecidableEq, Inhabited

/-- A mesh as the GPU holds it: vertices, triangles, the points of the edges, and the segments
between them. A segment that holds `k` joins `points[k]` and `points[k + 1]`, so a polyline of
`n` points is `n - 1` segments with consecutive starts. -/
structure Mesh where
  /-- The vertices. -/
  verts : Array Vertex := #[]
  /-- The triangles, by vertex index. -/
  tris : Array Tri := #[]
  /-- The points of the edges. -/
  points : Array Point := #[]
  /-- The first point of each segment. -/
  segs : Array UInt32 := #[]
deriving Repr, BEq, DecidableEq, Inhabited

/-- How a draw looks. A color is `0xRRGGBBAA`. -/
structure Style where
  /-- The color the target is cleared to before the draw. With alpha 0 the target keeps its colors
  and only the depth is cleared: the draw goes over what the draw before it left. -/
  clear : UInt32
  /-- The color of the faces, shaded by the angle of their normal to the light. -/
  face : UInt32
  /-- The color of the edges in front of every face. -/
  edge : UInt32
  /-- The color of the edges behind a face, blended over it (alpha 0: they are not drawn). -/
  hidden : UInt32
  /-- The width of the edges in pixels of the target (the bits of a 32-bit float, 0 to 64; 0: no
  edges). -/
  width : UInt32
deriving Repr, BEq, DecidableEq, Inhabited

/-- A run of the mesh's triangles or segments drawn in a color of its own. -/
structure Span where
  /-- The first triangle or segment. -/
  first : UInt32
  /-- How many. -/
  count : UInt32
  /-- The color, `0xRRGGBBAA`. For a run of triangles, `AA` is the least brightness out of 255 that
  the shading leaves the color (`markFloor`); the triangles are opaque. -/
  color : UInt32
deriving Repr, BEq, DecidableEq, Inhabited

/-- The least brightness, out of 255, of a marked face: seen edge-on it keeps this much of its
color, seen from the front all of it. An unmarked face keeps 0.3, at which an orange reads as
brown. With a little shading left, two marked faces side by side can be told apart. -/
def markFloor : UInt32 := 0xE6

/-- The most spans of each kind in a draw (`IDEIL_PASS3D_SPANS`). -/
def maxSpans : Nat := 4096

/-- One draw: a mesh into a 3D target, with the camera's matrices, the style and the marked runs.
Every triangle is drawn once, in the color of its span or else in the style's. The marked segments
are drawn after all the others, three times as wide (`IDEIL_PASS3D_MARK`), and change no other
pixel. -/
structure Draw where
  /-- The mesh id (an earlier `Cmd.upload`). -/
  mesh : UInt32
  /-- The texture id of the target (`IdeilGui.TexCmd.Cmds.target`). -/
  target : UInt32
  /-- The clip matrix by columns: a vertex's position `p` goes to `clip * (p, 1)`, with a depth from
  0 (near) to 1 (far) after the division by w. -/
  clip : Vector UInt32 16
  /-- The normal matrix by columns, a rotation: a vertex's normal `n` goes to `normal * n` in the
  light's frame, whose z points to the light. -/
  normal : Vector UInt32 9
  /-- The style. -/
  style : Style
  /-- The runs of triangles with a color of their own, in the order of the mesh, none over
  another. -/
  faces : Array Span := #[]
  /-- The runs of segments with a color of their own, in the order of the mesh, none over
  another. -/
  edges : Array Span := #[]
deriving Repr, BEq, DecidableEq, Inhabited

/-- A command of the 3D pass. -/
inductive Cmd where
  /-- The mesh `mesh` copied to the GPU under the id `id` (not 0, not held already). -/
  | upload (id : UInt32) (mesh : Mesh)
  /-- The GPU copy of mesh `id` let go (nothing when it holds none). -/
  | free (id : UInt32)
  /-- One draw. -/
  | draw (d : Draw)
deriving Repr, BEq, DecidableEq, Inhabited

/-! ### Encoding -/

/-- The words of a vertex: the position, then the normal. -/
def Vertex.words (v : Vertex) : List UInt32 := [v.x, v.y, v.z, v.nx, v.ny, v.nz]

/-- The words of a triangle. -/
def Tri.words (t : Tri) : List UInt32 := [t.a, t.b, t.c]

/-- The words of a point. -/
def Point.words (p : Point) : List UInt32 := [p.x, p.y, p.z]

/-- The words of a style, in the order of its fields. -/
def Style.words (s : Style) : List UInt32 := [s.clear, s.face, s.edge, s.hidden, s.width]

/-- The words of a span. -/
def Span.words (s : Span) : List UInt32 := [s.first, s.count, s.color]

/-- The first 32 words of a draw after its code: the mesh, the target, the clip matrix, the normal
matrix and the style. -/
def Draw.head (d : Draw) : List UInt32 :=
  [d.mesh, d.target] ++ d.clip.toList ++ d.normal.toList ++ d.style.words

/-- The words of a draw after its code: `Draw.head`, the counts of the face spans and of the edge
spans, then the spans of each. -/
def Draw.words (d : Draw) : List UInt32 :=
  d.head ++ [d.faces.size.toUInt32, d.edges.size.toUInt32] ++
    d.faces.toList.flatMap Span.words ++ d.edges.toList.flatMap Span.words

/-- The words of a command, its code first. This is the spec of `Cmd.put`. -/
def Cmd.words : Cmd → List UInt32
  | .upload id m =>
    [1, id, m.verts.size.toUInt32, m.tris.size.toUInt32, m.points.size.toUInt32,
      m.segs.size.toUInt32] ++ m.verts.toList.flatMap Vertex.words ++
      m.tris.toList.flatMap Tri.words ++ m.points.toList.flatMap Point.words ++ m.segs.toList
  | .free id => [2, id]
  | .draw d => 3 :: d.words

/-- The bytes of a command: its words, each least significant byte first. -/
def Cmd.bytes (c : Cmd) : List UInt8 := c.words.flatMap wordBytes

/-- `b` with the words `ws` after it. -/
def putWords (b : ByteArray) (ws : List UInt32) : ByteArray := ws.foldl putWord b

/-- `b` with the words of each record of `xs` after it, by one fold over the array. -/
@[inline] def putAll {α : Type} (f : α → List UInt32) (b : ByteArray) (xs : Array α) :
    ByteArray :=
  xs.foldl (fun b x => putWords b (f x)) b

/-- `b` with the bytes of `c` after it (`Cmd.bytes`). -/
def Cmd.put (b : ByteArray) : Cmd → ByteArray
  | .upload id m =>
    let b := putWords b [1, id, m.verts.size.toUInt32, m.tris.size.toUInt32,
      m.points.size.toUInt32, m.segs.size.toUInt32]
    let b := putAll Vertex.words b m.verts
    let b := putAll Tri.words b m.tris
    let b := putAll Point.words b m.points
    m.segs.foldl putWord b
  | .free id => putWords b [2, id]
  | .draw d =>
    let b := putWords b (3 :: d.head)
    let b := putWords b [d.faces.size.toUInt32, d.edges.size.toUInt32]
    putAll Span.words (putAll Span.words b d.faces) d.edges

/-- The number of bytes of a mesh in an upload, after its six header words: 24 a vertex, 12 a
triangle, 12 a point and 4 a segment. This is what the GPU holds of it. -/
def Mesh.byteSize (m : Mesh) : Nat :=
  24 * m.verts.size + 12 * m.tris.size + 12 * m.points.size + 4 * m.segs.size

/-- The bytes that `c` takes in `encode`. -/
def Cmd.size : Cmd → Nat
  | .upload _ m => 24 + m.byteSize
  | .free _ => 8
  | .draw d => 140 + 12 * (d.faces.size + d.edges.size)

/-- The bytes of the commands `cs`, one after the other: what the GUI sends to the C side. -/
def encode (cs : Array Cmd) : ByteArray :=
  cs.foldl Cmd.put (ByteArray.emptyWithCapacity (cs.foldl (fun n c => n + c.size) 0))

/-- A command whose counts fit their words: each array of an upload has fewer than `2 ^ 32`
records, and so has each array of spans of a draw. Every free fits. -/
def Cmd.Fits : Cmd → Prop
  | .upload _ m => m.verts.size < UInt32.size ∧ m.tris.size < UInt32.size ∧
      m.points.size < UInt32.size ∧ m.segs.size < UInt32.size
  | .free _ => True
  | .draw d => d.faces.size < UInt32.size ∧ d.edges.size < UInt32.size

/-! ### Decoding (the tests and the proofs; the C side decodes for the product) -/

/-- `n` records read by `rd` from `l`, and the bytes after them. -/
def readMany {α : Type} (rd : List UInt8 → Option (α × List UInt8)) :
    Nat → List UInt8 → Option (List α × List UInt8)
  | 0, l => some ([], l)
  | n + 1, l => do
    let (x, l) ← rd l
    let (xs, l) ← readMany rd n l
    return (x :: xs, l)

/-- A vertex read from the first 24 bytes of `l`, and the bytes after them. -/
def readVertex (l : List UInt8) : Option (Vertex × List UInt8) := do
  let (ws, l) ← readWords 6 l
  match ws with
  | [x, y, z, nx, ny, nz] => some (⟨x, y, z, nx, ny, nz⟩, l)
  | _ => none

/-- A triangle read from the first 12 bytes of `l`, and the bytes after them. -/
def readTri (l : List UInt8) : Option (Tri × List UInt8) := do
  let (ws, l) ← readWords 3 l
  match ws with
  | [a, b, c] => some (⟨a, b, c⟩, l)
  | _ => none

/-- A point read from the first 12 bytes of `l`, and the bytes after them. -/
def readPoint (l : List UInt8) : Option (Point × List UInt8) := do
  let (ws, l) ← readWords 3 l
  match ws with
  | [x, y, z] => some (⟨x, y, z⟩, l)
  | _ => none

/-- A span read from the first 12 bytes of `l`, and the bytes after them. -/
def readSpan (l : List UInt8) : Option (Span × List UInt8) := do
  let (ws, l) ← readWords 3 l
  match ws with
  | [first, count, color] => some (⟨first, count, color⟩, l)
  | _ => none

/-- The draw without spans of the 32 words after its code (`Draw.head`); `none` for another
count. -/
def Draw.ofWords : List UInt32 → Option Draw
  | m :: t :: rest =>
    if hc : (rest.take 16).length = 16 then
      if hn : ((rest.drop 16).take 9).length = 9 then
        match rest.drop 25 with
        | [cl, f, e, h, w] =>
          some ⟨m, t, ⟨(rest.take 16).toArray, by simpa using hc⟩,
            ⟨((rest.drop 16).take 9).toArray, by simpa using hn⟩, ⟨cl, f, e, h, w⟩, #[], #[]⟩
        | _ => none
      else none
    else none
  | _ => none

/-- An upload's mesh read from `l`, with `nv` vertices, `nt` triangles, `np` points and `ns`
segments, and the bytes after it. -/
def readMesh (nv nt np ns : Nat) (l : List UInt8) : Option (Mesh × List UInt8) := do
  let (vs, l) ← readMany readVertex nv l
  let (ts, l) ← readMany readTri nt l
  let (ps, l) ← readMany readPoint np l
  let (ss, l) ← readWords ns l
  return (⟨vs.toArray, ts.toArray, ps.toArray, ss.toArray⟩, l)

/-- The command of code `c` read from the bytes `l` after its code, and the bytes after it. -/
def readCmd (c : UInt32) (l : List UInt8) : Option (Cmd × List UInt8) :=
  match c.toNat with
  | 1 => do
    let (hd, l) ← readWords 5 l
    match hd with
    | [id, nv, nt, np, ns] =>
      let (m, l) ← readMesh nv.toNat nt.toNat np.toNat ns.toNat l
      return (.upload id m, l)
    | _ => none
  | 2 => do
    let (id, l) ← readWord l
    return (.free id, l)
  | 3 => do
    let (ws, l) ← readWords 32 l
    let d ← Draw.ofWords ws
    let (nf, l) ← readWord l
    let (ne, l) ← readWord l
    let (fs, l) ← readMany readSpan nf.toNat l
    let (es, l) ← readMany readSpan ne.toNat l
    return (.draw { d with faces := fs.toArray, edges := es.toArray }, l)
  | _ => none

/-- The first command of `l`, and the bytes after it. The result is `none` when the bytes do not
start with a whole command. -/
def decodeOne (l : List UInt8) : Option (Cmd × List UInt8) := do
  let (c, l) ← readWord l
  readCmd c l

/-- The commands of `l`, at most `fuel` of them. The result is `none` when a byte is left over
that does not start a whole command. -/
def decodeList : Nat → List UInt8 → Option (List Cmd)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, l => do
    let (c, r) ← decodeOne l
    let cs ← decodeList fuel r
    return c :: cs

/-- The whole commands at the start of `b`, up to the first that is not whole or has an unknown
code: the commands that the C side reads and answers (`c/ideil_gui_pass3d.c`). The stub backend
answers these. -/
def decodePrefix (b : ByteArray) : Array Cmd := Id.run do
  let mut l := b.data.toList
  let mut out := #[]
  for _ in [0:b.size] do
    match decodeOne l with
    | some (c, r) =>
      out := out.push c
      l := r
    | none => break
  return out

/-- The commands of `b` (`encode` read back). -/
def decode (b : ByteArray) : Option (Array Cmd) :=
  (decodeList b.size b.data.toList).map List.toArray

/-! ### The answers and the checks of the C side -/

/-- The C side's answer to one command. -/
inductive Answer where
  /-- Done: the mesh is held, let go, or drawn. -/
  | done
  /-- Refused without a change: the command does not fit what the C side holds (an index past
  the vertex count, a segment past the last point, a count past the bytes given, a mesh id that
  is held already or not held, a target that is not a 3D target, a width outside 0 to 64, spans
  that do not fit the mesh (`spansFit`), no room under `maxMeshes` or `capBytes`). -/
  | refused
  /-- The 3D pass is not available: no Metal device, or its shaders did not compile. The CAD
  view then shows the CPU picture. -/
  | unavailable
deriving Repr, BEq, DecidableEq, Inhabited

/-- The answer of the C side's code: 0 done, 2 unavailable, any other code refused. -/
def Answer.ofCode (c : UInt32) : Answer :=
  if c == 0 then .done else if c == 2 then .unavailable else .refused

/-- The code of an answer (`IDEIL_PASS3D_DONE`, `IDEIL_PASS3D_REFUSED`,
`IDEIL_PASS3D_UNAVAILABLE`). -/
def Answer.code : Answer → UInt32
  | .done => 0 | .refused => 1 | .unavailable => 2

/-- The answers to `n` commands from the codes `codes` that the C side gave: a command without a
code (the C side stopped at a command that it could not read) is refused. -/
def answers (n : Nat) (codes : Array UInt32) : Array Answer :=
  (Array.range n).map fun i => Answer.ofCode (codes.getD i 1)

/-- The most meshes the GPU holds (`IDEIL_PASS3D_MESHES`): the picture caches keep at most eight
pictures, and a view needs one mesh, so eight views can keep theirs. -/
def maxMeshes : Nat := 8

/-- The largest mesh, in bytes (`Mesh.byteSize`; `IDEIL_PASS3D_MESH_MAX`, 64 MiB): a scene at the
caps of the scene format (2^20 vertices, 2^21 triangles, 2^20 points of edges) takes 60 MiB in
32-bit floats and indices, and its segments at most 4 MiB more. -/
def meshMaxBytes : Nat := 64 * 1024 * 1024

/-- The most bytes of meshes the GPU holds (`IDEIL_PASS3D_BYTES`, 256 MiB): four meshes of the
largest size, or the eight of `maxMeshes` at half of it. -/
def capBytes : Nat := 256 * 1024 * 1024

/-- Whether every index of `m` is inside what it indexes: each vertex index of a triangle is below
the count of vertices, and each segment's two points (`s` and `s + 1`) are below the count of
points. -/
def Mesh.indicesFit (m : Mesh) : Bool :=
  m.tris.all (fun t => t.a.toNat < m.verts.size && t.b.toNat < m.verts.size &&
    t.c.toNat < m.verts.size) &&
  m.segs.all (fun s => s.toNat + 1 < m.points.size)

/-- Whether the spans `l` lie in the order of the mesh within its `total` triangles or segments,
each from `at_` or later: none starts before the one before it ends, and none passes `total`. The
sums are of natural numbers, so `first + count` does not wrap. -/
def spansFrom (total : Nat) : Nat → List Span → Bool
  | _, [] => true
  | at_, s :: l => at_ ≤ s.first.toNat && s.first.toNat + s.count.toNat ≤ total &&
      spansFrom total (s.first.toNat + s.count.toNat) l

/-- Whether `spans` can be drawn of a mesh with `total` triangles or segments: at most `maxSpans`
of them, in the order of the mesh, none over another and none past the mesh. -/
def spansFit (spans : Array Span) (total : Nat) : Bool :=
  spans.size ≤ maxSpans && spansFrom total 0 spans.toList

/-- What the C side knows of a mesh that it holds. -/
structure HeldMesh where
  /-- Its id. -/
  id : UInt32
  /-- Its bytes (`Mesh.byteSize`). -/
  bytes : Nat
  /-- The number of its triangles. -/
  tris : Nat
  /-- The number of its segments. -/
  segs : Nat
deriving Repr, BEq, Inhabited

/-- What the C side holds: the meshes, the ids of the 3D targets, and whether the pass is available.
This is the model of its checks that the stub backend answers with. -/
structure Model where
  /-- The meshes held. -/
  meshes : Array HeldMesh := #[]
  /-- The texture ids of the 3D targets: the only textures a draw may draw into. On the native side
  texture command 7 makes them (`IdeilGui.TexCmd.Cmds.target`); the texture commands go to the
  native side directly (`IdeilGui.CacheNative.rlTexRun`), not through a backend, so a stub test
  names its targets here. -/
  targets : Array UInt32 := #[]
  /-- Whether the pass is available. -/
  ready : Bool := true
deriving Inhabited

/-- The bytes of the meshes held. -/
def Model.bytes (st : Model) : Nat := st.meshes.foldl (· + ·.bytes) 0

/-- The answer of the C side to `c`, and what it holds after it. -/
def Model.run (st : Model) : Cmd → Answer × Model
  | .upload id m =>
    if !st.ready then (.unavailable, st)
    else if id == 0 || st.meshes.any (·.id == id) || !m.indicesFit ||
        m.byteSize > meshMaxBytes || st.meshes.size ≥ maxMeshes ||
        st.bytes + m.byteSize > capBytes then (.refused, st)
    else (.done, { st with meshes := st.meshes.push ⟨id, m.byteSize, m.tris.size, m.segs.size⟩ })
  | .free id => (.done, { st with meshes := st.meshes.filter (·.id != id) })
  | .draw d =>
    let w := Float32.ofBits d.style.width
    if !st.ready then (.unavailable, st)
    else match st.meshes.find? (·.id == d.mesh) with
    | none => (.refused, st)
    | some m =>
      if !st.targets.contains d.target || !(w ≥ 0 && w ≤ 64) || !spansFit d.faces m.tris ||
          !spansFit d.edges m.segs then (.refused, st)
      else (.done, st)

end IdeilGui.Pass3D
