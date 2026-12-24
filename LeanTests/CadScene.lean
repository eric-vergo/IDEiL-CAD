/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView.Scene
import Ideil.Core.Invisible
import LeanTests.Support.Check

/-!
# The CAD scene format: round trips, golden files and one refusal for each check

Run from `LeanTests/StubUnits.lean` (alone: `IDEIL_TEST_UNITS=LeanTests.CadScene.run`). The
format is specified in `docs/design/cad-scene-format.md`; the code is `cadview/CadView/Scene/`.

* **Round trips**: for each sample scene, `encodeChecked` writes it, `decode` reads back the same
  scene field by field (numbers by their bits, so a negative zero stays one), and encoding the
  result gives the same bytes.
* **A second writer**: `Raw` writes a file from the layout of the design note, independently of
  `encode`; on the samples the two agree byte for byte, and every refusal below is a `Raw` file.
* **Golden files**: `tests/fixtures/cadview/version-4/` holds the bytes of three samples. A change of
  the layout changes `encode`'s bytes and fails these checks, so a new layout needs a new version.
  The files of versions 1 to 3 beside them are refused, as any other version.
* **Refusals**: `base` is a valid file (checked first); each case changes one field of it, or
  lowers one cap, so that exactly one check of the decoder fails, and the case names the refusal
  it expects, with its offset.
-/

namespace LeanTests.CadScene

open CadView CadView.Scene
open LeanTests.Support (Check)

/-! ## Comparing scenes -/

/-- The bits of the numbers of `a`. -/
def bitsOf (a : FloatArray) : Array UInt64 := a.data.map Float.toBits

/-- Whether two boxes have the same numbers, bit for bit. -/
def sameBox (a b : Box) : Bool :=
  [a.lo.x, a.lo.y, a.lo.z, a.hi.x, a.hi.y, a.hi.z].map Float.toBits ==
    [b.lo.x, b.lo.y, b.lo.z, b.hi.x, b.hi.y, b.hi.z].map Float.toBits

/-- Whether two faces agree in every field. -/
def sameFace (a b : Face) : Bool :=
  a.id == b.id && a.tags == b.tags && a.surface == b.surface && a.label == b.label &&
    a.triangles == b.triangles

/-- Whether two edges agree in every field, numbers bit for bit. -/
def sameEdge (a b : Edge) : Bool :=
  a.id == b.id && a.faces == b.faces && a.nth == b.nth && a.steady == b.steady &&
    a.label == b.label && bitsOf a.points == bitsOf b.points

/-- Whether two bodies agree in every field, numbers bit for bit. -/
def sameBody (a b : Body) : Bool :=
  a.name == b.name && a.color == b.color && a.key == b.key && a.state == b.state &&
    a.divisions == b.divisions && a.deviation.toBits == b.deviation.toBits &&
    a.message == b.message &&
    (a.vertices, a.faces, a.edges) == (b.vertices, b.faces, b.edges)

/-- Whether two scenes agree in every field, numbers bit for bit. It does not use `encode`, so a
field that the encoder and the decoder both left out would show here. -/
def sameScene (a b : Scene) : Bool :=
  sameBox a.box b.box && a.deviation.toBits == b.deviation.toBits &&
    bitsOf a.vertices == bitsOf b.vertices &&
    a.faces.size == b.faces.size && (a.faces.zip b.faces).all (fun (x, y) => sameFace x y) &&
    a.edges.size == b.edges.size && (a.edges.zip b.edges).all (fun (x, y) => sameEdge x y) &&
    a.bodies.size == b.bodies.size &&
    (a.bodies.zip b.bodies).all (fun (x, y) => sameBody x y) && a.message == b.message

/-! ## Sample scenes -/

/-- A flat array of the numbers `xs`. -/
def fa (xs : List Float) : FloatArray := ⟨xs.toArray⟩

/-- The negative zero. -/
def negZero : Float := Float.ofBits 0x8000000000000000

/-- The smallest positive double, a subnormal number. -/
def tiny : Float := Float.ofBits 1

/-- The largest finite double. -/
def huge : Float := Float.ofBits 0x7FEFFFFFFFFFFFFF

/-- A square of side 2 in the plane `z = 0`: one exact face of two triangles with the kind of
its surface and a name, two edges of that face (one of them steady), a deviation of 2^-10, and a
message. -/
def square : Scene where
  box := { lo := ⟨-1, -1, 0⟩, hi := ⟨1, 1, 0⟩ }
  deviation := 0.0009765625
  vertices := fa [-1, -1, 0, 0, 0, 1,  1, -1, 0, 0, 0, 1,  1, 1, 0, 0, 0, 1,  -1, 1, 0, 0, 0, 1]
  faces := #[
    { id := 1, label := .exact, surface := "plane", tags := #["plate"],
      triangles := #[0, 1, 2, 0, 2, 3] }]
  edges := #[
    { id := 1, faces := #[0], steady := true, points := fa [-1, 1, 0, 1, 1, 0] },
    { id := 2, faces := #[0], nth := 1, points := fa [-1, -1, 0, 0, -1, 0, 1, -1, 0] }]
  message := "a square of side 2"

/-- Numbers at the edges of the doubles (a negative zero, the smallest subnormal, the largest
finite double and its negative, as a deviation too), the extreme identifiers and places, tags
and a message with characters outside ASCII, an empty tag, and a message of two lines with a tab. -/
def extremes : Scene where
  box := { lo := ⟨-huge, -huge, -huge⟩, hi := ⟨huge, huge, huge⟩ }
  deviation := huge
  vertices := fa [negZero, tiny, huge, 0, negZero, 1,  -huge, -tiny, 1e-300, 1, 0, 0]
  faces := #[
    { id := 0xFFFFFFFF
      tags := #["naïve→∂", "", "x|:"]
      triangles := #[0, 1, 1] },
    { id := 0, label := .exact, surface := "quadric of revolution" }]
  edges := #[
    { id := 0, label := .exact, faces := #[0, 1], nth := 0xFFFFFFFF, steady := true
      points := fa [huge, -huge, negZero, tiny, tiny, tiny] }]
  message := "line one\n\tline two: ∀ x, x = x"

/-- A grid of `n` by `n` vertices in the plane `z = 1`, split into one face for each row of cells,
with an edge along each side of the grid. -/
def grid (n : Nat) : Scene := Id.run do
  let mut vs : Array Float := #[]
  for j in [0:n] do
    for i in [0:n] do
      vs := vs ++ #[i.toFloat, j.toFloat, 1, 0, 0, 1]
  let mut faces : Array Face := #[]
  for j in [0:n - 1] do
    let mut tris : Array UInt32 := #[]
    for i in [0:n - 1] do
      let a := (j * n + i).toUInt32
      let w := n.toUInt32
      tris := tris ++ #[a, a + 1, a + w + 1, a, a + w + 1, a + w]
    faces := faces.push { id := j.toUInt32, tags := #[s!"row {j}"], triangles := tris }
  let last := (n - 1).toFloat
  let side (x0 y0 x1 y1 : Float) : FloatArray := fa [x0, y0, 1, x1, y1, 1]
  let edges : Array Edge := #[{ id := 0, points := side 0 0 last 0 },
    { id := 1, points := side last 0 last last }, { id := 2, points := side last last 0 last },
    { id := 3, points := side 0 last 0 0 }]
  return { box := { lo := ⟨0, 0, 1⟩, hi := ⟨last, last, 1⟩ }, vertices := ⟨vs⟩, faces, edges }

/-- A part of four bodies: the square under a name with a character outside ASCII and with a color; a
body that the reader has; one that is to come; and one that could not be drawn. -/
def bodies : Scene :=
  { square with bodies := #[
    { name := "cube.∀ inside", color := some 0x12AB9F, key := (1, 0xFFFFFFFFFFFFFFFF),
      divisions := 1000, deviation := 0.0009765625, vertices := 4, faces := 1, edges := 2 },
    { name := "", key := (2, 3), state := .kept },
    { name := "b", color := some 0, key := (4, 5), state := .pending },
    { name := "c", key := (6, 7), state := .failed, message := "two\nlines" }] }

/-- The scenes of the round trips. -/
def samples : List (String × Scene) :=
  [("the empty scene", {}), ("the square", square), ("the extreme numbers", extremes),
    ("a grid of 30 by 30 vertices", grid 30), ("a part of four bodies", bodies)]

/-! ## A second writer -/

/-- `out` with the `k` low bytes of `v`, least significant first. -/
def le (out : ByteArray) (k v : Nat) : ByteArray := Id.run do
  let mut out := out
  for i in [0:k] do
    out := out.push (v / 256 ^ i % 256).toUInt8
  return out

/-- `out` with the double `x`, by its bits. -/
def f64 (out : ByteArray) (x : Float) : ByteArray := le out 8 x.toBits.toNat

/-- A face as raw fields: each one can be set to a value `encode` would never write. -/
structure RawFace where
  /-- The identifier. -/
  id : Nat
  /-- The label byte. -/
  label : Nat := 0
  /-- The bytes of the kind of its surface. -/
  surface : ByteArray := .empty
  /-- The length written for the kind, when not its size. -/
  surfaceLen : Option Nat := none
  /-- The bytes of each tag. -/
  tags : List ByteArray := []
  /-- The count written for the tags, when not theirs. -/
  tagCount : Option Nat := none
  /-- The length written for each tag, when not its size. -/
  tagLen : Option Nat := none
  /-- The count written for the triangles, when not the indices' count divided by 3. -/
  count : Option Nat := none
  /-- The vertex indices. -/
  indices : List Nat := []

/-- An edge as raw fields. -/
structure RawEdge where
  /-- The identifier. -/
  id : Nat
  /-- The label byte. -/
  label : Nat := 0
  /-- The byte that says whether its place is steady. -/
  flag : Nat := 0
  /-- Its place among the edges between its faces. -/
  nth : Nat := 0
  /-- The places of its faces. -/
  faces : List Nat := []
  /-- The count written for the faces, when not theirs. -/
  faceCount : Option Nat := none
  /-- The count written for the points, when not the coordinates' count divided by 3. -/
  count : Option Nat := none
  /-- The coordinates of the points. -/
  coords : List Float := []

/-- A body as raw fields. -/
structure RawBody where
  /-- The bytes of its name. -/
  name : ByteArray := .empty
  /-- The length written for the name, when not its size. -/
  nameLen : Option Nat := none
  /-- Its color. -/
  color : Nat := 0xFFFFFFFF
  /-- Its key. -/
  key : Nat × Nat := (1, 2)
  /-- The byte of its state. -/
  state : Nat := 0
  /-- Its resolution. -/
  divisions : Nat := 0
  /-- Its deviation. -/
  deviation : Float := 0
  /-- The bytes of its message. -/
  message : ByteArray := .empty
  /-- The numbers of its vertices, faces and edges. -/
  runs : List Nat := [0, 0, 0]

/-- A scene file as raw fields, written in the layout of `docs/design/cad-scene-format.md`. -/
structure Raw where
  /-- The first eight bytes. -/
  magic : ByteArray := "CADSCENE".toUTF8
  /-- The version. -/
  version : Nat := 4
  /-- The label of the scene. -/
  label : Nat := 0
  /-- The box: the three smallest coordinates, then the three largest. -/
  box : List Float := [-10, -10, -10, 10, 10, 10]
  /-- The deviation. -/
  deviation : Float := 0
  /-- The numbers of the vertex table, six per vertex. -/
  vertices : List Float := []
  /-- The vertex count written, when not the table's count. -/
  vertexCount : Option Nat := none
  /-- The face count written, when not the faces' count. -/
  faceCount : Option Nat := none
  /-- The edge count written, when not the edges' count. -/
  edgeCount : Option Nat := none
  /-- The message length written, when not the message's size. -/
  messageLen : Option Nat := none
  /-- The faces. -/
  faces : List RawFace := []
  /-- The edges. -/
  edges : List RawEdge := []
  /-- The bodies. -/
  bodies : List RawBody := []
  /-- The count written for the bodies, when not theirs. -/
  bodyCount : Option Nat := none
  /-- The bytes of the message. -/
  message : ByteArray := .empty
  /-- Bytes after the message. -/
  extra : ByteArray := .empty

/-- The bytes of `r`. -/
def Raw.bytes (r : Raw) : ByteArray := Id.run do
  let mut out := r.magic
  out := le (le out 4 r.version) 4 r.label
  for x in r.box do out := f64 out x
  out := f64 out r.deviation
  out := le out 4 (r.vertexCount.getD (r.vertices.length / 6))
  out := le out 4 (r.faceCount.getD r.faces.length)
  out := le out 4 (r.edgeCount.getD r.edges.length)
  out := le out 4 (r.messageLen.getD r.message.size)
  for x in r.vertices do out := f64 out x
  for f in r.faces do
    out := le (le out 4 f.id) 1 f.label
    out := le out 4 (f.surfaceLen.getD f.surface.size) ++ f.surface
    out := le out 4 (f.tagCount.getD f.tags.length)
    for t in f.tags do out := le out 4 (f.tagLen.getD t.size) ++ t
    out := le out 4 (f.count.getD (f.indices.length / 3))
    for i in f.indices do out := le out 4 i
  for e in r.edges do
    out := le (le (le out 4 e.id) 1 e.label) 1 e.flag
    out := le (le out 1 (e.faceCount.getD e.faces.length)) 4 e.nth
    for i in e.faces do out := le out 4 i
    out := le out 4 (e.count.getD (e.coords.length / 3))
    for x in e.coords do out := f64 out x
  out := le out 4 (r.bodyCount.getD r.bodies.length)
  for b in r.bodies do
    out := le out 4 (b.nameLen.getD b.name.size) ++ b.name
    out := le (le (le out 4 b.color) 8 b.key.1) 8 b.key.2
    out := f64 (le (le out 1 b.state) 4 b.divisions) b.deviation
    out := le out 4 b.message.size ++ b.message
    for n in b.runs do out := le out 4 n
  return out ++ r.message ++ r.extra

/-- A scene as raw fields. -/
def rawOf (s : Scene) : Raw :=
  { box := [s.box.lo.x, s.box.lo.y, s.box.lo.z, s.box.hi.x, s.box.hi.y, s.box.hi.z]
    deviation := s.deviation
    vertices := s.vertices.data.toList
    faces := s.faces.toList.map fun f =>
      { id := f.id.toNat, label := f.label.toByte.toNat, surface := f.surface.toUTF8
        tags := f.tags.toList.map (·.toUTF8), indices := f.triangles.toList.map (·.toNat) }
    edges := s.edges.toList.map fun e =>
      { id := e.id.toNat, label := e.label.toByte.toNat, flag := if e.steady then 1 else 0
        nth := e.nth.toNat, faces := e.faces.toList.map (·.toNat), coords := e.points.data.toList }
    bodies := s.bodies.toList.map fun b =>
      { name := b.name.toUTF8, color := (b.color.map (·.toNat)).getD 0xFFFFFFFF
        key := (b.key.1.toNat, b.key.2.toNat)
        state := match b.state with
          | .drawn => 0
          | .kept => 1
          | .pending => 2
          | .failed => 3
        divisions := b.divisions.toNat, deviation := b.deviation, message := b.message.toUTF8
        runs := [b.vertices, b.faces, b.edges] }
    message := s.message.toUTF8 }

/-! ## The base of the refusals -/

/-- The face of `base`: one triangle over its three vertices. -/
def baseFace : RawFace := { id := 1, indices := [0, 1, 2] }

/-- The edge of `base`: two points. -/
def baseEdge : RawEdge := { id := 1, coords := [0, 0, 0, 1, 0, 0] }

/-- A valid file: three vertices in the box from -10 to 10, one face of one triangle, one edge of
two points, the deviation 0, and the message `ok`. Its layout: the deviation at 64; the vertices
at 88, 136 and 184; the face at 232 (label 236, length of the kind of its surface 237, count of tags
241, count 245, indices 249, 253, 257); the edge at 261 (label 265, steady 266, count of faces 267,
place 268, count 272, points 276 and 300); the count of the bodies at 324; the message at
328; 330 bytes. A face with one tag has
its length at 245 and its text at 249. -/
def base : Raw where
  vertices := [0, 0, 0, 0, 0, 1,  1, 0, 0, 0, 0, 1,  0, 1, 0, 0, 0, 1]
  faces := [baseFace]
  edges := [baseEdge]
  message := "ok".toUTF8

/-- The face of `base` with a tag of 36 bytes. An edge of fewer than two points is shorter than the
smallest edge the header's check counts on; the tag makes up for that, so that the file passes the
header's check and the edge's own check is the one that fails. The edge's count of points is then
at 312. -/
def padded : RawFace := { baseFace with tags := ["abcdefghijklmnopqrstuvwxyz0123456789".toUTF8] }

/-- The bytes of `a`, the character of code point `n`, then `b`. -/
def aWith (n : Nat) : ByteArray := ("a".push (Char.ofNat n) ++ "b").toUTF8

/-- The not-a-number double. -/
def nan : Float := 0 / 0

/-- The positive infinity. -/
def inf : Float := 1 / 0

/-- One refusal case: what it is, the file, the caps of the decode, and the refusal expected. -/
abbrev Case := String × ByteArray × Caps × Refusal

/-- A case of `r`'s bytes under the default caps. -/
def one (what : String) (r : Raw) (want : Refusal) : Case := (what, r.bytes, {}, want)

/-- The case of a face whose tag holds the character of code point `n` between `a` and `b`, named
`what`: refused at the tag, offset 249. -/
def tagCase (what : String) (n : Nat) : Case :=
  one s!"a tag with {what}" { base with faces := [{ baseFace with tags := [aWith n] }] }
    (.refusedChar 249 n)

/-- The refusals of the header and of the counts, each with the file that trips exactly its check
and the refusal expected. -/
def headerRefusals : List Case :=
  let b := base.bytes
  [ ("a file over the size cap", b, { fileBytes := 329 }, .tooLarge 330 329),
    ("a file of five bytes", b.extract 0 5, {}, .truncated 0 8),
    ("a header cut inside the box", b.extract 0 40, {}, .truncated 40 8),
    ("a header cut inside the deviation", b.extract 0 70, {}, .truncated 64 8),
    ("a valid header with a truncated body", b.extract 0 200, {}, .pastEnd 88 .body 230 112),
    ("a record cut inside its fixed fields",
      ({ faces := [{ id := 1, tags := ["abcd".toUTF8] }] } : Raw).bytes.extract 0 111, {},
      .truncated 109 4),
    one "another magic" { base with magic := "CADSCENX".toUTF8 } .badMagic,
    one "version 1" { base with version := 1 } (.unknownVersion 1),
    one "version 2" { base with version := 2 } (.unknownVersion 2),
    one "version 3" { base with version := 3 } (.unknownVersion 3),
    one "version 5" { base with version := 5 } (.unknownVersion 5),
    one "version 0" { base with version := 0 } (.unknownVersion 0),
    one "a scene that calls itself exact" { base with label := 1 } (.sceneLabel 1),
    one "a box that is not a number" { base with box := [nan, -10, -10, 10, 10, 10] }
      (.notFinite 16),
    one "a box that ends before it starts on x" { base with box := [11, -10, -10, 10, 10, 10] }
      (.invertedBox 0),
    one "a box that ends before it starts on y" { base with box := [-10, 11, -10, 10, 10, 10] }
      (.invertedBox 1),
    one "a box that ends before it starts on z" { base with box := [-10, -10, 11, 10, 10, 10] }
      (.invertedBox 2),
    one "a deviation that is not a number" { base with deviation := nan } (.notFinite 64),
    one "an infinite deviation" { base with deviation := inf } (.notFinite 64),
    one "a negative deviation" { base with deviation := -0.5 } (.negativeDeviation 64),
    one "the smallest negative deviation" { base with deviation := -tiny } (.negativeDeviation 64),
    one "a deviation of negative zero" { base with deviation := negZero } (.negativeDeviation 64),
    one "more vertices than the cap" { base with vertexCount := some (maxVertices + 1) }
      (.overCap .vertices (maxVertices + 1) maxVertices),
    one "more faces than the cap" { base with faceCount := some (maxFaces + 1) }
      (.overCap .faces (maxFaces + 1) maxFaces),
    one "more edges than the cap" { base with edgeCount := some (maxEdges + 1) }
      (.overCap .edges (maxEdges + 1) maxEdges),
    one "a message longer than the cap" { base with messageLen := some (maxMessageBytes + 1) }
      (.overCap .messageBytes (maxMessageBytes + 1) maxMessageBytes),
    one "counts that need more bytes than the file has" { base with vertexCount := some 1000 }
      (.pastEnd 88 .body (48 * 1000 + 17 + 63 + 4 + 2) 242),
    one "a message length past the end" { base with messageLen := some 3 }
      (.pastEnd 328 .messageBytes 3 2),
    one "a message with an escape sequence" { base with message := "a\x1b[2J".toUTF8 }
      (.refusedChar 328 0x1B),
    one "a message that reverses the text after it" { base with message := "a\u202Eb".toUTF8 }
      (.refusedChar 328 0x202E),
    one "a message with a NUL" { base with message := ⟨#[0x61, 0]⟩ } (.refusedChar 328 0),
    one "a message with a delete" { base with message := ⟨#[0x61, 0x7F]⟩ } (.refusedChar 328 0x7F),
    one "a message with a C1 control" { base with message := "a\u0085".toUTF8 }
      (.refusedChar 328 0x85),
    one "a message with a directional isolate" { base with message := "a\u2066b".toUTF8 }
      (.refusedChar 328 0x2066),
    one "a message with a left-to-right mark" { base with message := aWith 0x200E }
      (.refusedChar 328 0x200E),
    one "a message with a line separator" { base with message := aWith 0x2028 }
      (.refusedChar 328 0x2028),
    one "a message with a zero width space" { base with message := aWith 0x200B }
      (.refusedChar 328 0x200B),
    one "a message with a byte order mark" { base with message := aWith 0xFEFF }
      (.refusedChar 328 0xFEFF),
    one "a message with a reserved default-ignorable code point"
      { base with message := aWith 0xFFF0 } (.refusedChar 328 0xFFF0),
    one "a message with a musical symbol format control" { base with message := aWith 0x1D173 }
      (.refusedChar 328 0x1D173),
    one "a message with a reserved code point of the tag block"
      { base with message := aWith 0xE0080 } (.refusedChar 328 0xE0080),
    one "a message with the Braille pattern blank" { base with message := aWith 0x2800 }
      (.refusedChar 328 0x2800),
    one "a message with an object replacement character" { base with message := aWith 0xFFFC }
      (.refusedChar 328 0xFFFC),
    one "a message with an overlong UTF-8 form" { base with message := ⟨#[0x61, 0xC0, 0xAF]⟩ }
      (.badUtf8 328),
    one "a message with an encoded surrogate" { base with message := ⟨#[0xED, 0xA0, 0x80]⟩ }
      (.badUtf8 328),
    one "a message past U+10FFFF" { base with message := ⟨#[0xF4, 0x90, 0x80, 0x80]⟩ }
      (.badUtf8 328),
    one "a message cut inside a character" { base with message := ⟨#[0x61, 0xE2, 0x88]⟩ }
      (.badUtf8 328),
    one "a vertex count of 2^32 - 1" { base with vertexCount := some (2 ^ 32 - 1) }
      (.overCap .vertices (2 ^ 32 - 1) maxVertices),
    one "a face count of 2^32 - 1" { base with faceCount := some (2 ^ 32 - 1) }
      (.overCap .faces (2 ^ 32 - 1) maxFaces),
    one "an edge count of 2^32 - 1" { base with edgeCount := some (2 ^ 32 - 1) }
      (.overCap .edges (2 ^ 32 - 1) maxEdges),
    one "a message length of 2^32 - 1" { base with messageLen := some (2 ^ 32 - 1) }
      (.overCap .messageBytes (2 ^ 32 - 1) maxMessageBytes),
    one "all four counts at their caps, in a small file"
      { base with vertexCount := some maxVertices, faceCount := some maxFaces,
                  edgeCount := some maxEdges, messageLen := some maxMessageBytes }
      (.pastEnd 88 .body (48 * maxVertices + 17 * maxFaces + 63 * maxEdges + 4 +
        maxMessageBytes) 242),
    one "a byte after the message" { base with extra := ⟨#[0]⟩ } (.trailing 330 331) ]

/-- The refusals of the vertices, faces and edges, each with the file that trips exactly its check
and the refusal expected. -/
def recordRefusals : List Case :=
  [ one "an infinite vertex position"
      { base with vertices := [0, 0, 0, 0, 0, 1,  1, inf, 0, 0, 0, 1,  0, 1, 0, 0, 0, 1] }
      (.notFinite 144),
    one "an infinite normal"
      { base with vertices := [0, 0, 0, 0, 0, -inf,  1, 0, 0, 0, 0, 1,  0, 1, 0, 0, 0, 1] }
      (.notFinite 128),
    one "an edge point that is not a number"
      { base with edges := [{ baseEdge with coords := [0, 0, 0, nan, 0, 0] }] } (.notFinite 300),
    one "a face with more triangles than the cap"
      { base with faces := [{ baseFace with count := some (maxTriangles + 1) }] }
      (.overCap .triangles (maxTriangles + 1) maxTriangles),
    ("two faces under the cap of triangles each and over it together",
      { base with faces := [baseFace, { baseFace with id := 2 }] }.bytes, { triangles := 1 },
      .overCap .triangles 2 1),
    one "an edge with more points than the cap"
      { base with edges := [{ baseEdge with count := some (maxPoints + 1) }] }
      (.overCap .points (maxPoints + 1) maxPoints),
    ("two edges under the cap of points each and over it together",
      { base with edges := [baseEdge, { baseEdge with id := 2 }] }.bytes, { points := 3 },
      .overCap .points 4 3),
    one "a tag longer than the cap"
      { base with faces := [{ baseFace with tags := [("".pushn 'a' (maxTagBytes + 1)).toUTF8] }] }
      (.overCap .tagBytes (maxTagBytes + 1) maxTagBytes),
    one "a triangle count past the end"
      { base with faces := [{ baseFace with count := some 100 }] }
      (.pastEnd 249 .triangles 1200 81),
    one "a point count past the end"
      { base with edges := [{ baseEdge with count := some 50 }] } (.pastEnd 276 .points 1200 54),
    one "a tag length past the end"
      { base with faces := [{ baseFace with tags := [.empty], tagLen := some 200 }] }
      (.pastEnd 249 .tagBytes 200 85),
    one "a face with more tags than the cap"
      { base with faces := [{ baseFace with tags := List.replicate (maxFaceTags + 1) .empty }] }
      (.overCap .tags (maxFaceTags + 1) maxFaceTags),
    one "a tag count of 2^32 - 1"
      { base with faces := [{ baseFace with tagCount := some (2 ^ 32 - 1) }] }
      (.overCap .tags (2 ^ 32 - 1) maxFaceTags),
    one "a kind of surface longer than the cap"
      { base with faces := [{ baseFace with
          surface := ("".pushn 'a' (maxSurfaceBytes + 1)).toUTF8 }] }
      (.overCap .surfaceBytes (maxSurfaceBytes + 1) maxSurfaceBytes),
    ("a kind of surface past the end",
      ({ faces := [{ id := 1, surfaceLen := some 17 }] } : Raw).bytes, {},
      .pastEnd 97 .surfaceBytes 17 16),
    one "a kind of surface with an escape sequence"
      { base with faces := [{ baseFace with surface := "a\x1b".toUTF8 }] } (.refusedChar 241 0x1B),
    one "a kind of surface with a line feed"
      { base with faces := [{ baseFace with surface := "a\nb".toUTF8 }] } (.refusedChar 241 0x0A),
    one "a kind of surface that is not UTF-8"
      { base with faces := [{ baseFace with surface := ⟨#[0xFF]⟩ }] } (.badUtf8 241),
    one "a refused character in the second tag of a face"
      { base with faces := [{ baseFace with tags := ["a".toUTF8, "\t".toUTF8] }] }
      (.refusedChar 254 0x09),
    one "an edge of more faces than the cap"
      { base with edges := [{ baseEdge with faceCount := some (maxEdgeFaces + 1) }] }
      (.overCap .edgeFaces (maxEdgeFaces + 1) maxEdgeFaces),
    one "an edge of a face past the list"
      { base with edges := [{ baseEdge with faces := [1] }] } (.badFace 272 1 1),
    one "an edge of the face 2^32 - 1"
      { base with edges := [{ baseEdge with faces := [2 ^ 32 - 1] }] }
      (.badFace 272 (2 ^ 32 - 1) 1),
    one "an edge that names a face twice"
      { base with edges := [{ baseEdge with faces := [0, 0] }] } (.faceOrder 276),
    one "an edge whose faces are out of order"
      { base with faces := [baseFace, { baseFace with id := 2 }]
                  edges := [{ baseEdge with faces := [1, 0] }] } (.faceOrder 305),
    one "a vertex outside the box"
      { base with vertices := [0, 0, 0, 0, 0, 1,  1, 0, 0, 0, 0, 1,  11, 1, 0, 0, 0, 1] }
      (.outsideBox 184),
    one "an edge point outside the box"
      { base with edges := [{ baseEdge with coords := [0, 0, 10.5, 1, 0, 0] }] } (.outsideBox 276),
    one "two faces with one identifier"
      { base with faces := [{ baseFace with id := 7 }, { baseFace with id := 7 }] }
      (.duplicateId .faces 7),
    one "two edges with one identifier"
      { base with edges := [{ baseEdge with id := 3 }, { baseEdge with id := 3 }] }
      (.duplicateId .edges 3),
    one "a face label that is no label" { base with faces := [{ baseFace with label := 2 }] }
      (.badLabel 236 2),
    one "an edge label that is no label" { base with edges := [{ baseEdge with label := 255 }] }
      (.badLabel 265 255),
    one "a steady byte that is neither 0 nor 1"
      { base with edges := [{ baseEdge with flag := 2 }] } (.badFlag 266 2),
    one "a tag that is not UTF-8"
      { base with faces := [{ baseFace with tags := [⟨#[0xFF]⟩] }] } (.badUtf8 249),
    one "a triangle count of 2^32 - 1"
      { base with faces := [{ baseFace with count := some (2 ^ 32 - 1) }] }
      (.overCap .triangles (2 ^ 32 - 1) maxTriangles),
    one "a point count of 2^32 - 1"
      { base with edges := [{ baseEdge with count := some (2 ^ 32 - 1) }] }
      (.overCap .points (2 ^ 32 - 1) maxPoints),
    one "a tag length of 2^32 - 1"
      { base with faces := [{ baseFace with tags := [.empty], tagLen := some (2 ^ 32 - 1) }] }
      (.overCap .tagBytes (2 ^ 32 - 1) maxTagBytes),
    one "a tag with a tab" { base with faces := [{ baseFace with tags := ["a\tb".toUTF8] }] }
      (.refusedChar 249 0x09),
    tagCase "a C1 control" 0x9B,
    one "a tag with a line feed" { base with faces := [{ baseFace with tags := ["a\nb".toUTF8] }] }
      (.refusedChar 249 0x0A),
    tagCase "a right-to-left override" 0x202E,
    tagCase "a directional isolate" 0x2067,
    tagCase "a right-to-left mark" 0x200F,
    tagCase "an Arabic letter mark" 0x61C,
    tagCase "a line separator" 0x2028,
    tagCase "a paragraph separator" 0x2029,
    tagCase "a zero width space" 0x200B,
    tagCase "a zero width joiner" 0x200D,
    tagCase "a byte order mark" 0xFEFF,
    tagCase "a soft hyphen" 0xAD,
    tagCase "a variation selector" 0xFE0F,
    tagCase "a Hangul filler" 0x3164,
    tagCase "a tag character" 0xE0041,
    tagCase "the reserved default-ignorable U+2065" 0x2065,
    tagCase "a reserved default-ignorable specials code point" 0xFFF0,
    tagCase "a shorthand format control" 0x1BCA0,
    tagCase "a musical symbol format control" 0x1D173,
    tagCase "a reserved code point of the tag block" 0xE0080,
    tagCase "a reserved default-ignorable code point past the variation selectors" 0xE01F0,
    tagCase "the Braille pattern blank" 0x2800,
    tagCase "an interlinear annotation anchor" 0xFFF9,
    tagCase "an object replacement character" 0xFFFC,
    tagCase "the first private-use character" 0xE000,
    tagCase "a private-use character that macOS draws as nothing" 0xF860,
    tagCase "the last private-use character of the first plane" 0xF8FF,
    tagCase "a private-use character of plane 15" 0xF0000,
    tagCase "the last private-use character of plane 16" 0x10FFFD,
    tagCase "the first noncharacter of the block U+FDD0" 0xFDD0,
    tagCase "the last noncharacter of the block U+FDD0" 0xFDEF,
    tagCase "the noncharacter U+FFFE" 0xFFFE,
    tagCase "the noncharacter U+1FFFF" 0x1FFFF,
    tagCase "the noncharacter U+10FFFF" 0x10FFFF,
    one "an index past the vertex table"
      { base with faces := [{ baseFace with indices := [0, 1, 3] }] } (.badIndex 257 3 3),
    one "an edge of one point"
      { base with faces := [padded], edges := [{ baseEdge with coords := [0, 0, 0] }] }
      (.shortEdge 312 1),
    one "an edge of no point"
      { base with faces := [padded], edges := [{ baseEdge with coords := [] }] }
      (.shortEdge 312 0) ]

/-- The body that has all of `base`. -/
def whole : RawBody := { name := "a".toUTF8, runs := [3, 1, 1] }

/-- `base` with the bodies `bs`. The first body starts at 328: the length of its name; the name `a`
of `whole` is at 332, its color at 333, its state at 353, its deviation at 358. -/
def ofBodies (bs : List RawBody) : Raw := { base with bodies := bs }

/-- The refusals of the bodies, each with the file that trips exactly its check. -/
def bodyRefusals : List Case :=
  let empty : RawBody := { name := "b".toUTF8, state := 2 }
  [ one "a count of bodies over the cap" { base with bodyCount := some (maxBodies + 1) }
      (.overCap .bodies (maxBodies + 1) maxBodies),
    one "a count of bodies past the end" { base with bodyCount := some 1 }
      (.pastEnd 328 .bodies 53 2),
    one "a name of a body longer than the cap"
      (ofBodies [{ whole with name := ("".pushn 'a' (maxBodyNameBytes + 1)).toUTF8 }])
      (.overCap .bodyNameBytes (maxBodyNameBytes + 1) maxBodyNameBytes),
    one "a name of a body with a line feed" (ofBodies [{ whole with name := "a\nb".toUTF8 }])
      (.refusedChar 332 0x0A),
    one "a name of a body that is not UTF-8" (ofBodies [{ whole with name := ⟨#[0xFF]⟩ }])
      (.badUtf8 332),
    one "a color past white" (ofBodies [{ whole with color := 0x1000000 }])
      (.badColor 333 0x1000000),
    one "a state with no meaning" (ofBodies [{ whole with state := 4 }]) (.badState 353 4),
    one "a deviation of a body that is negative" (ofBodies [{ whole with deviation := -1 }])
      (.negativeDeviation 358),
    one "a deviation of a body that is not a number" (ofBodies [{ whole with deviation := nan }])
      (.notFinite 358),
    one "a message of a body with an escape sequence"
      (ofBodies [{ whole with message := "\x1b".toUTF8 }]) (.refusedChar 370 0x1B),
    one "two bodies with one name" (ofBodies [whole, { empty with name := "a".toUTF8 }])
      (.duplicateName 1),
    one "a body to come with vertices" (ofBodies [whole, { empty with runs := [1, 0, 0] }])
      (.bodyGeometry 1),
    one "bodies with fewer vertices than the scene" (ofBodies [{ whole with runs := [2, 1, 1] }])
      (.bodyRuns .vertices 2 3),
    one "bodies with more faces than the scene" (ofBodies [{ whole with runs := [3, 2, 1] }])
      (.bodyRuns .faces 2 1),
    one "bodies with fewer edges than the scene" (ofBodies [{ whole with runs := [3, 1, 0] }])
      (.bodyRuns .edges 0 1),
    one "a count of faces of a body of 2^32 - 1"
      (ofBodies [{ whole with runs := [3, 2 ^ 32 - 1, 1] }]) (.bodyRuns .faces (2 ^ 32 - 1) 1),
    one "a face with a vertex of another body"
      (ofBodies [{ whole with runs := [2, 1, 1] }, { whole with name := "b".toUTF8,
                                                                runs := [1, 0, 0] }])
      (.otherBody 0),
    one "an edge of a face of another body"
      { base with edges := [{ baseEdge with faces := [0] }], bodies := [
        { whole with runs := [3, 1, 0] }, { whole with name := "b".toUTF8, runs := [0, 0, 1] }] }
      (.otherBody 1) ]

/-- The scenes `encodeChecked` refuses before it writes them: a flat array that is not a whole
number of records, or an edge of more faces than its count holds. -/
def uneven : List (String × Scene × Refusal) :=
  [("a vertex table of seven numbers", { vertices := fa [0, 0, 0, 0, 0, 1, 0] },
      .uneven .vertices 7),
    ("a face of four indices", { square with faces := #[{ id := 1, triangles := #[0, 1, 2, 3] }] },
      .uneven .triangles 4),
    ("an edge of five numbers",
      { square with edges := #[{ id := 1, points := fa [0, 0, 0, 1, 1] }] }, .uneven .points 5),
    ("an edge of more faces than the cap",
      { square with edges := #[{ id := 1, faces := Array.replicate 300 0,
                                 points := fa [0, 0, 0, 1, 1, 0] }] },
      .overCap .edgeFaces 300 maxEdgeFaces)]

/-! ## The checks -/

/-- The folder of the golden files of version 4. -/
def goldenDir : System.FilePath := "tests" / "fixtures" / "cadview" / "version-4"

/-- The folder of the golden files of version `v`, which the decoder of version 4 refuses. -/
def oldGoldenDir (v : Nat) : System.FilePath := "tests" / "fixtures" / "cadview" / s!"version-{v}"

/-- The golden files: their names and the scenes whose bytes they hold. -/
def goldens : List (String × Scene) := [("square.scene", square), ("extremes.scene", extremes),
  ("bodies.scene", bodies)]

/-- What `decode` gives, as text for a failure line. -/
def shown (r : Except Refusal Scene) : String :=
  match r with
  | .ok _ => "accepted"
  | .error e => s!"refused: {repr e}"

/-- The round trip of one sample scene `s`, named `what`. -/
def roundTrip (check : Check) (what : String) (s : Scene) : IO Unit := do
  match encodeChecked s with
  | .error e => check s!"cad scene: {what} is written" false (repr e).pretty
  | .ok b =>
    check s!"cad scene: {what} takes {encodedSize s} bytes" (b.size == encodedSize s) s!"{b.size}"
    check s!"cad scene: the second writer agrees with encode on {what}"
      ((rawOf s).bytes == b) s!"{(rawOf s).bytes.size} bytes against {b.size}"
    match decode b with
    | .error e => check s!"cad scene: {what} reads back" false (repr e).pretty
    | .ok t =>
      check s!"cad scene: {what} reads back field by field" (sameScene s t) "a field differs"
      check s!"cad scene: {what} reads back to the same bytes" (encode t == b) "bytes differ"

/-- The checks of one golden file `name` against the scene `s`. -/
def golden (check : Check) (name : String) (s : Scene) : IO Unit := do
  match ← (IO.FS.readBinFile (goldenDir / name)).toBaseIO with
  | .error e => check s!"cad scene: the golden file {name} is read" false (toString e)
  | .ok g =>
    check s!"cad scene: encode writes the golden file {name}" (encode s == g)
      s!"{(encode s).size} bytes against {g.size}"
    let back := decode g
    check s!"cad scene: the golden file {name} reads as its scene"
      (match back with | .ok t => sameScene s t | .error _ => false) (shown back)

/-- The checks of one golden file `name` of version `v`: it is read, and refused as of that
version. -/
def oldGolden (check : Check) (v : Nat) (name : String) : IO Unit := do
  match ← (IO.FS.readBinFile (oldGoldenDir v / name)).toBaseIO with
  | .error e =>
    check s!"cad scene: the golden file {name} of version {v} is read" false (toString e)
  | .ok g =>
    let back := decode g
    check s!"cad scene: the golden file {name} of version {v} is refused as of version {v}"
      (match back with | .error e => e == .unknownVersion v | .ok _ => false)
      (shown back)

/-- The joiners and variation selectors that the message may hold although the editor flags them as
invisible, written here from the design note: U+200C, U+200D and U+FE00 to U+FE0F. -/
def messageMayHold (n : Nat) : Bool := n == 0x200C || n == 0x200D || (0xFE00 ≤ n && n ≤ 0xFE0F)

/-- Whether `n` is a private-use code point or a noncharacter, written here from the design note:
U+E000 to U+F8FF, U+F0000 to U+FFFFD, U+100000 to U+10FFFD, U+FDD0 to U+FDEF, and U+xFFFE and
U+xFFFF of each plane. -/
def privateOrNoncharNote (n : Nat) : Bool :=
  (0xE000 ≤ n && n ≤ 0xF8FF) || (0xF0000 ≤ n && n ≤ 0xFFFFD) || (0x100000 ≤ n && n ≤ 0x10FFFD) ||
    (0xFDD0 ≤ n && n ≤ 0xFDEF) || n &&& 0xFFFF == 0xFFFE || n &&& 0xFFFF == 0xFFFF

/-- The text rule of the scene format against IDEiL's own classes of characters that show as
nothing, over every code point: those the editor flags (`Ideil.Core.Invisible.kind?`), the
default-ignorable ones (`Ideil.Core.Invisible.defaultIgnorable`) and those the fonts draw as an
empty glyph (`Ideil.Core.Invisible.blankGlyph`). A tag refuses exactly the controls, these
characters, and the private-use code points and noncharacters (`privateOrNoncharNote`); the
message refuses the controls and these characters less a line feed, a tab and `messageMayHold`.
The package cannot import IDEiL, so it restates the classes; this check keeps the lists equal. -/
def textRuleAgrees (check : Check) : IO Unit := do
  let mut tagBad : Option Nat := none
  let mut messageBad : Option Nat := none
  for n in [0:0x110000] do
    if 0xD800 ≤ n && n ≤ 0xDFFF then continue
    let c := Char.ofNat n
    let control := n < 0x20 || (0x7F ≤ n && n ≤ 0x9F)
    let flagged := (Ideil.Core.Invisible.kind? c).isSome ||
      Ideil.Core.Invisible.defaultIgnorable c || Ideil.Core.Invisible.blankGlyph c
    let tagOk := !control && !flagged && !privateOrNoncharNote n
    let messageOk := n == 0x0A || n == 0x09 || (!control && (!flagged || messageMayHold n))
    if tagBad.isNone && textCharOk false c != tagOk then tagBad := some n
    if messageBad.isNone && textCharOk true c != messageOk then messageBad := some n
  check "cad scene: a tag refuses exactly the controls, the characters of IDEiL's three classes, \
      private-use code points and noncharacters"
    tagBad.isNone s!"first code point that differs: {tagBad}"
  check "cad scene: the message refuses the controls and the characters of IDEiL's three \
      classes, less a line feed, a tab, joiners and selectors"
    messageBad.isNone s!"first code point that differs: {messageBad}"

/-- Runs the checks of this module, reporting each through `check`. -/
def run (check : Check) : IO Unit := do
  for (what, s) in samples do
    roundTrip check what s
  for (name, s) in goldens do
    golden check name s
  for v in [1, 2, 3] do
    -- (only version 4 has bodies)
    for (name, _) in goldens.take 2 do
      oldGolden check v name
  let start := (encode square).extract 0 16
  check "cad scene: a file starts with the magic, version 4 and the label 0"
    (start == "CADSCENE".toUTF8 ++ ⟨#[4, 0, 0, 0, 0, 0, 0, 0]⟩) s!"{start}"
  let dev := (encode square).extract 64 72
  check "cad scene: the deviation follows the box, at offset 64"
    (dev == ⟨#[0, 0, 0, 0, 0, 0, 0x50, 0x3F]⟩) s!"{dev}"
  check "cad scene: a positive deviation states a bound, and 0 states none"
    (square.bound? == some 0.0009765625 && ({} : Scene).bound? == none) ""
  let b := base.bytes
  check "cad scene: the base of the refusals is 330 bytes and valid"
    (b.size == 330 && (decode b).toBool) (shown (decode b))
  let smallest : Raw := { base with deviation := tiny }
  check "cad scene: the smallest positive deviation is accepted" (decode smallest.bytes).toBool
    (shown (decode smallest.bytes))
  let privateMessage : Raw := { base with message := aWith 0xF860 }
  check "cad scene: the message may hold a private-use character"
    (decode privateMessage.bytes).toBool (shown (decode privateMessage.bytes))
  let unassigned : Raw := { base with faces := [{ baseFace with tags := [aWith 0x0E00] }] }
  check "cad scene: a tag may hold an unassigned code point, a look-alike the note names"
    (decode unassigned.bytes).toBool (shown (decode unassigned.bytes))
  let shared : Raw :=
    { base with faces := [{ baseFace with id := 3 }], edges := [{ baseEdge with id := 3 }] }
  check "cad scene: a face and an edge may share an identifier" (decode shared.bytes).toBool
    (shown (decode shared.bytes))
  for (what, bytes, caps, want) in headerRefusals ++ recordRefusals ++ bodyRefusals do
    let got := decode bytes caps
    check s!"cad scene: {what} is refused"
      (match got with | .error e => e == want | .ok _ => false)
      s!"{shown got}, expected {repr want}"
  let emoji : Raw := { base with message := ("a" ++ String.ofList ([0x1F468, 0x200D, 0x1F469,
    0x2764, 0xFE0F, 0x200C].map Char.ofNat)).toUTF8 }
  check "cad scene: a message may hold the joiners and variation selectors of emoji"
    (decode emoji.bytes).toBool (shown (decode emoji.bytes))
  textRuleAgrees check
  for (what, s, want) in uneven do
    let got := encodeChecked s
    check s!"cad scene: {what} is not written"
      (match got with | .error e => e == want | .ok _ => false) s!"expected {repr want}"
  check "cad scene: the tight box of the square is its box" (sameBox square.tightBox square.box)
    s!"{repr square.tightBox}"
  check "cad scene: the tight box of the empty scene is the origin"
    (sameBox ({} : Scene).tightBox {}) s!"{repr ({} : Scene).tightBox}"
  check "cad scene: the scene's label is approximate" (square.label == .approximate) ""
  check "cad scene: label bytes read back"
    ([Label.approximate, .exact].all fun l => Label.ofByte? l.toByte == some l) ""
  check "cad scene: a full vertex table fits the file cap"
    (headerBytes + vertexBytes * maxVertices ≤ maxFileBytes) ""

end LeanTests.CadScene
