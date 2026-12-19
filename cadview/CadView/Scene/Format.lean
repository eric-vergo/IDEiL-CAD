/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView.Scene.Basic

/-!
# The scene file: its constants, its caps and its text rule

The fixed parts of the binary scene file (the magic, the version, the sizes of the header and of
the records) and the caps that the decoder applies before it allocates anything. A scene file is
input that IDEiL does not control: the CAD worker that writes it runs the code of the opened
folder. Each cap is a named constant whose docstring gives the reason for its value; `Caps`
gathers them, so that a test can lower one.

The byte layout is in `docs/design/cad-scene-format.md`.

## Main definitions

* `CadView.Scene.magic`, `CadView.Scene.version`, `CadView.Scene.headerBytes`.
* `CadView.Scene.Caps`: the caps of a decode, with their default values.
* `CadView.Scene.Quantity`: the things a cap or a length counts.
* `CadView.Scene.textCharOk`: the characters a tag or the message may hold.

## Tags

CAD, scene, binary format, caps
-/

namespace CadView.Scene

/-- The first eight bytes of every scene file: `CADSCENE` in ASCII. -/
def magic : ByteArray := "CADSCENE".toUTF8

/-- The version of the format that this module writes and reads. A file of any other version is
refused. -/
def version : Nat := 1

/-- The size of the header in bytes: the magic (8), the version (4), the label of the scene (4),
the box (6 numbers of 8 bytes), and the counts of vertices, faces and edges and the length of the
message (4 each). The vertex table starts right after it, at an offset that is a multiple of 8. -/
def headerBytes : Nat := 80

/-- The size of one vertex in bytes: six numbers of 8 bytes. -/
def vertexBytes : Nat := 48

/-- The size of one triangle in bytes: three indices of 4 bytes. -/
def triangleBytes : Nat := 12

/-- The size of one point of an edge in bytes: three numbers of 8 bytes. -/
def pointBytes : Nat := 24

/-- The fewest bytes a face can take: the identifier (4), the label (1), the flag of the source
range (1), the length of the tag (4) and the count of triangles (4). -/
def faceMinBytes : Nat := 14

/-- The fewest points of an edge: a polyline needs two ends. -/
def edgeMinPoints : Nat := 2

/-- The fewest bytes an edge can take: the identifier (4), the label (1), the flag of the source
range (1), the length of the tag (4), the count of points (4) and two points. -/
def edgeMinBytes : Nat := 14 + edgeMinPoints * pointBytes

/-- The largest scene file read, in bytes (64 MiB). The decoded scene takes at most about twice
the file's size in memory (an index of 4 bytes is held in 8), so this keeps one scene near the
budget of one picture of an image tab (256 MiB of pixels at most). A file this size holds more
than a million vertices, far more than a part tessellated for a screen needs. -/
def maxFileBytes : Nat := 64 * 1024 * 1024

/-- The most vertices in a scene (2^20). A part tessellated finely enough for a screen has some
tens of thousands; a million leaves a wide margin and fills 48 MiB of the file. -/
def maxVertices : Nat := 1024 * 1024

/-- The most triangles in all faces of a scene together (2^21): a closed mesh has about two
triangles for each vertex, so twice `maxVertices`. -/
def maxTriangles : Nat := 2 * 1024 * 1024

/-- The most faces in a scene (2^16). The boundary of a solid that the kernel computes in seconds
has hundreds of faces, not tens of thousands. -/
def maxFaces : Nat := 65536

/-- The most edges in a scene (2^16), for the same reason as `maxFaces`. -/
def maxEdges : Nat := 65536

/-- The most points in all edges of a scene together (2^20), the same budget as `maxVertices`. -/
def maxPoints : Nat := 1024 * 1024

/-- The longest tag in bytes (256). A lasting name of a face or an edge is a short identifier; at
`maxFaces + maxEdges` parts the tags then take at most 32 MiB, and the file's own size bounds
them first. -/
def maxTagBytes : Nat := 256

/-- The longest message in bytes (64 KiB): a few paragraphs, as the strings of an image manifest. -/
def maxMessageBytes : Nat := 64 * 1024

/-- The largest offset in a source range (256 MiB): IDEiL opens no source file larger than this
(`Ideil.Rt.IO.userFileMax`), so a larger offset cannot be in the file. -/
def maxSourceBytes : Nat := 256 * 1024 * 1024

/-- The caps of one decode. The defaults are the named constants above; a test lowers one to
reach it with a small file. -/
structure Caps where
  /-- The largest file, in bytes. -/
  fileBytes : Nat := maxFileBytes
  /-- The most vertices. -/
  vertices : Nat := maxVertices
  /-- The most triangles, in all faces together. -/
  triangles : Nat := maxTriangles
  /-- The most faces. -/
  faces : Nat := maxFaces
  /-- The most edges. -/
  edges : Nat := maxEdges
  /-- The most points, in all edges together. -/
  points : Nat := maxPoints
  /-- The longest tag, in bytes. -/
  tagBytes : Nat := maxTagBytes
  /-- The longest message, in bytes. -/
  messageBytes : Nat := maxMessageBytes
  /-- The largest offset in a source range. -/
  sourceBytes : Nat := maxSourceBytes
  deriving Repr, Inhabited

/-- What a cap, a count or a length of the file counts. -/
inductive Quantity where
  /-- The bytes of the file. -/
  | fileBytes
  /-- The vertices. -/
  | vertices
  /-- The triangles of all faces. -/
  | triangles
  /-- The faces. -/
  | faces
  /-- The edges. -/
  | edges
  /-- The points of all edges. -/
  | points
  /-- The bytes of a tag. -/
  | tagBytes
  /-- The bytes of the message. -/
  | messageBytes
  /-- The bytes that the counts of the header need after it. -/
  | body
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The quantity in words, for a message. -/
def Quantity.text : Quantity → String
  | .fileBytes => "bytes of the file"
  | .vertices => "vertices"
  | .triangles => "triangles"
  | .faces => "faces"
  | .edges => "edges"
  | .points => "points of edges"
  | .tagBytes => "bytes of a tag"
  | .messageBytes => "bytes of the message"
  | .body => "bytes after the header"

/-- Whether a tag (`lines` false) or the message (`lines` true) may hold the character `c`. Refused
are the control characters (U+0000 to U+001F, U+007F to U+009F), except a line feed and a tab in
the message, and the characters that change the direction of the text around them (U+202A to
U+202E, U+2066 to U+2069), so that a scene cannot send a terminal sequence or reorder the text it
is shown in. -/
def textCharOk (lines : Bool) (c : Char) : Bool :=
  let n := c.toNat
  if n < 0x20 then lines && (n == 0x0A || n == 0x09)
  else if 0x7F ≤ n && n ≤ 0x9F then false
  else !((0x202A ≤ n && n ≤ 0x202E) || (0x2066 ≤ n && n ≤ 0x2069))

end CadView.Scene
