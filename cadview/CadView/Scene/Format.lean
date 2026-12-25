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
* `CadView.Scene.deviationOk`: the values the deviation of a scene may take.
* `CadView.Scene.Caps`: the caps of a decode, with their default values.
* `CadView.Scene.Quantity`: the things a cap or a length counts.
* `CadView.Scene.textCharOk`: the characters a tag or the message may hold, with the classes it
  refuses (`bidiControl`, `hiddenChar`).

## Tags

CAD, scene, binary format, caps
-/

namespace CadView.Scene

/-- The first eight bytes of every scene file: `CADSCENE` in ASCII. -/
def magic : ByteArray := "CADSCENE".toUTF8

/-- The version of the format that this module writes and reads. A file of any other version is
refused. -/
def version : Nat := 4

/-- The size of the header in bytes: the magic (8), the version (4), the label of the scene (4),
the box (6 numbers of 8 bytes), the deviation (8), and the counts of vertices, faces and edges and
the length of the message (4 each). The vertex table starts right after it, at an offset that is a
multiple of 8. -/
def headerBytes : Nat := 88

/-- The offset of the deviation in the header. -/
def deviationOffset : Nat := 64

/-- Whether `x` may be the deviation of a scene: a finite number whose sign bit is clear, so `0`
or a positive number. A negative zero is refused, so that the deviation `0` has one encoding. -/
def deviationOk (x : Float) : Bool :=
  x.isFinite && x.toBits >>> 63 == 0

/-- The size of one vertex in bytes: six numbers of 8 bytes. -/
def vertexBytes : Nat := 48

/-- The size of one triangle in bytes: three indices of 4 bytes. -/
def triangleBytes : Nat := 12

/-- The size of one point of an edge in bytes: three numbers of 8 bytes. -/
def pointBytes : Nat := 24

/-- The fewest bytes a face can take: the identifier (4), the label (1), the length of the kind of
its surface (4), the count of tags (4) and the count of triangles (4). -/
def faceMinBytes : Nat := 17

/-- The fewest points of an edge: a polyline needs two ends. -/
def edgeMinPoints : Nat := 2

/-- The fewest bytes an edge can take: the identifier (4), the label (1), the byte that says whether
its place is steady (1), the count of its faces (1), its place among the edges between them (4), the
count of points (4) and two points. -/
def edgeMinBytes : Nat := 15 + edgeMinPoints * pointBytes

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

/-- The most tags of a face (32). A face carries a tag for each named part of the recipe around it,
and a part named at more than a few levels is rare. -/
def maxFaceTags : Nat := 32

/-- The longest tag in bytes (256). A name that a user gives a part is a short identifier, and the
size of the file bounds the tags of all faces together. -/
def maxTagBytes : Nat := 256

/-- The longest message in bytes (64 KiB): a few paragraphs, as the strings of an image manifest. -/
def maxMessageBytes : Nat := 64 * 1024

/-- The longest kind of a surface in bytes (32): one of the kernel's few words, such as
`cylinder`. -/
def maxSurfaceBytes : Nat := 32

/-- The most faces that meet in one edge (4). Two faces meet in an edge of a solid as a rule; four
do where two of its parts touch along the edge. -/
def maxEdgeFaces : Nat := 4

/-- The most bodies in a scene (4096): the 3D pass draws at most so many runs of one color. -/
def maxBodies : Nat := 4096

/-- The longest name of a body in bytes (1024). A split adds its own name to that of the body that
it splits, so a name grows with the splits behind it. -/
def maxBodyNameBytes : Nat := 1024

/-- The word for a body without a color of its own. A color is at most `0xFFFFFF`. -/
def noColor : UInt32 := 0xFFFFFFFF

/-- The fewest bytes a body can take: the length of its name (4), its color (4), its key (16), its
state (1), its resolution (4), its deviation (8), the length of its message (4), and the counts of
its vertices, faces and edges (4 each). -/
def bodyMinBytes : Nat := 53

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
  /-- The most tags of one face. -/
  tags : Nat := maxFaceTags
  /-- The longest tag, in bytes. -/
  tagBytes : Nat := maxTagBytes
  /-- The longest message, in bytes. -/
  messageBytes : Nat := maxMessageBytes
  /-- The longest kind of a surface, in bytes. -/
  surfaceBytes : Nat := maxSurfaceBytes
  /-- The most faces that meet in one edge. -/
  edgeFaces : Nat := maxEdgeFaces
  /-- The most bodies. -/
  bodies : Nat := maxBodies
  /-- The longest name of a body, in bytes. -/
  bodyNameBytes : Nat := maxBodyNameBytes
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
  /-- The tags of a face. -/
  | tags
  /-- The bytes of a tag. -/
  | tagBytes
  /-- The bytes of the kind of a surface. -/
  | surfaceBytes
  /-- The faces that meet in an edge. -/
  | edgeFaces
  /-- The bytes of the message. -/
  | messageBytes
  /-- The bodies. -/
  | bodies
  /-- The bytes of the name of a body. -/
  | bodyNameBytes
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
  | .tags => "tags of a face"
  | .tagBytes => "bytes of a tag"
  | .surfaceBytes => "bytes of the kind of a surface"
  | .edgeFaces => "faces of an edge"
  | .messageBytes => "bytes of the message"
  | .bodies => "bodies"
  | .bodyNameBytes => "bytes of the name of a body"
  | .body => "bytes after the header"

/-- Whether the code point `n` changes the order of the text around it: Unicode's `Bidi_Control`
set, U+061C, U+200E, U+200F, U+202A to U+202E and U+2066 to U+2069. -/
def bidiControl (n : Nat) : Bool :=
  n == 0x61C || n == 0x200E || n == 0x200F || (0x202A ≤ n && n ≤ 0x202E) ||
    (0x2066 ≤ n && n ≤ 0x2069)

/-- Whether the code point `n` is one that IDEiL's editor flags as invisible: it shows as nothing
or as an empty glyph, or breaks a line, so that two texts that differ in it can look the same. These
are the soft hyphen U+00AD, U+034F, the Hangul fillers U+115F, U+1160, U+3164 and U+FFA0, U+17B4,
U+17B5, U+180B to U+180F, U+200B to U+200D, the line and paragraph separators U+2028 and U+2029,
U+2060 to U+2064, U+206A to U+206F, the variation selectors U+FE00 to U+FE0F and U+E0100 to
U+E01EF, U+FEFF, and the tag characters U+E0000 to U+E007F. -/
def invisibleChar (n : Nat) : Bool :=
  n == 0xAD || n == 0x34F || n == 0x115F || n == 0x1160 || n == 0x17B4 || n == 0x17B5 ||
    (0x180B ≤ n && n ≤ 0x180F) || (0x200B ≤ n && n ≤ 0x200D) || n == 0x2028 || n == 0x2029 ||
    (0x2060 ≤ n && n ≤ 0x2064) || (0x206A ≤ n && n ≤ 0x206F) || n == 0x3164 ||
    (0xFE00 ≤ n && n ≤ 0xFE0F) || n == 0xFEFF || n == 0xFFA0 || (0xE0000 ≤ n && n ≤ 0xE007F) ||
    (0xE0100 ≤ n && n ≤ 0xE01EF)

/-- Whether the message may hold the code point `n` although `hiddenChar` holds it: the
joiners U+200C and U+200D and the variation selectors U+FE00 to U+FE0F, which the writing of
some scripts and the sequences of emoji need. -/
def messageJoiner (n : Nat) : Bool :=
  n == 0x200C || n == 0x200D || (0xFE00 ≤ n && n ≤ 0xFE0F)

/-- Whether the code point `n` is default-ignorable in Unicode 15.0 (the
`Default_Ignorable_Code_Point` property): U+00AD, U+034F, U+061C, U+115F, U+1160, U+17B4, U+17B5,
U+180B to U+180F, U+200B to U+200F, U+202A to U+202E, U+2060 to U+206F, U+3164, U+FE00 to U+FE0F,
U+FEFF, U+FFA0, U+FFF0 to U+FFF8, U+1BCA0 to U+1BCA3, U+1D173 to U+1D17A and U+E0000 to U+E0FFF.
A text renderer shows such a character as nothing. -/
def defaultIgnorable (n : Nat) : Bool :=
  n == 0xAD || n == 0x34F || n == 0x61C || n == 0x115F || n == 0x1160 || n == 0x17B4 ||
    n == 0x17B5 || (0x180B ≤ n && n ≤ 0x180F) || (0x200B ≤ n && n ≤ 0x200F) ||
    (0x202A ≤ n && n ≤ 0x202E) || (0x2060 ≤ n && n ≤ 0x206F) || n == 0x3164 ||
    (0xFE00 ≤ n && n ≤ 0xFE0F) || n == 0xFEFF || n == 0xFFA0 || (0xFFF0 ≤ n && n ≤ 0xFFF8) ||
    (0x1BCA0 ≤ n && n ≤ 0x1BCA3) || (0x1D173 ≤ n && n ≤ 0x1D17A) || (0xE0000 ≤ n && n ≤ 0xE0FFF)

/-- Whether the code point `n` is an assigned character that the fonts of macOS draw as an empty
glyph although it is not default-ignorable, and that is not a space or a combining mark: U+2800
BRAILLE PATTERN BLANK, the interlinear annotation characters U+FFF9 to U+FFFB and U+FFFC OBJECT
REPLACEMENT CHARACTER. -/
def blankGlyph (n : Nat) : Bool :=
  n == 0x2800 || (0xFFF9 ≤ n && n ≤ 0xFFFC)

/-- Whether the code point `n` is a character of IDEiL's three classes of characters that show as
nothing or as an empty glyph, or break a line: the characters that its editor flags as invisible
(`invisibleChar`), the default-ignorable code points (`defaultIgnorable`) and the characters
that the fonts draw as an empty glyph (`blankGlyph`). -/
def hiddenChar (n : Nat) : Bool :=
  invisibleChar n || defaultIgnorable n || blankGlyph n

/-- Whether the code point `n` is a private-use code point (U+E000 to U+F8FF, U+F0000 to U+FFFFD
and U+100000 to U+10FFFD) or one of the 66 noncharacters (U+FDD0 to U+FDEF, and the last two code
points of each of the 17 planes). A font draws such a code point as a placeholder or as nothing:
on macOS, U+F850 and U+F85F to U+F87F draw as nothing. -/
def privateOrNonchar (n : Nat) : Bool :=
  (0xE000 ≤ n && n ≤ 0xF8FF) || (0xF0000 ≤ n && n ≤ 0xFFFFD) || (0x100000 ≤ n && n ≤ 0x10FFFD) ||
    (0xFDD0 ≤ n && n ≤ 0xFDEF) || n % 0x10000 ≥ 0xFFFE

/-- Whether a tag or the kind of a surface (`lines` false) or the message (`lines` true) may hold
the character `c`. The rule of a tag is also that of the kind.

* Refused in both: the control characters (U+0000 to U+001F, U+007F to U+009F), except a line
  feed and a tab in the message; the characters that change the order of the text around them
  (`bidiControl`); and the line and paragraph separators U+2028 and U+2029.
* Refused in a tag also: every character of `hiddenChar`, and the private-use code points and
  noncharacters (`privateOrNonchar`).
* Refused in the message also: every character of `hiddenChar` except `messageJoiner`.

So a scene cannot send a terminal sequence, break a line of a tag, or reorder the text it is shown
in, and two tags do not differ only by a character of these three classes. Other characters can
still look alike and are allowed: the spaces other than U+0020 (U+00A0, U+2000 to U+200A and
others) show as a blank, a combining mark shows on the character before it, letters of different
scripts can share a shape, and an unassigned code point draws as a placeholder or as nothing (on
macOS, U+0E00, U+FB0F and some others draw as nothing). A display that must tell two tags apart
writes such characters as their code. -/
def textCharOk (lines : Bool) (c : Char) : Bool :=
  let n := c.toNat
  if n < 0x20 then lines && (n == 0x0A || n == 0x09)
  else if n < 0x7F then true
  else if n ≤ 0x9F then false
  else if bidiControl n then false
  else if lines then !hiddenChar n || messageJoiner n
  else !hiddenChar n && !privateOrNonchar n

end CadView.Scene
