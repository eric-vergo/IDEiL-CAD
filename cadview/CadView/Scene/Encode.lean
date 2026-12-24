/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView.Scene.Format

/-!
# Writing a scene file

`CadView.Scene.encode` writes a scene in the binary format of version 3, every number in
little-endian byte order and every length before its data (`docs/design/cad-scene-format.md`). It
writes whatever the scene holds; `CadView.Scene.encodeChecked` (in `CadView.Scene.Decode`) writes
only a scene that the decoder reads back.

## Main definitions

* `CadView.Scene.encode`: a scene to its bytes.
* `CadView.Scene.encodedSize`: the size of those bytes.

## Tags

CAD, scene, binary format, encoder
-/

namespace CadView.Scene

/-- `out` with the byte `v` at its end. -/
def putU8 (out : ByteArray) (v : UInt8) : ByteArray := out.push v

/-- `out` with the four bytes of `v` at its end, least significant first. -/
def putU32 (out : ByteArray) (v : UInt32) : ByteArray :=
  out.push v.toUInt8 |>.push (v >>> 8).toUInt8 |>.push (v >>> 16).toUInt8 |>.push (v >>> 24).toUInt8

/-- `out` with the eight bytes of `v` at its end, least significant first. -/
def putU64 (out : ByteArray) (v : UInt64) : ByteArray := Id.run do
  let mut out := out
  for i in [0:8] do
    out := out.push (v >>> (8 * i).toUInt64).toUInt8
  return out

/-- `out` with the IEEE 754 double `x` at its end, its bits unchanged (a negative zero stays
one). -/
def putF64 (out : ByteArray) (x : Float) : ByteArray := putU64 out x.toBits

/-- `out` with the length of the UTF-8 bytes of `s` (4 bytes) and those bytes at its end. -/
def putText (out : ByteArray) (s : String) : ByteArray :=
  let b := s.toUTF8
  putU32 out b.size.toUInt32 ++ b

/-- The size of `s` as `encode` writes it, in bytes. -/
def encodedSize (s : Scene) : Nat :=
  let faceBytes (f : Face) : Nat :=
    faceMinBytes + f.surface.utf8ByteSize + f.tags.foldl (fun n t => n + 4 + t.utf8ByteSize) 0 +
      4 * f.triangles.size
  let edgeBytes (e : Edge) : Nat :=
    edgeMinBytes - edgeMinPoints * pointBytes + 4 * e.faces.size + 8 * e.points.size
  headerBytes + 8 * s.vertices.size
    + s.faces.foldl (fun n f => n + faceBytes f) 0
    + s.edges.foldl (fun n e => n + edgeBytes e) 0
    + 4 + s.bodies.foldl (fun n b => n + bodyMinBytes + b.name.utf8ByteSize +
        b.message.utf8ByteSize) 0
    + s.message.utf8ByteSize

/-- The bytes of `s` in the format of `version`: the header (the magic, the version, the label of
the scene, the box, the deviation, the counts of vertices, faces and edges, the length of the
message), the vertex table, the faces, the edges, the bodies, then the message. The counts are those of the flat
arrays: a vertex table whose size is not a multiple of six, or a list of indices or coordinates
not a multiple of three, or an edge of more than 255 faces, gives a file that the decoder reads
differently or refuses;
`encodeChecked` refuses such a scene before it writes. -/
def encode (s : Scene) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (encodedSize s)
  out := out ++ magic
  out := putU32 out version.toUInt32
  out := putU32 out s.label.toByte.toUInt32
  for x in [s.box.lo.x, s.box.lo.y, s.box.lo.z, s.box.hi.x, s.box.hi.y, s.box.hi.z] do
    out := putF64 out x
  out := putF64 out s.deviation
  out := putU32 out s.vertexCount.toUInt32
  out := putU32 out s.faces.size.toUInt32
  out := putU32 out s.edges.size.toUInt32
  out := putU32 out s.message.utf8ByteSize.toUInt32
  for x in s.vertices do
    out := putF64 out x
  for f in s.faces do
    out := putU32 out f.id
    out := putU8 out f.label.toByte
    out := putText out f.surface
    out := putU32 out f.tags.size.toUInt32
    for t in f.tags do
      out := putText out t
    out := putU32 out f.triangleCount.toUInt32
    for i in f.triangles do
      out := putU32 out i
  for e in s.edges do
    out := putU32 out e.id
    out := putU8 out e.label.toByte
    out := putU8 out (if e.steady then 1 else 0)
    out := putU8 out e.faces.size.toUInt8
    out := putU32 out e.nth
    for i in e.faces do
      out := putU32 out i
    out := putU32 out e.pointCount.toUInt32
    for x in e.points do
      out := putF64 out x
  out := putU32 out s.bodies.size.toUInt32
  for b in s.bodies do
    out := putText out b.name
    out := putU32 out (b.color.getD noColor)
    out := putU64 (putU64 out b.key.1) b.key.2
    out := putU8 out b.state.toByte
    out := putU32 out b.divisions
    out := putF64 out b.deviation
    out := putText out b.message
    for n in [b.vertices, b.faces, b.edges] do
      out := putU32 out n.toUInt32
  return out ++ s.message.toUTF8

end CadView.Scene
