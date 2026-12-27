/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import CadView.Cad.Print.Closed

/-!
# STL files

`stl` writes shells as one binary STL file: a header of 80 bytes, the number of the triangles as a
number of 32 bits, and for each triangle its unit normal and its three corners, twelve numbers of
32 bits in floating point, with two bytes 0 after them. All numbers have their lowest byte first.
The format has no unit, no names and no bodies; the header says millimetres in words. A header
that starts with `solid` would be read as a text file, so none does.

## Tags

CAD, 3D printing, STL
-/

namespace CadView.Cad.Print

open LeanKernel

/-- `b` with the 32 bits of `n` after it, the lowest byte first. -/
@[inline] def push32 (b : ByteArray) (n : UInt32) : ByteArray :=
  (((b.push n.toUInt8).push (n >>> 8).toUInt8).push (n >>> 16).toUInt8).push (n >>> 24).toUInt8

/-- `b` with the 16 bits of `n` after it, the lowest byte first. -/
@[inline] def push16 (b : ByteArray) (n : UInt16) : ByteArray :=
  (b.push n.toUInt8).push (n >>> 8).toUInt8

/-- `b` with the point `p` after it, as three numbers of 32 bits. -/
@[inline] def pushPoint (b : ByteArray) (p : F3) : ByteArray :=
  let w := writtenPoint p
  push32 (push32 (push32 b w.x.toBits) w.y.toBits) w.z.toBits

/-- The length of the header. -/
def stlHeader : Nat := 80

/-- The shells `l` as one binary STL file. -/
def stl (l : Array Shell) : ByteArray := Id.run do
  let count := l.foldl (fun n s => n + s.tris.size) 0
  let words := "Binary STL, millimetres, written by IDEiL-CAD".toUTF8
  let mut b := ByteArray.emptyWithCapacity (stlHeader + 4 + 50 * count) ++ words
  for _ in [b.size:stlHeader] do b := b.push 32
  b := push32 b count.toUInt32
  for s in l do
    for t in s.tris do
      let (p, q, r) := s.corners t
      b := push16 (pushPoint (pushPoint (pushPoint (pushPoint b (Mesh.unit (doubled p q r))) p) q)
        r) 0
  return b

end CadView.Cad.Print
