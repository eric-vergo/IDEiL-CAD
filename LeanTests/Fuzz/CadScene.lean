/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView.Scene
import LeanTests.CadScene
import LeanTests.Fuzz.Harness

/-!
# Fuzz targets: the CAD scene file

A scene file is written by the CAD worker, which runs the code of the opened folder, so the GUI
reads it as untrusted input (`CadView.Scene.decode`, `docs/design/cad-scene-format.md`).

* `cad-scene-decode`: the decoder is total on any bytes: the encodings of generated scenes, the
  same with random mutations (bytes replaced, deleted, inserted, repeated, the end cut, a count
  of the header or any 4 bytes set to a large number), and random bytes behind a valid start of a
  header. What it accepts is well formed by an independent statement of the rules (`wellFormed`),
  and canonical: encoding the decoded scene gives back exactly the input, so no byte is ignored.
* `cad-scene-roundtrip`: a generated valid scene is written by `encodeChecked`, and `decode` gives
  back the same scene field by field (numbers by their bits) and the same bytes.

The generated scenes take their numbers from a pool of edge cases (both zeros, the smallest
subnormal, the largest finite double and its negative) or from raw bits that are finite, their
texts from an alphabet with characters outside ASCII, a line feed and a tab, their deviation from
the same numbers with the sign cleared, and their box is the tight box of their points. The inputs
of `cad-scene-decode` also put, now and then, a character that the text rule refuses into a text.
-/

namespace LeanTests.Fuzz.CadScene

open CadView CadView.Scene
open LeanTests.Fuzz
open LeanTests.CadScene (sameScene negZero tiny huge)

/-- The numbers a generated scene is made of, edge cases first. -/
private def pool : Array Float := #[0, negZero, 1, -1, 0.5, -2.75, tiny, -tiny, huge, -huge, 1e300]

/-- A finite number from the input: one of `pool`, or eight raw bytes when they are finite. -/
private def number : StateM Reader Float := do
  let k ← Reader.below (pool.size + 1)
  if h : k < pool.size then return pool[k]
  let mut bits : UInt64 := 0
  for _ in [0:8] do
    bits := (bits <<< 8) ||| (← Reader.byte).toUInt64
  let x := Float.ofBits bits
  return if x.isFinite then x else 0

/-- Characters that the text rule refuses in a tag, the message or both: an escape, a C1
control, direction controls, separators of lines and paragraphs, characters that show as nothing
(default-ignorable ones and ones drawn as an empty glyph among them), a joiner and a variation
selector (which only the message may hold), and a private-use character and a noncharacter
(which only the message may hold). -/
private def refusedPool : Array Char :=
  #[0x1B, 0x85, 0x202E, 0x2067, 0x200F, 0x61C, 0x2028, 0x2029, 0x200B, 0xFEFF, 0xAD, 0x200D,
    0xFE0F, 0xE0041, 0x2065, 0xFFF0, 0x1D173, 0xE0080, 0x2800, 0xFFFC, 0xF860, 0xFFFF].map
      Char.ofNat

/-- A short text from an alphabet with characters outside ASCII; with `lines`, also a line feed
and a tab (which only the message may hold). With `wild`, about one character in 32 is taken from
`refusedPool` instead, so that the decoder meets every class of the text rule. -/
private def textOf (lines wild : Bool) : StateM Reader String := do
  let alpha := if lines then "ab ∀→é\n\t".toList.toArray else "ab-_.∂→é".toList.toArray
  let n ← Reader.below 8
  let mut s := ""
  for _ in [0:n] do
    if wild && (← Reader.below 32) == 0 then
      s := s.push (refusedPool[(← Reader.below refusedPool.size)]!)
    else
      s := s.push (alpha[(← Reader.below alpha.size)]!)
  return s

/-- The places of at most two of `n` faces, in increasing order. -/
private def facesOf (n : Nat) : StateM Reader (Array UInt32) := do
  if n == 0 then return #[]
  let a ← Reader.below n
  let b ← Reader.below (n + 1)
  if b == n then return #[]
  return if a == b then #[a.toUInt32] else #[(min a b).toUInt32, (max a b).toUInt32]

/-- The bodies of a scene of `nv` vertices, `nf` faces and `ne` edges: none, or one that has all of
them among at most three that have none. The names differ by the letter that each starts with. -/
private def bodiesOf (wild : Bool) (nv nf ne : Nat) : StateM Reader (Array Body) := do
  let n ← Reader.below 5
  if n == 0 then return #[]
  let own ← Reader.below n
  let mut out := #[]
  for i in [0:n] do
    let name := (Char.ofNat (97 + i)).toString ++ (← textOf false wild)
    let color ← match ← Reader.below 3 with
      | 0 => pure none
      | 1 => pure (some 0xFFFFFF)
      | _ => pure (some (← Reader.byte).toUInt32)
    let key := ((← Reader.byte).toUInt64, (← Reader.byte).toUInt64)
    let divisions := (← Reader.byte).toUInt32
    let deviation := Float.ofBits ((← number).toBits &&& 0x7FFFFFFFFFFFFFFF)
    let message ← textOf true wild
    let state := #[BodyState.kept, .pending, .failed, .drawn][(← Reader.below 4)]!
    let b : Body := { name, color, key, state, divisions, deviation, message }
    out := out.push <| if i != own then b else
      { b with state := .drawn, vertices := nv, faces := nf, edges := ne }
  return out

/-- A valid scene from the input's bytes: at most 7 vertices, 3 faces of at most 3 triangles,
3 edges of 2 to 5 points, unique identifiers, edges of at most two faces, at most 4 bodies (`bodiesOf`), a deviation of 0 or more,
and the tight box of its points. With `wild`, its texts may hold characters that the text rule
refuses (`textOf`), so the scene may not be valid. -/
def sceneOf (wild : Bool := false) : StateM Reader Scene := do
  let nv ← Reader.below 8
  let mut vertices : Array Float := #[]
  for _ in [0:6 * nv] do
    vertices := vertices.push (← number)
  let mut faces : Array Face := #[]
  for i in [0:(← Reader.below 4)] do
    let n ← if nv == 0 then pure 0 else Reader.below 4
    let mut triangles : Array UInt32 := #[]
    for _ in [0:3 * n] do
      triangles := triangles.push (← Reader.below nv).toUInt32
    let label := if (← Reader.below 2) == 0 then Label.approximate else .exact
    let id := (i * 256 + (← Reader.byte)).toUInt32
    let surface ← textOf false wild
    let mut tags : Array String := #[]
    for _ in [0:(← Reader.below 3)] do
      tags := tags.push (← textOf false wild)
    faces := faces.push { id, tags, surface, label, triangles }
  let mut edges : Array Edge := #[]
  for i in [0:(← Reader.below 4)] do
    let n := 2 + (← Reader.below 4)
    let mut points : Array Float := #[]
    for _ in [0:3 * n] do
      points := points.push (← number)
    let label := if (← Reader.below 2) == 0 then Label.approximate else .exact
    let id := (i * 256 + (← Reader.byte)).toUInt32
    let meet ← facesOf faces.size
    let nth := (← Reader.byte).toUInt32
    let steady := (← Reader.below 2) == 0
    edges := edges.push { id, faces := meet, nth, steady, label, points := ⟨points⟩ }
  let deviation := Float.ofBits ((← number).toBits &&& 0x7FFFFFFFFFFFFFFF)
  let message ← textOf true wild
  let bodies ← bodiesOf wild nv faces.size edges.size
  let s : Scene := { deviation, vertices := ⟨vertices⟩, faces, edges, bodies, message }
  return { s with box := s.tightBox }

/-- `b` with the four bytes at `i` set to `v`, least significant first (as far as `b` goes). -/
private def setU32 (b : ByteArray) (i v : Nat) : ByteArray := Id.run do
  let mut b := b
  for k in [0:4] do
    if i + k < b.size then b := b.set! (i + k) (v / 256 ^ k % 256).toUInt8
  return b

/-- Inputs of the decoder: an encoded scene as it is, mutated, or with a count set to a large
number; or random bytes behind the magic, version 4 and the label 0. -/
private def decodeInput : Gen ByteArray := do
  let params ← Gen.bytesOver allBytes 300
  let b := (Reader.run params (sceneOf true)).encode
  match ← Gen.below 6 with
  | 0 => return b
  | 1 | 2 => Gen.mutate b
  | 3 =>
    let big := #[2 ^ 32 - 1, 2 ^ 31, maxVertices, maxVertices + 1, 1000000, 65537]
    return setU32 b (72 + 4 * (← Gen.below 4)) (← Gen.pick big)
  | 4 => return setU32 b (← Gen.below (b.size + 1)) (← Gen.below (2 ^ 32))
  | _ => return magic ++ ⟨#[4, 0, 0, 0, 0, 0, 0, 0]⟩ ++ (← Gen.bytesOver allBytes 200)

/-- Whether the points `xs` (three numbers each) are finite and lie in `box`, compared on each
axis as the design note says (not through `Box.contains`). -/
private def pointsIn (box : Box) (xs : Array Float) : Bool :=
  (List.range (xs.size / 3)).all fun i =>
    let (x, y, z) := (xs[3 * i]!, xs[3 * i + 1]!, xs[3 * i + 2]!)
    x.isFinite && y.isFinite && z.isFinite && box.lo.x ≤ x && x ≤ box.hi.x && box.lo.y ≤ y &&
      y ≤ box.hi.y && box.lo.z ≤ z && z ≤ box.hi.z

/-- Whether `ids` has no identifier twice, by a quadratic comparison (the scenes here are small). -/
private def distinct (ids : Array UInt32) : Bool :=
  (List.range ids.size).all fun i => (List.range i).all fun j => ids[i]! != ids[j]!

/-- The code points the text rule of the design note refuses in a tag and in the message alike,
above the C0 controls, as closed ranges. -/
private def refusedRanges : List (Nat × Nat) :=
  [(0x7F, 0x9F), (0x61C, 0x61C), (0x200E, 0x200F), (0x202A, 0x202E), (0x2066, 0x2069),
    (0x2028, 0x2029)]

/-- The code points that show as nothing or as an empty glyph, from the design note: refused in a
tag, and in the message except `messageRanges`. -/
private def invisibleRanges : List (Nat × Nat) :=
  [(0xAD, 0xAD), (0x34F, 0x34F), (0x115F, 0x1160), (0x17B4, 0x17B5), (0x180B, 0x180F),
    (0x200B, 0x200D), (0x2060, 0x206F), (0x2800, 0x2800), (0x3164, 0x3164), (0xFE00, 0xFE0F),
    (0xFEFF, 0xFEFF), (0xFFA0, 0xFFA0), (0xFFF0, 0xFFFC), (0x1BCA0, 0x1BCA3), (0x1D173, 0x1D17A),
    (0xE0000, 0xE0FFF)]

/-- The joiners and variation selectors the message may hold. -/
private def messageRanges : List (Nat × Nat) := [(0x200C, 0x200D), (0xFE00, 0xFE0F)]

/-- The private-use code points and the noncharacters U+FDD0 to U+FDEF, from the design note:
refused in a tag, as are the noncharacters U+xFFFE and U+xFFFF of each plane (`charOk`). -/
private def privateRanges : List (Nat × Nat) :=
  [(0xE000, 0xF8FF), (0xF0000, 0xFFFFD), (0x100000, 0x10FFFD), (0xFDD0, 0xFDEF)]

/-- Whether a tag (`lines` false) or the message may hold `c`, written from the design note
rather than from `textCharOk`. -/
private def charOk (lines : Bool) (c : Char) : Bool :=
  let n := c.toNat
  let inAny (rs : List (Nat × Nat)) : Bool := rs.any fun (a, z) => a ≤ n && n ≤ z
  if n < 0x20 then lines && (n == 0x0A || n == 0x09)
  else !inAny refusedRanges && (!inAny invisibleRanges || (lines && inAny messageRanges)) &&
    (lines || !(inAny privateRanges || n % 65536 == 0xFFFE || n % 65536 == 0xFFFF))

/-- Whether a text passes the rule of tags (`lines` false) or of the message, within `cap` bytes. -/
private def textOk (lines : Bool) (cap : Nat) (s : String) : Bool :=
  s.utf8ByteSize ≤ cap && s.toList.all (charOk lines)

/-- The rules of the bodies of a scene, written from the design note. -/
private def bodiesOk (s : Scene) : Bool :=
  let n := s.bodies.size
  let sum (f : Body → Nat) (k : Nat) : Nat := ((s.bodies.extract 0 k).map f).sum
  n == 0 || (n ≤ maxBodies &&
    (sum (·.vertices) n, sum (·.faces) n, sum (·.edges) n) ==
      (s.vertexCount, s.faces.size, s.edges.size) &&
    (List.range n).all fun i =>
      let b := s.bodies[i]!
      let (v, f, e) := (sum (·.vertices) i, sum (·.faces) i, sum (·.edges) i)
      textOk false maxBodyNameBytes b.name && textOk true maxMessageBytes b.message &&
        ((List.range i).all fun j => s.bodies[j]!.name != b.name) &&
        b.color.all (·.toNat < 2 ^ 24) && b.deviation.isFinite &&
        b.deviation.toBits < 0x8000000000000000 &&
        (b.state == .drawn || (b.vertices, b.faces, b.edges) == (0, 0, 0)) &&
        ((s.faces.extract f (f + b.faces)).all fun x =>
          x.triangles.all fun t => v ≤ t.toNat && t.toNat < v + b.vertices) &&
        ((s.edges.extract e (e + b.edges)).all fun x =>
          x.faces.all fun t => f ≤ t.toNat && t.toNat < f + b.faces))

/-- An independent statement of what a decoded scene must satisfy, written from the design note
rather than from the decoder, and using none of its checks (not `textCharOk`, not
`Box.contains`, not `deviationOk`): finite numbers, a deviation that is 0 or positive and not a
negative zero, every vertex and point in the box, every index below the vertex
count, distinct identifiers among the faces and among the edges, the faces of an edge in increasing
order and below the face count, edges of at least two points, texts within their rules, and every
count within its cap; and bodies with names that differ, colors and deviations with a meaning, geometry
only for those that are drawn, and runs that make up the scene, each face and edge with what its own
body has. -/
def wellFormed (s : Scene) : Bool :=
  let nv := s.vertexCount
  let lo := s.box.lo
  let hi := s.box.hi
  let meet (fs : Array UInt32) : Bool :=
    fs.size ≤ maxEdgeFaces && fs.all (·.toNat < s.faces.size) &&
      (List.range (fs.size - 1)).all fun i => fs[i]! < fs[i + 1]!
  [lo.x, lo.y, lo.z, hi.x, hi.y, hi.z].all (·.isFinite) && lo.x ≤ hi.x && lo.y ≤ hi.y &&
    s.deviation.isFinite && s.deviation.toBits < 0x8000000000000000 &&
    lo.z ≤ hi.z && s.vertices.size % 6 == 0 && nv ≤ maxVertices &&
    (List.range nv).all (fun i =>
      pointsIn s.box #[s.vertices[6 * i]!, s.vertices[6 * i + 1]!, s.vertices[6 * i + 2]!] &&
        [s.vertices[6 * i + 3]!, s.vertices[6 * i + 4]!, s.vertices[6 * i + 5]!].all
          (·.isFinite)) &&
    s.faces.size ≤ maxFaces && distinct (s.faces.map (·.id)) &&
    s.faces.all (fun f => f.triangles.size % 3 == 0 && f.triangles.all (·.toNat < nv) &&
      f.tags.size ≤ maxFaceTags && f.tags.all (textOk false maxTagBytes) &&
      textOk false maxSurfaceBytes f.surface) &&
    s.faces.foldl (fun n f => n + f.triangleCount) 0 ≤ maxTriangles &&
    s.edges.size ≤ maxEdges && distinct (s.edges.map (·.id)) &&
    s.edges.all (fun e => e.points.size % 3 == 0 && e.pointCount ≥ 2 &&
      pointsIn s.box e.points.data && meet e.faces) &&
    s.edges.foldl (fun n e => n + e.pointCount) 0 ≤ maxPoints &&
    textOk true maxMessageBytes s.message && bodiesOk s

/-- The decoder on any bytes (see the module docstring). -/
private def decodeTarget : Target :=
  { name := "cad-scene-decode"
    doc := "CadView.Scene.decode is total; what it accepts is canonical (encode gives the input)"
    gen := decodeInput
    check := fun b => return match decode b with
      | .error _ => none
      | .ok s => firstFail [
          fun _ => expect (wellFormed s) fun _ => "accepted a scene that is not well formed",
          fun _ => expect (encode s == b && (encodeChecked s).toBool) fun _ =>
            s!"accepted {b.size} bytes that encode to {(encode s).size} bytes"]
    reaches := some fun b => (decode b).toBool
    minReachPct := 5 }

/-- The round trip of a generated valid scene (see the module docstring). -/
private def roundTripTarget : Target :=
  .pure "cad-scene-roundtrip" "a generated scene is written and read back field by field"
    (Gen.bytesOver allBytes 300) fun params =>
      let s := Reader.run params sceneOf
      match encodeChecked s with
      | .error e => some s!"a valid scene was refused: {(repr e).pretty}"
      | .ok b => match decode b with
        | .error e => some s!"its bytes were refused: {(repr e).pretty}"
        | .ok t => expect (sameScene s t && encode t == b) fun _ => "a field or a byte differs"

/-- The targets of this module. -/
def targets : List Target := [decodeTarget, roundTripTarget]

end LeanTests.Fuzz.CadScene
