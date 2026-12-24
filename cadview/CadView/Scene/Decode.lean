/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView.Scene.Encode

/-!
# Reading a scene file

`CadView.Scene.decode` is a total function from bytes to a scene or the reason why the bytes are
refused. A scene file is input that IDEiL does not control (the CAD worker that writes it runs the
code of the opened folder), so the decoder trusts nothing in it:

* it refuses a file over the cap of its size before it reads anything;
* it reads every field through a bounds check, so a field cut off by the end of the file is a
  refusal, never a read past the end;
* it checks every count and every length against its cap, and then against the bytes that are
  left, before it allocates anything for it: after the header, the counts must fit the file with
  each record at its smallest, and each length must fit what is left at its own place;
* it refuses a number that is not finite, a box whose ends are in the wrong order, a deviation
  that is negative or a negative zero, a vertex or a
  point outside the box, an index past the vertex table, an identifier used twice among the faces
  or among the edges, an edge that names a face past the list of faces or names its faces out of
  order, a label or a flag byte with no meaning, a polyline of fewer than two points, a tag, a kind
  of surface or a message that is not UTF-8 or that holds a character of the classes `textCharOk`
  refuses (controls, direction controls, line separators, characters that show as nothing), an
  unknown version, and any byte after the message;
* of the bodies it refuses a color or a state with no meaning, a name used twice, geometry of a body
  whose state says that there is none, runs that do not make up all vertices, faces and edges, and a
  face or an edge that names a vertex or a face of another body.

The checks run in the order of the file, except the checks for an identifier used twice, which
follow the last face, the last edge and the last body, and the check of the runs of the bodies, which
is the last of all; the first check that fails gives the refusal, with the
offset of the field where that can be said. A file that is accepted is the encoding of what was
read, byte for byte: `encode (decode b) = b` whenever `decode b` succeeds, since the format has
no padding and no field that the decoder skips.

`CadView.Scene.encodeChecked` writes a scene only when the decoder reads it back.

## Main definitions

* `CadView.Scene.Refusal`: why a file is refused.
* `CadView.Scene.decode`: bytes to a scene, under `Caps`.
* `CadView.Scene.encodeChecked`: a scene to bytes that `decode` accepts.

## Tags

CAD, scene, binary format, decoder, hardening
-/

namespace CadView.Scene

/-- Why the decoder refuses a file, or `encodeChecked` a scene. An offset is the position in bytes
from the start of the file of the field that failed. -/
inductive Refusal where
  /-- The file has `size` bytes, more than the cap `cap`. -/
  | tooLarge (size cap : Nat)
  /-- A field of `need` bytes at `offset` runs past the end of the file. -/
  | truncated (offset need : Nat)
  /-- The file does not start with `magic`. -/
  | badMagic
  /-- The file is of format version `version`, which this decoder does not read. -/
  | unknownVersion (version : Nat)
  /-- The label of the scene is `value`; a scene is always approximate (`0`). -/
  | sceneLabel (value : Nat)
  /-- The number at `offset` is not finite: not a number, or an infinity. -/
  | notFinite (offset : Nat)
  /-- The box ends below where it starts on the axis `axis` (0, 1 or 2). -/
  | invertedBox (axis : Nat)
  /-- The deviation of the scene, at `offset`, is negative or a negative zero. -/
  | negativeDeviation (offset : Nat)
  /-- The file asks for `count` of `what`, more than the cap `cap`. -/
  | overCap (what : Quantity) (count cap : Nat)
  /-- The `what` that start at `offset` need `need` bytes, and only `left` are left in the file. -/
  | pastEnd (offset : Nat) (what : Quantity) (need left : Nat)
  /-- The point at `offset` lies outside the box. -/
  | outsideBox (offset : Nat)
  /-- Two of `what` (faces or edges) have the identifier `id`. -/
  | duplicateId (what : Quantity) (id : Nat)
  /-- The label byte at `offset` is `value`, which names no label. -/
  | badLabel (offset value : Nat)
  /-- The byte at `offset` that says whether an edge's place is steady is `value`, neither `0` nor
  `1`. -/
  | badFlag (offset value : Nat)
  /-- The edge names the face `index` at `offset`, and the scene has `faces` faces. -/
  | badFace (offset index faces : Nat)
  /-- The face that the edge names at `offset` does not come after the one named before it. -/
  | faceOrder (offset : Nat)
  /-- The text that starts at `offset` is not UTF-8. -/
  | badUtf8 (offset : Nat)
  /-- The text that starts at `offset` holds the character `code`, which `textCharOk` refuses. -/
  | refusedChar (offset code : Nat)
  /-- The index `index` at `offset` is not below the number of vertices, `vertices`. -/
  | badIndex (offset index vertices : Nat)
  /-- The edge whose count of points is at `offset` has `points` points, fewer than two. -/
  | shortEdge (offset points : Nat)
  /-- The number at `offset` is `value`, which is no color and not `noColor`. -/
  | badColor (offset value : Nat)
  /-- The byte at `offset` that says what the scene has of a body is `value`, which names no
  state. -/
  | badState (offset value : Nat)
  /-- The body `body` (its place) has the name of one before it. -/
  | duplicateName (body : Nat)
  /-- The body `body` has vertices, faces or edges although its state says that there are none. -/
  | bodyGeometry (body : Nat)
  /-- The `what` of the bodies together are `sum`, and the scene has `count`. -/
  | bodyRuns (what : Quantity) (sum count : Nat)
  /-- A face or an edge of the body `body` names a vertex or a face of another one. -/
  | otherBody (body : Nat)
  /-- The scene ends at `offset` and the file has `size` bytes. -/
  | trailing (offset size : Nat)
  /-- A flat array of `what` in the scene has `size` entries, not a whole number of records
  (`encodeChecked` only). -/
  | uneven (what : Quantity) (size : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The refusal in words, for a message. -/
def Refusal.text : Refusal → String
  | .tooLarge size cap => s!"the scene file has {size} bytes, more than the limit of {cap}"
  | .truncated off need => s!"the scene file ends inside a field of {need} bytes at offset {off}"
  | .badMagic => "the file is not a scene file"
  | .unknownVersion v => s!"the scene file is of version {v}; this reader reads version {version}"
  | .sceneLabel v => s!"the scene file gives the scene the label {v}; a scene is always approximate"
  | .notFinite off => s!"the number at offset {off} of the scene file is not finite"
  | .invertedBox axis => s!"the box of the scene ends before it starts on axis {axis}"
  | .negativeDeviation off =>
    s!"the deviation at offset {off} of the scene file is negative or a negative zero"
  | .overCap what n cap => s!"the scene file asks for {n} {what.text}, more than the limit of {cap}"
  | .pastEnd off what need left =>
    s!"the {what.text} at offset {off} of the scene file need {need} bytes, and {left} are left"
  | .outsideBox off => s!"the point at offset {off} of the scene file is outside its box"
  | .duplicateId what id => s!"two {what.text} of the scene file have the identifier {id}"
  | .badLabel off v => s!"the label at offset {off} of the scene file is {v}, which is no label"
  | .badFlag off v => s!"the flag at offset {off} of the scene file is {v}, not 0 or 1"
  | .badFace off i n =>
    s!"the face {i} of an edge at offset {off} of the scene file is past the {n} faces"
  | .faceOrder off =>
    s!"the faces of an edge are not in increasing order at offset {off} of the scene file"
  | .badUtf8 off => s!"the text at offset {off} of the scene file is not UTF-8"
  | .refusedChar off c =>
    let h := (Nat.toDigits 16 c).map Char.toUpper
    s!"the text at offset {off} of the scene file holds the character \
      U+{String.ofList (List.replicate (4 - h.length) '0' ++ h)}, which it may not hold"
  | .badIndex off i n =>
    s!"the index {i} at offset {off} of the scene file is past the {n} vertices"
  | .shortEdge off n => s!"the edge at offset {off} of the scene file has {n} points, fewer than 2"
  | .badColor off v => s!"the color at offset {off} of the scene file is {v}, which is no color"
  | .badState off v =>
    s!"the state of a body at offset {off} of the scene file is {v}, which is no state"
  | .duplicateName i => s!"the body {i} of the scene file has the name of another one"
  | .bodyGeometry i => s!"the body {i} of the scene file has geometry that its state denies"
  | .bodyRuns what sum n =>
    s!"the bodies of the scene file have {sum} {what.text} together, and the scene has {n}"
  | .otherBody i => s!"the body {i} of the scene file names a part of another body"
  | .trailing off size =>
    s!"the scene file has bytes after the scene ends at offset {off} of {size}"
  | .uneven what n => s!"the scene has {n} entries of {what.text}, not a whole number of records"

/-- A reader of the file: the offset it has reached, or the refusal. -/
private abbrev Read := StateT Nat (Except Refusal)

/-- The little-endian 32-bit number of the four bytes at `pos`. -/
private def le32 (b : ByteArray) (pos : Nat) (h : pos + 4 ≤ b.size) : UInt32 :=
  (b[pos]'(by omega)).toUInt32 ||| ((b[pos + 1]'(by omega)).toUInt32 <<< 8)
    ||| ((b[pos + 2]'(by omega)).toUInt32 <<< 16) ||| ((b[pos + 3]'(by omega)).toUInt32 <<< 24)

/-- The little-endian 64-bit number of the eight bytes at `pos`. -/
private def le64 (b : ByteArray) (pos : Nat) (h : pos + 8 ≤ b.size) : UInt64 :=
  (b[pos]'(by omega)).toUInt64 ||| ((b[pos + 1]'(by omega)).toUInt64 <<< 8)
    ||| ((b[pos + 2]'(by omega)).toUInt64 <<< 16) ||| ((b[pos + 3]'(by omega)).toUInt64 <<< 24)
    ||| ((b[pos + 4]'(by omega)).toUInt64 <<< 32) ||| ((b[pos + 5]'(by omega)).toUInt64 <<< 40)
    ||| ((b[pos + 6]'(by omega)).toUInt64 <<< 48) ||| ((b[pos + 7]'(by omega)).toUInt64 <<< 56)

/-- The byte at the reader's offset. -/
private def readU8 (b : ByteArray) : Read UInt8 := fun pos =>
  if h : pos < b.size then .ok (b[pos], pos + 1) else .error (.truncated pos 1)

/-- The 32-bit number at the reader's offset. -/
private def readU32 (b : ByteArray) : Read UInt32 := fun pos =>
  if h : pos + 4 ≤ b.size then .ok (le32 b pos h, pos + 4) else .error (.truncated pos 4)

/-- The finite double at the reader's offset; a number that is not finite is refused. -/
private def readF64 (b : ByteArray) : Read Float := fun pos =>
  if h : pos + 8 ≤ b.size then
    let x := Float.ofBits (le64 b pos h)
    if x.isFinite then .ok (x, pos + 8) else .error (.notFinite pos)
  else .error (.truncated pos 8)

/-- The `len` bytes at the reader's offset as text, `what` naming them for a refusal: UTF-8 whose
every character passes `textCharOk lines`. -/
private def readText (b : ByteArray) (what : Quantity) (lines : Bool) (len : Nat) : Read String :=
  fun pos =>
    let left := b.size - pos
    if len > left then .error (.pastEnd pos what len left)
    else match String.fromUTF8? (b.extract pos (pos + len)) with
      | none => .error (.badUtf8 pos)
      | some s => match s.toList.find? (!textCharOk lines ·) with
        | some c => .error (.refusedChar pos c.toNat)
        | none => .ok (s, pos + len)

/-- A tag or the kind of a surface (`what`): its length (at most `cap` bytes) and its text. -/
private def readName (b : ByteArray) (what : Quantity) (cap : Nat) : Read String := do
  let len := (← readU32 b).toNat
  if len > cap then throw (.overCap what len cap)
  readText b what false len

/-- The tags of a face: their count, then each one. -/
private def readTags (b : ByteArray) (caps : Caps) : Read (Array String) := do
  let n := (← readU32 b).toNat
  if n > caps.tags then throw (.overCap .tags n caps.tags)
  let mut tags := #[]
  for _ in [0:n] do
    tags := tags.push (← readName b .tagBytes caps.tagBytes)
  return tags

/-- A label byte. -/
private def readLabel (b : ByteArray) : Read Label := do
  let pos ← get
  let v ← readU8 b
  match Label.ofByte? v with
  | some l => return l
  | none => throw (.badLabel pos v.toNat)

/-- The byte that says whether the place of an edge is steady. -/
private def readFlag (b : ByteArray) : Read Bool := do
  let pos ← get
  let flag ← readU8 b
  if flag == 0 then return false
  if flag == 1 then return true
  throw (.badFlag pos flag.toNat)

/-- Three finite doubles, a point that must lie in `box`. -/
private def readPoint (b : ByteArray) (box : Box) : Read Vec3 := do
  let pos ← get
  let x ← readF64 b
  let y ← readF64 b
  let z ← readF64 b
  unless box.contains x y z do throw (.outsideBox pos)
  return ⟨x, y, z⟩

/-- A count of `unit` bytes each that starts at the reader's offset: at most `cap` together with the
`used` ones of earlier records, and no more than the bytes that are left after it. -/
private def readCount (b : ByteArray) (what : Quantity) (used cap unit : Nat) : Read Nat := do
  let n := (← readU32 b).toNat
  if used + n > cap then throw (.overCap what (used + n) cap)
  let pos ← get
  let left := b.size - pos
  if unit * n > left then throw (.pastEnd pos what (unit * n) left)
  return n

/-- The first identifier that two of `ids` share, in increasing order of identifiers. -/
private def firstDuplicate (ids : Array UInt32) : Option UInt32 := Id.run do
  let sorted := ids.mergeSort (· ≤ ·)
  for i in [1:sorted.size] do
    if sorted[i]! == sorted[i - 1]! then return some sorted[i]!
  return none

/-- The faces: `count` records over a vertex table of `vertices` vertices. -/
private def readFaces (b : ByteArray) (caps : Caps) (count vertices : Nat) :
    Read (Array Face) := do
  let mut faces := Array.emptyWithCapacity count
  let mut used := 0
  for _ in [0:count] do
    let id ← readU32 b
    let label ← readLabel b
    let surface ← readName b .surfaceBytes caps.surfaceBytes
    let tags ← readTags b caps
    let n ← readCount b .triangles used caps.triangles triangleBytes
    used := used + n
    let mut triangles := Array.emptyWithCapacity (3 * n)
    for _ in [0:3 * n] do
      let pos ← get
      let i ← readU32 b
      if i.toNat ≥ vertices then throw (.badIndex pos i.toNat vertices)
      triangles := triangles.push i
    faces := faces.push { id, tags, surface, label, triangles }
  if let some id := firstDuplicate (faces.map (·.id)) then throw (.duplicateId .faces id.toNat)
  return faces

/-- The places of the `n` faces that meet in an edge: increasing, each below `faces`. -/
private def readEdgeFaces (b : ByteArray) (n faces : Nat) : Read (Array UInt32) := do
  let mut out : Array UInt32 := #[]
  for _ in [0:n] do
    let pos ← get
    let i ← readU32 b
    if i.toNat ≥ faces then throw (.badFace pos i.toNat faces)
    if out.back?.any (i ≤ ·) then throw (.faceOrder pos)
    out := out.push i
  return out

/-- The edges: `count` records whose points lie in `box`, in a scene of `faces` faces. -/
private def readEdges (b : ByteArray) (caps : Caps) (count faces : Nat) (box : Box) :
    Read (Array Edge) := do
  let mut edges := Array.emptyWithCapacity count
  let mut used := 0
  for _ in [0:count] do
    let id ← readU32 b
    let label ← readLabel b
    let steady ← readFlag b
    let k := (← readU8 b).toNat
    if k > caps.edgeFaces then throw (.overCap .edgeFaces k caps.edgeFaces)
    let nth ← readU32 b
    let meet ← readEdgeFaces b k faces
    let pos ← get
    let n ← readCount b .points used caps.points pointBytes
    if n < edgeMinPoints then throw (.shortEdge pos n)
    used := used + n
    let mut points := FloatArray.emptyWithCapacity (3 * n)
    for _ in [0:n] do
      let p ← readPoint b box
      points := points.push p.x |>.push p.y |>.push p.z
    edges := edges.push { id, faces := meet, nth, steady, label, points }
  if let some id := firstDuplicate (edges.map (·.id)) then throw (.duplicateId .edges id.toNat)
  return edges

/-- The little-endian 64-bit number at the reader's offset. -/
private def readU64 (b : ByteArray) : Read UInt64 := fun pos =>
  if h : pos + 8 ≤ b.size then .ok (le64 b pos h, pos + 8) else .error (.truncated pos 8)

/-- A place of `names` whose name an earlier place has too. -/
private def firstSameName (names : Array String) : Option Nat := Id.run do
  let sorted := (names.zipIdx).qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)
  for i in [1:sorted.size] do
    if sorted[i]!.1 == sorted[i - 1]!.1 then return some sorted[i]!.2
  return none

/-- The bodies: their count, then each one. -/
private def readBodies (b : ByteArray) (caps : Caps) : Read (Array Body) := do
  let count ← readCount b .bodies 0 caps.bodies bodyMinBytes
  let mut out := Array.emptyWithCapacity count
  for _ in [0:count] do
    let name ← readName b .bodyNameBytes caps.bodyNameBytes
    let pos ← get
    let c ← readU32 b
    if c > 0xFFFFFF && c != noColor then throw (.badColor pos c.toNat)
    let key := (← readU64 b, ← readU64 b)
    let pos ← get
    let v ← readU8 b
    let some state := BodyState.ofByte? v | throw (.badState pos v.toNat)
    let divisions ← readU32 b
    let pos ← get
    let deviation ← readF64 b
    unless deviationOk deviation do throw (.negativeDeviation pos)
    let len := (← readU32 b).toNat
    if len > caps.messageBytes then throw (.overCap .messageBytes len caps.messageBytes)
    let message ← readText b .messageBytes true len
    let (vertices, faces, edges) :=
      ((← readU32 b).toNat, (← readU32 b).toNat, (← readU32 b).toNat)
    if state != .drawn && vertices + faces + edges != 0 then throw (.bodyGeometry out.size)
    out := out.push { name, color := if c == noColor then none else some c, key, state, divisions,
                      deviation, message, vertices, faces, edges }
  if let some i := firstSameName (out.map (·.name)) then throw (.duplicateName i)
  return out

/-- Checks that the runs of the bodies of `s` make up its vertices, faces and edges, and that each
face and edge names only what its own body has. A scene without bodies passes. -/
private def checkRuns (s : Scene) : Except Refusal Unit := do
  if s.bodies.isEmpty then return
  let sum (f : Body → Nat) : Nat := s.bodies.foldl (fun n b => n + f b) 0
  for (what, n, all) in [(Quantity.vertices, sum (·.vertices), s.vertexCount),
      (.faces, sum (·.faces), s.faces.size), (.edges, sum (·.edges), s.edges.size)] do
    if n != all then throw (.bodyRuns what n all)
  let mut v := 0
  let mut f := 0
  let mut e := 0
  for h : i in [0:s.bodies.size] do
    let b := s.bodies[i]
    for k in [f:f + b.faces] do
      unless s.faces[k]!.triangles.all fun t => v ≤ t.toNat && t.toNat < v + b.vertices do
        throw (.otherBody i)
    for k in [e:e + b.edges] do
      unless s.edges[k]!.faces.all fun t => f ≤ t.toNat && t.toNat < f + b.faces do
        throw (.otherBody i)
    v := v + b.vertices
    f := f + b.faces
    e := e + b.edges

/-- The scene from the start of the file to the end of its message (see the module docstring). -/
private def readScene (b : ByteArray) (caps : Caps) : Read Scene := do
  if b.size < magic.size then throw (.truncated 0 magic.size)
  unless b.extract 0 magic.size == magic do throw .badMagic
  set magic.size
  let v ← readU32 b
  if v.toNat != version then throw (.unknownVersion v.toNat)
  let l ← readU32 b
  if l != 0 then throw (.sceneLabel l.toNat)
  let lo : Vec3 := ⟨← readF64 b, ← readF64 b, ← readF64 b⟩
  let hi : Vec3 := ⟨← readF64 b, ← readF64 b, ← readF64 b⟩
  if lo.x > hi.x then throw (.invertedBox 0)
  if lo.y > hi.y then throw (.invertedBox 1)
  if lo.z > hi.z then throw (.invertedBox 2)
  let box : Box := { lo, hi }
  let deviation ← readF64 b
  unless deviationOk deviation do throw (.negativeDeviation deviationOffset)
  let nv := (← readU32 b).toNat
  let nf := (← readU32 b).toNat
  let ne := (← readU32 b).toNat
  let nm := (← readU32 b).toNat
  if nv > caps.vertices then throw (.overCap .vertices nv caps.vertices)
  if nf > caps.faces then throw (.overCap .faces nf caps.faces)
  if ne > caps.edges then throw (.overCap .edges ne caps.edges)
  if nm > caps.messageBytes then throw (.overCap .messageBytes nm caps.messageBytes)
  let need := vertexBytes * nv + faceMinBytes * nf + edgeMinBytes * ne + 4 + nm
  let left := b.size - headerBytes
  if need > left then throw (.pastEnd headerBytes .body need left)
  let mut vertices := FloatArray.emptyWithCapacity (6 * nv)
  for _ in [0:nv] do
    let p ← readPoint b box
    let n : Vec3 := ⟨← readF64 b, ← readF64 b, ← readF64 b⟩
    vertices := vertices.push p.x |>.push p.y |>.push p.z |>.push n.x |>.push n.y |>.push n.z
  let faces ← readFaces b caps nf nv
  let edges ← readEdges b caps ne nf box
  let bodies ← readBodies b caps
  let message ← readText b .messageBytes true nm
  return { box, deviation, vertices, faces, edges, bodies, message }

/-- The scene in `b`, or why `b` is refused, under the caps `caps` (the module docstring lists the
checks). It never reads past the end of `b`, and it allocates for a count or a length only after
that count or length has passed its cap and fits the bytes left in `b`. -/
def decode (b : ByteArray) (caps : Caps := {}) : Except Refusal Scene := do
  if b.size > caps.fileBytes then throw (.tooLarge b.size caps.fileBytes)
  let (s, pos) ← (readScene b caps).run 0
  if pos != b.size then throw (.trailing pos b.size)
  checkRuns s
  return s

/-- The bytes of `s` (`encode`), only when `decode` reads them back under `caps`: a scene with a
flat array that is not a whole number of records is refused with `Refusal.uneven`, and any other
scene the decoder would refuse with the decoder's refusal. -/
def encodeChecked (s : Scene) (caps : Caps := {}) : Except Refusal ByteArray := do
  if s.vertices.size % 6 != 0 then throw (.uneven .vertices s.vertices.size)
  for f in s.faces do
    if f.triangles.size % 3 != 0 then throw (.uneven .triangles f.triangles.size)
  for e in s.edges do
    if e.points.size % 3 != 0 then throw (.uneven .points e.points.size)
    if e.faces.size > caps.edgeFaces then
      throw (.overCap .edgeFaces e.faces.size caps.edgeFaces)
  let b := s.encode
  let _ ← decode b caps
  return b

end CadView.Scene
