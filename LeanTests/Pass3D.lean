/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import IdeilGui.Pass3DMeshes
import IdeilGui.Stub
import LeanTests.Support.Check

/-!
# The 3D pass on the stub backend

Run from `LeanTests/StubUnits.lean` (alone: `IDEIL_TEST_UNITS=LeanTests.Pass3D.run`). The commands
of the 3D pass that `IdeilGui.Pass3DMeshes` writes go through the stub backend's `pass3d`, which
logs their bytes and answers them from the model of the C side's checks (`IdeilGui.Pass3D.Model`).
The checks read the commands back from the logged bytes:

* the first frame of a view uploads its mesh and draws it, and every command is done;
* a second frame with only the camera changed sends one draw and no mesh;
* a view let go frees its mesh, and a draw of a freed mesh is refused;
* past the caps (meshes, bytes) the least recently used meshes are freed before the upload, a mesh
  over the cap of one mesh is not sent, and an evicted mesh is uploaded again when it is needed;
* a draw with marked runs (`Pass3D.Span`) reads back as it was sent, a change of the marks alone
  sends one draw and no mesh, and spans that do not fit the mesh are refused;
* without the pass every upload and draw is answered unavailable;
* after a failure (the pass unavailable, an upload refused, a mesh over the cap of one mesh, a key
  too long, a draw refused just after its upload) later frames send no mesh and would make none,
  until the key is let go; a draw refused for a mesh that the C side no longer holds uploads it
  once more;
* the matrices put the 8 corners of a block where a projection by hand puts them, orthographic
  (seen from two sides) and perspective;
* a part at `10 ^ 9` whose features are `10 ^ -3` apart keeps them apart after the recentering, and
  they merge without it.

The pixels on the GPU are checked by the test program `ideil-pass3d-test`
(`LeanTests/Pass3DGpu.lean`).
-/

namespace LeanTests.Pass3D

open IdeilGui IdeilGui.Pass3D IdeilGui.Pass3DCamera IdeilGui.Pass3DMeshes
open LeanTests.Support (Check)

/-- The bytes of the hex digits `s` (two a byte), or none. -/
def unhex (s : String) : Option ByteArray := do
  let cs := s.toList.toArray
  if cs.size % 2 != 0 then none
  let digit (c : Char) : Option Nat :=
    if c.isDigit then some (c.toNat - '0'.toNat)
    else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10) else none
  let mut out := ByteArray.emptyWithCapacity (cs.size / 2)
  for i in [0:cs.size / 2] do
    out := out.push (16 * (← digit cs[2 * i]!) + (← digit cs[2 * i + 1]!)).toUInt8
  return out

/-- The commands of the last `3d` line of the stub's log, read back from its bytes. -/
def lastSent (r : Stub.Rec) : IO (Option (Array Cmd)) := do
  let some l := (← r.log.get).reverse.find? (·.startsWith "3d ") | return none
  return (unhex (l.drop 3).toString).bind decode

/-- A stub backend whose model of the C side has the 3D target 7, the target of these checks. -/
def newStub : IO Stub.Rec := do
  let r ← Stub.new 80 24
  r.gpuRef.modify ({ · with targets := #[7] })
  return r

/-- A small mesh: one triangle and one edge, its first coordinate `k`. -/
def small (k : Float) : Mesh :=
  Mesh.ofFloats ⟨0, 0, 0⟩ #[k, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1] #[0, 1, 2]
    #[#[0, 0, 0, 1, 0, 0]]

/-- The box and camera of the residency checks. -/
def testBox : Bounds := ⟨⟨-1, -1, -1⟩, ⟨1, 1, 1⟩⟩

/-- An orthographic camera on the box `testBox`, its scale `s`. -/
def testCam (s : Float) : Camera :=
  { target := ⟨0, 0, 0⟩, dir := ⟨0, 0, -1⟩, up := ⟨0, 1, 0⟩, scale := s }

/-- The style of the residency checks. -/
def testStyle : Style :=
  { clear := 0, face := 0xC0C0C0FF, edge := 0xFF, hidden := 0, width := 0x40000000 }

/-- One frame of `key` through the stub's `pass3d`: the commands, their answers and the meshes. -/
def frameOn (r : Stub.Rec) (st : Meshes) (key : String) (m : Mesh) (s : Float := 1)
    (style : Style := testStyle) : IO (Array Cmd × Array Answer × Meshes) := do
  let (cs, st) := st.frame key (fun _ => m) (testCam s) testBox 7 64 64 style
  let codes ← (Stub.backend r).pass3d (encode cs)
  let as := answers cs.size codes
  return (cs, as, st.answer cs as)

/-- The ids of the frees among `cs`. -/
def frees (cs : Array Cmd) : Array UInt32 := cs.filterMap fun | .free i => some i | _ => none

/-- The ids of the uploads among `cs`. -/
def uploads (cs : Array Cmd) : Array UInt32 := cs.filterMap fun | .upload i _ => some i | _ => none

/-- After a failure, later frames send no mesh and make none. -/
def failures (check : Check) : IO Unit := do
  -- the pass unavailable: the first frame fails the key, the next sends nothing
  let r ← newStub
  r.gpuRef.modify ({ · with ready := false })
  let (_, _, s1) ← frameOn r {} "part" (small 0)
  let (c2, _, s2) ← frameOn r s1 "part" (small 0)
  check "pass3d: without the pass a second frame sends no upload and would make no mesh"
    (c2.isEmpty && s2.failure? "part" == some .unavailable && !s2.needsMesh "part")
    s!"{repr c2} {repr (s2.failure? "part")}"
  -- an upload refused (an index past the vertex count)
  let r ← newStub
  let bad : Mesh := { small 0 with tris := #[⟨0, 1, 9⟩] }
  let (c3, a3, s3) ← frameOn r {} "bad" bad
  let (c4, _, s4) ← frameOn r s3 "bad" bad
  check "pass3d: after a refused upload a second frame sends no upload and would make no mesh"
    (uploads c3 == #[1] && a3 == #[.refused, .refused] && c4.isEmpty &&
      s4.failure? "bad" == some .refused && !s4.needsMesh "bad") s!"{repr a3} {repr c4}"
  -- a mesh over the cap of one mesh: refused before it is sent, and not made again
  let big : Mesh := { small 0 with segs := Array.replicate (meshMaxBytes / 4 + 1) 0 }
  let (c5, _, s5) ← frameOn r s4 "huge" big
  check "pass3d: a mesh over the cap of one mesh is not sent, and fails its key"
    (c5.isEmpty && s5.failure? "huge" == some .refused && !s5.needsMesh "huge" &&
      s5.idOf "huge" == none) s!"{repr (s5.failure? "huge")}"
  let long := String.ofList (List.replicate 256 'k')
  let (c6, _, s6) ← frameOn r s5 long (small 0)
  check "pass3d: a key over 255 bytes sends nothing and fails" (c6.isEmpty &&
    s6.failure? long == some .refused && !s6.needsMesh long) ""
  -- a release forgets the failure: the key is tried again
  let (_, s7) := s6.release "bad"
  check "pass3d: a failed key let go is tried again at its next frame"
    (s7.needsMesh "bad" && s7.failure? "bad" == none && s7.failure? "huge" == some .refused) ""
  -- a draw refused just after its upload (an edge width that is not a number) fails the key, and
  -- its mesh is freed at the next frame
  let r ← newStub
  let nanStyle := { testStyle with width := (0.0 / 0.0 : Float).toFloat32.toBits }
  let (c8, a8, s8) ← frameOn r {} "part" (small 0) (style := nanStyle)
  let (c9, a9, s9) ← frameOn r s8 "part" (small 0) (style := nanStyle)
  check "pass3d: a draw refused just after its upload fails the key; the next frame frees the mesh \
    and sends nothing else" (a8 == #[.done, .refused] && c9 == #[.free (uploads c8)[0]!] &&
      a9 == #[.done] && s9.failure? "part" == some .refused) s!"{repr a8} {repr c9}"
  -- the C side lost every mesh (the window closed): the draw is refused once, and the next frame
  -- uploads the mesh again
  let r ← newStub
  let (_, _, t1) ← frameOn r {} "part" (small 0)
  r.gpuRef.modify ({ · with meshes := #[] })
  let (_, b2, t2) ← frameOn r t1 "part" (small 0)
  let (c3', b3, t3) ← frameOn r t2 "part" (small 0)
  let (c4', b4, _) ← frameOn r t3 "part" (small 0)
  check "pass3d: a draw refused for a mesh the C side no longer holds uploads it once more"
    (b2 == #[.refused] && t2.failure? "part" == none && (uploads c3').size == 1 &&
      b3.all (· == .done) && c4'.size == 1 && b4 == #[.done])
    s!"{repr b2} {repr c3'} {repr b3} {repr c4'}"

/-- The marked runs of a draw: their encoding, the residency, and the refusals. -/
def marks (check : Check) : IO Unit := do
  let r ← newStub
  -- two triangles, and two edges with three segments in all
  let m := Mesh.ofFloats ⟨0, 0, 0⟩ #[0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1]
    #[0, 1, 2, 0, 2, 1] #[#[0, 0, 0, 1, 0, 0, 1, 1, 0], #[0, 0, 0, 0, 1, 0]]
  let frameWith (st : Meshes) (faces edges : Array Span) : IO (Array Cmd × Array Answer × Meshes) :=
    do
      let (cs, st) := st.frame "part" (fun _ => m) (testCam 1) testBox 7 64 64 testStyle faces edges
      let as := answers cs.size (← (Stub.backend r).pass3d (encode cs))
      return (cs, as, st.answer cs as)
  let (_, _, st) ← frameWith {} #[] #[]
  let orange : UInt32 := 0xD05000FF
  let fs : Array Span := #[⟨0, 1, orange⟩, ⟨1, 1, 0xE07A2EFF⟩]
  let es : Array Span := #[⟨0, 2, orange⟩]
  let (c1, a1, st) ← frameWith st fs es
  let sent ← lastSent r
  check "pass3d marks: a change of the marks alone sends one draw and no mesh"
    (c1.size == 1 && (uploads c1).isEmpty && a1 == #[.done]) s!"{repr c1} {repr a1}"
  check "pass3d marks: the draw reads back from its bytes with its spans, 35 words and 3 a span"
    (sent == some c1 && (encode c1).size == 4 * (35 + 3 * 3) &&
      (c1[0]?.any fun | .draw d => d.faces == fs && d.edges == es | _ => false)) s!"{repr sent}"
  -- a draw cut short inside its spans is not a whole command
  let b := encode c1
  check "pass3d marks: a draw cut short in its spans has no answer"
    ((← (Stub.backend r).pass3d (b.extract 0 (b.size - 4))).isEmpty) ""
  let refused (name : String) (faces edges : Array Span) : IO Unit := do
    let (_, a, _) ← frameWith st faces edges
    check s!"pass3d marks: {name} is refused" (a == #[.refused]) s!"{repr a}"
  refused "a run past the triangles" #[⟨1, 2, orange⟩] #[]
  refused "a run past the segments" #[] #[⟨3, 1, orange⟩]
  refused "a run whose end does not fit a word" #[⟨2, 0xFFFFFFFF, orange⟩] #[]
  refused "a run over the one before it" #[] #[⟨0, 2, orange⟩, ⟨1, 1, orange⟩]
  refused "a run before the one before it" #[⟨1, 1, orange⟩, ⟨0, 1, orange⟩] #[]
  refused "one run more than the most" (Array.replicate (maxSpans + 1) ⟨0, 0, orange⟩) #[]
  let (_, a2, _) ← frameWith st (Array.replicate maxSpans ⟨0, 0, orange⟩) #[]
  check "pass3d marks: the most runs are drawn" (a2 == #[.done]) s!"{repr a2}"

/-- The commands and the residency. -/
def residency (check : Check) : IO Unit := do
  let r ← newStub
  let m := small 0
  let (c1, a1, st) ← frameOn r {} "part" m
  let sent ← lastSent r
  check "pass3d: the first frame uploads the mesh and draws it, read back from the logged bytes"
    (sent == some c1 && uploads c1 == #[1] && c1.size == 2 && a1.all (· == .done))
    s!"{repr c1}, answers {repr a1}"
  check "pass3d: the upload carries the mesh as made" (c1[0]? == some (.upload 1 m))
    s!"{repr (c1[0]?)}"
  let (c2, a2, st) ← frameOn r st "part" m 2
  let clipOf (c : Option Cmd) := match c with | some (.draw d) => some (d.mesh, d.clip) | _ => none
  check "pass3d: a second frame with only the camera changed sends one draw and no mesh"
    (c2.size == 1 && (clipOf c2[0]?).map (·.1) == some (1 : UInt32) &&
      clipOf c2[0]? != clipOf c1[1]? && a2 == #[.done]) s!"{repr c2}"
  let (c3, st) := st.release "part"
  let a3 := answers c3.size (← (Stub.backend r).pass3d (encode c3))
  let (clip, normal) := (testCam 1).matrices testBox 64 64
  let d : Draw := { mesh := 1, target := 7, clip := clip, normal := normal, style := testStyle }
  let a4 := answers 1 (← (Stub.backend r).pass3d (encode #[.draw d]))
  check "pass3d: a view let go frees its mesh, and a draw of it is then refused"
    (c3 == #[.free 1] && a3 == #[.done] && a4 == #[.refused] && st.idOf "part" == none)
    s!"{repr c3} {repr a3} {repr a4}"
  -- the cap on meshes: the ninth view frees the least recently used one first
  let mut st : Meshes := {}
  let r ← newStub
  for i in [0:maxMeshes] do
    let (_, _, st') ← frameOn r st s!"v{i}" (small i.toFloat)
    st := st'
  let (_, _, st') ← frameOn r st "v0" (small 0)
  st := st'
  let (c5, a5, st') ← frameOn r st "v8" (small 8)
  st := st'
  check "pass3d: past the cap on meshes the least recently used one is freed before the upload"
    (frees c5 == #[2] && uploads c5 == #[9] && a5.all (· == .done) && st.idOf "v1" == none &&
      st.idOf "v0" == some 1) s!"{repr (frees c5)} {repr (uploads c5)} {repr a5}"
  let (c6, a6, st') ← frameOn r st "v1" (small 1)
  st := st'
  check "pass3d: an evicted mesh needed again is uploaded again, under a new id"
    (frees c6 == #[3] && uploads c6 == #[10] && a6.all (· == .done)) s!"{repr c6}"
  let model ← r.gpuRef.get
  let (a7, _) := model.run (.upload 11 (small 9))
  check "pass3d: the C side's model refuses a ninth mesh that Lean did not make room for"
    (a7 == .refused && model.meshes.size == maxMeshes) s!"{repr a7} {model.meshes.size}"
  -- the cap on bytes, with a store of small caps
  let m := small 0
  let caps : MaskStore.Store :=
    { maxEntries := maxMeshes, maxBytes := 3 * m.byteSize, maxOne := 2 * m.byteSize, maxKey := 255 }
  let tiny : Meshes := { store := caps }
  let r ← newStub
  let (_, _, s1) ← frameOn r tiny "a" m
  let (_, _, s2) ← frameOn r s1 "b" m
  let (_, _, s3) ← frameOn r s2 "c" m
  let (_, _, s4) ← frameOn r s3 "a" m
  let (c8, _, s5) ← frameOn r s4 "d" m
  check "pass3d: past the cap on bytes the least recently used mesh is freed before the upload"
    (frees c8 == #[2] && uploads c8 == #[4] && s5.store.bytes == 3 * m.byteSize)
    s!"{repr (frees c8)} {repr (uploads c8)} {s5.store.bytes}"
  let big : Mesh := { m with segs := Array.replicate (2 * m.byteSize) 0 }
  let (c9, _, _) ← frameOn r s5 "e" big
  check "pass3d: a mesh over the cap of one mesh is not sent" c9.isEmpty s!"{repr c9}"
  check "pass3d: the residency's caps are the named constants"
    (({} : Meshes).store.maxEntries == maxMeshes && ({} : Meshes).store.maxBytes == capBytes &&
      ({} : Meshes).store.maxOne == meshMaxBytes) ""
  -- without the pass
  let r ← newStub
  r.gpuRef.modify ({ · with ready := false })
  let (_, a10, s6) ← frameOn r {} "part" (small 0)
  check "pass3d: without the pass every upload and draw is answered unavailable, and the mesh is \
    not held" (a10 == #[.unavailable, .unavailable] && s6.idOf "part" == none) s!"{repr a10}"
  failures check
  -- what the stub answers, as the C side does: a draw only into a 3D target, and every whole
  -- command before one that is not
  let r ← newStub
  let (_, _, s7) ← frameOn r {} "part" (small 0)
  let some i := s7.idOf "part" | check "pass3d: the mesh is held" false ""
  let (clip, normal) := (testCam 1).matrices testBox 64 64
  let onto (t : UInt32) : Cmd := .draw { mesh := i, target := t, clip, normal, style := testStyle }
  let a11 := answers 3 (← (Stub.backend r).pass3d (encode #[onto 1, onto 8, onto 7]))
  check "pass3d: the stub refuses a draw into a texture that is not a 3D target (the canvas, a \
    plain texture)" (a11 == #[.refused, .refused, .done]) s!"{repr a11}"
  let cut := encode #[.free 99, .upload 12 (small 1)]
  let codes ← (Stub.backend r).pass3d (cut.extract 0 (cut.size - 4))
  check "pass3d: the stub answers the whole commands before one cut short, as the C side does"
    (answers 2 codes == #[.done, .refused] && codes.size == 1) s!"{codes}"
  check "pass3d: commands without an answer (a backend without the pass) are read as refused"
    (answers 2 #[] == #[.refused, .refused] && answers 2 #[0] == #[.done, .refused]) ""

/-- The point `q` (recentered) through the clip matrix of words `clip`, divided by its w: the
normalized device coordinates. -/
def project (clip : Vector UInt32 16) (q : Vec3) : Vec3 :=
  let m (k : Nat) : Float := (Float32.ofBits (clip.toArray.getD k 0)).toFloat
  let f (x : Float) : Float := x.toFloat32.toFloat
  let row (i : Nat) := m i * f q.x + m (4 + i) * f q.y + m (8 + i) * f q.z + m (12 + i)
  let w := row 3
  ⟨row 0 / w, row 1 / w, row 2 / w⟩

/-- Whether two points are within `1e-5` in each coordinate. -/
def close (a b : Vec3) : Bool :=
  (a.x - b.x).abs < 1e-5 && (a.y - b.y).abs < 1e-5 && (a.z - b.z).abs < 1e-5

/-- The block of the matrix checks: from `(1, 2, 3)` to `(3, 6, 7)`, its center `(2, 4, 5)`, the
radius of its ball 3. -/
def block : Bounds := ⟨⟨1, 2, 3⟩, ⟨3, 6, 7⟩⟩

/-- The 8 corners of `block` less its center: `(±1, ±2, ±2)`. -/
def corners : List Vec3 := Id.run do
  let mut out := []
  for x in [-1.0, 1.0] do
    for y in [-2.0, 2.0] do
      for z in [-2.0, 2.0] do
        out := out ++ [⟨x, y, z⟩]
  return out

/-- The matrices against projections by hand. -/
def matrices (check : Check) : IO Unit := do
  let c := block.center
  -- orthographic, looking down -z, the view 8 high and 8 wide: x / 4, y / 4, depth 0.5 - z / 6
  let front : Camera := { target := c, dir := ⟨0, 0, -1⟩, up := ⟨0, 1, 0⟩, scale := 4 }
  let (clip, _) := front.matrices block 64 64
  let bad := corners.filter fun q => !close (project clip q) ⟨q.x / 4, q.y / 4, 0.5 - q.z / 6⟩
  check "pass3d: the orthographic matrix puts the block's 8 corners where they are by hand"
    bad.isEmpty s!"{repr (bad.map (project clip))}"
  -- orthographic, looking down -x with z up, twice as wide as high: x' = y / 8, y' = z / 4,
  -- depth 0.5 - x / 6
  let side : Camera := { target := c, dir := ⟨-1, 0, 0⟩, up := ⟨0, 0, 1⟩, scale := 4 }
  let (clip, normal) := side.matrices block 128 64
  let bad := corners.filter fun q => !close (project clip q) ⟨q.y / 8, q.z / 4, 0.5 - q.x / 6⟩
  check "pass3d: seen from the side in a wide target, the corners are where they are by hand"
    bad.isEmpty s!"{repr (bad.map (project clip))}"
  let nm (k : Nat) : Float := (Float32.ofBits (normal.toArray.getD k 0)).toFloat
  check "pass3d: the normal matrix turns the scene's x axis toward the viewer"
    ((List.range 9).all fun k => (nm k - #[0, 0, 1, 1, 0, 0, 0, 1, 0][k]!).abs < 1e-6)
    s!"{(List.range 9).map nm}"
  -- perspective of 90 degrees: the eye 4 behind the target, near 1, far 7; a corner at depth
  -- z is 4 - z from the eye: x / (4 - z), y / (4 - z), depth 7 / 6 · (1 - 1 / (4 - z))
  let persp : Camera := { front with perspective := true, fov := 1.5707963267948966 }
  let (clip, _) := persp.matrices block 64 64
  let byHand (q : Vec3) : Vec3 :=
    let d := 4 - q.z
    ⟨q.x / d, q.y / d, 7 / 6 * (1 - 1 / d)⟩
  let bad := corners.filter fun q => !close (project clip q) (byHand q)
  check "pass3d: the perspective matrix puts the block's 8 corners where they are by hand"
    bad.isEmpty s!"{repr (bad.map (project clip))}"
  check "pass3d: the perspective depth runs from 0 at the near plane to 1 at the far one"
    (close (project clip ⟨0, 0, 3⟩) ⟨0, 0, 0⟩ && close (project clip ⟨0, 0, -3⟩) ⟨0, 0, 1⟩)
    s!"{repr (project clip ⟨0, 0, 3⟩)} {repr (project clip ⟨0, 0, -3⟩)}"

/-- A part far from the origin. -/
def farPart (check : Check) : IO Unit := do
  let box : Bounds := ⟨⟨1e9 - 1, -1, -1⟩, ⟨1e9 + 1, 1, 1⟩⟩
  let a : Vec3 := ⟨1e9, 0, 0⟩
  let b : Vec3 := ⟨1e9 + 1e-3, 0, 0⟩
  let n : Vec3 := ⟨0, 0, 1⟩
  let va := vertexAt box.center a n
  let vb := vertexAt box.center b n
  check "pass3d: features 1e-3 apart at 1e9 stay apart after the recentering" (va.x != vb.x)
    s!"{va.x} {vb.x}"
  let wa := vertexAt ⟨0, 0, 0⟩ a n
  let wb := vertexAt ⟨0, 0, 0⟩ b n
  check "pass3d: without the recentering they merge into one 32-bit float" (wa.x == wb.x)
    s!"{wa.x} {wb.x}"
  let cam : Camera := { target := box.center, dir := ⟨0, 0, -1⟩, up := ⟨0, 1, 0⟩, scale := 0.01 }
  let (clip, _) := cam.matrices box 64 64
  let f (v : Vertex) : Vec3 :=
    ⟨(Float32.ofBits v.x).toFloat, (Float32.ofBits v.y).toFloat, (Float32.ofBits v.z).toFloat⟩
  let gap := (project clip (f vb)).x - (project clip (f va)).x
  check "pass3d: on screen they are a tenth of the half-width apart" ((gap - 0.1).abs < 1e-4)
    s!"{gap}"

/-- Runs the checks of this module, reporting each through `check`. -/
def run (check : Check) : IO Unit := do
  residency check
  marks check
  matrices check
  farPart check

end LeanTests.Pass3D
