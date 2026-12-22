/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import CadView.Cad.Mesh
import CadView.Scene.Decode
import CadView.Scene.Encode
import IdeilGui.CacheNative
import IdeilGui.Pass3DMeshes
import IdeilGui.Pass3DNative
import IdeilGui.TexCmd
import LeanTests.Support.Check
import LeanTests.Support.CadParts

/-!
# The 3D pass on the GPU

The test program `ideil-pass3d-test`. It draws scenes that it makes with the 3D pass of the Metal
backend (`c/ideil_r_3d.h`), shows the 3D target in a frame of the 2D backend by a quad, as the GUI
does, reads that frame back (`c/ideil_gpu_probe.c`) and checks its pixels. No window is opened and
no input is sent. The checks:

* depth: of two overlapping triangles the nearer one's color shows, in either order in the index
  buffer;
* edges: an edge on a face shows in the edge color; an edge behind a face is blended in the hidden
  color, and not drawn when that color is transparent;
* edges on slanted faces: an edge on a face at 20° or 45° to the view, and one in a valley at 30° or
  45°, also off a pixel center, shows its whole width in the edge color, in a target of 64 and of
  1024 pixels; an edge a little behind the face it lies on (as its rounded points can be) shows; one
  well behind a slanted face does not;
* a second frame of the same draw is the same, pixel for pixel;
* hostile commands (an index past the vertex count, a count past the bytes, an unknown mesh, a
  target that is not a 3D target, a width that is not a number) are refused, draw nothing and do not
  crash;
* shaders that do not compile: the pass says that it is not ready, an upload and a draw are answered
  "unavailable", a free is done, the target keeps its pixels, and a pass started afresh on its own
  shaders draws the frame of before.

With `--measure` it prints the times of the upload and of a frame for meshes of about `10 ^ 4` and
`10 ^ 6` triangles instead. With `--measure-cad` it prints, for the scenes that the tessellator
makes of two sample parts (the plate of `samples/PlateWithHoles.lean` and `spongeInBall 2` of
`samples/Sponge.lean`) at two requested deviations, the time from a new scene's bytes to its first
drawn frame, the frame time while the camera turns, and the GPU memory that the view holds, as the
CAD view draws them (`IdeilGui.CadGpu`). It is not run by the stub suite: it needs macOS and a
Metal device.
-/

namespace LeanTests.Pass3DGpu

open IdeilGui IdeilGui.Pass3D IdeilGui.Pass3DCamera IdeilGui.Pass3DMeshes LeanTests.Support

/-- The backend started without a window (`c/ideil_gpu_probe.c`). -/
@[extern "ideil_gpu_probe_init"] opaque probeInit : IO Unit

/-- A frame of `w × h` pixels showing texture `id` by a quad, read back as RGBA rows. -/
@[extern "ideil_gpu_probe_frame"] opaque probeFrame (id w h : UInt32) : IO ByteArray

/-- Ends the 3D pass. Its next use compiles a text that is no shader (`broken`) or its own
shaders. -/
@[extern "ideil_gpu_probe_shaders"] opaque probeShaders (broken : Bool) : IO Unit

/-- The last 3D draw finished on the GPU. -/
@[extern "ideil_gpu_probe_wait"] opaque probeWait : IO Unit

/-- The side of the test's target, in pixels. -/
def side : Nat := 64

/-- The id of the test's 3D target. -/
def targetId : UInt32 := 2

/-- The id of a plain texture, which no draw may draw into. -/
def plainId : UInt32 := 3

/-- The id of the test's large 3D target, of `bigSide × bigSide` pixels. -/
def bigId : UInt32 := 4

/-- The side of the large target, in pixels. -/
def bigSide : Nat := 1024

/-- The box of the test scenes. -/
def box : Bounds := ⟨⟨-1, -1, -1⟩, ⟨1, 1, 1⟩⟩

/-- The camera of the test scenes: orthographic, looking down -z, a view 2 units high. -/
def cam : Camera := { target := ⟨0, 0, 0⟩, dir := ⟨0, 0, -1⟩, up := ⟨0, 1, 0⟩, scale := 1 }

/-- The floats of a vertex at `(x, y, z)` with the normal `n`. -/
def vtx (x y z : Float) (n : Vec3) : Array Float := #[x, y, z, n.x, n.y, n.z]

/-- Triangle A (at z = 0.5, facing the viewer) and triangle B (at z = -0.5, its normal across the
view), in the order `aFirst` or the other; an edge on A; an edge behind A. -/
def scene (aFirst : Bool) : Mesh :=
  let vs := vtx (-0.9) (-0.9) 0.5 ⟨0, 0, 1⟩ ++ vtx 0.5 (-0.9) 0.5 ⟨0, 0, 1⟩ ++
    vtx (-0.9) 0.5 0.5 ⟨0, 0, 1⟩ ++ vtx (-0.5) (-0.5) (-0.5) ⟨1, 0, 0⟩ ++
    vtx 0.9 (-0.5) (-0.5) ⟨1, 0, 0⟩ ++ vtx (-0.5) 0.9 (-0.5) ⟨1, 0, 0⟩
  let tris : Array UInt32 := if aFirst then #[0, 1, 2, 3, 4, 5] else #[3, 4, 5, 0, 1, 2]
  Mesh.ofFloats box.center vs tris #[#[-0.9, -0.7, 0.5, 0.3, -0.7, 0.5],
    #[-0.7, -0.9, -0.8, -0.7, 0.3, -0.8]]

/-- The style of the test scenes, with the hidden color `hidden`. -/
def style (hidden : UInt32) : Style :=
  { clear := 0x202040FF, face := 0xC0C0C0FF, edge := 0xFF0000FF, hidden,
    width := (3 : Float).toFloat32.toBits }

/-- The draw of mesh `i` into the test's target. -/
def drawOf (i : UInt32) (st : Style) (c : Camera := cam) : Cmd :=
  let (clip, normal) := c.matrices box side side
  .draw { mesh := i, target := targetId, clip, normal, style := st }

/-- The RGBA pixel of the frame `px` at the scene's point `(x, y)`. -/
def pixel (px : ByteArray) (x y : Float) : Nat × Nat × Nat × Nat :=
  let c := ((x + 1) / 2 * side.toFloat).floor.toUInt64.toNat
  let r := ((1 - y) / 2 * side.toFloat).floor.toUInt64.toNat
  let i := 4 * (r * side + c)
  (px.get! i |>.toNat, px.get! (i + 1) |>.toNat, px.get! (i + 2) |>.toNat, px.get! (i + 3) |>.toNat)

/-- Whether two pixels differ by at most `tol` in each channel. -/
def near (a b : Nat × Nat × Nat × Nat) (tol : Nat := 2) : Bool :=
  let d (u v : Nat) := if u ≥ v then u - v ≤ tol else v - u ≤ tol
  d a.1 b.1 && d a.2.1 b.2.1 && d a.2.2.1 b.2.2.1 && d a.2.2.2 b.2.2.2

/-- Runs `cs` and gives their answers. -/
def run (cs : Array Cmd) : IO (Array Answer) := do
  return answers cs.size (← Pass3DNative.rlPass3d (encode cs))

/-- A frame of the test's target. -/
def frame : IO ByteArray := probeFrame targetId side.toUInt32 side.toUInt32

/-- The color of the edges in front of every face, as a pixel. -/
def red : Nat × Nat × Nat × Nat := (255, 0, 0, 255)

/-- The scene x of the edge on slanted faces in a target of `s` pixels: the center of the column
`s / 2`, moved `off` pixels right. -/
def edgeX (s : Nat) (off : Float) : Float := -1 + (s.toFloat / 2 + 0.5 + off) * 2 / s.toFloat

/-- An edge along y at `x0`, 1.2 long, at the depth `dz` from the faces' line through it. The
faces: one plane through that line with the slope `t` (its depth `(x - x0) · t`, nearer to the
right), or, when `valley`, two planes that meet at the line and rise toward the viewer on each
side with the slope `t` (the edge in the valley's floor). -/
def slanted (x0 t : Float) (valley : Bool) (dz : Float := 0) : Mesh :=
  let vs :=
    if valley then
      vtx (-0.8) (-0.8) ((x0 + 0.8) * t) ⟨t, 0, 1⟩ ++ vtx x0 (-0.8) 0 ⟨t, 0, 1⟩ ++
        vtx x0 0.8 0 ⟨t, 0, 1⟩ ++ vtx (-0.8) 0.8 ((x0 + 0.8) * t) ⟨t, 0, 1⟩ ++
        vtx x0 (-0.8) 0 ⟨-t, 0, 1⟩ ++ vtx 0.8 (-0.8) ((0.8 - x0) * t) ⟨-t, 0, 1⟩ ++
        vtx 0.8 0.8 ((0.8 - x0) * t) ⟨-t, 0, 1⟩ ++ vtx x0 0.8 0 ⟨-t, 0, 1⟩
    else
      vtx (-0.8) (-0.8) ((-0.8 - x0) * t) ⟨-t, 0, 1⟩ ++
        vtx 0.8 (-0.8) ((0.8 - x0) * t) ⟨-t, 0, 1⟩ ++
        vtx 0.8 0.8 ((0.8 - x0) * t) ⟨-t, 0, 1⟩ ++ vtx (-0.8) 0.8 ((-0.8 - x0) * t) ⟨-t, 0, 1⟩
  let tris : Array UInt32 :=
    if valley then #[0, 1, 2, 0, 2, 3, 4, 5, 6, 4, 6, 7] else #[0, 1, 2, 0, 2, 3]
  Mesh.ofFloats box.center vs tris #[#[x0, -0.6, dz, x0, 0.6, dz]]

/-- The pixels of the middle row of an `s × s` frame `px` in the columns whose centers the edge
at `x0` (3 pixels wide) covers, each with its column. -/
def edgeColumns (px : ByteArray) (s : Nat) (x0 : Float) : List (Nat × (Nat × Nat × Nat × Nat)) :=
  let r := s / 2
  let cols := (List.range 7).map (s / 2 - 3 + ·) |>.filter fun c =>
    ((-1 + (c.toFloat + 0.5) * 2 / s.toFloat - x0) * s.toFloat / 2).abs ≤ 1.45
  cols.map fun c =>
    let i := 4 * (r * s + c)
    (c, (px.get! i |>.toNat, px.get! (i + 1) |>.toNat, px.get! (i + 2) |>.toNat,
      px.get! (i + 3) |>.toNat))

/-- The edges on slanted faces, in a target `tid` of `s × s` pixels: each case drawn with the
hidden edges dimmed, and the pixels that the edge covers read back from a frame; the names of the
cases where one of them is not in the edge color, with those pixels. -/
def slantedEdges (tid : UInt32) (s : Nat) : IO (List String) := do
  let (clip, normal) := cam.matrices box s s
  let mut bad := []
  for (t, valley, off, name) in [(1.0, false, 0.0, "on a face at 45°"),
      (0.364, false, 0.4, "on a face at 20°, 0.4 px off a pixel center"),
      (1.0, true, 0.0, "in a valley at 45°"),
      (1.0, true, 0.4, "in a valley at 45°, 0.4 px off a pixel center"),
      (0.577, true, 0.0, "in a valley at 30°")] do
    let x0 := edgeX s off
    let a ← run #[.free 20, .upload 20 (slanted x0 t valley),
      .draw { mesh := 20, target := tid, clip, normal, style := style 0x0000FF80 }]
    let f ← probeFrame tid s.toUInt32 s.toUInt32
    let cs := edgeColumns f s x0
    unless a == #[.done, .done, .done] && cs.length == 3 && cs.all (near ·.2 red) do
      bad := bad ++ [s!"{name} at {s} px: {repr a} {cs}"]
  return bad

/-- The checks on the GPU; the number of failures. -/
def checks : IO Nat := do
  let r ← IO.mkRef ({} : Result)
  let ck (name : String) (ok : Bool) (detail : String) : IO Unit :=
    count r name ok fun _ => failIndented name detail
  let bad ← CacheNative.rlTexRun
    ((TexCmd.Cmds.target {} targetId side.toUInt32 side.toUInt32).new plainId 4 4
      TexCmd.rgba8 ByteArray.empty).bytes
  ck "pass3d: the 3D target and a plain texture are made" bad.isEmpty s!"not made: {bad}"
  let ready ← Pass3DNative.rlPass3dReady
  ck "pass3d: the pass is ready (a device, the shaders compiled)" ready "unavailable"
  let a1 ← run #[.upload 1 (scene true), .upload 2 (scene false), drawOf 1 (style 0x0000FF80)]
  ck "pass3d: two uploads and a draw are done" (a1 == #[.done, .done, .done]) s!"{repr a1}"
  let f1 ← frame
  ck "pass3d: the frame is read back" (f1.size == 4 * side * side) s!"{f1.size} bytes"
  let face := (192, 192, 192, 255)
  ck "depth: the nearer triangle shows where they overlap (A drawn first)"
    (near (pixel f1 (-0.4) (-0.4)) face) s!"{pixel f1 (-0.4) (-0.4)}"
  ck "shading: the triangle across the view shows at 0.3 of the face color"
    (near (pixel f1 0.3 (-0.2)) (58, 58, 58, 255)) s!"{pixel f1 0.3 (-0.2)}"
  ck "clear: the background is the clear color" (near (pixel f1 0.8 0.8) (32, 32, 64, 255))
    s!"{pixel f1 0.8 0.8}"
  ck "edges: an edge on a face is visible in the edge color"
    (near (pixel f1 (-0.5) (-0.7)) (255, 0, 0, 255)) s!"{pixel f1 (-0.5) (-0.7)}"
  ck "edges: a hidden edge is blended in the hidden color"
    (near (pixel f1 (-0.7) (-0.4)) (96, 96, 223, 255) 3) s!"{pixel f1 (-0.7) (-0.4)}"
  let a2 ← run #[drawOf 1 (style 0x0000FF80)]
  let f2 ← frame
  ck "frames: a second frame with the same draw is the same" (a2 == #[.done] && f1 == f2)
    s!"{repr a2}, same pixels: {f1 == f2}"
  let _ ← run #[drawOf 2 (style 0)]
  let f3 ← frame
  ck "depth: the nearer triangle shows where they overlap (B drawn first)"
    (near (pixel f3 (-0.4) (-0.4)) face) s!"{pixel f3 (-0.4) (-0.4)}"
  ck "edges: a hidden edge is not drawn when its color is transparent"
    (near (pixel f3 (-0.7) (-0.4)) face) s!"{pixel f3 (-0.7) (-0.4)}"
  -- hostile commands: each refused, the target as the last draw left it
  let badTri : Mesh := { scene true with tris := #[⟨0, 1, 6⟩] }
  let badSeg : Mesh := { scene true with segs := #[3] }
  let nan := (0.0 / 0.0 : Float).toFloat32.toBits
  let h1 ← run #[.upload 3 badTri, drawOf 3 (style 0), .upload 4 badSeg, drawOf 999 (style 0),
    .draw { (match drawOf 2 (style 0) with | .draw d => d | _ => default) with target := plainId },
    .draw { (match drawOf 2 (style 0) with | .draw d => d | _ => default) with
      style := { style 0 with width := nan } }]
  ck "hostile: an index past the vertex count, a segment past the points, an unknown mesh, a plain \
    texture as target and a width that is not a number are refused"
    (h1 == #[.refused, .refused, .refused, .refused, .refused, .refused]) s!"{repr h1}"
  let mut cut := encode #[.upload 5 (scene true)]
  cut := cut.extract 0 (cut.size - 4)
  let codes ← Pass3DNative.rlPass3d cut
  ck "hostile: an upload whose counts pass the end of the bytes is not read" codes.isEmpty
    s!"{codes}"
  let empty := encode #[Cmd.upload 6 {}]
  let big := empty.extract 0 8 ++ ⟨#[255, 255, 255, 255]⟩ ++ empty.extract 12 24 ++
    encode #[drawOf 2 (style 0)]
  let codes2 ← Pass3DNative.rlPass3d big
  ck "hostile: a vertex count of 2 ^ 32 - 1 without its bytes is not read, nor anything after it"
    codes2.isEmpty s!"{codes2}"
  let f4 ← frame
  ck "hostile: the refused commands drew nothing" (f4 == f3) "the target changed"
  let a5 ← run #[.free 1, drawOf 1 (style 0), .free 1]
  ck "free: a freed mesh is not drawn, and a second free is done" (a5 == #[.done, .refused, .done])
    s!"{repr a5}"
  -- edges on faces that slant to the view, in a small and a large target
  let big ←
    CacheNative.rlTexRun (TexCmd.Cmds.target {} bigId bigSide.toUInt32 bigSide.toUInt32).bytes
  ck "pass3d: the large 3D target is made" big.isEmpty s!"not made: {big}"
  for (tid, s) in [(targetId, side), (bigId, bigSide)] do
    let bad ← slantedEdges tid s
    ck s!"edges: an edge on slanted faces or in a valley shows its whole width in the edge color \
      ({s} px)" bad.isEmpty (", ".intercalate bad)
  -- an edge a little behind the face it lies on (its points rounded) still shows; one well behind
  -- a slanted face does not
  let x0 := edgeX side 0
  let (clip, normal) := cam.matrices box side side
  let at0 (m : Mesh) : IO (Array Answer × Nat × Nat × Nat × Nat) := do
    let a ← run #[.free 21, .upload 21 m,
      .draw { mesh := 21, target := targetId, clip, normal, style := style 0 }]
    let f ← frame
    return (a, (edgeColumns f side x0).lookup (side / 2) |>.getD (0, 0, 0, 0))
  let (a6, p6) ← at0 (slanted x0 0 false (dz := -1e-4 * 2 * Float.sqrt 3))
  ck "edges: an edge 10 ^ -4 of the depth range behind the face it lies on shows in the edge color"
    (a6 == #[.done, .done, .done] && near p6 red) s!"{repr a6} {p6}"
  let (a7, p7) ← at0 (slanted x0 1 false (dz := -0.3))
  ck "edges: an edge 0.3 behind a face at 45° is hidden (its color transparent)"
    (a7 == #[.done, .done, .done] && !near p7 red 60) s!"{repr a7} {p7}"
  -- shaders that do not compile, then the pass on its own shaders again
  let _ ← run #[.upload 2 (scene false), drawOf 2 (style 0)]
  let f5 ← frame
  probeShaders true
  let ready ← Pass3DNative.rlPass3dReady
  let a8 ← run #[.upload 2 (scene false), drawOf 2 (style 0x0000FF80), .free 2]
  let f6 ← frame
  ck "shaders that do not compile: not ready, an upload and a draw unavailable, a free done, the \
    target as it was"
    (!ready && a8 == #[.unavailable, .unavailable, .done] && f6 == f5)
    s!"ready {ready}, {repr a8}, same pixels: {f6 == f5}"
  probeShaders false
  let ready ← Pass3DNative.rlPass3dReady
  let a9 ← run #[.upload 2 (scene false), drawOf 2 (style 0)]
  ck "shaders that do not compile: the pass started afresh on its own shaders draws again"
    (ready && a9 == #[.done, .done] && (← frame) == f5) s!"ready {ready}, {repr a9}"
  return (← r.get).failed

/-- A grid of `n × n` squares (two triangles each) over the box, with its border as one polyline. -/
def grid (n : Nat) : Mesh := Id.run do
  let mut vs : Array Float := Array.mkEmpty (6 * (n + 1) * (n + 1))
  for j in [0:n + 1] do
    for i in [0:n + 1] do
      let x := 2 * i.toFloat / n.toFloat - 1
      let y := 2 * j.toFloat / n.toFloat - 1
      vs := vs ++ vtx x y (0.1 * (x * 7).sin * (y * 5).cos) ⟨0, 0, 1⟩
  let mut ts : Array UInt32 := Array.mkEmpty (6 * n * n)
  for j in [0:n] do
    for i in [0:n] do
      let a := (j * (n + 1) + i).toUInt32
      let b := a + (n + 1).toUInt32
      ts := ts ++ #[a, a + 1, b + 1, a, b + 1, b]
  return Mesh.ofFloats box.center vs ts #[#[-1, -1, 0, 1, -1, 0, 1, 1, 0, -1, 1, 0, -1, -1, 0]]

/-- Milliseconds since `t0` (nanoseconds). -/
def msSince (t0 : Nat) : IO Float := do
  return ((← IO.monoNanosNow) - t0).toFloat / 1e6

/-- The upload time and the mean frame time (draw, then the GPU finished) of grids of about
`10 ^ 4` and `10 ^ 6` triangles into a 1024 × 768 target, with the time Lean takes to make and
encode each mesh. -/
def measure : IO Unit := do
  let _ ← CacheNative.rlTexRun (TexCmd.Cmds.target {} targetId 1024 768).bytes
  -- the shaders compiled before the clock starts
  unless ← Pass3DNative.rlPass3dReady do
    IO.eprintln "measure: the 3D pass is unavailable"
    return
  for (n, id) in [(71, 11), (708, 12)] do
    let t0 ← IO.monoNanosNow
    let m := grid n
    let tm ← msSince t0
    let t1 ← IO.monoNanosNow
    let b := encode #[.upload id m]
    let te ← msSince t1
    let t2 ← IO.monoNanosNow
    let a ← Pass3DNative.rlPass3d b
    let tu ← msSince t2
    let (clip, normal) := cam.matrices box 1024 768
    let d := encode #[.draw { mesh := id, target := targetId, clip, normal, style := style 0 }]
    let _ ← Pass3DNative.rlPass3d d
    probeWait
    let t3 ← IO.monoNanosNow
    for _ in [0:20] do
      let _ ← Pass3DNative.rlPass3d d
      probeWait
    let tf ← msSince t3
    IO.println s!"measure: {m.tris.size} triangles, {m.byteSize} bytes: mesh made {tm} ms, \
      encoded {te} ms, uploaded {tu} ms (answer {a}); frame {tf / 20} ms"

open LeanTests.Support.CadParts

/-- The side of the CAD view's 3D target in the measures, in pixels: a view's square of 512 points
at 200 percent. -/
def cadSide : Nat := 1024

/-- The id of the CAD view's 3D target in the measures. -/
def cadTarget : UInt32 := 30

/-- The camera of the CAD view after Fit on the box `b`, turned `a` radians about the vertical
from the isometric direction. -/
def cadCam (b : Bounds) (a : Float) : Camera :=
  let d : Vec3 := ⟨-(a + 0.785398).cos, -(a + 0.785398).sin, -0.57735⟩
  { target := b.center, dir := d, up := ⟨0, 0, 1⟩, scale := b.radius * 1.05 }

/-- For each sample part and requested deviation: the scene the tessellator makes, then the time
from its bytes to the first frame drawn on the GPU (decoded, its mesh made as the CAD view makes it,
encoded, uploaded, drawn, finished), the mean frame time over 60 frames of a turning camera, and
the bytes the GPU holds for the view (the mesh, the RGBA8 target and its Depth32Float depth). -/
def measureCad : IO Unit := do
  let _ ← CacheNative.rlTexRun
    (TexCmd.Cmds.target {} cadTarget cadSide.toUInt32 cadSide.toUInt32).bytes
  unless ← Pass3DNative.rlPass3dReady do
    throw (IO.userError "measure: the 3D pass is unavailable")
  let mut id : UInt32 := 40
  let parts := [("PlateWithHoles plate", plate), ("Sponge spongeInBall 2", spongeInBall 2)]
  for (name, part) in parts do
    let t0 ← IO.monoNanosNow
    let .ok b := LeanKernel.Brep.make part |
      throw (IO.userError s!"measure: {name} has no boundary")
    let tb ← msSince t0
    for δ in [0.01, 0.001] do
      let t1 ← IO.monoNanosNow
      let bytes := CadView.Scene.encode (CadView.Cad.Mesh.sceneOf b δ)
      let tt ← msSince t1
      -- the view's side: from the scene's bytes to its first frame
      let t2 ← IO.monoNanosNow
      let .ok sc := CadView.Scene.decode bytes |
        throw (IO.userError s!"measure: {name} does not decode")
      let lo := sc.box.lo
      let hi := sc.box.hi
      let box : Bounds := ⟨⟨lo.x, lo.y, lo.z⟩, ⟨hi.x, hi.y, hi.z⟩⟩
      let tris := sc.faces.foldl (fun t f => t ++ f.triangles) #[]
      let m := Mesh.ofTable box.center sc.vertices tris (sc.edges.map (·.points))
      let st : Style :=
        { clear := 0x1E1E1EFF, face := 0xB4C3D2FF, edge := 0xCCCCCCFF, hidden := 0,
          width := (2 : Float).toFloat32.toBits }
      let draw (a : Float) : Cmd :=
        let (clip, normal) := (cadCam box a).matrices box cadSide cadSide
        .draw { mesh := id, target := cadTarget, clip, normal, style := st }
      let ans ← Pass3DNative.rlPass3d (encode #[.upload id m, draw 0])
      unless answers 2 ans == #[.done, .done] do
        throw (IO.userError s!"measure: upload or first draw failed: {ans}")
      probeWait
      let tf ← msSince t2
      let t3 ← IO.monoNanosNow
      for k in [0:60] do
        let code ← Pass3DNative.rlPass3d (encode #[draw (k.toFloat * 0.05)])
        unless answers 1 code == #[.done] do throw (IO.userError "measure: draw failed")
        probeWait
      let tc ← msSince t3
      let _ ← Pass3DNative.rlPass3d (encode #[.free id])
      let held := m.byteSize + 8 * cadSide * cadSide
      IO.println s!"measure-cad: {name}, deviation {δ}: {sc.faces.size} faces, \
        {tris.size / 3} triangles, {sc.edges.size} edges, scene {bytes.size} bytes, \
        stated deviation {sc.deviation}; boundary {tb} ms, tessellated and encoded {tt} ms; \
        scene to first frame {tf} ms (answers {ans}); frame while turning {tc / 60} ms; \
        GPU memory held {m.byteSize} bytes of mesh + {8 * cadSide * cadSide} bytes of target and \
        depth = {held} bytes"
      id := id + 1

end LeanTests.Pass3DGpu

open LeanTests.Pass3DGpu LeanTests.Support in
/-- The checks, or the timings under `--measure` or `--measure-cad`. The scratch folder of
`disableHomeFiles`
(its trust file) is removed at the end (`withScratch`). -/
def main (args : List String) : IO UInt32 := withScratch do
  disableHomeFiles
  probeInit
  if args.contains "--measure" then
    measure
    return 0
  if args.contains "--measure-cad" then
    measureCad
    return 0
  let failed ← checks
  if failed == 0 then IO.println "ideil-pass3d-test: all checks passed"
  return if failed == 0 then 0 else 1
