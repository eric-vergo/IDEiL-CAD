/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import IdeilGui.Pass3DMeshes
import IdeilGui.Pass3DNative
import IdeilGui.TexCmd
import LeanTests.Support.Check

/-!
# The 3D pass on the GPU

The test program `ideil-pass3d-test`. It draws scenes that it makes with the 3D pass of the Metal
backend (`c/ideil_r_3d.h`), shows the 3D target in a frame of the 2D backend by a quad, as the GUI
does, reads that frame back (`c/ideil_gpu_probe.c`) and checks its pixels. No window is opened and
no input is sent. The checks:

* depth: of two overlapping triangles the nearer one's colour shows, in either order in the index
  buffer;
* edges: an edge on a face shows in the edge colour; an edge behind a face is blended in the hidden
  colour, and not drawn when that colour is transparent;
* a second frame of the same draw is the same, pixel for pixel;
* hostile commands (an index past the vertex count, a count past the bytes, an unknown mesh, a
  target that is not a 3D target, a width that is not a number) are refused, draw nothing and do not
  crash.

With `--measure` it prints the times of the upload and of a frame for meshes of about `10 ^ 4` and
`10 ^ 6` triangles instead. It is not run by the stub suite: it needs macOS and a Metal device.
-/

namespace LeanTests.Pass3DGpu

open IdeilGui IdeilGui.Pass3D IdeilGui.Pass3DCamera IdeilGui.Pass3DMeshes LeanTests.Support

/-- The backend started without a window (`c/ideil_gpu_probe.c`). -/
@[extern "ideil_gpu_probe_init"] opaque probeInit : IO Unit

/-- A frame of `w × h` pixels showing texture `id` by a quad, read back as RGBA rows. -/
@[extern "ideil_gpu_probe_frame"] opaque probeFrame (id w h : UInt32) : IO ByteArray

/-- The last 3D draw finished on the GPU. -/
@[extern "ideil_gpu_probe_wait"] opaque probeWait : IO Unit

/-- The texture commands (`c/ideil_gui_imgmem.c`), as `IdeilGui.CacheNative.rlTexRun`. -/
@[extern "ideil_gui_tex_run"] opaque texRun (cmds : @& ByteArray) : IO (Array UInt32)

/-- The side of the test's target, in pixels. -/
def side : Nat := 64

/-- The id of the test's 3D target. -/
def targetId : UInt32 := 2

/-- The id of a plain texture, which no draw may draw into. -/
def plainId : UInt32 := 3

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
  Mesh.ofFloats box.centre vs tris #[#[-0.9, -0.7, 0.5, 0.3, -0.7, 0.5],
    #[-0.7, -0.9, -0.8, -0.7, 0.3, -0.8]]

/-- The style of the test scenes, with the hidden colour `hidden`. -/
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

/-- The checks on the GPU; the number of failures. -/
def checks : IO Nat := do
  let r ← IO.mkRef ({} : Result)
  let ck (name : String) (ok : Bool) (detail : String) : IO Unit :=
    count r name ok fun _ => failIndented name detail
  let bad ← texRun ((TexCmd.Cmds.target {} targetId side.toUInt32 side.toUInt32).new plainId 4 4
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
  ck "shading: the triangle across the view shows at 0.3 of the face colour"
    (near (pixel f1 0.3 (-0.2)) (58, 58, 58, 255)) s!"{pixel f1 0.3 (-0.2)}"
  ck "clear: the background is the clear colour" (near (pixel f1 0.8 0.8) (32, 32, 64, 255))
    s!"{pixel f1 0.8 0.8}"
  ck "edges: an edge on a face is visible in the edge colour"
    (near (pixel f1 (-0.5) (-0.7)) (255, 0, 0, 255)) s!"{pixel f1 (-0.5) (-0.7)}"
  ck "edges: a hidden edge is blended in the hidden colour"
    (near (pixel f1 (-0.7) (-0.4)) (96, 96, 223, 255) 3) s!"{pixel f1 (-0.7) (-0.4)}"
  let a2 ← run #[drawOf 1 (style 0x0000FF80)]
  let f2 ← frame
  ck "frames: a second frame with the same draw is the same" (a2 == #[.done] && f1 == f2)
    s!"{repr a2}, same pixels: {f1 == f2}"
  let _ ← run #[drawOf 2 (style 0)]
  let f3 ← frame
  ck "depth: the nearer triangle shows where they overlap (B drawn first)"
    (near (pixel f3 (-0.4) (-0.4)) face) s!"{pixel f3 (-0.4) (-0.4)}"
  ck "edges: a hidden edge is not drawn when its colour is transparent"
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
  return Mesh.ofFloats box.centre vs ts #[#[-1, -1, 0, 1, -1, 0, 1, 1, 0, -1, 1, 0, -1, -1, 0]]

/-- Milliseconds since `t0` (nanoseconds). -/
def msSince (t0 : Nat) : IO Float := do
  return ((← IO.monoNanosNow) - t0).toFloat / 1e6

/-- The upload time and the mean frame time (draw, then the GPU finished) of grids of about
`10 ^ 4` and `10 ^ 6` triangles into a 1024 × 768 target, with the time Lean takes to make and
encode each mesh. -/
def measure : IO Unit := do
  let _ ← texRun (TexCmd.Cmds.target {} targetId 1024 768).bytes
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

end LeanTests.Pass3DGpu

open LeanTests.Pass3DGpu LeanTests.Support in
/-- The checks, or the timings under `--measure`. -/
def main (args : List String) : IO UInt32 := do
  disableHomeFiles
  probeInit
  if args.contains "--measure" then
    measure
    return 0
  let failed ← checks
  if failed == 0 then IO.println "ideil-pass3d-test: all checks passed"
  return if failed == 0 then 0 else 1
