/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import CadView.Cad.Mesh
import CadView.Cad.SeveralView
import CadView.Scene.Decode
import CadView.Scene.Encode
import Ideil.UI.App.Cad
import IdeilGui.CacheNative
import IdeilGui.CadGpu
import IdeilGui.Pass3DMeshes
import IdeilGui.Pass3DNative
import IdeilGui.Shot
import IdeilGui.TexCmd
import LeanTests.Support.Args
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
* marks: a marked face is drawn in its color, shaded down to its floor at most, over the same
  pixels as before and no others; a marked edge shows three times as wide, its whole width also on
  slanted faces and in valleys, and not through a face in front of it; the picture of a block with
  marked faces and edges is the golden one (`tests/fixtures/pass3d/marks.txt`) in the colors of a
  dark and of a light theme;
* a second frame of the same draw is the same, pixel for pixel;
* hostile commands (an index past the vertex count, a count past the bytes, an unknown mesh, a
  target that is not a 3D target, a width that is not a number, marked runs that do not fit the
  mesh) are refused, draw nothing and do not crash;
* shaders that do not compile: the pass says that it is not ready, an upload and a draw are answered
  "unavailable", a free is done, the target keeps its pixels, and a pass started afresh on its own
  shaders draws the frame of before.

With `--measure` it prints the times of the upload and of a frame for meshes of about `10 ^ 4` and
`10 ^ 6` triangles instead. With `--measure-cad` it prints, for the scenes that the tessellator
makes of two sample parts (the plate of `samples/PlateWithHoles.lean` and `spongeInBall 2` of
`samples/Sponge.lean`) at two requested deviations, the time from a new scene's bytes to its first
drawn frame, the frame time while the camera turns, and the GPU memory that the view holds, as the
CAD view draws them (`IdeilGui.CadGpu`). With `--measure-bodies` it prints the times for a cube cut
by six planes into 27 bodies, each in its color. With `--record` it writes the golden picture again
before the checks. With `--pictures FOLDER [FLOOR]` it writes pictures of the sample plate with
marked parts into that folder instead, with `FLOOR` of 255 in place of `Pass3D.markFloor`. It is not
run by the stub suite: it needs macOS and a Metal device.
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

/-- The color of a selected part (`Ideil.UI.Cad.Mark.color`). -/
def strong : UInt32 := 0xD05000FF

/-- The color of a part pointed at (`Ideil.UI.Cad.Mark.color`). -/
def light : UInt32 := 0xE07A2EFF

/-- The color `c` (`0xRRGGBBAA`) as a pixel, its red, green and blue times `k`. -/
def pixelOf (c : UInt32) (k : Float := 1) : Nat × Nat × Nat × Nat :=
  let ch (s : UInt32) : Nat := (((c >>> s) &&& 0xFF).toNat.toFloat * k).round.toUInt64.toNat
  (ch 24, ch 16, ch 8, (c &&& 0xFF).toNat)

/-- The color `c` of a run of triangles that the shading leaves at least `low` of 255. -/
def shadedTo (c : UInt32) (low : UInt32 := markFloor) : UInt32 := (c &&& 0xFFFFFF00) ||| low

/-- The draw `d` with the marked runs `faces` and `edges`. -/
def withMarks (d : Cmd) (faces edges : Array Pass3D.Span) : Cmd :=
  match d with
  | .draw d => .draw { d with faces, edges }
  | c => c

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
at `x0` (`width` pixels wide) covers, each with its column. -/
def edgeColumns (px : ByteArray) (s : Nat) (x0 : Float) (width : Float := 3) :
    List (Nat × (Nat × Nat × Nat × Nat)) :=
  let r := s / 2
  let cols := (List.range 15).map (s / 2 - 7 + ·) |>.filter fun c =>
    ((-1 + (c.toFloat + 0.5) * 2 / s.toFloat - x0) * s.toFloat / 2).abs ≤ width / 2 - 0.05
  cols.map fun c =>
    let i := 4 * (r * s + c)
    (c, (px.get! i |>.toNat, px.get! (i + 1) |>.toNat, px.get! (i + 2) |>.toNat,
      px.get! (i + 3) |>.toNat))

/-- The edges on slanted faces, in a target `tid` of `s × s` pixels: each case drawn with the
hidden edges dimmed, and the pixels that the edge covers read back from a frame; the names of the
cases where one of them is not in the edge color, with those pixels. When `mark`, the edge is
marked, so it is 9 pixels wide in the color `strong`. -/
def slantedEdges (tid : UInt32) (s : Nat) (mark : Bool := false) : IO (List String) := do
  let (clip, normal) := cam.matrices box s s
  let mut bad := []
  for (t, valley, off, name) in [(1.0, false, 0.0, "on a face at 45°"),
      (0.364, false, 0.4, "on a face at 20°, 0.4 px off a pixel center"),
      (1.0, true, 0.0, "in a valley at 45°"),
      (1.0, true, 0.4, "in a valley at 45°, 0.4 px off a pixel center"),
      (0.577, true, 0.0, "in a valley at 30°")] do
    let x0 := edgeX s off
    let a ← run #[.free 20, .upload 20 (slanted x0 t valley),
      .draw { mesh := 20, target := tid, clip, normal, style := style 0x0000FF80,
              edges := if mark then #[⟨0, 1, strong⟩] else #[] }]
    let f ← probeFrame tid s.toUInt32 s.toUInt32
    let cs := edgeColumns f s x0 (if mark then 9 else 3)
    let want := if mark then pixelOf strong else red
    unless a == #[.done, .done, .done] && cs.length == (if mark then 9 else 3) &&
        cs.all (near ·.2 want) do
      bad := bad ++ [s!"{name} at {s} px: {repr a} {cs}"]
  return bad

/-- The block of the golden picture, from -0.6 to 0.6 each way: six faces of two triangles
(-x, +x, -y, +y, -z, +z) and twelve edges of one segment, the four along x, along y, along z. -/
def block : Mesh := Id.run do
  let h : Float := 0.6
  let at_ (axis : Nat) (a b c : Float) : Vec3 :=
    if axis == 0 then ⟨a, b, c⟩ else if axis == 1 then ⟨c, a, b⟩ else ⟨b, c, a⟩
  let mut vs : Array Float := #[]
  let mut ts : Array UInt32 := #[]
  let mut es : Array (Array Float) := #[]
  for axis in [0:3] do
    for side in [-h, h] do
      let k := (vs.size / 6).toUInt32
      for (b, c) in [(-h, -h), (h, -h), (h, h), (-h, h)] do
        let p := at_ axis side b c
        vs := vs ++ vtx p.x p.y p.z (at_ axis (side / h) 0 0)
      ts := ts ++ #[k, k + 1, k + 2, k, k + 2, k + 3]
    for (b, c) in [(-h, -h), (h, -h), (h, h), (-h, h)] do
      let p := at_ axis (-h) b c
      let q := at_ axis h b c
      es := es.push #[p.x, p.y, p.z, q.x, q.y, q.z]
  return Mesh.ofFloats box.center vs ts es

/-- The file of the golden picture. -/
def goldenPath : System.FilePath := "tests" / "fixtures" / "pass3d" / "marks.txt"

/-- The picture of `block` seen along (-1, -1, -1), its top selected, its face +x pointed at, the
upright edge between them and the viewer selected and one edge of the top pointed at, with the
background `clear` and the edges `edge`: a letter a pixel, a line a row. A `.` is the background,
`-` an unmarked face, `#` an unmarked edge, `S` and `P` the faces selected and pointed at, `s` and
`p` the edges, and `?` any other color. -/
def markedBlock (clear edge : UInt32) : IO (Array Answer × String) := do
  let c : Camera := { target := ⟨0, 0, 0⟩, dir := ⟨-1, -1, -1⟩, up := ⟨0, 0, 1⟩, scale := 1.2 }
  let (clip, normal) := c.matrices box side side
  let face : UInt32 := 0xB4C3D2FF
  let st : Style := { clear, face, edge, hidden := 0, width := (1 : Float).toFloat32.toBits }
  let a ← run #[.free 22, .upload 22 block, .draw {
    mesh := 22, target := targetId, clip, normal, style := st,
    faces := #[⟨2, 2, shadedTo light⟩, ⟨10, 2, shadedTo strong⟩],
    edges := #[⟨6, 1, light⟩, ⟨10, 1, strong⟩] }]
  let f ← frame
  -- (the light is at the viewer: a face of the block has the cosine 1 / √3 to it)
  let lit : Float := 0.5 + 0.5 / Float.sqrt 3
  let k : Float := 0.3 + 0.7 * lit
  let low : Float := markFloor.toNat.toFloat / 255
  let km : Float := low + (1 - low) * lit
  let names := [(pixelOf clear, '.'), (pixelOf face k, '-'), (pixelOf edge, '#'),
    (pixelOf strong km, 'S'), (pixelOf light km, 'P'), (pixelOf strong, 's'), (pixelOf light, 'p')]
  let mut out := ""
  for r in [0:side] do
    for c in [0:side] do
      let i := 4 * (r * side + c)
      let g (j : Nat) : Nat := (f.get! (i + j)).toNat
      let p := (g 0, g 1, g 2, g 3)
      out := out.push ((names.find? (near ·.1 p)).elim '?' (·.2))
    out := out.push '\n'
  return (a, out)

/-- The checks of the marked faces and edges. -/
def markChecks (ck : String → Bool → String → IO Unit) (record : Bool) : IO Unit := do
  let _ ← run #[.free 23, .free 24, .upload 23 (scene true), .upload 24 (scene false)]
  let face := pixelOf 0xC0C0C0FF
  for (mesh, a, name) in [((23 : UInt32), (0 : UInt32), "first"), (24, 1, "last")] do
    let _ ← run #[drawOf mesh (style 0)]
    let plain ← frame
    let ans ← run #[withMarks (drawOf mesh (style 0)) #[⟨a, 1, strong⟩] #[]]
    let f ← frame
    ck s!"marks: a marked face shows in its color, one beside it as before (its triangle {name})"
      (ans == #[.done] && near (pixel f (-0.4) (-0.4)) (pixelOf strong) &&
        near (pixel f 0.3 (-0.2)) (125, 125, 125, 255)) s!"{repr ans} {pixel f (-0.4) (-0.4)}"
    let ans ← run #[withMarks (drawOf mesh (style 0)) #[⟨1 - a, 1, shadedTo strong⟩] #[]]
    let across := pixel (← frame) 0.3 (-0.2)
    ck s!"marks: a marked face across the view keeps the floor of its color (its triangle {name})"
      (ans == #[.done] && near across (pixelOf strong ((1 + markFloor.toNat.toFloat / 255) / 2)))
      s!"{repr ans} {across}"
    -- each pixel is the one of before, or was the face's and is the mark's
    let px (b : ByteArray) (i : Nat) : Nat × Nat × Nat × Nat :=
      ((b.get! (4 * i)).toNat, (b.get! (4 * i + 1)).toNat, (b.get! (4 * i + 2)).toNat,
        (b.get! (4 * i + 3)).toNat)
    let bad := (List.range (side * side)).filter fun i =>
      if near (px plain i) face then !near (px f i) (pixelOf strong) else px f i != px plain i
    ck s!"marks: the whole face takes the color and no other pixel changes (its triangle {name})"
      (f.size == 4 * side * side && bad.isEmpty) s!"{bad.length} pixels"
  -- the edge on A is 3 pixels wide, 9 when it is marked
  let y : Float := -0.7
  let up : Float := y + 3 * 2 / side.toFloat
  let _ ← run #[drawOf 23 (style 0)]
  let before := pixel (← frame) (-0.5) up
  let ans ← run #[withMarks (drawOf 23 (style 0)) #[] #[⟨0, 1, strong⟩]]
  let f ← frame
  ck "marks: a marked edge shows in its color, wider than before"
    (ans == #[.done] && near before face && near (pixel f (-0.5) y) (pixelOf strong) &&
      near (pixel f (-0.5) up) (pixelOf strong)) s!"{before} {pixel f (-0.5) y} {pixel f (-0.5) up}"
  -- marking an edge of the block changes no pixel to another color than the mark's
  let c : Camera := { target := ⟨0, 0, 0⟩, dir := ⟨-1, -1.4, -0.4⟩, up := ⟨0, 0, 1⟩, scale := 1.2 }
  let (clip, normal) := c.matrices box bigSide bigSide
  let seen (edges : Array Pass3D.Span) : IO ByteArray := do
    let _ ← run #[.free 25, .upload 25 block,
      .draw { mesh := 25, target := bigId, clip, normal, style := style 0, edges }]
    probeFrame bigId bigSide.toUInt32 bigSide.toUInt32
  let p0 ← seen #[]
  let p1 ← seen #[⟨10, 1, strong⟩]
  let word (b : ByteArray) (i : Nat) : List UInt8 := (List.range 4).map fun k => b.get! (4 * i + k)
  let changed := (List.range (bigSide * bigSide)).filter fun i => word p0 i != word p1 i
  let other := changed.filter fun i => word p1 i != [0xD0, 0x50, 0x00, 0xFF]
  ck "marks: marking an edge changes no pixel but those of the wider edge"
    (changed.length > 1000 && other.isEmpty) s!"{changed.length} changed, {other.length} not to it"
  let ans ← run #[withMarks (drawOf 23 (style 0)) #[] #[⟨1, 1, strong⟩]]
  let f ← frame
  ck "marks: a marked edge behind a face does not show through it"
    (ans == #[.done] && near (pixel f (-0.7) (-0.4)) face) s!"{pixel f (-0.7) (-0.4)}"
  for (tid, s) in [(targetId, side), (bigId, bigSide)] do
    let bad ← slantedEdges tid s true
    ck s!"marks: a marked edge on slanted faces or in a valley shows its whole width ({s} px)"
      bad.isEmpty (", ".intercalate bad)
  -- runs that do not fit the mesh: refused, the target as it was
  let _ ← run #[drawOf 23 (style 0)]
  let f0 ← frame
  let hostile (faces edges : Array Pass3D.Span) : Cmd := withMarks (drawOf 23 (style 0)) faces edges
  let ans ← run #[hostile #[⟨1, 2, strong⟩] #[], hostile #[] #[⟨2, 1, strong⟩],
    hostile #[⟨2, 0xFFFFFFFF, strong⟩] #[], hostile #[] #[⟨0xFFFFFFFF, 2, strong⟩],
    hostile #[⟨0, 2, strong⟩, ⟨1, 1, light⟩] #[], hostile #[⟨1, 1, strong⟩, ⟨0, 1, light⟩] #[],
    hostile (Array.replicate (maxSpans + 1) ⟨0, 0, strong⟩) #[],
    hostile #[] (Array.replicate (maxSpans + 1) ⟨0, 0, strong⟩)]
  ck "hostile: runs past the mesh, with an end past a word, over another, out of order, or more \
    than the most are refused" (ans.size == 8 && ans.all (· == .refused)) s!"{repr ans}"
  let whole : ByteArray := encode #[hostile #[⟨0, 1, strong⟩] #[]]
  let c1 ← Pass3DNative.rlPass3d (whole.extract 0 (whole.size - 4))
  let c2 ← Pass3DNative.rlPass3d
    (whole.extract 0 132 ++ ByteArray.mk (.replicate 8 255) ++ whole.extract 140 whole.size)
  ck "hostile: a draw whose runs pass the end of the bytes is not read" (c1.isEmpty && c2.isEmpty)
    s!"{c1} {c2}"
  ck "hostile: the refused runs drew nothing" ((← frame) == f0) "the target changed"
  let ans ← run #[hostile (Array.replicate maxSpans ⟨0, 0, strong⟩) #[]]
  ck "marks: the most runs, all empty, draw the picture without marks"
    (ans == #[.done] && (← frame) == f0) s!"{repr ans}"
  -- the golden picture, in the colors of a dark and of a light theme
  let (_, dark) ← markedBlock 0x1E1E1EFF 0xCCCCCCFF
  if record then
    IO.FS.createDirAll (goldenPath.parent.getD ".")
    IO.FS.writeFile goldenPath dark
  let golden ← try IO.FS.readFile goldenPath catch _ => pure ""
  for (name, clear, edge) in [("dark", (0x1E1E1EFF : UInt32), (0xCCCCCCFF : UInt32)),
      ("light", 0xFFFFFFFF, 0x3B3B3BFF)] do
    let (ans, got) ← markedBlock clear edge
    let off := (got.toList.zip golden.toList).filter fun (a, b) => a != b
    -- another GPU may round a pixel at a border to the other side
    ck s!"marks: the block with marked faces and edges is the golden picture ({name} theme)"
      (ans == #[.done, .done, .done] && got.length == golden.length && off.length ≤ 40)
      s!"{repr ans}, {off.length} pixels differ:\n{got}"
  let _ ← run #[.free 22, .free 23, .free 24, .free 25]

/-- The checks on the GPU; the number of failures. The golden picture is written again first when
`record`. -/
def checks (record : Bool) : IO Nat := do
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
  ck "shading: the triangle across the view shows at 0.65 of the face color"
    (near (pixel f1 0.3 (-0.2)) (125, 125, 125, 255)) s!"{pixel f1 0.3 (-0.2)}"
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
  markChecks ck record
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

/-- A cube of side 6 cut into 27 bodies by six planes. -/
def cutCube : LeanKernel.Res LeanKernel.Bodies := do
  let axes := [LeanKernel.vec 1 0 0, LeanKernel.vec 0 1 0, LeanKernel.vec 0 0 1]
  let planes := axes.flatMap fun n => [LeanKernel.Solid.halfSpace n (-1), .halfSpace n 1]
  let cube := LeanKernel.Solid.block (LeanKernel.vec (-3) (-3) (-3)) (LeanKernel.vec 3 3 3)
  let mut b : LeanKernel.Bodies := ⟨[.of "cube" cube]⟩
  for (p, i) in planes.zipIdx do b ← b.split p (name := s!"cut{i}")
  return b

/-- Prints how long the 27 bodies of `cutCube` take: the cuts, the first scene with some bodies and
the scene with all of them, the scene after an edit that changes no body, the view's side up to the
first frame, and a frame while the camera turns, with a color for each body. -/
def measureBodies : IO Unit := do
  let _ ← CacheNative.rlTexRun
    (TexCmd.Cmds.target {} cadTarget cadSide.toUInt32 cadSide.toUInt32).bytes
  unless ← Pass3DNative.rlPass3dReady do
    throw (IO.userError "measure: the 3D pass is unavailable")
  let scene (all : Array CadView.Cad.SeveralView.Kept) (n : Nat) (have_ : Array (UInt64 × UInt64)) :
      IO CadView.Scene := do
    let t ← IO.monoNanosNow
    let s ← IO.ofExcept (← CadView.Cad.SeveralView.sceneOf all #[] n have_ false
      (← IO.mkRef none))
    let bytes := s.encode
    let ms ← msSince t
    let count (st : CadView.Scene.BodyState) := (s.bodies.filter (·.state == st)).size
    IO.println s!"measure-bodies: {n} divisions: {ms} ms, {count .drawn} drawn, \
      {count .kept} kept, {count .pending} to come, {bytes.size} bytes"
    IO.ofExcept ((CadView.Scene.decode bytes).mapError (·.text))
  let cut : IO (Array CadView.Cad.SeveralView.Kept) := do
    let t ← IO.monoNanosNow
    let b ← IO.ofExcept (cutCube.mapError toString)
    IO.println s!"measure-bodies: six cuts, {b.list.length} bodies: {← msSince t} ms"
    return b.list.toArray.map CadView.Cad.SeveralView.keep
  let all ← cut
  let mut m : CadView.Scene := {}
  for n in [250, 1000] do
    for _ in [0:100] do
      m ← IO.ofExcept (m.merge (← scene all n (m.held n)))
      if m.waiting == 0 then break
  -- the same part evaluated again, as after an edit
  let part ← scene (← cut) 1000 (m.held 1000)
  let t2 ← IO.monoNanosNow
  let (shape, _) ← IO.ofExcept (Ideil.UI.App.Cad.joined m part "")
  let mesh := CadGpu.meshOf shape
  let t3 ← IO.monoNanosNow
  let lo := m.box.lo
  let hi := m.box.hi
  let box : Bounds := ⟨⟨lo.x, lo.y, lo.z⟩, ⟨hi.x, hi.y, hi.z⟩⟩
  let runs : Array (Nat × Nat × UInt32) := shape.bodies.map fun b =>
    let color : UInt32 := b.color <<< (8 : UInt32)
    (b.drawTri, b.triCount, color ||| CadGpu.bodyFloor)
  let st : Style := { clear := 0x1E1E1EFF, face := 0xB4C3D2FF, edge := 0xCCCCCCFF, hidden := 0,
                      width := (2 : Float).toFloat32.toBits }
  let draw (a : Float) : Cmd :=
    let (clip, normal) := (cadCam box a).matrices box cadSide cadSide
    .draw { mesh := 40, target := cadTarget, clip, normal, style := st
            faces := (CadGpu.spansOf runs).1 }
  let ans ← Pass3DNative.rlPass3d (encode #[.upload 40 mesh, draw 0])
  unless answers 2 ans == #[.done, .done] do
    throw (IO.userError s!"measure: upload or first draw failed: {ans}")
  probeWait
  IO.println s!"measure-bodies: {shape.tris.size / 3} triangles, {shape.edges.size} edges: decoded \
    scene to mesh {(t3 - t2).toFloat / 1e6} ms, upload and first frame {← msSince t3} ms"
  let t4 ← IO.monoNanosNow
  for k in [0:600] do
    let code ← Pass3DNative.rlPass3d (encode #[draw (k.toFloat * 0.01)])
    unless answers 1 code == #[.done] do throw (IO.userError "measure: draw failed")
    probeWait
  IO.println s!"measure-bodies: a frame while turning, mean of 600: {(← msSince t4) / 600} ms"
  let _ ← Pass3DNative.rlPass3d (encode #[.free 40])

/-- Pictures of the sample plate with marked parts in the folder `folder`, in the colors of a dark
and of a light theme: nothing marked, the top face selected with a side pointed at, a bore selected
with the top pointed at, and an edge selected with another pointed at. The shading leaves the marked
faces at least `low` of 255 of their color. -/
def pictures (folder : System.FilePath) (low : UInt32) : IO Unit := do
  let _ ← CacheNative.rlTexRun
    (TexCmd.Cmds.target {} cadTarget cadSide.toUInt32 cadSide.toUInt32).bytes
  let .ok b := LeanKernel.Brep.make plate | throw (IO.userError "the plate has no boundary")
  let sc := CadView.Cad.Mesh.sceneOf b 0.005
  let bx : Bounds :=
    ⟨⟨sc.box.lo.x, sc.box.lo.y, sc.box.lo.z⟩, ⟨sc.box.hi.x, sc.box.hi.y, sc.box.hi.z⟩⟩
  let tris := sc.faces.foldl (fun t f => t ++ f.triangles) #[]
  let _ ← run #[.upload 60 (Mesh.ofTable bx.center sc.vertices tris (sc.edges.map (·.points)))]
  -- the runs of the faces and of the edges
  let runs (ns : Array Nat) : Array (Nat × Nat) :=
    (ns.foldl (fun (out, at_) n => (out.push (at_, n), at_ + n)) (#[], 0)).1
  let faces := runs (sc.faces.map (·.triangles.size / 3))
  let edges := runs (sc.edges.map (·.pointCount - 1))
  -- the marked faces: the one whose first vertex looks up, and the one that looks along +x
  let looks (d : Nat) : Option Nat := sc.faces.findIdx? fun f =>
    sc.vertices.get! (6 * (f.triangles.getD 0 0).toNat + d) > 0.99
  let bore := sc.faces.findIdx? (·.surface == "cylinder")
  -- the marked edges: the longest polyline whose points are all at the top, and the edge that
  -- joins the two ends of the plate nearest the viewer
  let top (e : CadView.Scene.Edge) : Bool :=
    (List.range e.pointCount).all fun i => (e.points.get! (3 * i + 2) - sc.box.hi.z).abs < 1e-6
  let ring := sc.edges.findIdx? fun e => top e && e.pointCount > 8
  let front := sc.edges.findIdx? fun e => top e && e.pointCount == 2 &&
    (List.range 2).all fun i => (e.points.get! (3 * i) - sc.box.hi.x).abs < 1e-6
  let span (rs : Array (Nat × Nat)) (i? : Option Nat) (c : UInt32) : Array Pass3D.Span :=
    match i?.bind (rs[·]?) with
    | some (first, n) => #[⟨first.toUInt32, n.toUInt32, c⟩]
    | none => #[]
  let inOrder (s : Array Pass3D.Span) : Array Pass3D.Span := s.qsort (·.first < ·.first)
  let (clip, normal) := (cadCam bx 0).matrices bx cadSide cadSide
  for (theme, clear, edge) in [("dark", (0x1E1E1EFF : UInt32), (0xCCCCCCFF : UInt32)),
      ("light", 0xFFFFFFFF, 0x3B3B3BFF)] do
    let st : Style :=
      { clear, face := 0xB4C3D2FF, edge, hidden := 0, width := (2 : Float).toFloat32.toBits }
    for (name, fs, es) in [("plain", #[], #[]),
        ("face", inOrder (span faces (looks 5) (shadedTo strong low) ++
          span faces (looks 3) (shadedTo light low)), #[]),
        ("bore", inOrder (span faces bore (shadedTo strong low) ++
          span faces (looks 5) (shadedTo light low)), #[]),
        ("edge", #[], inOrder (span edges ring strong ++ span edges front light))] do
      if name != "plain" && fs.size + es.size != 2 then
        throw (IO.userError s!"the plate's parts for the picture {name} are not found")
      let d : Draw := { mesh := 60, target := cadTarget, clip, normal, style := st,
                        faces := fs, edges := es }
      let a ← run #[.draw d]
      unless a == #[.done] do throw (IO.userError s!"the picture {name} was not drawn")
      let word (n : Nat) : ByteArray :=
        ⟨#[n.toUInt8, (n / 256).toUInt8, (n / 65536).toUInt8, (n / 16777216).toUInt8]⟩
      let px ← probeFrame cadTarget cadSide.toUInt32 cadSide.toUInt32
      let path := folder / s!"{name}-{theme}.png"
      unless ← Shot.save path.toString (word cadSide ++ word cadSide ++ word 1 ++ px) do
        throw (IO.userError s!"{path} was not written")

/-- What the test program of the 3D pass can run. -/
def program : LeanTests.Support.Program where
  name := "ideil-pass3d-test"
  opts := [
    ⟨"--record", "everything, and the golden picture written again"⟩,
    ⟨"--measure", "the upload and frame times of large meshes"⟩,
    ⟨"--measure-cad", "the times of the CAD view's meshes"⟩,
    ⟨"--measure-bodies", "the times of a cube cut into 27 bodies"⟩,
    ⟨"--pictures FOLDER [FLOOR]", "the pictures of the marked parts, written into FOLDER"⟩
  ]

end LeanTests.Pass3DGpu

open LeanTests.Pass3DGpu LeanTests.Support in
/-- The checks (`--all`), the timings under `--measure` or `--measure-cad`, or the pictures
(`--pictures`).
The scratch folder of `disableHomeFiles` (its trust file) is removed at the end (`withScratch`). -/
def main (args : List String) : IO UInt32 := withScratch do
  if let some code ← argsAnswered? program args then return code
  if args.isEmpty then return ← program.refuse "nothing is selected"
  disableHomeFiles
  probeInit
  if args.contains "--measure" then
    measure
    return 0
  if args.contains "--measure-cad" then
    measureCad
    return 0
  if args.contains "--measure-bodies" then
    measureBodies
    return 0
  if let some i := args.idxOf? "--pictures" then
    let some folder := args[i + 1]? | throw (IO.userError "--pictures needs a folder")
    pictures folder ((args[i + 2]?.bind String.toNat?).elim IdeilGui.Pass3D.markFloor (·.toUInt32))
    return 0
  let failed ← checks (args.contains "--record")
  if failed == 0 then IO.println "ideil-pass3d-test: all checks passed"
  return if failed == 0 then 0 else 1
