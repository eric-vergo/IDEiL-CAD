/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import IdeilGui.Pass3D

/-!
# The camera of the 3D pass and its meshes

Pure. The matrices that a draw of the 3D pass sends (`IdeilGui.Pass3D.Draw`), and the meshes it
uploads, are computed here, in 64-bit floats; only the results become 32-bit floats.

A scene can lie far from the origin, where a 32-bit float has too few digits: at `10 ^ 9` two
floats are 64 apart. So a mesh is recentered on the center of the scene's box in 64-bit floats
before anything becomes 32-bit (`vertexAt`, `pointAt`, `Pass3D.Mesh.ofFloats`), and the camera's
matrices take the recentered positions: their translation (the center less the camera's target) is
also computed in 64-bit floats.

The camera is plain fields (`Camera`): a target point, a view direction, an up direction, a scale
(half the height of the view at the target, in the scene's units), and for a perspective view a
vertical field of view. `Camera.matrices` gives the clip matrix for a target of `w × h` pixels and
the normal matrix:

* the view's frame has x to the right, y up and z toward the viewer: its axes are
  `right = unit (dir × up)`, `up' = right × dir` and `-dir` (an up direction along the view
  direction is replaced by the z axis, or the y axis when the view is along z);
* the orthographic projection maps the view's half-height `scale` to 1 and its half-width
  `scale × w / h` to 1; the depth covers the ball about the target that holds the box, from 0
  (nearest) to 1;
* the perspective projection puts the eye at the distance `scale / tan (fov / 2)` behind the target,
  so that the plane through the target shows the same half-height `scale`; its depth runs from the
  near plane (the ball's front, at least a thousandth of that distance) to the far plane (the ball's
  back);
* the normal matrix is the rotation into the light's frame, whose `z` points to the light
  (`Camera.light?`): the pass shades each face by the angle of its normal to the light.

## Main definitions

* `Vec3`, `Bounds`, `Camera`: the plain fields.
* `Camera.matrices`: the clip matrix and the normal matrix as words.
* `vertexAt`, `pointAt`, `Pass3D.Mesh.ofFloats`, `Pass3D.Mesh.ofTable`: a mesh recentered and in
  32-bit floats.
-/

namespace IdeilGui.Pass3DCamera

open IdeilGui.Pass3D

/-- A point or a direction, in 64-bit floats. -/
structure Vec3 where
  /-- Its x. -/
  x : Float
  /-- Its y. -/
  y : Float
  /-- Its z. -/
  z : Float
deriving Repr, Inhabited

namespace Vec3

/-- The sum. -/
def add (a b : Vec3) : Vec3 := ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩

/-- The difference `a - b`. -/
def sub (a b : Vec3) : Vec3 := ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩

/-- `a` times the number `k`. -/
def scale (k : Float) (a : Vec3) : Vec3 := ⟨k * a.x, k * a.y, k * a.z⟩

/-- The dot product. -/
def dot (a b : Vec3) : Float := a.x * b.x + a.y * b.y + a.z * b.z

/-- The cross product `a × b`. -/
def cross (a b : Vec3) : Vec3 :=
  ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x⟩

/-- The length. -/
def norm (a : Vec3) : Float := (a.dot a).sqrt

/-- `a` divided by its length; `fallback` when that length is 0 or not finite. -/
def unit (a : Vec3) (fallback : Vec3) : Vec3 :=
  let n := a.norm
  if n > 0 && n.isFinite then a.scale (1 / n) else fallback

end Vec3

/-- An axis-aligned box: its lowest and its highest corner. -/
structure Bounds where
  /-- The lowest corner. -/
  lo : Vec3
  /-- The highest corner. -/
  hi : Vec3
deriving Repr, Inhabited

/-- The center of a box, the point a mesh is recentered on; the origin for a box that is not
finite. -/
def Bounds.center (b : Bounds) : Vec3 :=
  let c := (b.lo.add b.hi).scale 0.5
  if c.x.isFinite && c.y.isFinite && c.z.isFinite then c else ⟨0, 0, 0⟩

/-- Half the diagonal of a box: the radius of the ball about its center that holds it (0 for a
box that is not finite). -/
def Bounds.radius (b : Bounds) : Float :=
  let r := 0.5 * (b.hi.sub b.lo).norm
  if r.isFinite then r else 0

/-- A camera as plain fields. -/
structure Camera where
  /-- The point the camera looks at. -/
  target : Vec3
  /-- The view direction, from the eye to the target (any length but 0). -/
  dir : Vec3
  /-- The up direction (any length but 0; only its part across `dir` counts). -/
  up : Vec3
  /-- Half the height of the view at the target, in the scene's units. -/
  scale : Float
  /-- A perspective view (the default is orthographic). -/
  perspective : Bool := false
  /-- The vertical field of view of a perspective view, in radians (the default is 45 degrees). -/
  fov : Float := 0.7853981633974483
  /-- The direction in the scene from which the light comes (any length but 0); `none` for a light
  at the viewer. -/
  light? : Option Vec3 := none
deriving Repr, Inhabited

/-- The axes of the view's frame in the scene's frame: right, up and back (toward the viewer). -/
def Camera.axes (c : Camera) : Vec3 × Vec3 × Vec3 :=
  let f := c.dir.unit ⟨0, 0, -1⟩
  let alt : Vec3 := if f.z.abs < 0.9 then ⟨0, 0, 1⟩ else ⟨0, 1, 0⟩
  let s := (f.cross c.up).unit ((f.cross alt).unit ⟨1, 0, 0⟩)
  (s, s.cross f, f.scale (-1))

/-- The product of two 4 × 4 matrices given by rows (the entry of row `i` and column `j` at
`4 * i + j`). -/
def mul4 (a b : Array Float) : Array Float :=
  (Array.range 16).map fun k =>
    let i := k / 4
    let j := k % 4
    (List.range 4).foldl (fun s m => s + a.getD (4 * i + m) 0 * b.getD (4 * m + j) 0) 0

/-- The words of a matrix of `n × n` floats given by rows, by columns, as 32-bit floats. -/
def colWords (n : Nat) (rows : Array Float) : Array UInt32 :=
  (Array.range (n * n)).map fun k =>
    (rows.getD (n * (k % n) + k / n) 0).toFloat32.toBits

/-- The clip matrix by rows, in 64-bit floats, for a target of `w × h` pixels and a mesh recentered
on the center of `box`. -/
def Camera.clipRows (c : Camera) (box : Bounds) (w h : Nat) : Array Float :=
  let (s, u, b) := c.axes
  let d := box.center.sub c.target
  let view : Array Float := #[s.x, s.y, s.z, s.dot d, u.x, u.y, u.z, u.dot d,
    b.x, b.y, b.z, b.dot d, 0, 0, 0, 1]
  let aspect := if h == 0 then 1 else w.toFloat / h.toFloat
  let scale := if c.scale > 0 && c.scale.isFinite then c.scale else 1
  let reach := d.norm + box.radius
  let reach := if reach > 0 && reach.isFinite then reach else scale
  if c.perspective then
    let fov := if c.fov > 0 && c.fov < 3.1 then c.fov else 0.7853981633974483
    let t := (fov / 2).tan
    let dist := scale / t
    let near := max (dist - reach) (dist / 1000)
    let far := dist + reach
    let proj : Array Float := #[1 / (aspect * t), 0, 0, 0, 0, 1 / t, 0, 0,
      0, 0, far / (near - far), far * near / (near - far), 0, 0, -1, 0]
    let back : Array Float := #[1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, -dist, 0, 0, 0, 1]
    mul4 proj (mul4 back view)
  else
    let proj : Array Float := #[1 / (scale * aspect), 0, 0, 0, 0, 1 / scale, 0, 0,
      0, 0, -1 / (2 * reach), 0.5, 0, 0, 0, 1]
    mul4 proj view

/-- The clip matrix and the normal matrix of a draw (`Pass3D.Draw.clip`, `Pass3D.Draw.normal`), by
columns as 32-bit floats, for a target of `w × h` pixels and a mesh recentered on the center of
`box` (`Pass3D.Mesh.ofFloats` with `box.center`). -/
def Camera.matrices (c : Camera) (box : Bounds) (w h : Nat) :
    Vector UInt32 16 × Vector UInt32 9 :=
  -- the light's frame is that of a camera that looks along the light
  let (s, u, b) := ((c.light?.map fun l => { c with dir := l.scale (-1) }).getD c).axes
  let rot : Array Float := #[s.x, s.y, s.z, u.x, u.y, u.z, b.x, b.y, b.z]
  (⟨colWords 4 (c.clipRows box w h), by simp [colWords]⟩, ⟨colWords 3 rot, by simp [colWords]⟩)

/-- A vertex of a mesh recentered on `c`: the position less `c` in 64-bit floats, then the
position and the normal as 32-bit floats. -/
def vertexAt (c p n : Vec3) : Vertex :=
  let q := p.sub c
  ⟨q.x.toFloat32.toBits, q.y.toFloat32.toBits, q.z.toFloat32.toBits, n.x.toFloat32.toBits,
    n.y.toFloat32.toBits, n.z.toFloat32.toBits⟩

/-- A point of an edge recentered on `c`, as `vertexAt` does it. -/
def pointAt (c p : Vec3) : Point :=
  let q := p.sub c
  ⟨q.x.toFloat32.toBits, q.y.toFloat32.toBits, q.z.toFloat32.toBits⟩

/-- The point of the three floats of `a` from `i` (0 where `a` ends). -/
def vecAt (a : FloatArray) (i : Nat) : Vec3 :=
  let at_ (j : Nat) : Float := if h : j < a.size then a[j] else 0
  ⟨at_ i, at_ (i + 1), at_ (i + 2)⟩

end IdeilGui.Pass3DCamera

namespace IdeilGui.Pass3D.Mesh

open IdeilGui.Pass3DCamera

/-- The mesh of a scene from its unboxed arrays (as `CadView.Scene` holds them), recentered on `c`
(the center of the scene's box): the vertex table `vs`, six floats a vertex (its position, then its
normal; a last incomplete vertex is dropped), the triangles `tris`, three vertex indices each (a
last incomplete triangle is dropped), and the polylines of the edges `lines`, three floats a point.
A polyline of `k` points gives `k - 1` segments. The work is linear in the size of the scene, and
is done once, for the upload. -/
def ofTable (c : Vec3) (vs : FloatArray) (tris : Array UInt32) (lines : Array FloatArray) :
    Mesh := Id.run do
  let verts := (Array.range (vs.size / 6)).map fun i =>
    vertexAt c (vecAt vs (6 * i)) (vecAt vs (6 * i + 3))
  let ts := (Array.range (tris.size / 3)).map fun i =>
    (⟨tris.getD (3 * i) 0, tris.getD (3 * i + 1) 0, tris.getD (3 * i + 2) 0⟩ : Tri)
  let mut points : Array Point := #[]
  let mut segs : Array UInt32 := #[]
  for line in lines do
    let k := line.size / 3
    let base := points.size
    for j in [0:k] do
      points := points.push (pointAt c (vecAt line (3 * j)))
      if j + 1 < k then segs := segs.push (base + j).toUInt32
  return { verts, tris := ts, points, segs }

/-- `ofTable` over boxed arrays of the same layout: `vs` six floats a vertex, `tris` three vertex
indices a triangle, `lines` the polylines, three floats a point; recentered on `c`. -/
def ofFloats (c : Vec3) (vs : Array Float) (tris : Array UInt32) (lines : Array (Array Float)) :
    Mesh :=
  ofTable c ⟨vs⟩ tris (lines.map (⟨·⟩))

end IdeilGui.Pass3D.Mesh
