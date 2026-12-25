/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import CadView.Cad.View
import CadView.Scene.Decode
import LeanTests.Support.Check
import LeanTests.Support.Timing

/-!
# Triangles with a stated bound: the tessellation of leancad's boundaries

Run from `LeanTests/StubUnits.lean` (alone: `IDEIL_TEST_UNITS=LeanTests.CadMesh.run`). The code
is `cadview/CadView/Cad/Mesh.lean` and `cadview/CadView/Cad/Mesh/`; the method and the bound are
in `docs/design/cad-mesh.md`.

* **Each kind against closed forms**: for a block, a ball, a cylinder, a cone, a frustum, a ring
  torus, an apple and a lemon, points sampled inside every triangle (never only at its corners) are
  within the stated bound of the face, by the closed-form distance to the face (the surface of
  revolution of a segment, an arc or a circle, measured in the half-plane through the axis); and
  points sampled on each face are within the bound of the face's triangles.
* **Closed and outward**: every segment of a triangle is shared by exactly two triangles, once
  each way, by the indices of the points; every triangle faces out of the solid; the volume of the
  triangles tends to the exact volume as the requested deviation falls.
* **Loops**: a plate with two holes (no triangle in a hole, the volume less both holes), a face of
  two patches (two blocks with faces in one plane), a cap of a ball, a ball with a hole through it,
  a cylinder cut at a slant, a cone cut off its axis, a block cut by a ball.
* **Shared edges**: the polyline of each edge and the boundary of both faces along it are the same
  points, bit for bit.
* **The counterexamples of the bound**: corners alone show no deviation; a triangle in a sphere
  deviates most at its centre, more than at the middles of its sides, by `R - √(R² - ρ²)`; a
  triangle on three rulings of a cylinder deviates by about the radius; a triangle of a torus at
  the outer equator deviates by more than a bound that uses `R` alone; a hole of radius 1/4
  drawn as 16 chords lies 0.0048 off the face.
* **Solids of several parts, both ways**: a cylinder cut at a slant, a block cut by a ball, a tiny
  cylinder on a large block, half a ring torus, two blocks, the plate, a block with a spherical
  hollow, a cap of a ball thinner than the deviation, and a ring torus less a ball at deviations
  where a refinement that flips by bound alone does not converge: points inside the triangles
  are within each face's bound of the solid, and points of the boundary, also near its edges,
  within the mesh's bound of the triangles (a signed distance from the parts' exact ones, which
  never reports a false violation).
* **Crossings**: rings cut by planes, cylinders, a cone and a ball, and quadrics that cross, are
  closed, within the bound both ways and of the volume that the kernel encloses for the recipe; the
  bound of a chord covers points of its arc and falls with its length. Two rings that meet have
  traced edges: the triangles close up, and no bound is stated. So it is for the corner and the core
  of a cube that turned tools cut, whose volumes lie in the bounds from the recipe.
* **Rows of holes**: plates with three, four and sixteen holes in line close up.
* **Edges**: the arcs of half a thin cylinder at a large deviation turn by at most 45° from chord
  to chord, the condition the derivation of the bound needs.
* **What is not covered**: a face of a two-sheeted quadric gets no triangles. Its edges are
  drawn, the message names the kind, and the scene states no bound. A requested deviation of 0,
  below 0, NaN or infinite draws no faces and states no bound, and the message says why.
* **The scene**: it is written and read back; each face is the face of the boundary at its place,
  its identifier gives its surface's index and side, also for a whole face beside faces with
  edges. Every part is labeled approximate. A named solid passes the names on to its faces
  and edges. Unnamed parts have empty tags. Source ranges are empty.
* **Time** (`LeanTests.CadMesh.timing`, a timing unit): a ball cut close to its pole at a deviation
  of 0.003, some 40,000 triangles, in at most 10 s of CPU time.
-/

namespace LeanTests.CadMesh

open LeanKernel
open LeanKernel.Solid (cuts block cylinder frustum ring halfSpace quadric)
open CadView.Cad.Mesh (Mesh MeshFace tessellate faceId Path P2 segQuad)
open LeanTests.Support (Check)

/-- The chart of the tessellation (not leancad's `Chart`). -/
abbrev MChart := CadView.Cad.Mesh.Chart

/-! ## Measures of a mesh -/

/-- The point `(x, y, z)`. -/
def p3 (x y z : Float) : F3 := ⟨x, y, z⟩

/-- The length of `a`. -/
def len (a : F3) : Float := F3.len a

/-- The boundary of `s`, or leancad's reason. -/
def boundary (s : Solid) : Except String Brep := (Brep.make s).mapError (·.why)

/-- The drawn triangles of the face `f` of `m` (those whose corners stand for three points), as
the indices of their points, with the parameters of their corners. -/
def drawn (f : MeshFace) : Array ((Nat × Nat × Nat) × (P2 × P2 × P2)) :=
  match f.sheet with
  | .error _ => #[]
  | .ok s => s.tris.filterMap fun (a, b, c) =>
    let (ka, kb, kc) := (s.corners[a]!, s.corners[b]!, s.corners[c]!)
    if ka.point == kb.point || kb.point == kc.point || kc.point == ka.point then none
    else some ((ka.point, kb.point, kc.point), (ka.at_, kb.at_, kc.at_))

/-- The number of drawn triangles of `m`. -/
def triCount (m : Mesh) : Nat := m.faces.foldl (fun n f => n + (drawn f).size) 0

/-- The directed segments of the drawn triangles of `m` that are not matched by exactly one
segment the other way, and not used once: 0 for a closed surface whose triangles agree in
orientation. -/
def unpaired (m : Mesh) : Nat := Id.run do
  let mut count : Std.HashMap (Nat × Nat) Nat := {}
  for f in m.faces do
    for ((a, b, c), _) in drawn f do
      for k in [(a, b), (b, c), (c, a)] do
        count := count.insert k (count.getD k 0 + 1)
  let mut bad := 0
  for ((x, y), n) in count.toList do
    if n != 1 || count.getD (y, x) 0 != 1 then bad := bad + 1
  return bad

/-- The directed segments of the drawn triangles of `m` that one face uses twice, or that all faces
together do not use as often one way as the other: 0 for a closed surface that may lie on itself.
Where two surfaces touch, the solid between them is thinner than the bound, and the flat triangles
of its two sides can have the same corners. -/
def unbalanced (m : Mesh) : Nat := Id.run do
  let mut count : Std.HashMap (Nat × Nat) Nat := {}
  let mut bad := 0
  for f in m.faces do
    let mut own : Std.HashMap (Nat × Nat) Unit := {}
    for ((a, b, c), _) in drawn f do
      for k in [(a, b), (b, c), (c, a)] do
        if own.contains k then bad := bad + 1
        own := own.insert k ()
        count := count.insert k (count.getD k 0 + 1)
  for ((x, y), n) in count.toList do
    if count.getD (y, x) 0 != n then bad := bad + 1
  return bad

/-- The volume that the drawn triangles of `m` enclose. -/
def volume (m : Mesh) : Float :=
  m.faces.foldl (init := 0) fun v f => (drawn f).foldl (init := v) fun v ((a, b, c), _) =>
    let (pa, pb, pc) := (m.points[a]!, m.points[b]!, m.points[c]!)
    v + V3.dot pa (V3.cross pb pc) / 6

/-- The drawn triangles of `m` that do not face out of the solid: their normal makes an angle of
more than 90° with the face's normal at the point of the surface nearest their centre. -/
def inward (m : Mesh) : Nat :=
  m.faces.foldl (init := 0) fun n f =>
    match f.sheet with
    | .error _ => n
    | .ok s => (drawn f).foldl (init := n) fun n ((a, b, c), _) =>
      let (x, y, z) := (m.points[a]!, m.points[b]!, m.points[c]!)
      let nrm := V3.cross (y - x) (z - x)
      let g := V3.smul (1 / 3) (x + y + z)
      if V3.dot nrm (s.chart.normal (s.chart.param g)) ≤ 0 then n + 1 else n

/-- Points inside the triangle `a, b, c`: 28 points of a grid of barycentric coordinates, none
of them a corner or on a side. -/
def inner (a b c : F3) : Array F3 := Id.run do
  let mut out := #[]
  for i in [0:7] do
    for j in [0:7 - i] do
      let (l1, l2) := ((i.toFloat + 0.5) / 7.5, (j.toFloat + 0.5) / 7.5)
      out := out.push (a + V3.smul l1 (b - a) + V3.smul l2 (c - a))
  return out

/-- The largest of `dist` over the points inside the drawn triangles of `f` (`inner`). -/
def worstInside (m : Mesh) (f : MeshFace) (dist : F3 → Float) : Float :=
  (drawn f).foldl (init := 0) fun w ((a, b, c), _) =>
    (inner m.points[a]! m.points[b]! m.points[c]!).foldl (fun w p => max w (dist p)) w

/-- The largest of `dist` over the corners of the drawn triangles of `f`. -/
def worstCorners (m : Mesh) (f : MeshFace) (dist : F3 → Float) : Float :=
  (drawn f).foldl (init := 0) fun w ((a, b, c), _) =>
    max w (max (dist m.points[a]!) (max (dist m.points[b]!) (dist m.points[c]!)))

/-- The rounding allowed on top of a bound in these checks: the bound leaves out the rounding of
floating point, some units of the last place of the coordinates (here at most 10). -/
def slack : Float := 1e-12

/-- The distance from `p` to the triangle `a, b, c` (the closest point by its region, as in
C. Ericson, "Real-Time Collision Detection", 5.1.5). -/
def triDist (p a b c : F3) : Float :=
  let ab := b - a
  let ac := c - a
  let ap := p - a
  let d1 := V3.dot ab ap
  let d2 := V3.dot ac ap
  if d1 ≤ 0 && d2 ≤ 0 then len ap else
  let bp := p - b
  let d3 := V3.dot ab bp
  let d4 := V3.dot ac bp
  if d3 ≥ 0 && d4 ≤ d3 then len bp else
  let vc := d1 * d4 - d3 * d2
  if vc ≤ 0 && d1 ≥ 0 && d3 ≤ 0 then len (p - (a + V3.smul (d1 / (d1 - d3)) ab)) else
  let cp := p - c
  let d5 := V3.dot ab cp
  let d6 := V3.dot ac cp
  if d6 ≥ 0 && d5 ≤ d6 then len cp else
  let vb := d5 * d2 - d1 * d6
  if vb ≤ 0 && d2 ≥ 0 && d6 ≤ 0 then len (p - (a + V3.smul (d2 / (d2 - d6)) ac)) else
  let va := d3 * d6 - d5 * d4
  if va ≤ 0 && d4 - d3 ≥ 0 && d5 - d6 ≥ 0 then
    len (p - (b + V3.smul ((d4 - d3) / ((d4 - d3) + (d5 - d6))) (c - b)))
  else
    let den := 1 / (va + vb + vc)
    len (p - (a + V3.smul (vb * den) ab + V3.smul (vc * den) ac))

/-- The distance from `p` to the nearest drawn triangle of `f`. -/
def toTriangles (m : Mesh) (f : MeshFace) (p : F3) : Float :=
  (drawn f).foldl (init := 1e308) fun d ((a, b, c), _) =>
    min d (triDist p m.points[a]! m.points[b]! m.points[c]!)

/-! ## Faces in closed form -/

/-- The distance in the plane from `(x, y)` to the segment from `(x₀, y₀)` to `(x₁, y₁)`. -/
def segDist2 (x y x₀ y₀ x₁ y₁ : Float) : Float :=
  let (dx, dy) := (x₁ - x₀, y₁ - y₀)
  let l2 := dx * dx + dy * dy
  let t := if l2 == 0 then 0 else max 0 (min 1 (((x - x₀) * dx + (y - y₀) * dy) / l2))
  let (ex, ey) := (x - x₀ - t * dx, y - y₀ - t * dy)
  (ex * ex + ey * ey).sqrt

/-- The coordinates of `p` about the z axis: distance from the axis, and height. -/
def meridian (p : F3) : Float × Float := ((p.x * p.x + p.y * p.y).sqrt, p.z)

/-- The distance from `p` to the surface turned about the z axis from the segment from
`(ρ₀, z₀)` to `(ρ₁, z₁)` of the half-plane. -/
def turnedSeg (ρ₀ z₀ ρ₁ z₁ : Float) (p : F3) : Float :=
  let (ρ, z) := meridian p; segDist2 ρ z ρ₀ z₀ ρ₁ z₁

/-- The distance from `p` to the surface turned about the z axis from the circle of radius `r`
about `(R, 0)` of the half-plane, kept where the distance from the axis is not negative (a ring,
an apple or a lemon). -/
def turnedCircle (R r : Float) (p : F3) : Float :=
  let (ρ, z) := meridian p
  -- The circle's points at the axis, where an apple or a lemon closes.
  let h := (r * r - R * R).sqrt
  let d := (((ρ - R) * (ρ - R) + z * z).sqrt - r).abs
  if R ≥ r then d
  else
    -- The nearest point of the full circle may lie past the axis; then a pole is nearer.
    let along := Float.atan2 z (ρ - R)
    let v0 := Float.acos (-R / r)
    if along.abs ≤ v0 then d else min (segDist2 ρ z 0 h 0 h) (segDist2 ρ z 0 (-h) 0 (-h))

/-- Points of the surface turned about the z axis from the curve `f` of the half-plane (its
distance from the axis and its height at `t` from 0 to 1), `n` by `n`. -/
def turnedPoints (f : Float → Float × Float) (n : Nat) : Array F3 := Id.run do
  let mut out := #[]
  for i in [0:n] do
    for j in [0:n + 1] do
      let a := 2 * CadView.Cad.Mesh.pi * (i.toFloat + 0.37) / n.toFloat
      let (ρ, z) := f (j.toFloat / n.toFloat)
      out := out.push (p3 (ρ * a.cos) (ρ * a.sin) z)
  return out

/-! ## Distances to a solid made of simple parts

The distance checks of solids made of several parts (cut, united or less a part) go through a
signed distance built from the parts' exact signed distances: the least of them for a union, the
largest for an intersection, and the largest of the first and the second turned round for a
difference. Its size is at most the distance to the solid's boundary, so a point found further
from the boundary than a bound is truly further: these checks never report a false violation. The
points of the boundary are points of the parts' surfaces that the signed distance puts on the
boundary, with the solid on one side and space on the other. -/

/-- The signed distance from `p` to the box from `lo` to `hi`: negative inside. -/
def sdBox (lo hi : F3) (p : F3) : Float :=
  let c := V3.smul 0.5 (lo + hi)
  let h := V3.smul 0.5 (hi - lo)
  let q := p - c
  let (x, y, z) := (q.x.abs - h.x, q.y.abs - h.y, q.z.abs - h.z)
  let out := (max x 0 ^ 2 + max y 0 ^ 2 + max z 0 ^ 2).sqrt
  out + min (max x (max y z)) 0

/-- The signed distance from `p` to the ball of radius `r` about `c`. -/
def sdBall (c : F3) (r : Float) (p : F3) : Float := len (p - c) - r

/-- The signed distance from `p` to the half-space `n · x ≤ d`. -/
def sdHalf (n : F3) (d : Float) (p : F3) : Float := (V3.dot n p - d) / len n

/-- The signed distance from `p` to the cylinder of radius `r` from `a` to `b` (I. Quílez, "distance
functions", the exact capped cylinder). -/
def sdCyl (a b : F3) (r : Float) (p : F3) : Float :=
  let ba := b - a
  let pa := p - a
  let baba := V3.dot ba ba
  let paba := V3.dot pa ba
  let x := len (V3.smul baba pa - V3.smul paba ba) - r * baba
  let y := (paba - baba * 0.5).abs - baba * 0.5
  let (x2, y2) := (x * x, y * y * baba)
  let d := if max x y < 0 then -(min x2 y2)
    else (if x > 0 then x2 else 0) + (if y > 0 then y2 else 0)
  (if d < 0 then -1 else 1) * d.abs.sqrt / baba

/-- The signed distance from `p` to the ring torus about the z axis through the origin, the circle
of radius `r` at `R` from the axis turned about it. -/
def sdRing (R r : Float) (p : F3) : Float :=
  let (ρ, z) := meridian p
  ((ρ - R) ^ 2 + z * z).sqrt - r

/-- The signed distance from `p` to the pointed cone about the z axis with its base of radius `r` at
height 0 and its tip at height `h`. -/
def sdCone (r h : Float) (p : F3) : Float :=
  let (ρ, z) := meridian p
  let d := min (turnedSeg r 0 0 h p) (turnedSeg 0 0 r 0 p)
  if z > 0 && ρ / r + z / h < 1 then -d else d

/-- The nearest point to `p` of the round surface of the cone of `sdCone r h`, or, for a point past
the tip or the base, of the same line turned about the axis. -/
def onCone (r h : Float) (p : F3) : F3 :=
  let (ρ, z) := meridian p
  let t := (ρ * r + (h - z) * h) / (r * r + h * h)
  let (c, s) := if ρ == 0 then (1, 0) else (p.x / ρ, p.y / ρ)
  let ρ' := (t * r).abs
  p3 (ρ' * c) (ρ' * s) (h - t * h)

/-- The nearest point to `p` of the plane `n · x = d`. -/
def onPlane (n : F3) (d : Float) (p : F3) : F3 := p - V3.smul ((V3.dot n p - d) / V3.dot n n) n

/-- The nearest point to `p` of the sphere of radius `r` about `c` (`p` itself at the centre). -/
def onSphere (c : F3) (r : Float) (p : F3) : F3 :=
  let d := p - c
  if len d == 0 then p else c + V3.smul (r / len d) d

/-- The nearest point to `p` of the round surface of the cylinder of radius `r` about the line
through `a` along `b - a`, with no ends. -/
def onTube (a b : F3) (r : Float) (p : F3) : F3 :=
  let u := V3.smul (1 / len (b - a)) (b - a)
  let q := a + V3.smul (V3.dot (p - a) u) u
  if len (p - q) == 0 then p else q + V3.smul (r / len (p - q)) (p - q)

/-- The nearest point to `p` of the ring torus of `sdRing R r`. -/
def onRing (R r : Float) (p : F3) : F3 :=
  let (ρ, _) := meridian p
  let c := if ρ == 0 then p3 R 0 0 else p3 (R * p.x / ρ) (R * p.y / ρ) 0
  onSphere c r p

/-- The six planes of the faces of the box from `lo` to `hi`, as nearest-point maps. -/
def boxSheets (lo hi : F3) : Array (F3 → F3) :=
  #[onPlane (p3 1 0 0) lo.x, onPlane (p3 1 0 0) hi.x, onPlane (p3 0 1 0) lo.y,
    onPlane (p3 0 1 0) hi.y, onPlane (p3 0 0 1) lo.z, onPlane (p3 0 0 1) hi.z]

/-- Whether `p` lies on the boundary of the solid of the signed distance `sd`: `sd p` is rounding
from 0, and of the points a millionth away along the axes, some lie inside and some outside. -/
def onBoundary (sd : F3 → Float) (p : F3) : Bool :=
  let e := 1e-6
  let ds := #[p3 e 0 0, p3 (-e) 0 0, p3 0 e 0, p3 0 (-e) 0, p3 0 0 e, p3 0 0 (-e)].map
    fun d => sd (p + d)
  (sd p).abs ≤ 1e-9 * (1 + len p) && ds.any (· > 0) && ds.any (· < 0)

/-- `n` points spread over the box from `lo` to `hi` (an additive sequence with irrational steps,
so that they do not line up with the solids' faces). -/
def spread (lo hi : F3) (n : Nat) : Array F3 :=
  (Array.range n).map fun i =>
    let t := i.toFloat + 0.5
    let f := fun (a : Float) => t * a - (t * a).floor
    p3 (lo.x + f 0.7548776662466927 * (hi.x - lo.x)) (lo.y + f 0.5698402909980532 * (hi.y - lo.y))
      (lo.z + f 0.4142135623730950 * (hi.z - lo.z))

/-- Points of the boundary of the solid of `sd`: points of `spread lo hi n` and points near the
polylines of the edges of `m` (moved by up to the requested deviation in fourteen directions),
each carried to its nearest point on each sheet of `sheets`, kept where it lies on the boundary. -/
def boundaryPoints (m : Mesh) (sd : F3 → Float) (sheets : Array (F3 → F3)) (lo hi : F3)
    (n : Nat) : Array F3 := Id.run do
  let dirs : Array F3 := #[p3 1 0 0, p3 (-1) 0 0, p3 0 1 0, p3 0 (-1) 0, p3 0 0 1, p3 0 0 (-1),
    p3 1 1 1, p3 1 1 (-1), p3 1 (-1) 1, p3 1 (-1) (-1), p3 (-1) 1 1, p3 (-1) 1 (-1),
    p3 (-1) (-1) 1, p3 (-1) (-1) (-1)]
  let mut near : Array F3 := #[]
  for e in m.edges do
    let step := max 1 (e.points.size / 6)
    for k in [0:e.points.size] do
      if k % step != 0 then continue
      let q := m.points[e.points[k]!]!
      for d in dirs do
        for f in #[0.05, 0.4, 1.0] do
          near := near.push (q + V3.smul (f * m.deviation / len d) d)
  let mut out : Array F3 := #[]
  for p in spread lo hi n ++ near do
    for s in sheets do
      let q := s p
      if onBoundary sd q then out := out.push q
  return out

/-- The drawn triangles of `m` by the cells of a grid of side `h` that their boxes, grown by `g`,
meet, for finding the triangles within `g` of a point. -/
def cellsOf (m : Mesh) (h g : Float) : Std.HashMap (Int × Int × Int) (Array (Nat × Nat × Nat)) :=
  Id.run do
  let cell := fun (x : Float) => (x / h).floor.toInt64.toInt
  let mut grid : Std.HashMap (Int × Int × Int) (Array (Nat × Nat × Nat)) := {}
  for f in m.faces do
    for ((a, b, c), _) in drawn f do
      let ps := #[m.points[a]!, m.points[b]!, m.points[c]!]
      let lo := ps.foldl (fun l p => p3 (min l.x p.x) (min l.y p.y) (min l.z p.z)) ps[0]!
      let hi := ps.foldl (fun l p => p3 (max l.x p.x) (max l.y p.y) (max l.z p.z)) ps[0]!
      for i in [0:(cell (hi.x + g) - cell (lo.x - g)).toNat + 1] do
        for j in [0:(cell (hi.y + g) - cell (lo.y - g)).toNat + 1] do
          for k in [0:(cell (hi.z + g) - cell (lo.z - g)).toNat + 1] do
            let key := (cell (lo.x - g) + i, cell (lo.y - g) + j, cell (lo.z - g) + k)
            grid := grid.insert key ((grid.getD key #[]).push (a, b, c))
  return grid

/-- The checks of the solid of the signed distance `sd` against its mesh `m`, named `what`, both
ways: (a) points inside every drawn triangle of each face lie within the face's bound of the
boundary (by `|sd|`, at most the distance); (b) points of the boundary (`boundaryPoints`, at
least `min` of them) lie within the mesh's bound of the drawn triangles. -/
def csgChecks (check : Check) (what : String) (m : Mesh) (sd : F3 → Float)
    (sheets : Array (F3 → F3)) (lo hi : F3) (atLeast : Nat := 50) : IO Unit := do
  let mut worst := 0.0
  let mut over : Array String := #[]
  for f in m.faces do
    let w := worstInside m f fun p => (sd p).abs
    worst := max worst (w / max f.bound 1e-300)
    if w > f.bound + slack then over := over.push s!"{f.kind}: {w} against {f.bound}"
  check s!"cad mesh: the triangles of {what} lie within each face's bound of the solid"
    over.isEmpty s!"{over}; largest share of a bound {worst}"
  let bound := m.bound?.getD 0
  let pts := boundaryPoints m sd sheets lo hi 400
  let grid := cellsOf m (len (hi - lo) / 64) (bound + slack)
  let h := len (hi - lo) / 64
  let cell := fun (x : Float) => (x / h).floor.toInt64.toInt
  let far := pts.filter fun p =>
    let ts := grid.getD (cell p.x, cell p.y, cell p.z) #[]
    let d := ts.foldl (fun d (a, b, c) =>
      min d (triDist p m.points[a]! m.points[b]! m.points[c]!)) 1e308
    d > bound + slack
  check s!"cad mesh: the points of the boundary of {what} lie within the bound of its triangles"
    (far.isEmpty && pts.size ≥ atLeast && bound > 0)
    s!"{far.size} of {pts.size} points further than {bound}: \
      {far.toList.take 3 |>.map fun p => (p.x, p.y, p.z)}"

/-! ## The checks of a solid -/

/-- The mesh of `s` for the deviation `δ`, or why there is none. -/
def meshOf (s : Solid) (δ : Float) : Except String (Brep × Mesh) := do
  let b ← boundary s
  return (b, tessellate b δ)

/-- The checks that hold for every solid that is drawn with a bound, named `what`: a bound is
stated and is at most `δ`; every face has triangles; the surface is closed and its triangles face
out. With `touching`, for a solid with a point where two of its surfaces touch, the closed surface
may lie on itself (`unbalanced`). -/
def closedChecks (check : Check) (what : String) (m : Mesh) (δ : Float)
    (touching : Bool := false) : IO Unit := do
  let bound := m.bound?
  check s!"cad mesh: {what} states a bound of at most the requested deviation"
    (bound.any (· ≤ δ)) s!"{bound}"
  let missing := m.faces.filter (·.sheet.toOption.isNone)
  check s!"cad mesh: every face of {what} has triangles" missing.isEmpty
    s!"{missing.map fun f => (f.kind, match f.sheet with | .error e => e | .ok _ => "")}"
  if touching then
    check s!"cad mesh: the triangles of {what} close up, each segment as often each way"
      (unbalanced m == 0) s!"{unbalanced m} directed segments unmatched of {3 * triCount m}"
  else
    check s!"cad mesh: the triangles of {what} close up, each segment once each way"
      (unpaired m == 0) s!"{unpaired m} directed segments unmatched of {3 * triCount m}"
  check s!"cad mesh: every triangle of {what} faces out" (inward m == 0)
    s!"{inward m} of {triCount m} face in"

/-- The checks for a solid some of whose edges leancad follows in floating point, named `what`: no
bound is stated, every face has triangles, and they close up and face out. -/
def followedChecks (check : Check) (what : String) (m : Mesh) : IO Unit := do
  check s!"cad mesh: {what} states no bound" m.bound?.isNone s!"{m.bound?}"
  let missing := m.faces.filter (·.sheet.toOption.isNone)
  check s!"cad mesh: every face of {what} has triangles" missing.isEmpty
    s!"{missing.map fun f => (f.kind, match f.sheet with | .error e => e | .ok _ => "")}"
  check s!"cad mesh: the triangles of {what} close up, each segment once each way"
    (unpaired m == 0) s!"{unpaired m} directed segments unmatched of {3 * triCount m}"
  check s!"cad mesh: every triangle of {what} faces out" (inward m == 0)
    s!"{inward m} of {triCount m} face in"

/-- The checks of `closedChecks`, and the volume within the bound times `area` (the area of the
solid's boundary) of `exact`. -/
def closedSolid (check : Check) (what : String) (m : Mesh) (δ exact area : Float) : IO Unit := do
  closedChecks check what m δ
  let bound := m.bound?
  let v := volume m
  let d := bound.getD δ
  check s!"cad mesh: the volume of {what} is within the bound times the area of the exact volume"
    ((v - exact).abs ≤ d * area * 1.0001 + 1e-9) s!"{v} against {exact}, bound {d}"

/-- The check that every point inside each drawn triangle of the face `f` of `m` lies within
the bound of `f` by `dist`, the distance to the face, named `what`. -/
def nearFace (check : Check) (what : String) (m : Mesh) (f : MeshFace) (dist : F3 → Float) :
    IO Unit := do
  let w := worstInside m f dist
  check s!"cad mesh: the triangles of {what} lie within the face's bound of the face"
    (w ≤ f.bound + slack && (drawn f).size > 0) s!"{w} against the bound {f.bound}"

/-- The check that every point of `ps` (points of the face `f`) lies within the bound of `f` of
the face's triangles, named `what`. -/
def nearMesh (check : Check) (what : String) (m : Mesh) (f : MeshFace) (ps : Array F3) :
    IO Unit := do
  let w := ps.foldl (fun w p => max w (toTriangles m f p)) 0
  check s!"cad mesh: the points of {what} lie within the face's bound of its triangles"
    (w ≤ f.bound + slack && (drawn f).size > 0) s!"{w} against the bound {f.bound}"

/-- The faces of `m` of the kind `kind`. -/
def facesOf (m : Mesh) (kind : String) : Array MeshFace := m.faces.filter (·.kind == kind)

/-- The checks of the faces of kind `kind` of `m`, named `what`: points inside their triangles
are within each face's bound of the faces by `dist` (the distance to the union of these faces),
and the points `ps` of the faces are within the largest bound of the faces' triangles. -/
def kindChecks (check : Check) (what : String) (m : Mesh) (kind : String) (dist : F3 → Float)
    (ps : Array F3) : IO Unit := do
  let fs := facesOf m kind
  if fs.isEmpty then check s!"cad mesh: {what} has a face of kind {kind}" false ""
  for f in fs do
    nearFace check s!"the {kind} of {what}" m f dist
  let bound := fs.foldl (fun b f => max b f.bound) 0
  let w := ps.foldl (fun w p => max w (fs.foldl (fun d f => min d (toTriangles m f p)) 1e308)) 0
  check s!"cad mesh: the points of the {kind} of {what} lie within the bound of its triangles"
    (w ≤ bound + slack) s!"{w} against the bound {bound}"

/-- The checks of one solid named `what`: the closed checks, then for each kind of face the
closed-form distance both ways (`kindChecks`). -/
def solidChecks (check : Check) (what : String) (s : Solid) (δ exact area : Float)
    (kinds : List (String × (F3 → Float) × Array F3)) : IO (Option Mesh) := do
  match meshOf s δ with
  | .error e => check s!"cad mesh: {what} has a boundary" false e; return none
  | .ok (_, m) =>
    closedSolid check what m δ exact area
    for (kind, dist, ps) in kinds do
      kindChecks check what m kind dist ps
    return some m

/-! ## Solids and their exact measures -/

/-- π. -/
def pi : Float := CadView.Cad.Mesh.pi

/-- The volume and the area of the solid turned about the z axis from the part of the disc of
radius `r` about `(R, 0)` where the distance from the axis is not negative (an apple or a lemon),
by the midpoint rule over 200000 strips for the volume, and by the closed form of the area of a
surface of revolution, `2π r (2 R v₀ + 2 r sin v₀)` with `cos v₀ = -R / r`. -/
def spindle (R r : Float) : Float × Float := Id.run do
  let lo := max 0 (R - r)
  let hi := R + r
  let n := 200000
  let mut v := 0.0
  for i in [0:n] do
    let ρ := lo + (hi - lo) * (i.toFloat + 0.5) / n.toFloat
    v := v + 2 * pi * ρ * 2 * (r * r - (ρ - R) * (ρ - R)).sqrt * (hi - lo) / n.toFloat
  let v0 := Float.acos (-R / r)
  return (v, 2 * pi * r * (2 * R * v0 + 2 * r * v0.sin))

/-- The distance from `p` to the boundary of the box from `lo` to `hi`. -/
def boxDist (lo hi : F3) (p : F3) : Float :=
  let out (x a b : Float) : Float := max 0 (max (a - x) (x - b))
  let (ox, oy, oz) := (out p.x lo.x hi.x, out p.y lo.y hi.y, out p.z lo.z hi.z)
  if ox == 0 && oy == 0 && oz == 0 then
    [p.x - lo.x, hi.x - p.x, p.y - lo.y, hi.y - p.y, p.z - lo.z, hi.z - p.z].foldl min 1e308
  else (ox * ox + oy * oy + oz * oz).sqrt

/-- Points of the faces of the box from `lo` to `hi`, 6 by 6 on each face. -/
def boxPoints (lo hi : F3) : Array F3 := Id.run do
  let mut out := #[]
  for i in [0:6] do
    for j in [0:6] do
      let (a, b) := ((i.toFloat + 0.5) / 6, (j.toFloat + 0.5) / 6)
      let x := lo.x + a * (hi.x - lo.x)
      let y := lo.y + b * (hi.y - lo.y)
      let y' := lo.y + a * (hi.y - lo.y)
      let z := lo.z + b * (hi.z - lo.z)
      out := out ++ #[p3 x y lo.z, p3 x y hi.z, p3 x lo.y z, p3 x hi.y z, p3 lo.x y' z,
        p3 hi.x y' z]
  return out

/-- The distance from `p` to the top face of the plate from `(0, 0)` to `(4, 2)` at height
`h`, less the discs of radius 1/4 about `(1, 1)` and `(3, 1)`. -/
def plateFace (h : Float) (p : F3) : Float :=
  let rect := max 0 (max (max (-p.x) (p.x - 4)) (max (-p.y) (p.y - 2)))
  let hole (cx : Float) : Float := max 0 (0.25 - ((p.x - cx) ^ 2 + (p.y - 1) ^ 2).sqrt)
  let out := max rect (max (hole 1) (hole 3))
  ((p.z - h) ^ 2 + out * out).sqrt

/-! ## The counterexamples of the bound -/

/-- The largest distance from the origin's sphere of radius `R` over `ps`. -/
def offSphere (R : Float) (ps : Array F3) : Float := ps.foldl (fun w p => max w (len p - R).abs) 0

/-- The checks of the counterexamples (see the module docstring). -/
def counterexamples (check : Check) : IO Unit := do
  -- A triangle in the unit sphere with circumradius 0.1, centred on the x axis.
  let θ := Float.asin 0.1
  let corners := (Array.range 3).map fun k =>
    let φ := 2 * pi * k.toFloat / 3
    p3 θ.cos (θ.sin * φ.cos) (θ.sin * φ.sin)
  let (a, b, c) := (corners[0]!, corners[1]!, corners[2]!)
  let centre := V3.smul (1 / 3) (a + b + c)
  let mids := #[V3.smul 0.5 (a + b), V3.smul 0.5 (b + c), V3.smul 0.5 (c + a)]
  let atCentre := offSphere 1 #[centre]
  let atMids := offSphere 1 mids
  check "cad mesh: the corners of a triangle in a sphere show no deviation"
    (offSphere 1 corners < 1e-15) s!"{offSphere 1 corners}"
  check "cad mesh: a triangle in a sphere deviates most at its centre, R - √(R² - ρ²)"
    ((atCentre - (1 - (1 - 0.01 : Float).sqrt)).abs < 1e-12 && atCentre > atMids &&
      (atCentre - 0.00501).abs < 0.00001 && (atMids - 0.00376).abs < 0.00001)
    s!"centre {atCentre}, middles of the sides {atMids}"
  match CadView.Cad.Mesh.Chart.of? (.sphere (vec 0 0 0) 1) true with
  | .error e => check "cad mesh: the chart of a sphere" false e
  | .ok ch =>
    let q := ch.quadOf (corners.map ch.param)
    check "cad mesh: the bound of a triangle in a sphere covers its centre" (q ≥ atCentre)
      s!"{q} against {atCentre}"
  -- A triangle of a cylinder of radius 1 on three rulings 120° apart.
  match CadView.Cad.Mesh.Chart.of? (.cyl (vec 0 0 0) (vec 0 0 1) 1) true with
  | .error e => check "cad mesh: the chart of a cylinder" false e
  | .ok ch =>
    let ps : Array P2 := #[⟨0, 0⟩, ⟨2 * pi / 3, 1⟩, ⟨4 * pi / 3, 0.5⟩]
    let xs := ps.map ch.point
    let w := (inner xs[0]! xs[1]! xs[2]!).foldl (fun w p =>
      max w (((p.x * p.x + p.y * p.y).sqrt - 1).abs)) 0
    let q := ch.quadOf ps
    check "cad mesh: a triangle on three rulings of a cylinder deviates by about its radius"
      (w > 0.9 && q ≥ w) s!"measured {w}, bound {q}"
  -- A triangle of the torus R = 3, r = 1 at the outer equator, at 32 steps round the axis.
  match CadView.Cad.Mesh.Chart.of? (.torus (vec 0 0 0) (vec 0 0 1) 3 1) true with
  | .error e => check "cad mesh: the chart of a torus" false e
  | .ok ch =>
    let du := 2 * pi / 32
    let ε := 0.01
    let ps : Array P2 := #[⟨0, -ε⟩, ⟨du, -ε⟩, ⟨du / 2, ε⟩]
    let xs := ps.map ch.point
    -- Points inside, and near the middle of the side along the equator.
    let side := xs[0]! + V3.smul 0.5 (xs[1]! - xs[0]!) + V3.smul 0.001 (xs[2]! - xs[0]!)
    let w := (inner xs[0]! xs[1]! xs[2]!).push side
      |>.foldl (fun w p => max w (turnedCircle 3 1 p)) 0
    let q := ch.quadOf ps
    -- The bound with R in place of the largest distance from the axis, R + r.
    let rOnly := (3 * du * du + 2 * 1 * ε.sin * du * (2 * ε) + 1 * (2 * ε) * (2 * ε)) / 8
    check "cad mesh: a triangle at a torus's outer equator deviates more than a bound with R alone"
      (w > rOnly && (rOnly - 0.01445).abs < 0.0001 && w > 0.019 && q ≥ w &&
        (q - 0.01926).abs < 0.0002)
      s!"measured {w}, bound with R alone {rOnly}, bound {q}"
  -- The hole of radius 1/4 of a plate drawn as 16 chords.
  match boundary ((block (vec 0 0 0) (vec 4 2 1) \ cylinder (vec 1 1 (-1)) (vec 1 1 2) (1 / 4)) \
      cylinder (vec 3 1 (-1)) (vec 3 1 2) (1 / 4)) with
  | .error e => check "cad mesh: the plate has a boundary" false e
  | .ok b =>
    let circle := b.edges.find? fun e => e.curve matches .circle ..
    match circle.map (Path.of? ·) with
    | some (.ok p) =>
      let ps := p.points 16
      let off := fun (x : F3) =>
        min (((x.x - 1) ^ 2 + (x.y - 1) ^ 2).sqrt - 0.25).abs
          (((x.x - 3) ^ 2 + (x.y - 1) ^ 2).sqrt - 0.25).abs
      let w := (Array.range 16).foldl (fun w i => max w (off (V3.smul 0.5 (ps[i]! + ps[i + 1]!)))) 0
      let atCorners := ps.foldl (fun w x => max w (off x)) 0
      check "cad mesh: a hole of radius 1/4 drawn as 16 chords lies 0.0048 off the face"
        ((w - 0.0048).abs < 0.00005 && atCorners < 1e-12 && p.chord 16 ≥ w)
        s!"measured {w}, at the corners {atCorners}, bound of a chord {p.chord 16}"
    | _ => check "cad mesh: the plate has a circle sampled with a bound" false ""

/-- Whether no two chords in a row of the polyline of the points `ids` of `m` turn by more than
45° (with rounding). -/
def turnsGently (m : Mesh) (ids : Array Nat) : Bool :=
  (List.range (ids.size - 2)).all fun i =>
    let a := m.points[ids[i + 1]!]! - m.points[ids[i]!]!
    let b := m.points[ids[i + 2]!]! - m.points[ids[i + 1]!]!
    V3.dot a b ≥ len a * len b * ((pi / 4).cos - 1e-9)

/-! ## Shared edges, the scene, what is not covered -/

/-- The check that each edge of `m` drawn with a bound has its points, all of them, among the
corners of each face of `b` along it, named `what`. -/
def sharedEdges (check : Check) (what : String) (b : Brep) (m : Mesh) : IO Unit := do
  let mut bad : Array String := #[]
  for e in m.edges do
    if e.chord.toOption.isNone then continue
    for u in (b.edges[e.index]!).uses do
      match m.faces.find? (fun f => f.surf == u.surf && f.out == u.out) with
      | some f =>
        match f.sheet with
        | .ok s =>
          let own := s.corners.map (·.point)
          if !(e.points.all own.contains) then bad := bad.push s!"edge {e.index} in {f.kind}"
        | .error _ => pure ()
      | none => bad := bad.push s!"edge {e.index}: no face {u.surf}"
  check s!"cad mesh: each edge of {what} and both its faces use the same points" bad.isEmpty
    s!"{bad}"

/-- The checks of the scene of `m` (the boundary `b`), named `what`. -/
def sceneChecks (check : Check) (what : String) (b : Brep) (m : Mesh) : IO Unit := do
  let s := m.partScene b
  match CadView.Scene.encodeChecked s with
  | .error e => check s!"cad mesh: the scene of {what} is written" false (repr e).pretty
  | .ok bytes =>
    check s!"cad mesh: the scene of {what} reads back" (CadView.Scene.decode bytes).toBool ""
  let ids := s.faces.map (·.id.toNat)
  let sides := m.faces.map fun f => (f.surf, f.out)
  check s!"cad mesh: each face of {what} names its surface's index and side"
    (ids.size == sides.size && (ids.zip sides).all fun (id, (i, out)) =>
      id / 2 == i && (id % 2 == 0) == out && i < b.surfs.length)
    s!"{ids} for {sides}"
  let fs := (b.faces.toOption.getD []).toArray
  check s!"cad mesh: each face of {what} is the face of the boundary at its place, by surface and \
      side"
    (fs.size == m.faces.size && fs.size == s.faces.size && (Array.range fs.size).all fun k =>
      b.surfs[m.faces[k]!.surf]? == some fs[k]!.surf && fs[k]!.out == m.faces[k]!.out &&
        s.faces[k]!.id.toNat == faceId m.faces[k]!.surf m.faces[k]!.out)
    s!"{fs.size} faces of the boundary, {m.faces.size} of the mesh"
  check s!"cad mesh: the faces of {what} have distinct identifiers"
    ((ids.toList.eraseDups).length == ids.size) s!"{ids}"
  check s!"cad mesh: every part of {what} is labeled approximate, with no name"
    (s.faces.all (fun f => f.label == .approximate && f.tags.isEmpty) &&
      s.edges.all (·.label == .approximate)) ""
  check s!"cad mesh: each face of {what} names the kind of its surface"
    (m.faces.size == s.faces.size && (m.faces.zip s.faces).all fun (a, b) =>
      b.surface == a.kind && !a.kind.isEmpty) s!"{s.faces.map (·.surface)}"
  -- The names of the edges against the kernel's own: the faces of each and its place.
  let wanted := (b.edgeTags (Solid.block (vec 0 0 0) (vec 1 1 1))).toArray.map fun e =>
    (e.faces.map fun f => faceId f.surf f.out, e.nth)
  check s!"cad mesh: each edge of {what} names its faces and its place as the kernel does"
    (s.edges.all fun e => match wanted[e.id.toNat]? with
      | none => false
      | some (ids, nth) =>
        let mine := (e.faces.map fun i => s.faces[i.toNat]!.id.toNat).toList
        e.nth.toNat == nth && mine.all ids.contains && ids.all mine.contains)
    s!"{s.edges.map fun e => (e.faces, e.nth)} for {wanted}"
  check s!"cad mesh: the scene of {what} states the mesh's bound"
    (s.deviation == (m.bound?).getD 0 && s.bound? == m.bound?) s!"{s.deviation}"
  -- Every point of an edge's polyline is, bit for bit, a vertex of each face along it.
  let mut bad := 0
  for e in s.edges do
    let some me := m.edges.find? (·.index == e.id.toNat) | continue
    if me.chord.toOption.isNone then continue
    for u in (b.edges[me.index]!).uses do
      let some f := s.faces.find? (·.id.toNat == faceId u.surf u.out) | continue
      let corners := f.triangles.map (·.toNat)
      for i in [0:e.pointCount] do
        let hit := corners.any fun j =>
          (s.vertices[6 * j]!).toBits == (e.points[3 * i]!).toBits &&
          (s.vertices[6 * j + 1]!).toBits == (e.points[3 * i + 1]!).toBits &&
          (s.vertices[6 * j + 2]!).toBits == (e.points[3 * i + 2]!).toBits
        if !hit then bad := bad + 1
  check s!"cad mesh: the points of each edge of {what} are vertices of both its faces, bit for bit"
    (bad == 0) s!"{bad} points missing"

/-- Closed solids with one curved face each and simple explicit profiles. -/
private def parts : List (String × Solid) :=
  let o := vec 0 0 0
  let x := vec 1 0 0
  let y := vec 0 1 0
  let z := vec 0 0 1
  let a := vec 2 0 0
  let big := some ((Box.point o).grow 5)
  let part := fun s => Solid.prim [(s, false)] big
  let band := fun s l h => Solid.prim
    [(s, false), (.plane z h, false), (.plane (-z) (-l), false)] big
  let clip := block (vec (-1) (-1) (-2)) (vec 1 1 2)
  [("spheroid", quadric 1 0 (-1 / 2) (-1) 1),
   ("paraboloid", quadric 0 1 0 0 1),
   ("hyperboloid", quadric 1 0 1 (-1) 1),
   ("tube", Solid.ellipticCylinder 2 1 0 1),
   ("trough", part (.trough o x y) ∩ clip),
   ("wall", part (.wall o x y 1) ∩ block (vec (-1) (-3) 0) (vec 1 3 1)),
   ("horn", band (.horn o x y (vec 1 0 1)) 0 1),
   ("egg", part (.egg o a y z)),
   ("husk", part (.husk o x y (vec 0 0 2) true (1 / 8))),
   ("cylinder husk", band (.husk o a o y false (1 / 8)) 0 1),
   ("plate", part (.plate o a y (1 / 8))),
   ("eave", band (.eave o a y z) 0 (1 / 8)),
   ("bead", band (.bead o a y (vec 0 0 (1 / 4)) false) 0 (3 / 20)),
   ("spun", part (.spun o z ⟨1, 0, 1, -6, 0, 8⟩)),
   ("lathe", band (.lathe o z (2, 0) (-1, 0) (0, 1) 1) (-2) 2),
   ("saddle", part (.saddle o x y z) ∩ clip)]

/-- A witness on each elementary test face in model coordinates. For surfaces of
revolution the longitude comes from the test point. A distance to any witness on
the trimmed face bounds the distance to the nearest point from above. -/
private def surfaceWitness (name : String) (g h : Float) (p : F3) : F3 :=
  let atRadius := fun (r z : Float) =>
    let t := Float.atan2 p.y p.x
    p3 (r * t.cos) (r * t.sin) z
  let rolled := fun (d z : Float) =>
    let a := Float.atan2 (2 * g.sin) g.cos
    p3 (2 * g.cos + d * a.cos) (g.sin + d * a.sin) z
  match name with
  | "spheroid" => atRadius h.cos ((2 : Float).sqrt * h.sin)
  | "paraboloid" => atRadius h (h * h)
  | "hyperboloid" => atRadius (1 + h * h).sqrt h
  | "tube" => rolled 0 h
  | "trough" => p3 g (g * g) h
  | "wall" => p3 (g * g) (g * (1 + g * g)) h
  | "horn" => p3 (h * (1 + g.cos)) (h * g.sin) h
  | "egg" => p3 (2 * g.cos * h.cos) (g.sin * h.cos) h.sin
  | "husk" =>
    let a := Float.atan2 h.sin (2 * h.cos)
    atRadius (h.cos + a.cos / 4) (2 * h.sin + a.sin / 4)
  | "cylinder husk" => rolled 0.25 h
  | "plate" =>
    if h.abs ≥ pi / 2 then p3 (2 * g.cos * h.sin.abs) (g.sin * h.sin.abs)
      (if h > 0 then 0.25 else -0.25)
    else let a := pi / 2 * h.sin; rolled (a.cos / 4) (a.sin / 4)
  | "eave" => rolled (-2 * h) h
  | "bead" => rolled ((h.cos - 1) / 4) (h.sin / 4)
  | "spun" =>
    let d := (p.x * p.x + p.y * p.y).sqrt - 3
    let a := Float.atan2 p.z d
    atRadius (3 + a.cos) a.sin
  | "lathe" => atRadius (2 - h * h) (h * (1 + h * h))
  | _ => p3 g h (g * h)

/-- An interval with room on both sides of the point. For the small test solids the
power-of-two scale is exact. A strict sign over the box witnesses positive distance. -/
private def enclosure (x : Float) : Iv :=
  let k := (x.abs * 1073741824).toUInt64.toNat
  let i : Int := if x < 0 then -(k : Int) else k
  ⟨mkRat (i - 2) 1073741824, mkRat (i + 2) 1073741824⟩

/-- Test every triangle of the curved face at three interior barycentric points,
using the independent witnesses, and require a nonzero error on every shape. -/
private def patchChecks (check : Check) : IO Unit := do
  for (name, part) in parts do
    let d := 0.2
    match meshOf part d with
    | .error why => check s!"cad mesh: {name} has a boundary" false why
    | .ok (brep, m) =>
      closedChecks check name m d
      check s!"cad mesh: {name} encloses positive oriented volume" (volume m > 0) s!"{volume m}"
      let some f := m.faces.find? (·.kind != "plane") |
        check s!"cad mesh: {name} has a curved face" false ""
        continue
      let mut worst := 0.0
      let mut seen := 0
      let mut separated := false
      for ((a, b, c), (x, y, z)) in drawn f do
        for (u, v) in [(0.2, 0.4), (0.4, 0.2), (0.4, 0.4)] do
          let blend := fun (r s t : Float) => u * r + v * s + (1 - u - v) * t
          let g := blend x.u y.u z.u * (if name == "wall" then -1 else 1)
          let h := blend x.v y.v z.v
          let p := m.points[a]!.smul u + m.points[b]!.smul v + m.points[c]!.smul (1 - u - v)
          if !separated then
            let box : V3 Iv := ⟨enclosure p.x, enclosure p.y, enclosure p.z⟩
            separated := brep.surfs[f.surf]?.any fun s => (s.sideIv box).isSome
          let dist := len (surfaceWitness name g h p - p)
          if dist.isFinite then seen := seen + 1
          worst := max worst dist
      check s!"cad mesh: interior points on {name} stay within its triangle bound"
        (seen > 0 && seen == 3 * (drawn f).size && worst ≤ f.triBound + slack)
        s!"{worst} against {f.triBound}"
      check s!"cad mesh: a bound from corners alone fails on {name}"
        (separated && worst > slack) s!"{worst}, strict sign: {separated}"

/-- Use midpoints to detect a wrong sweep even when both endpoints are correct.
The exact sine selects the short or long side of the same chord. -/
private def arcChecks (check : Check) : IO Unit := do
  let o := vec 0 0 0
  let x := vec 1 0 0
  let y := vec 0 1 0
  let z := vec 0 0 1
  let t := (Surd.sqrtRat 2 - Surd.ofRat (mkRat 141421356237309504 (10^17))) / 5
  let u := 2 * t / (1 + t * t)
  let v := (1 - t * t) / (1 + t * t)
  let edge := fun (g : Curve) (a b : Turn) =>
    ({ curve := g, ends := some (.turn a.1 a.2, .turn b.1 b.2), uses := [] } : Edge)
  for (curve, k) in [(Curve.circle o z x y 1, (1 : Float)), (.ellipse o (vec 2 0 0) y, 2)] do
    for (a, b, p) in [((u, v), (-u, v), (⟨0, 1, 0⟩ : F3)),
        ((-v, u), (-v, -u), ⟨-k, 0, 0⟩), ((-u, -v), (u, -v), ⟨0, -1, 0⟩),
        ((v, -u), (v, u), ⟨k, 0, 0⟩)] do
      let e := edge curve a b
      let good := match Path.of? e, Path.of? (edge curve b a) with
        | .ok s, .ok l =>
          0 < s.t₁ && s.t₁ < 1e-16 && l.t₁ > 6 && !s.closed && !l.closed &&
          len (s.at_ (s.t₁ / 2) - p) < slack && len (l.at_ (l.t₁ / 2) + p) < slack
        | _, _ => false
      check "cad mesh: the two directions of a tiny chord select different arcs" good ""
      let ps := CadView.Cad.Mesh.trailOf { e with tips := some (o, o) }
      check "cad mesh: fallback arc stays near its actual endpoints"
        (ps.size == 97 && ps.all fun q => len (q - p) < slack) ""
    let half := edge curve (1, 0) (-1, 0)
    let good := match Path.of? half, Path.of? { half with ends := none } with
      | .ok h, .ok f =>
        h.t₁ == pi && !h.closed && f.closed && f.t₁ == 2 * pi &&
          (h.at_ (pi / 2)).y > 0.99 && (f.at_ pi).x < -0.99
      | _, _ => false
    check "cad mesh: opposite ends and genuine closure select a half and a full turn" good ""
    let d := Surd.ofRat (mkRat 1 (10^400))
    let b := ((1 - d*d) / (1 + d*d), 2*d / (1 + d*d))
    let tiny := edge curve (1, 0) b
    let long := Path.of? (edge curve b (1, 0))
    check "cad mesh: an unresolved arc is omitted but its reverse is retained"
      ((Path.of? tiny).toOption.isNone && (CadView.Cad.Mesh.trailOf tiny).isEmpty &&
        long.toOption.any fun p => !p.closed && p.t₁ > 6) ""
  let beside := edge (.beside o (vec 2 0 0) y (1 / 4)) (u, v) (-u, v)
  let ps := CadView.Cad.Mesh.trailOf beside
  check "cad mesh: a partial parallel never falls back to the whole ellipse"
    (ps.size == 97 && ps.all fun p => p.x.abs < slack && (p.y - 1.5).abs < slack) ""
  -- A scene without a bound can still reach the 3D pass. Test its actual extent.
  for (base, r) in [(cylinder o z 1, (1 : Surd)), (Solid.ellipticCylinder 2 1 0 1, 2)] do
    for sign in [(1 : Surd), -1] do
      let keep := fun a => base ∩ halfSpace (x.smul sign) (a * r * v)
      let decode := fun s => do
        let b ← CadView.Cad.View.sceneBytesOf (.ok s) 100
        (CadView.Scene.decode b).mapError fun _ => "scene decode failed"
      let good := match decode (keep (-1)), decode (keep 1) with
        | .ok s, .ok l =>
          let p := Surd.float (-sign * r)
          let near := fun (q : CadView.Scene.Vec3) => (q.x - p).abs < slack && q.y.abs < 1e-16
          s.edges.size == 6 && near s.box.lo && near s.box.hi && s.deviation == 0 &&
            s.faces.all (·.triangleCount == 0) && s.message.contains "has no triangles" &&
            l.box.lo.x < -0.99 && l.box.hi.x > 0.99 && l.box.lo.y < -0.99 && l.box.hi.y > 0.99 &&
            l.faces.any (·.triangleCount > 0)
        | _, _ => false
      check "cad mesh: the reflected sliver stays narrow and the opposite cut retains its wall"
        good ""

/-- The height units in a turned profile must not stretch its equator. Check
the actual scene vertices and the tight box, including heights too small to print. -/
private def axisChecks (check : Check) : IO Unit := do
  let o := vec 0 0 0
  let z := vec 0 0 1
  for t in [Float.ofBits 1, 1e-200, 1e200, Float.ofBits 0x7fefffffffffffff] do
    let n := CadView.Cad.Mesh.unit ⟨t, -t, t⟩
    check "cad mesh: extreme components give an orthonormal frame without a reciprocal"
      (CadView.Cad.Mesh.validFrame n && n.x > 0 && n.y == -n.x && n.z == n.x) ""
  let a := Surd.ofRat (mkRat 25 (10^163))
  let k := Surd.ofRat (mkRat (-3) (10^308))
  let big := Surd.ofRat (mkRat (10^200) 1)
  let tiny := Surd.ofRat (mkRat 1 (10^200))
  let r := (3 : Float).sqrt
  let scene := fun (s : Surf) (n : Nat) => do
    let b := some ((Box.point o).grow 5)
    let bytes ← CadView.Cad.View.sceneBytesOf (.ok (Solid.prim [(s, false)] b)) n
    (CadView.Scene.decode bytes).mapError fun _ => "decode failed"
  let close := fun (x y : Float) => (x / y - 1).abs < slack
  let radii := fun (s : Surf) (n : Nat) (x h : Float) => do
    match scene s n with
    | .error e => check "cad mesh: scaled profile has a scene" false e
    | .ok sc =>
      let p := sc.box.hi
      let q := sc.box.lo
      check s!"cad mesh: scaled profile has both radii at {n} divisions"
        (sc.deviation > 0 && close p.x x && close p.y x && close p.z h &&
          close q.x (-x) && close q.y (-x) && close q.z (-h)) s!"{repr sc.box}"
  for n in [100, 1000] do
    radii (.quad o (vec 0 0 a) 3 0 k) n r 2.5e-8
    radii (.quad o z 3 0 (k / (a * a))) n r 2.5e-8
  for (m, h) in [(a, 2.5e-162), (tiny, 1e-200)] do
    -- The full conic equals its reflection. Turning it squares the polynomial, so
    -- the kernel refuses it. Check the same radii on a proper turned ellipse.
    let bad := Surf.spun o (vec 0 0 m) ⟨1, 0, 1, 0, 0, -3⟩
    check "cad mesh: a turned conic equal to its reflection is refused"
      ((scene bad 100).toOption.isNone && !bad.proper) ""
    radii (.spun o (vec 0 0 m) ⟨9, 0, 1, -12 * Surd.sqrtRat 3, 0, 9⟩) 100 r (r * h)
    radii (.spun o (vec 0 0 m) ⟨1, 0, 1, -6, 0, 8⟩) 100 4 h
  for m in [tiny, big] do
    radii (.quad o (vec 0 0 m) 3 0 (-(m * m))) 100 r r
    radii (.spun o (vec 0 0 m) ⟨1, 0, m * m, -6, 0, 8⟩) 100 4 1
    let axis := vec (3 * m) (4 * m) 0
    match scene (.quad o axis 3 0 (-25 * m * m)) 100 with
    | .error e => check "cad mesh: oblique sphere has a scene" false e
    | .ok sc =>
      let good := (Array.range sc.vertexCount).all fun i =>
        let p := fun j => sc.vertices[6 * i + j]!
        close (len ⟨p 0, p 1, p 2⟩) r && close (len ⟨p 3, p 4, p 5⟩) 1
      check "cad mesh: the oblique sphere has the model radius and unit normals"
        (sc.deviation > 0 && sc.vertexCount > 0 && good) sc.message
    let s := Surf.lathe o axis (2, 0) (-1, 0) (0, 1 / m) 1
    let good := match CadView.Cad.Mesh.Chart.of? s true with
      | .error _ => false
      | .ok chart =>
        let p := chart.point ⟨0, 0.5⟩
        let foot : F3 := ⟨3 * 0.625, 4 * 0.625, 0⟩
        close (len (p - foot)) 1.75 && close (p.dot foot) (foot.dot foot)
    check "cad mesh: the oblique cubic has its intended radius and height" good ""
  -- Bracket the radical by squaring rational endpoints independently of conversion.
  let base := 14142135623730949 * 10^15
  let lower := base + 1488016887242096
  check "cad mesh: integer squares bracket the center to fifteen places"
    (lower^2 < 2 * 10^62 && 2 * 10^62 < (lower + 2)^2) ""
  let d := 10000000000000000 * Surd.sqrtRat 2 - 14142135623730949
  let value := 1.488016887242097
  let husk := fun (x y h : Surd) =>
    Surf.husk (vec x 0 0) (vec y 0 0) (vec 0 y 0) (vec 0 0 h) true (1 / 10)
  for (s, x, y) in [(husk d 1 2, value, 1.2), (husk 0 d 3, 0, value + 0.3)] do
    match scene s 100 with
    | .error e => check "cad mesh: the radical offset has a scene" false e
    | .ok sc =>
      check "cad mesh: a difference of radicals preserves the center and both radii"
        (sc.deviation > 0 && close sc.box.hi.x (x + y) && close sc.box.lo.x (x - y) &&
          close sc.box.hi.y y) s!"{repr sc.box}"
  let cap := Surf.spun o z ⟨1, 0, 10000000000000000, 19999999999999994, 0, -59999999999999991⟩
  check "cad mesh: no chart for a cap with an unresolved peak radius"
    ((CadView.Cad.Mesh.Chart.of? cap true).toOption.isNone) ""

/-- An overrun predictable from ten whole spheres, and limits found only while
sampling the edges and refining a trimmed surface. -/
private def budgetChecks (check : Check) : IO Unit := do
  let o := vec 0 0 0
  let shell := fun n => Solid.ball o (Surd.ofRat (mkRat n 100)) \
    Solid.ball o (Surd.ofRat (mkRat (n - 1) 100))
  let s := shell 100 ∪ shell 98 ∪ shell 96 ∪ shell 94 ∪ shell 92
  let .ok b := boundary s | check "cad mesh: five shells have a boundary" false ""
  let fits := fun n =>
    let δ := CadView.Cad.View.deviationOf s n
    (CadView.Cad.View.checkBudget b n δ).toBool
  check "cad mesh: grid doubling over ten whole spheres exceeds the file budget"
    (b.whole.length == 10 && b.edges.isEmpty && fits 100 && !fits 5000) ""
  let .ok b := boundary (cylinder o (vec 0 0 1) 1)
    | check "cad mesh: the cylinder has a boundary" false ""
  let refused := fun room =>
    match CadView.Cad.Mesh.tessellateWithin b 0.02 room with
    | .ok _ => false
    | .error why => why == CadView.Cad.Mesh.budgetError
  check "cad mesh: the total budget covers shared edges and adaptive refinement"
    (refused { points := 10 } && refused { vertices := 100 } && refused { triangles := 128 } &&
      refused { fileBytes := 4096 } && !refused {}) ""
  check "cad mesh: the fallback counts the kernel trails before allocation"
    ((CadView.Cad.Mesh.fallback b 0.02 "unsupported" { points := 32 }).toOption.isNone) ""

/-- Exercise the worker's encoded scene, including the kernel's names and tube points. -/
private def recipeChecks (check : Check) : IO Unit := do
  let o := vec 0 0 0
  let z := vec 0 0 1
  let cut := ring o z 4 1 ∩ halfSpace (vec 1 0 0) 1
  let decode := fun s => do
    let bytes ← CadView.Cad.View.sceneBytesOf (.ok s) 32
    (CadView.Scene.decode bytes).mapError CadView.Scene.Refusal.text
  let .ok b := boundary cut | check "cad mesh: a tube has a boundary" false ""
  let .ok s := decode cut | check "cad mesh: a tube reads back" false ""
  let mut ok := !s.edges.isEmpty && s.edges.size == b.edges.length
  for edge in s.edges do
    let some e := b.edges[edge.id.toNat]? | ok := false; continue
    unless e.curve matches .tubed .. do ok := false
    let mut prev : Option (Float × Float) := none
    let ps := edge.points
    unless ps.size ≥ 6 do ok := false
    for i in [:ps.size / 3] do
      let x := ps[3 * i]!
      let y := ps[3 * i + 1]!
      let h := ps[3 * i + 2]!
      let r := (x * x + y * y).sqrt - 4
      unless (x - 1).abs ≤ 1e-10 && (r * r + h * h - 1).abs ≤ 1e-10 do ok := false
      if let some (u, v) := prev then
        unless u * r + v * h ≥ 0 do ok := false
      prev := some (r, h)
  check "cad mesh: tube points lie on the plane and ring within a quarter turn"
    (ok && s.deviation > 0 && s.faces.all (!·.triangles.isEmpty) && s.edges.all (·.steady))
    s.message
  let block := block o (vec 1 2 3)
  let named := (block.tagged "x|:").tagged "α"
  let .ok faces := decode named | check "cad mesh: a tagged block reads back" false ""
  check "cad mesh: ordered names reach faces and their edges"
    (faces.faces.size == 6 && faces.faces.all (·.tags == #["α", "x|:"]) &&
      faces.edges.size == 12 && faces.edges.all fun e =>
        e.faces.size == 2 && e.nth == 0 && e.steady) ""
  let many := (List.range 40).foldl (fun s i => Solid.tagged s s!"n{i}") block
  let .ok manyNames := decode many | check "cad mesh: a block of 40 names reads back" false ""
  check "cad mesh: names past the format's count are left out, and the message says so"
    (manyNames.faces.all (·.tags.size == CadView.Scene.maxFaceTags) &&
      manyNames.faces.all (·.tags[0]? == some "n39") &&
      manyNames.message.contains "only the first are kept") manyNames.message
  check "cad mesh: invalid or oversized names are refused"
    ((decode (block.tagged "a\nb")).toOption.isNone &&
     (decode (block.tagged (String.ofList (List.replicate 257 'a')))).toOption.isNone) ""

/-- The checks of a solid cut along crossings of two surfaces: `closedChecks` and `csgChecks` at
each deviation of `δs`, and the volume of the triangles against the kernel's enclosure for the
recipe, widened by the bound times the area of the triangles. -/
private def crossingSolid (check : Check) (what : String) (s : Solid) (sd : F3 → Float)
    (sheets : Array (F3 → F3)) (lo hi : F3) (δs : List Float) (touching := false) : IO Unit := do
  let some (v₀, v₁) := s.volumeBetween 14 | check s!"cad mesh: {what} has a volume" false ""
  for δ in δs do
    match meshOf s δ with
    | .error e => check s!"cad mesh: {what} has a boundary" false e
    | .ok (b, m) =>
      let name := s!"{what} at {δ}"
      closedChecks check name m δ touching
      csgChecks check name m sd sheets lo hi
      sharedEdges check name b m
      let area := m.faces.foldl (init := 0) fun a f => (drawn f).foldl (init := a)
        fun a ((i, j, k), _) => a +
          len (V3.cross (m.points[j]! - m.points[i]!) (m.points[k]! - m.points[i]!)) / 2
      let (v, off) := (volume m, 1.1 * (m.bound?.getD 0) * area)
      check s!"cad mesh: the volume of {name} agrees with the kernel's enclosure for the recipe"
        (Rat.float v₀ - off ≤ v && v ≤ Rat.float v₁ + off)
        s!"{v} against {Rat.float v₀} to {Rat.float v₁}, {off} allowed"

/-- The checks of the bound of a chord on the crossings of the boundary of `s`: over 16 arcs of
each edge the bound covers the distance from 40 points of the arc to its chord, and over 256 arcs
its largest is a small part of the largest over 16, so that it is no mere size of a box. -/
private def chordChecks (check : Check) (what : String) (s : Solid) : IO Unit := do
  let .ok b := boundary s | check s!"cad mesh: {what} has a boundary" false ""
  let mut count := 0
  let mut bad : Array String := #[]
  for e in b.edges do
    let .ok g := CadView.Cad.Mesh.Crossing.of? e | continue
    count := count + 1
    let arcs := fun (n : Nat) => (List.range n).filterMap fun (i : Nat) =>
      (g.chord (mkRat i n) (mkRat (i + 1) n)).map Rat.float
    let (coarse, fine) := (arcs 16, arcs 256)
    if coarse.length != 16 || fine.length != 256 then bad := bad.push "an arc without a bound"
    if fine.foldl max 0 > coarse.foldl max 0 / 20 then
      bad := bad.push s!"{fine.foldl max 0} after {coarse.foldl max 0}"
    for (d, i) in coarse.zipIdx do
      let at_ := fun (k : Nat) => (g.pointAt (mkRat (40 * i + k : Nat) 640)).getD (p3 (0 / 0) 0 0)
      let (a, b) := (at_ 0, at_ 40)
      let far := (List.range 41).foldl (fun w k => max w (triDist (at_ k) a b b)) 0
      if !(far ≤ d + slack) then bad := bad.push s!"{far} against {d}"
  check s!"cad mesh: the bound of a chord covers the arcs of {what} and falls with their length"
    (count > 0 && bad.isEmpty) s!"{count} edges: {bad.toList.take 4}"

/-- Rings cut by planes, cylinders, a cone and a ball, and cylinders and a ball that cross. -/
private def crossingChecks (check : Check) : IO Unit := do
  let o := vec 0 0 0
  let z := vec 0 0 1
  let torus := ring o z 3 1
  let (lo, hi) := (p3 (-4) (-4) (-1), p3 4 4 1)
  let ringed := onRing 3 1
  -- By planes: beside the axis, through the hole's edge, a slant, and off a small piece.
  for (name, n, d, m, e) in [
      ("a ring cut beside its axis", vec 1 0 0, (3 / 2 : Surd), p3 1 0 0, 1.5),
      ("a ring less an outer piece", vec 1 0 0, 5 / 2, p3 1 0 0, 2.5),
      ("an outer piece of a ring", vec (-1) 0 0, -5 / 2, p3 (-1) 0 0, -2.5),
      ("a ring cut where its hole touches the plane", vec 1 0 0, 2, p3 1 0 0, 2),
      ("a ring cut at a slant", vec 1 0 2, 1, p3 1 0 2, 1),
      ("a ring cut at a steep slant", vec 3 0 1, 1, p3 3 0 1, 1)] do
    crossingSolid check name (torus ∩ halfSpace n d)
      (fun p => max (sdRing 3 1 p) (sdHalf m e p)) #[ringed, onPlane m e] lo hi [0.1]
      (touching := d == 2)
  -- By cylinders: a bore through the tube, one that touches it all along, one through the hole.
  for (name, x, r) in [("a ring with a bore", (3 : Rat), (1 / 2 : Rat)),
      ("a ring with a bore as wide as its tube", 3, 1),
      ("a ring less a cylinder through its hole", 2, 2)] do
    let (a, b) := (vec (Surd.ofRat x) 0 (-2), vec (Surd.ofRat x) 0 2)
    let (a', b') := (p3 (Rat.float x) 0 (-2), p3 (Rat.float x) 0 2)
    crossingSolid check name (torus \ cylinder a b (Surd.ofRat r))
      (fun p => max (sdRing 3 1 p) (-sdCyl a' b' (Rat.float r) p))
      #[ringed, onTube a' b' (Rat.float r)] lo hi [0.1] (touching := r != 1 / 2)
  let bore := torus \ cylinder (vec 3 0 (-2)) (vec 3 0 2) (1 / 2)
  -- Four bores: a face with eight loops, none of them around the ring.
  let places := [((3 : Rat), (0 : Rat)), (0, 3), (-3, 0), (0, -3)]
  let ends := places.map fun (x, y) => (p3 (Rat.float x) (Rat.float y) (-2),
    p3 (Rat.float x) (Rat.float y) 2)
  crossingSolid check "a ring with four bores"
    (places.foldl (fun s (x, y) => let (x, y) := (Surd.ofRat x, Surd.ofRat y)
      s \ cylinder (vec x y (-2)) (vec x y 2) (1 / 2)) torus)
    (fun p => ends.foldl (fun d (a, b) => max d (-sdCyl a b 0.5 p)) (sdRing 3 1 p))
    (#[ringed] ++ (ends.map fun (a, b) => onTube a b 0.5)) lo hi [0.1]
  -- By a cone whose radius falls from 1 at z = -2 to 1/4 at z = 2, and by a ball off the plane.
  let k := 3.0 / 16
  let radial := fun (p : F3) => ((p.x - 3) ^ 2 + p.y ^ 2).sqrt
  let side := fun (p : F3) => (radial p - (1 - (p.z + 2) * k)) / (1 + k * k).sqrt
  crossingSolid check "a ring with a tapered bore"
    (torus \ frustum (vec 3 0 (-2)) (vec 3 0 2) 1 (1 / 4))
    (fun p => max (sdRing 3 1 p) (-side p))
    #[ringed, fun p =>
      let (r, t) := (max (radial p) 1e-300, side p / (1 + k * k).sqrt)
      p3 (p.x - t * (p.x - 3) / r) (p.y - t * p.y / r) (p.z - t * k)] lo hi [0.1]
  crossingSolid check "a ring less a ball beside its plane"
    (torus \ Solid.ball (vec 3 0 1) 1) (fun p => max (sdRing 3 1 p) (-sdBall (p3 3 0 1) 1 p))
    #[ringed, onSphere (p3 3 0 1) 1] lo hi [0.1, 0.05]
  -- Crossings of quadrics, one of them with a point where the surfaces touch.
  for (name, r, s) in [("a ball with a bore off its middle", 0.5, (1 / 2 : Surd)),
      ("a ball with a bore that touches it", 1, 1)] do
    let (a, b) := (p3 1 0 (-3), p3 1 0 3)
    crossingSolid check name (Solid.ball o 2 \ cylinder (vec 1 0 (-3)) (vec 1 0 3) s)
      (fun p => max (sdBall (p3 0 0 0) 2 p) (-sdCyl a b r p))
      #[onSphere (p3 0 0 0) 2, onTube a b r] (p3 (-2) (-2) (-2)) (p3 2 2 2) [0.1]
      (touching := s == 1)
  let (a, b, c, d) := (p3 (-3) 0 0, p3 3 0 0, p3 0 (-3) 0, p3 0 3 0)
  crossingSolid check "two pipes that cross"
    (cylinder (vec (-3) 0 0) (vec 3 0 0) 1 ∪ cylinder (vec 0 (-3) 0) (vec 0 3 0) (1 / 2))
    (fun p => min (sdCyl a b 1 p) (sdCyl c d 0.5 p))
    #[onTube a b 1, onTube c d 0.5, onPlane (p3 1 0 0) (-3), onPlane (p3 1 0 0) 3,
      onPlane (p3 0 1 0) (-3), onPlane (p3 0 1 0) 3] (p3 (-3) (-3) (-1)) (p3 3 3 1) [0.05]
  -- An axis in no special direction, away from the origin.
  match meshOf (ring (vec 10 20 30) (vec 1 2 2) 3 1 ∩ halfSpace (vec 2 1 0) 41) 0.1 with
  | .error e => check "cad mesh: a ring at a slant has a boundary" false e
  | .ok (_, m) => closedChecks check "a ring at a slant, cut" m 0.1
  chordChecks check "a ring cut at a slant" (torus ∩ halfSpace (vec 1 0 2) 1)
  chordChecks check "a ring with a bore" bore
  chordChecks check "a ring with a tapered bore"
    (torus \ frustum (vec 3 0 (-2)) (vec 3 0 2) 1 (1 / 4))
  chordChecks check "a ball with a bore that touches it"
    (Solid.ball o 2 \ cylinder (vec 1 0 (-3)) (vec 1 0 3) 1)
  -- Two rings meet in a traced curve: triangles on every face, no bound, and the message says so.
  match meshOf (torus \ ring (vec 3 0 0) z 1 (1 / 4)) 0.1 with
  | .error e => check "cad mesh: a ring less a ring has a boundary" false e
  | .ok (b, m) =>
    let sc := m.partScene b
    check "cad mesh: a ring less a ring has no bound and says that its edges are traced"
      (m.bound?.isNone && sc.deviation == 0 && sc.message.contains "a traced curve" &&
        sc.edges.all (!·.steady)) sc.message
    followedChecks check "a ring less a ring" m

/-- The six regions that the outline from the height 9 on the axis along `legs`, closed far
outside, is turned into about the axes `x`, `y` and `z`, each on both sides. -/
private def tools (legs : List Solid.Leg) : Res (List Solid) := do
  let r ← Solid.revolvePath (0, 9) (legs ++ [.to (40, 30), .to (0, 30)])
  let turned := fun (i j k : P3) => r.placed (vec 0 0 0) i j k
  return [← turned (vec 0 1 0) (vec 0 0 1) (vec 1 0 0),
    ← turned (vec 0 0 1) (vec 0 1 0) (vec (-1) 0 0),
    ← turned (vec 0 0 1) (vec 1 0 0) (vec 0 1 0), ← turned (vec 1 0 0) (vec 0 0 1) (vec 0 (-1) 0),
    r, ← turned (vec 0 1 0) (vec 1 0 0) (vec 0 0 (-1))]

/-- Pieces of a cube that such tools cut from its sides. The arcs of the outlines have their centres
off the axis, so they turn into tori, which cross each other in curves that leancad follows in
floating point: every face has triangles, they close up, their volume lies in the bounds that the
recipe alone gives, and the scene states no bound. In the last piece the faces are pinched where two
of the tori and a plane meet. -/
private def cubeChecks (check : Check) : IO Unit := do
  let cube := block (vec (-27) (-27) (-27)) (vec 27 27 27)
  let bump : List Solid.Leg := [.to (10, 9), .arc (10, -4) false (15, 8), .to (40, 8)]
  let groove : List Solid.Leg := [.to (10, 9), .arc (15, 9) false (20, 9), .to (40, 9)]
  for (what, legs, piece, faces) in [
      ("a corner of a cube cut by tori", bump, "corner", 9),
      ("the core of a cube cut by tori", bump, "core", 12),
      ("the centre of a side of a cube cut by tori", groove, "centre", 11)] do
    let .ok [x, x', y, y', z, z'] := tools legs
      | check s!"cad mesh: the tools that cut {what} are built" false "no six tools"
    let s := match piece with
      | "corner" => cube ∩ x ∩ y ∩ z
      | "centre" => cuts (cube ∩ x) [y, y', z, z']
      | _ => cuts cube [x, x', y, y', z, z']
    match meshOf s 0.05 with
    | .error e => check s!"cad mesh: {what} has a boundary" false e
    | .ok (b, m) =>
      let sc := m.partScene b
      check s!"cad mesh: {what} has all its faces" (m.faces.size == faces) s!"{m.faces.size}"
      followedChecks check what m
      check s!"cad mesh: the scene of {what} states no bound and says why"
        (sc.deviation == 0 && sc.message.contains "No bound on this drawing is stated" &&
          sc.message.contains "a traced curve") sc.message
      match s.volumeWithin { share := 1 / 100, cells := 20000 } with
      | .error e => check s!"cad mesh: {what} has bounds on its volume" false (toString e)
      | .ok a =>
        let v := volume m
        -- The drawing is a little off the solid: at most the requested deviation times its area.
        let more := 0.05 * 6 * 20 * 20
        check s!"cad mesh: the volume of the drawing of {what} is that of the solid"
          (v ≥ Rat.float a.lo - more && v ≤ Rat.float a.hi + more) s!"{v}"

/-- Cones, balls and spindles placed on the corners, edges and faces of a block, and turned parts
joined at their ends. The block's planes hold the axis, so an edge of the round face goes through
its tip or pole, and the part of the face there turns through any angle about it, also more than
half a turn. -/
private def tipChecks (check : Check) : IO Unit := do
  let o := vec 0 0 0
  let cube := block o (vec 10 10 10)
  let (lo, hi) := (p3 0 0 0, p3 10 10 10)
  -- The volume and the area of the cone of radius `r` and height `h`.
  let cone := fun (r h : Float) =>
    (pi * r * r * h / 3, pi * r * r + pi * r * (r * r + h * h).sqrt)
  let (v, a) := cone 5 10
  for (h, top) in [((10 : Int), "at a corner"), (8, "within an edge"), (12, "above an edge")] do
    let height := Rat.float h
    let (w, b) := cone 5 height
    -- What is above the block is not in it.
    let over := if h > 10 then (cone (5 * (height - 10) / height) (height - 10)).1 else 0
    for δ in [0.05, 0.01] do
      let what := s!"a cone round an edge of a block, its tip {top}, at {δ}"
      if let some m := ← solidChecks check what
          (cube ∪ frustum o (vec 0 0 (Surd.ofRat h)) 5 0) δ (1000 + w - (w - over) / 4) (600 + b) []
          then
        csgChecks check what m (fun p => min (sdBox lo hi p) (sdCone 5 height p))
          (boxSheets lo hi ++ #[onCone 5 height, onPlane (p3 0 0 1) 0])
          (p3 (-5) (-5) 0) (p3 10 10 12)
  let pointed := frustum o (vec 0 0 10) 5 0
  let (va, aa) := spindle 2 4
  let (vl, al) := spindle (-3) 5
  let (vh, ah) := spindle 3 3
  let ringed := fun (R r : Surd) => ring o (vec 0 0 1) R r
  let behind := block (vec (-9) (-9) (-9)) (vec 9 0 9)
  for (what, s, exact, area) in [
      ("a cone less a block along its axis", pointed \ cube, 3 * v / 4, 2 * a),
      ("the quarter of a cone in a block", pointed ∩ cube, v / 4, 2 * a),
      ("a cone with its axis in a face of a block", cube ∪ frustum (vec 5 0 0) (vec 5 0 10) 5 0,
        1000 + v / 2, 600 + a),
      ("half a torus whose tube touches its axis", ringed 3 3 \ behind, vh / 2, 2 * ah),
      ("a cone, a ball and a block", (Solid.ball (vec 10 10 10) 4 ∪ pointed) ∪ cube,
        1000 + 3 * v / 4 + 7 / 8 * (4 / 3 * pi * 64), 600 + a + 64 * pi),
      ("a ball about a corner of a block", cube ∪ Solid.ball o 5,
        1000 + 7 / 8 * (4 / 3 * pi * 125), 600 + 100 * pi),
      ("an apple less a block at its middle", ringed 2 4 \ cube, 7 * va / 8, 2 * aa),
      ("half an apple", ringed 2 4 \ behind, va / 2, 2 * aa),
      ("a lemon less a block at its middle", ringed (-3) 5 \ cube, 7 * vl / 8, 2 * al),
      ("half a lemon", ringed (-3) 5 \ behind, vl / 2, 2 * al),
      ("the eighth of a lemon in a block", ringed (-3) 5 ∩ cube, vl / 8, 2 * al),
      ("a torus whose tube touches its axis", ringed 3 3, vh, ah)] do
    let _ ← solidChecks check what s 0.05 exact area []
  -- The four planes through the axis meet in one edge.
  match meshOf ((pointed \ cube) \ block (vec (-9) (-9) 0) (vec 0 0 10)) 0.05 with
  | .error e => check "cad mesh: two quarters of a cone on one axis have a boundary" false e
  | .ok (_, m) =>
    closedChecks check "two quarters of a cone on one axis" m 0.05 (touching := true)
    check "cad mesh: the volume of two quarters of a cone on one axis is that of half a cone"
      ((volume m - v / 2).abs ≤ 0.05 * 2 * a) s!"{volume m} against {v / 2}"
  -- Turned parts: the circles at the two ends of a round face are sampled each on its own, and the
  -- cut between them is a line of the cone or lies beside one, which is one long side.
  let neck := frustum o (vec 0 0 10) 6 3
  let body := cylinder (vec 0 0 (-10)) o 6
  let (vn, an) := (210 * pi, 600 * pi)
  for (what, s, exact) in [
      ("a blunt cone and a narrower cylinder", neck ∪ cylinder (vec 0 0 10) (vec 0 0 20) 2,
        vn + 40 * pi),
      ("a blunt cone and a cylinder of its radius", neck ∪ cylinder (vec 0 0 10) (vec 0 0 20) 3,
        vn + 90 * pi),
      ("a cylinder and a blunt cone", body ∪ neck, vn + 360 * pi),
      ("a bottle", ((body ∪ neck) ∪ cylinder (vec 0 0 10) (vec 0 0 20) 3) \
        cylinder (vec 0 0 (-8)) (vec 0 0 20) 2, vn + (360 + 90 - 112) * pi)] do
    for δ in [0.1, 0.05, 0.02] do
      let _ ← solidChecks check s!"{what}, at {δ}" s δ exact an []
  -- The hole of a ball in the face of a block touches an edge of the face, which has a vertex
  -- there.
  let _ ← solidChecks check "a ball that touches a side of a block"
    (cube ∪ Solid.ball (vec 3 5 0) 3) 0.05 (1000 + 18 * pi) (600 + 36 * pi) []

/-- Plates with holes in a row: the bridges that join the holes leave one point several times. -/
private def rowChecks (check : Check) : IO Unit := do
  let tool := fun ((x, y) : Rat × Rat) =>
    cylinder (vec (Surd.ofRat x) (Surd.ofRat y) (-1)) (vec (Surd.ofRat x) (Surd.ofRat y) 1) (1 / 4)
  let grid := (List.range 16).map fun i => (((1 + i % 4 : Nat) : Rat), ((1 + i / 4 : Nat) : Rat))
  for (name, w, holes) in [
      ("three holes in a row", (2 : Rat), [((1 : Rat), (1 : Rat)), (3, 1), (6, 1)]),
      ("three holes at even steps", 2, [(1, 1), (3, 1), (5, 1)]),
      ("four holes in a row", 2, [(1, 1), (3, 1), (5, 1), (7, 1)]),
      ("two holes in a row and one beside", 2, [(1, 1), (3, 1), (6, 1 / 2)]),
      ("sixteen holes in a square", 5, grid)] do
    let blank := block (vec 0 0 0) (vec 8 (Surd.ofRat w) (1 / 2))
    match meshOf (cuts blank (holes.map tool)) 0.02 with
    | .error e => check s!"cad mesh: a plate with {name} has a boundary" false e
    | .ok (_, m) =>
      let n := holes.length.toFloat
      let width := Rat.float w
      closedSolid check s!"a plate with {name}" m 0.02 ((8 * width - n * pi / 16) / 2)
        (2 * (8 * width) + 8 + width + n * pi / 4)

/-- Runs the checks of this module, reporting each through `check`. -/
def run (check : Check) : IO Unit := do
  recipeChecks check
  crossingChecks check
  tipChecks check
  cubeChecks check
  rowChecks check
  let δ := 0.02
  let o := vec 0 0 0
  -- Each kind against closed forms.
  let lo := p3 0 0 0
  let hi := p3 1 2 3
  let _ ← solidChecks check "a block" (block o (vec 1 2 3)) δ 6 22
    [("plane", boxDist lo hi, boxPoints lo hi)]
  let ball ← solidChecks check "a ball" (Solid.ball o 1) δ (4 / 3 * pi) (4 * pi)
    [("sphere", fun p => (len p - 1).abs, turnedPoints (fun t => ((pi * t).sin, -(pi * t).cos)) 24)]
  let discs := fun p => min (turnedSeg 0 0 1 0 p) (turnedSeg 0 2 1 2 p)
  let _ ← solidChecks check "a cylinder" (cylinder o (vec 0 0 2) 1) δ (2 * pi) (6 * pi)
    [("cylinder", turnedSeg 1 0 1 2, turnedPoints (fun t => (1, 2 * t)) 24),
     ("plane", discs, turnedPoints (fun t => (t, 0)) 12 ++ turnedPoints (fun t => (t, 2)) 12)]
  let _ ← solidChecks check "a cone" (frustum o (vec 0 0 2) 1 0) δ (2 * pi / 3)
    (pi * (5 : Float).sqrt + pi)
    [("cone", turnedSeg 1 0 0 2, turnedPoints (fun t => (1 - t, 2 * t)) 24),
     ("plane", turnedSeg 0 0 1 0, turnedPoints (fun t => (t, 0)) 12)]
  let slant := (4.25 : Float).sqrt
  let _ ← solidChecks check "a frustum" (frustum o (vec 0 0 2) 1 (1 / 2)) δ
    (2 * pi / 3 * 1.75) (pi * 1.5 * slant + pi * 1.25)
    [("cone", turnedSeg 1 0 0.5 2, turnedPoints (fun t => (1 - t / 2, 2 * t)) 24)]
  let _ ← solidChecks check "a ring torus" (ring o (vec 0 0 1) 3 1) δ (2 * pi * pi * 3)
    (4 * pi * pi * 3)
    [("torus", turnedCircle 3 1,
      turnedPoints (fun t => (3 + (2 * pi * t).cos, (2 * pi * t).sin)) 32)]
  let (va, aa) := spindle 1 2
  let v0 := Float.acos (-1 / 2)
  let _ ← solidChecks check "an apple" (ring o (vec 0 0 1) 1 2) δ va aa
    [("torus", turnedCircle 1 2, turnedPoints (fun t =>
      let v := -v0 + 2 * v0 * t; (max 0 (1 + 2 * v.cos), 2 * v.sin)) 24)]
  let (vl, al) := spindle (-1) 2
  let v1 := Float.acos (1 / 2)
  let _ ← solidChecks check "a lemon" (ring o (vec 0 0 1) (-1) 2) δ vl al
    [("torus", turnedCircle (-1) 2, turnedPoints (fun t =>
      let v := -v1 + 2 * v1 * t; (max 0 (-1 + 2 * v.cos), 2 * v.sin)) 24)]
  -- The volume tends to the exact volume.
  match meshOf (Solid.ball o 1) 0.08, ball with
  | .ok (_, coarse), some fine =>
    check "cad mesh: the volume of a ball comes nearer the exact volume as the deviation falls"
      ((volume fine - 4 / 3 * pi).abs < (volume coarse - 4 / 3 * pi).abs)
      s!"{volume coarse} at 0.08, {volume fine} at {δ}"
  | _, _ => check "cad mesh: a ball at two deviations" false ""
  -- Loops.
  let plate := (block o (vec 4 2 1) \ cylinder (vec 1 1 (-1)) (vec 1 1 2) (1 / 4)) \
    cylinder (vec 3 1 (-1)) (vec 3 1 2) (1 / 4)
  let hole := fun (p : F3) => min (turnedSeg 0.25 0 0.25 1 ⟨p.x - 1, p.y - 1, p.z⟩)
    (turnedSeg 0.25 0 0.25 1 ⟨p.x - 3, p.y - 1, p.z⟩)
  let walls := (turnedPoints (fun t => (0.25, t)) 12).foldl (fun acc p =>
    acc ++ #[⟨p.x + 1, p.y + 1, p.z⟩, ⟨p.x + 3, p.y + 1, p.z⟩]) #[]
  match ← solidChecks check "a plate with two holes" plate 0.01 (8 - pi / 8)
      (16 - pi / 4 + 12 + pi) [("cylinder", hole, walls)] with
  | none => pure ()
  | some m =>
    let top := m.faces.filter fun f => f.kind == "plane" && (drawn f).size > 2
    check "cad mesh: the plate's faces with holes are the top and the bottom" (top.size == 2)
      s!"{top.size}"
    for f in top do
      let h := if (drawn f).any (fun ((a, _, _), _) => m.points[a]!.z > 0.5) then 1 else 0
      nearFace check s!"the plate's face at height {h}" m f (plateFace h)
    match boundary plate with
    | .ok b => sharedEdges check "the plate" b m; sceneChecks check "the plate" b m
    | .error _ => pure ()
    let (lo, hi) := (p3 0 0 0, p3 4 2 1)
    let (c1, c2) := ((p3 1 1 (-1), p3 1 1 2), (p3 3 1 (-1), p3 3 1 2))
    csgChecks check "the plate with two holes" m
      (fun p => max (max (sdBox lo hi p) (-sdCyl c1.1 c1.2 0.25 p)) (-sdCyl c2.1 c2.2 0.25 p))
      (boxSheets lo hi ++ #[onTube c1.1 c1.2 0.25, onTube c2.1 c2.2 0.25]) lo hi
  match ← solidChecks check "two blocks with faces in one plane"
      (block o (vec 1 1 1) ∪ block (vec 2 0 0) (vec 3 1 1)) δ 2 12 [] with
  | none => pure ()
  | some m =>
    match boundary (block o (vec 1 1 1) ∪ block (vec 2 0 0) (vec 3 1 1)) with
    | .ok b =>
      let twoPatches := match b.faces with
        | .ok fs =>
          (fs.zip m.faces.toList).filter fun (p : Face × MeshFace) => p.1.loops.length == 2
        | .error _ => []
      check "cad mesh: a face of two patches has the triangles of both"
        (twoPatches.length == 4 && twoPatches.all fun (_, mf) => (drawn mf).size == 4)
        s!"{twoPatches.length} faces of two loops"
      sharedEdges check "two blocks" b m
    | .error _ => pure ()
    let (lo1, hi1, lo2, hi2) := (p3 0 0 0, p3 1 1 1, p3 2 0 0, p3 3 1 1)
    csgChecks check "two blocks with faces in one plane" m
      (fun p => min (sdBox lo1 hi1 p) (sdBox lo2 hi2 p)) (boxSheets lo1 hi1 ++ boxSheets lo2 hi2)
      lo1 hi2
  let h := 0.01
  let _ ← solidChecks check "a ball cut close to its pole"
    (Solid.ball o 1 ∩ halfSpace (vec 0 0 1) (99 / 100)) δ
    (4 / 3 * pi - pi * h * h * (3 - h) / 3) (4 * pi - 2 * pi * h + pi * (1 - 0.99 * 0.99))
    [("sphere", fun p => if p.z > 0.99 then turnedSeg 0 0.99 (1 - 0.99 * 0.99).sqrt 0.99 p
      else (len p - 1).abs, turnedPoints (fun t => let a := -pi / 2 + t * (pi / 2 +
        Float.asin 0.99); (a.cos, a.sin)) 24)]
  let H := (3 : Float).sqrt
  let _ ← solidChecks check "a ball with a hole through it"
    (Solid.ball o 1 \ cylinder (vec 0 0 (-2)) (vec 0 0 2) (1 / 2)) δ (pi / 6 * H * H * H)
    (3 * pi * H) [("sphere", fun p => if p.z.abs > H / 2 then 1 else (len p - 1).abs,
      turnedPoints (fun t => let a := -pi / 3 + t * 2 * pi / 3; (a.cos, a.sin)) 24),
     ("cylinder", turnedSeg 0.5 (-H / 2) 0.5 (H / 2),
       turnedPoints (fun t => (0.5, H * (t - 0.5))) 24)]
  if let some m := ← solidChecks check "a cylinder cut at a slant"
      (cylinder o (vec 0 0 4) 1 ∩ halfSpace (vec 0 1 1) 2) δ (2 * pi)
      (pi + 4 * pi + pi * (2 : Float).sqrt) [] then
    csgChecks check "a cylinder cut at a slant" m
      (fun p => max (sdCyl (p3 0 0 0) (p3 0 0 4) 1 p) (sdHalf (p3 0 1 1) 2 p))
      #[onTube (p3 0 0 0) (p3 0 0 4) 1, onPlane (p3 0 0 1) 0, onPlane (p3 0 0 1) 4,
        onPlane (p3 0 1 1) 2] (p3 (-1) (-1) 0) (p3 1 1 4)
  if let some m := ← solidChecks check "a block cut by a ball"
      (block (vec (-1) (-1) (-1)) (vec 1 1 1) ∩ Solid.ball o (3 / 2)) δ 7.9 30 [] then
    let (lo, hi) := (p3 (-1) (-1) (-1), p3 1 1 1)
    csgChecks check "a block cut by a ball" m
      (fun p => max (sdBox lo hi p) (sdBall (p3 0 0 0) 1.5 p))
      (boxSheets lo hi |>.push (onSphere (p3 0 0 0) 1.5)) lo hi
  let _ ← solidChecks check "a thin torus" (ring o (vec 0 0 1) 3 (1 / 20)) 0.005
    (2 * pi * pi * 3 / 400) (4 * pi * pi * 3 / 20)
    [("torus", turnedCircle 3 0.05, turnedPoints (fun t =>
      (3 + 0.05 * (2 * pi * t).cos, 0.05 * (2 * pi * t).sin)) 24)]
  if let some m := ← solidChecks check "a tiny cylinder on a large block"
      (block o (vec 10 10 1) ∪ cylinder (vec 5 5 1) (vec 5 5 (3 / 2)) (1 / 100)) δ
      (100 + pi / 20000) (240 + pi / 100) [] then
    let (lo, hi) := (p3 0 0 0, p3 10 10 1)
    let (a, b) := (p3 5 5 1, p3 5 5 1.5)
    csgChecks check "a tiny cylinder on a large block" m
      (fun p => min (sdBox lo hi p) (sdCyl a b 0.01 p))
      (boxSheets lo hi ++ #[onTube a b 0.01, onPlane (p3 0 0 1) 1.5]) lo (p3 10 10 1.5)
  if let some m := ← solidChecks check "half a ring torus"
      (ring o (vec 0 0 1) 3 1 ∩ halfSpace (vec 0 0 1) 0) δ (pi * pi * 3)
      (2 * pi * pi * 3 + 12 * pi) [] then
    csgChecks check "half a ring torus" m (fun p => max (sdRing 3 1 p) p.z)
      #[onRing 3 1, onPlane (p3 0 0 1) 0] (p3 (-4) (-4) (-1)) (p3 4 4 0)
  -- A ring torus less a ball, at deviations where a refinement that flips by bound alone does
  -- not converge.
  let ringLess := fun (c : F3) (r : Float) (s : Solid) (name : String) (δs : List Float) => do
    for d in δs do
      match meshOf s d with
      | .error e => check s!"cad mesh: {name} has a boundary" false e
      | .ok (_, m) =>
        closedChecks check s!"{name} at {d}" m d
        csgChecks check s!"{name} at {d}" m (fun p => max (sdRing 3 1 p) (-sdBall c r p))
          #[onRing 3 1, onSphere c r] (p3 (-4) (-4) (-2)) (p3 4 4 2)
  ringLess (p3 0 0 0) 2.5 (ring o (vec 0 0 1) 3 1 \ Solid.ball o (5 / 2)) "a ring torus less a ball"
    [0.3, 0.2, 0.1, 0.02]
  ringLess (p3 0 0 2) 3 (ring o (vec 0 0 1) 3 1 \ Solid.ball (vec 0 0 2) 3)
    "a ring torus less a ball above it" [0.3, 0.05]
  -- A cap thinner than the deviation: drawn within its bound, its two faces close together.
  match meshOf (Solid.ball o 1 ∩ halfSpace (vec 0 0 (-1)) (-99 / 100)) 0.3 with
  | .error e => check "cad mesh: a thin cap of a ball has a boundary" false e
  | .ok (_, m) =>
    csgChecks check "a cap of a ball thinner than the deviation" m
      (fun p => max (sdBall (p3 0 0 0) 1 p) (sdHalf (p3 0 0 (-1)) (-0.99) p))
      #[onSphere (p3 0 0 0) 1, onPlane (p3 0 0 1) 0.99] (p3 (-0.2) (-0.2) 0.98) (p3 0.2 0.2 1)
      (atLeast := 20)
  -- A whole face beside faces with edges: the face identifiers against the boundary's faces.
  let lo := p3 (-2) (-2) (-2)
  let hi := p3 2 2 2
  match boundary (block (vec (-2) (-2) (-2)) (vec 2 2 2) \ Solid.ball o 1) with
  | .error e => check "cad mesh: a block with a spherical hollow has a boundary" false e
  | .ok b =>
    let m := tessellate b δ
    closedSolid check "a block with a spherical hollow" m δ (64 - 4 / 3 * pi) (96 + 4 * pi)
    csgChecks check "a block with a spherical hollow" m
      (fun p => max (sdBox lo hi p) (-sdBall (p3 0 0 0) 1 p))
      (boxSheets lo hi |>.push (onSphere (p3 0 0 0) 1)) lo hi
    check "cad mesh: the block with a spherical hollow has a whole face"
      (!b.whole.isEmpty && m.faces.any (·.kind == "sphere")) s!"{b.whole}"
    sceneChecks check "a block with a spherical hollow" b m
  -- An arc of a small radius at a large deviation: the turn between chords binds.
  match meshOf (cylinder o (vec 0 0 1) (1 / 100) ∩ halfSpace (vec 1 0 0) 0) 0.1 with
  | .error e => check "cad mesh: half a thin cylinder has a boundary" false e
  | .ok (_, m) =>
    let arcs := m.edges.filter fun e => e.chord.toOption.isSome && e.points.size > 2
    check "cad mesh: the arcs of half a thin cylinder at a large deviation turn by at most 45° \
        from chord to chord" (!arcs.isEmpty && arcs.all fun e => turnsGently m e.points)
      s!"{arcs.map (·.points.size)}"
  -- A requested deviation that is not a finite number above 0.
  for (name, s) in [("a ball", Solid.ball o 1), ("a block", block o (vec 1 2 3))] do
    match boundary s with
    | .error e => check s!"cad mesh: {name} has a boundary" false e
    | .ok b =>
      for d in ([0, -1, 0 / 0, 1 / 0] : List Float) do
        let m := tessellate b d
        let sc := m.scene
        check s!"cad mesh: {name} at a requested deviation of {d} has no faces and no bound, \
            and says why"
          (m.faces.isEmpty && m.bound?.isNone && sc.deviation == 0 &&
            (CadView.Scene.encodeChecked sc).toBool &&
            (sc.message.splitOn "is not a finite number above 0").length > 1 &&
            sc.edges.size == b.edges.length) sc.message
  -- At the apex, the order around the axis determines which way a triangle faces.
  for d in ([0.1, 0.03] : List Float) do
    let part := frustum o (vec 0 0 1) 1 0 ∩ halfSpace (vec 1 1 0) (1 / 10)
    let name := s!"a cone cut near the apex at {d}"
    match meshOf part d with
    | .error e => check s!"cad mesh: {name} has a boundary" false e
    | .ok (_, m) =>
      closedChecks check name m d
      check s!"cad mesh: {name} samples both tails at comparable scales"
        (m.edges.all (·.points.size ≤ 257)) s!"{m.edges.map (·.points.size)}"
      let rho := fun (p : F3) => (p.x * p.x + p.y * p.y).sqrt
      csgChecks check name m
        (fun p => max (sdHalf (p3 1 1 0) 0.1 p)
          (max (-p.z) ((rho p + p.z - 1) / (2 : Float).sqrt)))
        #[onPlane (p3 1 1 0) 0.1, onPlane (p3 0 0 1) 0, fun p => { p with z := 1 - rho p }]
        (p3 (-1) (-1) 0) (p3 1 1 1)
  if let .ok b := boundary (block o (vec 1 2 3)) then
    -- 0.1 and 1e-9 both have binary64 values strictly above the named decimal.
    for (d, text) in [(0.1, "1.00001e-1"), (1e-9, "1.00001e-9"), (0.5, "5.00000e-1"),
        (1e300, "1.00001e300"), (Float.ofBits 1, "4.94066e-324"),
        (Float.ofBits 0x3fefffffffffffff, "1.00000")] do
      let sc := (tessellate b d).scene
      check s!"cad mesh: the printed deviation rounds up to {text}"
        (sc.deviation == d && sc.message.contains s!"within {text}).") sc.message
  let x := vec 1 0 0
  let y := vec 0 1 0
  let z := vec 0 0 1
  for (what, surf) in [("an empty conic", Surf.spun o z ⟨1, 0, 1, 0, 0, 1⟩),
      ("a touching conic", Surf.spun o z ⟨1, 0, 1, -2, 0, 1⟩),
      ("an axial line", Surf.spun o z ⟨1, 0, 0, 0, 0, 0⟩),
      ("a cusped cubic", Surf.lathe o z (2, 0) (1, 0) (0, 1) 0),
      ("an offset at the limit", Surf.husk o x y (vec 0 0 2) true (-1 / 4)),
      ("a skew ellipsoid", Surf.egg o x (x + y) z)] do
    check s!"cad mesh: no chart for {what}"
      ((CadView.Cad.Mesh.Chart.of? surf true).toOption.isNone) ""
  for outer in [false, true] do
    let round := fun r => Surf.bead o (vec 2 0 0) y (vec 0 0 r) outer
    for (r, good) in [(1 / 4, true), (1 / 2, true),
        (1 / 2 + 1 / 100000000000000000000, false), (1, false)] do
      check "cad mesh: the rolling ball fits the tightest bend of the ellipse"
        ((CadView.Cad.Mesh.Chart.of? (round r) true).toOption.isSome == good) s!"{good}"
  let offset := fun d => Surf.husk o (vec 3 0 0) (vec 0 3 0) (vec 0 0 5) true d
  for (d, good) in [(-359 / 1000, true), (-9 / 25, false), (-361 / 1000, false)] do
    check "cad mesh: the first meeting of inward normals is excluded exactly"
      ((CadView.Cad.Mesh.Chart.of? (offset d) true).toOption.isSome == good) s!"{good}"
  check "cad mesh: a cylindrical offset cannot use the longer axial convention"
    ((CadView.Cad.Mesh.Chart.of? (.husk o (vec 2 0 0) o y true 0) true).toOption.isNone) ""
  -- Large opposite shifts in the equation and the axis must cancel before rounding.
  let shifted := vec 0 0 (-100000000)
  let shell := fun s => Solid.prim [(s, false)] (some ((Box.point o).grow 2))
  let scene := fun (s : Surf) => do
    let bytes ← CadView.Cad.View.sceneBytesOf (.ok (shell s)) 100
    (CadView.Scene.decode bytes).mapError fun _ => "decode failed"
  for c in [Surf.quad shifted z (-9999999999999997) 200000000 (-1), .quad o z 3 0 (-1)] do
    match scene c with
    | .error e => check "cad mesh: a sphere as a quadric has a scene" false e
    | .ok sc =>
      let zs := (Array.range sc.vertexCount).map fun i => sc.vertices[6 * i + 2]!
      let r := (3 : Float).sqrt
      check "cad mesh: the poles of the reduced sphere have the model radius"
        (sc.deviation > 0 && zs.any (fun v => (v - r).abs < slack) &&
          zs.any (fun v => (v + r).abs < slack)) sc.message
  for (what, s, t) in [
      ("parabola", Surf.quad shifted z (-100000000) 1 0, Surf.quad o z 0 1 0),
      ("hyperbola", .quad shifted z 10000000000000003 (-200000000) 1, .quad o z 3 0 1),
      ("conic", .spun shifted z ⟨1, 0, 1, -6, -200000000, 10000000000000008⟩,
        .spun o z ⟨1, 0, 1, -6, 0, 8⟩),
      ("cubic", .lathe shifted z (2, 100000000) (-1, 0) (0, 1) 1,
        .lathe o z (2, 0) (-1, 0) (0, 1) 1)] do
    let good := match CadView.Cad.Mesh.Chart.of? s true, CadView.Cad.Mesh.Chart.of? t true with
      | .ok a, .ok b => [0.1, 0.3, 0.9].all fun v =>
        len (a.point ⟨0.7, v⟩ - b.point ⟨0.7, v⟩) < slack
      | _, _ => false
    check s!"cad mesh: the shifted {what} agrees after reduction" good ""
  patchChecks check
  budgetChecks check
  axisChecks check
  arcChecks check
  -- Two sheets cannot share the height chart.
  match meshOf (quadric (-1) 0 1 2 3) δ with
  | .error e => check "cad mesh: the quadric has a boundary" false e
  | .ok (b, m) =>
    let q := facesOf m "quadric"
    let s := m.scene
    check "cad mesh: a face of a kind not covered gets no triangles, and the scene no bound"
      (!q.isEmpty && q.all (fun f => f.sheet.toOption.isNone && (drawn f).isEmpty) &&
        m.bound?.isNone && s.deviation == 0) s!"{m.bound?}"
    check "cad mesh: the edges of a face of a kind not covered are drawn"
      (s.edges.size == b.edges.length && s.edges.size > 0) s!"{s.edges.size} of {b.edges.length}"
    check "cad mesh: the message names the kind not covered"
      ((s.message.splitOn "quadric").length > 1) s.message
  counterexamples check

/-- The timing unit of the tessellation: a ball cut close to its pole at a small deviation (some
40,000 triangles) takes at most 10 s of CPU time, a third of the time that the CAD worker gives a
picture. -/
def timing (check : Check) : IO Unit := do
  match boundary (Solid.ball (vec 0 0 0) 1 ∩ halfSpace (vec 0 0 1) (9999 / 10000)) with
  | .error e => check "cad mesh: a ball cut close to its pole has a boundary" false e
  | .ok b =>
    let (m, cpu, _) ← LeanTests.Support.timedPure fun _ => tessellate b 0.003
    LeanTests.Support.boundCheck check
      "cad mesh: a ball cut close to its pole, at a deviation of 0.003, is cut into triangles in \
        at most 10 s" cpu (.ofMs 10000)
    check "cad mesh: the ball cut close to its pole at 0.003 is drawn with a bound, in more than \
        30,000 triangles" (m.bound?.isSome && triCount m > 30000) s!"{triCount m} triangles"

end LeanTests.CadMesh
