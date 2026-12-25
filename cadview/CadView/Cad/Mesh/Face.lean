/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView.Cad.Mesh.Curve
import CadView.Scene.Format
import CadView.Cad.Mesh.Polygon
import Std.Data.HashMap

/-!
# Cutting one face into triangles

A face of leancad's boundary is a part of one surface bounded by loops of edges, each loop with
the face on its left seen from outside. Its edges are already sampled
(`CadView.Cad.Mesh.Path.sample`); here the face is cut into triangles in the plane of its chart's
parameters (`CadView.Cad.Mesh.Chart`), and the triangles are refined until each one's bound
(`Chart.quad`) is within its share of the deviation.

The loops are carried into the plane, each unwrapped along its points, which gives how many times
it turns round the chart's period (its winding):

* A loop of winding 0 bounds a region of the plane: counter-clockwise it is the outer boundary of
  a patch, clockwise a hole. Each hole belongs to the smallest loop or band that holds it (tried at
  each shift of a period), so that a plate with two holes and two patches of one plane both come
  out right.
* Loops that turn once round the period bound bands: a loop that runs forward in `u` has the face
  above it, one that runs back has it below. The loops are sorted by `v`, and the bands are the
  pairs of a lower and an upper loop in turn, closed where needed by a line of the chart that maps
  to one point (a pole or an apex). A band is opened along a cut from its lower to its upper end
  that crosses no loop; the two sides of the cut share their points, so the surface stays closed.
* A face whose holes no loop holds, on a chart with two poles, is the whole surface less its
  holes: a band from pole to pole. On a ring torus it is a square of one turn each way, opened along
  two circles that no loop meets.

A loop can go through a point that a whole line of the chart maps to (a pole or a tip). It is then
cut there, and goes on along that line, on the side where the face lies, to the next edge that the
face reaches (`CadView.Cad.Mesh.joinStrands`): so a part of a cone round a block's edge is a patch,
whatever its angle at the tip.

Each region (a band or a patch with its holes) is cut into triangles by clipping ears
(`CadView.Cad.Mesh.earClip`). Flips then remove the flat triangles that ear clipping leaves where
corners lie in a row (along a cut or a line that maps to one point) and make the triangulation a
Delaunay one in the measure of the surface, but for thin triangles that a long side on the boundary
needs (`CadView.Cad.Mesh.flipAround`); no triangle of the
result is flat in the plane. The refinement (`CadView.Cad.Mesh.refine`) bisects the triangles
over their bound or facing into the solid along their longest sides, and flips again around the
new ones.

The face is refused, with the reason, where none of this applies: a loop that turns more than once,
a torus face whose loops turn both ways or whose holes leave no circle free, a band without a lower
or an upper end, a cut that crosses a loop, ears that run out, a flat triangle that no flip
removes, more triangles than the cap, or triangles that the refinement does not bring to face out
of the solid.

## Main definitions

* `CadView.Cad.Mesh.Corner`, `CadView.Cad.Mesh.Sheet`: a face cut into triangles.
* `CadView.Cad.Mesh.flipAround`, `CadView.Cad.Mesh.refine`: flips and refinement.
* `CadView.Cad.Mesh.cutFace`: the triangles of a face.
* `CadView.Cad.Mesh.wholeGrid`: the triangles of a closed surface with no trims.

## Tags

CAD, tessellation, triangulation, face, refinement
-/

namespace CadView.Cad.Mesh

open LeanKernel

/-- Refusal for a drawing that cannot fit in one scene. -/
def budgetError : String := "the requested deviation would exceed the scene budget"

/-- Subtract the storage of a patch or polyline, checking both counts and file length. -/
def spend (room : Scene.Caps) (v t p : Nat) : Except String Scene.Caps := do
  let bytes := v * Scene.vertexBytes + t * Scene.triangleBytes + p * Scene.pointBytes
  if room.vertices < v || room.triangles < t || room.points < p || room.fileBytes < bytes then
    throw budgetError
  return { room with vertices := room.vertices - v, triangles := room.triangles - t,
                     points := room.points - p, fileBytes := room.fileBytes - bytes }

/-- A corner of a face's triangles: its place in the plane of parameters and the index of the point
of space it stands for. Two corners stand for one point where a cut opens a band, or along a line
that maps to one point. -/
structure Corner where
  /-- The place in the plane of parameters. -/
  at_ : P2
  /-- The index of the point in the table of points. -/
  point : Nat
  deriving Inhabited

/-- A face cut into triangles: the corners, the triangles (three corners each, counter-clockwise in
the plane), and the points made for it, appended to the table of points. -/
structure Sheet where
  /-- The chart in which the triangles are cut. -/
  chart : Chart
  /-- The corners. -/
  corners : Array Corner := #[]
  /-- The triangles, as indices into `corners`. -/
  tris : Array (Nat × Nat × Nat) := #[]
  /-- The table of points, with those made for this face appended. -/
  points : Array F3
  deriving Inhabited

/-- The bound (`Chart.quad`) of the triangle `t` of `s`. -/
def Sheet.triQuad (s : Sheet) (t : Nat × Nat × Nat) : Float :=
  s.chart.quadOf #[s.corners[t.1]!.at_, s.corners[t.2.1]!.at_, s.corners[t.2.2]!.at_]

/-- The bound of the segment from corner `a` to corner `b` of `s`. -/
def Sheet.segQuad (s : Sheet) (a b : Nat) : Float :=
  s.chart.quadOf #[s.corners[a]!.at_, s.corners[b]!.at_]

/-- A corner at `p` standing for a new point of the surface. -/
def Sheet.fresh (s : Sheet) (p : P2) : Sheet × Nat :=
  let s := { s with points := s.points.push (s.chart.point p) }
  ({ s with corners := s.corners.push ⟨p, s.points.size - 1⟩ }, s.corners.size)

/-- A corner at `p` standing for the point `point`. -/
def Sheet.add (s : Sheet) (p : P2) (point : Nat) : Sheet × Nat :=
  ({ s with corners := s.corners.push ⟨p, point⟩ }, s.corners.size)

/-- The key of the segment between corners `a` and `b`, whichever way it runs. -/
def edgeKey (a b : Nat) : Nat × Nat := if a ≤ b then (a, b) else (b, a)

/-- The cosine of the angle between the normal of the triangle `t` of `s`, carried onto the surface
through the points, and the surface's normal at the parameter of its centre, times the length of the
first, and that length. `none` for a triangle whose corners stand for fewer than three points. -/
def Sheet.facing (s : Sheet) (t : Nat × Nat × Nat) : Option (Float × Float) :=
  let (a, b, c) := (s.corners[t.1]!.point, s.corners[t.2.1]!.point, s.corners[t.2.2]!.point)
  if a == b || b == c || c == a then none else
  let (x, y, z) := (s.points[a]!, s.points[b]!, s.points[c]!)
  let n := V3.cross (y - x) (z - x)
  let g := V3.smul (1 / 3) (x + y + z)
  some (V3.dot n (s.chart.normal (s.chart.param g)), len n)

/-- Whether the triangle `t` of `s` faces into the face's solid: its normal makes an angle of more
than 90° with the surface's (`Sheet.facing`). -/
def Sheet.facesIn (s : Sheet) (t : Nat × Nat × Nat) : Bool :=
  (s.facing t).any (·.1 ≤ 0)

/-- The cosine of the angle between the normal of the triangle `t` of `s` and that of the surface
(`Sheet.facing`), or 1 for a triangle with no area. -/
def Sheet.upright (s : Sheet) (t : Nat × Nat × Nat) : Float :=
  match s.facing t with
  | some (d, l) => if l > 0 then d / l else 1
  | none => 1

/-- An inward triangle at a pole or apex. A change of longitude at that corner costs
nothing in space. The two other corners determine the orientation there. -/
def Sheet.foldedTip (s : Sheet) (t : Nat × Nat × Nat) : Bool :=
  let atTip := fun (i : Nat) => s.chart.singularTurned (s.chart.turned s.corners[i]!.at_).2
  (atTip t.1 || atTip t.2.1 || atTip t.2.2) && s.facesIn t

/-- The third corner of the triangle `t` that has the directed segment from `a` to `b` among
its sides, or `none` when it has not. -/
def thirdOf (t : Nat × Nat × Nat) (a b : Nat) : Option Nat :=
  let (x, y, z) := t
  if x == a && y == b then some z
  else if y == a && z == b then some x
  else if z == a && x == b then some y
  else none

/-- The triangle on each directed segment of `tris`, by its index. A segment of a region's
boundary has a triangle on one side only. -/
def segIndex (tris : Array (Nat × Nat × Nat)) : Std.HashMap (Nat × Nat) Nat := Id.run do
  let mut on : Std.HashMap (Nat × Nat) Nat := Std.HashMap.emptyWithCapacity (3 * tris.size)
  for i in [0:tris.size] do
    let (a, b, c) := tris[i]!
    on := on.insert (a, b) i |>.insert (b, c) i |>.insert (c, a) i
  return on

/-- The square of the distance in the plane between `p` and `q`. -/
def dist2 (p q : P2) : Float := (p.u - q.u) * (p.u - q.u) + (p.v - q.v) * (p.v - q.v)

/-- Whether the triangle `t` of `s` is flat in the plane: twice its signed area is at most
`10⁻⁹` times the square of its longest side (three corners in a row or nearly so, or turned
clockwise). -/
def Sheet.flat (s : Sheet) (t : Nat × Nat × Nat) : Bool :=
  let (pa, pb, pc) := (s.corners[t.1]!.at_, s.corners[t.2.1]!.at_, s.corners[t.2.2]!.at_)
  cross3 pa pb pc ≤ 1e-9 * max (dist2 pa pb) (max (dist2 pb pc) (dist2 pc pa))

/-- Whether the segment from `a` to `b` is the longest side in the plane of the triangle `t` of
`s` (the side opposite the middle corner, when `t` is flat). -/
def Sheet.longSide (s : Sheet) (t : Nat × Nat × Nat) (a b : Nat) : Bool :=
  let (x, y, z) := t
  let d := fun (i j : Nat) => dist2 s.corners[i]!.at_ s.corners[j]!.at_
  let l := d a b
  l ≥ d x y && l ≥ d y z && l ≥ d z x

/-- The length in space of the segment between the corners `a` and `b` of `s`. -/
def Sheet.span (s : Sheet) (a b : Nat) : Float :=
  len (s.points[s.corners[a]!.point]! - s.points[s.corners[b]!.point]!)

/-- Whether the segment between the corners `a` and `b` of `s` is longer than the one between `c`
and `d`: its bound (`Chart.quad`) is larger, or, at equal bounds, its length in space. -/
def Sheet.longer (s : Sheet) (a b c d : Nat) : Bool :=
  let (p, q) := (s.segQuad a b, s.segQuad c d)
  p > q || (p == q && s.span a b > s.span c d)

/-- The triangle `t` turned so that its longest side (`Sheet.longer`) comes first (the first of
the longest, in the order of `t`, on a tie). -/
def Sheet.longestFirst (s : Sheet) (t : Nat × Nat × Nat) : Nat × Nat × Nat :=
  let (a, b, c) := t
  if !s.longer b c a b && !s.longer c a a b then (a, b, c)
  else if !s.longer c a b c then (b, c, a) else (c, a, b)

/-- Whether the corner `d` of `s` lies inside the circle through its corners `a`, `b` and `c`
(counter-clockwise), all four seen in the plane stretched as the chart stretches it in the middle
of the four (`Chart.scales`): the test of a Delaunay triangulation, in the measure of the surface.
A stretch that vanishes there (on a line that maps to one point) is taken as a small one. -/
def Sheet.delaunayFlip (s : Sheet) (a b c d : Nat) : Bool := Id.run do
  let ps := #[s.corners[a]!.at_, s.corners[b]!.at_, s.corners[c]!.at_, s.corners[d]!.at_]
  let m : P2 := ⟨ps.foldl (· + ·.u) 0 / 4, ps.foldl (· + ·.v) 0 / 4⟩
  let (su, sv) := s.chart.scales m
  let big := max su sv
  if big == 0 then return false
  let (su, sv) := (max su (1e-6 * big), max sv (1e-6 * big))
  let q := ps.map fun p => ((p.u - m.u) * su, (p.v - m.v) * sv)
  let (dx, dy) := q[3]!
  let row := fun (i : Nat) =>
    let (x, y) := q[i]!
    let (x, y) := (x - dx, y - dy)
    (x, y, x * x + y * y)
  let (ax, ay, aw) := row 0
  let (bx, by_, bw) := row 1
  let (cx, cy, cw) := row 2
  let det := ax * (by_ * cw - bw * cy) - ay * (bx * cw - bw * cx) + aw * (bx * cy - by_ * cx)
  let l := max aw (max bw cw)
  return det > 1e-9 * l * l

/-- The triangles `tris` of `s` (with `on`, their index by directed segment) after the flips
that the segments of `work` and those they lead to allow, at most `fuel` segments looked at: the
triangles, their index, and the indices of the triangles that changed.

The segment from `a` to `b` between the triangles `(a, b, c)` and `(b, a, d)` is flipped to the
segment from `c` to `d` only where neither new triangle is flat in the plane (`Sheet.flat`), so
that the triangles still cover the same region without overlap, and where the flip

* removes a flat triangle (`Sheet.flat`) whose longest side is the segment, or else
* avoids an inward fold at a pole or tip that the current diagonal creates, or else
* when neither diagonal improves the folds, satisfies the local Delaunay test (`Sheet.delaunayFlip`)
  to keep the triangles from being thin in space, and does not take the bound of the two
  (`Sheet.triQuad`) further over `tol`, unless, with `slivers`, it brings the normals of the two
  closer to the surface's (`Sheet.upright`), as where it removes a sliver. A long side on the
  boundary of the region, such as a line of a cone, is never cut, and only thin triangles along it
  are within the bound. The Delaunay test alone would undo each cut that the refinement makes there.

`fuel` bounds the number of segments looked at. After a flip, the four outer sides of the two
triangles are looked at again. -/
def flipAround (s : Sheet) (tris : Array (Nat × Nat × Nat)) (on : Std.HashMap (Nat × Nat) Nat)
    (work : Array (Nat × Nat)) (tol : Float) (slivers : Bool) (fuel : Nat) :
    Array (Nat × Nat × Nat) × Std.HashMap (Nat × Nat) Nat × Array Nat := Id.run do
  let mut tris := tris
  let mut on := on
  let mut stack := work
  let mut fuel := fuel
  let mut changed : Array Nat := #[]
  while fuel > 0 do
    let some (a, b) := stack.back? | break
    stack := stack.pop
    fuel := fuel - 1
    let some i := on.get? (a, b) | continue
    let some j := on.get? (b, a) | continue
    if i == j then continue
    let (ti, tj) := (tris[i]!, tris[j]!)
    let some c := thirdOf ti a b | continue
    let some d := thirdOf tj b a | continue
    if c == d || on.contains (c, d) || on.contains (d, c) then continue
    let (ni, nj) := ((a, d, c), (d, b, c))
    if s.flat ni || s.flat nj then continue
    let forced := (s.flat ti && s.longSide ti a b) || (s.flat tj && s.longSide tj b a)
    -- Prefer a diagonal without a fold at a pole. Keep both the patch and its orientation
    -- in parameter space, even if this leaves a fold for the refinement to remove.
    let tip := s.chart.singularV
    let rounder := fun (_ : Unit) => s.delaunayFlip a b c d &&
      (let over := max (s.triQuad ni) (s.triQuad nj)
       over ≤ tol || over ≤ max (s.triQuad ti) (s.triQuad tj) ||
         slivers && min (s.upright ti) (s.upright tj) < min (s.upright ni) (s.upright nj))
    let better := forced || (if tip.1.isSome || tip.2.isSome then
      let old := s.foldedTip ti || s.foldedTip tj
      let new := s.foldedTip ni || s.foldedTip nj
      if old != new then old else rounder ()
      else rounder ())
    if !better then continue
    tris := tris.set! i ni |>.set! j nj
    on := on.erase (a, b) |>.erase (b, a) |>.insert (a, d) i |>.insert (d, c) i
      |>.insert (c, a) i |>.insert (d, b) j |>.insert (b, c) j |>.insert (c, d) j
    stack := stack ++ #[(a, d), (d, b), (b, c), (c, a)]
    changed := changed.push i |>.push j
  return (tris, on, changed)

/-- The directed segments of the triangles of `tris` whose indices are in `ids` (all of them
when `ids` is `none`). -/
def segmentsOf (tris : Array (Nat × Nat × Nat)) (ids : Option (Array Nat) := none) :
    Array (Nat × Nat) :=
  let pick := ids.getD (Array.range tris.size)
  pick.foldl (init := #[]) fun acc i =>
    let (a, b, c) := tris[i]!
    acc.push (a, b) |>.push (b, c) |>.push (c, a)

/-- `s` with a corner at the middle of the segment between its corners `x` and `y`: a new point
of the surface, or, on a line that maps to one point, that point. -/
def Sheet.middle (s : Sheet) (x y : Nat) : Sheet × Nat :=
  let (pa, pb) := (s.corners[x]!, s.corners[y]!)
  let m : P2 := ⟨(pa.at_.u + pb.at_.u) / 2, (pa.at_.v + pb.at_.v) / 2⟩
  -- The middle of a segment along a line that maps to one point is that point too.
  if pa.point == pb.point && s.chart.singularTurned (s.chart.turned m).2 then s.add m pa.point
  else s.fresh m

/-- The triangles of the triangle `(a, b, c)` (counter-clockwise, its longest side,
`Sheet.longer`, first) cut at the middles `x` of its side from `a` to `b`, `y` of the side from
`b` to `c` and `z` of the side from `c` to `a`, where they are given. Where the longest side
is cut, its middle is joined to the opposite corner and to the other middles (a bisection of the
longest side, which keeps the triangles from wearing thin); where it is not (it is on the
boundary of the region), the other middles are joined as the rest allows. -/
def splitTri (a b c : Nat) (x y z : Option Nat) : Array (Nat × Nat × Nat) :=
  match x, y, z with
  | none, none, none => #[(a, b, c)]
  | some x, none, none => #[(a, x, c), (x, b, c)]
  | some x, some y, none => #[(a, x, c), (x, b, y), (x, y, c)]
  | some x, none, some z => #[(a, x, z), (z, x, c), (x, b, c)]
  | some x, some y, some z => #[(a, x, z), (z, x, c), (x, b, y), (x, y, c)]
  | none, some y, none => #[(b, y, a), (y, c, a)]
  | none, none, some z => #[(c, z, b), (z, a, b)]
  | none, some y, some z => #[(y, c, z), (b, y, z), (b, z, a)]

/-- `s` with its triangles refined until each one's bound (`Chart.quad`) is at most `tol` and
each faces out of the solid (`Sheet.facesIn`; see the module docstring), or the reason why not:
more than `cap` triangles needed, triangles that do not come to face out (no fewer of them for
eight rounds in a row, when no triangle is over its bound), a flat triangle that no flip removes,
or 64 rounds not enough.

First the segments inside the region are flipped (`flipAround`): the flat triangles that ear
clipping leaves along a line of the plane go, and the triangles become those of a Delaunay
triangulation in the measure of the surface. Then, round by round, each triangle that fails is cut
at the middle of its longest side (`Sheet.longer`: the largest bound, then the longest in space), or
of its longest side inside the region when that one is on the boundary (a triangle with no side
inside gets a corner at its centre); where a triangle gets a middle on a side that is not its
longest, its longest side inside the region is cut too, and so on, so that triangles are bisected
along their longest sides. The flips run again around the new triangles. In the second half of the
rounds the Delaunay test takes no bound further over `tol` at all, so that no flip undoes the same
cut in every round. A segment on the boundary of the region (an edge of the face, a side of a cut, a
stretch of a line that maps to one point) is never cut, so the sampling of the edges is kept. Only
the triangles that changed are looked at again. -/
def refine (s : Sheet) (tol : Float) (cap : Nat) (room : Scene.Caps) :
    Except String Sheet := do
  let _ ← spend room s.corners.size s.tris.size 0
  let mut s := s
  let mut tris := s.tris
  let mut on := segIndex tris
  let (t0, on0, _) := flipAround s tris on (segmentsOf tris) tol true (20 * tris.size + 1000)
  tris := t0
  on := on0
  if tris.any s.flat then throw "a flat triangle of its polygon of parameters is not removed"
  let mut good : Array Bool := Array.replicate tris.size false
  let mut lastIn : Option Nat := none
  let mut stalls := 0
  let mut byBound := 0
  for round in [0:64] do
    -- The triangles that fail, among those that changed.
    let mut failing : Array Nat := #[]
    byBound := 0
    let mut byIn := 0
    for i in [0:tris.size] do
      if good[i]! then continue
      let t := tris[i]!
      if s.triQuad t > tol then
        byBound := byBound + 1
        failing := failing.push i
      else if s.facesIn t then
        byIn := byIn + 1
        failing := failing.push i
      else good := good.set! i true
    if failing.isEmpty then return { s with tris }
    -- Triangles that only face in, and no fewer of them for eight rounds: no progress.
    if byBound == 0 then
      if lastIn.any (byIn ≥ ·) then stalls := stalls + 1 else stalls := 0
      lastIn := some byIn
      if stalls ≥ 8 then throw "its triangles could not be made to face out of the solid"
    else
      lastIn := none
      stalls := 0
    -- The middles: the longest side (inside the region) of each failing triangle.
    let mut mids : Std.HashMap (Nat × Nat) Nat := {}
    let mut centres : Std.HashMap Nat Unit := {}
    let mut queue : Array (Nat × Nat) := #[]
    for i in failing do
      let (a, b, c) := s.longestFirst tris[i]!
      match [(a, b), (b, c), (c, a)].find? fun (x, y) => on.contains (y, x) with
      | some (x, y) =>
        let k := edgeKey x y
        if !mids.contains k then
          let _ ← spend room (s.corners.size + 1) (tris.size + 2 * (mids.size + 1)) 0
          let (s', j) := s.middle x y
          s := s'
          mids := mids.insert k j
          queue := queue.push k
      | none => centres := centres.insert i ()
    -- A triangle with a middle on a side that is not its longest gets one on its longest too.
    while !queue.isEmpty do
      let (x, y) := queue.back!
      queue := queue.pop
      for (p, q) in [(x, y), (y, x)] do
        let some i := on.get? (p, q) | continue
        let (a, b, _) := s.longestFirst tris[i]!
        let k := edgeKey a b
        if on.contains (b, a) && !mids.contains k then
          let _ ← spend room (s.corners.size + 1) (tris.size + 2 * (mids.size + 1)) 0
          let (s', j) := s.middle a b
          s := s'
          mids := mids.insert k j
          queue := queue.push k
    -- A split of an interior edge or insertion of a center adds two triangles.
    let count := tris.size + 2 * (mids.size + centres.size)
    let _ ← spend room (s.corners.size + centres.size) count 0
    if count > cap then throw s!"it needs more than {cap} triangles"
    -- The new triangles.
    let mut next : Array (Nat × Nat × Nat) := Array.mkEmpty count
    let mut nextGood : Array Bool := Array.mkEmpty count
    let mut fresh : Array Nat := #[]
    for i in [0:tris.size] do
      let t := tris[i]!
      if centres.contains i then
        let (a, b, c) := t
        let (pa, pb, pc) := (s.corners[a]!.at_, s.corners[b]!.at_, s.corners[c]!.at_)
        let (s', g) := s.fresh ⟨(pa.u + pb.u + pc.u) / 3, (pa.v + pb.v + pc.v) / 3⟩
        s := s'
        for nt in #[(a, b, g), (b, c, g), (c, a, g)] do
          fresh := fresh.push next.size
          next := next.push nt
          nextGood := nextGood.push false
        continue
      let (a, b, c) := s.longestFirst t
      let (x, y, z) := (mids.get? (edgeKey a b), mids.get? (edgeKey b c), mids.get? (edgeKey c a))
      if x.isNone && y.isNone && z.isNone then
        next := next.push t
        nextGood := nextGood.push good[i]!
      else
        for nt in splitTri a b c x y z do
          fresh := fresh.push next.size
          next := next.push nt
          nextGood := nextGood.push false
    if next.size > cap then
      throw (if byBound > 0 then s!"it needs more than {cap} triangles"
        else s!"its triangles could not be made to face out of the solid in {cap} triangles")
    tris := next
    good := nextGood
    on := segIndex tris
    let (t', on', changed) :=
      flipAround s tris on (segmentsOf tris fresh) tol (round < 32) (20 * fresh.size + 1000)
    tris := t'
    on := on'
    for i in changed do good := good.set! i false
  throw (if byBound > 0 then "its triangles do not reach the bound in 64 rounds of refinement"
    else "its triangles could not be made to face out of the solid")

/-- A loop of a face carried into the plane of parameters: its corners, unwrapped along the loop,
and how many times it turns round the period in `u` and in `v`. -/
structure Ring where
  /-- The corners, in the loop's order. -/
  corners : Array Corner
  /-- The turns round the period in `u`. -/
  wu : Int
  /-- The turns round the period in `v`. -/
  wv : Int
  deriving Inhabited

/-- The points `ids` in a row carried into the chart `c`, each unwrapped from the one before. -/
def Chart.follow (c : Chart) (pts : Array F3) (ids : Array Nat) : Array Corner :=
  ids.foldl (init := #[]) fun acc i =>
    let p := c.param pts[i]!
    acc.push ⟨(acc.back?.map fun k => c.unwrapped k.at_ p).getD p, i⟩

/-- A stretch of a loop from one of its visits to a line of the chart that maps to one point (a pole
or a tip) to the next. -/
structure Strand where
  /-- The corners between the two visits, unwrapped along the loop. -/
  corners : Array Corner
  /-- The value of `v` on the line that it comes from. -/
  source : Float
  /-- The value of `v` on the line that it goes to. -/
  target : Float
  /-- The point of space that the line `target` maps to. -/
  tip : Nat
  deriving Inhabited

/-- How far the boundary of a face runs in `u` along the line of the chart at `v` that maps to
one point, from `a` to a place that is `b` but for whole turns. The face is on the left, so this is
forward along the lower line and back along the upper one, by the angle of the face there, which is
less than a turn and can be more than half a turn. An angle that is a whole turn but for rounding
is none. -/
def Chart.alongLine (c : Chart) (v a b : Float) : Float :=
  if !c.periodicU then b - a else
  let lower := c.singularV.1.any (v == ·)
  let d := if lower then b - a else a - b
  let d := d - (d / turn).floor * turn
  let d := if turn - d ≤ 1e-9 then d - turn else d
  if lower then d else -d

/-- The loops of a face on the strands `strands`: from the end of each the boundary goes along the
line that maps to one point to the start of the next one there, the first that it comes to with the
face on its left (`Chart.alongLine`). So the parts of a face that have only a tip in common come
out as they lie round it. A line becomes corners in steps of at most a sixteenth of a turn. Where
rounding leaves the first one open, the strands keep the order `after` of the loops that they are
from. -/
def joinStrands (c : Chart) (strands : Array Strand) (after : Array Nat) : Array Ring := Id.run do
  let first := fun (k : Strand) => k.corners[0]!.at_.u
  let last := fun (k : Strand) => k.corners.back!.at_.u
  let next := (Array.range strands.size).map fun i => Id.run do
    let e := strands[i]!
    let away := fun (j : Nat) => (c.alongLine e.target (last e) (first strands[j]!)).abs
    let mut best : Option Nat := if strands[after[i]!]!.source == e.target then some after[i]!
      else none
    for j in [0:strands.size] do
      if strands[j]!.source == e.target && best.all (away j + 1e-9 < away ·) then best := some j
    return best.getD after[i]!
  let next := if next.toList.eraseDups.length == next.size then next else after
  let mut out := #[]
  let mut seen := Array.replicate strands.size false
  for i in [0:strands.size] do
    if seen[i]! then continue
    let mut corners : Array Corner := #[]
    let mut off := 0.0
    let mut j := i
    while !seen[j]! do
      seen := seen.set! j true
      let e := strands[j]!
      let from_ := last e + off
      corners := corners ++ e.corners.map fun k => { k with at_ := ⟨k.at_.u + off, k.at_.v⟩ }
      j := next[j]!
      let d := c.alongLine e.target (last e) (first strands[j]!)
      let steps := max 1 (d.abs / (turn / 16)).ceil.toUInt64.toNat
      let count := if d == 0 then 1 else steps + 1
      for q in [0:count] do
        corners := corners.push ⟨⟨from_ + d * q.toFloat / steps.toFloat, e.target⟩, e.tip⟩
      off := from_ + d - first strands[j]!
    out := out.push { corners, wu := (off / turn).round.toInt64.toInt, wv := 0 }
  return out

/-- The loops `loops` of a face (each the points of a loop in its order, not closed) carried into
the chart `c`, or why not: a loop all on one point. A loop that visits a line that maps to one point
is cut there, and the strands of all such loops are joined along the line (`joinStrands`). -/
def ringsOf (c : Chart) (pts : Array F3) (loops : Array (Array Nat)) :
    Except String (Array Ring) := do
  let mut rings : Array Ring := #[]
  let mut strands : Array Strand := #[]
  let mut after : Array Nat := #[]
  for ids in loops do
    let n := ids.size
    let tips := (Array.range n).filter fun k => c.singularTurned (c.paramTurned pts[ids[k]!]!).2
    if tips.size == n then throw "a loop on one point"
    if tips.isEmpty then
      let corners := c.follow pts ids
      let (a, z) := (corners[0]!.at_, corners.back!.at_)
      let back := c.unwrapped z a
      let turns := fun (d : Float) => (d / turn).round.toInt64.toInt
      let wv := turns (back.v - a.v)
      if wv != 0 && !c.periodicV then throw "a loop goes through the tip of a horn"
      rings := rings.push { corners, wu := if c.periodicU then turns (back.u - a.u) else 0, wv }
    else
      let start := strands.size
      for q in [0:tips.size] do
        let (s, t) := (tips[q]!, tips[(q + 1) % tips.size]!)
        let between := (t + n - s - 1) % n
        if between == 0 then continue
        let corners := c.follow pts ((Array.range between).map fun k => ids[(s + 1 + k) % n]!)
        strands := strands.push { corners, tip := ids[t]!, source := c.nearLine corners[0]!.at_.v,
                                  target := c.nearLine corners.back!.at_.v }
      let m := strands.size - start
      after := after ++ (Array.range m).map fun q => start + (q + 1) % m
  return rings ++ joinStrands c strands after

/-- `r` moved by `du` in `u` and `dv` in `v`. -/
def Ring.shift (r : Ring) (du dv : Float) : Ring :=
  { r with corners := r.corners.map fun k => { k with at_ := ⟨k.at_.u + du, k.at_.v + dv⟩ } }

/-- The mean of `v` over the corners of `r`. -/
def Ring.meanV (r : Ring) : Float :=
  r.corners.foldl (fun m k => m + k.at_.v) 0 / r.corners.size.toFloat

/-- Twice the signed area of the corners of `r`. -/
def Ring.area2 (r : Ring) : Float :=
  Mesh.area2 (r.corners.map (·.at_)) (Array.range r.corners.size)

/-- Whether `p` lies inside the polygon of the corners of `r`. -/
def Ring.holds (r : Ring) (p : P2) : Bool :=
  inside (r.corners.map (·.at_)) (Array.range r.corners.size) p

/-- A point of the loop by which it is told what the loop lies in: the middle of its first segment,
since a corner can be on another loop too, where the face is pinched. -/
def Ring.probe (r : Ring) : P2 :=
  let p := r.corners[0]!.at_
  let q := r.corners[1 % r.corners.size]!.at_
  ⟨(p.u + q.u) / 2, (p.v + q.v) / 2⟩

/-- The segments of the corners `cs` as a closed polygon. -/
def segsOf (cs : Array Corner) : Array (P2 × P2) :=
  (Array.range cs.size).map fun i => (cs[i]!.at_, cs[(i + 1) % cs.size]!.at_)

/-- Whether the segment from `a` to `b`, less a sliver at each end, crosses one of `segs`
moved by any of the shifts `shifts`. -/
def cutCrosses (a b : P2) (segs : Array (P2 × P2)) (shifts : Array Float) : Bool :=
  let e := 1e-7
  let a' : P2 := ⟨a.u + (b.u - a.u) * e, a.v + (b.v - a.v) * e⟩
  let b' : P2 := ⟨b.u + (a.u - b.u) * e, b.v + (a.v - b.v) * e⟩
  shifts.any fun d => segs.any fun (p, q) => crosses a' b' ⟨p.u + d, p.v⟩ ⟨q.u + d, q.v⟩

/-- Whether the segment from `a` to `b` goes along one of `segs` or through a corner of them, moved
by any of the shifts `shifts`: a corner that is neither `a` nor `b` lies on it up to rounding. A cut
there would leave a region with no inside beside it. -/
def cutTouches (a b : P2) (segs : Array (P2 × P2)) (shifts : Array Float) : Bool :=
  let l := dist2 a b
  shifts.any fun d => segs.any fun (p, _) =>
    let q : P2 := ⟨p.u + d, p.v⟩
    (cross3 a b q).abs ≤ 1e-9 * l && dist2 a q < l && dist2 b q < l &&
      dist2 a q > 1e-18 * l && dist2 b q > 1e-18 * l

/-- The corners between `a` and `b` (not included) along the straight segment between them, at
the fewest equal steps that keep each step's bound within `tol`, as places of the plane. -/
def cutSteps (c : Chart) (a b : P2) (tol : Float) : Array P2 := Id.run do
  let mut n := 1
  while n < 4096 && c.quad (min a.u b.u) (max a.u b.u) (min a.v b.v) (max a.v b.v) /
      (n.toFloat * n.toFloat) > tol do
    n := 2 * n
  return (Array.range (n - 1)).map fun i =>
    let t := (i + 1).toFloat / n.toFloat
    ⟨a.u + (b.u - a.u) * t, a.v + (b.v - a.v) * t⟩

/-- One end of a band: a loop, or a line of the chart at `v` that maps to one point. -/
inductive BandEnd where
  /-- A loop. -/
  | loop (r : Ring)
  /-- A line at `v` that maps to the point `point`. -/
  | line (v : Float) (point : Nat)
  deriving Inhabited

/-- The shifts by whole turns tried where a period allows. -/
def turnShifts : Array Float := #[-2 * turn, -turn, 0, turn, 2 * turn]

/-- The polygon of the band from `lo` to `hi`, opened along a cut that crosses none of the
segments `others` and, where there is such a cut, touches none (each shift of a period tried), as
corners added to `s` and their indices, or the reason why none is found. The lower loop runs forward
in `u` and turns once, the upper one back. -/
def bandPolygon (s : Sheet) (lo hi : BandEnd) (others : Array (P2 × P2))
    (tol : Float) (room : Scene.Caps) : Except String (Sheet × Array Nat) := do
  let c := s.chart
  -- The candidate cuts: from a corner of the lower end (index `ib`) to a corner of the upper
  -- end (index `it`), the upper corner moved by whole turns to lie near the lower one.
  let cands : Array (P2 × P2 × Float × Nat × Nat) := match lo, hi with
    | .loop b, .loop t => Id.run do
      let mut out := #[]
      for ib in [0:b.corners.size] do
        let kb := b.corners[ib]!
        let mut best : Option (P2 × Float × Nat) := none
        for it in [0:t.corners.size] do
          let kt := t.corners[it]!
          let d := kb.at_.u + wrapAngle (kt.at_.u - kb.at_.u)
          let l := (d - kb.at_.u).abs + (kt.at_.v - kb.at_.v).abs
          match best with
          | some (_, bl, _) => if l < bl then best := some (⟨d, kt.at_.v⟩, l, it)
          | none => best := some (⟨d, kt.at_.v⟩, l, it)
        if let some (p, l, it) := best then out := out.push (kb.at_, p, l, ib, it)
      return out.qsort (fun x y => x.2.2.1 < y.2.2.1)
    | .line v _, .loop t =>
      (Array.range t.corners.size).map fun it =>
        let k := t.corners[it]!; (⟨k.at_.u, v⟩, k.at_, 0, 0, it)
    | .loop b, .line v _ =>
      (Array.range b.corners.size).map fun ib =>
        let k := b.corners[ib]!; (k.at_, ⟨k.at_.u, v⟩, 0, ib, 0)
    | .line v _, .line w _ =>
      (Array.range 16).map fun i =>
        (⟨i.toFloat * turn / 16, v⟩, ⟨i.toFloat * turn / 16, w⟩, 0, 0, 0)
  let clear := fun (a b : P2) => !cutCrosses a b others turnShifts
  let some (a, b, _, ib, it) :=
      (cands.find? fun (a, b, _) => clear a b && !cutTouches a b others turnShifts)
        <|> cands.find? fun (a, b, _) => clear a b
    | throw "no cut of a band crosses none of its loops"
  let steps := cutSteps c a b tol
  let width := fun | BandEnd.loop r => r.corners.size + 1 | .line .. => 33
  let _ ← spend room (s.corners.size + width lo + width hi + 2 * steps.size) 0 0
  -- The cut's own points are made once; both sides of the cut share them.
  let mut s := s
  let mut cutIds : Array Nat := #[]
  for p in steps do
    s := { s with points := s.points.push (c.point p) }
    cutIds := cutIds.push (s.points.size - 1)
  let mut poly : Array Nat := #[]
  -- The lower end, from the cut forward round to the cut moved on by a turn.
  match lo with
  | .loop r =>
    let n := r.corners.size
    let d := a.u - r.corners[ib]!.at_.u
    for q in [0:n + 1] do
      let k := r.corners[(ib + q) % n]!
      -- Past the loop's last corner, its corners continue a turn further on.
      let off := if ib + q ≥ n then d + turn else d
      let (s', j) := s.add ⟨k.at_.u + off, k.at_.v⟩ k.point
      s := s'
      poly := poly.push j
  | .line v pt =>
    for q in [0:33] do
      let (s', j) := s.add ⟨a.u + turn * q.toFloat / 32, v⟩ pt
      s := s'
      poly := poly.push j
  -- Up the cut, a turn on.
  for q in [0:steps.size] do
    let (s', j) := s.add ⟨steps[q]!.u + turn, steps[q]!.v⟩ cutIds[q]!
    s := s'
    poly := poly.push j
  -- The upper end, from the cut a turn on back to the cut.
  match hi with
  | .loop r =>
    let n := r.corners.size
    let d := b.u + turn - r.corners[it]!.at_.u
    for q in [0:n + 1] do
      let k := r.corners[(it + q) % n]!
      -- Past the loop's last corner, its corners continue a turn further back.
      let off := if it + q ≥ n then d - turn else d
      let (s', j) := s.add ⟨k.at_.u + off, k.at_.v⟩ k.point
      s := s'
      poly := poly.push j
  | .line v pt =>
    for q in [0:33] do
      let (s', j) := s.add ⟨b.u + turn - turn * q.toFloat / 32, v⟩ pt
      s := s'
      poly := poly.push j
  -- Down the cut.
  for q in [0:steps.size] do
    let r := steps.size - 1 - q
    let (s', j) := s.add steps[r]! cutIds[r]!
    s := s'
    poly := poly.push j
  return (s, poly)

/-- The middle of the widest gap that the spans `spans` leave on a circle of one turn, or `none`
when they leave none. Each span is given by its least and its greatest number. -/
def gapOf (spans : Array (Float × Float)) : Option Float := Id.run do
  if spans.any fun (a, b) => !(b - a < turn) then return none
  let sorted := (spans.map fun (a, b) =>
    let d := (a / turn).floor * turn; (a - d, b - d)).qsort (fun x y => x.1 < y.1)
  let some first := sorted[0]? | return some 0
  let mut reach := sorted.foldl (fun m x => max m (x.2 - turn)) (first.2 - turn)
  let mut best := (0.0, 0.0)
  for (a, b) in sorted do
    if a - reach > best.1 then best := (a - reach, (a + reach) / 2)
    reach := max reach b
  return if best.1 > 1e-6 then some best.2 else none

/-- The polygon of a whole ring torus opened along one circle about its axis and one about its
tube, both clear of the loops `rings`, as corners added to `s` and their indices, or the reason
why there are no such circles. Opposite sides share their points. -/
def torusPolygon (s : Sheet) (rings : Array Ring) (tol : Float) (room : Scene.Caps) :
    Except String (Sheet × Array Nat) := do
  let c := s.chart
  let span := fun (f : P2 → Float) => rings.map fun r =>
    r.corners.foldl (fun (a, b) k => (min a (f k.at_), max b (f k.at_))) (1e308, -1e308)
  let (some u, some v) := (gapOf (span (·.u)), gapOf (span (·.v)))
    | throw "its holes leave no circle round the torus free"
  let below := cutSteps c ⟨u, v⟩ ⟨u + turn, v⟩ tol
  let beside := cutSteps c ⟨u, v⟩ ⟨u, v + turn⟩ tol
  let _ ← spend room (s.corners.size + 4 + 2 * (below.size + beside.size)) 0 0
  -- The points are made once: the corner, those along `u` and those along `v`.
  let corner := s.points.size
  let mut s := { s with
    points := (s.points.push (c.point ⟨u, v⟩) ++ below.map c.point) ++ beside.map c.point }
  let along := below.mapIdx fun i p => (p, corner + 1 + i)
  let up := beside.mapIdx fun i p => (p, corner + 1 + below.size + i)
  let moved := fun (du dv : Float) => Array.map fun ((p, i) : P2 × Nat) =>
    ((⟨p.u + du, p.v + dv⟩ : P2), i)
  let sides := #[(⟨u, v⟩, corner)] ++ along ++ #[(⟨u + turn, v⟩, corner)] ++ moved turn 0 up ++
    #[(⟨u + turn, v + turn⟩, corner)] ++ moved 0 turn along.reverse ++
    #[(⟨u, v + turn⟩, corner)] ++ up.reverse
  let mut poly : Array Nat := #[]
  for (p, i) in sides do
    let (s', j) := s.add p i
    s := s'
    poly := poly.push j
  return (s, poly)

/-- `r` moved by whole turns so that the mean of its `u` (where `u` is periodic) lies in
`(-π, π]`, and the mean of its `v` (where `v` is periodic) in `[lo, lo + 2π)`. -/
def Ring.normal (c : Chart) (r : Ring) (lo : Float) : Ring :=
  let mu := r.corners.foldl (fun m k => m + k.at_.u) 0 / r.corners.size.toFloat
  let du := if c.periodicU then wrapAngle mu - mu else 0
  let mv := r.meanV
  let dv := if c.periodicV then lo + (mv - lo) - ((mv - lo) / turn).floor * turn - mv else 0
  r.shift du dv

/-- The corners of `r` added to `s`, moved by `(du, dv)`, and their indices. -/
def Sheet.addRing (s : Sheet) (r : Ring) (du dv : Float) : Sheet × Array Nat := Id.run do
  let mut s := s
  let mut ids := #[]
  for k in r.corners do
    let (s', j) := s.add ⟨k.at_.u + du, k.at_.v + dv⟩ k.point
    s := s'
    ids := ids.push j
  return (s, ids)

/-- The point that the line of the chart at `v` maps to: the point of a corner of `rings` on
that line, or a new point. -/
def Sheet.linePoint (s : Sheet) (rings : Array Ring) (v : Float) : Sheet × Nat :=
  match rings.findSome? (fun r => r.corners.find? (fun k => (k.at_.v - v).abs ≤ 1e-12)) with
  | some k => (s, k.point)
  | none =>
    let s := { s with points := s.points.push (s.chart.point ⟨0, v⟩) }
    (s, s.points.size - 1)

/-- The triangles of the region of the outer polygon `outer` and the holes `holes` (indices of
corners of `s`), or why not. -/
def Sheet.fill (s : Sheet) (outer : Array Nat) (holes : Array (Array Nat))
    (room : Scene.Caps) : Except String Sheet := do
  let pts := s.corners.map (·.at_)
  let us := outer.map fun i => pts[i]!.u
  let vs := outer.map fun i => pts[i]!.v
  let w := (us.foldl max (-1e308) - us.foldl min 1e308) +
    (vs.foldl max (-1e308) - vs.foldl min 1e308)
  let eps := 1e-13 * w * w
  -- Corners at one place with one point of the surface are taken as one corner.
  let mut own : Array Nat := Array.range pts.size
  let mut at_ : Std.HashMap Nat (List Nat) := {}
  for i in outer ++ holes.flatten do
    let k := s.corners[i]!.point
    let l := at_.getD k []
    match l.find? fun j => dist2 pts[i]! pts[j]! ≤ 1e-5 * eps with
    | some j => own := own.set! i j
    | none => at_ := at_.insert k (i :: l)
  let outer := outer.map (own[·]!)
  let holes := holes.map (·.map (own[·]!))
  let some poly := bridge pts outer holes eps | throw "a hole is not joined to its outer loop"
  let _ ← spend room s.corners.size (s.tris.size + poly.size - 2) 0
  let some tris := earClip pts poly eps
    | throw "its polygon of parameters has no ear left"
  return { s with tris := s.tris ++ tris }

/-- The triangles of a face with the loops `loops` (each the points of a loop, in its order, with
the face on its left) in the chart `chart`, each within `triTol`, the cuts of bands sampled within
`segTol`, with at most `cap` triangles (see the module docstring), or the reason why not. -/
def cutFace (chart : Chart) (pts : Array F3) (loops : Array (Array Nat)) (segTol triTol : Float)
    (cap : Nat) (room : Scene.Caps) : Except String Sheet := do
  let _ ← spend room (loops.foldl (fun n l => n + l.size) 0) 0 0
  let mut c := chart
  let mut rings ← ringsOf c pts loops
  if rings.any (fun r => r.wu.natAbs > 1 || r.wv.natAbs > 1) then
    throw "a loop turns round the surface more than once"
  if c.periodicV then
    let byU := rings.any (·.wu != 0)
    let byV := rings.any (·.wv != 0)
    if byU && byV then throw "its loops turn round the torus both ways"
    if byV then
      c := { c with swap := true }
      rings ← ringsOf c pts loops
  -- Where `v` is periodic, the window of `v` starts in a gap above an upper loop of a band.
  let mut lo := -pi
  let wrapping := rings.filter (·.wu != 0)
  if c.periodicV && !wrapping.isEmpty then
    let ws := (wrapping.map (·.normal c 0)).qsort (fun a b => a.meanV < b.meanV)
    let some k := (List.range ws.size).find? (fun i => ws[i]!.wu < 0)
      | throw "a band of a torus face has no upper loop"
    let top := ws[k]!.corners.foldl (fun m q => max m q.at_.v) (-1e308)
    let nxt := ws[(k + 1) % ws.size]!
    let bottom := nxt.corners.foldl (fun m q => min m q.at_.v) 1e308 +
      (if k + 1 == ws.size then turn else 0)
    lo := (top + bottom) / 2
  rings := rings.map (·.normal c lo)
  let wrapping := (rings.filter (·.wu != 0)).qsort (fun a b => a.meanV < b.meanV)
  let flat := rings.filter (·.wu == 0)
  let others := rings.foldl (fun acc r => acc ++ segsOf r.corners) #[]
  let uShifts : Array Float := if c.periodicU then turnShifts else #[0]
  let vShifts : Array Float := if c.periodicV then turnShifts else #[0]
  let shifts := uShifts.foldl (fun acc du => acc ++ vShifts.map (du, ·)) #[]
  let mut s : Sheet := { chart := c, points := pts }
  -- The bands.
  let (slo, shi) := c.singularV
  let mut ends : Array BandEnd := wrapping.map .loop
  let mut bands : Array (Array Nat) := #[]
  if wrapping.isEmpty then
    -- A face whose hole no patch holds is the whole surface less its holes.
    let orphan := flat.any fun h => h.area2 < 0 &&
      !(flat.any fun o => o.area2 > 0 && shifts.any fun (du, dv) =>
        o.holds ⟨h.probe.u + du, h.probe.v + dv⟩)
    if orphan then
      match slo, shi with
      | some a, some b =>
        let (s', pa) := s.linePoint rings a
        let (s'', pb) := s'.linePoint rings b
        s := s''
        ends := #[.line a pa, .line b pb]
      | _, _ =>
        if !c.periodicV then throw "its holes lie in no loop, and the surface is not closed"
        let (s', poly) ← torusPolygon s rings segTol room
        s := s'
        bands := #[poly]
  else
    if wrapping[0]!.wu < 0 then
      let some a := slo | throw "a band has no lower end"
      let (s', p) := s.linePoint rings a
      s := s'
      ends := #[.line a p] ++ ends
    if wrapping.back!.wu > 0 then
      let some b := shi | throw "a band has no upper end"
      let (s', p) := s.linePoint rings b
      s := s'
      ends := ends.push (.line b p)
  if ends.size % 2 != 0 then throw "its loops do not pair into bands"
  for i in [0:ends.size / 2] do
    let (b, t) := (ends[2 * i]!, ends[2 * i + 1]!)
    match b, t with
    | .loop r, _ => if r.wu < 0 then throw "a band's lower loop runs backwards"
    | _, _ => pure ()
    match t with
    | .loop r => if r.wu > 0 then throw "a band's upper loop runs forwards"
    | _ => pure ()
    let (s', poly) ← bandPolygon s b t others segTol room
    s := s'
    bands := bands.push poly
  -- The containers of the loops of winding 0.
  let pts2 := fun (s : Sheet) => s.corners.map (·.at_)
  let bandArea := bands.map fun p => (Mesh.area2 (pts2 s) p).abs
  let mut patches : Array (Array Nat × Array (Array Nat)) := #[]
  let mut bandHoles : Array (Array (Array Nat)) := bands.map fun _ => #[]
  let mut flatIds : Array (Array Nat) := #[]
  for r in flat do
    let _ ← spend room (s.corners.size + r.corners.size) 0 0
    let (s', ids) := s.addRing r 0 0
    s := s'
    flatIds := flatIds.push ids
  let mut patchHoles : Array (Array (Array Nat)) := flat.map fun _ => #[]
  for i in [0:flat.size] do
    let r := flat[i]!
    let probe := r.probe
    -- The smallest container: a band (`.inl`) or another loop (`.inr`), with the shift.
    let mut best : Option (Float × (Nat ⊕ Nat) × Float × Float) := none
    for (du, dv) in shifts do
      let q : P2 := ⟨probe.u + du, probe.v + dv⟩
      for j in [0:bands.size] do
        if inside (pts2 s) bands[j]! q then
          if best.all (·.1 > bandArea[j]!) then best := some (bandArea[j]!, .inl j, du, dv)
      for j in [0:flat.size] do
        if j != i && flat[j]!.holds q then
          let a := flat[j]!.area2.abs
          if best.all (·.1 > a) then best := some (a, .inr j, du, dv)
    let ccw := r.area2 > 0
    if ccw then
      match best with
      | none => patches := patches.push (flatIds[i]!, #[])
      | some (_, .inr j, _, _) =>
        if flat[j]!.area2 > 0 then throw "a patch lies inside a patch"
        patches := patches.push (flatIds[i]!, #[])
      | some (_, .inl _, _, _) => throw "a patch lies inside a band"
    else
      match best with
      | none => throw "a hole lies in no loop"
      | some (_, .inl j, du, dv) =>
        let _ ← spend room (s.corners.size + r.corners.size) 0 0
        let (s', ids) := s.addRing r du dv
        s := s'
        bandHoles := bandHoles.modify j (·.push ids)
      | some (_, .inr j, du, dv) =>
        if flat[j]!.area2 < 0 then throw "a hole lies inside a hole"
        let _ ← spend room (s.corners.size + r.corners.size) 0 0
        let (s', ids) := s.addRing r du dv
        s := s'
        patchHoles := patchHoles.modify j (·.push ids)
  for j in [0:bands.size] do
    s ← s.fill bands[j]! bandHoles[j]! room
  for (outer, _) in patches do
    let some k := flatIds.findIdx? (· == outer) | continue
    s ← s.fill outer patchHoles[k]! room
  refine s triTol cap room

/-- The grid resolution of a closed chart, before allocating any points. The same
doubling rule is used for the scene budget and the tessellation. -/
def gridSize (c : Chart) (tol : Float) (cap : Nat) : Except String (Nat × Nat) := do
  let (vlo, vhi) := match c.singularV with
    | (some a, some b) => (a, b)
    | _ => (-pi, pi)
  if !c.periodicU || ((c.singularV.1.isNone || c.singularV.2.isNone) && !c.periodicV) then
    throw "a whole face of a surface that is not closed"
  let worst := fun (nu nv : Nat) => Id.run do
    let du := turn / nu.toFloat
    let dv := (vhi - vlo) / nv.toFloat
    let mut m := 0.0
    for j in [0:nv] do
      m := max m (c.quad 0 du (vlo + j.toFloat * dv) (vlo + (j + 1).toFloat * dv))
    return m
  let mut nu := 8
  let mut nv := 4
  while worst nu nv > tol do
    if 2 * nu * nv * 2 > cap then throw s!"it needs more than {cap} triangles"
    if worst (2 * nu) nv ≤ worst nu (2 * nv) then nu := 2 * nu else nv := 2 * nv
  return (nu, nv)

/-- Triangulate a closed chart with two periodic angles or two poles. At a pole
one triangle per cell collapses to a segment and is omitted from the drawing. -/
def wholeGrid (c : Chart) (pts : Array F3) (tol : Float) (cap : Nat) : Except String Sheet := do
  let (nu, nv) ← gridSize c tol cap
  let (vlo, vhi) := match c.singularV with
    | (some a, some b) => (a, b)
    | _ => (-pi, pi)
  let mut s : Sheet := { chart := c, points := pts }
  let poles := c.singularV.1.isSome
  -- The points of the grid: one per pole, one per other place, the last column and row sharing
  -- the first's.
  let mut ids : Array (Array Nat) := #[]
  for j in [0:nv + 1] do
    let v := vlo + (vhi - vlo) * j.toFloat / nv.toFloat
    let mut row := #[]
    if poles && (j == 0 || j == nv) then
      s := { s with points := s.points.push (c.point ⟨0, v⟩) }
      row := Array.replicate nu (s.points.size - 1)
    else if !poles && j == nv then
      row := ids[0]!
    else
      for i in [0:nu] do
        s := { s with points := s.points.push (c.point ⟨turn * i.toFloat / nu.toFloat, v⟩) }
        row := row.push (s.points.size - 1)
    ids := ids.push row
  let mut at_ : Array (Array Nat) := #[]
  for j in [0:nv + 1] do
    let v := vlo + (vhi - vlo) * j.toFloat / nv.toFloat
    let mut row := #[]
    for i in [0:nu + 1] do
      let (s', k) := s.add ⟨turn * i.toFloat / nu.toFloat, v⟩ ids[j]![i % nu]!
      s := s'
      row := row.push k
    at_ := at_.push row
  let mut tris := #[]
  for j in [0:nv] do
    for i in [0:nu] do
      let (a, b) := (at_[j]![i]!, at_[j]![i + 1]!)
      let (d, e) := (at_[j + 1]![i]!, at_[j + 1]![i + 1]!)
      tris := tris ++ #[(a, b, e), (a, e, d)]
  return { s with tris }

end CadView.Cad.Mesh
