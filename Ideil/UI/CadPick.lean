/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.CadPart

/-!
# The part under the pointer

A line of sight of the camera (`Camera.ray`) meets the triangles of a scene and passes near its
edges. The parts it meets come out in the order of their depth.

The box tree (`PickIndex`) holds the triangles and the segments of the edges. An inner node holds
the places of its two children. A leaf holds the start of its run of `PickIndex.order` and its
length with `leafBit` set. A number of `order` below the count of triangles is a triangle, and the
others are segments, counted from there. The line of sight is parallel to the camera's direction, so
a node is left out when the outline of its box on the view's plane does not reach the place looked
at.

## Main definitions

* `Ideil.UI.Cad.Hit`: a part under the pointer, with its depth and its point.
* `Ideil.UI.Cad.PickIndex.of`: the box tree of a scene.
* `Ideil.UI.Cad.Shape.hits`, `Ideil.UI.Cad.Shape.pick?`: the parts at a place of the view.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.UI.Cad

/-- A part under the pointer. -/
structure Hit where
  /-- The part. -/
  part : Part
  /-- `Camera.depth` of the point that was hit. -/
  depth : Float
  /-- The point, in the units of the scene. -/
  at_ : Vec3
  deriving Repr, Inhabited

/-! ## The tree -/

/-- Set in the second word of a leaf. -/
def PickIndex.leafBit : UInt32 := 0x80000000

/-- The most items of a leaf that can still be divided. -/
def PickIndex.leafMax : Nat := 8

namespace Pick

/-- The number of triangles of `s`. -/
def triCount (s : Shape) : Nat := s.tris.size / 3

/-- The position of the vertex `i` of the vertex table. -/
@[inline] def vert (s : Shape) (i : UInt32) : Vec3 :=
  let k := 6 * i.toNat
  ⟨s.verts.get! k, s.verts.get! (k + 1), s.verts.get! (k + 2)⟩

/-- The three corners of the triangle `t`. -/
@[inline] def corners (s : Shape) (t : Nat) : Vec3 × Vec3 × Vec3 :=
  (vert s s.tris[3 * t]!, vert s s.tris[3 * t + 1]!, vert s s.tris[3 * t + 2]!)

/-- The point `i` of the polyline `e`. -/
@[inline] def point (e : FloatArray) (i : Nat) : Vec3 :=
  ⟨e.get! (3 * i), e.get! (3 * i + 1), e.get! (3 * i + 2)⟩

/-- The smallest box around two boxes. -/
def join (a b : Box) : Box :=
  { lo := ⟨min a.lo.x b.lo.x, min a.lo.y b.lo.y, min a.lo.z b.lo.z⟩,
    hi := ⟨max a.hi.x b.hi.x, max a.hi.y b.hi.y, max a.hi.z b.hi.z⟩ }

/-- The last place `i` below `n` with `first i ≤ k`, for a `first` that does not decrease. -/
def lastLe (first : Nat → Nat) (n k : Nat) : Option Nat := Id.run do
  let mut lo := 0
  let mut hi := n
  -- every place below `lo` fits, none from `hi` on
  for _ in [0:64] do
    if lo ≥ hi then break
    let mid := (lo + hi) / 2
    if first mid ≤ k then lo := mid + 1 else hi := mid
  return if lo == 0 then none else some (lo - 1)

/-- The face that holds the triangle `t`. -/
def faceOf? (s : Shape) (t : Nat) : Option Nat := do
  let i ← lastLe (fun i => s.faces[i]!.firstTri) s.faces.size t
  if t < s.faces[i]!.firstTri + s.faces[i]!.triCount then some i else none

/-- The edge that holds the segment `g`, with the place of the segment in it. -/
def edgeOf? (s : Shape) (g : Nat) : Option (Nat × Nat) := do
  let i ← lastLe (fun i => s.edgeParts[i]!.firstSeg) s.edgeParts.size g
  let k := g - s.edgeParts[i]!.firstSeg
  if k < s.edgeParts[i]!.segCount && 3 * k + 5 < s.edges[i]!.size then some (i, k) else none

/-- A node of the tree that waits for its items: its place, its run of the order, and a box that
holds their centres. -/
structure Job where
  /-- The node. -/
  node : Nat
  /-- The first item. -/
  first : Nat
  /-- The number of items. -/
  count : Nat
  /-- Holds the centres of the items. -/
  cell : Box

/-- The coordinate of `p` on the axis `k` (0, 1 or 2). -/
@[inline] def coord (p : Vec3) (k : Nat) : Float := if k == 0 then p.x else if k == 1 then p.y else
    p.z

/-- `p` with the coordinate `v` on the axis `k`. -/
def setCoord (p : Vec3) (k : Nat) (v : Float) : Vec3 :=
  if k == 0 then { p with x := v } else if k == 1 then { p with y := v } else { p with z := v }

/-- The longest side of `b`: its axis. -/
def longAxis (b : Box) : Nat :=
  let (x, y, z) := (b.hi.x - b.lo.x, b.hi.y - b.lo.y, b.hi.z - b.lo.z)
  if x ≥ y && x ≥ z then 0 else if y ≥ z then 1 else 2

/-- The items `first … first + count - 1` of `order` arranged so that those whose centre is below
`at_` on the axis `k` come first, and the place where the others start. -/
def partition (centres : FloatArray) (order : Array UInt32) (first count k : Nat) (at_ : Float) :
    Array UInt32 × Nat := Id.run do
  let mut order := order
  let mut m := first
  for i in [first:first + count] do
    if centres.get! (3 * order[i]!.toNat + k) < at_ then
      order := order.swapIfInBounds i m
      m := m + 1
  return (order, m)

end Pick

open Pick in
/-- The box tree of the triangles and edges of `s`. A cell is halved across its longest side until
its items are few, and by their count when halving does not part them. The time is linear in the
items for each level of the tree. -/
def PickIndex.of (s : Shape) : PickIndex := Id.run do
  let nt := triCount s
  let segs := s.edgeParts.foldl (fun n e => n + e.segCount) 0
  let n := nt + segs
  if n == 0 then return {}
  let mut centres : FloatArray := .emptyWithCapacity (3 * n)
  for t in [0:nt] do
    let (a, b, c) := corners s t
    centres := ((centres.push ((a.x + b.x + c.x) / 3)).push ((a.y + b.y + c.y) / 3)).push
      ((a.z + b.z + c.z) / 3)
  for i in [0:s.edgeParts.size] do
    let e := s.edges.getD i .empty
    for k in [0:s.edgeParts[i]!.segCount] do
      let (a, b) := (point e k, point e (k + 1))
      centres := ((centres.push ((a.x + b.x) / 2)).push ((a.y + b.y) / 2)).push ((a.z + b.z) / 2)
  let mut order : Array UInt32 := Array.ofFn (n := n) fun i => i.val.toUInt32
  let mut nodes : Array UInt32 := #[0, 0]
  let mut jobs : Array Job := #[{ node := 0, first := 0, count := n, cell := s.box }]
  -- each step makes one node, and a tree with leaves of at least one item has fewer than `2 n`
  for _ in [0:2 * n] do
    let some j := jobs.back? | break
    jobs := jobs.pop
    if j.count ≤ leafMax then
      nodes := (nodes.set! (2 * j.node) j.first.toUInt32).set! (2 * j.node + 1)
        (j.count.toUInt32 ||| leafBit)
      continue
    let mut cell := j.cell
    let mut mid := j.first
    let mut right := j.cell
    for _ in [0:48] do
      let k := longAxis cell
      let at_ := (coord cell.lo k + coord cell.hi k) / 2
      let (order', m) := partition centres order j.first j.count k at_
      order := order'
      let below := { cell with hi := setCoord cell.hi k at_ }
      let above := { cell with lo := setCoord cell.lo k at_ }
      if m == j.first then cell := above
      else if m == j.first + j.count then cell := below
      else
        mid := m
        right := above
        cell := below
        break
    if mid == j.first then
      mid := j.first + j.count / 2
      right := cell
    let l := nodes.size / 2
    nodes := (((nodes.push 0).push 0).push 0).push 0
    nodes := (nodes.set! (2 * j.node) l.toUInt32).set! (2 * j.node + 1) (l + 1).toUInt32
    jobs := (jobs.push { node := l, first := j.first, count := mid - j.first, cell }).push
      { node := l + 1, first := mid, count := j.first + j.count - mid, cell := right }
  -- the boxes from the last node to the first: a child has a larger place than its parent
  let count := nodes.size / 2
  let mut boxes : FloatArray := ⟨Array.replicate (6 * count) 0⟩
  let itemBox (i : Nat) : Box :=
    if i < nt then
      let (a, b, c) := corners s i
      join (join ⟨a, a⟩ ⟨b, b⟩) ⟨c, c⟩
    else match edgeOf? s (i - nt) with
      | some (e, k) =>
        let (a, b) := (point s.edges[e]! k, point s.edges[e]! (k + 1))
        join ⟨a, a⟩ ⟨b, b⟩
      | none => s.box
  for q in [0:count] do
    let i := count - 1 - q
    let (a, b) := (nodes[2 * i]!, nodes[2 * i + 1]!)
    let mut box : Box := {}
    if b &&& leafBit != 0 then
      let first := a.toNat
      box := itemBox order[first]!.toNat
      for o in [first + 1:first + (b ^^^ leafBit).toNat] do
        box := join box (itemBox order[o]!.toNat)
    else
      let get (j : Nat) : Box :=
        { lo := ⟨boxes.get! (6 * j), boxes.get! (6 * j + 1), boxes.get! (6 * j + 2)⟩,
          hi := ⟨boxes.get! (6 * j + 3), boxes.get! (6 * j + 4), boxes.get! (6 * j + 5)⟩ }
      box := join (get a.toNat) (get b.toNat)
    boxes := ((boxes.set! (6 * i) box.lo.x).set! (6 * i + 1) box.lo.y).set! (6 * i + 2) box.lo.z
    boxes := ((boxes.set! (6 * i + 3) box.hi.x).set! (6 * i + 4) box.hi.y).set! (6 * i + 5) box.hi.z
  return { boxes, nodes, order }

/-! ## Looking along a line of sight -/

namespace Pick

/-- The view's plane at a place of it: `right`, `up` and `dir` measured from `origin`. -/
structure Sight where
  /-- The place, on the plane through the camera's target. -/
  origin : Vec3
  /-- To the right. -/
  right : Vec3
  /-- Up. -/
  up : Vec3
  /-- Away from the viewer. -/
  dir : Vec3

/-- The line of sight of `c` at `(u, v)` with the axes of the view. -/
def Sight.of (c : Camera) (u v : Float) : Sight :=
  { origin := (c.ray u v).origin, right := c.right, up := c.up, dir := c.dir }

/-- `p` across, up and away, from the place of the sight. -/
@[inline] def Sight.see (g : Sight) (p : Vec3) : Vec3 :=
  let d := V.sub p g.origin
  ⟨V.dot d g.right, V.dot d g.up, V.dot d g.dir⟩

/-- The items of `x` whose leaf's box, seen along `g`, comes within `tol` of the place. -/
def near (x : PickIndex) (g : Sight) (tol : Float) : Array Nat := Id.run do
  if x.nodes.isEmpty then return #[]
  let (r, p) := (g.right, g.up)
  let mut out := #[]
  let mut stack : Array Nat := #[0]
  for _ in [0:x.nodes.size] do
    let some i := stack.back? | break
    stack := stack.pop
    let b (k : Nat) : Float := x.boxes.get! (6 * i + k)
    let mid : Vec3 := ⟨(b 0 + b 3) / 2, (b 1 + b 4) / 2, (b 2 + b 5) / 2⟩
    let ext : Vec3 := ⟨(b 3 - b 0) / 2, (b 4 - b 1) / 2, (b 5 - b 2) / 2⟩
    let d := V.sub mid g.origin
    let reach (a : Vec3) : Float := a.x.abs * ext.x + a.y.abs * ext.y + a.z.abs * ext.z
    -- a hair more than the box, for the rounding of these sums
    let slack := tol + 1e-12 * (V.norm mid + V.norm g.origin + V.norm ext)
    if (V.dot d r).abs > reach r + slack || (V.dot d p).abs > reach p + slack then continue
    let (a, c) := (x.nodes[2 * i]!, x.nodes[2 * i + 1]!)
    if c &&& PickIndex.leafBit != 0 then
      for o in [a.toNat:a.toNat + (c ^^^ PickIndex.leafBit).toNat] do
        out := out.push x.order[o]!.toNat
    else stack := (stack.push a.toNat).push c.toNat
  return out

/-- Where the line of sight `g` meets the triangle `t`: the depth from the sight's origin, and how
steeply the triangle runs away there (the change of depth over a step across). `none` beside it,
and for one seen from its side. -/
def meets (s : Shape) (g : Sight) (t : Nat) : Option (Float × Float) :=
  let (a, b, c) := corners s t
  let (a, b, c) := (g.see a, g.see b, g.see c)
  -- twice the areas of the three parts; two triangles with a common side get opposite numbers for
  -- it
  let wa := b.x * c.y - b.y * c.x
  let wb := c.x * a.y - c.y * a.x
  let wc := a.x * b.y - a.y * b.x
  if !((wa ≥ 0 && wb ≥ 0 && wc ≥ 0) || (wa ≤ 0 && wb ≤ 0 && wc ≤ 0)) then none else
  let w := wa + wb + wc
  if w == 0 then none else
  let z := (wa * a.z + wb * b.z + wc * c.z) / w
  let n := V.cross (V.sub b a) (V.sub c a)
  let slope := Float.sqrt (n.x * n.x + n.y * n.y) / n.z.abs
  if z.isFinite then some (z, slope) else none

/-- The place on the segment from `a` to `b` that is seen nearest to the sight's place: how far it
is from there on the view's plane, and its part of the way from `a`. -/
def nearest (a b : Vec3) : Float × Float :=
  let (dx, dy) := (b.x - a.x, b.y - a.y)
  let len := dx * dx + dy * dy
  let t := if len > 0 then max 0 (min 1 (-(a.x * dx + a.y * dy) / len)) else 0
  let (x, y) := (a.x + t * dx, a.y + t * dy)
  (Float.sqrt (x * x + y * y), t)

/-- True when a triangle hides the point `p` from the viewer. The mesh of a face can lie in front of
an edge of it by the deviation that the scene states, and more where the face runs away steeply. -/
def hidden (s : Shape) (g : Sight) (p : Vec3) : Bool :=
  let q := g.see p
  let origin := V.add g.origin (V.add (V.smul q.x g.right) (V.smul q.y g.up))
  let at_ : Sight := { g with origin }
  let size := V.norm (V.sub s.box.hi s.box.lo)
  let dev := if s.deviation > 0 then s.deviation else 1e-3 * size
  let nt := triCount s
  (near s.index at_ 0).any fun i =>
    i < nt && (s.bodies.isEmpty || (faceOf? s i).any s.faceShown) && match meets s at_ i with
      | some (z, slope) => z < q.z - (1e-6 * size + 4 * dev * (1 + min slope 50))
      | none => false

/-- An edge near a line of sight. -/
structure NearEdge where
  /-- Its place in `Shape.edgeParts`. -/
  edge : Nat
  /-- Its distance on the view's plane. -/
  away : Float
  /-- The depth of its nearest place. -/
  depth : Float
  /-- That place. -/
  at_ : Vec3
  /-- The smaller of `depth` and the depths of its faces under the pointer. -/
  key : Float
  deriving Inhabited

end Pick

open Pick in
/-- The parts at `(u, v)`, the front one first, without those of hidden bodies. An edge counts when it passes within `tol` (in the
units of `u` and `v`) and nothing hides it there; it comes before the faces that meet in it. Of the
edges in front of every face, the one that passes nearest comes first. -/
def Shape.hits (s : Shape) (c : Camera) (u v tol : Float) : Array Hit := Id.run do
  let g := Sight.of c u v
  let reach := tol * c.half
  let nt := triCount s
  let mut faces : Array (Nat × Float) := #[]
  let mut edges : Array NearEdge := #[]
  for i in near s.index g reach do
    if i < nt then
      let some (z, _) := meets s g i | continue
      let some f := faceOf? s i | continue
      if !s.faceShown f then continue
      match faces.findIdx? (·.1 == f) with
      | some k => faces := faces.modify k fun (f, z') => (f, min z z')
      | none => faces := faces.push (f, z)
    else
      let some (e, k) := edgeOf? s (i - nt) | continue
      if !s.edgeShown e then continue
      let (a, b) := (point s.edges[e]! k, point s.edges[e]! (k + 1))
      let (sa, sb) := (g.see a, g.see b)
      let (away, t) := nearest sa sb
      if !(away ≤ reach) then continue
      let depth := sa.z + t * (sb.z - sa.z)
      let hit : NearEdge :=
        { edge := e, away, depth, at_ := V.add a (V.smul t (V.sub b a)), key := depth }
      -- of one edge, the place that is nearest, the front one of two as near
      let better (o : NearEdge) : Bool := away < o.away || (away == o.away && depth < o.depth)
      match edges.findIdx? (·.edge == e) with
      | some k => if better edges[k]! then edges := edges.set! k hit
      | none => edges := edges.push hit
  let seen := (edges.filter fun e => !hidden s g e.at_).map fun e =>
    let own := s.edgeParts[e.edge]!.faces
    { e with key := faces.foldl (fun m (f, z) => if own.contains f then min m z else m) e.depth }
  let front := faces.foldl (fun m (_, z) => min m z) (1 / 0)
  let size := V.norm (V.sub s.box.hi s.box.lo)
  let early (e : NearEdge) : Bool := e.key ≤ front + 4 * reach + 1e-6 * size
  -- as near as makes no difference: a quarter of the reach
  let step (e : NearEdge) : Float := if reach > 0 then (4 * e.away / reach).floor else 0
  let first := (seen.filter early).qsort fun a b =>
    if step a != step b then step a < step b else
    if a.depth != b.depth then a.depth < b.depth else a.edge < b.edge
  let edgeHit (e : NearEdge) : Hit := { part := .edge e.edge, depth := e.depth, at_ := e.at_ }
  let faceHit (f : Nat) (z : Float) : Hit :=
    { part := .face f, depth := z, at_ := V.add g.origin (V.smul z g.dir) }
  -- the others in the order of their depth, an edge before its faces
  let rest := (seen.filter (!early ·)).map (fun e => (e.key, 0, e.edge, edgeHit e)) ++
    faces.map fun (f, z) => (z, 1, f, faceHit f z)
  let rest := rest.qsort fun (z, k, i, _) (z', k', i', _) =>
    if z != z' then z < z' else if k != k' then k < k' else i < i'
  return first.map edgeHit ++ rest.map (·.2.2.2)

/-- The first of `Shape.hits`. -/
def Shape.pick? (s : Shape) (c : Camera) (u v tol : Float) : Option Hit :=
  (s.hits c u v tol)[0]?

end Ideil.UI.Cad
