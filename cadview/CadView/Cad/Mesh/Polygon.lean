/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView.Cad.Mesh.Chart

/-!
# Polygons in the plane of parameters

The faces are cut into triangles in the plane of their chart's parameters. A region there is an
outer polygon, counter-clockwise, with holes, clockwise; each polygon is an array of indices into
a table of points. This module joins the holes to the outer polygon by bridges (two copies of a
segment, one each way) and cuts the polygon into triangles by clipping ears.

The ear test counts a point on the boundary of a candidate ear as inside it, so that no triangle
covers another vertex; a point with the index of a corner is never a hindrance. Three corners in a
row on one line are clipped as a flat triangle only when no other ear is left, and only when the
middle one lies between the others: the face then keeps that corner, which an edge of the
neighbouring face may share.

## Main definitions

* `CadView.Cad.Mesh.area2`, `CadView.Cad.Mesh.inside`, `CadView.Cad.Mesh.crosses`.
* `CadView.Cad.Mesh.bridge`: an outer polygon and its holes as one polygon.
* `CadView.Cad.Mesh.earClip`: the triangles of a polygon.

## Tags

CAD, tessellation, polygon, triangulation
-/

namespace CadView.Cad.Mesh

/-- Twice the signed area of the triangle `a, b, c`: positive when it turns counter-clockwise. -/
def cross3 (a b c : P2) : Float := (b.u - a.u) * (c.v - a.v) - (b.v - a.v) * (c.u - a.u)

/-- Twice the signed area of the polygon through `pts[i]` for `i` in `poly`. -/
def area2 (pts : Array P2) (poly : Array Nat) : Float := Id.run do
  let mut s := 0
  for i in [0:poly.size] do
    let a := pts[poly[i]!]!
    let b := pts[poly[(i + 1) % poly.size]!]!
    s := s + (a.u * b.v - b.u * a.v)
  return s

/-- Whether the point `p` lies inside the polygon `poly` (by the crossings of a ray to the
right; a point on the boundary may go either way). -/
def inside (pts : Array P2) (poly : Array Nat) (p : P2) : Bool := Id.run do
  let mut c := false
  for i in [0:poly.size] do
    let a := pts[poly[i]!]!
    let b := pts[poly[(i + 1) % poly.size]!]!
    if (a.v > p.v) != (b.v > p.v) then
      let x := a.u + (p.v - a.v) / (b.v - a.v) * (b.u - a.u)
      if p.u < x then c := !c
  return c

/-- Whether the closed segments from `a` to `b` and from `c` to `d` meet. -/
def crosses (a b c d : P2) : Bool :=
  let d1 := cross3 a b c
  let d2 := cross3 a b d
  let d3 := cross3 c d a
  let d4 := cross3 c d b
  let onSeg (p q r : P2) : Bool :=
    min p.u q.u ≤ r.u && r.u ≤ max p.u q.u && min p.v q.v ≤ r.v && r.v ≤ max p.v q.v
  if ((d1 > 0 && d2 < 0) || (d1 < 0 && d2 > 0)) && ((d3 > 0 && d4 < 0) || (d3 < 0 && d4 > 0))
  then true
  else (d1 == 0 && onSeg a b c) || (d2 == 0 && onSeg a b d) || (d3 == 0 && onSeg c d a) ||
    (d4 == 0 && onSeg c d b)

/-- Whether `p` lies in the closed triangle `a, b, c` (counter-clockwise). -/
def inTriangle (a b c p : P2) : Bool :=
  cross3 a b p ≥ 0 && cross3 b c p ≥ 0 && cross3 c a p ≥ 0

/-- Whether the segment from the polygon's corner `p`, between `prev` and `next` in
counter-clockwise order, toward `m` starts into the inside of the polygon. -/
def opensTo (prev p next m : P2) : Bool :=
  if cross3 prev p next > 0 then cross3 p m prev > 0 && cross3 m p next > 0
  else !(cross3 p m next ≥ 0 && cross3 m p prev ≥ 0)

/-- The polygon `outer` with the hole `hole` joined to it by a bridge from the hole's
rightmost point to a point of `outer` that it sees (the method of D. Eberly, "Triangulation by
ear clipping"), or `none` when no such point is found. An earlier bridge leaves two or more
corners of `outer` at one place. The new one starts at the corner that opens toward the hole
(`opensTo`), so that no two bridges cross. -/
def bridgeOne (pts : Array P2) (outer hole : Array Nat) : Option (Array Nat) := Id.run do
  -- The hole's rightmost point.
  let mut mi := 0
  for i in [1:hole.size] do
    if pts[hole[i]!]!.u > pts[hole[mi]!]!.u then mi := i
  let m := pts[hole[mi]!]!
  -- The nearest crossing of the ray to the right with an edge of `outer`.
  let mut best : Option (Float × Nat) := none
  for i in [0:outer.size] do
    let a := pts[outer[i]!]!
    let b := pts[outer[(i + 1) % outer.size]!]!
    if (a.v ≤ m.v && m.v ≤ b.v) || (b.v ≤ m.v && m.v ≤ a.v) then
      let x := if a.v == b.v then max a.u b.u else a.u + (m.v - a.v) / (b.v - a.v) * (b.u - a.u)
      if x ≥ m.u then
        let k := if a.u > b.u then i else (i + 1) % outer.size
        match best with
        | some (bx, _) => if x < bx then best := some (x, k)
        | none => best := some (x, k)
  let some (ix, k) := best | return none
  let i := pts[outer[k]!]!
  let at_ : P2 := ⟨ix, m.v⟩
  -- A reflex point of `outer` inside the triangle `m, at_, i` hides `i`: take the one at the
  -- smallest angle from the ray instead.
  let mut pick := k
  let mut bestAngle := 2.0
  let mut nearest := 1e308
  let tri := if cross3 m at_ i ≥ 0 then (m, at_, i) else (m, i, at_)
  for j in [0:outer.size] do
    if j == k then continue
    let p := pts[outer[j]!]!
    let prev := pts[outer[(j + outer.size - 1) % outer.size]!]!
    let next := pts[outer[(j + 1) % outer.size]!]!
    if cross3 prev p next ≤ 0 && inTriangle tri.1 tri.2.1 tri.2.2 p && p.u ≥ m.u then
      let dx := p.u - m.u
      let dy := (p.v - m.v).abs
      let ang := dy / (dx * dx + dy * dy).sqrt
      if ang < bestAngle || (ang == bestAngle && dx < nearest) then
        bestAngle := ang
        nearest := dx
        pick := j
  -- Of the corners at the place of that point, the one that opens toward the hole.
  let place := pts[outer[pick]!]!
  let twin := (List.range outer.size).find? fun j =>
    let p := pts[outer[j]!]!
    p.u == place.u && p.v == place.v && opensTo pts[outer[(j + outer.size - 1) % outer.size]!]! p
      pts[outer[(j + 1) % outer.size]!]! m
  pick := twin.getD pick
  let hs := (Array.range hole.size).map fun t => hole[(mi + t) % hole.size]!
  let before := outer.extract 0 (pick + 1)
  let after := outer.extract pick outer.size
  return some (before ++ hs ++ #[hole[mi]!] ++ after)

/-- The polygon `outer` with every hole of `holes` joined to it, the rightmost holes first, or
`none` when a hole cannot be joined. -/
def bridge (pts : Array P2) (outer : Array Nat) (holes : Array (Array Nat)) :
    Option (Array Nat) := Id.run do
  let right (h : Array Nat) : Float := h.foldl (fun m i => max m pts[i]!.u) (-1e308)
  let sorted := holes.qsort fun a b => right a > right b
  let mut poly := outer
  for h in sorted do
    match bridgeOne pts poly h with
    | some p => poly := p
    | none => return none
  return some poly

/-- The triangles of the polygon `poly` (counter-clockwise, its holes already joined), as
triples of indices into `pts`, by clipping ears (see the module docstring), or `none` when no
ear is left before the polygon is used up. `eps` is the area below which a triangle is flat. -/
def earClip (pts : Array P2) (poly : Array Nat) (eps : Float) :
    Option (Array (Nat × Nat × Nat)) := Id.run do
  let n := poly.size
  if n < 3 then return some #[]
  let mut next := (Array.range n).map fun i => (i + 1) % n
  let mut prev := (Array.range n).map fun i => (i + n - 1) % n
  let mut alive := n
  let mut out : Array (Nat × Nat × Nat) := #[]
  let mut cur := 0
  let mut fuel := 4 * n * n + 16
  while alive > 3 && fuel > 0 do
    fuel := fuel - 1
    -- Look round the polygon once for a proper ear, then for a flat one.
    let mut found : Option Nat := none
    let mut flat : Option Nat := none
    let mut b := cur
    for _ in [0:alive] do
      let a := prev[b]!
      let c := next[b]!
      let (ia, ib, ic) := (poly[a]!, poly[b]!, poly[c]!)
      let (pa, pb, pc) := (pts[ia]!, pts[ib]!, pts[ic]!)
      let ar := cross3 pa pb pc
      if ar > eps then
        -- No other point of the polygon may lie in the ear.
        let mut clear := true
        let mut j := next[c]!
        while j != a && clear do
          let ij := poly[j]!
          if ij != ia && ij != ib && ij != ic then
            let pj := pts[ij]!
            let reflex := cross3 pts[poly[prev[j]!]!]! pj pts[poly[next[j]!]!]! ≤ eps
            if reflex && inTriangle pa pb pc pj then clear := false
          j := next[j]!
        if clear then
          found := some b
          break
      else if ar.abs ≤ eps && flat.isNone && ia != ic &&
          (pb.u - pa.u) * (pc.u - pb.u) + (pb.v - pa.v) * (pc.v - pb.v) > 0 then
        flat := some b
      b := next[b]!
    match found <|> flat with
    | none => return none
    | some e =>
      let a := prev[e]!
      let c := next[e]!
      out := out.push (poly[a]!, poly[e]!, poly[c]!)
      next := next.set! a c
      prev := prev.set! c a
      alive := alive - 1
      cur := c
  if alive == 3 then
    let a := cur
    let b := next[a]!
    let c := next[b]!
    out := out.push (poly[a]!, poly[b]!, poly[c]!)
  else return none
  return some out

end CadView.Cad.Mesh
