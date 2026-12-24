/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView.Cad.Mesh.Chart
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Polygons in the plane of parameters

The faces are cut into triangles in the plane of their chart's parameters. A region there is an
outer polygon, counter-clockwise, with holes, clockwise; each polygon is an array of indices into
a table of points. This module joins the holes to the outer polygon by bridges (two copies of a
segment, one each way) and cuts the polygon into triangles by clipping ears.

A bridge runs from the rightmost point of a hole to the nearest corner that this point sees, and it
passes no other corner. Where earlier bridges end, two or more corners of the polygon lie at one
place, each with a part of the inside between its two sides; the new bridge starts at the corner
whose part it enters. So no two bridges cross, and the polygon has its inside on its left all the
way round.

The ear test counts a point as inside a candidate ear also on its boundary, and outside it by no
more than rounding (`eps`), so that no triangle covers another vertex and no side of a triangle
passes through one: corners on one line, as in a row of holes, are on it only up to rounding. A
point with the index of a corner of the ear is never a hindrance. Three corners in a row on one line
are clipped as a flat triangle only when no other ear is left, and only when the middle one lies
between the others: the face then keeps that corner, which an edge of the neighbouring face may
share.

Where more than two surfaces meet, a loop may pass twice through one place, or a hole may touch the
outer polygon there, each time with the same point of the table. Such a hole is joined at that
place, with no bridge. A polygon that goes round a positive area on each side of such a place is
cut in two there (`partsOf`). An ear at such a place keeps to the part of the inside between the two
sides of the polygon at its corner. What is left of a part that is all clipped but for one side,
there and back between two corners with one index, is dropped. Where two surfaces touch, a loop
passes twice through one place with two points of the table there. When neither a proper nor a flat
ear is left, an ear is clipped whose boundary only convex corners touch.

## Main definitions

* `CadView.Cad.Mesh.area2`, `CadView.Cad.Mesh.inside`, `CadView.Cad.Mesh.crosses`.
* `CadView.Cad.Mesh.joinAt`: an outer polygon and a hole that shares a corner with it as one
  polygon.
* `CadView.Cad.Mesh.bridge`: an outer polygon and its holes as one polygon.
* `CadView.Cad.Mesh.partsOf`: the parts of a polygon that have only a point in common.
* `CadView.Cad.Mesh.earClip`: the triangles of a polygon.
* `CadView.Cad.Mesh.simpleLoops`: a loop cut where it comes to one point twice.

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

/-- Whether `p` lies in the closed triangle `a, b, c` (counter-clockwise), or outside it by no more
than an area of `eps` at each side. -/
def inTriangle (a b c p : P2) (eps : Float) : Bool :=
  cross3 a b p ≥ -eps && cross3 b c p ≥ -eps && cross3 c a p ≥ -eps

/-- Whether the segment from the polygon's corner `p`, between `prev` and `next` in
counter-clockwise order, toward `m` starts into the inside of the polygon. -/
def opensTo (prev p next m : P2) : Bool :=
  if cross3 prev p next > 0 then cross3 p m prev > 0 && cross3 m p next > 0
  else !(cross3 p m next ≥ 0 && cross3 m p prev ≥ 0)

/-- Whether the segment from `m` to `p` meets the segment from `c` to `d`, or passes a corner of it
that is on the line through `m` and `p` but for an area of `eps`. Points that are `m` or `p` do not
count. -/
def blocks (m p c d : P2) (eps : Float) : Bool :=
  let own := fun (q : P2) => q == m || q == p
  let on := fun (q : P2) => !own q && (cross3 m p q).abs ≤ eps &&
    0 ≤ (q.u - m.u) * (p.u - m.u) + (q.v - m.v) * (p.v - m.v) &&
    0 ≤ (q.u - p.u) * (m.u - p.u) + (q.v - p.v) * (m.v - p.v)
  on c || on d || (!own c && !own d && crosses m p c d)

/-- The polygon `outer` with the hole `hole` joined to it by a bridge from the hole's rightmost
point to the nearest corner of `outer` that it sees past `outer` and every hole of `holes`, or
`none` when it sees none. An earlier bridge leaves two or more corners of `outer` at one place. The
new one starts at the corner that opens toward the hole (`opensTo`), so that no two bridges cross.
`eps` is the area below which three points count as on one line. -/
def bridgeOne (pts : Array P2) (outer hole : Array Nat) (holes : Array (Array Nat))
    (eps : Float) : Option (Array Nat) := Id.run do
  let mut mi := 0
  for i in [1:hole.size] do
    if pts[hole[i]!]!.u > pts[hole[mi]!]!.u then mi := i
  let m := pts[hole[mi]!]!
  let away := outer.map fun i =>
    let p := pts[i]!
    (p.u - m.u) * (p.u - m.u) + (p.v - m.v) * (p.v - m.v)
  let hidden := fun (p : P2) (poly : Array Nat) => (List.range poly.size).any fun i =>
    blocks m p pts[poly[i]!]! pts[poly[(i + 1) % poly.size]!]! eps
  let mut tried := Array.replicate outer.size false
  for _ in [0:outer.size] do
    let mut pick : Option Nat := none
    for j in [0:outer.size] do
      if !tried[j]! && pick.all (away[j]! < away[·]!) then pick := some j
    let some j := pick | return none
    tried := tried.set! j true
    let p := pts[outer[j]!]!
    if opensTo pts[outer[(j + outer.size - 1) % outer.size]!]! p
        pts[outer[(j + 1) % outer.size]!]! m && !hidden p outer && !holes.any (hidden p) then
      let hs := (Array.range hole.size).map fun t => hole[(mi + t) % hole.size]!
      return some (outer.extract 0 (j + 1) ++ hs ++ #[hole[mi]!] ++ outer.extract j outer.size)
  return none

/-- The polygon `outer` with the hole `hole` joined to it at a corner that both have, or `none`
when they have none. Where `outer` comes to that corner more than once, the hole is joined where
`outer` opens toward it. -/
def joinAt (pts : Array P2) (outer hole : Array Nat) : Option (Array Nat) := Id.run do
  let (n, h) := (outer.size, hole.size)
  for i in [0:h] do
    for j in [0:n] do
      if hole[i]! == outer[j]! && opensTo pts[outer[(j + n - 1) % n]!]! pts[outer[j]!]!
          pts[outer[(j + 1) % n]!]! pts[hole[(i + 1) % h]!]! then
        let hs := (Array.range h).map fun t => hole[(i + 1 + t) % h]!
        return some (outer.extract 0 (j + 1) ++ hs ++ outer.extract (j + 1) n)
  return none

/-- The polygon `outer` with every hole of `holes` joined to it, the rightmost holes first, or
`none` when a hole cannot be joined. `eps` is the area below which three points count as on one
line. -/
def bridge (pts : Array P2) (outer : Array Nat) (holes : Array (Array Nat)) (eps : Float) :
    Option (Array Nat) := Id.run do
  let right (h : Array Nat) : Float := h.foldl (fun m i => max m pts[i]!.u) (-1e308)
  let sorted := holes.qsort fun a b => right a > right b
  let mut poly := outer
  for h in sorted do
    match joinAt pts poly h <|> bridgeOne pts poly h sorted eps with
    | some p => poly := p
    | none => return none
  return some poly

/-- The parts of the polygon `poly` that have only a point in common: where it comes to one corner
twice and goes round a positive area each time in between, it is two polygons. A bridge, or a hole
joined at a corner, leaves a part of negative area there and stays. -/
def partsOf (pts : Array P2) (poly : Array Nat) : Array (Array Nat) := Id.run do
  let mut todo := #[poly]
  let mut out := #[]
  for _ in [0:2 * poly.size + 1] do
    let some p := todo.back? | break
    todo := todo.pop
    -- The places of each corner, each with twice the area gone round from the first corner to it.
    let mut places : Std.HashMap Nat (List (Nat × Float)) := {}
    let mut gone := 0.0
    let whole := area2 pts p
    let mut cut : Option (Nat × Nat) := none
    for j in [0:p.size] do
      let k := p[j]!
      let there := places.getD k []
      let turned := gone
      if let some (i, _) := there.find? fun (_, before) =>
          turned - before > 0 && whole - (turned - before) > 0 then
        cut := some (i, j)
        break
      places := places.insert k ((j, gone) :: there)
      let (a, b) := (pts[k]!, pts[p[(j + 1) % p.size]!]!)
      gone := gone + (a.u * b.v - b.u * a.v)
    match cut with
    | some (i, j) => todo := todo ++ #[p.extract 0 i ++ p.extract j p.size, p.extract i j]
    | none => out := out.push p
  return out ++ todo

/-- The triangles of the polygon `poly`, which is one of its own parts (`partsOf`), as `earClip`
gives them. -/
def clipPart (pts : Array P2) (poly : Array Nat) (eps : Float) :
    Option (Array (Nat × Nat × Nat)) := Id.run do
  let n := poly.size
  if n < 3 then return some #[]
  let mut next := (Array.range n).map fun i => (i + 1) % n
  let mut prev := (Array.range n).map fun i => (i + n - 1) % n
  let mut alive := n
  -- The points that the polygon comes to more than once.
  let mut seen : Std.HashSet Nat := {}
  let mut again : Std.HashSet Nat := {}
  for i in poly do
    if seen.contains i then again := again.insert i else seen := seen.insert i
  let mut out : Array (Nat × Nat × Nat) := #[]
  let mut cur := 0
  let mut fuel := 4 * n * n + 16
  while alive > 3 && fuel > 0 do
    fuel := fuel - 1
    -- Look round the polygon once for a proper ear, then for a flat one, then for an ear that
    -- only convex corners touch, as where the loop passes twice through a point.
    let mut found : Option Nat := none
    let mut flat : Option Nat := none
    let mut touched : Option Nat := none
    let mut back : Option Nat := none
    let mut b := cur
    for _ in [0:alive] do
      let a := prev[b]!
      let c := next[b]!
      let (ia, ib, ic) := (poly[a]!, poly[b]!, poly[c]!)
      if ia == ic then
        back := some b
        break
      let (pa, pb, pc) := (pts[ia]!, pts[ib]!, pts[ic]!)
      let ar := cross3 pa pb pc
      -- At a point that the polygon comes to more than once, the ear's new side has to run in the
      -- part of the inside that is between the polygon's sides there.
      let (d, e) := (poly[prev[a]!]!, poly[next[c]!]!)
      let own := (d == ic || !again.contains ia || opensTo pts[d]! pa pb pc) &&
        (e == ia || !again.contains ic || opensTo pb pc pts[e]! pa)
      if ar > eps && own then
        -- No other point of the polygon may lie in the ear.
        let mut clear := true
        let mut free := true
        let mut j := next[c]!
        while j != a && free && (clear || (flat.isNone && touched.isNone)) do
          let ij := poly[j]!
          if ij != ia && ij != ib && ij != ic then
            let pj := pts[ij]!
            if inTriangle pa pb pc pj eps then
              clear := false
              if inTriangle pa pb pc pj 0 &&
                  cross3 pts[poly[prev[j]!]!]! pj pts[poly[next[j]!]!]! ≤ eps then
                free := false
          j := next[j]!
        if clear then
          found := some b
          break
        if free && touched.isNone then touched := some b
      else if ar.abs ≤ eps && flat.isNone &&
          (pb.u - pa.u) * (pc.u - pb.u) + (pb.v - pa.v) * (pc.v - pb.v) > 0 then
        flat := some b
      b := next[b]!
    if let some e := back then
      let a := prev[e]!
      let c := next[next[e]!]!
      next := next.set! a c
      prev := prev.set! c a
      alive := alive - 2
      cur := c
      continue
    match found <|> flat <|> touched with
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
    let (ia, ib, ic) := (poly[a]!, poly[b]!, poly[c]!)
    unless ia == ib || ib == ic || ic == ia do out := out.push (ia, ib, ic)
  else if alive > 3 then return none
  return some out

/-- The triangles of the polygon `poly` (counter-clockwise, its holes already joined), as
triples of indices into `pts`, by clipping ears (see the module docstring), or `none` when no
ear is left before the polygon is used up. `eps` is the area below which a triangle is flat. -/
def earClip (pts : Array P2) (poly : Array Nat) (eps : Float) :
    Option (Array (Nat × Nat × Nat)) :=
  (partsOf pts poly).foldlM (init := #[]) fun acc p => (clipPart pts p eps).map (acc ++ ·)

/-- The loop `ids` of points cut into loops that come to no point twice. Between two of its visits
to one point it goes round a loop of its own. -/
def simpleLoops (ids : Array Nat) : Array (Array Nat) := Id.run do
  let mut out := #[]
  let mut path : Array Nat := #[]
  for i in ids do
    if let some k := path.findIdx? (· == i) then
      out := out.push (path.extract k path.size)
      path := path.extract 0 k
    path := path.push i
  -- There and back between two points is nothing.
  return (out.push path).filter (·.size > 2)

end CadView.Cad.Mesh
