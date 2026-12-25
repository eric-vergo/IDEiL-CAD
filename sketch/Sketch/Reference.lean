/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanKernel.Select
import Sketch.Build

/-!
# Edges of the part in a sketch

A sketch on a face of a part (`Sketch.Plane.face`) can take edges of that part. `edgeOf` draws a
straight edge, seen along the normal of the plane, as a segment with its two ends, and `circleOf`
draws the circle that an edge runs on, with its centre. Both are fixed where the part has them and
are construction, so they are there to hold on to: constraints name them like anything else.

```lean
def plan : Sketch := open Sketch.Build in sketch (plane := .face slab (.face "slab.top")) do
  let e ← edgeOf "e" (.edge "slab.top" "slab.right")
  let c ← point "c"
  let k ← circle "k" c
  distanceTo c e.line 4
  distance c e.start 6
  radius k 2
```

An edge is found by the names of its faces (`LeanKernel.EdgePick`), each time the part is built, so
the sketch follows when the part changes. Where the edge is not there any more, or is another one of
several, the sketch says so (`Sketch.missing`) and nothing is made of it.

The segment runs from `start` to `stop` along `n × m`, where `n` and `m` point out of the part at
the two faces in the order in which the pick names them. So a size that changes does not swap the
ends.

## Main definitions

* `Sketch.EdgeRef`, `Sketch.CircleRef`: what the two statements give.
* `Sketch.Build.edgeOf`, `Sketch.Build.circleOf`: the statements.
-/

namespace Sketch

open LeanKernel

/-- A straight edge of a part in a sketch. -/
structure EdgeRef where
  /-- Its first end. -/
  start : Pt
  /-- Its other end. -/
  stop : Pt
  /-- The segment between them. -/
  line : Straight
deriving Repr, Inhabited, DecidableEq

/-- The circle of a round edge of a part in a sketch. -/
structure CircleRef where
  /-- Its centre. -/
  centre : Pt
  /-- The circle. -/
  round : Round
deriving Repr, Inhabited, DecidableEq

/-- The point `p` of space in the coordinates of the plane `f`, seen along its normal. -/
def inPlane (f : FaceFrame) (p : P3) : Surd × Surd :=
  let d := p - f.o
  (d.dot f.i, d.dot f.j)

/-- The one edge of the part under `site` that `pick` picks, with the boundary and the names of the
faces beside the edge. -/
def Site.edge (site : Site) (pick : EdgePick) : Res (Edge × Brep × List (List String)) := do
  let some (s, b) := site.part?
    | refuse .invalid "the sketch does not lie on a face of a part, so it has no edges to take"
  let l ← b.pickEdges s [pick]
  let [k] := l
    | refuse .invalid s!"one edge has to be picked, and this picks {l.length}"
  let some e := b.edges[k]? | refuse .invalid "one edge has to be picked"
  return (e, b, (b.edgeNames s)[k]?.getD [])

/-- The ends of the straight edge that `pick` picks, in the coordinates of the plane. -/
def Site.ends (site : Site) (pick : EdgePick) : Res ((Surd × Surd) × (Surd × Surd)) := do
  let (e, b, names) ← site.edge pick
  unless e.curve matches .line .. do
    refuse .invalid "the edge is not straight; a round one is taken by `circleOf`"
  let [p, q] := e.corners | refuse .invalid "the edge has no two ends"
  let f := site.frame
  let (x, y) := (inPlane f p, inPlane f q)
  if (x.1 - y.1).isZero && (x.2 - y.2).isZero then
    refuse .invalid "the edge stands square to the plane of the sketch, so it is a point there"
  -- the direction that the names of the faces give
  let outward := fun (i : Nat) => do
    let u ← e.uses[i]?
    return ((← b.surfs[u.surf]?).facingOut u.out).grad e.mark
  let along? : Option P3 := match pick with
    | .edge a a' .. => do
      let i ← names.findIdx? (·.contains a)
      let j ← (List.range names.length).find? fun j => j != i && (names[j]?.getD []).contains a'
      return (← outward i).cross (← outward j)
    | .around .. => none
  let back := along?.any fun d => (d.dot (q - p)).sign < 0
  return if back then (y, x) else (x, y)

/-- The centre and the radius of the circle that the edge that `pick` picks runs on, in the
coordinates of the plane. -/
def Site.circle (site : Site) (pick : EdgePick) : Res ((Surd × Surd) × Surd) := do
  let (e, _, _) ← site.edge pick
  let .circle c a _ _ r2 := e.curve | refuse .invalid "the edge does not run on a circle"
  let turn := a.cross site.frame.k
  unless (turn.dot turn).isZero do
    refuse .invalid "the circle of the edge is not parallel to the plane of the sketch"
  return (inPlane site.frame c, ← rootOf "the radius of an edge" r2)

namespace Build

/-- What the sketch takes from its part, or `missing`, with a note of why it was not found. The
sketch is then not well formed, so the numbers of `missing` are never those of a solution. -/
private def taken {α : Type} (name : String) (missing : α) (find : Site → Res α) : Build α := do
  let plane := (← get).plane
  let found : Res (α × Exactness) := do
    let site ← plane.found
    return (← find site, site.exactness)
  match found with
  | .ok (x, m) =>
    modify fun s => { s with exactness := s.exactness.min m }
    return x
  | .error r =>
    modify fun s => { s with missing := s.missing ++
      [s!"{name} was not found in the part: {r.why}"] }
    return missing

/-- The straight edge `pick` of the part that the sketch lies on, as a segment that is fixed and
construction. -/
def edgeOf (name : String) (pick : EdgePick) : Build EdgeRef := do
  let (p, q) ← taken name ((0, 0), (1, 0)) (·.ends pick)
  let start ← point s!"{name}.start"
  let stop ← point s!"{name}.stop"
  let line ← segment name start stop
  construction line
  fix start p.1 p.2
  fix stop q.1 q.2
  return { start, stop, line }

/-- The circle of the round edge `pick` of the part that the sketch lies on, fixed and
construction. -/
def circleOf (name : String) (pick : EdgePick) : Build CircleRef := do
  let (c, r) ← taken name ((0, 0), 1) (·.circle pick)
  let centre ← point s!"{name}.centre"
  let round ← circle name centre
  construction round
  fix centre c.1 c.2
  radius round r
  return { centre, round }

end Build

end Sketch
