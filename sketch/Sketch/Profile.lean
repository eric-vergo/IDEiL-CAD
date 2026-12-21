/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Sketch.Solve

/-!
# From a solved sketch to a solid

The edges of a profile are the segments and the arcs of a sketch; lines and circles are
construction entities and never edges. The edges of a solved sketch are followed end to end into
one closed loop (`Sketch.Solution.outline`), which is the input of leancad's operations: a loop of
segments only is a polygon for `LeanKernel.Solid.extrude` and `LeanKernel.Solid.revolve`, and a
loop with arcs is a start point and a list of legs (`LeanKernel.Solid.Leg`) for
`LeanKernel.Solid.extrudePath` and `LeanKernel.Solid.revolvePath`.

The loop is found by the exact positions of the ends, so two edges join where their ends are at
one place, whether they share a point of the sketch or two coincident ones. A profile that is not
one closed loop is refused: an open end, a point where three or more edges meet, or a second loop
(a hole). So is a loop that crosses or touches itself, or runs back along itself
(`Sketch.Outline.crossing`): its edges are met pairwise in exact numbers, so a loop that passes is a
simple closed curve, which bounds a region of positive area. A profile revolved about the `z`
axis must lie where `x ≥ 0` (`Sketch.Outline.leftOfAxis`). A profile whose coordinates are
written with more independent square roots than the solver's budget allows an exact check to read
is refused as too large before any of this is computed; leancad's operations themselves are not
bounded by the budget.

## Main definitions

* `Sketch.Outline`: a closed profile as leancad reads it.
* `Sketch.Solution.outline`: the profile of a solved sketch, a simple closed loop.
* `Sketch.Solution.extrude`, `Sketch.Solution.revolve`: the solids.
-/

namespace Sketch

open LeanKernel
open LeanKernel.Solid (P2 Leg)
open Exact

/-- A closed profile as leancad reads it: a start point and the legs from it back to it, and the
same loop as a polygon when every leg is straight. -/
structure Outline where
  /-- The start point. -/
  start : P2
  /-- The legs, the last one ending at the start. -/
  legs : List Leg
  /-- The corners in order, when every leg is straight. -/
  polygon? : Option (List P2)

/-- An edge of a profile as numbers: where it starts and stops, and the leg that goes from its
start to its stop. -/
structure Edge where
  /-- The entity. -/
  entity : Nat
  /-- Its start. -/
  start : P2
  /-- Its stop. -/
  stop : P2
  /-- The arc's centre and direction, for an arc. -/
  arc? : Option (P2 × Bool)

/-- The leg that goes along an edge, forwards or backwards. -/
def Edge.leg (e : Edge) (forwards : Bool) : Leg :=
  let stop := if forwards then e.stop else e.start
  match e.arc? with
  | some (c, ccw) => .arc c (if forwards then ccw else !ccw) stop
  | none => .to stop

/-- The edges of a solved sketch, in the order of its entities. -/
def Solution.edges (sol : Solution) : List Edge :=
  let v := sol.values
  sol.sketch.entities.zipIdx.filterMap fun (e, i) =>
    match e with
    | .segment _ a b => return { entity := i, start := ← v.point? a, stop := ← v.point? b,
                                 arc? := none }
    | .arc _ c a b ccw => return { entity := i, start := ← v.point? a, stop := ← v.point? b,
                                   arc? := some (← v.point? c, ccw) }
    | _ => none

/-- A refusal of a profile. -/
def Outline.refuse (msg : String) : Refusal :=
  { kind := .malformed, message := s!"sketch profile: {msg}" }

/-- The legs from `at_` along the edges `rest` until the loop is back at `home`, at most
`fuel` of them: at each end exactly one unused edge must go on. -/
def Outline.follow (s : Sketch) (home : P2) : Nat → P2 → List Edge → List Leg →
    Except Refusal (List Leg)
  | 0, _, _, _ => throw (Outline.refuse "the loop does not close")
  | fuel + 1, at_, rest, acc =>
    if same at_ home && !acc.isEmpty then
      if rest.isEmpty then return acc.reverse
      else throw (Outline.refuse s!"more than one loop: {", ".intercalate
        (rest.map (s.nameOf ·.entity))} are not on the first (a profile with holes is refused)")
    else
      let nexts := rest.filter fun e => same e.start at_ || same e.stop at_
      match nexts with
      | [e] =>
        let fwd := same e.start at_
        Outline.follow s home fuel (if fwd then e.stop else e.start)
          (rest.filter (·.entity != e.entity)) (e.leg fwd :: acc)
      | [] => throw (Outline.refuse "an open end: no edge goes on from a point")
      | _ => throw (Outline.refuse s!"three or more edges meet at one point: \
          {", ".intercalate (nexts.map (s.nameOf ·.entity))}")

/-- A piece of a loop: from `a` to `b`, straight, or along the circle about a centre,
counter-clockwise when the flag is set. -/
structure Piece where
  /-- Where it starts. -/
  a : P2
  /-- Where it stops. -/
  b : P2
  /-- The centre and the direction, for a piece of a circle. -/
  arc? : Option (P2 × Bool)
deriving Inhabited

/-- Whether, turning counter-clockwise from the direction `u`, the direction `w` comes no later
than the direction `v`: `w` lies on the counter-clockwise sweep from `u` to `v`, both ends
included. Each direction is placed in the half turn `[0, π)` or `[π, 2π)` from `u`, and within
one half turn by the sign of a cross product. -/
def sweeps (u v w : P2) : Bool :=
  let half := fun (x : P2) =>
    if (cross u x).sign > 0 || ((cross u x).isZero && (dot u x).sign > 0) then 0 else 1
  let (hw, hv) := ((half w : Nat), (half v : Nat))
  if hw != hv then hw < hv else (cross w v).sign ≥ 0

/-- Whether the point `x`, which lies on the line or the circle of a piece, lies on the piece. -/
def Piece.has (q : Piece) (x : P2) : Bool :=
  match q.arc? with
  | none => (dot (sub x q.a) (sub q.b q.a)).sign ≥ 0 && (dot (sub x q.b) (sub q.a q.b)).sign ≥ 0
  | some (c, ccw) =>
    if ccw then sweeps (sub q.a c) (sub q.b c) (sub x c)
    else sweeps (sub q.b c) (sub q.a c) (sub x c)

/-- Whether the point `x` lies on the piece other than at its two ends. -/
def Piece.inside (q : Piece) (x : P2) : Bool := q.has x && !same x q.a && !same x q.b

/-- The points where two pieces meet, and whether they run along each other over a stretch: two
pieces of one line or one circle do when an end of one lies inside the other, or when they are one
piece. -/
def Piece.meets (p q : Piece) : List P2 × Bool :=
  let along := fun (one : Bool) =>
    let ends := [q.a, q.b].filter p.has ++ [p.a, p.b].filter q.has
    let alike := (same p.a q.a && same p.b q.b) || (same p.a q.b && same p.b q.a)
    (ends, [q.a, q.b].any p.inside || [p.a, p.b].any q.inside || (alike && one))
  let found := fun (m : Meet) (one : Bool) =>
    match m with
    | .points xs => (xs.filter fun x => p.has x && q.has x, false)
    | .whole => along one
    | .none => ([], false)
  match p.arc?, q.arc? with
  | none, none => found (lineLine p.a (sub p.b p.a) q.a (sub q.b q.a)) true
  | none, some (c, _) => found (lineCircle p.a (sub p.b p.a) c (norm2 (sub q.a c))) true
  | some (c, _), none => found (lineCircle q.a (sub q.b q.a) c (norm2 (sub p.a c))) true
  | some (c, ccw), some (d, ccw') =>
    -- two pieces of one circle with the same ends are one piece when they turn alike from one end
    let one := (same p.a q.a && ccw == ccw') || (same p.a q.b && ccw != ccw')
    found (circleCircle c (norm2 (sub p.a c)) d (norm2 (sub q.a d))) one

/-- The pieces of a loop: from its start along each of its legs. The sketcher's loops have straight
legs and arcs only; a conic leg, which it never makes, is taken as its chord. -/
def Outline.pieces (o : Outline) : List Piece :=
  (o.legs.foldl (fun (at_, acc) leg =>
    match leg with
    | .to b | .bend _ _ b => (b, acc ++ [⟨at_, b, none⟩])
    | .arc c ccw b => (b, acc ++ [⟨at_, b, some (c, ccw)⟩])) (o.start, ([] : List Piece))).2

/-- Where a loop crosses or touches itself, or runs back along itself, when it does: two of its
pieces that meet anywhere but at the corner they share when they follow each other. Every pair of
pieces is met, so the work grows with the square of their number. -/
def Outline.crossing (o : Outline) : Option String :=
  let ps := o.pieces.toArray
  let n := ps.size
  (List.range n).findSome? fun i =>
    (List.range n).findSome? fun j =>
      if j ≤ i then none else
      let (p, q) := (ps.getD i default, ps.getD j default)
      -- the corners the two pieces share as neighbours in the loop
      let shared := (if j == i + 1 then [p.b] else []) ++
        (if i == 0 && j + 1 == n then [p.a] else [])
      let (xs, along) := p.meets q
      if along then some "two of its edges run along each other"
      else (xs.find? fun x => !shared.any (same x)).map fun x =>
        s!"two of its edges meet at ({x.1}, {x.2}), which is not a corner between them"

/-- Why a loop does not lie where `x ≥ 0`, when it does not: a corner with `x < 0`, or a piece of
a circle that passes the circle's leftmost point while that point has `x < 0`. Where the circle
reaches `x < 0` and both ends of the piece do not, the piece reaches it exactly when it passes the
leftmost point. -/
def Outline.leftOfAxis (o : Outline) : Option String :=
  o.pieces.findSome? fun q =>
    if q.a.1.sign < 0 then some s!"a corner at ({q.a.1}, {q.a.2}) has x below zero" else
    match q.arc? with
    | none => none
    | some (c, ccw) =>
      -- the circle reaches `x < 0` when `c.x < r`, that is `c.x < 0` or `c.x² < r²`
      let reaches := c.1.sign < 0 || (c.1 * c.1 - norm2 (sub q.a c)).sign < 0
      let west : P2 := (-1, 0)
      let passes := if ccw then sweeps (sub q.a c) (sub q.b c) west
        else sweeps (sub q.b c) (sub q.a c) west
      if reaches && passes then
        some s!"the arc about ({c.1}, {c.2}) passes where x is below zero"
      else none

/-- The closed profile of a solved sketch: its segments and arcs followed from the first edge
around one loop, refused when the loop crosses or touches itself or runs back along itself. Before
any of that is computed, the coordinates of the edges' ends and centres are counted against the
budget the sketch was solved within: written with more independent square roots than an exact
check may read (`Sketch.Budget.checked`), the profile is refused as too large, since the pairwise
meeting of its edges, and leancad's solids after it, work with numbers that combine all of them. -/
def Solution.outline (sol : Solution) : Except Refusal Outline := do
  let edges := sol.edges
  let inputs := edges.flatMap fun e =>
    [e.start.1, e.start.2, e.stop.1, e.stop.2] ++ (e.arc?.map fun (c, _) => [c.1, c.2]).getD []
  unless inputs.all sol.budget.admits do
    throw { kind := .tooLarge, message := "profile: a coordinate exceeds the budget" }
  let n := rootCount inputs
  if n > sol.budget.checked then
    throw { kind := .tooLarge, message := s!"profile: its corners and centres are written with \
      {n} independent square roots, past the budget of {sol.budget.checked}: too large to check \
      exactly that it is one simple loop, or to build its solid" }
  match edges with
  | [] => throw (Outline.refuse "no segment or arc")
  | first :: rest =>
    let legs ← Outline.follow sol.sketch first.start (rest.length + 2) first.stop rest
      [first.leg true]
    let straight := legs.all fun | .to _ => true | _ => false
    let polygon? := if straight then some (first.start :: (legs.dropLast.map Leg.stop)) else none
    let o : Outline := { start := first.start, legs, polygon? }
    if let some why := o.crossing then throw (Outline.refuse s!"the loop is not simple: {why}")
    return o

/-- The profile extruded from `z = lo` to `z = hi`, with `lo < hi`: `LeanKernel.Solid.extrude` for
a polygon, `LeanKernel.Solid.extrudePath` for a loop with arcs. Both heights together
must fit the comparison budget of the solution. -/
def Solution.extrude (sol : Solution) (lo hi : Surd) : Except Refusal Solid := do
  unless sol.budget.admits lo && sol.budget.admits hi &&
      rootCount [lo, hi] ≤ sol.budget.checked do
    throw { kind := .tooLarge, message := "profile: extrusion heights exceed the budget" }
  unless fits lo && fits hi && (hi - lo).sign > 0 do
    throw (Outline.refuse "invalid heights or extrusion not upwards")
  let o ← sol.outline
  return match o.polygon? with
    | some pts => Solid.extrude pts lo hi
    | none => Solid.extrudePath o.start o.legs lo hi

/-- The profile, read as points `(ρ, z)`, revolved a full turn about the `z` axis:
`LeanKernel.Solid.revolve` for a polygon, `LeanKernel.Solid.revolvePath` for a loop with arcs.
leancad reads only profiles with `ρ ≥ 0`, so a profile that reaches `x < 0` is refused
(`Outline.leftOfAxis`); one with an edge on the axis is not. -/
def Solution.revolve (sol : Solution) : Except Refusal Solid := do
  let o ← sol.outline
  if let some why := o.leftOfAxis then
    throw (Outline.refuse s!"a revolved profile must lie where x ≥ 0: {why}")
  match o.polygon? with
  | some pts => return Solid.revolve pts
  | none =>
    match Solid.revolvePath o.start o.legs with
    | .ok s => return s
    | .error why => throw { kind := .malformed, message := s!"profile: leancad refuses it: {why}" }

end Sketch
