/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanKernel.Outlined
import Sketch.Solve

/-!
# The outlines of a solved sketch

The edges of a profile are the segments, the arcs and the whole circles of a sketch, but for those
that it marks as construction; a line is always construction. The edges of a solved sketch are
followed end to end into chains (`Sketch.Solution.chains`), each of which is closed, an outline, or
open. A whole circle is an outline by itself. Each chain runs in the direction in which the first of
its edges, by the order of the sketch, is drawn, so its direction does not change with a dimension.

The ends are compared as exact numbers, so two edges join where their ends are at one place, whether
they share a point of the sketch or two coincident ones. Three or more edges at one place are
refused. So is a chain that crosses or touches itself or runs back along itself, and two chains that
meet (`Sketch.Chain.meeting`): the edges are met pairwise in exact numbers. So a closed chain that
passes is a simple closed curve, which bounds a region of positive area, and two such curves lie
one inside the other or apart.

Outlines can lie in one another (`Sketch.regions`): an outline in no other one, or in an even number
of others, bounds a region, and the outlines directly in it are its holes. Several regions are
allowed. The solid over them has the name of the outline in the name of each face, `plate.b1.top`,
and an outline is called by its first edge (`Sketch.Chain.tag`): another outline never takes that
name over when outlines move, change their order or go. The solid over one region has no such name
in it, `plate.top`. The walls of a hole have the word `hole` in their names, after the name of the
outline that it is in: `plate.b1.hole.k1.k2`, and `plate.hole.k2` over one region.

A profile whose coordinates are written with more independent square roots than the solver's budget
allows an exact check to read is refused as too large before any of this is computed; leancad's
operations themselves are not bounded by the budget.

## Main definitions

* `Sketch.Chain`: an outline or an open chain, with the entities it is made of.
* `Sketch.Solution.chains`: the chains of a solved sketch, simple and apart.
* `Sketch.regions`: closed chains as regions with holes.
* `Sketch.Solution.outline`: the profile of a sketch with one outline and no more.
* `Sketch.Chain.passesLeft`: whether a chain reaches past the `y` axis.
* `Sketch.Chain.tag`: the name of an outline in the names of the faces over it.
* `Sketch.Solution.extrude`: the solid over the regions.
-/

namespace Sketch

open LeanKernel
open LeanKernel.Solid (P2 Leg)
open Exact

/-- An edge of a profile as numbers: where it starts and stops, and the leg that goes from its
start to its stop. A whole circle starts and stops at its point with the largest `x`. -/
structure Edge where
  /-- The entity. -/
  entity : Nat
  /-- Its start. -/
  start : P2
  /-- Its stop. -/
  stop : P2
  /-- The arc's centre and direction, for an arc or a circle. -/
  arc? : Option (P2 × Bool)

/-- The leg that goes along an edge, forwards or backwards. -/
def Edge.leg (e : Edge) (forwards : Bool) : Leg :=
  let stop := if forwards then e.stop else e.start
  match e.arc? with
  | some (c, ccw) => .arc c (if forwards then ccw else !ccw) stop
  | none => .to stop

/-- Whether an edge is a whole circle. -/
def Edge.whole (e : Edge) : Bool := same e.start e.stop

/-- The edges of a solved sketch, in the order of its entities. -/
def Solution.edges (sol : Solution) : List Edge :=
  let v := sol.values
  sol.sketch.entities.zipIdx.filterMap fun (e, i) =>
    if sol.sketch.construction.contains i then none else
    match e with
    | .segment _ a b => return { entity := i, start := ← v.point? a, stop := ← v.point? b,
                                 arc? := none }
    | .arc _ c a b ccw => return { entity := i, start := ← v.point? a, stop := ← v.point? b,
                                   arc? := some (← v.point? c, ccw) }
    | .circle _ c => do
      let (x, y) ← v.point? c
      let at_ := (x + (← v.radius? i), y)
      return { entity := i, start := at_, stop := at_, arc? := some ((x, y), true) }
    | _ => none

/-- A chain of edges as leancad reads it: a start point and the legs from it. -/
structure Chain where
  /-- The start point. -/
  start : P2
  /-- The legs, each from the end of the one before. -/
  legs : List Leg
  /-- Whether the last leg ends at the start, so that the chain is an outline. -/
  closed : Bool
  /-- The entity of each leg. -/
  entities : List Nat
  /-- For each leg, whether it goes along its entity from the entity's start to its stop. -/
  forwards : List Bool
deriving Inhabited

/-- A refusal of a profile. -/
def Chain.refuse (msg : String) : Refusal :=
  { kind := .malformed, message := s!"sketch profile: {msg}" }

/-- The edges `is` in words, at most six of them. -/
def namesOf (s : Sketch) (is : List Nat) : String :=
  let shown := ", ".intercalate ((is.take 6).map s.nameOf)
  if is.length ≤ 6 then shown else s!"{shown} and {is.length - 6} more"

/-- The edges that go on from `at_`, one after the other, each with whether it is gone along
forwards, and the edges left over. It stops where no edge goes on or at `home`, at most `fuel` edges
on. -/
def walk (home : P2) : Nat → P2 → List Edge → List (Edge × Bool) → List (Edge × Bool) × List Edge
  | 0, _, rest, acc => (acc.reverse, rest)
  | fuel + 1, at_, rest, acc =>
    if same at_ home then (acc.reverse, rest) else
    match rest.find? fun e => !e.whole && (same e.start at_ || same e.stop at_) with
    | none => (acc.reverse, rest)
    | some e =>
      let fwd := same e.start at_
      walk home fuel (if fwd then e.stop else e.start) (rest.filter (·.entity != e.entity))
        ((e, fwd) :: acc)

/-- The chains of the edges, `fuel` of them at most. Each has at most two edges at one place. -/
def chainsOf : Nat → List Edge → List Chain
  | 0, _ | _, [] => []
  | fuel + 1, first :: rest =>
    if first.whole then
      { start := first.start, legs := [first.leg true], closed := true,
        entities := [first.entity], forwards := [true] } :: chainsOf fuel rest
    else
      let (on, rest) := walk first.start (rest.length + 1) first.stop rest [(first, true)]
      let last := (on.getLast?.map fun (e, fwd) => if fwd then e.stop else e.start).getD first.stop
      let closed := same last first.start
      let (back, rest) := if closed then ([], rest) else
        walk last (rest.length + 1) first.start rest []
      let start := (back.getLast?.map fun (e, fwd) => if fwd then e.stop else e.start).getD
        first.start
      let all := back.reverse.map (fun (e, fwd) => (e, !fwd)) ++ on
      { start, legs := all.map fun (e, fwd) => e.leg fwd, closed,
        entities := all.map (·.1.entity), forwards := all.map (·.2) } :: chainsOf fuel rest

/-- A place where three or more edges meet, as the edges there. -/
def crowded (edges : List Edge) : Option (List Nat) :=
  let open_ := edges.filter (!·.whole)
  open_.findSome? fun e => [e.start, e.stop].findSome? fun p =>
    let here := open_.filter fun f => same f.start p || same f.stop p
    if here.length > 2 then some (here.map (·.entity)) else none

/-- A piece of a chain: from `a` to `b`, straight, or along the circle about a centre,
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

/-- Whether the point `x`, which lies on the line or the circle of a piece, lies on the piece. A
piece of a circle that stops where it starts is all of it. -/
def Piece.has (q : Piece) (x : P2) : Bool :=
  match q.arc? with
  | none => (dot (sub x q.a) (sub q.b q.a)).sign ≥ 0 && (dot (sub x q.b) (sub q.a q.b)).sign ≥ 0
  | some (c, ccw) =>
    if same q.a q.b then true
    else if ccw then sweeps (sub q.a c) (sub q.b c) (sub x c)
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

/-- The pieces of a chain: from its start along each of its legs. The sketcher's chains have
straight legs and arcs only; a conic leg, which it never makes, is taken as its chord. -/
def Chain.pieces (o : Chain) : List Piece :=
  (o.legs.foldl (fun (at_, acc) leg =>
    match leg with
    | .to b | .bend _ _ b => (b, acc ++ [⟨at_, b, none⟩])
    | .arc c ccw b => (b, acc ++ [⟨at_, b, some (c, ccw)⟩])) (o.start, ([] : List Piece))).2

/-- Where a chain crosses or touches itself, or runs back along itself, when it does: two of its
pieces that meet anywhere but at the corner they share when they follow each other. Every pair of
pieces is met, so the work grows with the square of their number. -/
def Chain.crossing (o : Chain) : Option String :=
  let ps := o.pieces.toArray
  let n := ps.size
  (List.range n).findSome? fun i =>
    (List.range n).findSome? fun j =>
      if j ≤ i then none else
      let (p, q) := (ps.getD i default, ps.getD j default)
      -- the corners the two pieces share as neighbours in the chain
      let shared := (if j == i + 1 then [p.b] else []) ++
        (if o.closed && i == 0 && j + 1 == n then [p.a] else [])
      let (xs, along) := p.meets q
      if along then some "two of its edges run along each other"
      else (xs.find? fun x => !shared.any (same x)).map fun x =>
        s!"two of its edges meet at ({x.1}, {x.2}), which is not a corner between them"

/-- Two chains that meet, when two of them do: a piece of the one in the sketch `s` meets a piece of
the other. -/
def Chain.meeting (s : Sketch) : List Chain → Option String
  | [] => none
  | o :: rest =>
    let found := (o.pieces.zip o.entities).findSome? fun (p, i) =>
      rest.findSome? fun o' => (o'.pieces.zip o'.entities).findSome? fun (q, j) =>
        let (xs, along) := p.meets q
        if along then some s!"{s.nameOf i} and {s.nameOf j} run along each other" else
        xs.head?.map fun x => s!"{s.nameOf i} and {s.nameOf j} meet at ({x.1}, {x.2})"
    found.orElse fun _ => meeting s rest

/-- Whether a chain does not lie where `x ≥ 0`: it has a corner with `x < 0`, or a
piece of a circle that passes the circle's leftmost point while that point has `x < 0`. Where the
circle reaches `x < 0` and both ends of the piece do not, the piece reaches it exactly when it
passes the leftmost point. -/
def Chain.passesLeft (o : Chain) : Bool :=
  o.pieces.any fun q => q.a.1.sign < 0 || q.b.1.sign < 0 ||
    match q.arc? with
    | none => false
    | some (c, _) =>
      -- the circle reaches `x < 0` when `c.x < r`, that is `c.x < 0` or `c.x² < r²`
      (c.1.sign < 0 || (c.1 * c.1 - norm2 (sub q.a c)).sign < 0) && q.has (c.1 - 1, c.2)

/-- How often the ray from the point `p` along the `x` axis crosses a piece, when `p` is not on it.
The piece is cut into parts that rise or fall all along, at the highest and the lowest point of its
circle. A part crosses the height of `p` when one of its ends is above and the other is not, and it
does so to the right of `p` when `p` is to the left of the line, or, for a part of the right half of
a circle, when `p` is left of the centre or in the circle, and for one of the left half when `p` is
left of the centre and outside. No root is taken. -/
def Piece.crossings (q : Piece) (p : P2) : Nat :=
  let above := fun (x : P2) => decide ((x.2 - p.2).sign > 0)
  match q.arc? with
  | none =>
    if above q.a == above q.b then 0 else
    let turn := (cross (sub q.b q.a) (sub p q.a)).sign
    if (if above q.b then turn > 0 else turn < 0) then 1 else 0
  | some (c, ccw) =>
    let (a, b) := if ccw then (q.a, q.b) else (q.b, q.a)
    let r2 := norm2 (sub q.a c)
    let inside := decide ((norm2 (sub p c) - r2).sign < 0)
    if same a b then (if inside then 1 else 0) else
    -- the height of `p` over the centre, against the radius
    let h := p.2 - c.2
    let far := decide ((h * h - r2).sign ≥ 0)
    let topAbove := decide (h.sign < 0) || !far
    let lowAbove := decide (h.sign < 0 ∧ (h * h - r2).sign > 0)
    let alike := fun (u d : P2) => (cross u d).isZero && (dot u d).sign > 0
    let passes := fun (d : P2) => sweeps (sub a c) (sub b c) d && !alike (sub a c) d &&
      !alike (sub b c) d
    let (north, south) := (passes (0, 1), passes (0, -1))
    let side := (a.1 - c.1).sign
    let right := decide (side > 0 ∨ side = 0 ∧ (a.2 - c.2).sign < 0)
    let left := decide ((p.1 - c.1).sign < 0)
    -- each part with whether it is on the right half, and whether its ends are above `p`
    let top := if north then [topAbove] else []
    let low := if south then [lowAbove] else []
    let stops := (if right then top ++ low else low ++ top) ++ [above b]
    (stops.foldl (fun (from_, onRight, n) to =>
      let hit := from_ != to && (if onRight then left || inside else left && !inside)
      (to, !onRight, if hit then n + 1 else n)) (above a, right, 0)).2.2

/-- Whether the closed chain `o` has the point `p` inside, when `p` is not on it. -/
def Chain.encloses (o : Chain) (p : P2) : Bool :=
  (o.pieces.foldl (fun n q => n + q.crossings p) 0) % 2 == 1

/-- A region between outlines: inside one, outside the others, which lie in it. -/
structure Region where
  /-- The outline around it. -/
  outer : Chain
  /-- The outlines of its holes. -/
  holes : List Chain

/-- The regions of closed chains that do not meet, in the order of the chains: one inside each chain
that lies in an even number of others, with the chains directly in it as its holes. -/
def regions (l : List Chain) : List Region :=
  let l := l.zipIdx
  let around := fun (o : Chain) (i : Nat) =>
    l.filterMap fun (o', j) => if i != j && o'.encloses o.start then some j else none
  let l := l.map fun (o, i) => (o, i, around o i)
  l.filterMap fun (o, i, a) =>
    if a.length % 2 == 1 then none else
    some { outer := o, holes := l.filterMap fun (o', _, a') =>
      if a'.length == a.length + 1 && a'.contains i then some o' else none }

/-- The chains of a solved sketch: its edges followed end to end, refused when three of them meet at
one place, when a chain crosses or touches itself or runs back along itself, or when two chains
meet. Before any of that is computed, the coordinates of the edges' ends and centres are counted
against the budget the sketch was solved within: written with more independent square roots than an
exact check may read (`Sketch.Budget.checked`), the profile is refused as too large, since the
pairwise meeting of its edges, and leancad's solids after it, work with numbers that combine all of
them. -/
def Solution.chains (sol : Solution) : Except Refusal (List Chain) := do
  let edges := sol.edges
  let inputs := edges.flatMap fun e =>
    [e.start.1, e.start.2, e.stop.1, e.stop.2] ++ (e.arc?.map fun (c, _) => [c.1, c.2]).getD []
  unless inputs.all sol.budget.admits do
    throw { kind := .tooLarge, message := "profile: a coordinate exceeds the budget" }
  let n := rootCount inputs
  if n > sol.budget.checked then
    throw { kind := .tooLarge, message := s!"profile: its corners and centres are written with \
      {n} independent square roots, past the budget of {sol.budget.checked}: too large to check \
      exactly that it is simple, or to build its solid" }
  if edges.isEmpty then
    throw (Chain.refuse "no segment, arc or circle that is not construction")
  if let some is := crowded edges then
    throw (Chain.refuse s!"three or more edges meet at one point: {namesOf sol.sketch is}")
  let l := chainsOf edges.length edges
  for o in l do
    if let some why := o.crossing then
      throw (Chain.refuse s!"{namesOf sol.sketch o.entities}: \
        {if o.closed then "the loop" else "the chain"} is not simple: {why}")
  if let some why := Chain.meeting sol.sketch l then
    throw (Chain.refuse s!"two outlines that are not apart: {why}")
  return l

/-- The outlines of a solved sketch: its chains, refused when one is open. -/
def Solution.outlines (sol : Solution) : Except Refusal (List Chain) := do
  let l ← sol.chains
  if let some o := l.find? (!·.closed) then
    let stop := (o.legs.getLast?.map Leg.stop).getD o.start
    throw (Chain.refuse s!"an open end: {namesOf sol.sketch o.entities} \
      {if o.entities.length == 1 then "runs" else "run"} from ({o.start.1}, {o.start.2}) to \
      ({stop.1}, {stop.2}) and do not close; close the outline, or mark what is not part of it as \
      construction")
  return l

/-- The one closed outline of a solved sketch, refused when there is another one. -/
def Solution.outline (sol : Solution) : Except Refusal Chain := do
  match ← sol.outlines with
  | [o] => return o
  | l => throw (Chain.refuse s!"{l.length} outlines where one is needed: \
      {"; ".intercalate (l.map fun o => namesOf sol.sketch o.entities)}")

/-- The name of the face over each leg of a chain: that of its entity in the sketch, with a dot in
it written `_`, since a dot parts the name of a feature from that of its face. -/
def Chain.names (s : Sketch) (o : Chain) : List String :=
  o.entities.map fun i =>
    let name := ((s.entity? i).map Entity.name).getD ""
    if name.isEmpty then s!"edge{i}" else name.map fun c => if c == '.' then '_' else c

/-- The corners of a chain of straight legs, in order. -/
def Chain.polygon? (o : Chain) : Option (List P2) :=
  if o.closed && o.legs.all fun | .to _ => true | _ => false then
    some (o.start :: o.legs.dropLast.map Leg.stop)
  else none

/-- The name of the outline `o` in the names of its faces, where the outlines `all` make several
regions: that of its first edge, in the order in which the sketch has them. So it comes from the
sketch and neither from the place of the outline nor from the number of the others. A name of digits
alone gets `line` before it, since a number there is that of a copy, and so does `hole`, the word
for the holes (`solidOf`). When the first edge has no name or another outline has an edge of that
name, the name ends in the mark by which leancad picks no face (`LeanKernel.Solid.shared`). -/
def Chain.tag (s : Sketch) (all : List Chain) (o : Chain) : String :=
  let told := fun (o : Chain) =>
    (o.names s).map fun n => if n == "hole" || n.all Char.isDigit then "line" ++ n else n
  let name := (told o).headD ""
  let nameless := o.entities.head?.all fun i => ((s.entity? i).map Entity.name).getD "" |>.isEmpty
  if nameless || all.any fun o' => o'.entities != o.entities && (told o').contains name then
    name ++ Solid.shared
  else name

/-- What `make` gives for the outline of each region, less what it gives for the holes, and of that
the part `part`. The faces of a hole have the word `hole` before their names, `hole.b2`. When there
are several regions, the faces of each have the name of its outline (`Chain.tag`) before that,
`a1.top`, and those of a hole its own too: `a1.hole.b1.b2`. So an edge over an outline is never
taken for one of the hole that the outline has become, nor an edge of a hole for one of the same
hole in another outline. -/
def solidOf (s : Sketch) (l : List Region) (make : Chain → Res Solid)
    (part : Solid → Solid := id) : Res Solid := do
  if let [r] := l then
    let outer ← make r.outer
    return part (Solid.cuts outer (← r.holes.mapM fun o => return (← make o).tagged "hole"))
  let all := l.flatMap fun r => r.outer :: r.holes
  return Solid.unions (← l.mapM fun r => do
    let outer ← make r.outer
    let holes ← r.holes.mapM fun o => return ((← make o).tagged (o.tag s all)).tagged "hole"
    return (Solid.cuts (part outer) holes).tagged (r.outer.tag s all))

/-- The regions of a solved sketch as a solid between the heights `lo` and `hi`, given in either
order: over each outline `LeanKernel.Solid.extruded` for a polygon and
`LeanKernel.Solid.extrudedPath` for a loop with arcs, less the same over its holes. The wall over
each edge has the name of the edge, and the ends are `top` and `bottom`. Both heights together must
fit the comparison budget of the solution. -/
def Solution.extrude (sol : Solution) (lo hi : Surd) : Except Refusal Solid := do
  unless sol.budget.admits lo && sol.budget.admits hi &&
      rootCount [lo, hi] ≤ sol.budget.checked do
    throw { kind := .tooLarge, message := "profile: extrusion heights exceed the budget" }
  unless fits lo && fits hi do throw (Chain.refuse "a height that is not in the checked form")
  if (hi - lo).isZero then
    throw (Chain.refuse s!"an extrusion of no height: from {lo} to {hi}")
  let (lo, hi) := if (hi - lo).sign < 0 then (hi, lo) else (lo, hi)
  let made := solidOf sol.sketch (regions (← sol.outlines)) fun o =>
    let names := o.names sol.sketch
    .ok <| match o.polygon? with
      | some pts => Solid.extruded pts lo hi names
      | none => Solid.extrudedPath o.start o.legs lo hi names
  made.mapError fun why => { kind := .malformed, message := s!"profile: leancad refuses it: {why}" }

end Sketch
