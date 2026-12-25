/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanKernel.Cutting
import LeanKernel.Holes
import LeanKernel.Planes
import Sketch.Place
import Sketch.Profile

/-!
# A sketch as the input of a feature

A sketch lies in a plane of space, given by a frame (`LeanKernel.FaceFrame`): the point `(x, y)` of
the sketch is at `o + x i + y j`. This module makes solids and cutting surfaces of it, for the steps
of a part:

```
def oring : Res Solid := feature do plan.revolve (.line "axis") (plane := .xz)
def slab : Res Solid := feature do plan.extrude 0 5 (plane := .offset .xy 3)
def turned : Res Bodies := feature do (← cube).split (← cut.revolveCutter .y (plane := .xz))
```

Each lies in the plane of its sketch, unless it is given another one.

* `Sketch.extrude` carries the regions of the sketch along the normal of the plane, between two
  heights on any side of it.
* `Sketch.revolve` turns them about a line of the sketch, all the way round or by an angle.
* `Sketch.extrudeThrough` carries them through a whole part, both ways, to cut it.
* `Sketch.extrudeCutter` and `Sketch.revolveCutter` make of its outlines, or of one open chain, what
  bodies are split by (`LeanKernel.Cutter`). `Sketch.Plane.cutter` does so with a plane.
* `LeanKernel.Solid.drilledBy` and `LeanKernel.Bodies.drilledBy` drill holes at the points of a
  sketch.

A sketch with freedom left is taken with the places as they are written (`Sketch.settle`), and the
solid has a remark that says so (`LeanKernel.Note.remarks`).

Everything is exact. A revolution needs the length of the direction of its axis; where that cannot
be written within the budget of the sketch's numbers, it is refused. So is a profile that reaches to
both sides of the axis. An angle that has no exact cosine and sine is rounded, and the solid is
marked so (`LeanKernel.Solid.withMark`).

## Main definitions

* `Sketch.Axis`: the line that a sketch is revolved about.
* `Sketch.Sweep`: how far it is turned. An angle is written in degrees, as a number.
* `Sketch.extrude`, `Sketch.extrudeThrough`, `Sketch.revolve`: the solids.
* `Sketch.extrudeCutter`, `Sketch.revolveCutter`, `Sketch.Plane.cutter`: the surfaces that split
  bodies.
* `Sketch.revolveCutters`: the same surface from all six sides.
* `LeanKernel.Solid.drilledBy`, `LeanKernel.Bodies.drilledBy`: holes.
-/

namespace Sketch

open LeanKernel
open LeanKernel.Solid (P2 Leg)
open Exact

/-- The line of a sketch that it is revolved about. It has a direction, which says which way a
positive angle turns: right-handed about it. -/
inductive Axis where
  /-- The `x` axis of the sketch. -/
  | x
  /-- The `y` axis of the sketch. -/
  | y
  /-- The segment or line of the sketch with this name, from its first point to its second. -/
  | line (name : String)
deriving Repr, Inhabited, DecidableEq

/-- How far a sketch is turned about an axis. It is written as a number of degrees, such as `60`,
`-90`, `22.5` or `(45 / 2 : Rat)`. A full, half and quarter turn written as a numeral take no
function that can round an angle, so `#cad` has no reason to call what they make approximate. -/
inductive Sweep where
  /-- All the way round. -/
  | full
  /-- By an angle below a full turn, or by the same angle the other way where `back` is true. -/
  | part (a : Angle) (back : Bool)
  /-- A number of degrees that is no turn: 0, or more than 360 either way. -/
  | none (degrees : Rat)

namespace Sweep

/-- The turn by `d` degrees: right-handed about the axis, or the other way where `d` is below zero.
-/
def degrees (d : Rat) : Sweep :=
  if d == 0 || d > 360 || d < -360 then .none d
  else if d == 360 || d == -360 then .full
  else .part (Angle.ofDegrees (if d < 0 then -d else d)) (d < 0)

instance (n : Nat) : OfNat Sweep n := ⟨degrees n⟩

instance : OfNat Sweep 90 := ⟨.part { cos := 0, sin := 1 } false⟩

instance : OfNat Sweep 180 := ⟨.part { cos := -1, sin := 0 } false⟩

instance : OfNat Sweep 270 := ⟨.part { cos := 0, sin := -1 } false⟩

instance : OfNat Sweep 360 := ⟨.full⟩

instance : OfScientific Sweep := ⟨fun m s e => degrees (OfScientific.ofScientific m s e)⟩

instance : Coe Rat Sweep := ⟨degrees⟩

instance : Neg Sweep where
  neg
    | .full => .full
    | .part a back => .part a !back
    | .none d => .none (-d)

end Sweep

/-- A refusal of the sketcher as one of leancad. -/
def Refusal.toKernel (r : Refusal) : LeanKernel.Refusal where
  kind := match r.kind with
    | .notConstructible | .tooLarge => .unsupported
    | .notExact => .noRoot
    | .fault => .contradicted
    | .malformed | .underDetermined | .overDetermined | .inconsistent | .ambiguous => .invalid
  why := r.message

/-- What the sketcher gives, as a result of leancad. -/
def toRes {α : Type} (r : Except Refusal α) : Res α := r.mapError (·.toKernel)

/-- The solution that a feature takes of a sketch, with what its reader should know: that the sketch
has freedom left and its places are taken. A place that only picks a side is no such freedom. -/
def drawn (s : Sketch) : Res (Solution × List String) :=
  let s := s.sided
  match s.solve with
  | .ok sol => .ok (sol, [])
  | .error r => match r.kind with
    | .underDetermined => do
      let sol ← toRes s.settle
      let left := if r.freedom ≤ 0 then "has freedom left" else
        s!"has {r.freedom} {if r.freedom == 1 then "degree" else "degrees"} of freedom left"
      return (sol, [s!"A sketch of this part {left}: its places as drawn are taken."])
    | _ => .error r.toKernel

/-- An axis as a point of it and its direction, not of length one. -/
def Solution.axis (sol : Solution) : Axis → Except Refusal (P2 × P2)
  | .x => .ok ((0, 0), (1, 0))
  | .y => .ok ((0, 0), (0, 1))
  | .line name => do
    let s := sol.sketch
    let ends := s.entities.filterMap fun e => if e.name == name then e.ends? else none
    match ends with
    | [(a, b)] =>
      let some p := sol.values.point? a | throw (Chain.refuse s!"{name} has no place")
      let some q := sol.values.point? b | throw (Chain.refuse s!"{name} has no place")
      return (p, sub q p)
    | [] =>
      let there := (s.entities.filter (·.ends?.isSome)).map Entity.name
      throw (Chain.refuse s!"no segment or line of the sketch has the name {name} \
        {if there.isEmpty then "(it has none)" else s!"(they are {", ".intercalate there})"}")
    | _ => throw (Chain.refuse s!"{ends.length} segments or lines have the name {name}")

/-- A chain with each of its points moved by `f`, which keeps left and right. -/
def Chain.mapped (o : Chain) (f : P2 → P2) : Chain :=
  { o with
    start := f o.start
    legs := o.legs.map fun
      | .to p => .to (f p)
      | .arc c ccw p => .arc (f c) ccw (f p)
      | .bend p w q => .bend (f p) w (f q) }

/-- Chains beside an axis, for a revolution about it: their points as `(ρ, z)`, the distance from
the axis and the place along it. -/
structure Beside where
  /-- The chains, with `ρ ≥ 0`. -/
  chains : List Chain
  /-- The frame of the axis: `(ρ, z)` is at `o + ρ i + z k`. -/
  frame : FaceFrame
  /-- Whether the axis of the frame runs against the axis that was given. -/
  turned : Bool

/-- The chains `l` of a solved sketch in the plane `plane` beside the axis `axis`. They have to lie
on one side of it. The frame has the chains to the right of its axis, so it runs against the axis
given where they are to the left of that. -/
def Solution.beside (sol : Solution) (l : List Chain) (axis : Axis) (plane : FaceFrame) :
    Except Refusal Beside := do
  let (p, d) ← sol.axis axis
  let unwritten : Refusal := {
    kind := .notExact
    message := s!"sketch profile: the direction of the axis is ({d.1}, {d.2}), whose length is not \
      written exactly within the budget of {sol.budget.terms} terms, roots {sol.budget.depth} deep \
      and {sol.budget.checked} independent roots; turn about a line whose length is a simpler \
      number" }
  let small := fun (l : List Surd) =>
    l.all sol.budget.admits && rootCount l ≤ sol.budget.checked
  let d2 := norm2 d
  unless small [d2] do throw unwritten
  let some len := sqrt? d2 | throw unwritten
  unless small [len] && !len.isZero do throw unwritten
  let u := scale (1 / len) d
  let numbers := fun (o : Chain) => o.pieces.flatMap fun q =>
    [q.a.1, q.a.2] ++ (q.arc?.map fun (c, _) => [c.1, c.2]).getD []
  unless small ([p.1, p.2, u.1, u.2] ++ l.flatMap numbers) do
    throw { kind := .tooLarge, message := "sketch profile: the places of the outline and of the \
      axis are written with too many independent square roots together to be turned exactly" }
  let along := fun (o : Chain) => o.mapped fun x =>
    let w := sub x p
    (cross w u, dot w u)
  let l := l.map along
  -- a point off the axis says on which side the first chain is
  let off := l.flatMap fun o =>
    let starts := o.start :: o.legs.map Leg.stop
    starts ++ (starts.zip o.legs).map fun (a, leg) => Leg.inside a leg
  let turned := match off.find? fun x => !x.1.isZero with
    | some x => x.1.sign < 0
    | none => false
  let l := if turned then l.map (·.mapped fun x => (-x.1, -x.2)) else l
  if let some o := l.find? (·.passesLeft) then
    throw (Chain.refuse s!"the profile is on both sides of the axis it is turned about, at \
      {namesOf sol.sketch o.entities}; it has to lie on one side, and may touch the axis")
  let u := if turned then scale (-1) u else u
  return { chains := l, frame := plane.axis p u, turned }

/-- How exact a thing made of `s` in the plane `site` can be: no more than the numbers that the
sketch and its plane take from a part. -/
def markOn (s : Sketch) (site : Site) : Exactness := s.exactness.min site.exactness

/-- What `c` makes, marked as no more exact than `m`. -/
def _root_.LeanKernel.Cutter.withMark (c : Cutter) (m : Exactness) : Cutter :=
  { c with solidFor := fun b => return (← c.solidFor b).withMark m }

/-- The regions of a sketch in the plane `plane`, carried along its normal from the height `lo` to
the height `hi`. The heights are given in either order, and one below zero is on the other side of
the plane. The face over each edge of the sketch has the name of the edge. The end that the normal
points out of is the `top`, and the other is the `bottom`. -/
def extrude (s : Sketch) (lo hi : Surd) (plane : Plane := s.plane) : Res Solid :=
    Res.during "extrude" do
  let (sol, remarks) ← s.drawn
  let site ← plane.found
  let made := (← toRes (sol.extrude lo hi)).withRemarks remarks
  let made ← if site.frame == .xy then pure made else made.onFrame site.frame
  return made.withMark (s.markOn site)

/-- The regions of a sketch in the plane `plane`, turned about the axis `axis` of the sketch by
`degrees`, from the plane on: right-handed about the axis, or the other way where `degrees` is below
zero. Without an angle it is a full turn. The face over each edge of the sketch has the name of the
edge. For less than a full turn the flat face in the plane of the sketch is the `start`, and the
other one the `end`. -/
def revolve (s : Sketch) (axis : Axis) (degrees : Sweep := .full) (plane : Plane := s.plane) :
    Res Solid := Res.during "revolve" do
  if let .none d := degrees then
    refuse .invalid s!"a sketch turned by {d}°: the angle has to be above 0° and at most \
      360°, or the same below 0° to turn the other way"
  let (sol, remarks) ← s.drawn
  let site ← plane.found
  let b ← toRes (do sol.beside (← sol.outlines) axis site.frame)
  let l := regions b.chains
  let make := fun (o : Chain) => match o.polygon? with
    | some pts => .ok (Solid.revolved pts (o.names s))
    | none => Solid.revolvedPath o.start o.legs (o.names s)
  let marked := fun (v : Solid) => (v.withRemarks remarks).withMark (s.markOn site)
  let .part a back := degrees | return ← (marked (← solidOf s l make)).onFrame b.frame
  -- the turn about the axis of the frame goes from the plane of the sketch on, or back to it
  let back := back != b.turned
  let part ← solidOf s l make fun v => ((marked v).sectorBy a).withSides
    [(.plane (vec 0 (-1) 0) 0, [if back then "end" else "start"]),
      (.plane (vec (-a.sin) a.cos 0) 0, [if back then "start" else "end"])]
  if !back then return ← part.onFrame b.frame
  let f := b.frame
  part.onFrame { f with i := f.i.smul a.cos - f.j.smul a.sin, j := f.i.smul a.sin + f.j.smul a.cos }

/-- The chain gone along from its end to its start: what was on its left is on its right. -/
def Chain.reversed (o : Chain) : Chain :=
  let (start, legs) := Leg.reversed o.start o.legs
  { o with start, legs, entities := o.entities.reverse, forwards := o.forwards.reverse.map (!·) }

/-- What bodies are split by for the chains `l` of a solved sketch: the regions of its outlines, or
its one open chain. `make` gives it for one chain. An open chain with more beside it is refused.
With `swap` the inside of an open chain is on its other side; closed outlines are refused then,
since their inside is what they enclose. -/
def Solution.cutter (sol : Solution) (l : List Chain) (remarks : List String) (swap : Bool)
    (make : Chain → Cutter) : Except Refusal Cutter := do
  if swap && l.any (·.closed) then
    throw (Chain.refuse "the two sides of a closed outline cannot be swapped: its inside is what \
      it encloses")
  match if swap then l.map (·.reversed) else l with
  | [o] => return { make o with
      solidFor := fun b => do return (← (make o).solidFor b).withRemarks remarks }
  | l =>
    if let some o := l.find? (!·.closed) then
      throw (Chain.refuse s!"{namesOf sol.sketch o.entities} do not close, and there is more in \
        the sketch: a cutting surface is one open chain, or outlines that are all closed; mark \
        what is not part of it as construction")
    let l := regions l
    return { solidFor := fun b => do
      return (← solidOf sol.sketch l fun o => (make o).solidFor b).withRemarks remarks }

/-- What a sketch in the plane `plane` cuts when it is carried straight through all the bodies, both
ways along the normal. The inside of closed outlines is what they enclose. The inside of an open
chain is to the left of it, as its first edge is drawn, or to the right with `swap`, and the chain
is carried on straight at its ends (`LeanKernel.Cutter.extruded`). -/
def extrudeCutter (s : Sketch) (plane : Plane := s.plane) (swap : Bool := false) : Res Cutter :=
    Res.during "extrude" do
  let (sol, remarks) ← s.drawn
  let site ← plane.found
  let f := site.frame
  f.check
  let l ← toRes sol.chains
  let c ← toRes <| sol.cutter l remarks swap fun o =>
    .extruded o.start o.legs f.o f.i f.j (o.names s)
  return c.withMark (s.markOn site)

/-- What a sketch in the plane `plane` cuts when it is turned all the way round about the axis
`axis` of the sketch. The inside of closed outlines is what they enclose. The inside of an open
chain is to the left of it, as its first edge is drawn, or to the right with `swap`, and the chain
is carried on straight at its ends, up to the axis on that side (`LeanKernel.Cutter.revolved`). -/
def revolveCutter (s : Sketch) (axis : Axis) (plane : Plane := s.plane) (swap : Bool := false) :
    Res Cutter :=
    Res.during "revolve" do
  let (sol, remarks) ← s.drawn
  let site ← plane.found
  site.frame.check
  let b ← toRes (do sol.beside (← sol.chains) axis site.frame)
  let c ← toRes <| sol.cutter b.chains remarks swap fun o =>
    .revolved o.start o.legs b.frame.o b.frame.k (o.names s)
  return c.withMark (s.markOn site)

/-- The six planes in which the second axis of a sketch points along an axis of space or against it,
with a name for each: where it points to, seen from the front. -/
def sixWays : List (String × Plane) :=
  [("up", .xz), ("down", .turned .xz 2), ("right", .turned .xz 3), ("left", .turned .xz 1),
    ("back", .xy), ("front", .turned .xy 2)]

/-- `s.revolveCutter axis` in each of the six planes of `sixWays`: one sketch cuts from all six
sides, in one feature (`LeanKernel.Bodies.splitEach`). -/
def revolveCutters (s : Sketch) (axis : Axis) (swap : Bool := false) :
    Res (List (String × Cutter)) :=
  sixWays.mapM fun (n, p) => do return (n, ← s.revolveCutter axis p swap)

/-- The plane `p`, moved along its normal by `offset`, as what bodies are split by. Its inside is
the side that its normal points to, or the other one with `swap`. -/
def Plane.cutter (p : Plane) (offset : Surd := 0) (swap : Bool := false) : Res Cutter :=
    Res.during "plane" do
  let site ← (p.offset offset).found
  site.frame.check
  let f := site.frame
  return (Cutter.plane f.o (if swap then -f.k else f.k)).withMark site.exactness

/-- The regions of a sketch in the plane `plane`, carried along its normal both ways past the box
`reach`, that of the part that is cut: `(← base) \ (← plan.extrudeThrough (← base).extent)`. A part
that nothing bounds has no box, and is refused. -/
def extrudeThrough (s : Sketch) (reach : Option Box) (plane : Plane := s.plane) : Res Solid :=
    Res.during "extrude" do
  let (sol, _) ← s.drawn
  let _ ← toRes sol.outlines
  (← s.extrudeCutter plane).solidFor reach

/-- The places at which a sketch has holes drilled: its points that nothing else of the sketch is
made of, but for the point `O` of its origin, and the centres of its circles, in the order of the
sketch. -/
def Solution.places (sol : Solution) : List P2 :=
  let s := sol.sketch
  let used := s.entities.flatMap fun
    | .point _ => []
    | .line _ a b | .segment _ a b => [a, b]
    | .circle _ c => [c]
    | .arc _ c a b _ => [c, a, b]
  let centres := s.entities.zipIdx.filterMap fun (e, i) => match e with
    | .circle _ c => if s.construction.contains i then none else some c
    | _ => none
  let at_ := s.entities.zipIdx.filterMap fun (e, i) =>
    if centres.contains i || (e.isPoint && e.name != "O" && !used.contains i) then
      sol.values.point? i else none
  at_.foldl (init := []) fun l p => if l.any (Exact.same p) then l else l ++ [p]

end Sketch

/-- `s.drilledBy plan h` is the solid `s` with the hole `h` at each place of the sketch `plan`: at
its single points, but for its origin `O`, and at the centres of its circles. The holes go from the
plane of the sketch on, against its normal, so into the part from a sketch on a face of it, or
along the normal with `flip`. -/
protected def LeanKernel.Solid.drilledBy (s : LeanKernel.Solid) (plan : Sketch)
    (h : LeanKernel.Hole) (flip : Bool := false) : LeanKernel.Res LeanKernel.Solid :=
    LeanKernel.Res.asked "drilledBy" "a hole" do
  let (sol, remarks) ← plan.drawn
  let site ← plan.plane.found
  let places := sol.places
  if places.isEmpty then
    LeanKernel.refuse .invalid "the sketch has no place for it: draw a point, or a circle round it"
  let made ← s.drilled site.frame places h flip
  return (made.withRemarks remarks).withMark (plan.markOn site)

/-- `b.drilledBy plan h` is the part `b` with the hole `h` at each place of the sketch `plan`, as
`Solid.drilledBy` drills them, in each body that a hole meets: of those that `only` names, or of all
where it names none. A body that no hole meets stays as it is. -/
protected def LeanKernel.Bodies.drilledBy (b : LeanKernel.Bodies) (plan : Sketch)
    (h : LeanKernel.Hole) (flip : Bool := false) (only : List String := [])
    (name : String := by exact LeanKernel.featureName decl_name%) :
    LeanKernel.Res LeanKernel.Bodies := LeanKernel.Res.asked "drilledBy" "a hole" do
  let (sol, remarks) ← plan.drawn
  let site ← plan.plane.found
  let places := sol.places
  if places.isEmpty then
    LeanKernel.refuse .invalid "the sketch has no place for it: draw a point, or a circle round it"
  let tools ← h.tools site.frame places flip
  b.cutByEach (tools.map fun t => (t.withRemarks remarks).withMark (plan.markOn site)) only name
