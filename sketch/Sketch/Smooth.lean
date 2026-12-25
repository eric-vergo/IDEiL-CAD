/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanKernel.ApproxFeature
import LeanKernel.LoftFeature
import Sketch.Feature

/-!
# Lofts, pipes and smooth outlines from sketches

A sketch can give the outlines of a loft, the middle line of a pipe, and the points of a smooth
outline:

```
def spout : Res Loft.Built := feature do Sketch.loft [foot, mouth] (skin := .straight)
def bar : Res Loft.Built := feature do way.pipe 3 (wall := 1 / 2) (bend := 8)
def cam : Res Loft.Built := feature do plan.smoothExtrude 0 6
```

* The sketches of a loft lie in parallel planes, and each has one closed outline. The lowest or the
  highest can have one point instead. They can be given in any order: their heights are measured
  along the normal of the first one.
* A pipe follows one chain of segments and arcs. It has no corner, so where segments meet at one,
  `bend` is the radius of the arc in its place.
* A smooth outline goes through the corners of the one outline of the sketch, or through its single
  points in the order in which they are written.

What they make is a recipe with floating point in it (`LeanKernel.Loft.Built`). A pipe and a smooth
outline are always approximate.

## Main definitions

* `Sketch.loft`: a loft through sketches.
* `Sketch.pipe`: a pipe along a sketch.
* `Sketch.smoothExtrude`, `Sketch.smoothRevolve`: solids of a smooth outline.
-/

namespace Sketch

open LeanKernel
open LeanKernel.Solid (P2 Leg)
open Exact

/-- The outline that the sketch `s` gives a loft in the frame `f`, with its height along the normal
of that. -/
def loftOutline (s : Sketch) (f : FaceFrame) : Res Loft.Outline := do
  let (sol, _) ← s.drawn
  let site ← s.plane.found
  let g := site.frame
  unless (g.k.cross f.k).isZero do
    refuse .invalid "the sketches of a loft lie in parallel planes, and one of them is tilted \
      against the first"
  let some z := ((g.o - f.o).dot f.k).rat?
    | refuse .unsupported "the planes of two sketches of a loft are at a distance that is no \
        fraction of whole numbers"
  let to := fun (p : P2) => let q := g.point p - f.o; (q.dot f.i, q.dot f.j)
  if sol.edges.isEmpty then
    let [p] := sol.places
      | refuse .invalid "a sketch of a loft has one closed outline, or one point at an end of the \
          loft"
    let p := to p
    return (Loft.Outline.point p.1 p.2 z).withMark (s.markOn site)
  let [o] ← toRes sol.outlines
    | refuse .invalid "a sketch of a loft has one closed outline; mark the others as construction"
  let o := o.mapped to
  -- seen from the other side, an arc turns the other way
  let back := (g.k.dot f.k).sign < 0
  let legs := if !back then o.legs else o.legs.map fun
    | .arc c ccw p => .arc c (!ccw) p
    | leg => leg
  return (Loft.Outline.path o.start legs z).withMark (s.markOn site)

/-- The loft through the outlines of the sketches `l`, in the order of their heights along the
normal of the first. The other arguments are those of `LeanKernel.Loft.through`, and `below` and
`above` are about the lowest and the highest outline on that normal. -/
def loft (l : List Sketch) (skin : Loft.Skin := .smooth) (matching : Loft.Matching := .leastTwist)
    (below above : Loft.End := .free) : Res Loft.Built := Res.during "loft" do
  let some first := l.head? | refuse .invalid "a loft through no sketch"
  let f := (← first.plane.found).frame
  f.check
  let outlines ← l.mapM (·.loftOutline f)
  Loft.body (outlines.mergeSort fun a b => decide (a.height ≤ b.height)) skin matching below above f

/-- The tangents of half the angles by which `onArc` turns the start of an arc. -/
def halfTurns : List Rat := (List.range 24).map fun n => mkRat 1 (2 ^ n)

/-- A point of the arc from `a` to `b` about `c`, between its ends, whose coordinates take no
further square root. -/
def onArc (c : P2) (ccw : Bool) (a b : P2) : Option P2 :=
  let q : Piece := { a, b, arc? := some (c, ccw) }
  let u := sub a c
  halfTurns.findSome? fun t =>
    let d := 1 + t * t
    let (cos, sin) := (Surd.ofRat ((1 - t * t) / d), Surd.ofRat (2 * t / d))
    let sin := if ccw then sin else -sin
    let p := add c (cos * u.1 - sin * u.2, sin * u.1 + cos * u.2)
    if q.inside p then some p else none

/-- The middle line of a pipe along the chain `o`, in the coordinates of the plane of its sketch. -/
def Chain.path (o : Chain) (bend : Surd) : Res Approx.Path := do
  let lift := fun (p : P2) => vec p.1 p.2 0
  let stops := o.legs.map Leg.stop
  let straight := o.legs.all fun | .to _ => true | _ => false
  if !bend.isZero then
    unless straight do
      LeanKernel.refuse .unsupported
        "a radius for the corners of a path with arcs: draw the bends as arcs, \
        and leave the radius 0"
    let some p := stops.head? | LeanKernel.refuse .invalid "a path of no length"
    -- a closed path starts in the middle of an edge, so that each corner is between two others
    if o.closed then
      let m := scale (.ofRat (1 / 2)) (add o.start p)
      return .bent ((m :: stops ++ [m]).map lift) bend
    return .bent ((o.start :: stops).map lift) bend
  let legs ← ((o.start :: stops).zip o.legs).mapM fun (a, leg) => match leg with
    | .to p => return [Approx.Leg.line (lift p)]
    | .arc c ccw p => do
      if same a p then
        -- a whole circle, as two halves
        let far := sub (scale 2 c) a
        let some x := onArc c ccw a far
          | LeanKernel.refuse .undecided "a point of a circle of a path"
        let some y := onArc c ccw far a
          | LeanKernel.refuse .undecided "a point of a circle of a path"
        return [.arc (lift x) (lift far), .arc (lift y) (lift p)]
      let some x := onArc c ccw a p | LeanKernel.refuse .undecided "a point of an arc of a path"
      return [.arc (lift x) (lift p)]
    | .bend .. => LeanKernel.refuse .unsupported "a path along a parabola or another conic"
  return .legs (lift o.start) legs.flatten

/-- A pipe of the outer radius `radius` along the one chain of the sketch, full where `wall` is 0.
Where its segments meet at corners, `bend` is the radius of the bends. -/
def pipe (s : Sketch) (radius : Surd) (wall : Surd := 0) (bend : Surd := 0)
    (plane : Plane := s.plane) : Res Loft.Built := Res.during "pipe" do
  let (sol, _) ← s.drawn
  let site ← plane.found
  let [o] ← toRes sol.chains
    | refuse .invalid "a pipe follows one chain of segments and arcs; mark what is not part of it \
        as construction"
  Approx.pipe (← o.path bend) radius wall site.frame

/-- The points that a smooth outline of the sketch goes through. -/
def Solution.smoothPoints (sol : Solution) : Res (List P2) := do
  if sol.edges.isEmpty then return sol.places
  let [o] ← toRes sol.outlines
    | refuse .invalid "a smooth outline goes through the corners of one outline; mark the others \
        as construction"
  return o.legs.map Leg.stop

/-- The smooth closed outline through the corners of the sketch, or through its points, carried
along the normal of its plane from the height `lo` to the height `hi`. -/
def smoothExtrude (s : Sketch) (lo hi : Surd) (plane : Plane := s.plane) : Res Loft.Built :=
    Res.during "smoothExtrude" do
  let (sol, _) ← s.drawn
  let site ← plane.found
  Approx.extruded (← sol.smoothPoints) lo hi site.frame

/-- The smooth closed outline through the corners of the sketch, or through its points, turned about
the `y` axis of the sketch by `degrees`. All of it has to be to the right of that axis. -/
def smoothRevolve (s : Sketch) (degrees : Rat := 360) (plane : Plane := s.plane) :
    Res Loft.Built := Res.during "smoothRevolve" do
  let (sol, _) ← s.drawn
  let site ← plane.found
  Approx.revolved (← sol.smoothPoints) degrees site.frame

end Sketch
