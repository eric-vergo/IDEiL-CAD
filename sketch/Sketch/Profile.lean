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
(a hole). Whether the loop crosses itself is not checked here.

## Main definitions

* `Sketch.Outline`: a closed profile as leancad reads it.
* `Sketch.Solution.outline`: the profile of a solved sketch.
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
def Outline.refuse (msg : String) : Refusal := { kind := .malformed, message := s!"profile: {msg}" }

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
        Outline.follow s home fuel (if fwd then e.stop else e.start) (rest.filter (·.entity != e.entity))
          (e.leg fwd :: acc)
      | [] => throw (Outline.refuse "an open end: no edge goes on from a point")
      | _ => throw (Outline.refuse s!"three or more edges meet at one point: \
          {", ".intercalate (nexts.map (s.nameOf ·.entity))}")

/-- The closed profile of a solved sketch: its segments and arcs followed from the first edge
around one loop. -/
def Solution.outline (sol : Solution) : Except Refusal Outline := do
  match sol.edges with
  | [] => throw (Outline.refuse "no segment or arc")
  | first :: rest =>
    let legs ← Outline.follow sol.sketch first.start (rest.length + 2) first.stop rest
      [first.leg true]
    let straight := legs.all fun | .to _ => true | _ => false
    return { start := first.start, legs,
             polygon? := if straight then some (first.start :: (legs.dropLast.map Leg.stop))
                         else none }

/-- The profile extruded from `z = lo` to `z = hi`: `LeanKernel.Solid.extrude` for a polygon,
`LeanKernel.Solid.extrudePath` for a loop with arcs. -/
def Solution.extrude (sol : Solution) (lo hi : Surd) : Except Refusal Solid := do
  let o ← sol.outline
  return match o.polygon? with
    | some pts => Solid.extrude pts lo hi
    | none => Solid.extrudePath o.start o.legs lo hi

/-- The profile, read as points `(ρ, z)` with `ρ ≥ 0`, revolved a full turn about the `z` axis:
`LeanKernel.Solid.revolve` for a polygon, `LeanKernel.Solid.revolvePath` for a loop with arcs.
-/
def Solution.revolve (sol : Solution) : Except Refusal Solid := do
  let o ← sol.outline
  match o.polygon? with
  | some pts => return Solid.revolve pts
  | none =>
    match Solid.revolvePath o.start o.legs with
    | .ok s => return s
    | .error why => throw { kind := .malformed, message := s!"profile: leancad refuses it: {why}" }

end Sketch
