/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Sketch.Place

/-!
# What is fixed, free or in conflict

`Sketch.status` says of each entity and each constraint of a sketch whether the constraints fix it,
leave it free, or conflict. The `#sketch` command and the view both read this one definition. The
places of the sketch take no part in it.

* A constraint is **in conflict** when it does not hold on the values that the construction steps
  find, when the directions that the others fix rule it out, or when a construction step that rests
  on it finds no position. An entity is in conflict when such a constraint names it.
* An entity is **fixed** when the construction steps find it: a point its position, a line or a
  segment both of its points, a circle or an arc its centre and its radius, an arc its two ends as
  well. A constraint is fixed when everything it is about is found.
* Everything else is **free**. In a sketch that is refused as not constructible this also covers
  what the constraints may well fix, but no construction step reaches: `Status.refusal?` says so.

A constraint **repeats** the others when no step needed it and it holds on the values found, or the
directions that the others fix already give it. Where the one left over is implied by an arc, which
nobody can take out, each written constraint about the same points and circles repeats the others
when the sketch is solved without it.

## Main definitions

* `Sketch.State`, `Sketch.Status`, `Sketch.status`.
-/

namespace Sketch

open LeanKernel

/-- What the constraints say of an entity or a constraint. -/
inductive State where
  /-- The constraints fix it. -/
  | fixed
  /-- It is not found from the constraints alone. -/
  | free
  /-- It takes part in a conflict. -/
  | conflict
deriving Repr, DecidableEq, Inhabited

/-- The states of a sketch: one for each entity and each constraint of `Sketch.constraints`, the
constraints that repeat others, the degrees of freedom left, and the refusal, if any. -/
structure Status where
  /-- The state of each entity. -/
  entities : Array State
  /-- The state of each constraint written in the sketch. -/
  constraints : Array State
  /-- Whether each constraint written in the sketch repeats what the others fix. -/
  repeats : Array Bool
  /-- The degrees of freedom left, counted as unknowns less equations; zero when none is left. -/
  freedom : Int
  /-- Why `Sketch.solve` refuses the sketch, when it does. -/
  refusal? : Option Refusal
deriving Repr, Inhabited

/-- The entities that a constraint names. -/
def Constraint.names : Constraint → List Nat
  | .fixed p _ _ => [p]
  | .radius o _ => [o]
  | .horizontal l | .vertical l => [l]
  | .coincident a b | .distance a b _ | .angle a b _ | .parallel a b | .perpendicular a b
  | .equal a b | .onObject a b | .tangent a b _ => [a, b]

/-- The states of `s`. The places of `s` take no part. -/
def status (s : Sketch) (budget : Budget := {}) : Status :=
  let refusal? := match s.solve budget with
    | .ok _ => none
    | .error r => some r
  let sizes := match Solve.dimensions s budget with
    | .ok _ => s.malformed.isNone
    | .error _ => false
  let every := fun (x : State) => s.entities.toArray.map fun _ => x
  if refusal?.isNone then
    { entities := every .fixed, constraints := s.constraints.toArray.map fun _ => .fixed,
      repeats := s.constraints.toArray.map fun _ => false, freedom := 0, refusal? }
  else if !sizes then
    -- nothing can be computed: the refusal names what is wrong
    let bad := (refusal?.map (·.constraints)).getD []
    { entities := every .free,
      constraints := s.constraints.toArray.mapIdx fun k _ =>
        if bad.contains k then .conflict else .free,
      repeats := s.constraints.toArray.map fun _ => false, freedom := 0, refusal? }
  else
    let cx := Plan.Ctx.of s
    let start := Place.Found.start cx
    let fuel := 2 * cx.ents.size + 1
    let planned := Plan.run cx fuel start.st
    -- without exact angles no step is run, and the directions alone are compared
    let (f, stop) := match Solve.angles s budget with
      | .ok _ => Place.advance cx budget fuel start
      | .error _ => (start, none)
    let oneCurve := stop.any fun (_, r) => r.kind == Refusal.Kind.underDetermined
    let known := fun
      | Unknown.point p => (f.values.point? p).isSome || (!oneCurve && Plan.flag planned.placed p)
      | Unknown.radius o => (f.values.radius? o).isSome || (!oneCurve && Plan.flag planned.sized o)
    let used := if stop.isNone then f.uses.contains else Plan.flag planned.used
    let places := List.range cx.cons.size
    let decided := Plan.dirDecided cx (places.filter used ++ places.filter (!used ·))
    let failed := match stop with
      | some (_, r) => if r.kind == Refusal.Kind.inconsistent then r.constraints else []
      | none => []
    -- whether each constraint holds, where all it reads is found and small enough to compare
    let holds := cx.cons.map fun c =>
      if (c.unknowns s).all (fun
          | .point p => (f.values.point? p).isSome
          | .radius o => (f.values.radius? o).isSome) &&
          rootCount (c.numbers s f.values) ≤ budget.checked then
        c.holds s f.values
      else none
    let conflicts := places.filter fun k =>
      holds.getD k none == some false || failed.contains k || decided.contains (k, false)
    let named := conflicts.flatMap fun k => (cx.cons.getD k default).names
    let left := places.filter fun k => !used k && !conflicts.contains k &&
      (holds.getD k none == some true || decided.contains (k, true))
    -- the written constraints whose place an implied one has taken
    let instead := if !conflicts.isEmpty then [] else
      (left.filter (· ≥ s.constraints.length)).flatMap fun j =>
        let about := (cx.cons.getD j default).unknowns s
        ((List.range s.constraints.length).filter fun k =>
          ((cx.cons.getD k default).unknowns s).any about.contains).filter fun k =>
            ({ s with constraints := s.constraints.eraseIdx k }.solve budget).toOption.isSome
    let entity := fun (i : Nat) (e : Entity) =>
      let found := match e with
        | .point _ => known (.point i)
        | .line _ a b | .segment _ a b => known (.point a) && known (.point b)
        | .circle _ c => known (.point c) && known (.radius i)
        | .arc _ c a b _ =>
          known (.point c) && known (.radius i) && known (.point a) && known (.point b)
      if named.contains i then State.conflict else if found then .fixed else .free
    { entities := cx.ents.mapIdx entity,
      constraints := s.constraints.toArray.mapIdx fun k c =>
        if conflicts.contains k then .conflict
        else if (c.unknowns s).all known then .fixed else .free,
      repeats := s.constraints.toArray.mapIdx fun k _ => left.contains k || instead.contains k,
      freedom := match refusal? with
        | some { kind := .underDetermined, freedom, .. } => freedom
        | _ => 0,
      refusal? }

end Sketch
