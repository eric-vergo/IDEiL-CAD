/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import SketchView.Command

/-!
# What the CAD worker evaluates of a sketch

IDEiL's CAD worker elaborates a user's file with `#sketch` set to record its sketches without
evaluating them (the option `sketch.evaluate`). It evaluates one when a view asks for it, through
the entry points of this module, which it finds by name in the environment of the file and checks
the types of. The worker links none of this, so arguments and results are of types of Lean's core
library. The answer about a sketch is one JSON text, of the structure `SketchView.View.Data`;
offsets in it count the bytes of the text that Lean reads, the file with its line endings made LF.

* `SketchView.View.sketches`: the records of the file's `#sketch` commands.
* `SketchView.View.data`: one sketch with its states, its numbers and the ranges of its statements.
* `SketchView.View.drag`: the numbers of a sketch at the start of a drag, and the function that
  gives them after each move, so that the sketch is evaluated once for all the moves.

The numbers are floating-point in every case. `Data.exact` says that they are those of a solution
that `Sketch.check` accepts, rounded for drawing. The numbers of a move are always approximate.
-/

namespace SketchView.View

open Lean Sketch

/-- An entity of a sketch as a view draws it. -/
structure EntityData where
  /-- `point`, `line`, `segment`, `circle` or `arc`. -/
  kind : String
  /-- Its name. -/
  name : String
  /-- The variable that its statement binds, empty when there is none. -/
  var : String
  /-- The places of its points: none for a point, two ends, a centre, or a centre, start and end. -/
  points : Array Nat
  /-- For an arc: true when it runs counter-clockwise. -/
  ccw : Bool
  /-- `fixed`, `free` or `conflict`. -/
  state : String
  /-- Its statement. -/
  range? : Option (Nat × Nat)
  /-- True for an entity that can be an edge of a profile and is marked as construction. -/
  construction : Bool
  /-- The statement that marks it. -/
  marked? : Option (Nat × Nat)
deriving ToJson, FromJson, Inhabited, Repr

/-- A constraint of a sketch as a view shows it. -/
structure ConstraintData where
  /-- What it says. -/
  text : String
  /-- The places of the entities it names. -/
  entities : Array Nat
  /-- `fixed`, `free` or `conflict`. -/
  state : String
  /-- True when it repeats what the others fix. -/
  repeats : Bool
  /-- Its statement. -/
  range? : Option (Nat × Nat)
  /-- The number in it that can be changed: a dimension that is written out. -/
  dimension? : Option (Nat × Nat)
deriving ToJson, FromJson, Inhabited, Repr

/-- A place of a sketch. -/
structure PlaceData where
  /-- The place of its point among the entities. -/
  point : Nat
  /-- Its statement. -/
  range? : Option (Nat × Nat)
  /-- Its first number, when both are written out. -/
  x? : Option (Nat × Nat)
  /-- Its second number, when both are written out. -/
  y? : Option (Nat × Nat)
deriving ToJson, FromJson, Inhabited, Repr

/-- A sketch as a view draws it. -/
structure Data where
  /-- The entities in the order of the source. -/
  entities : Array EntityData
  /-- The constraints in the order of the source. -/
  constraints : Array ConstraintData
  /-- The places in the order of the source. -/
  places : Array PlaceData
  /-- The numbers in the order of `Sketch.Numeric.layout`, as binary64 words. -/
  values : Array UInt64
  /-- Degrees of freedom left. -/
  freedom : Int
  /-- The solver's sentence when the constraints alone do not solve the sketch; else empty. -/
  refusal : String
  /-- True when the numbers are those of a solution that the exact checker accepts. -/
  exact : Bool
  /-- The line before which a new entity is written, the line before which a new constraint is, and
  the column of their indentation, from zero. -/
  insert? : Option (Nat × Nat × Nat)
  /-- The outlines of the sketch, when its edges are closed outlines and nothing else: for each one
  its edges in order, as the place among the entities and whether the outline goes along the entity
  from its start to its stop. A place in an odd number of outlines is in a region of the profile. -/
  outlines : Array (Array (Nat × Bool))
deriving ToJson, FromJson, Inhabited, Repr

/-- The word of a state. -/
def stateWord : State → String
  | .fixed => "fixed"
  | .free => "free"
  | .conflict => "conflict"

/-- The points that an entity names, by their places. -/
def pointsOf : Entity → Array Nat
  | .point _ => #[]
  | .line _ a b | .segment _ a b => #[a, b]
  | .circle _ c => #[c]
  | .arc _ c a b _ => #[c, a, b]

/-- The outlines of the sketch `s` as a feature takes them (`Sketch.drawn`), none when it takes
none. -/
def outlinesOf (s : Sketch) : Array (Array (Nat × Bool)) :=
  match s.drawn with
  | .ok (sol, _) => match sol.outlines with
    | .ok l => (l.map fun o => (o.entities.zip o.forwards).toArray).toArray
    | .error _ => #[]
  | .error _ => #[]

/-- The data of the sketch `s` written by the block `block?`. -/
def dataOf (s : Sketch) (block? : Option Block) : Except String Data := do
  let st := s.status
  let at? := block?.bind (·.match? s)
  let span := fun (r : Span) => (r.start, r.stop)
  let statement := fun (xs : Matched → Array (Option Statement)) (i : Nat) =>
    at?.bind fun m => (xs m).getD i none
  let drawing ← Numeric.drawing s
  let broken := unmet st drawing
  let pulled := broken.flatMap fun k => ((s.constraints[k]?).map (·.names)).getD []
  let entities := s.entities.toArray.mapIdx fun i e =>
    let at? := statement (·.entities) i
    let mark? := s.construction.idxOf? i
    { kind := headOfEntity e, name := s.nameOf i, var := (at?.map (·.var)).getD "",
      points := pointsOf e, ccw := match e with | .arc _ _ _ _ ccw => ccw | _ => true,
      state := stateWord (if pulled.contains i then .conflict else st.entities.getD i .free)
      range? := at?.map (span ·.range), construction := mark?.isSome,
      marked? := (mark?.bind (statement (·.construction))).map (span ·.range) }
  let constraints := s.constraints.toArray.mapIdx fun k c =>
    let at? := statement (·.constraints) k
    { text := c.describe s, entities := c.names.toArray,
      state := stateWord (if broken.contains k then .conflict else st.constraints.getD k .free)
      repeats := st.repeats.getD k false,
      range? := at?.map (span ·.range), dimension? := (at?.bind (·.numbers[0]?)).map span }
  let places := s.places.toArray.mapIdx fun k (p, _) =>
    let at? := statement (·.places) k
    { point := p, range? := at?.map (span ·.range),
      x? := (at?.bind (·.numbers[0]?)).map span, y? := (at?.bind (·.numbers[1]?)).map span }
  let refusal := if !broken.isEmpty then unmetText s broken else
    (st.refusal?.map (·.message)).getD ""
  return { entities, constraints, places, values := drawing.values.map Float.toBits,
           freedom := st.freedom, refusal, exact := drawing.exact,
           insert? := if at?.isSome then block?.bind (·.insert?) else none,
           outlines := outlinesOf s }

/-- The record of the definition `decl`, or why it is not evaluated. -/
def recordOf (env : Environment) (decl : Name) : Except String Record :=
  match (records env).find? (·.decl == decl) with
  | some r => match r.refused? with
    | some why => .error why
    | none => .ok r
  | none => .error s!"{decl} is not a sketch of a #sketch command of this file"

/-- The records of the `#sketch` commands of the file that `env` elaborates, in order: for each, the
definition that holds its term and the offsets of the term's first byte and one past its last. -/
def sketches (env : Environment) : Array (Name × Nat × Nat) :=
  (records env).map fun r => (r.decl, r.range.start, r.range.stop)

/-- The sketch of the `#sketch` command whose definition is `decl`, as the JSON text of a `Data`, or
why there is none. -/
def data (env : Environment) (opts : Options) (decl : Name) : Except String String := do
  let r ← recordOf env decl
  let s ← evalSketch env opts decl
  return (toJson (← dataOf s r.block?)).compress

/-- The numbers of the sketch of the definition `decl` when a drag starts, and the function of a
move: from the numbers of the last move, the place of the pulled point among the entities and where
it is pulled to, the numbers after the move and a sentence, empty when the point follows as far as
the constraints allow. Every number is approximate. -/
def drag (env : Environment) (opts : Options) (decl : Name) :
    Except String (Array Float × (Array Float → Nat → Float → Float →
      Except String (Array Float × String))) := do
  let _ ← recordOf env decl
  let s ← evalSketch env opts decl
  let start ← Numeric.drawing s
  unless start.usable do
    throw "the constraints of this sketch do not hold together, so no point of it can be dragged"
  return (start.values, fun last p x y => do
    let (values, blocked) ← Numeric.follow s last p (x, y)
    let note := match blocked with
      | none => ""
      | some b =>
        let held := (b.changes.map (·.1) ++ b.uncertain).filterMap (s.choices[·]?)
        s!"held where it is: a choice of the sketch would change \
          ({", ".intercalate (held.map (·.describe s))})"
    return (values, note))

end SketchView.View
