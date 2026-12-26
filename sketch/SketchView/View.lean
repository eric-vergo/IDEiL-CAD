/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import SketchView.Command
import SketchView.Keep
import Lean.Util.CollectAxioms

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
* `SketchView.View.defined`: the same for a definition of the file that is a sketch, without a
  command.
* `SketchView.View.state`: what is known of the sketch of a definition, for its row in a list.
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
  /-- True for an entity that is taken from the part that the sketch lies on. -/
  taken : Bool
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
  /-- The closed outlines of the sketch: for each one its edges in order, as the place among the
  entities and whether the outline goes along the entity from its start to its stop. A place in an
  odd number of outlines is in a region of the profile. -/
  outlines : Array (Array (Nat × Bool))
  /-- The chains of edges that do not close, in the same form. -/
  opens : Array (Array (Nat × Bool))
  /-- Why the edges make no profile, when they do not and the sketch has a solution; else empty. -/
  crossed : String
  /-- The choices that keep the sketch as it is drawn, when the constraints leave several positions
  (`SketchView.keep`): the word of each and its points, by their places. -/
  keep : Array (String × Array Nat)
  /-- The frame of the plane: the origin, the two directions and the normal, three binary64 words
  each; none when the plane is not found. -/
  frame? : Option (Array UInt64)
  /-- The plane where it is written. -/
  plane? : Option (Nat × Nat)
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

/-- The chains of the edges of the sketch `s` as a feature takes them (`Sketch.drawn`): the closed
ones, the open ones, and why there are none when the sketch has a solution. -/
def chainsOf (s : Sketch) :
    Array (Array (Nat × Bool)) × Array (Array (Nat × Bool)) × String :=
  match s.drawn with
  | .ok (sol, _) =>
    if sol.edges.isEmpty then (#[], #[], "") else
    match sol.chains with
    | .ok l =>
      let (closed, open_) := l.partition (·.closed)
      let told := fun (l : List Chain) =>
        (l.map fun o => (o.entities.zip o.forwards).toArray).toArray
      (told closed, told open_, "")
    | .error r => (#[], #[], r.message)
  | .error _ => (#[], #[], "")

/-- The frame of the plane of `s` as binary64 words, or why there is none. -/
def frameOf (s : Sketch) : Except String (Array UInt64) := do
  let site ← s.plane.found.mapError (·.why)
  let f := site.frame
  let xs ← [f.o, f.i, f.j, f.k].toArray.flatMapM fun p =>
    #[p.x, p.y, p.z].mapM Numeric.scalar
  return xs.map Float.toBits

/-- What `across` says of the lines `ls` about the point `c`, from the distance `d` of each. -/
def acrossText (s : Sketch) (c : Nat) (ls : Array Nat) (d : LeanKernel.Surd) : String :=
  s!"{d + d} across {", ".intercalate (ls.map s.nameOf).toList} about {s.nameOf c}"

/-- The constraints `cs` of `s` as a user has them: those that one statement adds with one number
are one. `at_` gives the statement of each. -/
def together (s : Sketch) (at_ : Nat → Option Statement) (cs : Array ConstraintData) :
    Array ConstraintData := Id.run do
  let mut out : Array ConstraintData := #[]
  let mut last : Option (Span × Nat × LeanKernel.Surd × Array Nat) := none
  for (c, k) in cs.zipIdx do
    let shared? : Option (Span × Nat × Nat × LeanKernel.Surd) := do
      let st ← (at_ k).filter (·.shares)
      let .distance p l d ← s.constraints[k]? | none
      return (st.range, p, l, d)
    match shared? with
    | none =>
      out := out.push c
      last := none
    | some (r, p, l, d) =>
      let before? := last.filter (·.1 == r)
      let ls := ((before?.map (·.2.2.2)).getD #[]).push l
      let one := { c with text := acrossText s p ls d, entities := #[p] ++ ls }
      match before?, out.back? with
      | some _, some b =>
        let state := if b.state == "conflict" || c.state == "conflict" then "conflict"
          else if b.state == "free" || c.state == "free" then "free" else "fixed"
        out := out.pop.push { one with state, repeats := b.repeats || c.repeats }
      | _, _ => out := out.push one
      last := some (r, p, d, ls)
  return out

/-- The data of the sketch `s` written by the block `block?`. -/
def dataOf (s : Sketch) (block? : Option Block) : Except String Data := do
  let st := s.sided.status
  let at? := block?.bind (·.match? s)
  let span := fun (r : Span) => (r.start, r.stop)
  let statement := fun (xs : Matched → Array (Option Statement)) (i : Nat) =>
    at?.bind fun m => (xs m).getD i none
  -- (a sketch that lost an edge of its part is drawn all the same)
  let drawing ← Numeric.drawing { s with missing := [] }
  let broken := unmet st drawing
  let pulled := broken.flatMap fun k => ((s.constraints[k]?).map (·.names)).getD []
  let entities := s.entities.toArray.mapIdx fun i e =>
    let at? := statement (·.entities) i
    let mark? := s.construction.idxOf? i
    { kind := headOfEntity e, name := s.nameOf i, var := (at?.map (·.var)).getD "",
      points := pointsOf e, ccw := match e with | .arc _ _ _ _ ccw => ccw | _ => true,
      state := stateWord (if pulled.contains i then .conflict else st.entities.getD i .free)
      range? := at?.map (span ·.range), construction := mark?.isSome,
      marked? := ((mark?.bind (statement (·.construction))).filter (!·.taken)).map (span ·.range)
      taken := (at?.map (·.taken)).getD false }
  let constraints := s.constraints.toArray.mapIdx fun k c =>
    let at? := statement (·.constraints) k
    { text := c.describe s, entities := c.names.toArray,
      state := stateWord (if broken.contains k then .conflict else st.constraints.getD k .free)
      repeats := st.repeats.getD k false,
      range? := at?.map (span ·.range), dimension? := (at?.bind (·.numbers[0]?)).map span }
  let constraints := together s (statement (·.constraints)) constraints
  let places := s.places.toArray.mapIdx fun k (p, _) =>
    let at? := statement (·.places) k
    { point := p, range? := at?.map (span ·.range),
      x? := (at?.bind (·.numbers[0]?)).map span, y? := (at?.bind (·.numbers[1]?)).map span }
  let refusal := if !broken.isEmpty then unmetText s broken else
    (st.refusal?.map (·.message)).getD ""
  let (outlines, opens, crossed) := chainsOf s
  let offsets := (Numeric.layout s).offsets
  let place (i : Nat) : Option (Float × Float) := do
    let k ← offsets[i]?
    return (← drawing.values[k]?, ← drawing.values[k + 1]?)
  let reach := drawing.values.foldl (fun m x => max m x.abs) 0
  let several := drawing.usable && st.refusal?.any (·.kind == .ambiguous)
  let kept := if several then keep s place (1e-4 * reach) else []
  let frame := frameOf s
  let refusal := match frame with
    | .error why => s!"the plane of the sketch is not found: {why}"
    | .ok _ => refusal
  return { entities, constraints, places, values := drawing.values.map Float.toBits,
           freedom := st.freedom, refusal, exact := drawing.exact,
           insert? := if at?.isSome then block?.bind (·.insert?) else none,
           outlines, opens, crossed, keep := (kept.map choiceWords).toArray
           frame? := frame.toOption
           plane? := (block?.bind (·.plane?)).map span }

/-- The record of the definition `decl`, or why it is not evaluated. -/
def recordOf (env : Environment) (decl : Name) : Except String Record :=
  match (records env).find? (·.decl == decl) with
  | some r => match r.refused? with
    | some why => .error why
    | none => .ok r
  | none => .error s!"{decl} is not a sketch of a #sketch command of this file"

/-- Why the definition `decl` of the file that `env` elaborates is not evaluated as a sketch, by the
rules of `#sketch`; `none` when it is. -/
def refusedDef? (env : Environment) (decl : Name) : Option String := Id.run do
  let some (.defnInfo info) := env.find? decl | return some s!"{decl} is not a definition"
  if (env.getModuleIdxFor? decl).isSome then return some s!"{decl} is not of this file"
  unless info.type == .const ``Sketch [] do return some s!"{decl} is not declared as a sketch"
  if info.value.hasSyntheticSorry then return some s!"{decl} has an error"
  let _ : MonadEnv (StateM Environment) := { getEnv := get, modifyEnv := modify }
  let found : Array Name := ((Lean.collectAxioms (m := StateM Environment) decl).run env).1
  let other := found.filter fun a =>
    !(#[``propext, ``Classical.choice, ``Quot.sound].contains a)
  if other.isEmpty then return none
  return some s!"{decl} rests on {", ".intercalate (other.map toString).toList}, so it is not \
    evaluated"

/-- The sketch `decl` of `env`: the term of a `#sketch` command, or a definition of the file. -/
def sketchOf (env : Environment) (opts : Options) (decl : Name) : Except String Sketch := do
  if (records env).any (·.decl == decl) then let _ ← recordOf env decl
  else if let some why := refusedDef? env decl then throw why
  evalSketch env opts decl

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

/-- The syntax of the command of the tree `t`, with the text that it was read from. -/
private partial def commandOf? (map? : Option FileMap) : Elab.InfoTree → Option (Syntax × FileMap)
  | .context (.commandCtx c) t => commandOf? (some c.fileMap) t
  | .context _ t => commandOf? map? t
  | .node (.ofCommandInfo c) _ => map?.map (c.stx, ·)
  | .node _ ts => ts.toList.findSome? (commandOf? map?)
  | .hole _ => none

/-- The sketch that the definition `decl` of the file is, as the JSON text of a `Data`, or why there
is none. `trees` are the information trees of the commands of the file. -/
def defined (env : Environment) (opts : Options) (trees : Array (Option Elab.InfoTree))
    (decl : Name) : BaseIO (Except String String) := do
  return do
    let s ← sketchOf env opts decl
    let block? := do
      let r := (← declRangeExt.find? env decl).range
      trees.findSome? fun t? => do
        let (stx, map) ← commandOf? none (← t?)
        let at_ := map.ofPosition r.pos
        let whole ← stx.getRange?
        guard (whole.start ≤ at_ && at_ < whole.stop)
        let body ← firstIn (fun x =>
          if x.isOfKind ``Parser.Command.declValSimple then some x[1] else none) stx
        readBlock map body
    return (toJson (← dataOf s block?)).compress

/-- What is known of the sketch of the definition `decl`, as the JSON text of an object: `state`
(`fixed`, `free` or `conflict`), `freedom`, and `why` when it is in conflict. -/
def state (env : Environment) (opts : Options) (decl : Name) : BaseIO (Except String String) := do
  return do
    let s ← sketchOf env opts decl
    let j := judge s
    let (word, why) := match s.plane.found with
      | .error r => ("conflict", s!"its plane is not found: {r.why}")
      | .ok _ =>
        if j.status.constraints.contains .conflict || !j.unmet.isEmpty then
          ("conflict", (summary j).1)
        else match j.status.refusal? with
          | none => ("fixed", "")
          | some { kind := .underDetermined, .. } => ("free", "")
          | some r => ("conflict", r.message)
    return (Json.mkObj [("state", word), ("freedom", toJson j.status.freedom),
      ("why", why)]).compress

/-- The numbers of the sketch of the definition `decl` when a drag starts, and the function of a
move: from the numbers of the last move, the place of the pulled point among the entities and where
it is pulled to, the numbers after the move and a sentence, empty when the point follows as far as
the constraints allow. Every number is approximate. -/
def drag (env : Environment) (opts : Options) (decl : Name) :
    Except String (Array Float × (Array Float → Nat → Float → Float →
      Except String (Array Float × String))) := do
  let s ← sketchOf env opts decl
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
