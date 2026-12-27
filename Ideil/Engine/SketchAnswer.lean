/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Engine.CadAnswer
import Std.Sync.Mutex

/-!
# The CAD worker's answers about a sketch

The answers to `Req.cadSketch` and `Req.cadDrag` (`Ideil.Engine.Protocol.CadSketchData`), through
the entry points of the module `SketchView.View` of the `sketch` package, found and checked by
`Ideil.Engine.CadAnswer.evalEntry`. Only a sketch that a `#sketch` command of the document recorded
is evaluated.

A drag keeps its sketch evaluated from one move to the next (`Kept`): each move starts from the
numbers of the last one. The request names its drag, and the moves of a drag have growing numbers. A
move of another drag, sketch or version, or whose number is not larger than the last one's, begins a
drag, from the numbers that `Req.cadSketch` gives (`Drag.goesOn`). Moves are worked out one at a
time. A move after which another request came before its turn is answered with an error and not
worked out.

## Main definitions

* `Ideil.Engine.SketchAnswer.Kept`: what the worker keeps of a sketch from one request to the next.
* `Ideil.Engine.SketchAnswer.answer`: the handler of the requests.

## References

* `docs/design/cad-view.md`: the CAD view.
* `docs/design/sketcher.md`: the sketcher.
-/

namespace Ideil.Engine.SketchAnswer

open Lean Protocol CadAnswer

/-- One move: from the numbers of the last one, the place of the pulled point and where it is pulled
to, the numbers after the move and what the solver says. -/
abbrev Move := Array Float → Nat → Float → Float → Except String (Array Float × String)

/-- The drag that goes on. -/
structure Drag where
  /-- The version of the document. -/
  version : Nat
  /-- The definition of the `#sketch` command. -/
  decl : Name
  /-- The name of the drag (`Req.cadDrag`). -/
  drag : Nat
  /-- The number of the last move. -/
  serial : Nat
  /-- The numbers after the last move. -/
  values : Array Float
  /-- The function of a move, with the evaluated sketch in it. -/
  move : Move

/-- True when the move `serial` of the drag `drag` starts from the numbers of `d`: it is a later
move of the same drag, of the same sketch in the same version. -/
def Drag.goesOn (d : Drag) (version : Nat) (decl : Name) (drag serial : Nat) : Bool :=
  d.version == version && d.decl == decl && d.drag == drag && d.serial < serial

/-- What the worker keeps of the last sketch, for the moves of a drag. -/
structure Kept where
  /-- How many moves were asked for. -/
  asked : IO.Ref Nat
  /-- The drag; the lock is held while a move is worked out. -/
  drag : Std.Mutex (Option Drag)

/-- Nothing kept yet. -/
def Kept.new : BaseIO Kept := return { asked := ← IO.mkRef 0, drag := ← Std.Mutex.new none }

/-- The type of `SketchView.View.data`: `Environment → Options → Name → Except String String`. -/
def dataType : Expr :=
  arrowT (tc ``Environment) <| arrowT (tc ``Options) <| arrowT (tc ``Name) <|
    exceptT (tc ``String)

/-- The type of `SketchView.View.drag`:
`Environment → Options → Name → Except String (Array Float × Move)`, with `Move` written out. -/
def dragType : Expr :=
  let floats := arrayT (tc ``Float)
  arrowT (tc ``Environment) <| arrowT (tc ``Options) <| arrowT (tc ``Name) <| exceptT <|
    prodT floats <| arrowT floats <| arrowT (tc ``Nat) <| arrowT (tc ``Float) <|
      arrowT (tc ``Float) <| exceptT <| prodT floats (tc ``String)

/-- An entity in the JSON text of `SketchView.View.data`, field for field. -/
structure RawEntity where
  /-- `point`, `line`, `segment`, `circle` or `arc`. -/
  kind : String
  /-- Its name. -/
  name : String
  /-- The variable that its statement binds. -/
  var : String
  /-- The places of its points. -/
  points : Array Nat
  /-- The way an arc runs. -/
  ccw : Bool
  /-- `fixed`, `free` or `conflict`. -/
  state : String
  /-- The offsets of its statement. -/
  range? : Option (Nat × Nat)
  /-- True for construction. -/
  construction : Bool
  /-- The offsets of the statement that marks it. -/
  marked? : Option (Nat × Nat)
  /-- True for an entity taken from a part. -/
  taken : Bool
  deriving FromJson

/-- A constraint in the JSON text of `SketchView.View.data`, field for field. -/
structure RawConstraint where
  /-- What it says. -/
  text : String
  /-- The places of its entities. -/
  entities : Array Nat
  /-- `fixed`, `free` or `conflict`. -/
  state : String
  /-- True when it repeats what the others fix. -/
  repeats : Bool
  /-- The offsets of its statement. -/
  range? : Option (Nat × Nat)
  /-- The offsets of its number. -/
  dimension? : Option (Nat × Nat)
  deriving FromJson

/-- A place in the JSON text of `SketchView.View.data`, field for field. -/
structure RawPlace where
  /-- The place of its point among the entities. -/
  point : Nat
  /-- The offsets of its statement. -/
  range? : Option (Nat × Nat)
  /-- The offsets of its first number. -/
  x? : Option (Nat × Nat)
  /-- The offsets of its second number. -/
  y? : Option (Nat × Nat)
  deriving FromJson

/-- The JSON text of `SketchView.View.data`, field for field. -/
structure RawSketch where
  /-- The entities. -/
  entities : Array RawEntity
  /-- The constraints. -/
  constraints : Array RawConstraint
  /-- The places. -/
  places : Array RawPlace
  /-- The numbers. -/
  values : Array UInt64
  /-- Degrees of freedom left. -/
  freedom : Int
  /-- The solver's sentence. -/
  refusal : String
  /-- True when the numbers come from the exact solver. -/
  exact : Bool
  /-- The lines and the column of new statements. -/
  insert? : Option (Nat × Nat × Nat)
  /-- The outlines. -/
  outlines : Array (Array (Nat × Bool))
  /-- The open chains. -/
  opens : Array (Array (Nat × Bool))
  /-- Why there is no profile. -/
  crossed : String
  /-- The choices that keep the drawing. -/
  keep : Array (String × Array Nat)
  /-- The frame of the plane. -/
  frame? : Option (Array UInt64)
  /-- The offsets of the plane. -/
  plane? : Option (Nat × Nat)
  deriving FromJson

/-- The state of a word of the entry point. -/
def stateOf : String → Except String CadSketchState
  | "fixed" => .ok .fixed
  | "free" => .ok .free
  | "conflict" => .ok .conflict
  | w => .error s!"the sketch library gives a state {w.quote} that IDEiL does not know"

/-- The kind of a word of the entry point. -/
def kindOf : String → Except String CadEntityKind
  | "point" => .ok .point
  | "line" => .ok .line
  | "segment" => .ok .segment
  | "circle" => .ok .circle
  | "arc" => .ok .arc
  | w => .error s!"the sketch library gives an entity {w.quote} that IDEiL does not know"

/-- The answer of the protocol from the entry point's JSON text `json`, with the offsets as
positions in `lf`, the document's text with its line endings made LF. -/
def sketchOf (version : Nat) (decl : Name) (lf json : String) : Except String CadSketchData := do
  let raw : RawSketch ← fromJson? (← Json.parse json)
  let spans := raw.entities.flatMap (fun e => e.range?.toArray ++ e.marked?.toArray) ++
    raw.constraints.flatMap (fun c => c.range?.toArray ++ c.dimension?.toArray) ++
    raw.places.flatMap (fun p => p.range?.toArray ++ p.x?.toArray ++ p.y?.toArray) ++
    raw.plane?.toArray
  let pos := positions lf (spans.flatMap fun (a, b) => #[a, b])
  let range := fun (r? : Option (Nat × Nat)) => do
    let (a, b) ← r?
    guard (a ≤ b)
    return (⟨← pos[a]?, ← pos[b]?⟩ : Range)
  let entities ← raw.entities.mapM fun e => return {
    kind := ← kindOf e.kind, name := e.name, var := e.var, points := e.points, ccw := e.ccw
    state := ← stateOf e.state, range? := range e.range?,
    construction := e.construction, marked? := range e.marked?
    taken := e.taken }
  let constraints ← raw.constraints.mapM fun c => return {
    text := c.text, entities := c.entities, state := ← stateOf c.state, repeats := c.repeats
    range? := range c.range?, dimension? := range c.dimension? }
  let places := raw.places.map fun p =>
    { point := p.point, range? := range p.range?, x? := range p.x?, y? := range p.y? }
  return { version, decl, entities, constraints, places, values := raw.values
           freedom := raw.freedom, refusal := raw.refusal
           exact := raw.exact, insert? := raw.insert?, outlines := raw.outlines
           opens := raw.opens, crossed := raw.crossed, keep := raw.keep
           frame := raw.frame?.getD #[]
           plane? := range raw.plane? }

/-- The type of `SketchView.View.defined`: `Environment → Options → Array (Option Elab.InfoTree) →
Name → BaseIO (Except String String)`. -/
def definedType : Expr :=
  let optionT (a : Expr) : Expr := mkApp (.const ``Option [.zero]) a
  arrowT (tc ``Environment) <| arrowT (tc ``Options) <|
    arrowT (arrayT (optionT (tc ``Elab.InfoTree))) <| arrowT (tc ``Name) <|
      baseIOT (exceptT (tc ``String))

/-- The answer to `Req.cadSketch version decl`, for the sketch of a `#sketch` command or for a
definition of the document that is a sketch. -/
def sketchAt (eng : Engine) (doc : Doc) (version : Nat) (decl : Name) : IO Resp := do
  match ← elabAt eng doc version with
  | .error e => return .error e
  | .ok (r, text) =>
    let env := r.finalEnv
    if !((recorded env).toOption.getD #[]).any (·.1 == decl) then
      match evalEntry (Environment → Options → Array (Option Elab.InfoTree) → Name →
          BaseIO (Except String String)) env `SketchView.View.defined definedType with
      | .error e => return .error e
      | .ok f =>
        let json ← f env {} (r.commands.map (·.tree?)) decl
        return match json.bind (sketchOf version decl text.crlfToLf) with
          | .ok d => .cadSketch d
          | .error e => .error e
    let r := do
      let f ← evalEntry (Environment → Options → Name → Except String String) env
        `SketchView.View.data dataType
      sketchOf version decl text.crlfToLf (← f env {} decl)
    return match r with | .ok d => .cadSketch d | .error e => .error e

/-- The drag `drag` of the sketch `decl` at `version` before its first move. -/
def beginDrag (eng : Engine) (doc : Doc) (version : Nat) (decl : Name) (drag : Nat) :
    IO (Except String Drag) := do
  match ← envAt eng doc version with
  | .error e => return .error e
  | .ok (env, _) => return do
    let f ← evalEntry (Environment → Options → Name → Except String (Array Float × Move)) env
      `SketchView.View.drag dragType
    let (values, move) ← f env {} decl
    return { version, decl, drag, serial := 0, values, move }

/-- The answer to a move that a newer one overtook. -/
def overtaken : String := "a newer move of the point overtook this one"

/-- The answer to `Req.cadDrag version decl name serial point x y`. -/
def dragAt (kept : Kept) (eng : Engine) (doc : Doc) (version : Nat) (decl : Name)
    (name serial point : Nat) (x y : UInt64) : IO Resp := do
  let mine ← kept.asked.modifyGet fun n => (n + 1, n + 1)
  kept.drag.atomically do
    if (← kept.asked.get) != mine then return .error overtaken
    let mut drag? ← get
    unless drag?.any (·.goesOn version decl name serial) do
      match ← beginDrag eng doc version decl name with
      | .error e => set (none : Option Drag); return .error e
      | .ok d => drag? := some d
    let some drag := drag? | return .error (notReady version)
    match drag.move drag.values point (.ofBits x) (.ofBits y) with
    | .error e => set (some { drag with serial }); return .error e
    | .ok (values, note) =>
      set (some { drag with values, serial })
      return .cadDrag serial (values.map Float.toBits) note

/-- The handler of `Req.cadSketch` and `Req.cadDrag`, `none` for any other request. -/
def answer (kept : Kept) (eng : Engine) (doc : Doc) : Req → Option (IO Resp)
  | .cadSketch v decl => some (sketchAt eng doc v decl)
  | .cadDrag v decl name serial point x y => some (dragAt kept eng doc v decl name serial point x y)
  | _ => none

end Ideil.Engine.SketchAnswer
