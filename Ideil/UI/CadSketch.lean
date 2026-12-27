/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.Core.Undo
import Ideil.UI.CadCamera
import Ideil.UI.CadColor
import Ideil.UI.CadSketchKind

/-!
# A sketch in a CAD view

The CAD worker sends a sketch of the document as entities, constraints and numbers (`SketchData`).
The source text is the only record of a sketch: the view keeps what it draws and what the user is
about to do (`SketchPane`).

## Main definitions

* `Ideil.UI.Cad.SketchEntity`, `Ideil.UI.Cad.SketchConstraint`, `Ideil.UI.Cad.SketchData`.
* `Ideil.UI.Cad.SketchPane`: sketch mode of a view.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.UI.Cad

/-- An entity of a sketch as the view draws it. -/
structure SketchEntity where
  /-- Its kind. -/
  kind : EntityKind := .point
  /-- Its name in the source, visible-safe. -/
  name : String := ""
  /-- The variable that its statement binds, for a new statement about it; empty when there is
  none. -/
  var : String := ""
  /-- The places of its points: none for a point; two ends; a centre; a centre, start and end. -/
  points : Array Nat := #[]
  /-- For an arc: true when it runs counter-clockwise. -/
  ccw : Bool := true
  /-- Its state. -/
  state : SketchState := .free
  /-- The statement that makes it. -/
  range? : Option ((Nat × Nat) × (Nat × Nat)) := none
  /-- True for a segment, a circle or an arc that is marked as construction. -/
  construction : Bool := false
  /-- The statement that marks it. -/
  marked? : Option ((Nat × Nat) × (Nat × Nat)) := none
  /-- True for an entity that is taken from the part that the sketch lies on. -/
  taken : Bool := false
  deriving Repr, BEq, Inhabited

/-- A constraint of a sketch as the view shows it. -/
structure SketchConstraint where
  /-- What it says, in the solver's words, visible-safe. -/
  text : String := ""
  /-- The entities it is about. -/
  entities : Array Nat := #[]
  /-- Its state. -/
  state : SketchState := .fixed
  /-- True when it repeats what the others fix. -/
  repeats : Bool := false
  /-- The statement. -/
  range? : Option ((Nat × Nat) × (Nat × Nat)) := none
  /-- The number in it that a user may change. -/
  dimension? : Option ((Nat × Nat) × (Nat × Nat)) := none
  deriving Repr, BEq, Inhabited

/-- A `place` statement of a sketch. -/
structure SketchPlace where
  /-- The place of its point in `SketchData.entities`. -/
  point : Nat := 0
  /-- The statement. -/
  range? : Option ((Nat × Nat) × (Nat × Nat)) := none
  /-- Its first number, when both are written out. -/
  x? : Option ((Nat × Nat) × (Nat × Nat)) := none
  /-- Its second number, when both are written out. -/
  y? : Option ((Nat × Nat) × (Nat × Nat)) := none
  deriving Repr, BEq, Inhabited

/-- The plane of a sketch in space: the place `(x, y)` of the sketch is at `o + x i + y j`, and `k`
is the side that an extrusion goes to. -/
structure Frame where
  /-- The origin. -/
  o : Vec3 := ⟨0, 0, 0⟩
  /-- The first direction. -/
  i : Vec3 := ⟨1, 0, 0⟩
  /-- The second direction. -/
  j : Vec3 := ⟨0, 1, 0⟩
  /-- The normal. -/
  k : Vec3 := ⟨0, 0, 1⟩
  deriving Repr, Inhabited

instance : BEq Frame where
  beq a b := V.same a.o b.o && V.same a.i b.i && V.same a.j b.j && V.same a.k b.k

namespace Frame

/-- The frame of twelve binary64 words. -/
def ofBits? (b : Array UInt64) : Option Frame :=
  let v (n : Nat) : Vec3 := ⟨.ofBits b[n]!, .ofBits b[n + 1]!, .ofBits b[n + 2]!⟩
  if b.size == 12 then some ⟨v 0, v 3, v 6, v 9⟩ else none

/-- The place of `p` of the sketch in space. -/
def point (f : Frame) (p : Float × Float) : Vec3 :=
  V.add f.o (V.add (V.smul p.1 f.i) (V.smul p.2 f.j))

/-- The place of the sketch that lies under the point `q` of space, seen along the normal. -/
def under (f : Frame) (q : Vec3) : Float × Float :=
  (V.dot (V.sub q f.o) f.i, V.dot (V.sub q f.o) f.j)

end Frame

/-- A sketch of the document. -/
structure SketchData where
  /-- The version of the document. -/
  version : Nat := 0
  /-- The definition of its `#sketch` command. -/
  decl : Lean.Name := .anonymous
  /-- The entities in the order of the source. -/
  entities : Array SketchEntity := #[]
  /-- The constraints in the order of the source. -/
  constraints : Array SketchConstraint := #[]
  /-- The places in the order of the source. -/
  places : Array SketchPlace := #[]
  /-- The numbers in the order of `Sketch.Numeric.layout`: two a point, one a radius. -/
  values : FloatArray := .empty
  /-- Degrees of freedom left. -/
  freedom : Int := 0
  /-- The solver's sentence when it refuses, visible-safe; empty when it solves. -/
  refusal : String := ""
  /-- True when the values come from the exact solver, false for a numeric fit. -/
  exact : Bool := false
  /-- Where a new entity and a new constraint are written (line, and the column of the
  indentation); `none` when the sketch is not a `sketch do` block of this file. -/
  insert? : Option (Nat × Nat × Nat) := none
  /-- The closed outlines: for each one its edges in order, as the place in `entities` and whether
  the outline goes from the start of the entity to its stop. A place in an odd number of outlines is
  in a region of the profile. -/
  outlines : Array (Array (Nat × Bool)) := #[]
  /-- The chains of edges that do not close, in the same form. -/
  opens : Array (Array (Nat × Bool)) := #[]
  /-- Why the edges make no profile, visible-safe, when the sketch is solved and they make none. -/
  crossed : String := ""
  /-- The choices that keep the sketch as it is drawn, when the constraints leave several positions:
  the word of each in the source, and its points as places in `entities`. -/
  keep : Array (String × Array Nat) := #[]
  /-- The plane in space, `z = 0` when it is not known. -/
  frame : Frame := {}
  /-- True when the plane is known. -/
  placed : Bool := true
  /-- The plane where the source writes it. -/
  plane? : Option ((Nat × Nat) × (Nat × Nat)) := none
  deriving Inhabited

instance : BEq SketchData where
  beq a b := a.version == b.version && a.decl == b.decl && a.entities == b.entities &&
    a.constraints == b.constraints && a.places == b.places &&
    a.values.data == b.values.data && a.freedom == b.freedom &&
    a.refusal == b.refusal && a.exact == b.exact && a.insert? == b.insert? &&
    a.outlines == b.outlines && a.opens == b.opens && a.crossed == b.crossed && a.keep == b.keep &&
    a.frame == b.frame && a.placed == b.placed && a.plane? == b.plane?

instance : Repr SketchData :=
  ⟨fun s _ => s!"<sketch {s.decl} v{s.version} of {s.entities.size} entities>"⟩

/-- The numbers of the moves of dragged points in a view. A number is given once in the life of the
view, so an answer names the move that asked for it, and with it the drag. -/
structure MoveCount where
  /-- The number of the last move. -/
  given : Nat := 0
  /-- The number of the last move before this drag. It names the drag for the worker. -/
  before : Nat := 0
  /-- The last number that no answer is taken for any more. -/
  settled : Nat := 0
  deriving Repr, BEq, Inhabited

namespace MoveCount

/-- A drag begins: no answer to an earlier move is taken from here on. -/
def begin (m : MoveCount) : MoveCount :=
  { m with before := m.given, settled := m.given }

/-- The pointer moved: the move has the next number. -/
def next (m : MoveCount) : MoveCount := { m with given := m.given + 1 }

/-- True when the answer to the move `k` is taken: it is a move of this drag, and neither it nor a
later one was answered. -/
def takes (m : MoveCount) (k : Nat) : Bool := m.settled < k && k ≤ m.given

/-- The move `k` was answered. -/
def took (m : MoveCount) (k : Nat) : MoveCount := { m with settled := max m.settled k }

/-- True while the last move has no answer. -/
def waits (m : MoveCount) : Bool := m.settled < m.given

end MoveCount

/-- The part of a text tab that belongs to a drag. The arrays and history share their storage
with the tab at the press. In particular a save during the drag remains the latest save. -/
structure DragBase where
  /-- The tab and its incarnation at the press. -/
  key : Nat × Nat
  /-- The original lines and caret. -/
  buf : Ideil.Core.Buffer
  /-- The caret of a selected row. -/
  parked? : Option Ideil.Core.Pos
  /-- The original physical line breaks. -/
  ends : Ideil.Core.Endings
  /-- The history at the press with the typing group closed. -/
  undo : Ideil.Core.Undo

/-- An edit of a drag has the same sources throughout. It advances its expected generations
only after a successful edit of all the tabs. -/
structure DragText where
  /-- The tabs, incarnations and edit generations after the last accepted move. -/
  tabs : Array (Nat × Nat × Nat) := #[]
  /-- The original contents and history of each source tab. -/
  bases : Array DragBase := #[]
  deriving Inhabited

/-- What a drag needs to write the numbers of each move into the source, and to take them out: the
document and the sketch as they were at the press. Each move makes its own
change from the text of the press, so that a drag is one undo step and its ranges are
never old. -/
structure SketchHold extends DragText where
  /-- The point that the press took. -/
  point : Nat := 0
  /-- Where it was pressed, in window points. -/
  from_ : Float × Float := (0, 0)
  /-- The lines of the document. -/
  lines : Array String := #[]
  /-- The sketch. -/
  data : SketchData := {}
  /-- True once the button is up: the drag ends with the answer to its last move. -/
  released : Bool := false
  deriving Inhabited

/-- Sketch mode of a CAD view. -/
structure SketchPane where
  /-- The sketch shown, `none` outside sketch mode. -/
  data? : Option SketchData := none
  /-- True when the numbers of `data?` are the worker's answer to a move of a drag. The text can
  have others: it has rounded ones, and a move can end without being written. -/
  moved : Bool := false
  /-- The tool. -/
  tool : SketchTool := .select
  /-- The points placed so far by the tool, in the sketch's plane. -/
  draft : Array (Float × Float) := #[]
  /-- The end of the chain drawn last, from which the next segment or arc goes on. -/
  chain? : Option (Float × Float) := none
  /-- The entities selected. -/
  picked : Array Nat := #[]
  /-- The constraint selected, as a place in `SketchData.constraints`: by its row in the list or by
  its number in the picture. No entity is selected with it, so what a command deletes or changes is
  the constraint alone. -/
  rule? : Option Nat := none
  /-- The point being dragged, once the pointer moved. -/
  drag? : Option Nat := none
  /-- Where the pointer last took the dragged point, in the sketch's plane. -/
  dragAt : Float × Float := (0, 0)
  /-- What the drag began with, from the press to its end. -/
  hold? : Option SketchHold := none
  /-- The entities under the pointer, or those of the constraint whose row or number is. -/
  pointed : Array Nat := #[]
  /-- True while a form takes an axis of the sketch: the camera then has the origin in view. -/
  axes : Bool := false
  /-- The axis of the sketch under the pointer, `X` or `Y`, while a form takes one. -/
  axisAt? : Option String := none
  /-- The constraint whose row or number is under the pointer. -/
  ruleAt? : Option Nat := none
  /-- The button of the row of tools under the pointer (`Ideil.UI.SketchBar`). -/
  barAt : Option Nat := none
  /-- The place of the pointer, for the line that a tool is drawing. -/
  pointer? : Option (Float × Float) := none
  /-- Take each new text of the document at once, not after a pause: set while a drag writes its
  numbers into the source. -/
  live : Bool := false
  /-- The part's camera and whether the user moved it, restored on leaving the sketch. -/
  before? : Option (Camera × Bool) := none
  /-- The text above the sketch, as a hash. -/
  above : UInt64 := 0
  /-- The same when the part behind the sketch came: another text can give another part. -/
  behind? : Option UInt64 := none
  /-- True after a constraint or a number was written in the view, until the answer to it: the
  choices that keep the drawing (`SketchData.keep`) are then written too. -/
  settling : Bool := false
  /-- What the view says of the last gesture, in its own words, visible-safe. -/
  note : String := ""
  deriving Inhabited

/-- True when the numbers shown are those of a drag that is over. The sketch is then read again, and
no command takes a number from it. -/
def SketchPane.leftover (p : SketchPane) : Bool := p.moved && p.hold?.isNone

/-- True when the place `k` holds the same constraint in `a` and in `b`. -/
def SketchData.sameRule (a b : SketchData) (k : Nat) : Bool :=
  match a.constraints[k]?, b.constraints[k]? with
  | some x, some y => x.text == y.text && x.entities == y.entities
  | _, _ => false

/-- True when the place `i` holds the same entity in `a` and in `b`. -/
def SketchData.sameEntity (a b : SketchData) (i : Nat) : Bool :=
  match a.entities[i]?, b.entities[i]? with
  | some x, some y => x.kind == y.kind && x.name == y.name
  | _, _ => false

/-- The pane with the sketch `d`. The selection goes by places, so in another reading of the sketch
only that part of it stays whose places hold what they held: a deletion never takes something else
than what was selected. -/
def SketchPane.reading (p : SketchPane) (d : SketchData) : SketchPane :=
  let p := { p with moved := false }
  match p.data? with
  | some o =>
    if o.decl != d.decl then
      { p with data? := some d, picked := #[], pointed := #[], rule? := none, ruleAt? := none }
    else
      { p with
        data? := some d
        picked := p.picked.filter (o.sameEntity d)
        pointed := p.pointed.filter (o.sameEntity d)
        rule? := p.rule?.filter (o.sameRule d)
        ruleAt? := p.ruleAt?.filter (o.sameRule d) }
  | none => { p with data? := some d }

end Ideil.UI.Cad
