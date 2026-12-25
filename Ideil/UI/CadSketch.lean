/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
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
  /-- The outlines, when the edges are closed outlines: for each one its edges in order, as the
  place in `entities` and whether the outline goes from the start of the entity to its stop. A place
  in an odd number of outlines is in a region of the profile. -/
  outlines : Array (Array (Nat × Bool)) := #[]
  deriving Inhabited

instance : BEq SketchData where
  beq a b := a.version == b.version && a.decl == b.decl && a.entities == b.entities &&
    a.constraints == b.constraints && a.places == b.places &&
    a.values.data == b.values.data && a.freedom == b.freedom &&
    a.refusal == b.refusal && a.exact == b.exact && a.insert? == b.insert? &&
    a.outlines == b.outlines

instance : Repr SketchData :=
  ⟨fun s _ => s!"<sketch {s.decl} v{s.version} of {s.entities.size} entities>"⟩

/-- What a drag needs to write the numbers of each move into the source, and to take them out: the
document and the sketch as they were at the press. Each move takes back the change of the one before
it and makes its own from the text of the press, so that a drag is one undo step and its ranges are
never old. -/
structure SketchHold where
  /-- The point that the press took. -/
  point : Nat := 0
  /-- Where it was pressed, in window points. -/
  from_ : Float × Float := (0, 0)
  /-- The lines of the document. -/
  lines : Array String := #[]
  /-- The sketch. -/
  data : SketchData := {}
  /-- The tabs of the document (`EditorDoc.uid`) with their edit generation after the last change
  that the drag made, or at the press. Another generation means that something else changed the
  text. -/
  tabs : Array (Nat × Nat) := #[]
  /-- True once the drag changed the text. -/
  wrote : Bool := false
  /-- True once the button is up: the drag ends with the answer to its last move. -/
  released : Bool := false
  deriving Inhabited

/-- Sketch mode of a CAD view. -/
structure SketchPane where
  /-- The sketch shown, `none` outside sketch mode. -/
  data? : Option SketchData := none
  /-- The tool. -/
  tool : SketchTool := .select
  /-- The points placed so far by the tool, in the sketch's plane. -/
  draft : Array (Float × Float) := #[]
  /-- The entities selected. -/
  picked : Array Nat := #[]
  /-- The point being dragged, with the number of the last move made. -/
  drag? : Option (Nat × Nat) := none
  /-- Where the pointer last took the dragged point, in the sketch's plane. -/
  dragAt : Float × Float := (0, 0)
  /-- The number of the last move that was answered. A larger number in `drag?` is still to be
  asked. -/
  dragged : Nat := 0
  /-- What the drag began with, from the press to its end. -/
  hold? : Option SketchHold := none
  /-- The entities under the pointer, or those of the constraint whose row is. -/
  pointed : Array Nat := #[]
  /-- The button of the row of tools under the pointer (`Ideil.UI.SketchBar`). -/
  barAt : Option Nat := none
  /-- The place of the pointer, for the line that a tool is drawing. -/
  pointer? : Option (Float × Float) := none
  /-- Take each new text of the document at once, not after a pause: set while a drag writes its
  numbers into the source. -/
  live : Bool := false
  /-- What the view says of the last gesture, in its own words, visible-safe. -/
  note : String := ""
  deriving Inhabited

end Ideil.UI.Cad
