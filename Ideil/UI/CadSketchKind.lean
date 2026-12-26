/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
/-!
# The kinds of things in a sketch

The entities, the constraints and the tools of a sketch, as the commands name them
(`Ideil.UI.Command`). This module imports nothing, so that the list of commands can import it.

## Main definitions

* `Ideil.UI.Cad.EntityKind`, `Ideil.UI.Cad.ConstraintKind`, `Ideil.UI.Cad.SketchTool`.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.UI.Cad

/-- The kind of an entity of a sketch. -/
inductive EntityKind where
  /-- A point. -/
  | point
  /-- A line without ends. -/
  | line
  /-- The part of a line between two points. -/
  | segment
  /-- A whole circle. -/
  | circle
  /-- A part of a circle. -/
  | arc
  deriving Repr, BEq, Inhabited

/-- Every kind of entity. -/
def EntityKind.all : Array EntityKind := #[.point, .line, .segment, .circle, .arc]

/-- The name of the kind, as the commands and the status show it. -/
def EntityKind.word : EntityKind → String
  | .point => "Point"
  | .line => "Line"
  | .segment => "Segment"
  | .circle => "Circle"
  | .arc => "Arc"

/-- The constraints that a user can add from the view. -/
inductive ConstraintKind where
  /-- A point stays at its place. -/
  | fix
  /-- Two points are one. -/
  | coincident
  /-- The distance of two points. -/
  | distance
  /-- The distance of a point from a line. -/
  | distanceTo
  /-- The radius of a circle or an arc. -/
  | radius
  /-- The angle between two lines. -/
  | angle
  /-- Two lines are parallel. -/
  | parallel
  /-- Two lines meet at a right angle. -/
  | perpendicular
  /-- A line runs along the first axis. -/
  | horizontal
  /-- A line runs along the second axis. -/
  | vertical
  /-- Two segments have one length. -/
  | equalLength
  /-- Two circles have one radius. -/
  | equalRadius
  /-- A point lies on a line. -/
  | onLine
  /-- A point lies on a circle. -/
  | onCircle
  /-- A line touches a circle. -/
  | tangent
  /-- Two circles touch. -/
  | touches
  deriving Repr, BEq, Inhabited

/-- Every kind of constraint. -/
def ConstraintKind.all : Array ConstraintKind :=
  #[.fix, .coincident, .distance, .distanceTo, .radius, .angle, .parallel, .perpendicular,
    .horizontal, .vertical, .equalLength, .equalRadius, .onLine, .onCircle, .tangent, .touches]

/-- The name of the kind, as the commands and the status show it. -/
def ConstraintKind.word : ConstraintKind → String
  | .fix => "Fix"
  | .coincident => "Coincident"
  | .distance => "Distance"
  | .distanceTo => "Distance to Line"
  | .radius => "Radius"
  | .angle => "Angle"
  | .parallel => "Parallel"
  | .perpendicular => "Perpendicular"
  | .horizontal => "Horizontal"
  | .vertical => "Vertical"
  | .equalLength => "Equal Length"
  | .equalRadius => "Equal Radius"
  | .onLine => "Point on Line"
  | .onCircle => "Point on Circle"
  | .tangent => "Tangent"
  | .touches => "Circles Touch"

/-- What a left press does in a sketch. -/
inductive SketchTool where
  /-- Select, and drag points. -/
  | select
  /-- Place a new entity. -/
  | draw (k : EntityKind)
  /-- Place segments, each from the end of the one before it. -/
  | run
  /-- Place an arc by its start, its end and a place between them. -/
  | arc3
  /-- Place four segments by two opposite corners. -/
  | rectangle
  /-- Place four segments by the centre of their rectangle and a corner. -/
  | centreRectangle
  /-- Take an edge of the part that the sketch lies on. -/
  | take
  deriving Repr, BEq, Inhabited

/-- True for a tool that goes on from the end of the chain drawn last. -/
def SketchTool.chains : SketchTool → Bool
  | .run | .arc3 => true
  | _ => false

end Ideil.UI.Cad
