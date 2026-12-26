/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Sketch.Model

/-!
# Writing a sketch

A small way to write a sketch as Lean source: each entity is added by a function that returns a
typed reference to it, so that constraints and choices name entities by Lean variables instead of
by their places in a list. The result is an ordinary `Sketch` value.

```
open Sketch.Build in
def triangle : Sketch := sketch do
  let a ← point "A"
  let b ← point "B"
  let c ← point "C"
  let ab ← segment "AB" a b
  let _ ← segment "BC" b c
  let _ ← segment "CA" c a
  fix a 0 0
  horizontal ab
  distance a b 5
  distance b c 3
  distance c a 4
  east b a
  north c a
```

## Main definitions

* `Sketch.Build`: a sketch being written.
* `Sketch.Build.sketch`: the sketch that a `Build` writes, with its plane.
-/

namespace Sketch

open LeanKernel

/-- A reference to a point of a sketch being written. -/
structure Pt where
  /-- Its place among the entities. -/
  id : Nat
deriving Repr, Inhabited, DecidableEq

/-- A reference to a line or a segment of a sketch being written. -/
structure Straight where
  /-- Its place among the entities. -/
  id : Nat
deriving Repr, Inhabited, DecidableEq

/-- A reference to a circle or an arc of a sketch being written. -/
structure Round where
  /-- Its place among the entities. -/
  id : Nat
deriving Repr, Inhabited, DecidableEq

/-- A sketch being written, one entity, constraint or choice at a time. -/
abbrev Build := StateM Sketch

namespace Build

/-- The sketch that `b` writes, from an empty one in the plane `plane`. -/
def sketch (b : Build Unit) (plane : Plane := .xy) : Sketch :=
  (b.run { entities := [], constraints := [], plane }).2

/-- Adds an entity and gives its place. -/
def entity (e : Entity) : Build Nat :=
  modifyGet fun s => (s.entities.length, { s with entities := s.entities ++ [e] })

/-- Adds a constraint. -/
def constrain (c : Constraint) : Build Unit :=
  modify fun s => { s with constraints := s.constraints ++ [c] }

/-- Adds a choice. -/
def choose (c : Choice) : Build Unit := modify fun s => { s with choices := s.choices ++ [c] }

/-- The point `p` goes to `(x, y)` as far as the constraints leave it free (`Sketch.settle`). This
is not a constraint: it never conflicts, and it changes nothing for a point that the constraints
fix. -/
def place (p : Pt) (x y : Surd) : Build Unit :=
  modify fun s => { s with places := s.places ++ [(p.id, x, y)] }

/-- Adds a point. -/
def point (name : String) : Build Pt := return ⟨← entity (.point name)⟩

/-- Adds the segment from `a` to `b`, an edge of a profile (but see `construction`). -/
def segment (name : String) (a b : Pt) : Build Straight :=
  return ⟨← entity (.segment name a.id b.id)⟩

/-- Adds the infinite line through `a` and `b`, which is no edge of a profile. -/
def line (name : String) (a b : Pt) : Build Straight := return ⟨← entity (.line name a.id b.id)⟩

/-- Adds the circle about `c`, an outline of its own or a hole in another (but see
`construction`). -/
def circle (name : String) (c : Pt) : Build Round := return ⟨← entity (.circle name c.id)⟩

/-- Adds the arc about `c` from `a` to `b`, counter-clockwise unless `ccw` is `false`. -/
def arc (name : String) (c a b : Pt) (ccw : Bool := true) : Build Round :=
  return ⟨← entity (.arc name c.id a.id b.id ccw)⟩

/-- What is drawn: something that can be an edge of a profile. -/
class Drawn (α : Type) where
  /-- Its place among the entities. -/
  entity : α → Nat

instance : Drawn Straight := ⟨Straight.id⟩

instance : Drawn Round := ⟨Round.id⟩

/-- The segment, circle or arc `x` is construction: constraints hold for it like for any other, and
it is no edge of a profile. It can be the line that a profile is revolved about. -/
def construction {α : Type} [Drawn α] (x : α) : Build Unit :=
  modify fun s => { s with construction := s.construction ++ [Drawn.entity x] }

/-- The point `p` is at `(x, y)`. -/
def fix (p : Pt) (x y : Surd) : Build Unit := constrain (.fixed p.id x y)

/-- The points `p` and `q` are at one place. -/
def coincident (p q : Pt) : Build Unit := constrain (.coincident p.id q.id)

/-- The distance between the points `p` and `q` is `d`. -/
def distance (p q : Pt) (d : Surd) : Build Unit := constrain (.distance p.id q.id d)

/-- The distance from the point `p` to the whole line through `l` is `d`. -/
def distanceTo (p : Pt) (l : Straight) (d : Surd) : Build Unit := constrain (.distance p.id l.id d)

/-- The whole lines through `ls` lie at one distance from the point `c`, and `d` is twice that
distance. Two parallel lines on both sides of `c` are then `d` apart with `c` in the middle, and the
four sides of a square about `c` are `d` long. The choices say on which side of `c` each line
lies. -/
def across (c : Pt) (ls : List Straight) (d : Surd) : Build Unit :=
  ls.forM fun l => distanceTo c l (d / 2)

/-- The radius of `o` is `r`. -/
def radius (o : Round) (r : Surd) : Build Unit := constrain (.radius o.id r)

/-- The direction of `m` is that of `l` turned counter-clockwise by `degrees`. -/
def angle (l m : Straight) (degrees : Rat) : Build Unit := constrain (.angle l.id m.id degrees)

/-- `l` and `m` are parallel. -/
def parallel (l m : Straight) : Build Unit := constrain (.parallel l.id m.id)

/-- `l` and `m` are perpendicular. -/
def perpendicular (l m : Straight) : Build Unit := constrain (.perpendicular l.id m.id)

/-- `l` is horizontal. -/
def horizontal (l : Straight) : Build Unit := constrain (.horizontal l.id)

/-- `l` is vertical. -/
def vertical (l : Straight) : Build Unit := constrain (.vertical l.id)

/-- `l` and `m` have one length. -/
def equalLength (l m : Straight) : Build Unit := constrain (.equal l.id m.id)

/-- `o` and `o'` have one radius. -/
def equalRadius (o o' : Round) : Build Unit := constrain (.equal o.id o'.id)

/-- The point `p` lies on the whole line through `l`. -/
def onLine (p : Pt) (l : Straight) : Build Unit := constrain (.onObject p.id l.id)

/-- The point `p` lies on the whole circle of `o`. -/
def onCircle (p : Pt) (o : Round) : Build Unit := constrain (.onObject p.id o.id)

/-- `l` touches `o`. -/
def tangent (l : Straight) (o : Round) : Build Unit := constrain (.tangent l.id o.id false)

/-- `o` and `o'` touch, from outside, or from inside when `inner`. -/
def touches (o o' : Round) (inner : Bool := false) : Build Unit :=
  constrain (.tangent o.id o'.id inner)

/-- The point `p` is to the left of the directed line from `a` to `b`. -/
def left (p a b : Pt) : Build Unit := choose (.left p.id a.id b.id)

/-- The point `p` is to the right of the directed line from `a` to `b`. -/
def right (p a b : Pt) : Build Unit := choose (.right p.id a.id b.id)

/-- Seen from `a`, the point `p` is on the side of `b`. -/
def ahead (p a b : Pt) : Build Unit := choose (.ahead p.id a.id b.id)

/-- Seen from `a`, the point `p` is on the side away from `b`. -/
def behind (p a b : Pt) : Build Unit := choose (.behind p.id a.id b.id)

/-- The point `p` has a larger `x` than `a`. -/
def east (p a : Pt) : Build Unit := choose (.east p.id a.id)

/-- The point `p` has a smaller `x` than `a`. -/
def west (p a : Pt) : Build Unit := choose (.west p.id a.id)

/-- The point `p` has a larger `y` than `a`. -/
def north (p a : Pt) : Build Unit := choose (.north p.id a.id)

/-- The point `p` has a smaller `y` than `a`. -/
def south (p a : Pt) : Build Unit := choose (.south p.id a.id)

end Build

end Sketch
