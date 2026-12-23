/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import CadView

/-!
# Refusals at the boundary of a solid

An unbounded ingredient can occur in a bounded recipe. The first twelve commands give unclosed
parts, invalid shapes or an unsupported operation, except the fifth, a quarter of a cone. The later
commands compare operations that leave a part open with a cut that supplies the missing end.
The last ones have a recipe with a mark, and terms that take the mark off or write one.
-/

open LeanKernel Solid set_option cad.bounds false

namespace BoundaryChecks

def o := vec 0 0 0
def x := vec 1 0 0
def y := vec 0 1 0
def z := vec 0 0 1

/-- Three lower bounds, with no upper bounds. -/
def octant := prim [(.plane (-x) 0, false), (.plane (-y) 0, false), (.plane (-z) 0, false)] none

/-- A triangle of no thickness in the plane of the x and z axes. What it sweeps has a volume. -/
def flat := prim [(.plane y 0, false), (.plane (-y) 0, false), (.plane (-x) 0, false),
  (.plane (-z) 0, false), (.plane (vec 1 0 1) 1, false)] (some ⟨(0, 0, 0), (1, 0, 1)⟩)

#cad halfSpace x 0
#cad octant.slid (vec 1 1 1)
#cad octant.spin (vec 10 0 0) z
#cad octant.turn (vec 10 0 0) z (1, 0) (0, 1)
#cad flat.turn o z (1, 0) (0, 1)
#cad extrude [(0, 0), (2, 2), (2, 0), (0, 1)] 0 1
#cad revolve [(-1, 0), (1, 0), (1, 1), (-1, 1)]
#cad prim [(.spun o z ⟨0, 0, 0, 0, 0, 1⟩, false)] none
#cad revolvePath (0, -1) [.bend (2, 0) (1/4) (0, 1), .to (0, -1)]
#cad hull [o, z]
#cad halfSpace x 0 ∪ ball o 1
#cad (block (vec (-2) (-2) (-2)) (vec 2 2 2) \ ball o 1).edited fun s =>
  match s with
  | .plane .. => .ok none
  | _ => .ok (some s)

/-- The block supplies a second end at height ten. -/
def capped : Res Solid := do
  let cup ← boxed [(.cyl o z 1, false), (.plane (-z) 0, false)]
  return cup ∩ block (vec (-2) (-2) 0) (vec 2 2 10)

#cad capped

/-- Names preserve the recipe. A rounded or approximate input limits the whole report. -/
def piece := (block o (vec 1 2 3)).tagged "stock"

#cad piece
#cad piece.withMark .rounded
#cad piece.withMark .approximate

/-- A block turned by an angle that leancad rounds, so its recipe has a mark. -/
def tilted : Res Solid := (block o (vec 1 2 3)).turnedBy (.ofDegrees 20)

-- a term can take the mark off, or write one itself: the values stay approximate, since the angle
-- comes from a function that rounds it
#cad tilted
#cad return (← tilted).bare
#cad return (← tilted).peeled.2
#cad do match ← tilted with
  | .note _ s => return s
  | s => return s
#cad (block o (vec 1 2 3)).turnedBy { Angle.ofDegrees 20 with mark := .exact }
#cad (block o (vec 1 2 3)).turnedBy ⟨(degrees 20).1, (degrees 20).2, .exact⟩

end BoundaryChecks
