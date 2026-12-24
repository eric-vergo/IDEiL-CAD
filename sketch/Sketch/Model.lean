/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import LeanKernel.Ops
import Sketch.Plane

/-!
# The sketch model

A sketch is a list of entities (points, lines, segments, circles and arcs), a list of constraints
between them, a list of choices and a list of places. A choice says which of the positions that a
construction gives is meant, as a sign that the solved sketch must have. A place says where a point
goes as far as the constraints leave it free. The sketch lies in a plane (`Sketch.Plane`). Each entity is referred to by its
place in the list, counted from zero; a constraint and a choice refer to entities so. Dimensions
are exact numbers of leancad (`LeanKernel.Surd`): rationals and square roots, nested where
needed. An angle is a rational number of degrees.

The unknowns of a sketch are the two coordinates of each point and the radius of each circle and
arc. A line or a segment is given by its two points. An arc is given by its centre, its start and
its stop point, and the direction in which it turns from the start to the stop; its start and its
stop lie on its circle, which the sketch implies (`Sketch.implied`).

## Main definitions

* `Sketch.Entity`, `Sketch.Constraint`, `Sketch.Choice`: the parts of a sketch.
* `Sketch`: a sketch.
* `Sketch.all`: the constraints written in the sketch, then the ones it implies.
* `Sketch.Refusal`: why the sketcher gives no result, with the entities and constraints concerned.
* `Sketch.fits`: whether a number is in the form for which leancad's exact sign and equality
  are proved.
* `Sketch.malformed`: why a sketch is not well formed, when it is not.
-/

namespace Sketch

open LeanKernel

/-- An entity of a sketch. Its name is for messages only; references are by place in the list. -/
inductive Entity where
  /-- A point, with two unknown coordinates. -/
  | point (name : String)
  /-- The infinite line through the points `a` and `b`, never an edge of a profile. -/
  | line (name : String) (a b : Nat)
  /-- The segment from the point `a` to the point `b`: an edge of a profile, unless it is
  construction (`Sketch.construction`). -/
  | segment (name : String) (a b : Nat)
  /-- The circle about the point `centre`, with an unknown radius: an outline of its own, unless it
  is construction. -/
  | circle (name : String) (centre : Nat)
  /-- The arc about the point `centre` from the point `start` to the point `stop`,
  counter-clockwise when `ccw`, with an unknown radius: an edge of a profile, unless it is
  construction. -/
  | arc (name : String) (centre start stop : Nat) (ccw : Bool)
deriving Repr, Inhabited, DecidableEq

/-- A constraint of a sketch. "Straight" means a line or a segment; "round" means a circle or an
arc. -/
inductive Constraint where
  /-- The point `p` is at `(x, y)`. -/
  | fixed (p : Nat) (x y : Surd)
  /-- The points `p` and `q` are at one place. -/
  | coincident (p q : Nat)
  /-- The distance from the point `p` to `q` is `d`: to the point `q`, or to the whole
  line through the straight entity `q`. -/
  | distance (p q : Nat) (d : Surd)
  /-- The radius of the round entity `o` is `r`. -/
  | radius (o : Nat) (r : Surd)
  /-- The straight entity `m` lies at `degrees` to `l`: the direction of `m` is that of
  `l` turned counter-clockwise by `degrees`, up to a half turn. -/
  | angle (l m : Nat) (degrees : Rat)
  /-- The straight entities `l` and `m` are parallel. -/
  | parallel (l m : Nat)
  /-- The straight entities `l` and `m` are perpendicular. -/
  | perpendicular (l m : Nat)
  /-- The straight entity `l` is horizontal: its two points have one `y`. -/
  | horizontal (l : Nat)
  /-- The straight entity `l` is vertical: its two points have one `x`. -/
  | vertical (l : Nat)
  /-- Two segments or lines have one length, or two round entities have one radius. -/
  | equal (a b : Nat)
  /-- The point `p` lies on the entity `o`: on the whole line through a straight entity, or on
  the whole circle of a round one. -/
  | onObject (p o : Nat)
  /-- The entities `a` and `b` touch: a straight and a round entity, in either order, or two
  round entities, which touch from outside, or from inside when `inner`. -/
  | tangent (a b : Nat) (inner : Bool)
deriving Repr, Inhabited, DecidableEq

/-- A choice: a sign that the solved sketch must have. Where a construction gives two or more
positions for a point, the choices about that point whose other points are already placed pick
one. -/
inductive Choice where
  /-- The point `p` is to the left of the directed line from `a` to `b`. -/
  | left (p a b : Nat)
  /-- The point `p` is to the right of the directed line from `a` to `b`. -/
  | right (p a b : Nat)
  /-- Seen from `a`, the point `p` is on the side of `b`: `(p - a) · (b - a) > 0`. -/
  | ahead (p a b : Nat)
  /-- Seen from `a`, the point `p` is on the side away from `b`: `(p - a) · (b - a) < 0`. -/
  | behind (p a b : Nat)
  /-- The point `p` has a larger `x` than the point `a`. -/
  | east (p a : Nat)
  /-- The point `p` has a smaller `x` than the point `a`. -/
  | west (p a : Nat)
  /-- The point `p` has a larger `y` than the point `a`. -/
  | north (p a : Nat)
  /-- The point `p` has a smaller `y` than the point `a`. -/
  | south (p a : Nat)
deriving Repr, Inhabited, DecidableEq

end Sketch

/-- A sketch: its entities, its constraints, its choices and its places. A sketch is written as Lean
source, as this structure or through `Sketch.Build`. -/
structure Sketch where
  /-- The entities, referred to by their place in this list. -/
  entities : List Sketch.Entity
  /-- The constraints. -/
  constraints : List Sketch.Constraint
  /-- The choices. -/
  choices : List Sketch.Choice := []
  /-- The places: a point with the coordinates it takes as far as the constraints leave it free. A
  place is no constraint. `Sketch.solve`, `Sketch.check` and `Sketch.malformed` do not read it;
  `Sketch.settle` does. -/
  places : List (Nat × LeanKernel.Surd × LeanKernel.Surd) := []
  /-- The segments, arcs and circles that are construction: they take part in the constraints like
  any other and are no edges of a profile. A line is construction without being listed. No solver
  or checker reads this. -/
  construction : List Nat := []
  /-- The plane that the sketch lies in. The solver works in its two coordinates and does not read
  it. -/
  plane : Sketch.Plane := .xy
  /-- How exactly the numbers taken from a part are known (`Sketch.Build.edgeOf`). What is made of
  the sketch is no more exact. -/
  exactness : LeanKernel.Exactness := .exact
  /-- Why something that the sketch takes from a part was not found. Such a sketch is not well
  formed. -/
  missing : List String := []
deriving Repr, Inhabited

namespace Sketch

open LeanKernel

/-- The name of an entity. -/
def Entity.name : Entity → String
  | point n | line n _ _ | segment n _ _ | circle n _ | arc n _ _ _ _ => n

/-- The two points of a straight entity. -/
def Entity.ends? : Entity → Option (Nat × Nat)
  | line _ a b | segment _ a b => some (a, b)
  | _ => none

/-- The centre of a round entity. -/
def Entity.centre? : Entity → Option Nat
  | circle _ c | arc _ c _ _ _ => some c
  | _ => none

/-- Whether an entity is a point. -/
def Entity.isPoint : Entity → Bool
  | point _ => true
  | _ => false

/-- The points of a choice: the point it places first, then the others. -/
def Choice.points : Choice → List Nat
  | left p a b | right p a b | ahead p a b | behind p a b => [p, a, b]
  | east p a | west p a | north p a | south p a => [p, a]

/-- The number of equations of a constraint: two for `fixed` and `coincident`, one for each
other. -/
def Constraint.equations : Constraint → Nat
  | fixed .. | coincident .. => 2
  | _ => 1

/-- The entity at place `i`. -/
def entity? (s : Sketch) (i : Nat) : Option Entity := s.entities[i]?

/-- The name of the entity at place `i`, or `#i` where there is none. -/
def nameOf (s : Sketch) (i : Nat) : String :=
  match s.entity? i with
  | some e => if e.name.isEmpty then s!"#{i}" else e.name
  | none => s!"#{i}"

/-- The constraints that the entities imply: the start and the stop of each arc lie on its
circle. -/
def implied (s : Sketch) : List Constraint :=
  s.entities.zipIdx.flatMap fun (e, i) =>
    match e with
    | .arc _ _ a b _ => [.onObject a i, .onObject b i]
    | _ => []

/-- Every constraint: those written in the sketch, then those it implies. A constraint is referred
to by its place in this list. -/
def all (s : Sketch) : List Constraint := s.constraints ++ s.implied

/-- How a message names a constraint: as it is written, with the names of its entities. -/
def Constraint.describe (s : Sketch) : Constraint → String
  | fixed p x y => s!"{s.nameOf p} at ({x}, {y})"
  | coincident p q => s!"{s.nameOf p} on {s.nameOf q}"
  | distance p q d => s!"distance {s.nameOf p} to {s.nameOf q} = {d}"
  | radius o r => s!"radius of {s.nameOf o} = {r}"
  | angle l m a => s!"angle {s.nameOf l} to {s.nameOf m} = {a}°"
  | parallel l m => s!"{s.nameOf l} parallel to {s.nameOf m}"
  | perpendicular l m => s!"{s.nameOf l} perpendicular to {s.nameOf m}"
  | horizontal l => s!"{s.nameOf l} horizontal"
  | vertical l => s!"{s.nameOf l} vertical"
  | equal a b => s!"{s.nameOf a} equal to {s.nameOf b}"
  | onObject p o => s!"{s.nameOf p} on {s.nameOf o}"
  | tangent a b inner =>
    s!"{s.nameOf a} tangent to {s.nameOf b}{if inner then " (inside)" else ""}"

/-- How a message names the constraint at place `k` of `Sketch.all`; an implied one says so. -/
def describe (s : Sketch) (k : Nat) : String :=
  match s.all[k]? with
  | some c => if k < s.constraints.length then c.describe s else s!"{c.describe s} (implied)"
  | none => s!"constraint #{k}"

/-- How a message names a choice. -/
def Choice.describe (s : Sketch) : Choice → String
  | left p a b => s!"{s.nameOf p} left of {s.nameOf a}→{s.nameOf b}"
  | right p a b => s!"{s.nameOf p} right of {s.nameOf a}→{s.nameOf b}"
  | ahead p a b => s!"{s.nameOf p} ahead of {s.nameOf a} towards {s.nameOf b}"
  | behind p a b => s!"{s.nameOf p} behind {s.nameOf a} away from {s.nameOf b}"
  | east p a => s!"{s.nameOf p} east of {s.nameOf a}"
  | west p a => s!"{s.nameOf p} west of {s.nameOf a}"
  | north p a => s!"{s.nameOf p} north of {s.nameOf a}"
  | south p a => s!"{s.nameOf p} south of {s.nameOf a}"

/-- An unknown of a sketch: the position of a point, or the radius of a round entity. -/
inductive Unknown where
  /-- The two coordinates of the point `p`. -/
  | point (p : Nat)
  /-- The radius of the round entity `o`. -/
  | radius (o : Nat)
deriving Repr, Inhabited, DecidableEq

/-- How a message names an unknown. -/
def Unknown.describe (s : Sketch) : Unknown → String
  | point p => s.nameOf p
  | radius o => s!"radius of {s.nameOf o}"

/-- The kinds of refusal. -/
inductive Refusal.Kind where
  /-- The sketch is not well formed: a reference out of range or to the wrong kind of entity, a
  negative dimension, a number not in the checked form of leancad's exact numbers (`fits`), or
  more entities than the caps allow; or its profile is not a simple closed loop. -/
  | malformed
  /-- Some unknowns are still free. -/
  | underDetermined
  /-- Some constraints are not needed to fix the sketch: each repeats what the others fix, or
  conflicts with it, by the values found or by the directions the others fix. -/
  | overDetermined
  /-- The constraints fix the sketch by their count, but no sequence of the construction steps
  reaches every unknown. -/
  | notConstructible
  /-- A construction step finds no point, or a found value breaks a constraint or a choice: the
  dimensions do not fit together. -/
  | inconsistent
  /-- A construction step finds two or more positions, and the choices do not pick one. -/
  | ambiguous
  /-- A dimension, an angle, a number found, or the numbers a step would start from, are past the
  budget on the size of exact numbers (`Sketch.Budget`). -/
  | tooLarge
  /-- A value has no closed form in square roots (an angle that is not a whole multiple of 3°
  halved any number of times). -/
  | notExact
  /-- The solver's own result breaks a constraint that a step used, and no extra constraint
  conflicts: a fault of the sketcher, never given as a result. -/
  | fault
deriving Repr, Inhabited, DecidableEq

/-- Why the sketcher gives no result: the kind, a message, the unknowns and the constraints (places
in `Sketch.all`) that the message is about. -/
structure Refusal where
  /-- The kind of refusal. -/
  kind : Refusal.Kind
  /-- What a user reads. -/
  message : String
  /-- The unknowns concerned. -/
  unknowns : List Unknown := []
  /-- The constraints concerned, as places in `Sketch.all`. -/
  constraints : List Nat := []
  /-- The degrees of freedom left, counted as unknowns less equations (`underDetermined`). -/
  freedom : Int := 0
deriving Repr, Inhabited

instance : ToString Refusal := ⟨fun r => r.message⟩

/-- The most entities a sketch may have. A sketch is input that the sketcher does not control,
so its size is capped. -/
def maxEntities : Nat := 1024

/-- The most constraints, and the most choices, a sketch may have. -/
def maxConstraints : Nat := 4096

/-- Whether the entity at place `i` is a point. -/
def isPoint (s : Sketch) (i : Nat) : Bool := (s.entity? i).any Entity.isPoint

/-- Whether the entity at place `i` is straight (a line or a segment). -/
def isStraight (s : Sketch) (i : Nat) : Bool := (s.entity? i).any (·.ends?.isSome)

/-- Whether the entity at place `i` is round (a circle or an arc). -/
def isRound (s : Sketch) (i : Nat) : Bool := (s.entity? i).any (·.centre?.isSome)

/-- Why the entity at place `i` is not well formed, when it is not. -/
def entityFault (s : Sketch) (i : Nat) : Entity → Option String
  | .point _ => none
  | .line _ a b | .segment _ a b =>
    if !(s.isPoint a && s.isPoint b) then some s!"{s.nameOf i}: its ends are not both points"
    else if a == b then some s!"{s.nameOf i}: its two ends are one point"
    else none
  | .circle _ c => if s.isPoint c then none else some s!"{s.nameOf i}: its centre is not a point"
  | .arc _ c a b _ =>
    if !(s.isPoint c && s.isPoint a && s.isPoint b) then
      some s!"{s.nameOf i}: its centre, start and stop are not all points"
    else if a == c || b == c then some s!"{s.nameOf i}: an end is its centre"
    else if a == b then some s!"{s.nameOf i}: its start is its stop"
    else none

/-- The square roots written in a number, nested ones included: the `r` of each part
`a + b√r`. -/
def roots : Surd → List Surd
  | .flat _ => []
  | .ext a b r => r :: (roots a ++ roots b ++ roots r)

/-- Whether a number is in the form for which leancad proves that its exact sign and equality
agree with the real numbers (`Surd.Fit` in leancad's proofs): no zero under a root of a flat sum,
and in each part `a + b√r` the number `r` is in this form and above zero, and every root written
in `a` and `b` comes before `√r` in leancad's order (`LeanKernel.Surd.before`). A number such as
`√-1` is not. -/
def fits : Surd → Bool
  | .flat x => x.terms.all (·.1 != 0)
  | .ext a b r =>
    fits a && fits b && fits r && r.sign > 0 && (roots a ++ roots b).all (Surd.before · r)

/-- Why a constraint is not well formed, when it is not. -/
def constraintFault (s : Sketch) (c : Constraint) : Option String :=
  let bad := fun (why : String) => some s!"{c.describe s}: {why}"
  let notReal := "a number not in the checked form of leancad's exact numbers (a root of a \
    number that is not above zero, or roots out of order)"
  match c with
  | .fixed p x y =>
    if !s.isPoint p then bad "not a point"
    else if !(fits x && fits y) then bad notReal else none
  | .coincident p q =>
    if !(s.isPoint p && s.isPoint q) then bad "not two points"
    else if p == q then bad "one point twice" else none
  | .distance p q d =>
    if !s.isPoint p then bad "the first is not a point"
    else if !(s.isPoint q || s.isStraight q) then bad "the second is not a point or straight"
    else if p == q then bad "one point twice"
    else if !fits d then bad notReal
    else if d.sign < 0 then bad "a negative distance" else none
  | .radius o r =>
    if !s.isRound o then bad "not a circle or an arc"
    else if !fits r then bad notReal
    else if r.sign ≤ 0 then bad "a radius that is not above zero" else none
  | .angle l m _ | .parallel l m | .perpendicular l m =>
    if !(s.isStraight l && s.isStraight m) then bad "not two lines or segments"
    else if l == m then bad "one line twice" else none
  | .horizontal l | .vertical l => if s.isStraight l then none else bad "not a line or a segment"
  | .equal a b =>
    if !((s.isStraight a && s.isStraight b) || (s.isRound a && s.isRound b)) then
      bad "not two straight or two round entities"
    else if a == b then bad "one entity twice" else none
  | .onObject p o =>
    if !s.isPoint p then bad "not a point"
    else if !(s.isStraight o || s.isRound o) then bad "not on a line, segment, circle or arc"
    else none
  | .tangent a b _ =>
    if !((s.isStraight a && s.isRound b) || (s.isRound a && s.isStraight b) ||
        (s.isRound a && s.isRound b)) then
      bad "not a straight and a round entity, or two round entities"
    else if a == b then bad "one entity twice" else none

/-- Why a choice is not well formed, when it is not. -/
def choiceFault (s : Sketch) (c : Choice) : Option String :=
  let ps := c.points
  if !ps.all s.isPoint then some s!"{c.describe s}: not all points"
  else if ps.eraseDups.length != ps.length then some s!"{c.describe s}: one point twice"
  else none

/-- Why a sketch is not well formed, when it is not: the first fault found. -/
def malformed (s : Sketch) : Option String :=
  if let why :: _ := s.missing then some why
  else if s.entities.length > maxEntities then
    some s!"{s.entities.length} entities, above the cap of {maxEntities}"
  else if s.constraints.length > maxConstraints then
    some s!"{s.constraints.length} constraints, above the cap of {maxConstraints}"
  else if s.choices.length > maxConstraints then
    some s!"{s.choices.length} choices, above the cap of {maxConstraints}"
  else
    (s.entities.zipIdx.findSome? fun (e, i) => s.entityFault i e).orElse fun _ =>
      (s.constraints.findSome? s.constraintFault).orElse fun _ =>
        s.choices.findSome? s.choiceFault

/-- The unknowns that a constraint is about: the points it names, the points of the straight
entities it names, and the centre and the radius of the round entities it names. -/
def Constraint.unknowns (s : Sketch) (c : Constraint) : List Unknown :=
  let of := fun (i : Nat) =>
    match s.entity? i with
    | some (.point _) => [Unknown.point i]
    | some (.line _ a b) | some (.segment _ a b) => [.point a, .point b]
    | some (.circle _ c) | some (.arc _ c _ _ _) => [.point c, .radius i]
    | none => []
  match c with
  | .fixed p _ _ => of p
  | .coincident p q | .distance p q _ | .angle p q _ | .parallel p q | .perpendicular p q
  | .equal p q | .onObject p q | .tangent p q _ => of p ++ of q
  | .radius o _ => [.radius o]
  | .horizontal l | .vertical l => of l

/-- Every unknown of a sketch: the position of each point and the radius of each round entity. -/
def unknowns (s : Sketch) : List Unknown :=
  s.entities.zipIdx.filterMap fun (e, i) =>
    match e with
    | .point _ => some (.point i)
    | .circle .. | .arc .. => some (.radius i)
    | _ => none

/-- The number of degrees of freedom of one unknown: two for a point, one for a radius. -/
def Unknown.freedom : Unknown → Nat
  | point _ => 2
  | radius _ => 1

end Sketch
