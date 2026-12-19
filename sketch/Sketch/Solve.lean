/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Sketch.Plan
import Sketch.Exact

/-!
# The exact solver

The solver runs a plan (`Sketch.plan`) in leancad's exact numbers: each step finds every position
its loci allow (`Sketch.Exact`), and where there are two or more, the sketch's choices about the
point pick one. Then every constraint of the sketch, and every choice, is checked on the values
found, exactly: by the signs of exact numbers (`LeanKernel.Surd.sign`), not by a tolerance. A
constraint that no step used is reported as repeating what the others fix when it holds, and as
conflicting with them when it does not; either way the sketch is over-determined and refused.

Exact numbers grow along a chain of constructions: each circle that meets another circle can add a
square root nested in the ones before. A `Budget` caps the depth of nesting and the number of roots
written in one coordinate; past it the solver refuses, instead of running without bound. The
growth of each point is kept in the solution (`Sketch.Growth`).

The values the solver gives are exact, and they are not proved: the checks are computations, and
no theorem about them is stated here.

## Main definitions

* `Sketch.Values`: the positions and radii found.
* `Sketch.Constraint.holds`, `Sketch.Choice.sign`: a constraint and a choice on values, exactly.
* `Sketch.Budget`, `Sketch.Growth`: the cap on the size of numbers, and the sizes found.
* `Sketch.solve`: the solver.
-/

namespace Sketch

open LeanKernel
open LeanKernel.Solid (P2)
open Exact

/-- The values found: the position of each placed point and the radius of each sized round
entity, by entity. -/
structure Values where
  /-- The positions, by entity. -/
  points : Array (Option P2)
  /-- The radii, by entity. -/
  radii : Array (Option Surd)
deriving Inhabited

/-- No values, for a sketch of `n` entities. -/
def Values.empty (n : Nat) : Values := ⟨Array.replicate n none, Array.replicate n none⟩

/-- The position of the point `i`, if it is placed. -/
def Values.point? (v : Values) (i : Nat) : Option P2 := v.points.getD i none

/-- The radius of the round entity `i`, if it is found. -/
def Values.radius? (v : Values) (i : Nat) : Option Surd := v.radii.getD i none

/-- The values with the point `i` at `p`. -/
def Values.place (v : Values) (i : Nat) (p : P2) : Values :=
  { v with points := v.points.setIfInBounds i (some p) }

/-- The values with the radius `r` for the round entity `i`. -/
def Values.size (v : Values) (i : Nat) (r : Surd) : Values :=
  { v with radii := v.radii.setIfInBounds i (some r) }

/-- The two ends of the straight entity `l`, placed. -/
def Values.ends? (s : Sketch) (v : Values) (l : Nat) : Option (P2 × P2) := do
  let (a, b) ← (← s.entity? l).ends?
  return (← v.point? a, ← v.point? b)

/-- The centre and the radius of the round entity `o`, found. -/
def Values.round? (s : Sketch) (v : Values) (o : Nat) : Option (P2 × Surd) := do
  let c ← (← s.entity? o).centre?
  return (← v.point? c, ← v.radius? o)

/-- Whether a constraint holds on the values, exactly; `none` when a value it reads is missing or
it cannot be decided exactly (an angle with no exact cosine and sine). -/
def Constraint.holds (s : Sketch) (v : Values) : Constraint → Option Bool
  | .fixed p x y => return same (← v.point? p) (x, y)
  | .coincident p q => return same (← v.point? p) (← v.point? q)
  | .distance p q d => do
    let x ← v.point? p
    if s.isPoint q then return (norm2 (sub (← v.point? q) x)) == d * d
    let (a, b) ← Values.ends? s v q
    let k := cross (sub b a) (sub x a)
    return k * k == d * d * norm2 (sub b a)
  | .radius o r => return (← v.radius? o) == r
  | .angle l m deg => do
    let (a, b) ← Values.ends? s v l
    let (c, d) ← Values.ends? s v m
    return (cross (← turn (sub b a) deg) (sub d c)).isZero
  | .parallel l m => do
    let (a, b) ← Values.ends? s v l
    let (c, d) ← Values.ends? s v m
    return (cross (sub b a) (sub d c)).isZero
  | .perpendicular l m => do
    let (a, b) ← Values.ends? s v l
    let (c, d) ← Values.ends? s v m
    return (dot (sub b a) (sub d c)).isZero
  | .horizontal l => do let (a, b) ← Values.ends? s v l; return (b.2 - a.2).isZero
  | .vertical l => do let (a, b) ← Values.ends? s v l; return (b.1 - a.1).isZero
  | .equal a b => do
    if s.isStraight a then
      let (p, q) ← Values.ends? s v a
      let (x, y) ← Values.ends? s v b
      return norm2 (sub q p) == norm2 (sub y x)
    return (← v.radius? a) == (← v.radius? b)
  | .onObject p o => do
    let x ← v.point? p
    if s.isStraight o then
      let (a, b) ← Values.ends? s v o
      return (cross (sub b a) (sub x a)).isZero
    let (c, r) ← Values.round? s v o
    return norm2 (sub x c) == r * r
  | .tangent a b inner => do
    if s.isRound a && s.isRound b then
      let (c, r) ← Values.round? s v a
      let (d, e) ← Values.round? s v b
      let w := if inner then r - e else r + e
      return norm2 (sub d c) == w * w
    let (l, o) := if s.isStraight a then (a, b) else (b, a)
    let (p, q) ← Values.ends? s v l
    let (c, r) ← Values.round? s v o
    let k := cross (sub q p) (sub c p)
    return k * k == r * r * norm2 (sub q p)

/-- The sign that decides a choice on the values: above zero when it holds, zero when the point
is on the boundary, below zero when the other side; `none` when a point is not placed. -/
def Choice.sign (v : Values) : Choice → Option Int
  | .left p a b => do
    let (x, y, z) := (← v.point? p, ← v.point? a, ← v.point? b)
    return (cross (sub z y) (sub x y)).sign
  | .right p a b => do
    let (x, y, z) := (← v.point? p, ← v.point? a, ← v.point? b)
    return -(cross (sub z y) (sub x y)).sign
  | .ahead p a b => do
    let (x, y, z) := (← v.point? p, ← v.point? a, ← v.point? b)
    return (dot (sub x y) (sub z y)).sign
  | .behind p a b => do
    let (x, y, z) := (← v.point? p, ← v.point? a, ← v.point? b)
    return -(dot (sub x y) (sub z y)).sign
  | .east p a => return ((← v.point? p).1 - (← v.point? a).1).sign
  | .west p a => return -((← v.point? p).1 - (← v.point? a).1).sign
  | .north p a => return ((← v.point? p).2 - (← v.point? a).2).sign
  | .south p a => return -((← v.point? p).2 - (← v.point? a).2).sign

/-- A cap on the size of the numbers the solver finds, in each coordinate: the depth to which square
roots nest (`LeanKernel.Surd.depth`), and the number of terms, each a rational times a product of
square roots (`LeanKernel.Surd.parts`). Along a chain of constructions that each bring a new
root, the number of terms doubles at each step, and the time to work with them grows faster
(`docs/design/sketcher.md`, "Growth of exact numbers"). -/
structure Budget where
  /-- The deepest nesting of square roots allowed. -/
  depth : Nat := 4
  /-- The most terms allowed in one coordinate. -/
  terms : Nat := 32
deriving Repr, Inhabited

/-- The size of a point's coordinates as the solver found them. -/
structure Growth where
  /-- The point. -/
  point : Nat
  /-- The deepest nesting of square roots in its coordinates. -/
  depth : Nat
  /-- The most terms in one of its coordinates. -/
  terms : Nat
  /-- The length of its two coordinates as text. -/
  chars : Nat
deriving Repr, Inhabited

/-- A solved sketch: the sketch, its plan, the values, the size of each point found in the order of
the steps, and the choices that a step with one position made moot. -/
structure Solution where
  /-- The sketch. -/
  sketch : Sketch
  /-- Its plan. -/
  plan : Plan
  /-- The values found. -/
  values : Values
  /-- The size of each point, in the order the steps placed them. -/
  growth : List Growth
  /-- The choices of steps that found one position, which need not hold strictly. -/
  moot : List Nat
deriving Inhabited

namespace Solve

/-- A refusal of the kind `k` about the constraints `uses`, with their descriptions added to the
message. -/
def refuse (s : Sketch) (k : Refusal.Kind) (msg : String) (uses : List Nat := []) : Refusal :=
  { kind := k, constraints := uses,
    message := if uses.isEmpty then msg else
      s!"{msg} (from: {"; ".intercalate (uses.map s.describe)})" }

/-- The position of a placed point, or a fault when it is not placed. -/
def point (s : Sketch) (v : Values) (i : Nat) : Except Refusal P2 :=
  match v.point? i with
  | some p => .ok p
  | none => .error (refuse s .fault s!"{s.nameOf i} is read before it is placed")

/-- The value of a direction. -/
def dir (s : Sketch) (v : Values) (uses : List Nat) : Dir → Except Refusal P2
  | .axis => return (1, 0)
  | .of a b => do
    let u := sub (← point s v b) (← point s v a)
    if isZero u then
      throw (refuse s .inconsistent s!"{s.nameOf a} and {s.nameOf b} are at one place, so they \
        give no direction" uses)
    return u
  | .turn d deg => do
    match turn (← dir s v uses d) deg with
    | some u => return u
    | none => throw (refuse s .notExact s!"the angle {deg}° has no exact cosine and sine in \
        square roots" uses)

/-- The value of a length. -/
def len (s : Sketch) (v : Values) (uses : List Nat) : Len → Except Refusal Surd
  | .given d => return d
  | .radius o => match v.radius? o with
    | some r => return r
    | none => throw (refuse s .fault s!"the radius of {s.nameOf o} is read before it is found")
  | .between a b => do
    match sqrt? (norm2 (sub (← point s v b) (← point s v a))) with
    | some r => return r
    | none => throw (refuse s .fault "a squared distance below zero")
  | .fromLine p l => do
    let u ← dir s v uses l.dir
    let k := cross u (sub (← point s v p) (← point s v l.through))
    match sqrt? (norm2 u) with
    | some n => return (abs k) / n
    | none => throw (refuse s .fault "a squared length below zero")
  | .add a b => return (← len s v uses a) + (← len s v uses b)
  | .sub a b => return (← len s v uses a) - (← len s v uses b)
where
  /-- The absolute value. -/
  abs (x : Surd) : Surd := if x.sign < 0 then -x else x

/-- The square of a length, with no root where none is needed. -/
def len2 (s : Sketch) (v : Values) (uses : List Nat) : Len → Except Refusal Surd
  | .given d => return d * d
  | .radius o => do let r ← len s v uses (.radius o); return r * r
  | .between a b => return norm2 (sub (← point s v b) (← point s v a))
  | l => do let r ← len s v uses l; return r * r

/-- A locus as numbers: some lines (a point and a direction each), or a circle (a centre and the
square of the radius). -/
inductive Shape where
  /-- Lines, each a point and a direction. -/
  | lines (ls : List (P2 × P2))
  /-- A circle: its centre and the square of its radius. -/
  | circle (c : P2) (r2 : Surd)
deriving Inhabited

/-- The value of a locus. -/
def shape (s : Sketch) (v : Values) (uses : List Nat) : Locus → Except Refusal Shape
  | .line l => return .lines [(← point s v l.through, ← dir s v uses l.dir)]
  | .offset l d => do
    let p ← point s v l.through
    let u ← dir s v uses l.dir
    let d ← len s v uses d
    if d.isZero then return .lines [(p, u)]
    match offset p u d true, offset p u d false with
    | some a, some b => return .lines [(a, u), (b, u)]
    | _, _ => throw (refuse s .fault "a squared length below zero")
  | .circle c r => return .circle (← point s v c) (← len2 s v uses r)
  | .thales a b => do
    let x ← point s v a
    let y ← point s v b
    return .circle (scale (1 / 2) (add x y)) (norm2 (sub y x) / 4)

/-- The points where two loci meet, without repeats; `none` when the loci are one curve, so that
the point is not determined. -/
def meet (a b : Shape) : Option (List P2) :=
  let one : Shape → Shape → Meet
    | .lines [(p, u)], .lines [(q, w)] => lineLine p u q w
    | .lines [(p, u)], .circle c r2 | .circle c r2, .lines [(p, u)] => lineCircle p u c r2
    | .circle c r2, .circle d s2 => circleCircle c r2 d s2
    | _, _ => .none
  let parts : Shape → List Shape
    | .lines ls => ls.map fun l => .lines [l]
    | c => [c]
  let found := (parts a).flatMap fun x => (parts b).map fun y => one x y
  if found.any fun | .whole => true | _ => false then none
  else some ((found.flatMap fun | .points ps => ps | _ => []).foldl
    (fun acc p => if acc.any (same p) then acc else acc ++ [p]) [])

/-- How a message suggests a choice that picks the first of several positions of the point `p`:
a choice about `p` and the points `refs` that holds for the first position and for no other. -/
def suggest (s : Sketch) (v : Values) (p : Nat) (refs : List Nat) (cands : List P2) : String :=
  let tries := refs.flatMap (fun r => [Choice.east p r, .west p r, .north p r, .south p r]) ++
    refs.flatMap fun a => refs.filterMap fun b => if a == b then none else some (Choice.left p a b)
  let holds := fun (c : Choice) (x : P2) => (c.sign (v.place p x)).any (· > 0)
  match cands with
  | first :: rest =>
    match tries.find? fun c => holds c first && !rest.any (holds c) with
    | some c => s!"; a choice such as \"{c.describe s}\" picks one"
    | none => ""
  | [] => ""

/-- The placed points a locus reads, for suggesting a choice. -/
def refsOf : Locus → List Nat
  | .line l | .offset l _ => [l.through]
  | .circle c _ => [c]
  | .thales a b => [a, b]

/-- The one candidate that the deciders `ds` leave, with the values it gives (`place` puts a
candidate into the values). With one candidate it is taken whatever the deciders say, and the
deciders are moot. -/
def pick {α : Type} (s : Sketch) (what : String) (uses ds : List Nat)
    (place : α → Values) (cands : List α) (hint : List α → String) :
    Except Refusal (Values × Bool) := do
  match cands with
  | [] => throw (refuse s .inconsistent s!"no position of {what}: the loci do not meet" uses)
  | [c] => return (place c, true)
  | _ =>
    let chosen := ds.filterMap fun j => s.choices[j]?
    let ok := cands.filter fun c => chosen.all fun ch => ((ch.sign (place c)).getD 0) > 0
    match ok with
    | [c] => return (place c, false)
    | [] => throw (refuse s .inconsistent s!"no position of {what} satisfies the choices \
        {", ".intercalate (chosen.map (·.describe s))}" uses)
    | _ => throw (refuse s .ambiguous s!"{what} has {ok.length} positions and the choices do not \
        pick one{hint cands}" uses)

/-- The growth of the point `p` in the values, and whether it is within the budget. -/
def grow (v : Values) (p : Nat) : Growth :=
  match v.point? p with
  | some (x, y) => { point := p, depth := max x.depth y.depth,
                     terms := max x.parts.length y.parts.length,
                     chars := (toString x).length + (toString y).length }
  | none => { point := p, depth := 0, terms := 0, chars := 0 }

/-- What one step adds: the values, the growth of the points it placed, and its deciders when it
found one position. -/
def step (s : Sketch) (bud : Budget) (v : Values) : Step → Except Refusal (Values × List Growth ×
    List Nat)
  | .fix p x y _ => return (v.place p (x, y), [grow (v.place p (x, y)) p], [])
  | .same p q _ => do
    let v := v.place p (← point s v q)
    return (v, [grow v p], [])
  | .size o r uses => do
    let r ← len s v uses r
    if r.sign ≤ 0 then
      throw (refuse s .inconsistent s!"the radius of {s.nameOf o} comes out as {r}, not above \
        zero" uses)
    return (v.size o r, [], [])
  | .meet p a b uses ds => do
    let some cands := meet (← shape s v uses a) (← shape s v uses b)
      | throw (refuse s .underDetermined s!"the two loci of {s.nameOf p} are one curve, so they \
          do not fix it" uses)
    let (v', one) ← pick s (s.nameOf p) uses ds (v.place p) cands
      (suggest s v p (refsOf a ++ refsOf b).eraseDups)
    check bud v' [p] uses (if one then ds else [])
  | .touch p q c r d e uses ds => do
    let cands := touching (← point s v c) (← len s v uses r) (← point s v d) (← len s v uses e)
    let cands := cands.foldl (fun acc x =>
      if acc.any fun y => same x.1 y.1 && same x.2 y.2 then acc else acc ++ [x]) []
    let (v', one) ← pick s s!"{s.nameOf p} and {s.nameOf q}" uses ds
      (fun x => (v.place p x.1).place q x.2) cands (fun _ => "")
    check bud v' [p, q] uses (if one then ds else [])
where
  /-- The values after placing `ps`, refused when a coordinate is past the budget. -/
  check (b : Budget) (v : Values) (ps : List Nat) (uses moot : List Nat) :
      Except Refusal (Values × List Growth × List Nat) := do
    let gs := ps.map (grow v)
    for g in gs do
      if g.depth > b.depth || g.terms > b.terms then
        throw (refuse s .tooLarge s!"{s.nameOf g.point} needs {g.terms} terms in a coordinate, \
          with square roots nested {g.depth} deep, past the budget of {b.terms} terms and \
          {b.depth} deep: the chain of constructions is too long for exact numbers" uses)
    return (v, gs, moot)

/-- The values after the steps, with the growth and the moot choices, or the first refusal. -/
def steps (s : Sketch) (b : Budget) :
    List Step → Values × List Growth × List Nat → Except Refusal (Values × List Growth × List Nat)
  | [], acc => return acc
  | st :: rest, (v, gs, moot) => do
    let (v, g, m) ← step s b v st
    steps s b rest (v, gs ++ g, moot ++ m)

/-- Why the solved values are degenerate, when they are: a segment or line whose ends are at one
place, an arc whose start and stop are at one place. -/
def degenerate (s : Sketch) (v : Values) : Option Refusal :=
  s.entities.zipIdx.findSome? fun (e, i) =>
    match e with
    | .line _ a b | .segment _ a b | .arc _ _ a b _ =>
      match v.point? a, v.point? b with
      | some x, some y =>
        if same x y then some (refuse s .inconsistent s!"{s.nameOf i} comes out with its ends \
          {s.nameOf a} and {s.nameOf b} at one place")
        else none
      | _, _ => none
    | _ => none

end Solve

open Solve in
/-- The exact solution of a sketch, or why there is none. The plan's steps run in exact numbers,
the choices pick among the positions a step finds, and then every constraint and every choice is
checked exactly on the values found. An extra constraint makes the sketch over-determined: the
refusal says of each whether it repeats what the others fix or conflicts with it. -/
def solve (s : Sketch) (budget : Budget := {}) : Except Refusal Solution := do
  let p ← plan s
  let (v, growth, moot) ← steps s budget p.steps (Values.empty s.entities.length, [], [])
  let cons := s.all
  let used := p.steps.flatMap Step.uses
  -- every constraint a step used holds, or the solver is at fault
  for k in used do
    match cons[k]? >>= (·.holds s v) with
    | some true => pure ()
    | some false => throw (refuse s .fault s!"the values found break a constraint a step used: \
        a fault of the solver" [k])
    | none => throw (refuse s .notExact "a constraint cannot be checked exactly" [k])
  if let some r := degenerate s v then throw r
  -- the extra constraints repeat or conflict
  unless p.extra.isEmpty do
    let verdicts := p.extra.map fun k => (k, cons[k]? >>= (·.holds s v))
    let says := verdicts.map fun (k, h) =>
      match h with
      | some true => s!"{s.describe k} repeats what the others fix"
      | some false => s!"{s.describe k} conflicts with the others"
      | none => s!"{s.describe k} cannot be checked exactly"
    throw { kind := .overDetermined, constraints := p.extra,
            message := s!"over-determined: {"; ".intercalate says}" }
  -- every choice holds, strictly unless a step found one position
  for (c, j) in s.choices.zipIdx do
    let sign := (c.sign v).getD 0
    unless sign > 0 || (moot.contains j && sign == 0) do
      throw { kind := .inconsistent,
              message := s!"the choice \"{c.describe s}\" does not hold on the values found" }
  return { sketch := s, plan := p, values := v, growth, moot }

end Sketch
