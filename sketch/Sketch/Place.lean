/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Sketch.Check

/-!
# Places

A sketch with freedom left has many solutions. Its places (`Sketch.places`) name one of them: each
says where a point goes as far as the constraints leave it free. `Sketch.settle` finds that solution
in exact numbers. `Sketch.solve` does not read the places, so what is proved about it (a solved
sketch has one solution) says nothing about a settled sketch, which has others.

The construction steps run as in the solver. When none applies, a place is used for a point that is
not placed yet:

* a point with a known locus goes to the point of the locus nearest to its place, and the locus uses
  up its constraint. On a line that is the foot of the perpendicular. Of two lines it is the nearer
  foot that meets the choices, and the first where both are as near. On a circle it is where the ray
  from the centre through the place leaves the circle, and the point east of the centre when the
  place is the centre itself;
* a point with no known locus goes to its place.

Then the steps run again. The places are used in the order they are written, so an earlier one has
the say over a later one. A place whose use leads to no solution is put off until after the others,
and at most `Sketch.Place.maxTries` uses are tried. No floating-point number takes part. The
values are given only when `Sketch.check` accepts them for the sketch.

A place also says which side is meant. Where a step finds several positions for a point and the
choices do not pick one, the one is taken that lies from the points it is found from as it was drawn
from their places (`Sketch.Place.meant`). So two edges of a rectangle, each at a distance from the
origin, stay on the sides where they were drawn, and a line that gets another length keeps its
direction, also in a drawing of another size.

## Main definitions

* `Sketch.Place.nearest`: the points of a locus nearest to a place.
* `Sketch.sided`: the sketch with the choices that its places make.
* `Sketch.settle`: the solution that the places name.
-/

namespace Sketch

open LeanKernel
open LeanKernel.Solid (P2)
open Exact

namespace Place

/-- The most uses of places tried for one sketch. -/
def maxTries : Nat := 64

/-- Why the places are not well formed, when they are not: one names no point, or its numbers are
past the budget or not in the checked form. -/
def fault (s : Sketch) (b : Budget) : Option Refusal :=
  if s.places.length > maxConstraints then
    some { kind := .malformed, message :=
      s!"malformed: {s.places.length} places, above the cap of {maxConstraints}" }
  else s.places.findSome? fun (p, x, y) =>
    if !s.isPoint p then
      some { kind := .malformed, message := s!"malformed: the place of {s.nameOf p}: not a point" }
    else if !([x, y].all fun d => b.admits d && rootCount [d] ≤ b.checked) then
      some { kind := .tooLarge, unknowns := [.point p], message :=
        s!"the place of {s.nameOf p}: a number is past the budget of {b.terms} terms, depth \
          {b.depth} or {b.checked} roots" }
    else if !(fits x && fits y) then
      some { kind := .malformed, unknowns := [.point p], message :=
        s!"malformed: the place of {s.nameOf p}: a number not in the checked form of leancad's \
          exact numbers" }
    else none

/-- The points of a locus nearest to `x`, the nearest first: on each line the foot of the
perpendicular from `x`, on a circle the point where the ray from the centre through `x` leaves
it. -/
def nearest (x : P2) : Solve.Shape → List P2
  | .lines ls =>
    match ls.map fun (p, u) => add p (scale (dot (sub x p) u / norm2 u) u) with
    | [a, b] => if (norm2 (sub x b) - norm2 (sub x a)).sign < 0 then [b, a] else [a, b]
    | feet => feet
  | .circle c r2 =>
    let w := sub x c
    let (u, d2) := if isZero w then ((1, 0), 1) else (w, norm2 w)
    match sqrt? (r2 / d2) with
    | some k => [add c (scale k u)]
    | none => []

/-- How far a sketch is found: the planner's state, the values, their growth, the choices of steps
that found one position, and the constraints used. -/
structure Found where
  /-- The planner's state. -/
  st : PlanState
  /-- The values. -/
  values : Values
  /-- The size of each point placed, in order. -/
  growth : List Growth := []
  /-- The choices of steps that found one position. -/
  moot : List Nat := []
  /-- The constraints used, which can differ from the planner's where two loci were one curve. -/
  uses : List Nat := []

/-- Nothing found yet. -/
def Found.start (cx : Plan.Ctx) : Found :=
  let none' := Array.replicate cx.ents.size false
  { st := { placed := none', sized := none',
            used := Array.replicate cx.cons.size false, steps := #[] },
    values := Values.empty cx.ents.size }

/-- Construction steps in exact numbers until none applies, at most `fuel` of them. With a refusal
comes what was found before the step that failed. -/
def advance (cx : Plan.Ctx) (b : Budget) : Nat → Found → Found × Option (Step × Refusal)
  | 0, f => (f, none)
  | fuel + 1, f =>
    match Plan.next cx f.st with
    | none => (f, none)
    | some e =>
      match Solve.step cx.sketch b f.values e with
      | .error r => (f, some (e, r))
      | .ok d => advance cx b fuel
          { st := Plan.after f.st e, values := d.values, growth := f.growth ++ d.growth,
            moot := f.moot ++ d.moot, uses := f.uses ++ d.uses }

/-- The found state with the point `p` at `x`, the constraints `uses` used up, within the budget. -/
def Found.put (f : Found) (b : Budget) (p : Nat) (x : P2) (uses : List Nat) : Option Found :=
  let v := f.values.place p x
  let g := Solve.grow v p
  if g.depth > b.depth || g.terms > b.terms || rootCount [x.1, x.2] > b.checked then none else
    some { f with st := Plan.after f.st (.fix p x.1 x.2 uses), values := v,
                  growth := f.growth ++ [g], uses := f.uses ++ uses }

/-- The found state after the place `x` of the point `p` is used on the locus `l`, or `none` when it
cannot be. -/
def onLocus (cx : Plan.Ctx) (b : Budget) (f : Found) (p : Nat) (x : P2) (l : Locus)
    (uses : List Nat) : Option Found := do
  let numbers := x.1 :: x.2 :: l.numbers f.values
  guard (rootCount numbers ≤ b.roots)
  let shape ← (Solve.shape cx.sketch f.values uses l).toOption
  let choices := (Plan.deciders cx f.st [p]).filterMap (cx.sketch.choices[·]?)
  let holds := fun (y : P2) =>
    choices.all fun c => ((c.sign (f.values.place p y)).getD 0) > 0
  let y ← (nearest x shape).find? holds
  f.put b p y uses

/-- The found state after the place `x` of the point `p` is used: on the first locus of `p`, or at
`x` itself when no locus of `p` is known. -/
def use (cx : Plan.Ctx) (b : Budget) (f : Found) (p : Nat) (x : P2) : Option Found :=
  match Plan.loci cx f.st (Plan.dirsNow cx f.st) p with
  | [] => f.put b p x []
  | c :: _ => onLocus cx b f p x c.locus c.uses

/-- Whether every unknown is found. -/
def Found.all (f : Found) (s : Sketch) : Bool :=
  s.unknowns.all fun
    | .point p => (f.values.point? p).isSome
    | .radius o => (f.values.radius? o).isSome

/-- Runs the steps and uses the places in turn, `fuel` places at most, until the sketch is found and
the exact checker accepts it. Gives the tries left. A place that leads to no solution is put off:
the ones after it are tried first. -/
def search (cx : Plan.Ctx) (b : Budget) (places : List (Nat × P2)) :
    Nat → Nat → Found → Option Found × Nat
  | 0, tries, _ => (none, tries)
  | fuel + 1, tries, f =>
    let (f, stop) := advance cx b (2 * cx.ents.size + 1) f
    let left := places.filter fun (p, _) => (f.values.point? p).isNone
    match stop with
    | some (.meet p l _ uses _ _, { kind := .underDetermined, .. }) =>
      -- the two loci of `p` are one curve
      match left.find? (·.1 == p) with
      | some (_, x) =>
        match onLocus cx b f p x l uses with
        | some f' => if tries == 0 then (none, 0) else search cx b places fuel (tries - 1) f'
        | none => (none, tries)
      | none => (none, tries)
    | some _ => (none, tries)
    | none =>
      if f.all cx.sketch then
        (if (cx.sketch.rejection f.values f.moot).isNone then some f else none, tries)
      else left.foldl (init := (none, tries)) fun (found, tries) (p, x) =>
        if found.isSome || tries == 0 then (found, tries) else
        match use cx b f p x with
        | some f' => search cx b places fuel (tries - 1) f'
        | none => (none, tries - 1)

/-- Choices about the point `p` and points placed before it, of `refs` first, that hold for the
position `x` and together for none of `others`; as many as are found, each of which rules one out. -/
def telling (s : Sketch) (v : Values) (p : Nat) (refs : List Nat) (x : P2) (others : List P2) :
    List Choice :=
  let placed := (List.range s.entities.length).filter fun i => i != p && (v.point? i).isSome
  let refs := (refs ++ placed).eraseDups.take 12
  let tries := refs.flatMap (fun r => [Choice.east p r, .west p r, .north p r, .south p r]) ++
    refs.flatMap fun a => refs.filterMap fun b => if a == b then none else some (Choice.left p a b)
  let holds := fun (c : Choice) (y : P2) => (c.sign (v.place p y)).any (· > 0)
  (tries.foldl (init := ([], others)) fun (out, left) c =>
    if left.isEmpty || !holds c x || left.all (holds c) then (out, left)
    else (out ++ [c], left.filter (holds c))).1

/-- Where a point drawn at `x` is meant to be, when its position is found from the placed points
`refs`: as far from the middle of them as it was drawn from the middle of their places. A point
without a place counts as drawn where it is. -/
def meant (s : Sketch) (v : Values) (refs : List Nat) (x : P2) : P2 :=
  let moves := refs.eraseDups.filterMap fun r => do
    let y ← v.point? r
    return sub y (((s.places.find? (·.1 == r)).map (·.2)).getD y)
  if moves.isEmpty then x else
  add x (scale (1 / Surd.ofRat moves.length) (moves.foldl add (0, 0)))

/-- The choices that pick, among the positions which the step `e` finds for its point after `f`, the
one nearest to where the place of that point means it (`meant`). None for another step, or without a
place. -/
def sides (s : Sketch) (b : Budget) (f : Found) : Step → List Choice
  | .meet p l m uses ds alts =>
    let v := f.values
    let more := ds.flatMap fun j => (s.choices[j]?.map (·.numbers v)).getD []
    let found := match Solve.meetPair s b v p l m more uses with
      | .ok (some cands, refs) => some (cands, refs)
      | .ok (none, _) => match Solve.meetAlts s b v p more alts with
        | .ok (some (cands, refs, _)) => some (cands, refs)
        | _ => none
      | .error _ => none
    match found, s.places.find? (·.1 == p) with
    | some (cands, refs), some (_, x) =>
      let x := meant s v refs x
      let chosen := ds.filterMap fun j => s.choices[j]?
      let ok := cands.filter fun c => chosen.all fun ch => ((ch.sign (v.place p c)).getD 0) > 0
      match ok with
      | first :: rest =>
        let best := rest.foldl (init := first) fun a c =>
          if (norm2 (sub x c) - norm2 (sub x a)).sign < 0 then c else a
        telling s v p refs best (ok.filter fun c => !same c best)
      | [] => []
    | _, _ => []
  | _ => []

/-- The sketch `s` with the choices of `sides` for each step that finds several positions, at most
`fuel` of them. -/
def withSides (b : Budget) : Nat → Sketch → Sketch
  | 0, s => s
  | fuel + 1, s =>
    let cx := Plan.Ctx.of s
    match advance cx b (2 * cx.ents.size + 1) (Found.start cx) with
    | (f, some (e, { kind := .ambiguous, .. })) =>
      match sides s b f e with
      | [] => s
      | cs => withSides b fuel { s with choices := s.choices ++ cs }
    | _ => s

end Place

/-- The sketch with the choices that its places make: where the constraints leave a point several
positions and the choices written do not pick one, the choices that hold only for the position that
its place means (`Sketch.Place.meant`). Every other sketch stays as it is. The constraints are those of `s`, so what
solves the new sketch solves `s`. -/
def sided (s : Sketch) (b : Budget := {}) : Sketch :=
  match s.solve b with
  | .error { kind := .ambiguous, .. } => Place.withSides b (s.places.length + 1) s
  | _ => s

open Place in
/-- The solution of a sketch that its places name. A sketch that the constraints and choices fix has
the solution of `Sketch.solve`, whatever its places are. Where they leave a point several positions,
its place picks one (`Sketch.sided`). In a sketch with freedom left each point
goes to its place as far as the constraints leave it free, in the order the places are written. The
values are exact, and `Sketch.check` accepts them. They are one solution of many.

The refusal is that of `Sketch.solve` when the constraints or the choices are at fault, when a point
that is still free has no place, and when no use of the places leads to a solution; the message then
says which. The budget is the default one, as for `Sketch.check`. -/
def settle (s : Sketch) : Except Refusal Solution :=
  let b : Budget := {}
  let s := s.sided b
  match s.solve b with
  | .ok sol => .ok sol
  | .error r =>
    if !(r.kind matches .underDetermined) || s.places.isEmpty then .error r else
    match fault s b with
    | some r => .error r
    | none =>
      let cx := Plan.Ctx.of s
      match (search cx b s.places (s.places.length + 1) maxTries
          (Found.start cx)).1 with
      | some f => .ok { sketch := s, values := f.values, growth := f.growth, moot := f.moot,
                        budget := b,
                        plan := { steps := f.st.steps.toList,
                                  extra := (List.range cx.cons.size).filter
                                    (!f.uses.contains ·) } }
      | none => .error { r with message := r.message ++
          "; the places written do not lead to an exact solution" }

end Sketch
