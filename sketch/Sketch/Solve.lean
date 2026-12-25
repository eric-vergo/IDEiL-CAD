/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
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
conflicting with them when it does not; either way the sketch is over-determined and refused. A
step may rest on a constraint that no step used (a direction given through a chain of direction
constraints), so a used constraint that breaks is reported with the extra one that conflicts; only
with no conflicting extra constraint is it a fault of the solver. When the two loci of a meeting
come out as one curve, the meeting tries the point's other pairs of loci, so that a constraint that
repeats another is reported as such.

Exact numbers grow along a chain of constructions: each circle that meets another circle can add a
square root nested in the ones before. A `Budget` caps the dimensions of the sketch, the depth of
nesting and the terms of every number found (those under its roots included), and the number of
independent roots in the numbers that each computation reads, counted before it starts: every
step (meeting, touching, finding a radius), with the points of the choices that pick its position,
and every exact check after the steps (each constraint, each choice, the two ends of each
segment, line and arc). Past it the solver refuses. The budget bounds sizes, and time only as far
as sizes bound it; it is not proved to bound time (`docs/design/sketcher.md`, "Growth of exact
numbers", has the measurements). The growth of each point is kept in the solution
(`Sketch.Growth`).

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

/-- Two circles in a tangency must differ in center or radius. This includes the whole
supporting circle of each arc. -/
def Constraint.distinctCircles (s : Sketch) (v : Values) : Constraint → Bool
  | .tangent a b _ =>
    match v.round? s a, v.round? s b with
    | some (p, r), some (q, t) => !(Exact.same p q && r == t)
    | _, _ => true
  | _ => true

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
      return (Constraint.tangent a b inner).distinctCircles s v && norm2 (sub d c) == w * w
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

/-- The low `n` bits record which choice indices occur in `moot`. Ignore unrelated indices
before computing any power. -/
def Choice.mask (n : Nat) (moot : List Nat) (acc : Nat := 0) : Nat :=
  moot.foldl (fun bits j => if j < n then bits ||| 2 ^ j else bits) acc

/-- Each in-range bit of a choice mask is set exactly for a listed index. -/
def Choice.MaskSpec : Prop :=
  ∀ (n : Nat) (moot : List Nat) (i : Nat), i < n →
    ((mask n moot).testBit i = true ↔ i ∈ moot)

private theorem Choice.mask_acc (n : Nat) (moot : List Nat) (i : Nat) (hi : i < n)
    (acc : Nat) :
    (mask n moot acc).testBit i = true ↔ acc.testBit i = true ∨ i ∈ moot := by
  induction moot generalizing acc with
  | nil => simp [mask]
  | cons j js ih =>
    change (mask n js (if j < n then acc ||| 2 ^ j else acc)).testBit i = true ↔ _
    rw [ih]
    by_cases hj : j < n
    · simp [hj, Nat.testBit_or, Nat.testBit_two_pow, @eq_comm Nat j i, or_assoc]
    · have ne : i ≠ j := fun h => hj (h ▸ hi)
      simp [hj, ne]

/-- For each `i < n`, bit `i` of the mask is set if and only if `i` occurs in the list. -/
theorem Choice.mask_spec : MaskSpec := by
  intro n moot i hi
  simpa using mask_acc n moot i hi 0

/-- The sign must be positive. A choice with its bit set may also have sign zero. -/
def Choice.accepts (v : Values) (bits : Nat) (i : Nat) (c : Choice) : Bool :=
  (c.sign v).any fun n => n > 0 || (n == 0 && bits.testBit i)

/-- A cap on the size of the numbers the solver works with: the depth to which square roots nest
(`LeanKernel.Surd.depth`) and the number of terms (each a rational times a product of square
roots, `LeanKernel.Surd.parts`) in a dimension of the sketch and in each coordinate and radius
found, and in each number under one of their roots (`Sketch.widest`); and the number of
independent square roots (`Sketch.rootCount`) in the numbers that a step reads, counted before
the step computes anything, and, one more, in the numbers that an exact check after the steps
reads (`Sketch.Budget.checked`), counted before the check. Along a chain of constructions that
each bring a new root, the number of terms doubles at each step, and the time to work with them
grows faster (`docs/design/sketcher.md`, "Growth of exact numbers"). The budget caps sizes; it
bounds time only as far as sizes bound it. -/
structure Budget where
  /-- The deepest nesting of square roots allowed. -/
  depth : Nat := 4
  /-- The most terms allowed in one number, and in each number under one of its roots. -/
  terms : Nat := 32
  /-- The most independent square roots allowed in the numbers one step starts from; an exact
  check after the steps may read one more (`Sketch.Budget.checked`). -/
  roots : Nat := 6
deriving Repr, Inhabited

/-- The radicands of the flat sums a number is written with, nested ones included, other than
`1`; and the numbers `r` of its parts `a + b√r`, nested ones included. -/
def radicands : Surd → List Nat × List Surd
  | .flat x => (x.terms.filterMap fun (n, _) => if n ≤ 1 then none else some n, [])
  | .ext a b r =>
    let (na, ra) := radicands a
    let (nb, rb) := radicands b
    let (nr, rr) := radicands r
    (na ++ nb ++ nr, r :: (ra ++ rb ++ rr))

/-- The most terms (`LeanKernel.Surd.parts`) in the number or in a number under one of its square
roots, nested ones included: a root `√r` counts as one term of the number, and `r` is a number of
its own whose terms count too. -/
def widest (x : Surd) : Nat := ((radicands x).2.map (·.parts.length)).foldl max x.parts.length

/-- The most independent square roots allowed in the numbers that one exact check reads, after the
steps: one more than a step may start from, for the root that a step adds to what it places. -/
def Budget.checked (b : Budget) : Nat := b.roots + 1

/-- Count terms without expanding the parts. Each coefficient uses the remaining allowance
of its parent. A radicand gets a fresh allowance and must have smaller root depth.
On any path in a checked form, the successive radicands strictly decrease in `Surd.before`,
including in the two coefficients. Thus even a zero coefficient cannot hide a path longer
than the comparison budget. -/
private def Budget.width? (b : Budget) (path depth left : Nat) : Surd → Option Nat
  | .flat x => do
    let n := (x.terms.take (left + 1)).length
    guard (n ≤ left)
    return n
  | .ext a c r => do
    guard (path > 0 && depth > 0)
    let _ ← b.width? (path - 1) (depth - 1) b.terms r
    let i ← b.width? (path - 1) depth left a
    let j ← b.width? (path - 1) depth (left - i) c
    return i + j

/-- Check root depth, path length and term counts before expanding any number.
The separate root count also bounds independent roots across different paths. -/
def Budget.admits (b : Budget) (x : Surd) : Bool :=
  (b.width? b.checked b.depth b.terms x).isSome

/-- The distinct numbers of a list, as they are written (not compared as numbers: that would need
their exact comparison, which is what the budget is to bound). -/
def distinct (xs : List Surd) : List Surd :=
  xs.foldl (fun acc x => if acc.any fun y => decide (y = x) then acc else x :: acc) []

/-- The list `ns` of numbers above 1 refined into pairwise coprime ones, of which each of `ns` is
a product: while two share a factor `g > 1`, they are replaced by `g` and their quotients by `g`.
Each replacement divides the product of the list by `g` at least, so `fuel`, the bits of that
product, bounds the rounds. -/
def coprimeIn : Nat → List Nat → List Nat
  | 0, ns => ns
  | fuel + 1, ns =>
    let ns := ns.eraseDups.filter (· > 1)
    let shared := ns.zipIdx.findSome? fun (a, i) =>
      (ns.drop (i + 1)).findSome? fun b =>
        let g := Nat.gcd a b
        if g > 1 then some (a, b, g) else none
    match shared with
    | none => ns
    | some (a, b, g) =>
      coprimeIn fuel (g :: a / g :: b / g :: ns.filter fun x => x != a && x != b)

/-- How many times `b` divides `n`, at most `fuel`. -/
def times (b : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if b > 1 && n % b == 0 then times b fuel (n / b) + 1 else 0

/-- The vector `v` (bits over the rationals' field of two elements) added to the basis `basis`,
kept in decreasing order with distinct leading bits: `v` is reduced by each basis vector whose
leading bit it has, and kept in its place when something is left. -/
def addTo (basis : List Nat) (v : Nat) : List Nat :=
  let v := basis.foldl (fun v b => if v ^^^ b < v then v ^^^ b else v) v
  if v == 0 then basis else
  let (above, below) := basis.partition (· > v)
  above ++ v :: below

/-- How many independent square roots the numbers `xs` are written with: the rank, over the field
of two elements, of the parities of their flat radicands' factors among pairwise coprime numbers
that the radicands are products of (`coprimeIn`), and their distinct nested roots. Numbers written
with `k` of them lie in a field of dimension at most `2^k` over the rationals, which bounds the
terms of what a step computes from them. -/
def rootCount (xs : List Surd) : Nat :=
  let (ns, rs) := xs.foldl (fun (ns, rs) x => let (n, r) := radicands x; (ns ++ n, rs ++ r))
    (([] : List Nat), ([] : List Surd))
  let ns := ns.eraseDups
  let base := coprimeIn ((ns.map Nat.log2).sum + 1) ns
  let parity := fun (n : Nat) => base.zipIdx.foldl (init := 0) fun acc (b, i) =>
    if times b (n.log2 + 1) n % 2 == 1 then acc ||| (1 <<< i) else acc
  (ns.foldl (fun basis n => addTo basis (parity n)) []).length + (distinct rs).length

/-- The size of a point's coordinates as the solver found them. -/
structure Growth where
  /-- The point. -/
  point : Nat
  /-- The deepest nesting of square roots in its coordinates. -/
  depth : Nat
  /-- The most terms in one of its coordinates, or in a number under one of their roots
  (`Sketch.widest`). -/
  terms : Nat
  /-- The length of its two coordinates as text. -/
  chars : Nat
deriving Repr, Inhabited

/-- A solved sketch: the sketch, its plan, the values, the size of each point found in the order of
the steps, the choices that a step with one position made moot, and the budget it was solved
within, which also bounds the work on its profile (`Sketch.Solution.outline`). -/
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
  /-- The budget the sketch was solved within. -/
  budget : Budget := {}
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
                     terms := max (widest x) (widest y),
                     chars := (toString x).length + (toString y).length }
  | none => { point := p, depth := 0, terms := 0, chars := 0 }

end Solve

/-- The coordinates of the placed points among `ps`. -/
def Values.coords (v : Values) (ps : List Nat) : List Surd :=
  ps.flatMap fun p => match v.point? p with
    | some (x, y) => [x, y]
    | none => []

/-- The numbers a direction starts from: the coordinates of its points, and the cosine and sine of
each angle it turns by. -/
def Dir.numbers (v : Values) : Dir → List Surd
  | .axis => []
  | .of a b => v.coords [a, b]
  | .turn d deg => d.numbers v ++ ((cosSin deg).map fun (c, s) => [c, s]).getD []

/-- The numbers a length starts from: the dimensions, radii and coordinates it reads. -/
def Len.numbers (v : Values) : Len → List Surd
  | .given d => [d]
  | .radius o => (v.radius? o).toList
  | .between a b => v.coords [a, b]
  | .fromLine p l => v.coords [p, l.through] ++ l.dir.numbers v
  | .add a b | .sub a b => a.numbers v ++ b.numbers v

/-- The numbers a locus starts from: the dimensions, radii and coordinates it reads. -/
def Locus.numbers (v : Values) : Locus → List Surd
  | .line l => v.coords [l.through] ++ l.dir.numbers v
  | .offset l d => v.coords [l.through] ++ l.dir.numbers v ++ d.numbers v
  | .circle c r => v.coords [c] ++ r.numbers v
  | .thales a b => v.coords [a, b]

/-- The numbers that place the entity `i`: the coordinates of a point, of the two points of a
straight entity, or of the centre of a round entity with its radius. -/
def Values.numbersOf (s : Sketch) (v : Values) (i : Nat) : List Surd :=
  match s.entity? i with
  | some (.point _) => v.coords [i]
  | some (.line _ a b) | some (.segment _ a b) => v.coords [a, b]
  | some (.circle _ c) | some (.arc _ c _ _ _) => v.coords [c] ++ (v.radius? i).toList
  | none => []

/-- The numbers that checking a constraint on the values reads: those that place its entities, its
dimensions, and the cosine and sine of its angle. -/
def Constraint.numbers (s : Sketch) (v : Values) : Constraint → List Surd
  | .fixed p x y => v.numbersOf s p ++ [x, y]
  | .coincident p q | .parallel p q | .perpendicular p q | .equal p q | .onObject p q
  | .tangent p q _ => v.numbersOf s p ++ v.numbersOf s q
  | .distance p q d => v.numbersOf s p ++ v.numbersOf s q ++ [d]
  | .radius o r => v.numbersOf s o ++ [r]
  | .angle l m deg => v.numbersOf s l ++ v.numbersOf s m ++
    ((cosSin deg).map fun (c, si) => [c, si]).getD []
  | .horizontal l | .vertical l => v.numbersOf s l

/-- The numbers that deciding a choice on the values reads: the coordinates of its points. -/
def Choice.numbers (v : Values) (c : Choice) : List Surd := v.coords c.points

namespace Solve

/-- Nothing, or a refusal when the numbers `xs` that a step starts from (`what` says what it does:
"placing X") are written with more independent square roots than the budget allows. It is checked
before the step computes, since the time a step takes grows with the roots it combines. -/
def roomFor (s : Sketch) (b : Budget) (what : String) (xs : List Surd) (uses : List Nat) :
    Except Refusal Unit := do
  let n := rootCount xs
  if n > b.roots then
    throw (refuse s .tooLarge s!"{what} would start from numbers written with {n} \
      independent square roots, past the budget of {b.roots}: the constructions before it \
      combine too many roots for exact numbers" uses)

/-- What one step adds: the values after it, the growth of the points it placed, the choices that
it made moot (when it found one position), and the constraints it used. -/
structure Done where
  /-- The values after the step. -/
  values : Values
  /-- The growth of the points it placed. -/
  growth : List Growth
  /-- The choices it made moot. -/
  moot : List Nat
  /-- The constraints it used: its own, or those of the pair of loci that placed its point. -/
  uses : List Nat

/-- The positions where the loci `x` and `y` of the point `p` meet (`none` when they are one
curve), and the placed points they read, within the budget; `more` are the other numbers the step
reads (those of the choices that pick a position). -/
def meetPair (s : Sketch) (bud : Budget) (v : Values) (p : Nat) (x y : Locus) (more : List Surd)
    (uses : List Nat) : Except Refusal (Option (List P2) × List Nat) := do
  roomFor s bud s!"placing {s.nameOf p}" (x.numbers v ++ y.numbers v ++ more) uses
  return (meet (← shape s v uses x) (← shape s v uses y), refsOf x ++ refsOf y)

/-- The first of the pairs of loci `alts` of the point `p` that meet in points: the positions,
the placed points the loci read, and the constraints they use. -/
def meetAlts (s : Sketch) (bud : Budget) (v : Values) (p : Nat) (more : List Surd) :
    List (Locus × Locus × List Nat) → Except Refusal (Option (List P2 × List Nat × List Nat))
  | [] => return none
  | (x, y, uses) :: rest => do
    match ← meetPair s bud v p x y more uses with
    | (some cands, refs) => return some (cands, refs, uses)
    | (none, _) => meetAlts s bud v p more rest

/-- What one step adds (`Done`), or why it cannot be taken. Every step first counts the
independent roots of the numbers it reads (`roomFor`): its loci or lengths, and the points of the
choices that pick its position. A meeting whose two loci come out as one curve tries its other
pairs of loci in turn; the constraints of the pair that places the point are the ones the step
used. -/
def step (s : Sketch) (bud : Budget) (v : Values) : Step → Except Refusal Done
  | .fix p x y uses => let v := v.place p (x, y); return ⟨v, [grow v p], [], uses⟩
  | .same p q uses => do
    let v := v.place p (← point s v q)
    return ⟨v, [grow v p], [], uses⟩
  | .size o r uses => do
    roomFor s bud s!"finding the radius of {s.nameOf o}" (r.numbers v) uses
    let r ← len s v uses r
    if r.sign ≤ 0 then
      throw (refuse s .inconsistent s!"the radius of {s.nameOf o} comes out as {r}, not above \
        zero" uses)
    unless bud.admits r do
      throw (refuse s .tooLarge s!"the radius of {s.nameOf o} needs {widest r} terms, with \
        square roots nested {r.depth} deep, past the budget of {bud.terms} terms and {bud.depth} \
        deep" uses)
    return ⟨v.size o r, [], [], uses⟩
  | .meet p a b uses ds alts => do
    let more := ds.flatMap fun j => (s.choices[j]?.map (·.numbers v)).getD []
    let found ← match ← meetPair s bud v p a b more uses with
      | (some cands, refs) => pure (some (cands, refs, uses))
      | (none, _) => meetAlts s bud v p more alts
    let some (cands, refs, uses) := found
      | throw { kind := .underDetermined, unknowns := [.point p], constraints := uses, freedom := 1,
                message := s!"under-determined: the loci of {s.nameOf p} are one curve, so they \
                  do not fix it; {s.nameOf p} can still move along it (from: \
                  {"; ".intercalate (uses.map s.describe)})" }
    let (v', one) ← pick s (s.nameOf p) uses ds (v.place p) cands
      (suggest s v p refs.eraseDups)
    check bud v' [p] uses (if one then ds else [])
  | .touch p q c r d e uses ds => do
    let more := ds.flatMap fun j => (s.choices[j]?.map (·.numbers v)).getD []
    roomFor s bud s!"placing {s.nameOf p} and {s.nameOf q}"
      (v.coords [c, d] ++ r.numbers v ++ e.numbers v ++ more) uses
    let (c, r, d, e) := (← point s v c, ← len s v uses r, ← point s v d, ← len s v uses e)
    let cands := touching c r d e
    let cands := cands.foldl (fun acc x =>
      if acc.any fun y => same x.1 y.1 && same x.2 y.2 then acc else acc ++ [x]) []
    let (v', one) ← pick s s!"{s.nameOf p} and {s.nameOf q}" uses ds
      (fun x => (v.place p x.1).place q x.2) cands (fun _ => "")
    check bud v' [p, q] uses (if one then ds else [])
where
  /-- The values after placing `ps`, refused when a coordinate is past the budget. -/
  check (b : Budget) (v : Values) (ps : List Nat) (uses moot : List Nat) : Except Refusal Done := do
    let gs := ps.map (grow v)
    for g in gs do
      if g.depth > b.depth || g.terms > b.terms then
        throw (refuse s .tooLarge s!"{s.nameOf g.point} needs {g.terms} terms in a coordinate, \
          with square roots nested {g.depth} deep, past the budget of {b.terms} terms and \
          {b.depth} deep: the chain of constructions is too long for exact numbers" uses)
    return ⟨v, gs, moot, uses⟩

/-- The values after the steps, with the growth, the moot choices and the constraints used, or the
first refusal. -/
def steps (s : Sketch) (b : Budget) :
    List Step → Values × List Growth × List Nat × List Nat →
      Except Refusal (Values × List Growth × List Nat × List Nat)
  | [], acc => return acc
  | st :: rest, (v, gs, moot, used) => do
    let d ← step s b v st
    steps s b rest (d.values, gs ++ d.growth, moot ++ d.moot, used ++ d.uses)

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

/-- Check the size of each dimension before planning or taking any exact sign.
A fixed coordinate may contain one more root than a construction step can read. -/
def dimensions (s : Sketch) (budget : Budget) : Except Refusal Unit := do
  if s.entities.length > maxEntities || s.constraints.length > maxConstraints ||
      s.choices.length > maxConstraints then
    throw (refuse s .malformed (s.malformed.getD "too many entities, constraints or choices"))
  for (c, k) in s.constraints.zipIdx do
    let dims := match c with
      | .fixed _ x y => [x, y]
      | .distance _ _ d | .radius _ d => [d]
      | _ => []
    unless dims.all (fun d => budget.admits d && rootCount [d] ≤ budget.checked) do
      throw {
        kind := .tooLarge, constraints := [k],
        message := s!"constraint {k}: a dimension is past the budget of {budget.terms} terms, \
          depth {budget.depth} or {budget.checked} roots per path or comparison" }

/-- Two lengths in tenths, `x` and `y`, the longer one from 10 to 20: a right triangle with these
sides has an angle near `deg` degrees at the end of `x`, for `deg` between 0 and 90. Nothing where
the shorter one would be too short to come near. The numbers are for a message, so the sine and the
cosine are sums of a few terms. -/
def triangle? (deg : Rat) : Option (Nat × Nat) := do
  guard (0 < deg && deg < 90)
  let flat := decide (deg ≤ 45)
  -- the smaller of the two angles, in radians, with a denominator that keeps the sums short
  let r : Rat := (if flat then deg else 90 - deg) * 355 / 113 / 180
  let r : Rat := (r * 1000000).floor / 1000000
  let tan : Rat := (r - r ^ 3 / 6 + r ^ 5 / 120 - r ^ 7 / 5040) /
    (1 - r ^ 2 / 2 + r ^ 4 / 24 - r ^ 6 / 720 + r ^ 8 / 40320)
  let short := fun (n : Nat) => ((n : Rat) * tan + 1 / 2).floor.toNat
  let off := fun (n : Nat) => ((short n : Rat) / n - tan).abs
  let n := (List.range 101).foldl (init := 100) fun n k =>
    if off (100 + k) < off n then 100 + k else n
  guard (off n * 20 < tan)
  return if flat then (n, short n) else (short n, n)

/-- What to write in place of the angle `deg`, which has no exact cosine and sine. -/
def instead (deg : Rat) : String :=
  let turn := deg.abs - 180 * (deg.abs / 180).floor
  let sharp := if turn ≤ 90 then turn else 180 - turn
  let told := fun (n : Nat) => if n % 10 == 0 then s!"{n / 10}" else s!"{n / 10}.{n % 10}"
  match triangle? sharp with
  | none => ""
  | some (x, y) =>
    let of_ := if turn ≤ 90 then "" else " with the first line carried on backwards"
    s!". Give two lengths in its place: {told x} along the first line and {told y} square to it \
      make an angle near it{of_}"

/-- Check support and depth before constructing exact cosines or sines. The planner
can detect conflicting directions using rational angles alone. -/
def angles (s : Sketch) (budget : Budget) : Except Refusal Unit := do
  for (c, k) in s.constraints.zipIdx do
    if let .angle _ _ deg := c then
      -- A reduced multiple of three halved repeatedly has a power of two as denominator.
      unless deg.num % 3 == 0 && deg.den == 2 ^ deg.den.log2 do
        throw (refuse s .notExact
          s!"the angle {deg}° has no exact cosine and sine{instead deg}" [k])
      if deg.den.log2 > budget.depth then
        throw (refuse s .tooLarge s!"the angle {deg}° needs square roots nested more than \
          {budget.depth} deep, past the budget" [k])

/-- Check the combined size of each comparison before evaluation. Check angle depth with
`angles` first. -/
def comparisons (s : Sketch) (v : Values) (budget : Budget) : Except Refusal Unit := do
  let cons := s.all
  -- every check within the budget, before it is computed: one root more than a step starts from,
  -- for the root that the step which placed a point added
  for (c, k) in cons.zipIdx do
    let n := rootCount (c.numbers s v)
    if n > budget.checked then
      throw (refuse s .tooLarge s!"checking {s.describe k} would read numbers written with {n} \
        independent square roots, past the budget of {budget.checked}: it combines numbers \
        that are too large to compare exactly" [k])
  for c in s.choices do
    let n := rootCount (c.numbers v)
    if n > budget.checked then
      throw (refuse s .tooLarge s!"checking the choice \"{c.describe s}\" would read numbers \
        written with {n} independent square roots, past the budget of {budget.checked}: it \
        combines numbers that are too large to compare exactly")
  for (e, i) in s.entities.zipIdx do
    if let some (a, b) := e.ends?.orElse fun _ => match e with
        | .arc _ _ a b _ => some (a, b)
        | _ => none then
      let n := rootCount (v.coords [a, b])
      if n > budget.checked then
        throw (refuse s .tooLarge s!"checking that the ends of {s.nameOf i} are at two places \
          would read numbers written with {n} independent square roots, past the budget of \
          {budget.checked}: it combines numbers that are too large to compare exactly")

end Solve

open Solve in
/-- The exact solution of a sketch, or why there is none. Every dimension is first checked against
the budget. The plan's steps run in exact numbers, each within the budget, and the choices pick
among the positions a step finds. Then the numbers that each check reads are counted against the
budget, and every constraint and every choice is checked exactly on the values found. A
constraint that no step used is extra and makes the sketch over-determined: the refusal says of each
whether it repeats what the others fix or conflicts with it. A constraint a step used that breaks
on the values found means that an extra one conflicts (a step may rest on a direction that an extra
constraint gives), and is refused as over-determined; with no conflicting extra constraint it is a
fault of the solver. -/
def solve (s : Sketch) (budget : Budget := {}) : Except Refusal Solution := do
  dimensions s budget
  let p ← plan s
  angles s budget
  let cons := s.all
  let (v, growth, moot, used) ←
    steps s budget p.steps (Values.empty s.entities.length, [], [], [])
  comparisons s v budget
  let extra := (List.range cons.length).filter (!used.contains ·)
  let verdicts := extra.map fun k => (k, cons[k]? >>= (·.holds s v))
  let conflicting := verdicts.any fun (_, h) => h == some false
  let says := verdicts.map fun (k, h) =>
    match h with
    | some true => s!"{s.describe k} repeats what the others fix"
    | some false => s!"{s.describe k} conflicts with the others"
    | none => s!"{s.describe k} cannot be checked exactly"
  -- every constraint a step used holds; when one breaks, an extra one conflicts, or it is a fault
  let broken := used.eraseDups.filterMap fun k =>
    match cons[k]? >>= (·.holds s v) with
    | some true => none
    | h => some (k, h)
  if let some (k, h) := broken.head? then
    if h.isNone then throw (refuse s .notExact "a constraint cannot be checked exactly" [k])
    if conflicting then
      throw { kind := .overDetermined, constraints := extra ++ broken.map (·.1),
              message := s!"over-determined: {"; ".intercalate says}; so the values found from \
                the others break {"; ".intercalate (broken.map (s.describe ·.1))}" }
    if (cons[k]?).any (fun c => !c.distinctCircles s v) then
      throw (refuse s .inconsistent "one circle cannot be tangent to itself" [k])
    throw (refuse s .fault s!"the values found break a constraint a step used: a fault of the \
      solver" [k])
  if let some r := degenerate s v then throw r
  -- the extra constraints repeat or conflict
  unless extra.isEmpty do
    throw { kind := .overDetermined, constraints := extra,
            message := s!"over-determined: {"; ".intercalate says}" }
  -- every choice holds, strictly unless a step found one position
  let bits := Choice.mask s.choices.length moot
  for (c, j) in s.choices.zipIdx do
    unless c.accepts v bits j do
      throw { kind := .inconsistent,
              message := s!"the choice \"{c.describe s}\" does not hold on the values found" }
  return { sketch := s, plan := p, values := v, growth, moot, budget }

end Sketch
