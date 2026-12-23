/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import SketchNumeric.Iteration
import Sketch
import LeanKernel.Trace
import LeanKernel.Interval

/-!
# Sketch equations in floating point

Each point contributes two entries and each radius one, in entity order. Compute the indices
and the constants of the equations once per solve. Angles are modulo a half turn, so their
error is a signed sine. Use the same supporting lines and circles as the exact checker.
-/

namespace Sketch.Numeric

open LeanKernel

/-- A point or displacement in the preview. -/
abbrev Point := Float × Float

/-- First coordinate of each entity in the vector, and total scalar count. -/
structure Layout where
  /-- The first index for each entity. Straight entities have no entries. -/
  offsets : Array Nat
  /-- Number of coordinates and radii. -/
  count : Nat

/-- Assign consecutive entries to the unknowns. -/
def layout (s : Sketch) : Layout :=
  s.entities.foldl (fun l e =>
    let width := if e.isPoint then 2 else if e.centre?.isSome then 1 else 0
    ⟨l.offsets.push l.count, l.count + width⟩) ⟨#[], 0⟩

/-- One model unit in multiples of the smallest positive binary64 number. -/
private def scale : Nat := 2 ^ 1074

/-- Read a finite binary64 value as an integer in units of `2⁻¹⁰⁷⁴`. The biased exponent
of a normal value gives the shift of its 53-bit significand, plus one. Subnormals have
no implicit leading bit and need no shift. -/
private def units (x : Float) : Int :=
  let bits := x.abs.toBits.toNat
  let e := bits >>> 52
  let n := if e == 0 then bits else ((bits % 2^52) + 2^52) <<< (e - 1)
  if x < 0 then -(n : Int) else n

/-- Convert only after combining the terms of a checked number. The entire enclosure
must be within one hundredth of the fit tolerance of the represented value. -/
def scalar (a : Surd) : Except String Float := do
  for bits in [128, 512, 2048] do
    let i := Iv.ofSurd a bits
    let x := Rat.float ((i.lo + i.hi) / 2)
    if x.isFinite then
      let q := mkRat (units x) scale
      let e : Rat := 1 / 10^10
      if q - e ≤ i.lo && i.hi ≤ q + e then return x
  throw "a dimension or solution value cannot be converted within the numeric tolerance"

/-- Convert an exact solution to a starting vector. Refuse missing, oversized or invalid
values and values that cannot be represented within the conversion tolerance. -/
def start (sol : Solution) : Except String Vector := do
  let v := sol.values
  unless v.complete sol.sketch && v.small {} && v.valid do throw "invalid numeric start"
  let mut x := #[]
  for u in sol.sketch.unknowns do
    match u with
    | .point i =>
      let some p := v.point? i | throw "missing point"
      x := (x.push (← scalar p.1)).push (← scalar p.2)
    | .radius i =>
      let some r := v.radius? i | throw "missing radius"
      x := x.push (← scalar r)
  return x

/-- Read a point in a vector that matches the layout. -/
def Layout.point (l : Layout) (x : Vector) (i : Nat) : Point :=
  let j := l.offsets.getD i x.size
  (x.getD j 0, x.getD (j + 1) 0)

/-- Displacement from the second point to the first. -/
private def sub (p q : Point) : Point := (p.1 - q.1, p.2 - q.2)

/-- Scale by the larger component before squaring. -/
private def norm (v : Point) : Float :=
  let n := max v.1.abs v.2.abs
  if n == 0 then 0 else
    let (x, y) := (v.1 / n, v.2 / n)
    n * (x * x + y * y).sqrt

/-- Signed area of the parallelogram. -/
private def cross (u v : Point) : Float := u.1 * v.2 - u.2 * v.1

/-- Scalar product. -/
private def along (u v : Point) : Float := u.1 * v.1 + u.2 * v.2

/-- A zero direction fails the geometry test. Never turn overflow into a zero direction. -/
private def unit (v : Point) : Point :=
  let n := norm v
  if !n.isFinite then (0 / 0, 0 / 0) else
    let d := max 1e-12 n
    (v.1 / d, v.2 / d)

/-- Difference in binary units without rounding the subtraction. -/
private def delta (p q : Point) : Int × Int := (units p.1 - units q.1, units p.2 - units q.2)

/-- Squared length in binary units. -/
private def square (v : Int × Int) : Int := v.1 * v.1 + v.2 * v.2

/-- Length rounded down by less than one binary unit. -/
private def length (p q : Point) : Int := (square (delta p q)).toNat.sqrt

/-- At this magnitude a few hundred rounding steps can exceed the fit tolerance. For
large operands, subtract lengths in binary units before converting the difference. -/
private def large (x : Float) : Bool := x.abs > 131072

/-- Error in a length, with a target given by one dimension or a sum or difference of radii. -/
private def lengthError (p q : Point) (a : Float) (b : Float := 0) (inner := false) : Float :=
  let d := norm (sub p q)
  if !d.isFinite then d else
  if large d || large a || large b then
    let target : Int := if inner then (units a - units b).natAbs else units a + units b
    Rat.float (mkRat (length p q - target) scale)
  else d - (if inner then (a - b).abs else a + b)

/-- Difference of two lengths, including nearly equal long edges. -/
private def difference (p q r s : Point) : Float :=
  let (a, b) := (norm (sub p q), norm (sub r s))
  if a.isFinite && b.isFinite && (large a || large b) then
    Rat.float (mkRat (length p q - length r s) scale)
  else a - b

/-- Distance from a line minus its target, signed for incidence. In a long projection
compute the square of the distance as a quotient before taking the integer square root. -/
private def lineError (a b p : Point) (t : Float) : Float :=
  let (u, v) := (sub b a, sub p a)
  let d := cross (unit u) v
  if !d.isFinite then d else
  if (large v.1 || large v.2 || large t) && norm u > 0 then
    let (r, s) := (delta b a, delta p a)
    let k := r.1 * s.2 - r.2 * s.1
    let m : Int := ((k * k / square r).toNat).sqrt
    Rat.float (mkRat (if t == 0 && k < 0 then -m else m - units t) scale)
  else if t == 0 then d else d.abs - t

/-- Errors of one constraint in a well-formed sketch. -/
private def errors (s : Sketch) (l : Layout) (c : Constraint) :
    Except String (List (Vector → Float)) := do
  let pt := fun x i => l.point x i
  let rad := fun (x : Vector) i => x.getD (l.offsets.getD i x.size) 0
  let center := fun i => ((s.entity? i).bind Entity.centre?).getD 0
  let ends := fun i => ((s.entity? i).bind Entity.ends?).getD (0, 0)
  let dir := fun i => let (a, b) := ends i; fun x => sub (pt x b) (pt x a)
  let dist : Nat → Nat → Vector → Float → Float := fun i p =>
    let (a, b) := ends i
    fun x => lineError (pt x a) (pt x b) (pt x p)
  match c with
  | .fixed p a b =>
    let (u, v) := (← scalar a, ← scalar b)
    return [(fun x => (pt x p).1 - u), (fun x => (pt x p).2 - v)]
  | .coincident p q =>
    return [(fun x => (pt x p).1 - (pt x q).1), (fun x => (pt x p).2 - (pt x q).2)]
  | .distance p q d =>
    let t ← scalar d
    if s.isPoint q then return [fun x => lengthError (pt x p) (pt x q) t]
    else
      let f := dist q p
      return [fun x => f x t]
  | .radius i r => let t ← scalar r; return [fun x => rad x i - t]
  | .angle a b deg =>
    let t := LeanKernel.Rat.float (deg - 180 * (deg / 180).floor) * 3.141592653589793 / 180
    let (co, si) := (t.cos, t.sin)
    let (f, g) := (dir a, dir b)
    return [fun x =>
      let (u, v) := unit (f x)
      cross (co * u - si * v, si * u + co * v) (unit (g x))]
  | .parallel a b | .perpendicular a b =>
    let (f, g) := (dir a, dir b)
    let op := match c with | .parallel .. => cross | _ => along
    return [fun x => op (unit (f x)) (unit (g x))]
  | .horizontal a => let f := dir a; return [fun x => (f x).2]
  | .vertical a => let f := dir a; return [fun x => (f x).1]
  | .equal a b =>
    if s.isRound a then return [fun x => rad x a - rad x b]
    else
      let ((p, q), (r, t)) := (ends a, ends b)
      return [fun x => difference (pt x p) (pt x q) (pt x r) (pt x t)]
  | .onObject p i =>
    if s.isStraight i then return [fun x => dist i p x 0]
    else
      let a := center i
      return [fun x => lengthError (pt x p) (pt x a) (rad x i)]
  | .tangent a b inner =>
    if s.isRound a && s.isRound b then
      let (p, q) := (center a, center b)
      return [fun x => lengthError (pt x p) (pt x q) (rad x a) (rad x b) inner]
    else
      let (i, j) := if s.isStraight a then (a, b) else (b, a)
      let f := dist i (center j)
      return [fun x => f x (rad x j)]

/-- The places in a vector of the coordinates and radii of the entity `i`: those of its points, and
its radius. -/
def Layout.places (s : Sketch) (l : Layout) (i : Nat) : List Nat :=
  let own := l.offsets.getD i 0
  let point := fun p => let o := l.offsets.getD p 0; [o, o + 1]
  match s.entity? i with
  | some (.point _) => point i
  | some (.line _ a b) | some (.segment _ a b) => point a ++ point b
  | some (.circle _ c) => own :: point c
  | some (.arc _ c a b _) => own :: (point c ++ point a ++ point b)
  | none => []

/-- The scalar equations of one constraint in a well-formed sketch. They depend only on the entities
that the constraint names. -/
def equations (s : Sketch) (l : Layout) (c : Constraint) : Except String (List Equation) := do
  let all := c.names.flatMap (l.places s)
  let reads := ((List.range l.count).filter all.contains).toArray
  return (← errors s l c).map (⟨reads, ·⟩)

/-- Tolerance in model units for lengths and in signed sine for angles. -/
def tolerance : Float := 1e-8

/-- Finite values, positive radii, distinct ends and distinct centers at circle tangencies.
Use the tolerance as a safety margin. -/
def regular (s : Sketch) (l : Layout) (x : Vector) : Bool :=
  let apart := fun a b =>
    let d := norm (sub (l.point x a) (l.point x b))
    d.isFinite && d > tolerance
  x.size == l.count && x.all Float.isFinite &&
    (s.entities.zipIdx.all fun (e, i) =>
      (!e.centre?.isSome || x[l.offsets[i]!]! > tolerance) &&
      match e with
      | .line _ a b | .segment _ a b | .arc _ _ a b _ => apart a b
      | _ => true) &&
    s.constraints.all fun
      | .tangent a b _ =>
        match (s.entity? a).bind Entity.centre?, (s.entity? b).bind Entity.centre? with
        | some p, some q => apart p q
        | _, _ => true
      | _ => true

/-- Choices that would have to change and those too close to call. -/
structure Branch where
  /-- Source index and proposed opposite choice for each negative sign. -/
  changes : List (Nat × Choice) := []
  /-- Source indices whose sign is uncertain. -/
  uncertain : List Nat := []
deriving Inhabited, Repr

/-- Measure each sign on the represented coordinates in binary units. Compare the square
of the projection numerator with the squared tolerance times the squared reference length.
No normalization or rounding can move a choice across the boundary. -/
def branch (s : Sketch) (l : Layout) (x : Vector) : Branch := Id.run do
  if x.size != l.count || !x.all Float.isFinite then
    return { uncertain := List.range s.choices.length }
  let point := l.point x
  let eps := units tolerance
  let axis := fun (vertical : Bool) p a =>
    let component := fun (q : Point) => if vertical then q.2 else q.1
    let (u, v) := (component (point p), component (point a))
    let k := units u - units v
    if !(u - v).isFinite || k.natAbs ≤ eps.natAbs then 0 else k
  let project := fun (side : Bool) p a b =>
    let (o, q, t) := (point a, point b, point p)
    if !(norm (sub q o)).isFinite || !(norm (sub t o)).isFinite then 0 else
    let (u, v) := (delta q o, delta t o)
    let k := if side then u.1 * v.2 - u.2 * v.1 else u.1 * v.1 + u.2 * v.2
    let n := square u
    if n ≤ eps * eps || k * k ≤ eps * eps * n then 0 else k
  let mut report : Branch := {}
  for (c, i) in s.choices.zipIdx do
    let (d, other) : Int × Choice := match c with
      | .left p a b => (project true p a b, .right p a b)
      | .right p a b => (-project true p a b, .left p a b)
      | .ahead p a b => (project false p a b, .behind p a b)
      | .behind p a b => (-project false p a b, .ahead p a b)
      | .east p a => (axis false p a, .west p a)
      | .west p a => (-axis false p a, .east p a)
      | .north p a => (axis true p a, .south p a)
      | .south p a => (-axis true p a, .north p a)
    if d == 0 then
      report := { report with uncertain := i :: report.uncertain }
    else if d < 0 then
      report := { report with changes := (i, other) :: report.changes }
  return report

end Sketch.Numeric
