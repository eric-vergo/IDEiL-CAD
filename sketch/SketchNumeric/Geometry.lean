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
private def convert (a : Surd) : Except String Float := do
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
      x := (x.push (← convert p.1)).push (← convert p.2)
    | .radius i =>
      let some r := v.radius? i | throw "missing radius"
      x := x.push (← convert r)
  return x

/-- Read a point in a vector that matches the layout. -/
def Layout.point (l : Layout) (x : Vector) (i : Nat) : Point :=
  let j := l.offsets.getD i x.size
  (x.getD j 0, x.getD (j + 1) 0)

/-- Displacement from the second point to the first. -/
private def sub (p q : Point) : Point := (p.1 - q.1, p.2 - q.2)

/-- Euclidean length. -/
private def norm (v : Point) : Float := (v.1 * v.1 + v.2 * v.2).sqrt

/-- Signed area of the parallelogram. -/
private def cross (u v : Point) : Float := u.1 * v.2 - u.2 * v.1

/-- Scalar product. -/
private def along (u v : Point) : Float := u.1 * v.1 + u.2 * v.2

/-- Unit direction away from degeneracy. A zero direction fails the final geometry test. -/
private def unit (v : Point) : Point :=
  let n := max 1e-12 (norm v)
  (v.1 / n, v.2 / n)

/-- Errors of one constraint in a well-formed sketch. -/
def equations (s : Sketch) (l : Layout) (c : Constraint) : Except String (List Equation) := do
  let pt := fun x i => l.point x i
  let rad := fun (x : Vector) i => x.getD (l.offsets.getD i x.size) 0
  let center := fun i => ((s.entity? i).bind Entity.centre?).getD 0
  let ends := fun i => ((s.entity? i).bind Entity.ends?).getD (0, 0)
  let dir := fun i => let (a, b) := ends i; fun x => sub (pt x b) (pt x a)
  let dist := fun i p =>
    let a := (ends i).1
    let d := dir i
    fun x => cross (unit (d x)) (sub (pt x p) (pt x a))
  match c with
  | .fixed p a b =>
    let (u, v) := (← convert a, ← convert b)
    return [(fun x => (pt x p).1 - u), (fun x => (pt x p).2 - v)]
  | .coincident p q =>
    return [(fun x => (pt x p).1 - (pt x q).1), (fun x => (pt x p).2 - (pt x q).2)]
  | .distance p q d =>
    let t ← convert d
    if s.isPoint q then return [fun x => norm (sub (pt x p) (pt x q)) - t]
    else
      let f := dist q p
      if t == 0 then return [f] else return [fun x => (f x).abs - t]
  | .radius i r => let t ← convert r; return [fun x => rad x i - t]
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
      let (f, g) := (dir a, dir b)
      return [fun x => norm (f x) - norm (g x)]
  | .onObject p i =>
    if s.isStraight i then return [dist i p]
    else
      let a := center i
      return [fun x => norm (sub (pt x p) (pt x a)) - rad x i]
  | .tangent a b inner =>
    if s.isRound a && s.isRound b then
      let (p, q) := (center a, center b)
      return [fun x => norm (sub (pt x p) (pt x q)) -
        (if inner then (rad x a - rad x b).abs else rad x a + rad x b)]
    else
      let (i, j) := if s.isStraight a then (a, b) else (b, a)
      let f := dist i (center j)
      return [fun x => (f x).abs - rad x j]

/-- Tolerance in model units for lengths and in signed sine for angles. -/
def tolerance : Float := 1e-8

/-- Finite values, positive radii, distinct ends and distinct centers at circle tangencies.
Use the tolerance as a safety margin. -/
def regular (s : Sketch) (l : Layout) (x : Vector) : Bool :=
  let apart := fun a b => norm (sub (l.point x a) (l.point x b)) > tolerance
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

/-- Measure the signed distance for each choice, keeping a band of uncertainty around zero. -/
def branch (s : Sketch) (l : Layout) (x : Vector) : Branch := Id.run do
  let delta := fun p a => sub (l.point x p) (l.point x a)
  let project := fun (op : Point → Point → Float) p a b =>
    let u := delta b a
    if norm u ≤ tolerance then 0 else op (unit u) (delta p a)
  let side := project cross
  let forward := project along
  let mut report : Branch := {}
  for (c, i) in s.choices.zipIdx do
    let (d, other) : Float × Choice := match c with
      | .left p a b => (side p a b, .right p a b)
      | .right p a b => (-side p a b, .left p a b)
      | .ahead p a b => (forward p a b, .behind p a b)
      | .behind p a b => (-forward p a b, .ahead p a b)
      | .east p a => ((delta p a).1, .west p a)
      | .west p a => (-(delta p a).1, .east p a)
      | .north p a => ((delta p a).2, .south p a)
      | .south p a => (-(delta p a).2, .north p a)
    if !d.isFinite || d.abs ≤ tolerance then
      report := { report with uncertain := i :: report.uncertain }
    else if d < 0 then
      report := { report with changes := (i, other) :: report.changes }
  return report

end Sketch.Numeric
