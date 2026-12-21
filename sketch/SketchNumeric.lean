/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import SketchNumeric.Geometry

/-!
# Approximate sketch previews

`Sketch.Numeric.solve` gives a local fit and diagnostics, including the constraints with
dependent rows or large errors. A preview never rewrites a choice. During a drag use the
last preview vector as the next start. On release use the exact source sketch, including any
dimension edits. Only the exact solver and checker can supply an exact result.

`Sketch.Numeric.extrude` is a separate, approximate path for a polygon that the exact
planner cannot construct. It keeps the floating-point calculation in the solid's term so
that the CAD command reports the weaker label.
-/

namespace Sketch.Numeric

open LeanKernel

/-- An approximate fit and local linear diagnostics. Constraint indices refer to `Sketch.all`. -/
structure Fit where
  /-- Coordinates and radii in unknown order. -/
  values : Vector
  /-- Maximum absolute scalar error. -/
  residual : Float
  /-- Scalar unknown count minus local numerical rank. -/
  freedom : Nat
  /-- Satisfied constraints that add no independent equation after the preceding rows. -/
  redundant : List Nat
  /-- Constraints with an error larger than the tolerance in at least one row. -/
  conflicting : List Nat
  /-- Whether the entities are nondegenerate at the fit. -/
  regular : Bool
  /-- Signs at the fit. -/
  branch : Branch

/-- The fit meets the tolerance and geometry tests and has only strictly positive choices. -/
def Fit.usable (f : Fit) : Bool :=
  f.regular && f.residual ≤ tolerance && f.branch.changes.isEmpty && f.branch.uncertain.isEmpty

/-- Refuse malformed data and limit dense work to 128 scalar unknowns and 384 equations. -/
private def prepare (s : Sketch) (x : Vector) : Except String (Layout × Array Equation) := do
  if let .error r := Solve.dimensions s {} (exactAngles := false) then throw r.message
  if let some why := s.malformed then throw why
  let l := layout s
  if l.count > 128 || (s.all.map Constraint.equations).sum > 384 then
    throw "sketch too large for dense numeric iteration"
  unless x.size == l.count && x.all Float.isFinite do
    throw "expected a finite starting value for each coordinate and radius"
  return (l, (← s.all.mapM (equations s l)).flatten.toArray)

/-- Diagnose the original constraints, excluding any temporary drag equations. -/
private def diagnose (s : Sketch) (l : Layout) (eqs : Array Equation) (x : Vector) :
    Except String Fit := do
  let errors := eqs.map fun f => (f x).abs
  let j := jacobian eqs x
  unless x.all Float.isFinite && errors.all Float.isFinite && j.all (·.all Float.isFinite) do
    throw "nonfinite numeric result"
  let pivots := independent j
  let mut redundant := []
  let mut conflicting := []
  let mut row := 0
  for (c, i) in s.all.zipIdx do
    let rows := List.range' row c.equations
    if rows.any (fun k => errors[k]! > tolerance) then
      conflicting := i :: conflicting
    else if !rows.any pivots.contains then
      redundant := i :: redundant
    row := row + c.equations
  return { values := x, residual := errors.foldl max 0, freedom := l.count - pivots.size,
           redundant := redundant.reverse, conflicting := conflicting.reverse,
           regular := regular s l x, branch := branch s l x }

/-- Fit a sketch from the given starting vector. The result is approximate and can have
conflicts, degeneracies or wrong signs. Test `Fit.usable` before taking its values. -/
def solve (s : Sketch) (x : Vector) : Except String Fit := do
  let (l, eqs) ← prepare s x
  diagnose s l eqs (minimize eqs x)

/-- The visible fit stays on the starting side. The separate report describes the attempted
motion, including the opposite choices that would hold at a crossing. -/
structure Preview where
  /-- The fit to display, or the starting values with their current errors if blocked. -/
  visible : Fit
  /-- Choices at the blocked point or fit, if any. -/
  blocked : Option Branch := none

/-- Whether a branch report has no negative or uncertain sign. -/
private def clear (b : Branch) : Bool := b.changes.isEmpty && b.uncertain.isEmpty

/-- Preview a dimension edit (pass the edited sketch), or drag a point. First try to fix
the point to the cursor. If infeasible, project from the cursor by damped least squares.
Each step penalizes motion in every coordinate equally. Unrelated free points stay put.
Negative or uncertain signs hold the previous pose. A negative starting sign is an error. -/
def preview (s : Sketch) (x : Vector) (drag : Option (Nat × Point) := none) :
    Except String Preview := do
  let (l, eqs) ← prepare s x
  let before := branch s l x
  unless before.changes.isEmpty do throw "start the drag on the selected branch"
  unless before.uncertain.isEmpty do return ⟨← diagnose s l eqs x, some before⟩
  let mut next := x
  if let some (p, a, b) := drag then
    unless s.isPoint p && a.isFinite && b.isFinite do throw "expected a point and finite target"
    let i := l.offsets[p]!
    let target := (x.set! i a).set! (i + 1) b
    let wanted := branch s l target
    unless clear wanted do return ⟨← diagnose s l eqs x, some wanted⟩
    let withPin := (eqs.push (fun y => y[i]! - a)).push (fun y => y[i+1]! - b)
    let pinned := minimize withPin target
    next := if withPin.all (fun f => (f pinned).abs ≤ tolerance) then pinned
      else minimize eqs target
  else
    next := minimize eqs x
  let fit ← diagnose s l eqs next
  unless clear fit.branch do return ⟨← diagnose s l eqs x, some fit.branch⟩
  return ⟨fit, none⟩

/-- Solve the source sketch on release and independently check the result. A drag cannot
write a value or a choice into the sketch. A free sketch still has no exact solution here. -/
def release (s : Sketch) : Except Sketch.Refusal Solution := do
  let sol ← s.solve
  if let some why := s.rejection sol.values sol.moot then
    throw { kind := .inconsistent, message := why }
  return sol

/-- Round a coordinate to a thousandth of a model unit. -/
private def rounded (x : Float) : Surd :=
  let magnitude := Surd.ofRat (mkRat (x.abs * 1000).round.toUInt64.toNat 1000)
  if x < 0 then -magnitude else magnitude

/-- An approximate solid from a nearby polygon. Require a usable fit and a refusal of the
exact planner as not constructible. Recheck the rounded polygon for simplicity before extrusion.
Refuse arcs because rounding their ends independently can change their radii. -/
def extrude (s : Sketch) (x : Vector) (lo hi : Surd) : Except String Solid := do
  let fit ← solve s x
  -- Keep the rounded integer within the consecutive integers representable by a float.
  unless fit.usable && fit.values.all (fun t => t.abs * 1000 < 9007199254740992) do
    throw "no usable approximate fit"
  let outside : Bool := match s.plan with
    | .error { kind := .notConstructible, .. } => true
    | _ => false
  unless outside do
    throw "numeric fallback requires a sketch outside the construction steps"
  let l := layout s
  let mut constraints := []
  for (e, i) in s.entities.zipIdx do
    match e with
    | .point _ =>
      let p := l.point fit.values i
      constraints := Constraint.fixed i (rounded p.1) (rounded p.2) :: constraints
    | .arc .. | .circle .. => throw "numeric extrusion needs a polygon without round entities"
    | _ => pure ()
  let nearby : Sketch := { entities := s.entities, constraints := constraints.reverse }
  let result := do
    let sol ← nearby.solve
    sol.extrude lo hi
  result.mapError (·.message)

end Sketch.Numeric
