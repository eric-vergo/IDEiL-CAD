/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import SketchNumeric.Geometry

/-!
# Approximate sketch previews

`Sketch.Numeric.solve` gives a local fit and diagnostics, including the constraints with
dependent rows or large errors. A preview never rewrites a choice. During a drag use the
last preview vector as the next start. On release use the exact source sketch, including any
dimension edits. Only the exact solver and checker can supply an exact result.

`Sketch.Numeric.drawing` gives numbers for every sketch, solved or not, and says whether they are
those of the exact solution. A fit starts from what is known: the values that the construction steps
find, then the places, then points spread on a spiral of the size of the sketch's dimensions.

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
  if let .error r := Solve.dimensions s {} then throw r.message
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
  let errors := eqs.map fun f => (f.error x).abs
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

/-- The sum of squared errors at which one move of a live drag is finished. Every constraint then
holds within `tolerance`, and the coordinates at a tangency are right to about four digits after the
point. -/
def quick : Float := 1e-20

/-- The numbers of `preview` and the choices at the blocked point or fit, if any. -/
private def pose (s : Sketch) (l : Layout) (eqs : Array Equation) (x : Vector)
    (drag : Option (Nat × Point)) (stop : Float) : Except String (Vector × Option Branch) := do
  let before := branch s l x
  unless before.changes.isEmpty do throw "start the drag on the selected branch"
  unless before.uncertain.isEmpty do return (x, some before)
  let mut next := x
  if let some (p, a, b) := drag then
    unless s.isPoint p && a.isFinite && b.isFinite do throw "expected a point and finite target"
    let i := l.offsets[p]!
    let target := (x.set! i a).set! (i + 1) b
    let wanted := branch s l target
    unless clear wanted do return (x, some wanted)
    let withPin := (eqs.push ⟨#[i], fun y => y[i]! - a⟩).push ⟨#[i + 1], fun y => y[i+1]! - b⟩
    -- a target out of reach is given up as soon as the errors stay
    let pinned := minimize withPin target stop (gain := 1e-2)
    next := if withPin.all (fun f => (f.error pinned).abs ≤ tolerance) then pinned
      else minimize eqs target stop
  else
    next := minimize eqs x stop
  unless next.all Float.isFinite && eqs.all (fun f => (f.error next).isFinite) do
    throw "nonfinite numeric result"
  let reached := branch s l next
  return if clear reached then (next, none) else (x, some reached)

/-- Preview a dimension edit (pass the edited sketch), or drag a point. First try to fix
the point to the cursor. If infeasible, project from the cursor by damped least squares.
Each step penalizes motion in every coordinate equally. Unrelated free points stay put.
Negative or uncertain signs hold the previous pose. A negative starting sign is an error.
`stop` is the sum of squared errors at which the fit is finished: the moves of a live drag take a
larger one (`quick`). -/
def preview (s : Sketch) (x : Vector) (drag : Option (Nat × Point) := none)
    (stop : Float := enough) :
    Except String Preview := do
  let (l, eqs) ← prepare s x
  let (v, blocked) ← pose s l eqs x drag stop
  return ⟨← diagnose s l eqs v, blocked⟩

/-- One move of a live drag of the point `p` to `to`: the values of `preview` and the choices that
block it, if any, without the diagnosis of the fit, which takes longer than the fit. -/
def follow (s : Sketch) (x : Vector) (p : Nat) (to : Point) :
    Except String (Vector × Option Branch) := do
  let (l, eqs) ← prepare s x
  pose s l eqs x (some (p, to)) quick

/-- The exact solution of the source sketch, by its constraints or by its places (`Sketch.settle`),
checked again by itself. A drag writes no value and no choice into the sketch. A free sketch whose
places do not lead to an exact solution has none here. -/
def release (s : Sketch) : Except Sketch.Refusal Solution := do
  let sol ← s.settle
  if let some why := s.rejection sol.values sol.moot then
    throw { kind := .inconsistent, message := why }
  return sol

/-- The numbers a sketch is drawn with. -/
structure Drawing where
  /-- Coordinates and radii in unknown order (`Sketch.Numeric.layout`). -/
  values : Vector
  /-- True when they are the values of a solution that the exact checker accepts, rounded to
  floating point. -/
  exact : Bool
  /-- True when a fit meets every constraint and choice within the tolerance. -/
  usable : Bool
  /-- The written constraints that do not hold on the values, when no fit meets them all. -/
  broken : List Nat := []

/-- A typical length of the sketch: the largest of its distances, radii and coordinates, at least
one. -/
private def size (s : Sketch) : Float :=
  let read := fun (x : Surd) => match scalar x with | .ok v => v.abs | .error _ => 0
  let dims := s.constraints.flatMap fun
    | .fixed _ x y => [read x, read y]
    | .distance _ _ d => [read d]
    | .radius _ r => [read r]
    | _ => []
  let dims := dims ++ s.places.flatMap fun (_, x, y) => [read x, read y]
  dims.foldl max 1

/-- A starting vector: the exact values found, the places, the radii written, and points on a spiral
turned by `turn` for the rest. -/
def guess (s : Sketch) (turn : Float := 0) : Vector :=
  let cx := Plan.Ctx.of s
  let runs := (Solve.dimensions s {}).toBool && s.malformed.isNone && (Solve.angles s {}).toBool
  let found := if runs then
      (Place.advance cx {} (2 * cx.ents.size + 1) (Place.Found.start cx)).1.values
    else Values.empty s.entities.length
  let read := fun (x : Surd) => (scalar x).toOption
  let span := size s
  s.unknowns.zipIdx.foldl (init := #[]) fun out (u, k) =>
    match u with
    | .point i =>
      let known := (found.point? i).orElse fun _ => (s.places.find? (·.1 == i)).map (·.2)
      match known.bind fun (x, y) => return (← read x, ← read y) with
      | some (x, y) => (out.push x).push y
      | none =>
        let t := turn + 2.399963229728653 * k.toFloat
        let r := span * (0.3 + 0.15 * (k.toFloat).sqrt)
        (out.push (r * t.cos)).push (r * t.sin)
    | .radius i =>
      let written := s.constraints.findSome? fun
        | .radius o r => if o == i then some r else none
        | _ => none
      out.push <| (((found.radius? i).orElse fun _ => written).bind read).getD (span / 4)

/-- Numbers to draw the sketch with, or why there are none: the sketch is malformed or too large. -/
def drawing (s : Sketch) : Except String Drawing := do
  if let .ok sol := release s then
    if let .ok x := start sol then return ⟨x, true, true, []⟩
  let mut best : Option (Bool × Fit) := none
  for turn in [0, 1.6, 3.2, 4.8, 0.8, 2.4] do
    let fit ← solve s (guess s turn)
    if fit.usable then return ⟨fit.values, false, true, []⟩
    let better := match best with
      | none => true
      | some (regular, old) =>
        if regular != fit.regular then fit.regular else fit.residual < old.residual
    if better then best := some (fit.regular, fit)
  match best with
  | some (_, fit) =>
    return ⟨fit.values, false, false, fit.conflicting.filter (· < s.constraints.length)⟩
  | none => throw "no numbers"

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
  let nearby : Sketch :=
    { entities := s.entities, constraints := constraints.reverse, construction := s.construction }
  let result := do
    let sol ← nearby.solve
    sol.extrude lo hi
  result.mapError (·.message)

end Sketch.Numeric
