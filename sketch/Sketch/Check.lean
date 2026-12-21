/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import Sketch.Solve

/-!
# Independent checks of sketch values

`Sketch.check` runs in Lean's kernel. It reads no plan. The sketch, the proposed coordinates
and radii, and the indices of choices that may be on the boundary are its only inputs.
`Sketch.rejection` gives a reason for a negative result.

To state a theorem in a sketch file, define the values and indices by `Sketch.proposal`
and prove the equation with `decide +kernel`. Ordinary definitions keep the inputs available
for inspection and let the kernel compute them without a command that executes compiled code.
See `SketchSamples.InKernel`. The theorem states exactly what the checker returns.
-/

namespace Sketch

open LeanKernel

/-- The values and moot choices of the exact solver for use in a theorem. On refusal the
arrays have no entries. For any nonempty sketch this makes the size check fail. -/
def proposal (s : Sketch) : Values × List Nat :=
  match s.solve with
  | .ok sol => (sol.values, sol.moot)
  | .error _ => (Values.empty 0, [])

/-- Both arrays have one slot per entity. Exactly the point and radius slots have values
of the corresponding kind. -/
def Values.complete (s : Sketch) (v : Values) : Bool :=
  v.points.size == s.entities.length && v.radii.size == s.entities.length &&
    (s.entities.zip (v.points.toList.zip v.radii.toList)).all fun (e, p, r) =>
      p.isSome == e.isPoint && r.isSome == e.centre?.isSome

/-- Each coordinate and radius is within the budget for one comparison. No signs are read. -/
def Values.small (b : Budget) (v : Values) : Bool :=
  let ok := fun (x : Surd) => b.admits x && rootCount [x] ≤ b.checked
  v.points.toList.all (fun p => p.all fun (x, y) => ok x && ok y) &&
    v.radii.toList.all (fun r => r.all ok)

/-- Every supplied number has the checked form, and each radius is positive. -/
def Values.valid (v : Values) : Bool :=
  v.points.toList.all (fun p => p.all fun (x, y) => fits x && fits y) &&
    v.radii.toList.all (fun r => r.all fun x => fits x && x.sign > 0)

/-- Two circles in a tangency must differ in center or radius. This includes the whole
supporting circle of each arc. -/
def Constraint.distinctCircles (s : Sketch) (v : Values) : Constraint → Bool
  | .tangent a b _ =>
    match v.round? s a, v.round? s b with
    | some (p, r), some (q, t) => !(Exact.same p q && r == t)
    | _, _ => true
  | _ => true

/-- The sign must be positive. A listed choice may also have sign zero. -/
def Choice.accepts (v : Values) (moot : List Nat) (i : Nat) (c : Choice) : Bool :=
  (c.sign v).any fun n => n > 0 || (n == 0 && moot.contains i)

/-- The first reason to reject the proposed values, or none if the checker accepts them. -/
def rejection (s : Sketch) (v : Values) (moot : List Nat) : Option String := Id.run do
  let b : Budget := {}
  if let .error r := Solve.dimensions s b then return some r.message
  unless v.complete s do return some "missing or misplaced sketch values"
  unless v.small b do return some "a coordinate or radius exceeds the budget"
  if let .error r := Solve.comparisons s v b then return some r.message
  if let some why := s.malformed then return some why
  unless v.valid do return some "a number is outside the checked form or a radius is not positive"
  if let some r := Solve.degenerate s v then return some r.message
  for c in s.all do
    unless c.distinctCircles s v do return some "one circle cannot be tangent to itself"
    match c.holds s v with
    | none => return some s!"{c.describe s} has no exact cosine and sine"
    | some false => return some s!"{c.describe s} does not hold"
    | some true => pure ()
  for (c, i) in s.choices.zipIdx do
    unless c.accepts v moot i do return some s!"{c.describe s} does not hold"
  return none

/-- Accept exactly the well-formed sketches with complete values within the default size and
comparison limits. Each number must have the checked form. Each radius must be positive.
Each line, segment and arc must have distinct ends. Each constraint must hold, including the
implied arc constraints. An angle needs an exact cosine and sine. Incidence and tangency use
whole lines and circles, and tangent circles must be distinct. Each choice must have a positive
sign, except that indices in `moot` also permit zero. The caller specifies these exceptions. -/
def check (s : Sketch) (v : Values) (moot : List Nat) : Bool :=
  (s.rejection v moot).isNone

end Sketch
