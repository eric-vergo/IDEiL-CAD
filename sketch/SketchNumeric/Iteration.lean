/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/

/-!
# Damped least squares for small sketches

A dense iteration minimizes the sum of squared errors. Rows are the scalar equations in
source order. The final row basis estimates the number of independent equations.
-/

namespace Sketch.Numeric

/-- Coordinates and radii in unknown order. -/
abbrev Vector := Array Float

/-- An equation has zero error where it holds. -/
abbrev Equation := Vector → Float

/-- The sum of pairwise products of vectors of equal length. -/
private def dot (x y : Vector) : Float := Id.run do
  let mut z := 0.0
  for i in [0:x.size] do z := z + x[i]! * y[i]!
  return z

/-- Central differences. For smooth functions the leading truncation error is quadratic
in the step, so use about the cube root of machine precision. -/
def jacobian (eqs : Array Equation) (x : Vector) : Array Vector :=
  eqs.map fun f => (Array.range x.size).map fun i =>
    let h := 6e-6 * max 1 x[i]!.abs
    (f (x.set! i (x[i]! + h)) - f (x.set! i (x[i]! - h))) / (2 * h)

/-- Orthogonalize in equation order. Count a row only if its remaining length exceeds
`1e-7` times the larger of one and its original length. Return the indices counted. -/
def independent (j : Array Vector) : Array Nat := Id.run do
  let mut indices := #[]
  let mut basis : Array Vector := #[]
  for i in [0:j.size] do
    let row := j[i]!
    -- Scale large rows to avoid overflow in the norm. Their original length exceeds one.
    let k := row.foldl (fun m x => max m x.abs) 1
    let row := if k > 1 then row.map (· / k) else row
    let mut v := row
    for u in basis do
      let a := dot u v
      v := Array.zipWith (fun t w => t - a * w) v u
    let n := (dot v v).sqrt
    if n > 1e-7 * max 1 (dot row row).sqrt then
      basis := basis.push (v.map (· / n))
      indices := indices.push i
  return indices

/-- Solve the damped normal equations by elimination. Damping makes the matrix positive
definite in exact arithmetic. Reject a nonpositive pivot or nonfinite step. -/
private def step (j : Array Vector) (r : Vector) (n : Nat) (damping : Float) :
    Option Vector := do
  let cols := (Array.range n).map fun i => j.map (·[i]!)
  let mut a := (Array.range n).map fun i =>
    let u := cols[i]!
    let row := (Array.range n).map fun k =>
      dot u cols[k]! + (if i == k then damping else 0)
    row.push (-dot u r)
  guard (a.all (·.all Float.isFinite))
  for i in [0:n] do
    let pivot := a[i]!
    guard (pivot.all Float.isFinite)
    guard (pivot[i]! > 0)
    for k in [i+1:n] do
      let f := a[k]![i]! / pivot[i]!
      if f != 0 then
        a := a.set! k (Array.zipWith (fun x y => x - f * y) a[k]! pivot)
  let mut delta := Array.replicate n 0.0
  for k in [0:n] do
    let i := n - 1 - k
    let row := a[i]!
    let mut rhs := row[n]!
    for l in [i+1:n] do rhs := rhs - row[l]! * delta[l]!
    let d := rhs / row[i]!
    guard d.isFinite
    delta := delta.set! i d
  return delta

/-- Take at most 48 trials. Keep a trial only if it reduces the error. Decrease damping
after improvement and increase it after rejection. The caller checks the final residual. -/
def minimize (eqs : Array Equation) (start : Vector) : Vector := Id.run do
  let mut x := start
  let mut r := eqs.map (· x)
  let mut cost := dot r r
  let mut damping := 1e-3
  for _ in [0:48] do
    if cost ≤ 1e-26 || !cost.isFinite then break
    let some d := step (jacobian eqs x) r x.size damping | break
    let next := Array.zipWith (· + ·) x d
    let errors := eqs.map (· next)
    let trial := dot errors errors
    if trial < cost && errors.all Float.isFinite then
      x := next
      r := errors
      cost := trial
      damping := max 1e-15 (damping / 5)
    else
      damping := damping * 10
      if damping > 1e8 then break
  return x

end Sketch.Numeric
