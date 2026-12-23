/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/

/-!
# Damped least squares for small sketches

The iteration minimizes the sum of squared errors. Rows are the scalar equations in source order. An
equation of a sketch reads a few coordinates only and names them (`Equation.reads`), so its row and
its part of the normal equations take time for these alone. The final row basis estimates the number
of independent equations.
-/

namespace Sketch.Numeric

/-- Coordinates and radii in unknown order. -/
abbrev Vector := Array Float

/-- One scalar equation. -/
structure Equation where
  /-- The places of the coordinates and radii that the error depends on, in increasing order. -/
  reads : Array Nat
  /-- The error at a vector, zero where the equation holds. -/
  error : Vector → Float
  deriving Inhabited

/-- The sum of pairwise products of vectors of equal length. -/
private def dot (x y : Vector) : Float := Id.run do
  let mut z := 0.0
  for i in [0:x.size] do z := z + x[i]! * y[i]!
  return z

/-- Central differences in the coordinates that each equation reads, zero in the others. For smooth
functions the leading truncation error is quadratic in the step, so use about the cube root of
machine precision. -/
def jacobian (eqs : Array Equation) (x : Vector) : Array Vector :=
  let zero := Array.replicate x.size 0.0
  eqs.map fun f => f.reads.foldl (init := zero) fun row i =>
    let h := 6e-6 * max 1 x[i]!.abs
    row.set! i ((f.error (x.set! i (x[i]! + h)) - f.error (x.set! i (x[i]! - h))) / (2 * h))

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

/-- For each unknown the later unknowns that its row of the normal equations can name while the
earlier ones are eliminated, in increasing order. An equation ties the unknowns that it reads, and
eliminating an unknown ties those that it names. -/
private def links (eqs : Array Equation) (n : Nat) : Array (Array Nat) := Id.run do
  let tie := fun (g : Array (Array Nat)) (named : Array Nat) =>
    named.foldl (init := g) fun g i => g.modify i fun row =>
      named.foldl (init := row) fun row k => if k > i && !row.contains k then row.push k else row
  let mut g := eqs.foldl (init := Array.replicate n #[]) fun g f => tie g f.reads
  for i in [0:n] do
    let row := g[i]!.qsort (· < ·)
    g := tie (g.set! i row) row
  return g

/-- The upper triangle of the normal equations of the rows `j` with the errors `r`, with the right
side as the last column. -/
private def normal (eqs : Array Equation) (j : Array Vector) (r : Vector) (n : Nat) :
    Array Vector := Id.run do
  let mut a := Array.replicate n (Array.replicate (n + 1) 0.0)
  for q in [0:eqs.size] do
    let reads := eqs[q]!.reads
    let row := j[q]!
    for i in reads do
      let u := row[i]!
      a := a.modify i fun line =>
        let line := reads.foldl (init := line) fun line k =>
          if k < i then line else line.modify k (· + u * row[k]!)
        line.modify n (· - u * r[q]!)
  return a

/-- Solve the normal equations `m`, damped, by elimination in the order of the unknowns. Only the
entries that `named` (`links`) allows are visited. Damping makes the matrix positive definite in
exact arithmetic. Reject a nonpositive pivot or nonfinite step. -/
private def step (named : Array (Array Nat)) (m : Array Vector) (damping : Float) :
    Option Vector := do
  let n := m.size
  let mut a := m
  for i in [0:n] do
    a := a.modify i (·.modify i (· + damping))
    let row := a[i]!
    let (pivot, rhs, later) := (row[i]!, row[n]!, named[i]!)
    guard (pivot.isFinite && pivot > 0 && rhs.isFinite)
    for k in later do
      let f := row[k]! / pivot
      guard f.isFinite
      if f != 0 then
        a := a.modify k fun line =>
          let line := later.foldl (init := line) fun line l =>
            if l < k then line else line.modify l (· - f * row[l]!)
          line.modify n (· - f * rhs)
  let mut delta := Array.replicate n 0.0
  for k in [0:n] do
    let i := n - 1 - k
    let row := a[i]!
    let rhs := named[i]!.foldl (init := row[n]!) fun rhs l => rhs - row[l]! * delta[l]!
    let d := rhs / row[i]!
    guard d.isFinite
    delta := delta.set! i d
  return delta

/-- The sum of squared errors at which a fit is finished. Where two roots of the equations meet, as
at a tangency, the coordinates are off by about the square root of an error, so it is far below the
tolerance of the errors. -/
def enough : Float := 1e-26

/-- Take at most 48 trials. Keep a trial only if it reduces the error. Decrease damping
after improvement and increase it after rejection. Stop when the sum of squared errors is at most
`stop`, or a nearly undamped trial takes at most the part `gain` off it. The caller checks the final
residual. -/
def minimize (eqs : Array Equation) (start : Vector) (stop : Float := enough)
    (gain : Float := 1e-9) : Vector := Id.run do
  let mut x := start
  let mut r := eqs.map (·.error x)
  let mut cost := dot r r
  let mut damping := 1e-3
  let named := links eqs x.size
  let mut m := if cost > stop then normal eqs (jacobian eqs x) r x.size else #[]
  for _ in [0:48] do
    if cost ≤ stop || !cost.isFinite then break
    let some d := step named m damping | break
    let next := Array.zipWith (· + ·) x d
    let errors := eqs.map (·.error next)
    let trial := dot errors errors
    if trial < cost && errors.all Float.isFinite then
      -- nearly undamped steps that gain nothing: the equations contradict each other
      let settled := damping ≤ 1e-3 && cost - trial ≤ gain * cost
      x := next
      r := errors
      cost := trial
      if settled then break
      if cost > stop then m := normal eqs (jacobian eqs x) r x.size
      damping := max 1e-15 (damping / 5)
    else
      damping := damping * 10
      if damping > 1e8 then break
  return x

end Sketch.Numeric
