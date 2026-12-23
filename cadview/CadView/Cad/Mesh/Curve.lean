/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView.Cad.Mesh.Chart

/-!
# Sampling the curves of edges

Each edge of a boundary is sampled once, at equal steps of its curve's parameter, and the same
points are used for the edge's polyline and for the boundary of both faces that meet there. The
number of steps is the smallest power of two for which:

* every chord lies within the requested share of the deviation of the curve between its points:
  for a curve `γ` with `|γ''| ≤ K` over the edge, a chord over a step `Δt` is within
  `K Δt² / 8` of the arc, point for point (the interpolation error of a straight line);
* each chord, carried into the chart of each face of the edge, has a bound (`Chart.quad`) within
  its share;
* two chords in a row turn by at most an eighth of a turn, so that each arc is a graph over its
  chord.

The curves sampled are lines, circles, ellipses, parabolas, branches of hyperbolas and cubics,
and whole parallels of ellipses, with a closed form of `K`. `CadView.Cad.Mesh.Crossing` samples the
curves in which two surfaces cross. An edge of another curve (a traced curve) or with ends that
leancad moved to a vertex nearby (`LeanKernel.Edge.tips`) has no bound. Its faces get no
triangles. An arc in a fallback polyline uses the same sweep as a bounded arc.

## Main definitions

* `CadView.Cad.Mesh.Path`: a curve of an edge in floating point, with `Path.of?`.
* `CadView.Cad.Mesh.Path.sample`: the points of the edge for a requested deviation.
* `CadView.Cad.Mesh.segQuad`: the bound of a chord in a chart.

## Tags

CAD, tessellation, curve, sampling, bound
-/

namespace CadView.Cad.Mesh

open LeanKernel

/-- The parameters in the chart `c` of two points `x` and `y` of its surface that a short path
joins: the second is unwrapped to lie within half a turn of the first where the chart is periodic,
and a point on a line that maps to one point takes the other's `u`. -/
def pairParams (c : Chart) (x y : F3) : P2 × P2 :=
  let (p, q) := (c.param x, c.param y)
  let q := if c.periodicU then { q with u := p.u + wrapAngle (q.u - p.u) } else q
  let q := if c.periodicV then { q with v := p.v + wrapAngle (q.v - p.v) } else q
  let sx := c.singularTurned (c.paramTurned x).2
  let sy := c.singularTurned (c.paramTurned y).2
  if sx && !sy then ({ p with u := q.u }, q) else if sy && !sx then (p, { q with u := p.u })
  else (p, q)

/-- The bound in the chart `c` of the chord from `x` to `y` (`Chart.quad` over their
parameters, `pairParams`). -/
def segQuad (c : Chart) (x y : F3) : Float :=
  let (p, q) := pairParams c x y
  c.quad (min p.u q.u) (max p.u q.u) (min p.v q.v) (max p.v q.v)

/-- A curve of an edge in floating point (see the module docstring). -/
structure Path where
  /-- The point at a parameter. -/
  at_ : Float → F3
  /-- The parameter of the first end. -/
  t₀ : Float
  /-- The parameter of the last end. -/
  t₁ : Float
  /-- A bound on the length of the second derivative between the ends. -/
  bend : Float
  /-- Whether the curve is closed (a whole circle or ellipse, with no ends). -/
  closed : Bool

/-- Round a component of a unit direction. Below the normal range, require
an absolute error of at most one subnormal step. The exact sign selects the arc. -/
private def component (x : Surd) : Except String Float := do
  if let some v := Patch.coefficient x then return v
  let i := Iv.ofSurd x 1200
  let v := Rat.float ((i.lo + i.hi) / 2)
  let e := mkRat 1 (2^1074)
  if v.isFinite && floatRat v - e ≤ i.lo && i.hi ≤ floatRat v + e then return v
  throw "an unresolved angular component"

/-- An arc in the frame of its first endpoint. Compute the relative sine and
cosine exactly so a rounded tie between absolute angles cannot add a turn. -/
def arcOf (a b : Turn) : Except String (Float × (Float → Float × Float)) := do
  let (c, s) := turnFrom a b
  let side := s.sign
  let sweep ← if side == 0 then do
      if c.sign ≥ 0 then throw "an arc with coincident ends"
      pure pi
    else do
      let short := Float.atan2 (← component s.abs) (← component c)
      pure (if side < 0 then turn - short else short)
  if !(sweep > 0) then throw "an arc too short to resolve"
  let (x, y) := (← component a.1, ← component a.2)
  let last := (← component b.1, ← component b.2)
  return (sweep, fun t => if t == sweep then last else
    (x * t.cos - y * t.sin, y * t.cos + x * t.sin))

/-- The largest semi-axis of the ellipse `cos θ u + sin θ w`: the square root of the larger
eigenvalue of the Gram matrix of `u` and `w`. -/
def ellipseBend (u w : F3) : Float :=
  let (a, b, c) := (V3.dot u u, V3.dot w w, V3.dot u w)
  ((a + b + ((a - b) * (a - b) + 4 * c * c).sqrt) / 2).sqrt

/-- The curve of the edge `e` with a bound on its bend, or why there is none: a curve that the
tessellation does not sample, or ends that leancad moved (`Edge.tips`). -/
def Path.of? (e : Edge) : Except String Path := do
  if e.tips.isSome then throw "an edge whose ends leancad placed approximately"
  match e.curve, e.ends with
  | .line p v, some (.t a, .t b) =>
    let (p, v) := (← Patch.position p, ← Patch.position v)
    return { at_ := fun t => p + V3.smul t v, t₀ := ← Patch.scalar a, t₁ := ← Patch.scalar b,
             bend := 0, closed := false }
  | .circle c _ u w _, ends | .ellipse c u w, ends =>
    let (c, u, w) := (← Patch.position c, ← Patch.semiAxis u, ← Patch.semiAxis w)
    let point := fun (p : Float × Float) => c + V3.smul p.1 u + V3.smul p.2 w
    match ends with
    | none =>
      return { at_ := fun t => point (t.cos, t.sin), t₀ := 0, t₁ := turn,
               bend := ellipseBend u w, closed := true }
    | some (.turn x y, .turn x' y') =>
      let (sweep, atAngle) ← arcOf (x, y) (x', y')
      return { at_ := point ∘ atAngle, t₀ := 0, t₁ := sweep,
               bend := ellipseBend u w, closed := false }
    | _ => throw "an arc whose ends are not angles"
  | .bow c u w back, some (.t a, .t b) =>
    let (c, u, w) := (← Patch.position c, ← Patch.semiAxis u, ← Patch.semiAxis w)
    let (a, b) := (← Patch.scalar a, ← Patch.scalar b)
    if back then
      if !(a > 0 && b > 0) then throw "a hyperbola's arc at a parameter that is not positive"
      -- In log t the two tails have the same scale. The second derivative is γ - c,
      -- bounded term by term over the parameter interval.
      let bend := max a b * len u + len w / min a b
      return { at_ := fun t => c + V3.smul t.exp u + V3.smul (-t).exp w,
               t₀ := a.log, t₁ := b.log, bend, closed := false }
    return { at_ := fun t => c + V3.smul t u + V3.smul (t * t) w, t₀ := a, t₁ := b,
             bend := 2 * len w, closed := false }
  | .cube c v w k, some (.t a, .t b) =>
    let (c, v, w) := (← Patch.position c, ← Patch.semiAxis v, ← Patch.semiAxis w)
    let k ← Patch.scalar k
    let (a, b) := (← Patch.scalar a, ← Patch.scalar b)
    return { at_ := fun t => c + V3.smul (t * t) v + V3.smul (t * (t * t + k)) w, t₀ := a, t₁ := b,
             bend := 2 * len v + 6 * max a.abs b.abs * len w, closed := false }
  | .beside c u v s, none =>
    if !(u.dot v).isZero || (u.dot u - v.dot v).sign < 0 || v.isZero then
      throw "a parallel without the required semi-axes"
    if (s * u.dot u + v.dot v).sign ≤ 0 then throw "a parallel where normals meet"
    let some d := Patch.coefficient s | throw "an unresolved parallel offset"
    let (c, u, v) := (← Patch.position c, ← Patch.semiAxis u, ← Patch.semiAxis v)
    let (_, m) := Patch.normalBounds (len u / len v)
    return { at_ := besideF c u v d, t₀ := 0, t₁ := turn,
             bend := len u * (1 + m * d.abs), closed := true }
  | .beside .., _ => throw "a partial curve beside an ellipse"
  | .crossed .., _ => throw "an intersection curve of two quadrics"
  | .tubed .., _ => throw "a crossing around a torus tube"
  | .traced _, _ => throw "a traced curve"
  | _, _ => throw "a curve without ends"

/-- The bound of a chord over `n` equal steps of `p`: `K Δt² / 8`. -/
def Path.chord (p : Path) (n : Nat) : Float :=
  let dt := (p.t₁ - p.t₀) / n.toFloat
  p.bend * dt * dt / 8

/-- The points of `p` at `n` equal steps, both ends included (a closed curve repeats its first
point at the end). -/
def Path.points (p : Path) (n : Nat) : Array F3 :=
  (Array.range (n + 1)).map fun i =>
    if p.closed && i == n then p.at_ p.t₀ else p.at_ (p.t₀ + (p.t₁ - p.t₀) * i.toFloat / n.toFloat)

/-- Whether no two chords in a row of `ps` turn by more than an eighth of a turn. -/
def gentle (ps : Array F3) : Bool :=
  (List.range (ps.size - 2)).all fun i =>
    let a := ps[i + 1]! - ps[i]!
    let b := ps[i + 2]! - ps[i + 1]!
    let la := len a
    let lb := len b
    la == 0 || lb == 0 || V3.dot a b ≥ la * lb * (pi / 4).cos

/-- The points of the curve `p` for a chord bound of at most `edgeTol` and, in each chart of
`charts`, a bound of each chord of at most `segTol`: the smallest power of two of steps that
gives both and turns gently (see the module docstring), with the bound of its chords and the
largest bound in the charts. Return `none` past `2^16` steps or `limit` points. -/
def Path.sample (p : Path) (charts : Array Chart) (edgeTol segTol : Float)
    (limit : Nat := 65537) :
    Option (Array F3 × Float × Float) := Id.run do
  let mut n := if p.closed then 8 else 1
  while n ≤ 65536 && n + 1 ≤ limit do
    let ok := p.chord n ≤ edgeTol
    if ok then
      let ps := p.points n
      let segs := charts.foldl (init := 0) fun m c =>
        (List.range n).foldl (fun m i => max m (segQuad c ps[i]! ps[i + 1]!)) m
      if segs ≤ segTol && (n ≥ 2 || p.bend == 0) && gentle ps then
        return some (ps, p.chord n, segs)
    n := 2 * n
  return none

end CadView.Cad.Mesh
