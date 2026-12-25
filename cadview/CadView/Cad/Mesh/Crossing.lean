/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView.Cad.Mesh.Curve

/-!
# Sampling the curves in which two surfaces cross

An edge on a crossing of a torus with a plane, a cylinder, a cone or a sphere
(`LeanKernel.Curve.tubed`), or of a cylinder with a quadric or a cone with a sphere
(`LeanKernel.Curve.crossed`), is one root of a square root over an angle. Its second derivative
in the angle has no bound where the two roots meet, so the bound of a chord does not come from
the parameter. It comes from the two surfaces, over a box that holds the arc:

* the kernel's formula of the curve, evaluated on the enclosure of an interval of the angle, gives
  a box that holds the arc (`LeanKernel.Tubed.boxesAt`);
* over the box, the gradients `g₁` and `g₂` of the surfaces' equations have enclosures. The
  tangent runs along `d = g₁ × g₂`, and the curvature is at most the length `κ` of the enclosure
  of the kernel's `crossingBend`;
* where the enclosure of `d · e`, for the chord `e`, keeps clear of 0, the arc runs forward along
  the chord, so its length is at most `L = |e|² max |d| / min |d · e|`. By arc length the second
  derivative of the curve has the length of its curvature, so the chord lies within `κ L² / 8` of
  the arc, point for point;
* in any case the arc and its chord lie in the box, so its diagonal bounds the distance. This is
  what ends the halving where the surfaces touch and `d` vanishes.

An arc is halved until one of the two bounds is small enough. All of it is interval arithmetic,
rounded outward. Only the points themselves are rounded to binary64.

## Main definitions

* `CadView.Cad.Mesh.Slope`: the gradient of a surface's equation, and how it changes.
* `CadView.Cad.Mesh.Crossing`: a piece of such a curve, with `Crossing.of?`.
* `CadView.Cad.Mesh.Crossing.chord`: the bound of a chord.
* `CadView.Cad.Mesh.Followed`: a piece of a curve that leancad follows in floating point. It is
  sampled with no bound.
* `CadView.Cad.Mesh.Crossing.sample`: the points of the edge for a requested deviation.
* `CadView.Cad.Mesh.Track`: a curve that is sampled with a bound, of either sort.

## Tags

CAD, tessellation, intersection curve, sampling, bound, interval arithmetic
-/

namespace CadView.Cad.Mesh

open LeanKernel

/-! ## Interval arithmetic

The intervals have ends in whole multiples of `2^-100` (`LeanKernel.Fix`), which takes a small part
of the time of fractions. Every operation rounds outward. -/

/-- The bits after the binary point. -/
private def bits : Nat := Iv.bits

private instance : Mul Fix := ⟨Fix.mul bits⟩
private instance : Neg Fix := ⟨fun x => ⟨-x.hi, -x.lo⟩⟩
private instance : Arith Fix := ⟨fun x => Fix.ofIv bits (Iv.ofSurd x)⟩

/-- A vector of intervals. -/
abbrev V3I := V3 Fix

/-- An enclosure of `x`. -/
private def fix (x : Surd) : Fix := Arith.of x

/-- Whether 0 lies in `x`. -/
private def hasZero (x : Fix) : Bool := x.lo ≤ 0 && 0 ≤ x.hi

/-- An enclosure of the squares of the numbers in `x`. -/
private def square (x : Fix) : Fix :=
  let y := x * x
  if hasZero x then ⟨0, Fix.up (max (x.lo * x.lo) (x.hi * x.hi)) bits⟩ else y

/-- An enclosure of the squared lengths of the vectors in `v`. -/
private def norm2 (v : V3I) : Fix := square v.x + square v.y + square v.z

/-- The smallest interval that holds `x` and `y`. -/
private def hull (x y : Fix) : Fix := ⟨min x.lo y.lo, max x.hi y.hi⟩

/-- A number in binary64 that is at least `q`. -/
private def above (q : Rat) : Float := Rat.float q * (1 + 1e-15)

/-! ## The surfaces along a crossing -/

/-- The equation of a surface by its derivatives over a box: its gradient, and for a vector `d`
the second derivative of the equation along `d`. -/
structure Slope where
  /-- The gradient at the points of a box, unless the surface may be singular there. -/
  grad : V3I → Option V3I
  /-- The second derivative along the vectors of the second argument. -/
  bend : V3I → V3I → Option Fix

/-- The derivatives of an equation of the second degree, from its ten coefficients. -/
private def Slope.quadric (s : Surf) : Slope :=
  let (_, x, y, z, xx, yy, zz, xy, xz, yz) :=
    s.tenAt (vec 0 0 0) (vec 1 0 0) (vec 0 1 0) (vec 0 0 1)
  let g : V3I := ⟨fix x, fix y, fix z⟩
  let (xy, xz, yz) := (fix xy, fix xz, fix yz)
  let (xx, yy, zz) := (fix (2 * xx), fix (2 * yy), fix (2 * zz))
  { grad := fun p => some <| g + ⟨xx * p.x + xy * p.y + xz * p.z, xy * p.x + yy * p.y + yz * p.z,
      xz * p.x + yz * p.y + zz * p.z⟩
    bend := fun _ d =>
      let mixed := xy * (d.x * d.y) + xz * (d.x * d.z) + yz * (d.y * d.z)
      some (xx * square d.x + yy * square d.y + zz * square d.z + (mixed + mixed)) }

/-- The derivatives of half the squared distance from the middle circle of a torus. The gradient
is the way from the circle. The second derivative along `d` is `|d|²` less `R / ρ` times the
square of the part of `d` about the axis, at the distance `ρ` from it. -/
private def Slope.torus (c a : P3) (R : Surd) : Slope :=
  let k : V3I := (V3.of a).smul ((fix (a.dot a)).sqrt bits |>.inv bits)
  let (c, R) := ((V3.of c : V3I), fix R)
  -- The way from the centre, the unit vector away from the axis, and one over the distance from it.
  let out := fun (p : V3I) => do
    let q := p - c
    let w := q - k.smul (q.dot k)
    let r := (norm2 w).sqrt bits
    guard (r.lo > 0)
    let i := r.inv bits
    return (q, w.smul i, i)
  { grad := fun p => do
      let (q, e, _) ← out p
      return q - e.smul R
    bend := fun p d => do
      let (_, e, i) ← out p
      return norm2 d - R * i * square ((k.cross e).dot d) }

/-- The derivatives of the equation of `s`: a ring torus or a surface of the second degree. -/
def Slope.of? (s : Surf) : Except String Slope :=
  match s with
  | .torus c a R _ => .ok (.torus c a R)
  | _ => if s.second then .ok (.quadric s) else .error s!"a crossing with {s.kind}"

/-! ## A piece of a crossing -/

/-- An edge on a crossing of two surfaces: one root over an arc of an angle (see the module
docstring). Its parameter runs from 0 to 1, with the angle as its square near an end where the
two roots meet, as in `LeanKernel.Tubed.piece`. -/
structure Crossing where
  /-- A box that holds the points of the root at the angles whose cosine and sine lie in the two
  intervals. -/
  box : Fix → Fix → Option V3I
  /-- The first angle. -/
  start : Iv × Iv
  /-- Whether the angle runs counter-clockwise. -/
  ccw : Bool
  /-- A lower bound on the tangent of an eighth of the arc (`LeanKernel.eighthTan`). -/
  eighth : Rat
  /-- Whether the roots meet at the first end. -/
  back : Bool
  /-- Whether the roots meet at the last end. -/
  back' : Bool
  /-- The first surface. -/
  one : Slope
  /-- The second surface. -/
  two : Slope

/-- The mean of the two roots at an angle, given by the coefficients of 1, the cosine, the sine,
their squares and their product, and the square root of the radicand `under`, negative on the lower
root. There is none where the radicand is below 0. -/
private def rootAt (mean : Surd × Surd × Surd × Surd × Surd × Surd) (high : Bool)
    (under : Fix → Fix → Fix) : Fix → Fix → Option (Fix × Fix) :=
  let (n, mx, my, xx, yy, xy) := mean
  let (n, mx, my, xx, yy, xy) := (fix n, fix mx, fix my, fix xx, fix yy, fix xy)
  fun x y => do
    let d := under x y
    guard (d.hi ≥ 0)
    let w := d.sqrt bits
    return (n + mx * x + my * y + xx * square x + yy * square y + xy * (x * y),
      if high then w else -w)

/-- The box that holds the points of `a` on one root, as `LeanKernel.Tubed.boxesAt` gives it. -/
private def tubeBox (a : Tubed) (high : Bool) : Fix → Fix → Option V3I :=
  let (c, n, u, f) := ((V3.of a.c : V3I), (V3.of a.n : V3I), (V3.of a.u : V3I), (V3.of a.f : V3I))
  let κ := fix a.root.1
  let factors := a.root.2.map fun (p, q, r) => (fix p, fix q, fix r)
  let at_ := rootAt a.mean high fun x y =>
    factors.foldl (fun d (p, q, r) => d * (p + q * x + r * y)) κ
  fun x y => do
    let (m, w) ← at_ x y
    return c + n.smul m + f.smul y + u.smul w

/-- The box that holds the points of `a` on one root. -/
private def alongBox (a : Along) (high : Bool) : Fix → Fix → Option V3I :=
  let (c, e, f, k) := ((V3.of a.c : V3I), (V3.of a.e : V3I), (V3.of a.f : V3I), (V3.of a.k : V3I))
  let root := a.root.map fun (p, q, r) => (fix p, fix q, fix r)
  let flare := a.flare.map fix
  let at_ := rootAt a.mean high fun x _ => match root with
    | some (p, q, r) => p * square x + q * x + r
    | none => ⟨0, 0⟩
  fun x y => do
    let (m, w) ← at_ x y
    let ray := e.smul x + f.smul y
    return c + match flare with
      | none => ray + k.smul (m + w)
      | some h => (ray + k.smul h).smul (m + w)

/-- The crossing of the edge `e`, or why it is not sampled with a bound. -/
def Crossing.of? (e : Edge) : Except String Crossing := do
  if e.tips.isSome then throw "an edge whose ends leancad placed approximately"
  let some (.on x y high m, .on x' y' _ m') := e.ends | throw "a crossing without ends"
  let (s, t, box) ← match e.curve with
    | .tubed s t a => pure (s, t, tubeBox a high)
    | .crossed s t a => pure (s, t, alongBox a high)
    | _ => throw "no crossing of two surfaces"
  return { box, start := (Iv.ofSurd x, Iv.ofSurd y), ccw := high,
           eighth := eighthTan high (x, y) (x', y'), back := m.isSome, back' := m'.isSome,
           one := ← Slope.of? s, two := ← Slope.of? t }

namespace Crossing

/-- The cosine and the sine of the angle at the parameter `σ`. -/
def turnAt (g : Crossing) (σ : Rat) : Fix × Fix :=
  let part := if g.back && g.back' then σ * σ * (3 - 2 * σ) else if g.back then σ * σ
    else if g.back' then σ * (2 - σ) else σ
  let (x, y) := turnBy g.start g.ccw (Iv.down (g.eighth * part))
  (Fix.ofIv bits x, Fix.ofIv bits y)

/-- The point at the parameter `σ`, in binary64: the middle of its box. -/
def pointAt (g : Crossing) (σ : Rat) : Option F3 := do
  let (x, y) := g.turnAt σ
  let b ← g.box x y
  let mid := fun (i : Fix) => Rat.float (mkRat (i.lo + i.hi) (2 ^ (bits + 1)))
  let p : F3 := ⟨mid b.x, mid b.y, mid b.z⟩
  guard (p.x.isFinite && p.y.isFinite && p.z.isFinite)
  return p

/-- The cosines and the sines of the angles between `a` and `b`, less than a quarter turn apart:
those of the ends, with 1 and -1 where the arc may pass them. -/
private def between (a b : Fix × Fix) : Fix × Fix :=
  let (c, s) := (hull a.1 b.1, hull a.2 b.2)
  let one : Int := 2 ^ bits
  let reach := fun (x y : Fix) => if !hasZero y then x else
    ⟨if x.lo ≤ 0 then -one else x.lo, if x.hi ≥ 0 then one else x.hi⟩
  (reach c s, reach s c)

/-- Bounds on the curvature and the length of an arc in the box `v` whose ends lie in the boxes
`p` and `q`, unless the surfaces may touch in the box or the arc may turn back against its chord
(see the module docstring). -/
private def flex (g : Crossing) (v p q : V3I) : Option (Fix × Fix) := do
  let (m, n) := (← g.one.grad v, ← g.two.grad v)
  let d := m.cross n
  let d2 := norm2 d
  guard (d2.lo > 0)
  let e := q - p
  let along := d.dot e
  guard (!hasZero along)
  let along := if along.lo > 0 then along else -along
  let r := d2.inv bits
  -- The part of the curvature across each surface, with the squares divided out one by one.
  let across := fun (s : Slope) => do return -(r * (← s.bend v d))
  let k := (n.cross d).smul (r * (← across g.one)) + (d.cross m).smul (r * (← across g.two))
  return ((norm2 k).sqrt bits, norm2 e * d2.sqrt bits * along.inv bits)

/-- A bound on the distance between the arc over the parameters from `s₀` to `s₁` and its chord:
the least of `κ L² / 8`, over four parts of the arc for narrower boxes, and the diagonal of the
box of the arc (see the module docstring). -/
def chord (g : Crossing) (s₀ s₁ : Rat) : Option Rat := do
  let ends ← (List.range 5).mapM fun (i : Nat) => do
    let a := g.turnAt (s₀ + (s₁ - s₀) * mkRat i 4)
    return (a, ← g.box a.1 a.2)
  let parts ← (ends.zip ends.tail).mapM fun ((a, p), (b, q)) => do
    let (x, y) := between a b
    return (← g.box x y, p, q)
  let first ← parts.head?
  let v := parts.foldl (init := first.1) fun v (w, _) => ⟨hull v.x w.x, hull v.y w.y, hull v.z w.z⟩
  let wide := fun (i : Fix) => (⟨0, i.hi - i.lo⟩ : Fix)
  let diagonal := (norm2 ⟨wide v.x, wide v.y, wide v.z⟩).sqrt bits
  let told := fun (x : Fix) => mkRat x.hi (2 ^ bits)
  let some bends := parts.mapM fun (w, p, q) => g.flex w p q | return told diagonal
  let k := bends.foldl (fun m (k, _) => max m (told k)) 0
  let l := bends.foldl (fun m (_, l) => m + told l) 0
  return min (k * l * l / 8) (told diagonal)

/-- A step of the sampling: its two parameters and their points, and the bound of
its chord once it is known to be small enough. -/
private structure Step where
  s₀ : Rat
  s₁ : Rat
  p₀ : F3
  p₁ : F3
  bound : Option Rat := none

/-- The points of the edge for a chord bound of at most `edgeTol` and, in each chart of `charts`,
a bound of each chord of at most `segTol`, with two chords in a row turning by at most an eighth
of a turn. They come with the largest bound of a chord and the largest in the charts. The result
is `none` past `2^16` steps, `limit` points or 40 halvings. -/
def sample (g : Crossing) (charts : Array Chart) (edgeTol segTol : Float)
    (limit : Nat := 65537) : Option (Array F3 × Float × Float) := do
  -- The angle moves by at most 16 times the tangent of its eighth for each unit of the parameter.
  let mut n : Nat := 2
  while (n : Rat) < 16 * g.eighth do n := 2 * n
  let ends ← (List.range (n + 1)).mapM fun (i : Nat) => do
    let s := mkRat i n
    return (s, ← g.pointAt s)
  let mut steps : Array Step := ((ends.zip ends.tail).map fun ((s₀, p₀), (s₁, p₁)) =>
    { s₀, s₁, p₀, p₁ : Step }).toArray
  let tol := floatRat edgeTol * (1 - 1 / 1000000)
  let seg := fun (s : Step) => charts.foldl (fun m c => max m (segQuad c s.p₀ s.p₁)) 0
  for _ in [0:40] do
    if steps.size > 65536 || steps.size + 1 > limit then none
    steps := steps.map fun s => { s with
      bound := s.bound <|>
        if seg s ≤ segTol then (g.chord s.s₀ s.s₁).filter (· ≤ tol) else none }
    let points := steps.map (·.p₀) ++ (steps.back?.map (·.p₁)).toArray
    -- The steps to halve: those over their bounds, or else those whose chord and the next turn
    -- too far.
    let mut halve := steps.map (·.bound.isNone)
    if !halve.any id then
      for i in [0:steps.size - 1] do
        if !gentle (points.extract i (i + 3)) then halve := halve.set! i true |>.set! (i + 1) true
    if !halve.any id then
      let worst := steps.foldl (fun m s => max m (s.bound.getD 0)) 0
      return (points, above worst, steps.foldl (fun m s => max m (seg s)) 0)
    let mut next : Array Step := Array.mkEmpty steps.size
    for (s, h) in steps.zip halve do
      if !h then next := next.push s else
        let m := (s.s₀ + s.s₁) / 2
        let p ← g.pointAt m
        next := next.push { s with s₁ := m, p₁ := p, bound := none }
          |>.push { s with s₀ := m, p₀ := p, bound := none }
    steps := next
  none

end Crossing

/-! ## A curve that leancad follows in floating point -/

/-- A piece of a curve that leancad follows in floating point (`LeanKernel.Arc`), as that of two
tori. Its points are settled onto both surfaces. Nothing bounds how far they are from the curve. -/
structure Followed where
  /-- The arc. -/
  arc : Arc
  /-- The parameter of the first end. -/
  t₀ : Float
  /-- The parameter of the last end. -/
  t₁ : Float

namespace Followed

/-- The point at the share `σ` of the parameters, from 0 to 1. -/
def pointAt (g : Followed) (σ : Float) : F3 :=
  let t := g.t₀ + (g.t₁ - g.t₀) * σ
  let (x, v) := g.arc.at_ t
  Arc.settle g.arc.a.held g.arc.b.held x x (unit v) (1e-5 * len v)

/-- Points along the curve, halved until the middle of each step is within half of `edgeTol` of its
chord, each chord has a bound of at most `segTol` in each chart of `charts`, and two chords in a row
turn by at most an eighth of a turn. They come with the largest bound in the charts. The first of
these is seen at one point of a step and is no bound. The result is `none` past `2^16` steps,
`limit` points or 20 halvings. -/
def sample (g : Followed) (charts : Array Chart) (edgeTol segTol : Float) (limit : Nat := 65537) :
    Option (Array F3 × Float) := do
  let mut ps : Array (Float × F3) := (Array.range 9).map fun (i : Nat) =>
    (i.toFloat / 8, g.pointAt (i.toFloat / 8))
  guard (ps.all fun (_, p) => p.x.isFinite && p.y.isFinite && p.z.isFinite)
  -- Whether a step is known to be short enough.
  let mut good : Array Bool := Array.replicate 8 false
  for _ in [0:20] do
    if ps.size > 65537 || ps.size > limit then none
    let mids := (Array.range good.size).map fun i =>
      if good[i]! then none else
        let σ := (ps[i]!.1 + ps[i + 1]!.1) / 2
        some (σ, g.pointAt σ)
    guard (mids.all fun m => m.all fun (_, p) => p.x.isFinite && p.y.isFinite && p.z.isFinite)
    let mut halve := (Array.range good.size).map fun i => mids[i]!.any fun (_, m) =>
      let (p, q) := (ps[i]!.2, ps[i + 1]!.2)
      let d := q - p
      let off := m - p
      let away := if V3.dot d d == 0 then off else off - V3.smul (V3.dot off d / V3.dot d d) d
      len away > edgeTol / 2 || charts.any fun c => segQuad c p q > segTol
    good := halve.map (!·)
    if !halve.any id then
      for i in [0:good.size - 1] do
        if !gentle (ps.extract i (i + 3) |>.map (·.2)) then
          halve := halve.set! i true |>.set! (i + 1) true
    if !halve.any id then
      let worst := (List.range good.size).foldl (init := 0) fun m i =>
        charts.foldl (fun m c => max m (segQuad c ps[i]!.2 ps[i + 1]!.2)) m
      return (ps.map (·.2), worst)
    let mut next : Array (Float × F3) := #[ps[0]!]
    let mut nextGood : Array Bool := #[]
    for i in [0:good.size] do
      if halve[i]! then
        let σ := (ps[i]!.1 + ps[i + 1]!.1) / 2
        next := next.push (mids[i]!.getD (σ, g.pointAt σ))
        nextGood := nextGood ++ #[false, false]
      else nextGood := nextGood.push good[i]!
      next := next.push ps[i + 1]!
    ps := next
    good := nextGood
  none

end Followed

/-! ## Any curve that is sampled -/

/-- A curve of an edge that is sampled. -/
inductive Track where
  /-- By a closed form in its parameter. -/
  | path (p : Path)
  /-- By the two surfaces that cross in it. -/
  | crossing (g : Crossing)
  /-- By the points that leancad found in floating point, with no bound. -/
  | followed (g : Followed)

/-- The curve of the edge `e`, or why it is not sampled. Its ends are those of the curve's
parameters, also where leancad moved them to a vertex (`LeanKernel.Edge.tips`). -/
def Track.of? (e : Edge) : Except String Track :=
  let e := { e with tips := none }
  match e.curve, e.ends with
  | .tubed .., _ | .crossed .., _ => return .crossing (← Crossing.of? e)
  | .traced g, some (.t a, .t b) => do
    if g.knots.length < 2 then throw "a traced curve with no points"
    return .followed { arc := g, t₀ := ← Patch.scalar a, t₁ := ← Patch.scalar b }
  | _, _ => return .path (← Path.of? e)

/-- Why the chords of the edge `e` have no bound against its curve, though it is sampled: leancad
followed the curve in floating point, or placed the ends of the edge approximately. -/
def unbounded? (e : Edge) : Option String :=
  if e.curve matches .traced _ then some "a traced curve"
  else if e.tips.isSome then some "an edge whose ends leancad placed approximately"
  else none

/-- Whether the curve is closed, with no ends. -/
def Track.closed : Track → Bool
  | .path p => p.closed
  | .crossing _ | .followed _ => false

/-- `Path.sample`, `Crossing.sample` or `Followed.sample`. The first number is the bound of the
chords, and there is none for a followed curve. -/
def Track.sample (t : Track) (charts : Array Chart) (edgeTol segTol : Float)
    (limit : Nat := 65537) : Option (Array F3 × Option Float × Float) :=
  match t with
  | .path p => (p.sample charts edgeTol segTol limit).map fun (ps, c, s) => (ps, some c, s)
  | .crossing g => (g.sample charts edgeTol segTol limit).map fun (ps, c, s) => (ps, some c, s)
  | .followed g => (g.sample charts edgeTol segTol limit).map fun (ps, s) => (ps, none, s)

/-- About 64 points along the curve, for choosing a chart. -/
def Track.rough : Track → Array F3
  | .path p => p.points 64
  | .crossing g => (Array.range 65).filterMap fun (i : Nat) => g.pointAt (mkRat i 64)
  | .followed g => (Array.range 65).map fun (i : Nat) => g.pointAt (i.toFloat / 64)

end CadView.Cad.Mesh
