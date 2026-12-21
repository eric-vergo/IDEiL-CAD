/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import LeanKernel

/-!
# Parametric patches for boundary meshes

The maps use the kernel's surface parameters and carry bounds on all second partials.
See `docs/design/cad-mesh.md` for their derivation and the restrictions on each inverse.
-/

namespace CadView.Cad.Mesh

open LeanKernel

/-- A point of the plane of parameters. -/
structure P2 where
  /-- The first parameter. -/
  u : Float
  /-- The second parameter. -/
  v : Float
  deriving Repr, Inhabited, BEq

/-- π in floating point. -/
def pi : Float := Float.acos (-1)

/-- A full turn, `2π`. -/
def turn : Float := 2 * pi

/-- `x` taken to the interval `(-π, π]` by a whole number of turns. -/
def wrapAngle (x : Float) : Float :=
  let k := ((x + pi) / turn).floor
  let y := x - k * turn
  if y ≤ -pi then y + turn else if y > pi then y - turn else y

/-- Rescale extreme components before squaring. Division component by component
also works when the reciprocal of the largest component would overflow. -/
private def scaled (a : F3) : F3 × Float :=
  let m := max a.x.abs (max a.y.abs a.z.abs)
  -- Exponents outside [-500, 500] leave little room for sums of squares.
  let e := m.toBits >>> 52
  if m > 0 && (e < 523 || e > 1523) then (⟨a.x / m, a.y / m, a.z / m⟩, m)
  else (a, 1)

/-- The length of `a`, with scaling to protect the sum of squares. -/
def len (a : F3) : Float :=
  let (v, m) := scaled a
  F3.len v * m

/-- `a` scaled to length 1, or `a` when it is zero. -/
def unit (a : F3) : F3 :=
  let v := (scaled a).1
  let l := F3.len v
  if l > 0 then V3.smul (1 / l) v else a

/-- Two unit vectors that make, with the unit vector `e3`, a right-handed frame
`(e1, e2, e3)`. -/
def frameOf (e3 : F3) : F3 × F3 :=
  let h : F3 := if e3.x.abs ≤ e3.y.abs && e3.x.abs ≤ e3.z.abs then ⟨1, 0, 0⟩
    else if e3.y.abs ≤ e3.z.abs then ⟨0, 1, 0⟩ else ⟨0, 0, 1⟩
  let e1 := unit (V3.cross e3 h)
  (e1, V3.cross e3 e1)

/-- Whether a direction generates an orthonormal frame to within the mesh's
rounding allowance. A failed or nonfinite normalization cannot pass. -/
def validFrame (n : F3) : Bool :=
  let (u, v) := frameOf n
  let close := fun (a : Float) => a.abs ≤ 1e-12
  close (n.dot n - 1) && close (u.dot u - 1) && close (v.dot v - 1) &&
    close (u.dot v) && close (v.dot n) && close (n.dot u)

/-- A surface patch with an inverse on its image and bounds on its second partials.
The two length scales are for the triangulation heuristic only. -/
structure Patch where
  /-- Displacement from the chart origin. -/
  pos : Float → Float → F3
  /-- Inverse on points of the surface, extended to nearby points for orientation tests. -/
  inv : F3 → Float × Float
  /-- Unit normal in the direction of the cross product of the two partial derivatives. -/
  norm : Float → Float → F3
  /-- Bounds on the pure, mixed and other pure second derivatives over a parameter box. -/
  second : Float → Float → Float → Float → Float × Float × Float
  /-- Approximate lengths of unit steps. -/
  scale : Float → Float → Float × Float
  /-- Whether the patch parameterization points into the surface's own solid. -/
  reverse : Bool := false
  /-- Whether the first coordinate is periodic. -/
  angular : Bool := true
  /-- Whether the second coordinate is periodic too. -/
  ring : Bool := false
  /-- Lower and upper limiting values where the first parameter has no effect. -/
  poles : Option Float × Option Float := (none, none)
  /-- Whether the chart covers a box in its second parameter. -/
  valid : Float → Float → Bool := fun _ _ => true
  deriving Inhabited

namespace Patch

/-- The coefficient of an orthogonal projection onto a nonzero vector. -/
def coord (x a : F3) : Float :=
  let (v, m) := scaled a
  (V3.dot x v / V3.dot v v) / m

/-- The two coefficients of a vector in a plane with independent axes. -/
def coeff (u v d : F3) : Float × Float :=
  let n := V3.cross u v
  (coord (V3.cross d v) n, coord (V3.cross u d) n)

/-- An ellipse in two conjugate directions. -/
def ellipse (u v : F3) (g : Float) : F3 := u.smul g.cos + v.smul g.sin

/-- An extrusion of an ellipse, parabola or simple cubic along its normal. -/
def extrusion (u v : F3) (cubic : Option Float) (oval : Bool) : Patch :=
  let n := unit (V3.cross u v)
  let point := fun (g : Float) => match cubic with
    | some b => u.smul (g * g) + v.smul (g * (g * g + b))
    | none => if oval then ellipse u v g else u.smul g + v.smul (g * g)
  let tangent := fun (g : Float) => match cubic with
    | some b => u.smul (2 * g) + v.smul (3 * g * g + b)
    | none => if oval then v.smul g.cos - u.smul g.sin else u + v.smul (2 * g)
  { pos := fun g h => point g + n.smul h
    inv := fun d =>
      let (x, y) := coeff u v d
      let g := match cubic with
        | some b => y / (x + b)
        | none => if oval then Float.atan2 y x else x
      (g, V3.dot d n)
    norm := fun g _ => unit (V3.cross (tangent g) n)
    second := fun a b _ _ =>
      let k := if cubic.isSome then 2 * len u + 6 * max a.abs b.abs * len v
        else if oval then len u + len v else 2 * len v
      (k, 0, 0)
    scale := fun g _ => (len (tangent g), 1)
    reverse := cubic.isSome
    angular := oval }

/-- A bilinear graph over the parallelogram of the saddle's two axes. -/
def saddle (u v w : F3) : Patch :=
  let n := V3.cross u v
  { pos := fun g h => u.smul g + v.smul h + w.smul (g * h)
    inv := fun d => coeff u v (d - w.smul (V3.dot d n / V3.dot w n))
    norm := fun g h => unit (V3.cross (u + w.smul h) (v + w.smul g))
    second := fun _ _ _ _ => (0, len w, 0)
    scale := fun g h => (len (u + w.smul h), len (v + w.smul g))
    reverse := V3.dot n w < 0
    angular := false }

/-- A cone from the origin to a translated ellipse, on the positive side of its apex. -/
def horn (u v w : F3) : Patch :=
  let n := V3.cross u v
  let k := len u + len v
  { pos := fun g h => (w + ellipse u v g).smul h
    inv := fun d =>
      let h := V3.dot n d / V3.dot n w
      let (x, y) := coeff u v (d - w.smul h)
      (Float.atan2 y x, h)
    norm := fun g _ => unit (V3.cross (ellipse v (u.smul (-1)) g) (w + ellipse u v g))
    second := fun _ _ a b => (k * max a.abs b.abs, k, 0)
    scale := fun g h => (len (ellipse v (u.smul (-1)) g) * h.abs, len (w + ellipse u v g))
    reverse := V3.dot n w < 0
    poles := (some 0, none)
    valid := fun a _ => a ≥ 0 }

/-- An ellipsoid as the linear image of a unit sphere. -/
def egg (u v w : F3) : Patch :=
  let k := max (len u) (len v)
  let rev := V3.dot (V3.cross u v) w < 0
  { pos := fun g h => (ellipse u v g).smul h.cos + w.smul h.sin
    inv := fun d =>
      let (x, y) := (coord d u, coord d v)
      (Float.atan2 y x, Float.atan2 (coord d w) (x * x + y * y).sqrt)
    norm := fun g h =>
      let f := fun (a : F3) (x : Float) => (unit a).smul (x / len a)
      let n := unit (f u (g.cos * h.cos) + f v (g.sin * h.cos) + f w h.sin)
      if rev then n.smul (-1) else n
    second := fun _ _ _ _ => (k, k, max k (len w))
    scale := fun g h => (len (ellipse v (u.smul (-1)) g) * h.cos.abs,
      len (w.smul h.cos - (ellipse u v g).smul h.sin))
    reverse := rev
    poles := (some (-pi / 2), some (pi / 2)) }

/-- Turn a regular profile of radius and height about a unit axis. The bounds are
for radius, radial speed and acceleration of the profile. -/
def turnProfile (axis : F3) (profile tangent : Float → Float × Float)
    (inverse : Float → Float → Float) (bounds : Float → Float → Float × Float × Float)
    (reverse : Bool := false) : Patch :=
  let (u, v) := frameOf axis
  { pos := fun g h =>
      let (r, z) := profile h
      (ellipse u v g).smul r + axis.smul z
    inv := fun d =>
      let (x, y) := (V3.dot d u, V3.dot d v)
      (Float.atan2 y x, inverse (len ⟨x, y, 0⟩) (V3.dot d axis))
    norm := fun g h =>
      let (dr, dz) := tangent h
      unit ((ellipse u v g).smul dz - axis.smul dr)
    second := fun _ _ => bounds
    scale := fun _ h =>
      let (dr, dz) := tangent h
      ((profile h).1.abs, len ⟨dr, dz, 0⟩)
    reverse }

/-- Check a rounded nonzero value against both ends of its rational enclosure. -/
private def enclosed (i : Iv) : Option Float := do
  let f := Rat.float ((i.lo + i.hi) / 2)
  guard (f.isFinite && f != 0)
  let q := floatRat f
  let e := q.abs / 1000000000000000
  guard (q - e ≤ i.lo && i.hi ≤ q + e)
  return f

/-- Convert a reduced coefficient only when a rational enclosure confirms its scale.
The second precision covers tiny radicals down to the binary64 exponent limit. -/
def coefficient (x : Surd) : Option Float :=
  if x.isZero then some 0
  else enclosed (Iv.ofSurd x 160) <|> enclosed (Iv.ofSurd x 1200)

/-- Convert the components of a reduced profile vector. -/
def vector (v : P3) : Option F3 := do
  return ⟨← coefficient v.x, ← coefficient v.y, ← coefficient v.z⟩

/-- A checked scalar for a chart or one of its boundary curves. -/
def scalar (x : Surd) : Except String Float :=
  match coefficient x with
  | some f => .ok f
  | none => .error "an unresolved geometric coefficient"

/-- A checked origin or direction. -/
def position (v : P3) : Except String F3 :=
  match vector v with
  | some p => .ok p
  | none => .error "an unresolved geometric vector"

/-- A physical axis used in products up to the fourth power, with room for
the sums in the Gram matrix and its discriminant. -/
def semiAxis (a : P3) : Except String F3 := do
  let v ← position a
  let l := len v
  if !(1e-70 ≤ l && l ≤ 1e70) then throw "an unresolved semi-axis length"
  return v

/-- Extract the exact change in height units and a direction whose largest
component has magnitude one. The caller changes the profile in the same units. -/
def direction (a : P3) : Except String (Surd × F3) := do
  let larger := fun (x y : Surd) => if (x - y).sign < 0 then y else x
  let m := larger a.x.abs (larger a.y.abs a.z.abs)
  if m.isZero then throw "a zero axis"
  let v ← position (a.smul m.inv)
  if !validFrame (unit v) then throw "an unresolved axis frame"
  return (m, v)

/-- Reduce the equation exactly before rounding. The second result is centered
at the vertex, equator or waist. The first is its displacement along the axis. -/
def quad (a : F3) (p q s : Surd) : Option (Surd × Patch) := do
  let n := unit a
  let l := len a
  guard (l > 0 && l.isFinite)
  if s.isZero then
    if q.isZero then
      guard (p.sign > 0)
      let r := (← coefficient p).sqrt
      return (0, turnProfile n (fun t => (r, t)) (fun _ => (0, 1)) (fun _ z => z)
        (fun _ _ => (r, 0, 0)))
    let k := l / (← coefficient q)
    guard (k.isFinite && k != 0)
    let patch := turnProfile n (fun t => (t, k * t * t)) (fun t => (1, 2 * k * t))
      (fun r _ => r) (fun x y => (max x.abs y.abs, 1, 2 * k.abs)) (q.sign < 0)
    return (-p / q, { patch with poles := (some 0, none) })
  let z := -q / (2 * s)
  let m := p + q * z / 2
  guard (m.sign > 0)
  let radius ← coefficient m
  if s.sign < 0 then
    let (u, v) := frameOf n
    let h := (← coefficient (-m / s)).sqrt
    guard (h > 0 && (l * h).isFinite && (radius.sqrt > 0))
    return (z, egg (u.smul radius.sqrt) (v.smul radius.sqrt) (a.smul h))
  let k ← coefficient s
  let r := fun (t : Float) => (radius + k * t * t).sqrt
  return (z, turnProfile n (fun t => (r t, l * t)) (fun t => (k * t / r t, l))
    (fun _ h => h / l) (fun x y => (max (r x) (r y), k.sqrt, k / radius.sqrt)))

/-- A smooth cubic profile. The determinant selects the outward side. The radius
must stay positive on the entire parameter interval. -/
def lathe (a : F3) (r : Surd) (v w : Surd × Surd) (b : Surd) : Option Patch := do
  let l := len a
  let det := v.1 * w.2 - v.2 * w.1
  let disc := v.1 * v.1 - 3 * w.1 * w.1 * b
  guard (b.sign > 0 && !det.isZero)
  let (x, y) := (← coefficient v.1, l * (← coefficient v.2))
  let (u, t) := (← coefficient w.1, l * (← coefficient w.2))
  let (r, b) := (← coefficient r, ← coefficient b)
  let det := l * (← coefficient det)
  guard (det.isFinite && det != 0 && y.isFinite && t.isFinite)
  guard ((y == 0) == v.2.isZero && (t == 0) == w.2.isZero)
  let profile := fun (h : Float) =>
    let k := h * (h * h + b)
    (r + x * h * h + u * k, y * h * h + t * k)
  let tangent := fun (h : Float) =>
    let k := 3 * h * h + b
    (2 * x * h + u * k, 2 * y * h + t * k)
  let bounds := fun (lo hi : Float) =>
    let m := max lo.abs hi.abs
    let last := 2 * len ⟨x, y, 0⟩ + 6 * m * len ⟨u, t, 0⟩
    (r.abs + x.abs * m * m + u.abs * m * (m * m + b),
      2 * x.abs * m + u.abs * (3 * m * m + b), last)
  let patch := turnProfile (unit a) profile tangent
    (fun i j => (x * j - y * (i - r)) / (t * (i - r) - u * j + b * det))
    bounds (det > 0)
  let disc ← coefficient disc
  let roots := if u == 0 then [0] else if disc < 0 then [] else
    [(-x - disc.sqrt) / (3 * u), (-x + disc.sqrt) / (3 * u)]
  return { patch with valid := fun lo hi =>
    (lo :: hi :: roots).all fun h => h < lo || h > hi || (profile h).1 > 0 }

/-- Turn a regular ellipse or parabola from the kernel's conic reduction. For an ellipse
that crosses the axis, rotate its parameter to center the positive-radius arc at zero. -/
def spun (a : F3) (q : Conic) : Option (Surd × Patch) := do
  let (curve, rev) ← (Surf.profile (vec 0 0 0) (vec 0 0 1) q (vec 1 0 0)).toOption
  let oval := curve matches .ellipse ..
  let (c, u, w) ← match curve with
    | .ellipse c u w | .bow c u w false => some (c, u, w)
    | _ => none
  let z := c.z
  let equal := c.x * c.x - (u.x * u.x + w.x * w.x)
  if oval then guard (!equal.isZero && (c.x.sign > 0 || equal.sign < 0))
  let gap ← if oval then coefficient equal else some 0
  let (c, u, w) := (← vector { c with z := 0 }, ← vector u, ← vector w)
  let l := len a
  let project := fun (v : F3) => (v.x, l * v.z)
  let size := max (len u) (len w)
  guard (len u > 0 && len w > 0 && (max 1 l * size).isFinite)
  -- The kernel has already made these axes perpendicular.
  let inv := fun (r z : Float) =>
    let d := (⟨r, 0, z / l⟩ : F3) - c
    (coord d u, coord d w)
  if oval then
    let R := len ⟨u.x, w.x, 0⟩
    guard (R > 0 && c.x + R > 0 && (c.x + R).isFinite)
    -- The inner extreme controls both the peak of a small cap and the
    -- angle at an axis crossing. Check it by rationalizing the difference.
    -- Keep at least all but six bits of the radial scale through the
    -- subtraction, even when the peak happens to be represented exactly.
    guard (c.x + R ≥ R / 64)
    let near := gap / (c.x.abs + R)
    guard (near != 0 && (c.x.abs - R - near).abs ≤ near.abs * 1e-15)
    let phase := Float.atan2 w.x u.x
    let patch := turnProfile (unit a) (fun t => project (c + ellipse u w (t + phase)))
      (fun t => project (ellipse w (u.smul (-1)) (t + phase)))
      (fun r z => let (x, y) := inv r z; wrapAngle (Float.atan2 y x - phase))
      (fun _ _ => (c.x + R, R, max 1 l * size)) rev
    guard ((c.x > R) == (equal.sign > 0))
    if c.x > R then return (z, { patch with ring := true })
    let stop := Float.acos (-c.x / R)
    guard (0 < stop && stop < pi)
    return (z, { patch with poles := (some (-stop), some stop) })
  let profile := fun (t : Float) => project (c + u.smul t + w.smul (t * t))
  let patch := turnProfile (unit a) profile (fun t => project (u + w.smul (2 * t)))
    (fun r z => (inv r z).1) (fun lo hi =>
      let m := max lo.abs hi.abs
      (c.x.abs + m * (u.x.abs + m * w.x.abs), u.x.abs + 2 * m * w.x.abs,
        2 * max 1 l * len w)) rev
  return (z, { patch with valid := fun lo hi =>
    let t := if w.x > 0 then min hi (max lo (-u.x / (2 * w.x))) else lo
    (profile lo).1 > 0 && (profile hi).1 > 0 && (profile t).1 > 0 })

/-- Recover the ellipse parameter of a point on a regular parallel. In one quadrant
the normal from the ellipse spans each direction once. Bisect the tangency condition. -/
def foot (x y a b : Float) : Float := Id.run do
  if y == 0 then return if x ≥ 0 then 0 else pi
  if x == 0 then return if y > 0 then pi / 2 else -pi / 2
  let mut lo := 0.0
  let mut hi := pi / 2
  for _ in [0:54] do
    let t := (lo + hi) / 2
    let f := (a * a - b * b) * t.cos * t.sin - a * x.abs * t.sin + b * y.abs * t.cos
    if f > 0 then lo := t else hi := t
  let g := if x < 0 then pi - lo else lo
  return if y < 0 then -g else g

/-- Bounds on the angular speed and acceleration of the outward unit normal of
an ellipse in terms of the ratio of its longest and shortest semi-axes. -/
def normalBounds (ratio : Float) : Float × Float := (ratio, 3 * ratio * ratio)

/-- Offset a spheroid along its normal. Its meridian is a regular parallel of an ellipse. -/
def spheroid (u v w : F3) (d : Float) : Patch :=
  let (a, b) := (len u, len w)
  let (k, m) := normalBounds (max a b / min a b)
  let rev := V3.dot (V3.cross u v) w < 0
  let n := fun (g h : Float) =>
    unit ((ellipse u v g).smul (h.cos / (a * a)) + w.smul (h.sin / (b * b)))
  { pos := fun g h => (ellipse u v g).smul h.cos + w.smul h.sin + (n g h).smul d
    inv := fun p =>
      let (x, y) := (coord p u, coord p v)
      (Float.atan2 y x, foot (a * (x * x + y * y).sqrt) (b * coord p w) a b)
    norm := fun g h => if rev then (n g h).smul (-1) else n g h
    second := fun _ _ _ _ => (a + d.abs, a + d.abs * k, max a b + d.abs * m)
    scale := fun _ h => (a * h.cos.abs, max a b)
    reverse := rev
    poles := (some (-pi / 2), some (pi / 2)) }

/-- An offset extrusion, a sloped ellipse, or a circular rounding. Height is the
extrusion parameter for straight slopes and an angle for circular sections. -/
def parallel (u v axis : F3) (offset slope : Float) (round : Option Bool) : Patch :=
  let (a, b, l) := (len u, len v, len axis)
  let (k, m) := normalBounds (a / b)
  let n := fun (g : Float) => unit (u.smul (g.cos / (a * a)) + v.smul (g.sin / (b * b)))
  let d := fun (h : Float) => match round with
    | none => offset + slope * h
    | some outer => (if outer then l else -l) * (1 - h.cos)
  let rev := V3.dot (V3.cross u v) axis < 0
  let outer := round == some true
  { pos := fun g h => ellipse u v g + (n g).smul (d h) +
      axis.smul (if round.isSome then h.sin else h)
    inv := fun p =>
      let h := coord p axis
      (foot (a * coord p u) (b * coord p v) a b,
        if round.isSome then Float.asin (min 1 (max (-1) h)) else h)
    norm := fun g h =>
      let normal := if round.isSome then
          (n g).smul h.cos - (unit axis).smul (if outer then h.sin else -h.sin)
        else unit ((n g).smul l - (unit axis).smul slope)
      if rev then normal.smul (-1) else normal
    second := fun _ _ lo hi =>
      let t := if round.isSome then l else slope.abs
      (a + m * max (d lo).abs (d hi).abs, t * k, if round.isSome then l else 0)
    scale := fun _ _ => (a, if round.isSome then l else (l * l + slope * slope).sqrt)
    reverse := rev != outer
    valid := fun lo hi => min (d lo) (d hi) > -b * b / a }

/-- The rim and both flat caps of a thickened elliptical plate. The rim angle and
the radial factor on the caps have zero derivative at the join. -/
def plate (u v : F3) (d : Float) : Patch :=
  let (a, b) := (len u, len v)
  let (k, m) := normalBounds (a / b)
  let axis := unit (V3.cross u v)
  let half := pi / 2
  let n := fun (g : Float) => unit (u.smul (g.cos / (a * a)) + v.smul (g.sin / (b * b)))
  let norm := fun (g h : Float) =>
    if h.abs ≥ half then (if h > 0 then axis else axis.smul (-1))
    else let angle := half * h.sin; (n g).smul angle.cos + axis.smul angle.sin
  { pos := fun g h =>
      (ellipse u v g).smul (if h.abs > half then h.sin.abs else 1) + (norm g h).smul d
    inv := fun p =>
      let (x, y, z) := (coord p u, coord p v, V3.dot p axis / d)
      let r := (x * x + y * y).sqrt
      if r ≤ 1 then
        (Float.atan2 y x, (if z ≥ 0 then 1 else -1) * (pi - r.asin))
      else (foot (a * x) (b * y) a b, Float.asin ((min 1 (max (-1) z)).asin / half))
    norm
    second := fun _ _ _ _ =>
      (a + m * d, max a (half * k * d), max a (d * (half + half * half)))
    scale := fun _ h => (if h.abs > half then a * h.sin.abs else a, max a d)
    poles := (some (-pi), some pi) }

end Patch

end CadView.Cad.Mesh
