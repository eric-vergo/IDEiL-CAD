/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanKernel

/-!
# Charts of the surfaces that the tessellation covers

A chart maps a rectangle of the plane of parameters `(u, v)` onto a surface of leancad's
boundary (`LeanKernel.Surf`), so that a face can be cut into triangles in the plane and the
triangles carried onto the surface. This module gives a chart for each kind that the tessellation
covers (plane, sphere, cylinder, cone, torus), in floating point, with:

* the point and the outward normal at a parameter, and the parameter of a point on the surface;
* bounds on the second derivatives of the chart over a box of parameters, from which
  `CadView.Cad.Mesh.Chart.quad` bounds how far a flat triangle lies from the surface;
* where the chart is periodic and where a line of parameters maps to one point (the poles of a
  sphere and of a spindle torus, the apex of a cone).

A chart is oriented so that `∂u × ∂v` points out of the face's solid: for a face whose solid lies
on the other side of its surface (`out` false in leancad's terms), the chart runs `u` the other
way.

The bound: for a triangle of the plane with corners `p₀, p₁, p₂`, the flat triangle through their
images and the image of the triangle are within `(M_uu Δu² + 2 M_uv Δu Δv + M_vv Δv²) / 8` of
each other, point by point, where `Δu` and `Δv` are the extents of the triangle and the `M`
bound the lengths of the second derivatives over its box. The derivation is in
`docs/design/cad-mesh.md`.

## Main definitions

* `CadView.Cad.Mesh.Chart`: a chart, and `Chart.of?`, the chart of a surface.
* `CadView.Cad.Mesh.Chart.point`, `Chart.normal`, `Chart.param`.
* `CadView.Cad.Mesh.Chart.quad`: the bound of a triangle or a segment over a box of parameters.

## Tags

CAD, tessellation, chart, surface, bound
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

/-- The length of `a`. -/
def len (a : F3) : Float := F3.len a

/-- `a` scaled to length 1, or `a` when it is zero. -/
def unit (a : F3) : F3 := let l := len a; if l > 0 then V3.smul (1 / l) a else a

/-- Two unit vectors that make, with the unit vector `e3`, a right-handed frame
`(e1, e2, e3)`. -/
def frameOf (e3 : F3) : F3 × F3 :=
  let h : F3 := if e3.x.abs ≤ e3.y.abs && e3.x.abs ≤ e3.z.abs then ⟨1, 0, 0⟩
    else if e3.y.abs ≤ e3.z.abs then ⟨0, 1, 0⟩ else ⟨0, 0, 1⟩
  let e1 := unit (V3.cross e3 h)
  (e1, V3.cross e3 e1)

/-- The kinds of surface the tessellation covers, with their sizes. -/
inductive Shape where
  /-- A plane. -/
  | plane
  /-- A sphere of radius `r`. -/
  | sphere (r : Float)
  /-- A circular cylinder of radius `r`. -/
  | cylinder (r : Float)
  /-- A circular cone whose half angle has the sine `s` and the cosine `c`. -/
  | cone (s c : Float)
  /-- A torus: the circle of radius `r` centred `R` out from the axis, turned about it. It is a
  ring where `r < R`, an apple where `r > R > 0`, and a lemon where `R < 0`. -/
  | torus (R r : Float)
  deriving Repr, Inhabited

/-- A chart of a surface (see the module docstring). Its "turned" parameters `(g, h)` are those of
the surface's own form: for a plane the coordinates in the plane; for a sphere the longitude and
the latitude; for a cylinder the angle and the height; for a cone the angle and the distance from
the apex along the surface; for a torus the angle about the axis and the angle about the tube.
The chart's `(u, v)` are these, with `u` reversed when `flip` holds, and the two exchanged
(`g = -v`, `h = u`) when `swap` holds. -/
structure Chart where
  /-- The kind and sizes. -/
  shape : Shape
  /-- The origin: the point of the plane nearest the origin, or the centre, or the apex. -/
  o : F3
  /-- The first axis of the frame. -/
  e1 : F3
  /-- The second axis of the frame. -/
  e2 : F3
  /-- The third axis: the plane's normal, or the axis of the surface. -/
  e3 : F3
  /-- Whether `u` runs against the surface's own angle, for a face on the other side. -/
  flip : Bool := false
  /-- Whether `u` and `v` are exchanged (a torus whose face's loops turn about the tube). -/
  swap : Bool := false
  deriving Repr, Inhabited

namespace Chart

/-- The turned parameters `(g, h)` of the chart's `(u, v)`. -/
def turned (c : Chart) (p : P2) : Float × Float :=
  let a := if c.flip then -p.u else p.u
  if c.swap then (-p.v, a) else (a, p.v)

/-- The chart's `(u, v)` of the turned parameters `(g, h)`. -/
def ofTurned (c : Chart) (g h : Float) : P2 :=
  let (a, v) := if c.swap then (h, -g) else (g, h)
  ⟨if c.flip then -a else a, v⟩

/-- The unit vector at the angle `g` in the plane of `e1` and `e2`. -/
def radial (c : Chart) (g : Float) : F3 := V3.smul g.cos c.e1 + V3.smul g.sin c.e2

/-- The point at the turned parameters `(g, h)`. -/
def pointTurned (c : Chart) (g h : Float) : F3 :=
  match c.shape with
  | .plane => c.o + V3.smul g c.e1 + V3.smul h c.e2
  | .sphere r => c.o + V3.smul (r * h.cos) (c.radial g) + V3.smul (r * h.sin) c.e3
  | .cylinder r => c.o + V3.smul r (c.radial g) + V3.smul h c.e3
  | .cone s k => c.o + V3.smul (h * s) (c.radial g) + V3.smul (h * k) c.e3
  | .torus R r => c.o + V3.smul (R + r * h.cos) (c.radial g) + V3.smul (r * h.sin) c.e3

/-- The point of the surface at `p`. -/
def point (c : Chart) (p : P2) : F3 := let (g, h) := c.turned p; c.pointTurned g h

/-- The unit normal at the turned parameters `(g, h)` that points out of the surface's own solid
(away from the axis or the centre; for a plane, along `e3`). -/
def normalTurned (c : Chart) (g h : Float) : F3 :=
  match c.shape with
  | .plane => c.e3
  | .sphere _ | .torus .. => V3.smul h.cos (c.radial g) + V3.smul h.sin c.e3
  | .cylinder _ => c.radial g
  | .cone s k => V3.smul k (c.radial g) - V3.smul s c.e3

/-- The unit normal at `p` that points out of the face's solid: the surface's own normal, turned
round when the chart is flipped. On a line of parameters that maps to one point, where the normal
depends on `u`, the normal along the axis. -/
def normal (c : Chart) (p : P2) : F3 :=
  let (g, h) := c.turned p
  let n := match c.shape with
    | .cone .. => if h ≤ 0 then V3.smul (-1) c.e3 else c.normalTurned g h
    | .torus R r =>
      if R ≤ 0 || r > R then
        let ρ := R + r * h.cos
        if ρ ≤ 0 then (if h > 0 then c.e3 else V3.smul (-1) c.e3) else c.normalTurned g h
      else c.normalTurned g h
    | _ => c.normalTurned g h
  if c.flip then V3.smul (-1) n else n

/-- The turned parameters of the point `x` of the surface: its angle and its height, latitude,
distance from the apex or angle about the tube. The angles are in `(-π, π]`. -/
def paramTurned (c : Chart) (x : F3) : Float × Float :=
  let d := x - c.o
  let (a, b, z) := (V3.dot d c.e1, V3.dot d c.e2, V3.dot d c.e3)
  let ρ := (a * a + b * b).sqrt
  let g := Float.atan2 b a
  match c.shape with
  | .plane => (a, b)
  | .sphere _ => (g, Float.atan2 z ρ)
  | .cylinder _ => (g, z)
  | .cone s k => (g, k * z + s * ρ)
  | .torus R _ => (g, Float.atan2 z (ρ - R))

/-- The lengths in space of the steps of 1 in `u` and in `v` at `p` (the square roots of the
diagonal of the first fundamental form, which is diagonal in these charts): how the chart
stretches the plane there. -/
def scales (c : Chart) (p : P2) : Float × Float :=
  let (_, h) := c.turned p
  let (sg, sh) := match c.shape with
    | .plane => (1, 1)
    | .sphere r => (r * h.cos.abs, r)
    | .cylinder r => (r, 1)
    | .cone s _ => (s * h.abs, 1)
    | .torus R r => ((R + r * h.cos).abs, r.abs)
  if c.swap then (sh, sg) else (sg, sh)

/-- The parameter of the point `x` of the surface, its angles in `(-π, π]` before `flip` and
`swap`. -/
def param (c : Chart) (x : F3) : P2 := let (g, h) := c.paramTurned x; c.ofTurned g h

/-- Whether the turned parameter `h` lies on a line that the chart maps to one point: a pole of a
sphere or of an apple or a lemon, or the apex of a cone. -/
def singularTurned (c : Chart) (h : Float) : Bool :=
  match c.shape with
  | .sphere _ => h.abs ≥ pi / 2 * (1 - 1e-12)
  | .cone .. => h ≤ 0
  | .torus R r => (R ≤ 0 || r > R) && R + r * h.cos ≤ r.abs * 1e-12
  | _ => false

/-- The value of `v` on the chart's lines that map to one point, the lower and the upper, when
there are such lines (and `swap` does not hold). -/
def singularV (c : Chart) : Option Float × Option Float :=
  if c.swap then (none, none) else
  match c.shape with
  | .sphere _ => (some (-(pi / 2)), some (pi / 2))
  | .cone .. => (some 0, none)
  | .torus R r =>
    if R ≤ 0 || r > R then let h := Float.acos (-R / r); (some (-h), some h) else (none, none)
  | _ => (none, none)

/-- Whether `u` is an angle, periodic with period `2π`. -/
def periodicU (c : Chart) : Bool := match c.shape with | .plane => false | _ => true

/-- Whether `v` is an angle too: a ring torus. -/
def periodicV (c : Chart) : Bool :=
  match c.shape with | .torus R r => R > 0 && r < R | _ => false

/-- The largest of `|cos x|` for `x` from `a` to `b`. -/
def maxAbsCos (a b : Float) : Float :=
  if (a / pi).ceil ≤ (b / pi).floor then 1 else max a.cos.abs b.cos.abs

/-- The largest of `|sin x|` for `x` from `a` to `b`. -/
def maxAbsSin (a b : Float) : Float := maxAbsCos (a - pi / 2) (b - pi / 2)

/-- The smallest and the largest of `cos x` for `x` from `a` to `b`. -/
def cosRange (a b : Float) : Float × Float :=
  let hasMax := (b / turn).floor ≥ (a / turn).ceil
  let hasMin := ((b - pi) / turn).floor ≥ ((a - pi) / turn).ceil
  let lo := if hasMin then -1 else min a.cos b.cos
  let hi := if hasMax then 1 else max a.cos b.cos
  (lo, hi)

/-- Bounds `(M_gg, M_gh, M_hh)` on the lengths of the second derivatives of the point in the
turned parameters, over the box of `g` from `g₀` to `g₁` and `h` from `h₀` to `h₁`. -/
def secondTurned (c : Chart) (h₀ h₁ : Float) : Float × Float × Float :=
  match c.shape with
  | .plane => (0, 0, 0)
  | .cylinder r => (r, 0, 0)
  | .sphere r => (r * maxAbsCos h₀ h₁, r * maxAbsSin h₀ h₁, r)
  | .cone s _ => (s * max h₀.abs h₁.abs, s, 0)
  | .torus R r =>
    let (lo, hi) := cosRange h₀ h₁
    (max (R + r * lo).abs (R + r * hi).abs, r.abs * maxAbsSin h₀ h₁, r.abs)

/-- A bound on the distance between the flat triangle (or segment) through the images of points
of the plane of parameters and the image of the triangle (or segment), for points whose
parameters span `u` from `u₀` to `u₁` and `v` from `v₀` to `v₁`:
`(M_uu Δu² + 2 M_uv Δu Δv + M_vv Δv²) / 8` (see the module docstring). -/
def quad (c : Chart) (u₀ u₁ v₀ v₁ : Float) : Float :=
  let (du, dv) := (u₁ - u₀, v₁ - v₀)
  -- The turned box: `swap` exchanges the two parameters, and `flip` reverses `u`.
  let (h₀, h₁, dg, dh) := if c.swap then
      let (a, b) := if c.flip then (-u₁, -u₀) else (u₀, u₁); (a, b, dv, du)
    else (v₀, v₁, du, dv)
  let (mgg, mgh, mhh) := c.secondTurned h₀ h₁
  (mgg * dg * dg + 2 * mgh * dg * dh + mhh * dh * dh) / 8

/-- `quad` over the box of the points `ps`. -/
def quadOf (c : Chart) (ps : Array P2) : Float :=
  let u₀ := ps.foldl (fun m p => min m p.u) (ps[0]!).u
  let u₁ := ps.foldl (fun m p => max m p.u) (ps[0]!).u
  let v₀ := ps.foldl (fun m p => min m p.v) (ps[0]!).v
  let v₁ := ps.foldl (fun m p => max m p.v) (ps[0]!).v
  c.quad u₀ u₁ v₀ v₁

/-- The chart of the surface `s` for a face on side `out` (true where the face's solid is the
surface's own), with the axis `axis` for a sphere (any unit vector; the poles lie on it), or the
kind's name when the tessellation does not cover the kind. -/
def of? (s : Surf) (out : Bool) (axis : F3 := ⟨0, 0, 1⟩) : Except String Chart := do
  let flip := !out
  match s with
  | .plane n d =>
    let n := P3.float n
    let l := len n
    let e3 := V3.smul (1 / l) n
    let (e1, e2) := frameOf e3
    return { shape := .plane, o := V3.smul (Surd.float d / l) e3, e1, e2, e3, flip }
  | .sphere c r2 =>
    let (e1, e2) := frameOf axis
    return { shape := .sphere (Surd.float r2).sqrt, o := P3.float c, e1, e2, e3 := axis, flip }
  | .cyl c a r2 =>
    let e3 := unit (P3.float a)
    let (e1, e2) := frameOf e3
    return { shape := .cylinder (Surd.float r2).sqrt, o := P3.float c, e1, e2, e3, flip }
  | .cone c a k2 =>
    let e3 := unit (P3.float a)
    let (e1, e2) := frameOf e3
    let k2 := Surd.float k2
    let cs := 1 / (1 + k2).sqrt
    return { shape := .cone (k2.sqrt * cs) cs, o := P3.float c, e1, e2, e3, flip }
  | .torus c a R r =>
    let e3 := unit (P3.float a)
    let (e1, e2) := frameOf e3
    return { shape := .torus (Surd.float R) (Surd.float r), o := P3.float c, e1, e2, e3, flip }
  | s => throw s.kind

end Chart

end CadView.Cad.Mesh
