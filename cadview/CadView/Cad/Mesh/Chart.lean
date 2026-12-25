/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView.Cad.Mesh.Surface

/-!
# Charts of the surfaces that the tessellation covers

A chart maps a rectangle of the plane of parameters `(u, v)` onto a surface of leancad's
boundary (`LeanKernel.Surf`), so that a face can be cut into triangles in the plane and the
triangles carried onto the surface. This module gives a chart for each kind that the tessellation
covers, in floating point, with:

* the point and the outward normal at a parameter, and the parameter of a point on the surface;
* bounds on the second derivatives of the chart over a box of parameters, from which
  `CadView.Cad.Mesh.Chart.quad` bounds how far a flat triangle lies from the surface;
* where the chart is periodic and where a line of parameters maps to one point (for example, the
  poles of a sphere or the apex of a cone).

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
  ring where `r < R`, a horn where `r = R`, an apple where `r > R > 0`, and a lemon where
  `R < 0`. -/
  | torus (R r : Float)
  /-- An extrusion, a surface of revolution, an offset, an ellipsoid or a saddle. -/
  | patch (p : Patch)
  deriving Inhabited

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
  deriving Inhabited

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
  | .patch p => c.o + p.pos g h
  | .plane => c.o + V3.smul g c.e1 + V3.smul h c.e2
  | .sphere r => c.o + V3.smul (r * h.cos) (c.radial g) + V3.smul (r * h.sin) c.e3
  | .cylinder r => c.o + V3.smul r (c.radial g) + V3.smul h c.e3
  | .cone s k => c.o + V3.smul (h * s) (c.radial g) + V3.smul (h * k) c.e3
  | .torus R r => c.o + V3.smul (R + r * h.cos) (c.radial g) + V3.smul (r * h.sin) c.e3

/-- The point of the surface at `p`. -/
def point (c : Chart) (p : P2) : F3 := let (g, h) := c.turned p; c.pointTurned g h

/-- The unit normal at the turned parameters `(g, h)` in parameter order. -/
def normalTurned (c : Chart) (g h : Float) : F3 :=
  match c.shape with
  | .patch p => p.norm g h
  | .plane => c.e3
  | .sphere _ | .torus .. => V3.smul h.cos (c.radial g) + V3.smul h.sin c.e3
  | .cylinder _ => c.radial g
  | .cone s k => V3.smul k (c.radial g) - V3.smul s c.e3

/-- The unit normal at `p` that points out of the face's solid: the surface's own normal, turned
round when the chart is flipped. At the apex of a circular cone or an end of a spindle
torus, use the axis. At the tip of a horn, use the normal for the given generator. -/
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
  | .patch p => p.inv d
  | .plane => (a, b)
  | .sphere _ => (g, Float.atan2 z ρ)
  | .cylinder _ => (g, z)
  | .cone s k => (g, k * z + s * ρ)
  | .torus R _ => (g, Float.atan2 z (ρ - R))

/-- The lengths in space of the steps of 1 in `u` and in `v` at `p` or estimates for a
parametric patch. These guide diagonal flips and do not enter the deviation bound. -/
def scales (c : Chart) (p : P2) : Float × Float :=
  let (g, h) := c.turned p
  let (sg, sh) := match c.shape with
    | .patch patch => patch.scale g h
    | .plane => (1, 1)
    | .sphere r => (r * h.cos.abs, r)
    | .cylinder r => (r, 1)
    | .cone s _ => (s * h.abs, 1)
    | .torus R r => ((R + r * h.cos).abs, r.abs)
  if c.swap then (sh, sg) else (sg, sh)

/-- The parameter of the point `x` of the surface, its angles in `(-π, π]` before `flip` and
`swap`. -/
def param (c : Chart) (x : F3) : P2 := let (g, h) := c.paramTurned x; c.ofTurned g h

/-- Whether all first parameters at this height give one point. This includes
the poles of a closed patch, the centers of the plate caps and cone or horn tips. -/
def singularTurned (c : Chart) (h : Float) : Bool :=
  match c.shape with
  | .patch p => p.poles.1.any (fun a => (h - a).abs ≤ 1e-12) ||
    p.poles.2.any (fun a => (h - a).abs ≤ 1e-12)
  | .sphere _ => h.abs ≥ pi / 2 * (1 - 1e-12)
  | .cone .. => h ≤ 0
  | .torus R r => (R ≤ 0 || r ≥ R) && R + r * h.cos ≤ r.abs * 1e-12
  | _ => false

/-- The value of `v` on the chart's lines that map to one point, the lower and the upper, when
there are such lines (and `swap` does not hold). -/
def singularV (c : Chart) : Option Float × Option Float :=
  if c.swap then (none, none) else
  match c.shape with
  | .patch p => p.poles
  | .sphere _ => (some (-(pi / 2)), some (pi / 2))
  | .cone .. => (some 0, none)
  | .torus R r =>
    if R ≤ 0 || r ≥ R then let h := Float.acos (-R / r); (some (-h), some h) else (none, none)
  | _ => (none, none)

/-- The value of `v` on that of the chart's lines that map to one point which is nearer to `v`
(`v` itself when there is none). Both lines of a horn torus map to its tip, and a point beside the
tip tells them apart. -/
def nearLine (c : Chart) (v : Float) : Float :=
  match c.singularV with
  | (some a, some b) => if (v - a).abs ≤ (b - v).abs then a else b
  | (some a, none) | (none, some a) => a
  | (none, none) => v

/-- Whether `u` is an angle, periodic with period `2π`. -/
def periodicU (c : Chart) : Bool :=
  match c.shape with | .patch p => p.angular | .plane => false | _ => true

/-- Whether `v` is an angle too: a ring torus. -/
def periodicV (c : Chart) : Bool :=
  match c.shape with | .patch p => p.ring | .torus R r => R > 0 && r < R | _ => false

/-- The tip of a horn torus, the one point where its tube touches the axis: a curve of the surface
can go through it. `none` for every other chart. -/
def hornTip? (c : Chart) : Option F3 :=
  match c.shape with | .torus R r => if R > 0 && r == R then some c.o else none | _ => none

/-- `x` moved by whole turns to within half a turn of `a`. -/
def beside (a x : Float) : Float := a + wrapAngle (x - a)

/-- The parameters `q` of a point a short way from one with the parameters `p`, unwrapped to lie
within half a turn of them where the chart's parameters are angles that close. -/
def unwrapped (c : Chart) (p q : P2) : P2 :=
  ⟨if c.periodicU then beside p.u q.u else q.u,
   if c.periodicV || c.hornTip?.isSome then beside p.v q.v else q.v⟩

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
def secondTurned (c : Chart) (h₀ h₁ : Float) (g₀ g₁ : Float := 0) :
    Float × Float × Float :=
  match c.shape with
  | .patch p => p.second g₀ g₁ h₀ h₁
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
  let (mgg, mgh, mhh) := c.secondTurned h₀ h₁ u₀ u₁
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
  if !s.proper then throw s.kind
  let ortho := fun (x y z : P3) =>
    (x.dot y).isZero && (x.dot z).isZero && (y.dot z).isZero
  let major := fun (x y : P3) => (x.dot x - y.dot y).sign ≥ 0
  let flip := !out
  let make := fun (o : F3) (patch : Patch) =>
    { shape := .patch patch, o, e1 := ⟨1, 0, 0⟩, e2 := ⟨0, 1, 0⟩,
      e3 := ⟨0, 0, 1⟩, flip := flip != patch.reverse : Chart }
  match s with
  | .plane n d =>
    let (m, n) ← Patch.direction n
    let l := len n
    let e3 := V3.smul (1 / l) n
    let (e1, e2) := frameOf e3
    return { shape := .plane, o := e3.smul ((← Patch.scalar (d / m)) / l), e1, e2, e3, flip }
  | .sphere c r2 =>
    if !validFrame axis then throw "an unresolved sphere frame"
    let (e1, e2) := frameOf axis
    return { shape := .sphere (← Patch.scalar r2).sqrt,
             o := ← Patch.position c, e1, e2, e3 := axis, flip }
  | .cyl c a r2 =>
    let e3 := unit (← Patch.direction a).2
    let (e1, e2) := frameOf e3
    return { shape := .cylinder (← Patch.scalar r2).sqrt,
             o := ← Patch.position c, e1, e2, e3, flip }
  | .cone c a k2 =>
    let e3 := unit (← Patch.direction a).2
    let (e1, e2) := frameOf e3
    let k2 ← Patch.scalar k2
    let cs := 1 / (1 + k2).sqrt
    return { shape := .cone (k2.sqrt * cs) cs, o := ← Patch.position c, e1, e2, e3, flip }
  | .torus c a R r =>
    let e3 := unit (← Patch.direction a).2
    let (e1, e2) := frameOf e3
    return { shape := .torus (← Patch.scalar R) (← Patch.scalar r),
             o := ← Patch.position c, e1, e2, e3, flip }
  | .tube c u v | .trough c u v =>
    return make (← Patch.position c)
      (Patch.extrusion (← Patch.semiAxis u) (← Patch.semiAxis v) none (s matches .tube ..))
  | .wall c u v b =>
    if b.sign ≤ 0 then throw "a cubic cylinder with a cusp or crossing"
    return make (← Patch.position c)
      (Patch.extrusion (← Patch.semiAxis u) (← Patch.semiAxis v) (some (← Patch.scalar b)) false)
  | .horn c u v w =>
    return make (← Patch.position c)
      (Patch.horn (← Patch.semiAxis u) (← Patch.semiAxis v) (← Patch.semiAxis w))
  | .saddle c u v w =>
    return make (← Patch.position c)
      (Patch.saddle (← Patch.semiAxis u) (← Patch.semiAxis v) (← Patch.semiAxis w))
  | .egg c u v w =>
    if !ortho u v w then throw "an ellipsoid without perpendicular axes"
    return make (← Patch.position c)
      (Patch.egg (← Patch.semiAxis u) (← Patch.semiAxis v) (← Patch.semiAxis w))
  | .quad c a .. | .lathe c a .. | .spun c a .. =>
    -- Changing height from t to m*t keeps the physical profile fixed, even
    -- when the original axis or its squared length cannot fit in a Float.
    let (m, axis) ← Patch.direction a
    let some (z, patch) := (match s with
      | .quad _ _ p q k => Patch.quad axis p (q / m) (k / (m * m))
      | .lathe _ _ o v w b =>
        (Patch.lathe axis o.1 (v.1, m * v.2) (w.1, m * w.2) b).map (m * o.2, ·)
      | .spun _ _ q => Patch.spun axis (q.along m.inv 0)
      | _ => none) | throw "an unresolved or disconnected profile"
    return make (← Patch.position (c + a.smul (z / m))) patch
  | .husk c u v w long offset =>
    if !ortho u v w || (if v.isZero then long || !major u w else
        !(u.dot u - v.dot v).isZero || !(if long then major w u else major u w)) then
      throw "an ellipse offset without the required semi-axes"
    let (big, small) := if long then (w.dot w, u.dot u) else (u.dot u, w.dot w)
    if (offset * big + small).sign ≤ 0 then throw "an ellipse offset where normals meet"
    let some ratio := Patch.coefficient offset | throw "an unresolved ellipse offset"
    let (x, z) := (← Patch.semiAxis u, ← Patch.semiAxis w)
    let y ← if v.isZero then pure (⟨0, 0, 0⟩ : F3) else Patch.semiAxis v
    let (a, b) := (max (len x) (len z), min (len x) (len z))
    let d := a * ratio
    if !d.isFinite || (d == 0 && !offset.isZero) then throw "an unresolved ellipse offset"
    if d ≤ -(b * b / a) then throw "an ellipse offset where normals meet"
    if v.isZero then
      return make (← Patch.position c) (Patch.parallel x z (unit (V3.cross x z)) d 0 none)
    return make (← Patch.position c) (Patch.spheroid x y z d)
  | .eave c u v a =>
    if !ortho u v a || !major u v then throw "a slope without the required semi-axes"
    let x ← Patch.semiAxis u
    let slope := Patch.parallel x (← Patch.semiAxis v) (← Patch.semiAxis a) 0 (-len x) none
    return make (← Patch.position c) slope
  | .bead c u v a outer =>
    if !ortho u v a || !major u v then throw "a round without the required semi-axes"
    if (a.dot a * u.dot u - v.dot v * v.dot v).sign > 0 then
      throw "a round wider than the ellipse allows"
    let (x, y, z) := (← Patch.semiAxis u, ← Patch.semiAxis v, ← Patch.semiAxis a)
    return make (← Patch.position c) (Patch.parallel x y z 0 0 (some outer))
  | .plate c u v offset =>
    if !(u.dot v).isZero || !major u v then throw "a plate without the required semi-axes"
    let x ← Patch.semiAxis u
    let d := len x * (← Patch.scalar offset)
    if !d.isFinite || d ≤ 0 then throw "an elliptic plate without thickness"
    return make (← Patch.position c) (Patch.plate x (← Patch.semiAxis v) d)

end Chart

end CadView.Cad.Mesh
