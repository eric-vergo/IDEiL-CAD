# Triangles with a stated bound

`CadView.Cad.Mesh.tessellate` (`cadview/CadView/Cad/Mesh.lean` and `cadview/CadView/Cad/Mesh/`)
turns leancad's boundary of a solid (`LeanKernel.Brep`) and a requested deviation `δ` into
triangles for its faces and polylines for its edges, and states a bound on how far they are from
the boundary. `CadView.Cad.Mesh.sceneOf` writes the result as a scene
(`docs/design/cad-scene-format.md`), whose deviation carries the stated bound. The bound is
derived, not proved: one step of its derivation is assumed ("The strip", below), and it is computed
in floating point, but for the bound of a chord where two surfaces cross ("Crossings", below). The modules import
leancad and Lean's core library only (layer `Cad` of `scripts/layers.txt`); no program of IDEiL
links them. The CAD worker uses the library through the plugin
loaded by the file's import of `CadView`. See [the worker design](cad-worker.md) for the space
estimate and the conversion of relative resolution to absolute deviation.

## What is covered

| Surface (`LeanKernel.Surf`) | Chart `(u, v)` | Lines that map to one point |
| --- | --- | --- |
| `plane n d` | the coordinates in the plane | none |
| `sphere c r2` | longitude, latitude about an axis chosen per face | the two poles |
| `cyl c a r2` | angle about the axis, height along it | none |
| `cone c a k2` | angle about the axis, distance from the apex along the surface | the apex |
| `torus c a R r`, ring (`r < R`) | angle about the axis, angle about the tube | none (both angles periodic) |
| `torus`, apple (`r > R > 0`) or lemon (`R < 0`) | as the ring, the tube angle in `[-v₀, v₀]`, `cos v₀ = -R / r` | the two points on the axis |
| `torus` whose tube touches its axis (`r = R`), a horn torus | as the ring, the tube angle in `[-π, π]` | its tip, which both ends of the tube angle map to |
| `tube`, `trough`, `wall` | angle, linear or cubic parameter, and height along the extrusion | none |
| `horn` | angle, scale from the tip | the tip |
| `egg` | longitude, latitude | the two poles |
| `quad` | longitude, latitude or radius or axial coordinate | poles of a spheroid or vertex of a paraboloid |
| `spun`, `lathe` | longitude, conic or cubic parameter | ends of a positive arc of an ellipse |
| `husk` | longitude and latitude, or ellipse angle and height | poles of a spheroidal offset |
| `plate` | ellipse angle, parameter around the rim and across the caps | centres of the caps |
| `eave`, `bead` | ellipse angle, height or angle on the circular section | none |
| `saddle` | coordinates of the bilinear graph | none |

Each chart is oriented so that `∂u × ∂v` points out of the face's solid; for a face whose solid is
on the other side of its surface (a hole's wall), `u` runs the other way.

| Curve of an edge (`LeanKernel.Curve`) | Parameter | `K`, a bound on `|γ''|` over the edge |
| --- | --- | --- |
| `line p v` | `t` | 0 |
| `circle`, `ellipse c u w` | the angle `θ` of `c + cos θ u + sin θ w` | the longer semi-axis (the square root of the larger eigenvalue of the Gram matrix of `u` and `w`) |
| `bow c u w false` (parabola `c + t u + t² w`) | `t` | `2 |w|` |
| `bow c u w true` (hyperbola `c + t u + w / t`, `t > 0`) | `log t` | `t_max |u| + |w| / t_min` |
| `cube c v w b` (`c + t² v + (t³ + b t) w`) | `t` | `2 |v| + 6 max |t| |w|` |
| `beside` (a complete parallel to an ellipse) | the ellipse angle | `A + 3 (A/B)² |d|` with semi-axes `A ≥ B` and offset `d` |
| `tubed` (a ring torus with a plane, or with a cylinder, a cone or a sphere about a parallel axis) | the angle round the tube, on one root | none; see "Crossings" |
| `crossed` (a circular cylinder with a quadric, a cone with a sphere) | the angle about the axis, on one root | none; see "Crossings" |

## The method

1. **Edges.** Each edge is sampled once, at `n` equal steps of its parameter, `n` the smallest
   power of two (from 1, or 8 for a closed curve) for which every chord is within `δ / 4` of its
   arc (`K Δt² / 8`), every chord carried into the chart of each face along the edge has a bound
   (`Chart.quad`, below) of at most `δ / 8`, and no two chords in a row turn by more than 45°.
   The two ends of an edge are the points of leancad's vertices (`Brep.vertices`), so edges that
   meet at a vertex share that point, bit for bit. The polyline of the edge and the boundary of
   both faces along it are these points. Two vertices at one place that one face comes to are one
   point. A vertex at the end of an edge with no bound (below) that lies within another edge of its
   face, on both of that edge's surfaces and no further from its chord than the chord may be from the
   arc, is put into that edge's polyline (`withVertex`): leancad splits an edge only at places that it
   knows exactly. The loops of such a face are then cut where they come to one point twice.
   For an arc from direction `(x, y)` to `(a, b)`, form the cosine `c = xa + yb` and sine
   `s = xb − ya` of the relative angle in exact arithmetic. The sign of `s` selects
   `atan2(|s|, c)` for a short arc or its complement in one turn for a long arc.
   Rotate the first direction by this angle in equal steps. This works across the cut
   at ±π and when two absolute angles would round to the same number. Opposite ends give
   a half turn. Only a curve with both ends absent is closed. Coincident explicit ends
   or a short angle that rounds to zero give no arc.
   For a hyperbola write `t = exp x`. The second derivative with respect to `x` is
   `exp x u + exp(-x) w`. This spaces points by ratio and keeps both tails comparable.
   A unit cone cut at `x + y = 0.1` takes 32 steps across that edge at a deviation of
   0.1 and 64 at 0.03.
   An edge on a crossing of two surfaces is sampled by halving instead, first into steps of less
   than a quarter turn and then where a step is over one of the bounds above, or where two chords
   in a row turn by more than 45°. So its points lie closer where the curve bends more.
   leancad gives a closed edge no vertex where it touches another edge of its face, as where a hole
   touches the border of a plate, and no vertex where an edge goes through the tip of a horn torus.
   The face is pinched there, so the edge's polyline gets the vertex, or the tip, as one of its
   points (`through`).
2. **Loops into the plane.** Each loop of a face is carried into the face's chart and unwrapped
   along its points (each step taken within half a turn of the last), which gives how many times
   it turns round the period. A point on a line that maps to one point (a pole, an apex) becomes a
   stretch of that line, from the angle of the point before to that of the point after. The angle
   between the two is that of the face at the point, and it can be more than half a turn, as on a
   cone round a block's edge that keeps three quarters of its side. So it is not taken as the
   shorter way round but from the side on which the face lies: a loop has the face on its left, so
   it runs forward along the lower line and back along the upper one. Where a face comes to such a
   point several times, in one loop or in several, each stretch goes on to the next edge there that
   the face reaches on its left (`joinStrands`).
3. **Patches, holes and bands.** A loop that does not turn round the period bounds a region of
   the plane: counter-clockwise it is a patch, clockwise a hole. Loops that turn once bound bands:
   one that runs forward in `u` has the face above it, one that runs back has it below. The loops
   of bands are sorted by `v` and paired, a lowest loop that runs back closed below by the lower
   line that maps to one point, a highest that runs forward closed above by the upper one. On a ring
   torus, whose `v` is periodic too, the window of `v` starts in a gap above a loop that runs
   back; a torus face whose loops turn round the tube rather than the axis is charted with the two
   angles exchanged. A band is opened along a straight cut in the plane from a point of its lower
   end to the nearest point of its upper end that crosses no loop at any shift of the period, and,
   where there is such a cut, passes no other corner of one and runs along none (`cutTouches`); the
   cut is sampled within `δ / 8` and its two sides share their points. Each hole belongs to the
   smallest band or patch that holds it at some shift of the period; a face whose holes no patch
   holds, on a chart with two poles, is the whole surface less its holes, one band from pole to
   pole. On a ring torus such a face is a square of one turn each way: the torus is opened along
   one circle about its axis and one about its tube, each in the middle of the widest gap that
   the holes leave, and opposite sides of the square share their points.
4. **Triangles.** Each region (a band or a patch with its holes) is joined into one polygon by
   bridges, each from a hole's rightmost point to the nearest corner that it sees, and cut into
   triangles by clipping ears. A bridge passes no corner, and where bridges meet it starts at the
   corner whose inside it enters, so none cross. An ear holds no other corner, also none that lies
   on its boundary up to rounding, as corners of a row of holes do; a corner between two on a line
   is clipped as a flat triangle only when no other ear is left, so that the face keeps the point
   its neighbour shares. A loop can pass twice through one place, where a face is pinched. A hole
   that has a corner in common with the outer polygon is joined there, without a bridge, a polygon that
   goes round a positive area on each side of a place is cut in two there, and an ear
   at such a place keeps to the part of the inside between the two sides of the polygon at its corner.
5. **Flips.** Each flat triangle (twice its area in the plane at most `10⁻⁹` times the square of
   its longest side) is removed by flipping its longest side with the triangle beyond it, and the
   segments inside the region are flipped until the triangulation is a Delaunay one in the measure
   of the surface: the plane stretched, around each pair of triangles, by the lengths in space of
   steps in `u` and `v` there (`Chart.scales`). For nonorthogonal charts these
   scales approximate lengths and influence only the choice of diagonal. At a pole or apex, a diagonal that avoids a triangle facing
   into the solid takes precedence over the Delaunay condition. A flip never makes a flat triangle, and a segment on the boundary of a region is
   never flipped. A flip for the Delaunay condition does not take the bound of its two triangles
   further over `δ / 4`, unless it brings their normals closer to the surface's, as where it removes
   a sliver; in the second half of the refinement's rounds not even then, so that no flip undoes the
   same cut in every round. A line of a cone on the boundary, an edge or a cut, is one long segment,
   since it lies in the surface, and only thin triangles beside it are within the bound. The
   Delaunay condition wants none of those, so the flips would undo each cut of the refinement there.
   A flat triangle that no flip removes makes the face refused.
6. **Refinement.** Round by round, each triangle whose bound is over `δ / 4`, or whose normal
   makes more than 90° with the surface's normal at its centre, is cut at the middle of its longest
   side (the largest bound `Chart.quad` of a side, then the longest in space), or of its longest
   side inside the region when that one is on the boundary (a triangle with no side inside gets a
   point at its centre). A triangle that gets a middle on a side that is not its longest gets one
   on its longest side inside the region too, and so on along the longest sides, so that triangles
   are bisected along their longest sides and do not wear thin. The triangles with one, two or
   three cut sides are cut into two, three or four, the flips run again around the new triangles,
   and only the triangles that changed are looked at in the next round. A segment on the boundary
   of a region (an edge of the face, a side of a cut, a stretch of a line that maps to one point)
   is never cut, so the sampling of the edges is kept. A face gets no triangles (below) when it
   needs more than 300,000, when 64 rounds are not enough, or when, with no triangle over its
   bound, the triangles that face in are no fewer for eight rounds in a row; the message says
   which.
7. **Whole faces.** A closed chart with no edges, either doubly periodic or bounded by two poles,
   uses a grid of `n_u` by `n_v` cells, two triangles each. The counts double in turn until each
   triangle lies within `δ / 4`.

A triangle whose corners stand for fewer than three points (two corners on a line that maps to
one point) is flat; it takes part in the refinement and is left out of the drawing. Each vertex
carries the surface's normal at it, out of the solid (along the axis at a circular cone's apex,
from one generator at the tip of a horn).

## The bound

Write `σ` for a face's chart, `Ω` for the region of the plane whose image is the face, and `P`
for the polygon of the plane through the parameters of the edges' points (and the cuts and the
lines that map to one point, which lie inside the face). The triangles cover `P`; on each
triangle `T` the drawing is the affine map `L` that agrees with `σ` at the corners.

**Lemma 1 (a triangle).** For `x` in `T`, `|L(x) - σ(x)| ≤ E_T = (M_uu Δu² + 2 M_uv Δu Δv +
M_vv Δv²) / 8`, where `Δu` and `Δv` are the extents of `T` and the `M` bound `|σ_uu|`,
`|σ_uv|`, `|σ_vv|` over its box (`Chart.quad`). *Proof.* With barycentric weights `λᵢ` of `x` and
`dᵢ = pᵢ - x`, Taylor's theorem at `x` gives `σ(pᵢ) = σ(x) + Dσ(x) dᵢ + Rᵢ` with `|Rᵢ| ≤ ½
(M_uu dᵤ² + 2 M_uv |dᵤ dᵥ| + M_vv dᵥ²)`. Since `Σ λᵢ dᵢ = 0`, `L(x) - σ(x) = Σ λᵢ Rᵢ`. The
weighted variance `Σ λᵢ dᵤ²` is at most `Δu² / 4` (Popoviciu's inequality), likewise for `v`, and
`Σ λᵢ |dᵤ dᵥ| ≤ Δu Δv / 4` by Cauchy–Schwarz. ∎ A segment is the case of a flat triangle.

The second derivatives, over a box whose `v` runs from `v₀` to `v₁`:

| Kind | `M_uu` | `M_uv` | `M_vv` |
| --- | --- | --- | --- |
| plane | 0 | 0 | 0 |
| cylinder of radius `r` | `r` | 0 | 0 |
| sphere of radius `R` (`v` the latitude) | `R max |cos v|` | `R max |sin v|` | `R` |
| cone of half angle `α` (`v` the distance from the apex) | `sin α max |v|` | `sin α` | 0 |
| torus (`v` the tube angle) | `max |R + r cos v|` | `r max |sin v|` | `r` |

**Lemma 2 (a chord).** A chord over a step `Δt` of a curve with `|γ''| ≤ K` is within `δ_e =
K Δt² / 8` of the arc, point for point by the parameter (the same argument in one variable).

**Crossings.** At the ends of its range the angle of a crossing has no bounded second derivative,
since the curve turns back there from one root to the other. The bound of its chords comes from the
two surfaces instead (`Mesh/Crossing.lean`), over a box that holds the arc: the kernel's formula of
the curve evaluated on the enclosures of the cosine and the sine. Let `g₁, g₂` be the gradients of
the two equations, `H₁, H₂` their second derivatives and `d = g₁ × g₂`, all enclosed over the box.

* The unit tangent is `d / |d|`, and the curvature vector is
  `-((dᵀ H₁ d) (g₂ × d) + (dᵀ H₂ d) (d × g₁)) / |d|⁴`. Its largest length over the box is `κ`.
* Let `e` be the chord. Where `d · e` keeps clear of 0 over the box, the arc runs forward along `e`
  at `|d · e| / (|d| |e|)` of its speed at least, so its length is at most
  `L = |e|² max |d| / min |d · e|`.
* By arc length the second derivative of the curve has the length of its curvature. Lemma 2 gives
  `δ_e = κ L² / 8`. The arc is taken in four parts, each with its own box, `κ` the largest and
  `L` the sum.
* The arc and its chord lie in the box of the arc, so `δ_e` is also at most its diagonal. This
  alone bounds the last steps at a point where the surfaces touch and `d` vanishes.

For a surface of the second degree the gradient and `H` come from its ten coefficients. For a torus
the equation is half the squared distance from the middle circle, with the gradient `q - R u` and
`dᵀ H d = |d|² - (R / ρ) (d · t)²`, where `q` is the way from the centre, `u` and `t` the unit
vectors away from the axis and about it, and `ρ` the distance from the axis. The intervals have ends
in multiples of `2⁻¹⁰⁰` and every operation rounds outward, so this bound rests on no
binary64 calculation. What is rounded to binary64 is the points themselves, the middles of their
boxes. The derivation is not proved in Lean.

**The strip.** Between each segment of `P`'s boundary and the image in the plane of the arc
between the same two points lies a thin region of the plane. On the surface it is a strip whose
sides are the arc and the image `σ(s)` of the segment; `σ(s)` is within `E_s` of the chord
(Lemma 1 for the segment) and the chord within `δ_e` of the arc, so the sides are within
`η = E_s + δ_e` of each other. We **assume** that every point of the strip lies within `2 η` of
each side: the strip is thin, its steps turn by at most 45° and are short against the surface's
radius. This is the one step of the argument that is not proved.

**The face's bound.** Let `B_F = max E_T + 2 max η`, the maxima over the face's triangles and its
edges. Both ways hold:

* (a) *every point of a triangle is within `B_F` of the face*: a point `L(x)` with `x` in `Ω` is
  within `E_T` of `σ(x)`, a point of the face; one with `x` in a strip is within `E_T` of `σ(x)`,
  which is within `2 η` of the arc, a part of the face's boundary;
* (b) *every point of the face is within `B_F` of the triangles*: a point `σ(x)` with `x` in `P`
  is within `E_T` of `L(x)`; one in a strip is within `2 η` of `σ(s)`, which is within `E_T` of
  the chord, a side of a triangle.

A point of a face in a flat triangle (on a line that maps to one point) is within `E_T` of that
triangle's image, a segment that a drawn triangle has as a side, so (b) holds there too.

**The edges.** Every point of a polyline is within `δ_e` of its edge, and every point of the edge
within `δ_e` of the polyline (Lemma 2). The two ends of a polyline are leancad's vertices, which
are not always the curve's points at its end parameters: leancad places a vertex that no root
gives at a nearby rational, which need not lie on every curve through it. Where a vertex lies
further from the curve's end than rounding (`10⁻¹²` times the size of the point), that distance is
added to `δ_e` of the edge: a segment from the vertex to the next point is within the chord's
bound plus that distance of the arc.

**The budget.** With `E_T ≤ δ / 4`, `E_s ≤ δ / 8` and `δ_e ≤ δ / 4`, `B_F ≤ δ / 4 + 2 (δ / 8 +
δ / 4) = δ`. The mesh states the largest `B_F` and `δ_e` it found (`Mesh.bound?`), which is at
most `δ`, and the requested `δ` when that is 0 (planes and lines), since a scene reads 0 as no
bound.

The message names the mesh and the assumed step before the number. It rounds
the stated bound up to six significant digits. From the binary
significand and exponent, negative powers of two become powers of five over powers of ten.
Integer division with upward rounding gives the printed digits even for a subnormal bound.

**What the bound does not cover.**

* Rounding: everything is computed in binary64, and the bound leaves out rounding, of the order of
  `10⁻¹⁵` times the coordinates (the tests allow `10⁻¹²`). The surfaces' and curves' numbers are
  leancad's exact numbers rounded to binary64. So the bound is a claim about floating-point output,
  and the scene labels it, as everything else in it, approximate.
* The strip assumption above.
* That the triangles cover `P` once, without overlap: ear clipping, flips that make no flat
  triangle, and bisections keep this; the tests check it through the closure, the orientation and
  the volume.
* A part of the solid thinner than the deviation can collapse: a cap of a ball 0.01 high at
  `δ = 0.3` is drawn as its edge's polygon twice, the sphere's triangles flat on top of the
  plane's and facing the other way. Both stay within the bound (0.0188 stated, 0.00995 measured),
  but the two faces share diagonals, so the mesh is not closed there and encloses no volume.
* The bound is against leancad's boundary (`Brep.make`), not against the recipe: a boundary that
  leancad found approximately (its mark `approximate`) is drawn within the bound of that boundary.

## Bounds for parametric patches

`Mesh.Surface` gives each patch its own map and inverse. Here `g,h` are the two parameters,
`U,V,W` the three vectors of a surface, `E(g) = U cos g + V sin g`, and `H = max |h|`.
Triples give the three bounds in the order of the table. Changes of origin, reflection of
a parameter and rotations preserve them.

* Extruding a curve along a fixed direction adds only a linear term in `h`. Differentiate
  the curve twice. For `tube` the curve is `E`, giving `(|U| + |V|, 0, 0)`. For `trough`
  it is `g U + g² V`, giving `(2 |V|, 0, 0)`. For `wall` it is `g² U + (g³ + b g) V`,
  giving `(2 |U| + 6 max |g| |V|, 0, 0)`. The inverse recovers `g` as the second
  coefficient divided by the first plus `b`. It requires `b > 0`.
* For `saddle`, `g U + h V + gh W` has only a mixed second partial, giving
  `(0, |W|, 0)` on `[-1,1]²`. For `horn`, `h (W + E)` gives
  `(H K, K, 0)` for `K = |U| + |V|` on the positive side of the apex.
* For `egg`, `E cos h + W sin h` gives `(A, A, max(A, |W|))` for
  `A = max(|U|, |V|)`. The axes must be perpendicular. The first two derivatives
  use an ellipse or its derivative of length at most `A` and the third uses the
  length of the image of a unit vector by the three axes.

**Surfaces of revolution.** For a profile of radius and height `(r(h), z(h))`, the
triple is bounded by the maxima of `|r|, |r'|, |(r'', z'')|`. Differentiation in
longitude rotates the radial unit vector through a right angle and kills the height.
Let `A` be the largest absolute component of the axis. Divide the axis by
`A` and multiply the height coordinate by `A` in exact arithmetic. Thus the
linear and quadratic height coefficients of a quadric divide by `A` and
`A²`. The turned conic uses the same substitution in its equation. Each
height coefficient of the cubic multiplies by `A`. The rescaled axis length `L`
is between 1 and √3. The following formulas use those units.

The frame must have unit lengths and orthogonal pairs to within `10⁻¹²`.
For floating-point directions, exponents outside −500 to 500 trigger
componentwise division by the largest magnitude before squaring. This
keeps the sum of squares in range even when the reciprocal would overflow.
Squaring the original axis can give a nonzero, inaccurate length. For
example, an axis of length `25 / 10¹⁶³` squares to the smallest positive
binary64 number. Dividing by the square root of that rounded value stretches one equatorial
radius of a spheroid from √3 to 1.948087.

* For `quad`, `r² = p + q t + s t²` at height `L t`. For nonzero `s`, shift
  the origin to `t = -q/(2s)` to get `r² = m + s h²` with `m = p - q²/(4s)`.
  Require `m > 0`. Negative `s` gives an ellipsoid with axes `√m, √m, L √(-m/s)`.
  Positive `s` gives a hyperboloid with maximum radius at an endpoint, `|r'| ≤ √s`
  and `r'' = s m / r³ ≤ s / √m`. For zero `s` and nonzero `q`, use radius as
  parameter on the paraboloid, giving `(H, 1, 2 L / |q|)`. A constant positive
  squared radius gives the cylinder bound.
* For `spun`, take the ellipse or parabola returned by `Surf.profile` in the
  radius and rescaled height plane. Scaling height multiplies acceleration by at
  most `max(1, L)`. For an ellipse, shift the phase so that radius is `c + R cos h`.
  Use `c + R` and `R` for the first two bounds and the longer semi-axis times
  that scale for the third. Keep the positive arc between the two poles if
  `|c| < R`. Use the full ellipse if `c > R`. Check the difference `|c| − R`
  against the exact difference of squares `c² − R²` divided by `|c| + R`.
  Refuse a cap with `c + R < R / 64` to limit cancellation to six bits of
  radial scale, even if the peak alone rounds accurately.
  For a parabola `o + h U + h² V`,
  bound radius and its derivative by summing the absolute radial terms evaluated
  at `H`. Acceleration is twice the scaled length of `V`, or less.
* For `lathe` use the cubic as for `wall`, in physical units in the meridian plane.
  Bound the radial terms and their derivatives by absolute values as for a parabola.
  The profile axes must be independent and `b > 0`. Check positive radius on the
  whole trimmed interval for these cubics and the turned parabolas by testing
  endpoints and interior minima.

The height shifts of quadrics, turned conics and cubics are combined with the
world origin in exact arithmetic. The reduced radius, the conic's relation to
the axis and the cubic's determinant and derivative discriminant are computed
before conversion. A rational enclosure must confirm each nonzero coefficient
to relative error at most `10⁻¹⁵`. Use 160 fractional bits and try 1,200
if a small radical needs more. This check also covers origins, semi-axes,
edge parameters and shared endpoints. A sum of rounded terms can lose
whole units in a difference of radicals. Physical axes used in products
up to fourth powers must have lengths between `10⁻⁷⁰` and `10⁷⁰` to
leave room for sums in the Gram matrix and its discriminant.

For example, the sphere described
by `r² = -9999999999999997 + 200000000 t − t²` around `z = −100000000`
has poles at `±√3`. Rounding its constant first moves the poles to `±2`.

**Offsets.** For an ellipse with perpendicular semi-axes of lengths `A ≥ B > 0`,
the unit normal `N` is the normalization of `v = (cos g / A, sin g / B)`.
Write `k = A/B`. The speed is at most `|v'| / |v| ≤ k`. Differentiating
`N' = (v' - N (N · v')) / |v|` and using `v'' = -v` gives
`|N''| ≤ 3 k²` (two terms from differentiating the projection, one from the
denominator). The inverse bisects the normal condition `(p - E) · E' = 0`
in the quadrant of the point for 54 steps. Stay strictly short of the first
meeting of inward normals at distance `B²/A`. Compare the exact fraction
`s` of a parallel offset using `s A² + B² > 0`. A round also requires a rolling
radius `L` with `L² A² ≤ B⁴`, even if only a short arc of the round is used.

* For an elliptic cylinder's `husk`, `eave` and `bead`, the map is
  `E + D(h) N + Z(h) n` along a fixed unit axis `n`. This gives
  `(A + 3 k² max |D|, k max |D'|, max |(D'', Z'')|)`. The first two surfaces
  use a constant offset and `D = -A h` respectively, both with linear height.
  The round uses `D = ±L (1 - cos h)`, `Z = L sin h` over the half circle
  `|h| ≤ π/2`, so the last bound is `L`. A complete parallel edge (`beside`)
  uses the first bound with its constant offset.
* For a spheroid's `husk`, offset the meridian ellipse of radii `a,b` by `d`,
  using the same normal bounds with the larger radius over the smaller. Turning
  this curve gives `(a + |d|, a + k |d|, max(a,b) + 3 k² |d|)`.
* The elliptic `plate` has a rim `E + d (N cos β + n sin β)` with
  `β = (π/2) sin h` for `|h| ≤ π/2`, and caps `E |sin h| ± d n` out to
  `h = ±π`. At the joins the first derivatives agree, with zero speed in `h`.
  Thus the integral remainder in Lemma 1 can use the piecewise bounds even
  across a join. With `j = π/2`, both derivatives of `β` are bounded by `j`.
  Take `(A + 3 k² d, max(A, j k d), max(A, d (j + j²)))`.

## Parts without a bound

An edge without a bound gets a fallback polyline where possible. A circular or
elliptical arc or a partial parallel of an ellipse uses 96 steps of the relative angle
above, even when the vertices were moved. An unresolved arc is omitted. Other curves
use leancad's drawing points (`Coedge.trail`).

* An improper surface or an unsupported profile gets no triangles. This includes two sheets or
  a double cone in one height chart, a turned hyperbola, a turned conic that is empty, a line
  or tangent to the axis, a cubic with a cusp or crossing, an offset at or past the limit of
  its normals and ellipsoids or offsets without the required axes. The patch must reproduce
  every sampled trim point to within `10⁻¹² (1 + |point|)`. Saddle trims outside
  their square, and profiles outside the intervals above, are refused.
* An edge of a curve that is not sampled (a partial parallel of an ellipse, or a crossing with a
  surface that is neither a ring torus nor of the second degree) uses the fallback, and the faces
  along it get no triangles.
* A traced curve, such as that of two tori, and an edge whose ends leancad placed approximately
  (`Edge.tips`, where vertices were moved to others by their distance) are sampled, and the faces
  along them are cut into triangles, but the scene states no bound. A traced curve has no bound on
  its error at all (leancad says so in its mark), and an edge whose ends were moved does not end at
  the points of its curve's parameters, so neither can carry the bound. The points of a traced curve
  are those of leancad's cubics, moved onto both surfaces (`Followed`). Its steps are halved until
  the middle of each is within an eighth of the requested deviation of its chord, with the same
  limits in the charts and on the turn as for other edges. That is seen at one point of each step
  and proves nothing. On a face with such an edge, a trim may lie `10⁻⁷ (1 + |point|)` from the patch.
* A face of a covered kind whose loops do not fit the method (a loop that turns round more than
  once, a torus face whose loops turn both ways or whose holes leave no circle free, a band without a
  lower or an upper end, a cut that crosses a loop, ears that run out, a flat triangle that no flip
  removes, more than 300,000 triangles, triangles that do not come to face out) gets no triangles,
  with the reason in the message.
* If leancad does not give the faces (`Brep.faces` refuses), or its faces do not match the
  surfaces they name, the drawing uses only fallback polylines and says why.
* A requested deviation that is not a finite number above 0 draws only fallback polylines,
  and the message says so.

A scene with any of these states no bound (deviation 0) and says why in its message.

## Identifiers, labels, tags

* A face's identifier is `2 i` for the side of the surface's own solid and `2 i + 1` for the other
  side, `i` the surface's index in `Brep.surfs` (`faceId`): it lasts while the surface keeps its
  index, and gives the index (`id / 2`) and the side (`id % 2`) back. An edge's identifier is its
  index in `Brep.edges`.
* Every face and edge is labeled approximate. The scene format's `exact` needs the kernel to have
  computed the part exactly and the term that made the solid to be free of what weakens a label
  (`docs/design/cad-command.md`); the conversion receives a solid, not its term, so it cannot say
  that. The scene as a whole is always approximate.
* A face carries the kind of its surface (`Surf.kind`).
* An edge carries the places of the faces that meet in it and its place among the edges between
  those faces, as `Brep.edgeTags` counts it (`edgeNames`, which counts in one pass over the
  edges). That place is steady unless an edge between the same faces is on a traced curve.
  When the scene draws none of its faces, or more than four meet in it, the edge names no face.
* The worker joins the recipe and boundary in `Mesh.namedScene`: each face gets its names in
  `Brep.faceTags`, in order. The worker checks the scene's text rule and the 256-byte limit and
  refuses invalid names; past 32 names of one face it keeps the first 32 and says so in the
  message. A mesh alone has no recipe to supply names.

## The counterexamples, as tests

`LeanTests/CadMesh.lean` turns each into a check:

* **Corners prove nothing**: the corners of a triangle inscribed in a surface lie on it; every
  check samples points inside the triangles.
* **A triangle in a sphere** of radius 1 with circumradius 0.1 deviates 0.00501 at its centre and
  0.00376 at the middles of its sides; the deviation at the centre is `R - √(R² - ρ²)`, and
  Lemma 1's bound covers it.
* **A triangle on three rulings of a cylinder** of radius 1, 120° apart, deviates by about 1 (its
  centre is on the axis); its `Δu` is `4π/3`, and the bound `r Δu² / 8` covers it.
* **A torus** with `R = 3`, `r = 1` at 32 steps round the axis: a bound with `R` alone in place of
  `R + r cos v` gives 0.01445, while a triangle at the outer equator deviates 0.0192 (near the
  middle of its side there, `(R + r)(1 - cos(π/32)) = 0.01926`); the bound with `max |R + r cos v|`
  is 0.01926.
* **A box that holds an arc** is no measure of its chord: its size falls with the length of the
  arc, the distance with its square. The test compares the bound over 16 and over 256 arcs of an
  edge.
* **A hole of radius 1/4 drawn as a 16-gon** is 0.0048 off the face, while the plate's triangles
  lie in the plane: the face's bound includes its edges' chords.

The tests also try a cone near its apex, a sphere cut close to its pole, a thin torus (`r = 1/20`)
and a tiny cylinder (radius 1/100) on a large block; cones, balls and spindles whose tip or pole lies
on a corner, an edge or a face of a block; and turned parts, blunt cones and cylinders of equal and
of different radii joined end to end. Solids of several parts (cut, united, less a
part; a ring torus less a ball at four deviations; a block with a spherical hollow; the thin cap)
are measured both ways against a signed distance built from the parts' exact ones (the least for a
union, the largest for an intersection), whose size is at most the distance to the boundary, so a
reported violation is a true one; the points of the boundary include points near every edge.

For the parametric patches, the tests use sixteen closed solids, including three
types of quadric and both types of husk. On each curved triangle, take the three
permutations of the barycentric weights `(0.2, 0.4, 0.4)`. Evaluate a point on
the trimmed face directly in model coordinates using the elementary test profile.
Where a surface of revolution allows it, use the longitude of the tested point.
The distance to this witness is an upper bound on nearest distance, with the
same floating-point allowance as the other tests. The test uses no iterative
nearest-point approximation. Conversely, on every solid the kernel's interval
sign test separates at least one interior point from the entire curved surface.
The interval extends at least `2⁻³⁰` in each direction around that point. Thus
the zero bound suggested by checking only corners fails on every kind.

## Planted faults

Each of these, planted in the code, fails the unit:

* holes taken as outer loops: the plate, the ball with a hole, the ball cut close to its pole,
  the half torus and the tiny cylinder lose faces, closure or bound;
* the torus bound with `R` alone: the torus counterexample fails;
* a shared edge sampled twice (the second face samples its own copy at another step): the closure
  fails for every solid with edges, and the shared-points checks fail;
* the bound checked at corners only (a triangle's bound taken as 0): the triangles of every curved
  face lie outside their stated bound;
* the whole faces put before the faces with edges: the block with a spherical hollow's faces no
  longer match the boundary's;
* the turn between chords not checked: the arcs of half a thin cylinder turn by 90°;
* flips by bound in place of the Delaunay flips: the ring torus less a ball is refused or not
  closed;
* a requested deviation of 0, below 0, NaN or infinite let through: those cases draw faces;
* the bound of a chord on a crossing with 40 in place of 8: the check of its arcs fails;
* that bound taken as the diagonal of the arc's box alone: the check of its fall fails;
* the way along a tip or a pole taken as the shorter way round: the cones, apples and lemons on a
  block's edge lose faces;
* those stretches joined in the order of their loops: half a horn torus loses its round face;
* flips for the Delaunay condition whatever they do to the bound: the turned parts lose cones;
* a band's cut along another edge: the cone whose tip is above the block's edge loses its side;
* no point on a closed edge where it touches the border of its face: the block with the ball that
  touches a side loses a plane.

Two faults that no test finds: leaving out the flips that remove flat triangles (the Delaunay flips
remove them too, and `refine` refuses a face where one is left), and dropping the factor 2 on the
edge term of a face's bound (the measured deviations are 0.1 to 0.97 of the stated bound, and the
strip step that the factor covers is not proved).

Replacing the three second derivative bounds of every parametric patch by zero
makes the interior distance test fail separately on all sixteen solids.

## Alternatives considered

* **Leancad's drawing points** (`Coedge.trail`): 32 or 96 steps per edge whatever its size, with no
  bound; kept only for the edges that have no bound.
* **A bound from the corners or the middles of the sides**: false, as the counterexamples show.
* **Exact geometric bounds per kind** (a flat triangle in a sphere is within `R - √(R² - ρ²)` of
  it): sharper for spheres and cylinders, but there is none as simple for the cone and the torus,
  and Lemma 1 gives one argument for every kind.
* **Flips that lower the larger bound of the two triangles**, and splits of the side of largest
  bound without the closure along the longest sides: thin triangles bred along cuts and between
  edges that the refinement never cuts, triangles of three corners in a row stay, and ordinary
  torus and sphere faces do not converge (a torus less a ball at `δ = 0.3` reaches the cap of
  300,000 triangles). The Delaunay flips in the measure of the surface, the removal of flat
  triangles and the bisection along the longest sides end the refinement on every face the tests
  try, with fewer triangles: that torus less a ball takes 1,160 triangles at `δ = 0.3`.
* **Flips that lower the number of triangles facing in**: they move a triangle facing in from one
  row of a narrow strip to the next, one row a round.
* **A constrained Delaunay triangulation from the start** (in place of ear clipping and flips):
  the flips reach a Delaunay triangulation of the same polygon in the measure of the surface, with
  less code.

## Cost in the worker

These are single elapsed measurements in milliseconds on an Apple silicon Mac.
The probe loads the worker's native LeanKernel and CadView plugins. It times
`CadView.Cad.View.sceneBytesOf` on the solids from `samples/` with
`IO.monoNanosNow`, including construction of the boundary, the budget check,
tessellation and encoding. The probe decodes the bytes to count the triangles
outside the timed section. The figures exclude loading, elaboration, file I/O
and drawing. A division count of 100 asks for 1% of the longest side of the
recipe box, and 1,000 asks for 0.1%, the viewport setting.

| Solid | Faces | 100 divisions, ms | Triangles | Bytes | 1,000 divisions, ms | Triangles | Bytes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Plate with two holes | 8 | 11.8 | 148 | 11,953 | 81.7 | 4,632 | 187,201 |
| Sponge, one step | 12 | 34.7 | 96 | 11,881 | 34.6 | 96 | 11,881 |
| Sponge in a ball, one step | 13 | 64.8 | 2,058 | 108,891 | 638.0 | 24,318 | 993,195 |
| Sponge in a ball, two steps | 31 | 1,788.8 | 2,912 | 247,755 | 1,845.6 | 13,474 | 680,979 |
| Linked rings | 2 | 113.4 | 4,096 | 147,821 | 700.5 | 65,536 | 2,359,661 |
| Ring with a traced cut | 2 | 230.4 | 0 | 25,212 | 226.9 | 0 | 25,212 |

The two-step part has 1,020 shared edges, each used twice. The plain sponge
has only planes and straight edges. Both resolutions draw the same triangles.
The cut ring has approximate endpoints, and only its polylines are drawn.
The refusal examples in `DegenerateParts.lean` and `RefusedPart.lean` have no
scene to time.
