# Triangles with a stated bound

`CadView.Cad.Mesh.tessellate` (`cadview/CadView/Cad/Mesh.lean` and `cadview/CadView/Cad/Mesh/`)
turns leancad's boundary of a solid (`LeanKernel.Brep`) and a requested deviation `δ` into
triangles for its faces and polylines for its edges, and states a bound on how far they are from
the boundary. `CadView.Cad.Mesh.sceneOf` writes the result as a scene
(`docs/design/cad-scene-format.md`), whose deviation carries the stated bound. The bound is
derived, not proved: one step of its derivation is assumed ("The strip", below), and it is computed
in floating point. The modules import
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

Each chart is oriented so that `∂u × ∂v` points out of the face's solid; for a face whose solid is
on the other side of its surface (a hole's wall), `u` runs the other way.

| Curve of an edge (`LeanKernel.Curve`) | Parameter | `K`, a bound on `|γ''|` over the edge |
| --- | --- | --- |
| `line p v` | `t` | 0 |
| `circle`, `ellipse c u w` | the angle `θ` of `c + cos θ u + sin θ w` | the longer semi-axis (the square root of the larger eigenvalue of the Gram matrix of `u` and `w`) |
| `bow c u w false` (parabola `c + t u + t² w`) | `t` | `2 |w|` |
| `bow c u w true` (hyperbola `c + t u + w / t`, `t > 0`) | `log t` | `t_max |u| + |w| / t_min` |
| `cube c v w b` (`c + t² v + (t³ + b t) w`) | `t` | `2 |v| + 6 max |t| |w|` |

## The method

1. **Edges.** Each edge is sampled once, at `n` equal steps of its parameter, `n` the smallest
   power of two (from 1, or 8 for a closed curve) for which every chord is within `δ / 4` of its
   arc (`K Δt² / 8`), every chord carried into the chart of each face along the edge has a bound
   (`Chart.quad`, below) of at most `δ / 8`, and no two chords in a row turn by more than 45°.
   The two ends of an edge are the points of leancad's vertices (`Brep.vertices`), so edges that
   meet at a vertex share that point, bit for bit. The polyline of the edge and the boundary of
   both faces along it are these points.
   For a hyperbola write `t = exp x`. The second derivative with respect to `x` is
   `exp x u + exp(-x) w`. This spaces points by ratio and keeps both tails comparable.
   A unit cone cut at `x + y = 0.1` takes 32 steps across that edge at a deviation of
   0.1 and 64 at 0.03.
2. **Loops into the plane.** Each loop of a face is carried into the face's chart and unwrapped
   along its points (each step taken within half a turn of the last), which gives how many times
   it turns round the period. A point on a line that maps to one point (a pole, an apex) becomes a
   stretch of that line, from the angle of the point before to that of the point after.
3. **Patches, holes and bands.** A loop that does not turn round the period bounds a region of
   the plane: counter-clockwise it is a patch, clockwise a hole. Loops that turn once bound bands:
   one that runs forward in `u` has the face above it, one that runs back has it below. The loops
   of bands are sorted by `v` and paired, a lowest loop that runs back closed below by the lower
   line that maps to one point, a highest that runs forward closed above by the upper one. On a ring
   torus, whose `v` is periodic too, the window of `v` starts in a gap above a loop that runs
   back; a torus face whose loops turn round the tube rather than the axis is charted with the two
   angles exchanged. A band is opened along a straight cut in the plane from a point of its lower
   end to the nearest point of its upper end that crosses no loop at any shift of the period; the
   cut is sampled within `δ / 8` and its two sides share their points. Each hole belongs to the
   smallest band or patch that holds it at some shift of the period; a face whose holes no patch
   holds, on a sphere or a spindle torus, is the whole surface less its holes, one band from pole
   to pole.
4. **Triangles.** Each region (a band or a patch with its holes) is joined into one polygon by
   bridges from each hole's rightmost point (Eberly's method) and cut into triangles by clipping
   ears; a corner between two on a line is clipped as a flat triangle only when no other ear is
   left, so that the face keeps the point its neighbour shares.
5. **Flips.** Each flat triangle (twice its area in the plane at most `10⁻⁹` times the square of
   its longest side) is removed by flipping its longest side with the triangle beyond it, and the
   segments inside the region are flipped until the triangulation is a Delaunay one in the measure
   of the surface: the plane stretched, around each pair of triangles, by the lengths in space of
   steps in `u` and `v` there (`Chart.scales`; the charts' first fundamental forms are
   diagonal). At a pole or apex, a diagonal that avoids a triangle facing
   into the solid takes precedence over the Delaunay condition. A flip never makes a flat triangle, and a segment on the boundary of a region is
   never flipped. A flat triangle that no flip removes makes the face refused.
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
7. **Whole faces.** A sphere, a torus, an apple or a lemon with no edge is a grid of `n_u` by
   `n_v` cells, two triangles each, with the fewest cells (doubling each way in turn) that keep each
   triangle within `δ / 4`.

A triangle whose corners stand for fewer than three points (two corners on a line that maps to
one point) is flat; it takes part in the refinement and is left out of the drawing. Each vertex
carries the surface's normal at it, out of the solid (along the axis at a pole or an apex).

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

The message rounds the stated bound up to six significant digits. From the binary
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

## Parts without a bound

The fallback is always the weaker one: no triangles, and the edge drawn from leancad's points.

* A face of a kind that the table does not list (a quadric, an elliptic, parabolic or cubic
  cylinder, an oblique cone, an ellipsoid, a saddle, an offset of an ellipse or an elliptic plate,
  a slope round an ellipse, a round along an ellipse, a turned conic or cubic) gets no triangles;
  its edges are drawn; the scene's message names its kind.
* An edge of a curve that is not sampled with a bound (a curve beside an ellipse, an intersection
  curve of two quadrics, a traced curve) or whose ends leancad placed approximately
  (`Edge.tips`, where vertices were moved to others by their distance) is drawn from leancad's own
  points (`Coedge.trail`), and the faces along it get no triangles. A traced curve has no bound on
  its error at all (leancad says so in its mark), and an edge whose ends were moved does not end at
  the points of its curve's parameters, so neither can carry the bound.
* A face of a covered kind whose loops do not fit the method (a loop that turns round more than
  once, a torus face whose loops turn both ways or whose holes lie in no loop, a band without a
  lower or an upper end, a cut that crosses a loop, ears that run out, a flat triangle that no flip
  removes, more than 300,000 triangles, triangles that do not come to face out) gets no triangles,
  with the reason in the message.
* If leancad does not give the faces (`Brep.faces` refuses), or its faces do not match the
  surfaces they name, every edge is drawn from leancad's points, and the message gives the reason.
* A requested deviation that is not a finite number above 0 draws no faces; the edges are drawn
  from leancad's points, and the message says so.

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
* Tags stay empty: `tagOf` is the one place where a lasting name will be read. Source ranges stay
  empty.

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
* **A hole of radius 1/4 drawn as a 16-gon** is 0.0048 off the face, while the plate's triangles
  lie in the plane: the face's bound includes its edges' chords.

The tests also try a cone near its apex, a sphere cut close to its pole, a thin torus (`r = 1/20`)
and a tiny cylinder (radius 1/100) on a large block. Solids of several parts (cut, united, less a
part; a ring torus less a ball at four deviations; a block with a spherical hollow; the thin cap)
are measured both ways against a signed distance built from the parts' exact ones (the least for a
union, the largest for an intersection), whose size is at most the distance to the boundary, so a
reported violation is a true one; the points of the boundary include points near every edge.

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
* a requested deviation of 0, below 0, NaN or infinite let through: those cases draw faces.

Two faults that no test finds: leaving out the flips that remove flat triangles (the Delaunay flips
remove them too, and `refine` refuses a face where one is left), and dropping the factor 2 on the
edge term of a face's bound (the measured deviations are 0.1 to 0.97 of the stated bound, and the
strip step that the factor covers is not proved).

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
