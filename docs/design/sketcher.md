# Exact sketches and approximate previews

A sketch is a set of 2D entities (points, lines, segments, circles, arcs) tied by constraints
(coincident, distance, angle, parallel, perpendicular, tangent, horizontal, vertical, equal, point
on object, fixed) and by discrete choices (which side of a line, which way along it). The sketcher
turns a sketch into a sequence of ruler-and-compass construction steps, runs them in leancad's exact
numbers, and hands a closed profile to leancad's solids. The exact solver gives a result or a refusal.
A separate numeric solver previews motion and can find approximate values when the exact
planner cannot construct a sketch.

An exact solution carries the label "exact, not proved". A file can also prove that the
independent checker accepts particular values. That theorem concerns the checker alone.
Numeric fits, drag previews and solids made from rounded fits remain approximate.

## The package

`sketch/` is a Lake package of its own, `sketch`, with the libraries `Sketch` (the exact solver),
`SketchSamples` (sample sketches) and `SketchNumeric` (floating-point previews).
Its one dependency is leancad, at the revision the root's
manifest pins; it shares the root's package folder (`packagesDir = "../.lake/packages"`), so the
same leancad checkout and build serve both. It imports no IDEiL module: its lakefile requires
nothing else, so such an import cannot resolve. The root package requires it by path, which puts
it in every Lake workspace of the checkout (the proofs and manual packages list it in their
manifests, as Lake requires of an inherited path dependency). Lake reads its configuration in each
of them, so its `lakefile.toml`, manifest and toolchain file are build inputs of the sealed build
(`docs/design/proofs-package.md`, "The build inputs"); the configuration is TOML, which Lake reads
as data. It builds alone inside this checkout only: a copy of the folder elsewhere would put leancad
into its parent folder's `.lake`.

Three checks keep it so. In this checkout's workspace an import of IDEiL from the package would
still build, so the layer check (`scripts/layer-check.sh`, a stage of the gate and of `qa.sh`)
refuses any import in `sketch/` outside `Sketch`, `SketchSamples`, `SketchNumeric` and `LeanKernel` (the
`isolated` row of `scripts/layers.txt`). The pin check (`scripts/toolchain-suites-check.py`, rule
H) compares leancad's revision in `sketch/lake-manifest.json` and in `sketch/lakefile.toml` with the
root's manifest; a leancad bump changes all three. `tests/build/sketch_standalone.sh` checks the
pins first, then builds the package alone with plain Lake and elaborates a file that imports it
under plain `lean`; it runs when a change to the package names it.

The modules:

- `Sketch.Model`: entities, constraints, choices, the sketch, the unknowns, the refusal.
- `Sketch.Build`: a small writing surface, a state monad over the sketch (`sketch do …`), so a
  sketch written as Lean source elaborates to a value of the model.
- `Sketch.Exact`: the construction steps on exact points: two lines, a line and a circle, two
  circles, a line moved sideways, the lines that touch two circles, exact angles.
- `Sketch.Plan`: the planner.
- `Sketch.Solve`: the solver, its checks and its budget.
- `Sketch.Check` checks proposed values without reading a plan.
- `SketchNumeric` supplies the numeric solver and drag interface. It imports `Sketch`.
  The standalone test checks that the exact modules do not import it.
- `Sketch.Profile`: a solved sketch's closed profile, and the solids made from it.

## The model

Numbers are `LeanKernel.Surd`: rationals with nested square roots, with exact sign and equality.
A dimension is a `Surd`, so `√2 + 1` is as good a length as `5`; an angle is a rational number
of degrees. A dimension must be in the form for which leancad proves that exact sign and equality
agree with the real numbers (`Surd.Fit` in leancad's proofs, checked by `Sketch.fits`): `√-1` as a
coordinate or a radius is malformed, not a number. Entities refer to each other by their place in the list: a segment names its two end
points, an arc its centre, start and end, a circle its centre. The unknowns are the two
coordinates of each point and the radius of each circle and arc; an arc's start and end lie on its
circle by construction (`Sketch.implied`), so a sketch does not state that.

Choices are signs: `left p a b` (`p` left of the directed line from `a` to `b`), `right`,
`ahead p a b` and `behind` (along it), `east p a`, `west`, `north`, `south`. A point that a step
can put in two places needs a choice about it whose other points are already placed. A choice
holds when its sign is above zero. A choice about a point that its step finds in one position only
(a line touching a circle, two lines crossing) decides nothing; it holds when its sign is not
below zero, so that a choice written for a point that comes out on the boundary does not refuse the
sketch.

`solve` checks dimension sizes before planning or taking any exact sign.
A malformed sketch (an entity naming a place that is not a point, a negative distance, a number not
in leancad's checked form, a constraint on the wrong kind of entity) is refused; so is a sketch with more than 1024
entities or 4096 constraints or choices.

## The planner

The planner is greedy over loci. A point is placed when two loci through it are known: a line (a
placed point and a known direction), a line at a distance from a known line, a circle (a placed
centre and a known radius or distance), or a Thales circle (two placed points seen at a right
angle). Directions are found by a fixpoint over horizontal, vertical, parallel, perpendicular and
angle constraints, keyed symbolically (`DirKey`: a base and an angle in degrees), so two loci
known to be parallel are never paired. At each round it takes, in order: a radius it can size; a
point fixed or coincident with a placed one; the cheapest pair of loci for one point; and last, two
points at once on a line that touches two known circles (the straight side of a slot). The order
is fixed, so a sketch always gets the same plan. A meeting also keeps the point's next pairs of loci
(at most six): two loci the planner cannot tell apart before any number is found, such as two
construction lines that come out as one line, are one curve, and then the solver takes the next
pair, so that the constraint left over is reported as repeating the other.

When no step applies, the planner first looks at the direction constraints left (horizontal,
vertical, parallel, perpendicular, angle) as edges between straight entities and the `x` axis: one
that joins two entities whose directions the others already relate is decided by the angles alone
(`Sketch.Plan.dirDecided`). If it conflicts, the sketch is over-determined; if it repeats, it is not
counted as an equation (a triangle given by its three angles is free in scale, not fixed by count).
Then the count of unknowns less equations decides the refusal: more unknowns than equations is
under-determined (the free points and the degrees of freedom are named, and a sketch with no fixed
point is told it can still move); otherwise the points are fixed by count but not reachable by
these steps, which is "not constructible" (the points and the constraints among them are named).
Constraints left over when every unknown is placed are kept in the plan; the solver judges them.

## The solver

Each step runs in exact numbers (`Sketch.Exact`): the two candidates of a line and a circle or two
circles, ordered so that a choice picks one; no candidate is a refusal ("inconsistent", with the
constraints that met), two candidates with no choice that picks one is "ambiguous", choices that no
candidate satisfies are "inconsistent". An angle whose cosine and sine are not exact in leancad's
numbers (whole multiples of 3° halved any number of times are) is "not exact". After the steps, every constraint a
step used is checked on the result, and every constraint left over: each left-over one is reported
as repeating what the others fix when it holds and as conflicting with them when it does not, and
the sketch is refused as over-determined. A step may rest on a left-over constraint: in a chain
`horizontal l`, `parallel l m`, a point of `m` is placed along the direction that `horizontal l`
gives, while `l`'s own points may be placed by other constraints. So a used constraint that breaks
is refused as over-determined, naming the conflicting left-over ones and the broken one; only with
no conflicting left-over constraint is it a fault of the sketcher ("fault" is kept for that).
The solver refuses a segment, line or arc whose ends coincide. A tangency between the
same supporting circle twice is inconsistent, even when the squared distance equation holds.
As an extra constraint, this contact conflicts with the solution. The solver checks every choice.

### Growth of exact numbers

A step that meets two curves takes a square root, and a coordinate that depends on `k` such roots
can have up to `2^k` terms. Measured on a strip of triangles where each corner is 1 from the
corner two back and `1 + 1/(i + 2)` from the last (each step brings a new root), compiled:

| corners placed | terms in the last coordinate | time to solve |
|---:|---:|---:|
| 4 | 8 | 2 ms |
| 5 | 16 | 10 ms |
| 6 | 32 | 61 ms |
| 7 | 64 | 0.6 s |
| 8 | 128 | 7.8 s |

The same strip with all sides equal to 1 never grows past one term: leancad simplifies where the
roots cancel. A triangle whose sides are themselves surds nests roots (`√(15 + 16√2)` for sides 1,
3/2 and `√2 + 1`).

The size of a result is not the whole cost. Two strips with independent roots, each corner at most
8 terms, meet in one point that needs 144 terms; that one step takes 33 s compiled. The time goes to
the step's arithmetic on numbers that combine the roots of both strips, and above all to leancad's
search for a square root written with the roots already in the number (`Surd.root?`), which grows
steeply with the terms: about 0.1 s for 8 terms, 2 s for 12 and 30 to 40 s for 15 or 16 terms
that do not denest (compiled). So the budget (`Budget`) caps four things, by default:

- every dimension of the sketch, and every coordinate and radius found, at 32 terms and roots
  nested 4 deep. Terms are counted in the number and in each number under one of its roots
  (`Sketch.widest`). A root `√R` is one term of the number, and `R` is counted on its own.
  The input check subtracts each coefficient's terms from a running allowance and stops
  at depth 4 or 7 root expressions along any path, including coefficient paths. In a
  checked form, the radicands decrease strictly along each path. The limit of 7 follows
  from the comparison budget. These checks prevent expansion of a large shared expression
  even when its coefficients are zero. The refusal names the constraint index and the
  limits without printing the expression. Each input dimension must also have at most
  7 independent roots before the planner checks signs, including signs under other roots.
  The planner can detect direction conflicts using rational angles alone. Before constructing
  any exact trigonometric value the solver checks the reduced angle for a numerator divisible
  by three and a power-of-two denominator. A supported angle `a / 2^h` with `h > 4`
  exceeds the default depth budget.
- the numbers each step reads, before it computes anything, at 6 independent square roots
  (`Sketch.rootCount`: the rank of their flat radicands' square classes, and their distinct nested
  roots): the loci of a meeting, the lengths of a touching or of a radius found, and the points of
  the choices that pick the step's position. Numbers with `k` of them lie in a field of dimension
  at most `2^k`, which bounds every number the step computes;
- the numbers each exact check after the steps reads, before it is computed, at one root more (7):
  each constraint, each choice, and the two ends of each segment, line and arc (whose check is that
  they are at two places). A step adds about one root to what it places, so a constraint that a
  step used reads about one root more than the step started from. A constraint left over, a choice
  or an edge can combine the points of independent chains; past the budget it is refused as too
  large to check, instead of being judged;
- the search for a denested root, which runs only for numbers of at most 8 terms
  (`Sketch.Exact.denestTerms`); a larger number's root is kept as a new root.

Past the budget the solver refuses ("too large"), naming the point, the dimension or the check. The
budget is a parameter of `Sketch.solve`; the samples need at most a few terms. It bounds sizes,
not time: there is no proof that a computation within it is fast, and the search for slow cases was
not exhaustive. Measured compiled with the default budget:

| sketch | result | time |
|---|---|---:|
| a triangle whose sides are 32-term numbers over 5 roots | solved | 0.84 to 0.95 s |
| a strip of 6 triangles (last corner 32 terms) | solved | 0.08 s |
| a strip of 7 triangles | refused at its last corner, 64 terms | 0.2 s |
| two strips of 3 corners and a point placed from both | refused at that point, 40 terms | 0.2 s |
| two strips of 4 corners and a point placed from both | refused before that step, 8 roots | 2 ms |
| a circle about the last corner of one strip of 6 through the last corner of another | refused before its radius is found, 12 roots | 0.1 s |
| an extra distance between those two corners | refused before it is checked, 12 roots | 0.1 s |

Most of the time in the last two goes to solving the strips themselves. The root count is a
cautious measure, so the budget also refuses some sketches that would solve quickly: the circle of
the table about strips of 3 corners is refused, since checking that the other corner is on it reads
8 roots.

## Out to solids

A solved sketch's segments and arcs, chained end to end by exact equality of their end points, form
its profile: one closed loop, or a refusal (an open end, three or more edges at one point, a second
loop). Before the edges are followed, the coordinates of their ends and centres are counted against
the budget the sketch was solved within (kept in the solution): a profile written with more
independent roots than an exact check may read (7 by default) is refused as too large. Each edge
alone is within that, since the solver checked its two ends; the whole loop can combine more. Every
two edges of the loop are then met in exact numbers (a line or a circle against a line or a circle,
and whether the meeting point lies on both edges by signs): a loop where two edges meet other than
at the corner they share, or run along each other, is refused. A loop that passes is a simple
closed curve and bounds a region of positive area; a loop of zero area (two segments between the
same two points) or a bow tie is refused. The work grows with the square of the number of edges. A
profile of segments only goes to `Solid.extrude` / `Solid.revolve` as a polygon; one with arcs goes
to `Solid.extrudePath` / `Solid.revolvePath` as lines and arcs. Lines and circles are construction
entities and never edges. Holes are not handled: a profile is one outer loop.

For either kind of extrusion the solver counts both heights against the solution budget.
The joint root count must fit one comparison before the solver checks the signs of the heights.

The budget bounds the solver and the profile check, not leancad's operations and measures after
them. A triangle on the base of a strip and the strip's last corner, extruded, shows the difference
(compiled): with a last corner of 8 terms, solving and the profile take 0.01 s, and leancad's solid
and its measure 0.6 s; with a last corner of 16 terms, solving and the profile take 0.05 s,
leancad's solid 0.3 s and its measure (`Brep.measure`, which the report runs) 183 s.

leancad reads a revolved profile as points `(ρ, z)` with `ρ ≥ 0` and does not check it; a profile
that reaches `x < 0` gives a wrong volume there (three quarters of a disc revolved gave the volume of
a quarter disc's revolution). So `Solution.revolve` refuses a corner with `x < 0` and an arc that
passes its circle's leftmost point while that point has `x < 0`; an edge on the axis is allowed. An
extrusion from `lo` to `hi` needs `lo < hi`. The stub suite builds each sample's solid and reads
its exact volume from leancad's report (the plate with a rounded corner, extruded by 10:
`7750 + 125/2·π`).

## Independent checks in Lean

`Sketch.check s v moot` has no solver state. The caller supplies the values and lists the
choice indices for which equality is permitted. The checker does not certify why the caller
selected those exceptions. `Sketch.rejection` returns a diagnostic or `none`. Both the
solver and the checker index exceptions once, ignoring duplicates and unrelated indices.
`Sketch.Choice.mask_spec` proves the membership rule at every valid choice index.

1. Apply the default limits to the sketch and dimensions. Require two arrays indexed by
   entity, with entries exactly for each point and each radius in the corresponding array.
   Count each coordinate and radius and the combined inputs of each comparison before
   taking the signs of supplied numbers.
2. Require a well-formed sketch and the checked form of each supplied number. Require
   positive radii and distinct endpoints on lines, segments and arcs.
3. Require each written and implied constraint, including both ends of every arc on its
   supporting circle. Lines and circles extend beyond the segment or arc for incidence and
   tangency. Two tangent circles must be distinct. An angle needs exact cosine and sine.
4. Require a strictly positive sign for each choice. A listed choice can also have sign zero.

A file can name the exact proposal and prove the checker equation, as in
`sketch/SketchSamples/InKernel.lean`.

```lean
def triangleValues : Sketch.Values := triangle.proposal.1
theorem triangle_accepted : triangle.check triangleValues triangle.proposal.2 = true := by
  decide +kernel
```

The solver and checker both reduce in Lean's kernel. The proposal contains the values
and the solver's list of exceptions. The definitions stay open to inspection, with no
command that saves a computed answer as a literal. On solver refusal the proposal gives
empty arrays, which fail the completeness test for a nonempty sketch. No numeric result
enters these definitions.

The kernel checked the equations including proposal calculation in 135 ms for the triangle,
599 ms for the plate, 497 ms for the slot and 1506 ms for the tangent chain. A check with
supplied rational values at the three list caps took 5002 ms. This sketch had 1024 points,
4096 repetitions of a fixed position and 4096 repetitions of one east choice. These are
single runs of `#time example` with `decide +kernel`. The list caps do not bound the
arithmetic cost.

A theorem relating acceptance to the real constraints remains separate. Such a theorem
must interpret the given exceptions over the reals and use the checked form
(`Surd.Fit`) for the sign and equality laws. For angles, `LeanKernel.Spec.rooted_holds`
proves the value wherever `rooted` answers. Neither uniqueness nor rigidity follows from
the checker equation.

## Numeric fits and dragging

`Sketch.Numeric.solve` takes a sketch and an array of floats. In entity order, give two
coordinates per point, one radius per circle or arc and no values for straight entities.
`Numeric.start` returns this array or a conversion error for an exact solution. Dense iteration
accepts up to 128 scalar unknowns and 384 scalar equations, including implied ones. Exact
coordinates, distances and radii have the default size limits. A numeric angle can be
any rational number of degrees. All numeric inputs and final errors must be finite.

Converting each term of a sum separately can lose a whole unit through cancellation.
For each coordinate, length and radius, the solver encloses the sum with rational endpoints
and tries the midpoint at 128, 512 and 2048 bits of fractional precision. It takes the first
finite binary64 value within 10⁻¹⁰ of both endpoints, or refuses. The comparison reads the
represented value in integer multiples of 2⁻¹⁰⁷⁴. The same conversion applies to starts.

Lengths use a scaled norm. When lengths or projected displacements exceed 2¹⁷ model units,
the residual uses integer multiples of 2⁻¹⁰⁷⁴ before subtracting long lengths. An integer
square root rounds down by less than one such unit. For a projection the solver divides the
squared cross product by the squared direction length before taking the square root.
This preserves small residuals when a single floating-point operation can lose them.
A nonfinite direction fails the geometry test.

The solver minimizes the sum of squared errors. At each of at most 48 trials it computes
the Jacobian (the matrix of partial derivatives) by central differences. The step
minimizes the linearized squared error plus a positive multiple of squared motion.
A successful step reduces the multiplier. A rejected step increases it. The penalty
treats all coordinates equally, so a coordinate absent from all equations stays put.
This is a local rule. The solver can stop at a poor fit.

The residual is the largest absolute scalar error. The tolerance is 10⁻⁸ in model units
for coordinates, lengths and radii, and 10⁻⁸ in signed sine for direction constraints.
A conflict means a constraint has at least one error above tolerance. To estimate rank,
orthogonalize rows in source order and count a row if its remaining length exceeds
10⁻⁷ times the larger of one and its original length. A satisfied constraint whose rows
add no rank is numerically redundant. Freedom is the scalar count less this rank.
Tangencies can have dependent derivatives even at an isolated solution. These diagnostics
describe the local approximation only. `Fit.usable` also checks the geometry and signs.

For a dimension edit, call `Numeric.preview` with the edited sketch and the last vector.
For a point drag, also pass its index and the target. The preview first tries to pin the
point. When that fit misses the tolerance, it projects from the target with the original
equations. A negative sign at the target or result holds the last position and reports the
opposite choice by index. A signed distance within tolerance of zero or a vanishing
reference direction leaves the choice undecided and also holds the position. For either
side of a line and for either direction along it, the solver computes the signed cross or
dot product on the represented coordinates in integer units. It compares the square of the
result to the squared tolerance times the squared direction length. A large exactly collinear
cursor position stays on the boundary. No choice is rewritten. `Numeric.release` solves the source sketch again and checks the result
independently. A free sketch can move numerically and still be refused on release.

Compiled preview times across 15 cursor targets per sample, in milliseconds on an M2 Ultra,
were 0.49 median and 0.61 maximum for the triangle, 3.51 and 4.36 for the plate, 6.81 and
7.00 for the slot and 11.0 and 12.3 for the chain. These times include geometry and rank
checks. They exclude drawing. The tests compare coordinates within 10⁻⁵ because a double
root can have a small residual even when its coordinate error is larger.

For a polygon outside the planner's construction steps, `Numeric.extrude` rounds a usable
fit to thousandths and checks the nearby loop before extrusion. It refuses round entities
and coordinates whose rounded integers could lose precision. The term retains its
floating-point computation, which makes `#cad` label all values approximate. Copying
rounded coordinates into Lean source would lose that evidence. The numeric library
does not emit source. The sketcher is a separate package, so the numeric diagnostic
fixture runs under the matching private `lean` with the extra library on the search path,
once Lake calls that library up to date.

## Alternatives not taken

- Numeric iteration alone cannot certify the exact solution, and can converge to another
  branch. The independent exact path gives the source sketch its result on release.
- General algebraic solving (resultants, Gröbner bases) for constraint systems that ruler and
  compass cannot reach: exact, but the numbers leave the square-root field and grow without a
  useful bound. Such sketches are refused as "not constructible" instead.
- Solving clusters of points simultaneously (a decomposition planner): reaches more sketches, but
  each cluster needs a simultaneous solve; the greedy planner covers the common cases (the samples,
  fillets, slots, tangent chains) with single-point steps and the one two-point tangent step.
