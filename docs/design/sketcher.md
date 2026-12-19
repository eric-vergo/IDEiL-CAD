# The sketcher: 2D sketches solved in exact numbers

A sketch is a set of 2D entities (points, lines, segments, circles, arcs) tied by constraints
(coincident, distance, angle, parallel, perpendicular, tangent, horizontal, vertical, equal, point
on object, fixed) and by discrete choices (which side of a line, which way along it). The sketcher
turns a sketch into a sequence of ruler-and-compass construction steps, runs them in leancad's exact
numbers, and hands a closed profile to leancad's solids. It gives a result or a refusal with its
reason; it never runs a numeric iteration and never returns a value it did not compute exactly.

The values it finds are exact, not proved: each is computed in exact arithmetic and every
constraint and choice is checked on it exactly, but no theorem says so yet. "What a checker will
check" below states the theorem that a later exact checker is meant to carry.

## The package

`sketch/` is a Lake package of its own, `sketch`, with the libraries `Sketch` (the sketcher) and
`SketchSamples` (sample sketches). Its one dependency is leancad, at the revision the root's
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
refuses any import in `sketch/` outside `Sketch`, `SketchSamples` and `LeanKernel` (the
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

A malformed sketch (an entity naming a place that is not a point, a negative distance, a number not
in leancad's checked form, a constraint on the wrong kind of entity) is refused before anything else; so is a sketch with more than 1024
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
numbers (multiples of 3° and their halves are) is "not exact". After the steps, every constraint a
step used is checked on the result, and every constraint left over: each left-over one is reported
as repeating what the others fix when it holds and as conflicting with them when it does not, and
the sketch is refused as over-determined. A step may rest on a left-over constraint: in a chain
`horizontal l`, `parallel l m`, a point of `m` is placed along the direction that `horizontal l`
gives, while `l`'s own points may be placed by other constraints. So a used constraint that breaks
is refused as over-determined, naming the conflicting left-over ones and the broken one; only with
no conflicting left-over constraint is it a fault of the sketcher ("fault" is kept for that).
Degenerate results (a segment, line or arc whose two ends come out at one place) are refused, and
every choice is checked.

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
  (`Sketch.widest`): a root `√R` is one term of the number, and `R` is counted on its own. An
  angle of `a / 2^h` degrees whose cosine would nest roots more than 4 deep is refused before it is
  computed;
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

## What a checker will check

Everything the solver does is total and structurally recursive or recursive on fuel (the planner's
rounds, the profile's walk, the refinement of radicands), with no floats, no `partial` and nothing
opaque to the kernel, so the kernel can run it: `SketchSamples.InKernel` has the kernel solve two
sample sketches with `decide +kernel`. It is built with the package and with the stub suite's test
program (`LeanTests/SketchSolve.lean` imports it), so a change that makes the solver opaque to the
kernel, or changes those answers, fails the test build.

A later checker takes a sketch `s` and values `v` (a point for each point, a radius for each round
entity) and evaluates in the kernel that `s` is well formed, that every constraint of `s` holds of
`v` exactly (`Sketch.Constraint.holds`) and that every choice has a sign above zero
(`Sketch.Choice.sign`), or not below zero where the solver's step found one position (the
solution's `moot` choices: the checker takes that list from the solution, or checks every choice
strictly and accepts that it may refuse such an answer). The theorem it supports is stated over the
real numbers, through a meaning of `Surd` in `ℝ` that a proof package with Mathlib supplies (the
sketch package itself has no Mathlib):

```
theorem check_sound (s : Sketch) (v : Values) (h : check s v = true) :
    Satisfies s (v.toReal)
```

where `Satisfies` states each constraint and choice as an equation or a sign over `ℝ`. With it, a
solution the checker accepts is a solution of the sketch, whatever the solver did to find it; the
solver itself need not be proved. It says nothing about other solutions: that the choices pick
exactly one is a separate statement, not planned here.

The proof of `check_sound` rests on these, which it must state or prove:

- every number involved is in the form `Surd.Fit` of leancad's proofs, under which leancad proves
  that `Surd.sign`, `isZero` and `==` agree with the real numbers (`sign_spec`, `isZero_spec`,
  `beq_spec` in leancad's module `Proofs.Nested`): the dimensions (the sketcher checks the form, by
  `Sketch.fits`), and the values, which the checker must check the same way or take from a proof
  that leancad's operations keep the form;
- the sketch is well formed (`malformed s = none`): references to the right kinds of entity, radii
  above zero;
- an angle constraint is read through `LeanKernel.rooted` (the exact cosine and sine of whole
  multiples of 3° and their halves), and leancad's proofs have no theorem that `rooted` gives the
  cosine and sine; until one is proved, angle constraints are outside the theorem;
- the treatment of moot choices above.

## Alternatives not taken

- A numeric solver as the source of the solution (Newton's method on all constraints at once, as
  most CAD sketchers use): fast and general, but its answers are approximate, it can converge to the
  other branch, and it cannot run in the kernel. A numeric solver is still planned to steer the
  exact steps while dragging (picking the branch near the dragged position); the solution itself
  stays the exact one.
- General algebraic solving (resultants, Gröbner bases) for constraint systems that ruler and
  compass cannot reach: exact, but the numbers leave the square-root field and grow without a
  useful bound. Such sketches are refused as "not constructible" instead.
- Solving clusters of points simultaneously (a decomposition planner): reaches more sketches, but
  each cluster needs a simultaneous solve; the greedy planner covers the common cases (the samples,
  fillets, slots, tangent chains) with single-point steps and the one two-point tangent step.
