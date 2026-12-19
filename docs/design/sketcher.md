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
as data. `tests/build/sketch_standalone.sh` builds the package alone with plain Lake, checks its
one pin, and elaborates a file that imports it under plain `lean`.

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
of degrees. Entities refer to each other by their place in the list: a segment names its two end
points, an arc its centre, start and end, a circle its centre. The unknowns are the two
coordinates of each point and the radius of each circle and arc; an arc's start and end lie on its
circle by construction (`Sketch.implied`), so a sketch does not state that.

Choices are strict signs: `left p a b` (`p` left of the directed line from `a` to `b`), `right`,
`ahead p a b` and `behind` (along it), `east p a`, `west`, `north`, `south`. A point that a step
can put in two places needs a choice about it whose other points are already placed; a choice whose
sign is zero at the answer is not satisfied. Where a step has one candidate only (a line touching a
circle), the choices about that point are not needed and a sign of zero is accepted.

A malformed sketch (an entity naming a place that is not a point, a negative distance, a constraint
on the wrong kind of entity) is refused before anything else; so is a sketch with more than 1024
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
is fixed, so a sketch always gets the same plan.

When no step applies, the count of unknowns less equations decides the refusal:
more unknowns than equations is under-determined (the free points and the degrees of freedom are
named, and a sketch with no fixed point is told it can still move); otherwise the points are fixed
by count but not reachable by these steps, which is "not constructible" (the points and the
constraints among them are named). Constraints left over when every unknown is placed are kept in
the plan; the solver judges them.

## The solver

Each step runs in exact numbers (`Sketch.Exact`): the two candidates of a line and a circle or two
circles, ordered so that a choice picks one; no candidate is a refusal ("inconsistent", with the
constraints that met), two candidates with no choice that picks one is "ambiguous", choices that no
candidate satisfies are "inconsistent". An angle whose cosine and sine are not exact in leancad's
numbers (multiples of 3° and their halves are) is "not exact". After the steps, every constraint a
step used is checked on the result (a failure there is a fault of the sketcher, and is refused as
such), degenerate results (a segment, line or arc whose two ends come out at one place) are
refused, every
constraint left over is checked and refused as over-determined ("repeats what the others fix" when
it holds, "conflicts with the others" when it does not), and every choice is checked.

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
3/2 and `√2 + 1`). The budget (`Budget`) caps each coordinate at 32 terms and roots nested 4 deep
by default; past it the solver refuses ("too large"), naming the point, instead of running on. The
budget is a parameter of `Sketch.solve`; the samples need at most a few terms.

## Out to solids

A solved sketch's segments and arcs, chained end to end by exact equality of their end points, form
its profile: one closed loop, or a refusal (an open end, three or more edges at one point, a second
loop). A profile of segments only goes to `Solid.extrude` / `Solid.revolve` as a polygon; one with
arcs goes to `Solid.extrudePath` / `Solid.revolvePath` as lines and arcs. Lines and circles are
construction entities and never edges. Holes and self-intersection are not handled: a profile is
one outer loop, and leancad judges the rest. The stub suite builds each sample's solid and reads
its exact volume from leancad's report (the plate with a rounded corner, extruded by 10:
`7750 + 125/2·π`).

## What a checker will check

Everything the solver does is total and structurally recursive or recursive on fuel (the planner's
rounds, the profile's walk), with no floats, no `partial` and nothing opaque to the kernel, so the
kernel can run it: `SketchSamples.InKernel` has the kernel solve two sample sketches with
`decide +kernel` at every build, which fails if that stops being so.

A later checker takes a sketch `s` and values `v` (a point for each point, a radius for each round
entity) and evaluates in the kernel that every constraint of `s` holds of `v` exactly
(`Sketch.Constraint.holds`) and every choice has a strictly positive sign
(`Sketch.Choice.sign`). The theorem it supports is stated over the real numbers, through a meaning
of `Surd` in `ℝ` that a proof package with Mathlib supplies (the sketch package itself has no
Mathlib):

```
theorem check_sound (s : Sketch) (v : Values) (h : check s v = true) :
    Satisfies s (v.toReal)
```

where `Satisfies` states each constraint and choice as an equation or a sign over `ℝ`. With it, a
solution the checker accepts is a solution of the sketch, whatever the solver did to find it; the
solver itself need not be proved. It says nothing about other solutions: that the choices pick
exactly one is a separate statement, not planned here.

## Alternatives not taken

- A numeric solver (Newton's method on all constraints at once, as most CAD sketchers use): fast
  and general, but its answers are approximate, it can converge to the other branch, and it cannot
  run in the kernel.
- General algebraic solving (resultants, Gröbner bases) for constraint systems that ruler and
  compass cannot reach: exact, but the numbers leave the square-root field and grow without a
  useful bound. Such sketches are refused as "not constructible" instead.
- Solving clusters of points simultaneously (a decomposition planner): reaches more sketches, but
  each cluster needs a simultaneous solve; the greedy planner covers the common cases (the samples,
  fillets, slots, tangent chains) with single-point steps and the one two-point tangent step.
