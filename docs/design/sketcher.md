# Exact sketches and approximate previews

A sketch is a set of 2D entities (points, lines, segments, circles, arcs) tied by constraints
(coincident, distance, angle, parallel, perpendicular, tangent, horizontal, vertical, equal, point
on object, fixed) and by discrete choices (which side of a line, which way along it). The sketcher
turns a sketch into a sequence of ruler-and-compass construction steps, runs them in leancad's exact
numbers, and hands a closed profile to leancad's solids. The exact solver gives a result or a refusal.
A separate numeric solver previews motion and can find approximate values when the exact
planner cannot construct a sketch.

An exact solution carries the label "exact, not proved". A file can also prove that the
independent checker accepts particular values. That theorem concerns the checker alone. The
package `sketch-proofs/` proves what acceptance means: the values satisfy the sketch over the real
numbers and, when they are the solver's own proposal, no other drawing does. In both, the choices
that the theorem lists as exceptions may be on their boundary; for the proposal this is the solver's
own list ("What the checker proves over the real numbers" below). A sketch with a free point shows
why the second half needs the proposal: the checker accepts the point at `(0, 0)`, and at `(1, 0)`
as well.
Numeric fits, drag previews and solids made from rounded fits remain approximate.

## The package

`sketch/` is a Lake package of its own, `sketch`, with the libraries `Sketch` (the exact solver),
`SketchSamples` (sample sketches), `SketchNumeric` (floating-point previews) and `SketchView` (the
command `#sketch` and what the CAD worker asks). The app carries all but the samples
(`docs/design/bundled-libraries.md`), so a loose file can say `import SketchView`.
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
refuses any import in `sketch/` outside its own libraries and `LeanKernel` (the `isolated` row of
`scripts/layers.txt`); `SketchView` alone may import Lean (the `isolated-library` row). The pin check (`scripts/toolchain-suites-check.py`, rule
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
- `Sketch.Place`: the exact solution that the places of a sketch name when it has freedom left.
- `Sketch.Status`: which entities and constraints are fixed, free or in conflict.
- `SketchNumeric` supplies the numeric solver and drag interface. It imports `Sketch`.
  The standalone test checks that the exact modules do not import it.
- `Sketch.Profile`: the outlines of a solved sketch with their holes, and its open chains.
- `Sketch.Feature`: a sketch in a plane of space, extruded, revolved, or as what splits bodies.
- `SketchView`: the command `#sketch`, the ranges of a sketch's statements, and the entry points of the
  CAD worker.

## The model

Numbers are `LeanKernel.Surd`: rationals with nested square roots, with exact sign and equality.
A dimension is a `Surd`, so `√2 + 1` is as good a length as `5`; an angle is a rational number
of degrees. A dimension must be in the form for which leancad proves that exact sign and equality
agree with the real numbers (`Surd.Fit` in leancad's proofs, checked by `Sketch.fits`): `√-1` as a
coordinate or a radius is malformed, not a number. Entities refer to each other by their place in the list: a segment names its two end
points, an arc its centre, start and end, a circle its centre. The unknowns are the two
coordinates of each point and the radius of each circle and arc; an arc's start and end lie on its
circle by construction (`Sketch.implied`), so a sketch does not state that.

`across c [s1, s3] 57` is no constraint of its own: it writes, for each of its lines, the distance of
the point `c` from it, half of the number. So two parallel sides are 57 apart with `c` in the middle,
and `across c [s1, s2, s3, s4] 57` is a square about `c` with one number for its size. The choices
`west`, `east`, `south` and `north` say on which side of `c` each line lies. A view shows the
constraints of one such statement as one (`SketchView.View.together`).

Choices are signs: `left p a b` (`p` left of the directed line from `a` to `b`), `right`,
`ahead p a b` and `behind` (along it), `east p a`, `west`, `north`, `south`. A point that a step
can put in two places needs a choice about it whose other points are already placed. A choice
holds when its sign is above zero. A choice about a point that its step finds in one position only
(a line touching a circle, two lines crossing) decides nothing; it holds when its sign is not
below zero, so that a choice written for a point that comes out on the boundary does not refuse the
sketch.

`construction x` marks a segment, an arc or a circle as construction: constraints hold for it like
for any other entity, and it is no edge of a profile. The solver and the checker do not read the
mark. A `line` is never an edge.

A place (`place p x y`) says where a point goes as far as the constraints leave it free. It is no
constraint: `solve`, `plan`, `check` and `malformed` do not read it ("Places" below).

`solve` checks dimension sizes before planning or taking any exact sign.
A malformed sketch (an entity naming a place that is not a point, a negative distance, a number not
in leancad's checked form, a constraint on the wrong kind of entity) is refused; so is a sketch with more than 1024
entities or 4096 constraints or choices.

## The planner

The planner is greedy over loci. A point is placed when two loci through it are known: a line (a
placed point and a known direction), a line at a distance from a known line, for an end of a line
with a known direction the two lines along it at its distance from a placed point, a circle (a placed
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

## Places

`Sketch.solve` gives a value only when the constraints and choices leave one drawing, and this is
proved ("What the checker proves over the real numbers"). A sketch with freedom left has many. So its
places are read by a function of their own, `Sketch.settle`, and `solve` refuses the sketch as
under-determined whatever its places say. A sketch that `solve` solves has the same solution under
`settle`.

`settle` runs the planner's steps in exact numbers. When none applies, the first place in the order
written whose point is not placed yet is used:

- With a known locus the point goes to the nearest point of its first locus, whose constraint is then
  used up. On a line that is the foot of the perpendicular from the place, which needs no root. Two
  lines at a distance from a line give two feet: the nearer one that meets the choices is taken, and
  the first where both are as near. On a circle it is where the ray from the centre through the place
  leaves the circle, `c + √(r²/|p - c|²)·(p - c)`, one root at most. For a place at the centre itself
  every point is as near, and the point east of the centre is taken.
- With no known locus the point goes to its place, both coordinates.
- When two loci of a point come out as one curve, the point goes to its nearest point on that curve.

Then the steps run again. An earlier place has the say over a later one: in a chain of two bars, the
first bar's end follows its place and the second bar's end goes as near its own as the first allows.
A place can also be used too early. If the far end of that chain is placed first and out of reach, no
position is left for the point between. So a place whose use leads to no solution is put off until
after the ones that follow it, with at most 64 uses tried in all (`Sketch.Place.maxTries`).

A place also picks a side. A dimension such as the distance of an edge from the origin leaves two
positions, and `solve` refuses a sketch whose choices do not pick one as ambiguous. `Sketch.sided`
then adds the choices that hold only for the position that lies as the drawing means it, and the
steps run with them. That is the one nearest to `m + (p - n)`, where `p` is the place of the point,
`m` the middle of the placed points that it is found from, and `n` the middle of their places. So a
line keeps its direction when it gets another length, also where the drawing has another size than
the dimensions. Such a sketch has no freedom left: its states are those of the sketch with these
choices, the view calls it solved, and its message says that the places pick the side. Without a
place on that point the refusal stays.

The result is given only when `Sketch.check` accepts the values, within the default budget. They are
exact and one solution of many. When no use of the places is accepted, the sketch is refused as
under-determined. Two cases are common: a circle whose radius nothing gives (a radius has no place),
and a point that the constraints leave one degree of freedom while no locus of it is known, where one
coordinate of the place would be too little for the steps and both are too much. There the numeric
fit is what a view can draw, and it is approximate.

## States

`Sketch.status` says of each entity and each constraint whether it is fixed, free or in conflict. The
places take no part. An entity is fixed when the steps find it, in conflict when a conflicting
constraint names it, and free otherwise. A constraint is in conflict when it does not hold on the
values found, when the directions that the others fix rule it out, or when a step that rests on it
finds no position. This is looked at beside free points as well, where the solver's refusal speaks of
the free ones only. A constraint that no step needed and that holds repeats the others. Where the one
left over is implied by an arc, the written constraints about the same points and circles that the
sketch is solved without are said to repeat instead.

A sketch refused as ambiguous, with no place that picks a side, or as not constructible is not in
conflict. In the second case the points that no step reaches are called free although the constraints
may fix them. The refusal gives the reason. Degrees of freedom are counted (unknowns less equations), as in the refusal.

The steps compare a constraint with the others only where they find all that it is about, so a free
sketch can hold a contradiction that they do not see, such as two lengths of a segment whose end could be on either side. When
the search in floating point also finds no position for such a sketch, `#sketch` and the view name the
constraints that the nearest position breaks and say that this comes from the search.

## The command `#sketch`

`#sketch s` evaluates the sketch `s` while the file is elaborated. The message at `s` says whether the
sketch is solved, how many degrees of freedom are left and at which entities, or that constraints
conflict. "Exact" is said only of values that `Sketch.check` accepts. A constraint in conflict (an error)
and one that repeats the others (a warning) have their message at their own statement. The command
decides nothing about a solid; that is for `#cad`. A term that rests on `sorry` or on an axiom
outside Lean's three is not evaluated. `sketch.timeout` bounds the wait for the solver.

The statements are found in the syntax (`SketchView.Source`): the `sketch do` block of the command, or
the body of the definition of the same file that the command names, parsed again from the text. They
are paired with the parts of the evaluated sketch by order, and the pairing is checked: the kind of
each part, and its name where the statement writes it as text. Around a statement that adds an unknown
number of parts, such as a loop, only the statements before the first and after the last such one are
paired. When something does not agree nothing is paired, the messages stand at the term, and a view
offers no edit.

Each command leaves a record in the environment, as `#cad` does. IDEiL's CAD worker sets
`sketch.evaluate` to false, so the command only records, and evaluates a sketch when a view asks
(`Ideil.Engine.SketchAnswer`), through `SketchView.View`: `sketches` lists the records, `data` gives one
sketch with its states, its numbers, its plane, its outlines, its open chains and the ranges of its
statements as JSON, with the choices that keep the drawing where the constraints leave several
positions (`SketchView.keep`): the view writes them after a dimension typed in it, and never after
text that the user wrote. `defined` gives the same for a definition of type `Sketch` that no command shows,
`state` says in a word whether it is fully defined, free or in conflict, and `drag` gives the
function of a move. The numbers of `data` are the exact solution's when there is one
(`Numeric.drawing`), and else a fit, which the answer marks as not exact. The view fills the places in
an odd number of outlines, and draws construction in dashes. During a drag the worker keeps
the sketch evaluated. It works out one move at a time, and a move after which another one came before
its turn is not worked out.

## Out to solids

The edges of a profile are the segments, the arcs and the whole circles that are not construction.
They are followed end to end, by exact equality of their end points, into chains
(`Solution.chains`). A closed chain is an outline, and a whole circle is one by itself. Three or more
edges at one point are refused. A chain runs in the direction in which the first of its edges in the
source is drawn, whatever the dimensions are.

Before the edges are followed, the coordinates of their ends and centres are counted against the
budget the sketch was solved within (kept in the solution): a profile written with more independent
roots than an exact check may read (7 by default) is refused as too large. Each edge alone is within
that, since the solver checked its two ends; the whole profile can combine more. Every two edges are
then met in exact numbers (a line or a circle against a line or a circle, and whether the meeting
point lies on both edges by signs). A chain where two edges meet other than at the corner they share,
or run along each other, is refused, and so are two chains that meet anywhere, also where they only
touch. A closed chain that passes is a simple closed curve and bounds a region of positive area. The
work grows with the square of the number of edges.

Closed chains that do not meet lie in one another or apart. An outline in an even number of others
bounds a region, and the outlines directly in it are its holes (`Sketch.regions`), so an island in a
hole is a region again, and several separate regions make one solid. Whether a point is in an
outline is decided with a ray along x: each edge is cut into parts that rise or fall all along, and
signs of differences and of products tell whether a part crosses the ray. No root is taken. The test
suite compares this with polygons in floating point.

An open chain bounds nothing. It is refused for a solid, with the places of its two ends, and it is
what a cutting surface is drawn as (below).

### Features

A sketch lies in a plane, given as leancad's frame of a flat face (`LeanKernel.FaceFrame`: an origin
and three exact unit vectors, right-handed). The point `(x, y)` of the sketch is at `o + x i + y j`,
and `k = i × j` is the normal. `.xy`, `.xz` and `.yz` have the first axis to the right and the second
up, so the normal of `.xz` is against y. `.offset f d` moves a plane along its normal, `.turned f n`
turns the drawing by quarter turns, and `s.faceFrame (.face "slab.top")` is the plane of a face.

The sketch itself says where it lies: `sketch (plane := .offset .xz 3) do …`. A plane
(`Sketch.Plane`) is one of the three, a frame, `.face part pick` for a flat face of a solid found by
name, or one of these moved (`.offset p d`) and turned (`.turned p n`). It is found when it is needed,
so a sketch on a face follows the part: its origin is the point of the face's plane that is nearest to
the origin of space, its first axis is level (along x on a face that looks up or down), and the normal
goes out of the solid. Extrude, revolve and the cutting surfaces take the plane of the sketch, unless
`(plane := …)` gives them another one.

In a sketch on a face, `edgeOf "e" (.edge "slab.top" "slab.left")` takes a straight edge of the part:
two fixed points and a construction line, `e.start`, `e.stop` and `e.line`. `circleOf "c" pick` takes a
circle that is seen as one from the front, `c.centre` and `c.round`. Their numbers are those of the
part each time the sketch is evaluated. A pick that finds no edge or several, an edge that is not
straight, and a circle that lies askew are refused with the reason. Where the part is not exact,
the sketch and what is made of it carry the part's mark.

- `s.extrude lo hi` is between two heights over the plane, in either order and on either side.
- `s.revolve axis degrees` turns about `.x` or `.y` of the sketch or about `.line "name"`, a segment or
  a line of the sketch, construction or not. A positive angle is right-handed about the line as drawn,
  from its first point to its second. The profile has to lie on one side of the axis, and may touch it.
  The direction is brought to length one, which needs the square root of the sum of two squares: where
  that is not written within the sketch's budget, the revolution is refused.
- `s.extrudeCutter` and `s.revolveCutter axis` give what `split` takes (`LeanKernel.Cutter`): one open
  chain, which leancad carries on past the bodies, or outlines that are all closed. The inside of an
  open chain is to its left. A point of the sketch beside the axis goes to its distance from the axis
  and its place along it by a turn, never by a reflection, so left stays left on either side.

Each wall has the name of its entity (`slab.AB` in the feature `slab`; a dot in the name is written
`_`), an extrusion has the ends `top` and `bottom`, and a turn of less than 360° has `start`, the face
in the plane of the sketch, and `end`.

The walls of a hole have the word `hole` before their name, `slab.hole.k2`. Where a sketch has
several regions, each outline has a name before that of the face, `slab.b1.top`, and a hole has the
name of the outline that it is in and its own, `slab.b1.hole.k1.k2` (`Sketch.solidOf`). The name is
the name of the outline's first edge, in the order in which the sketch has them
(`Sketch.Chain.tag`), and no number, so a pick stays on its outline when a dimension moves one
outline into another, when the outlines change their order and when one of them is deleted. A pick
is refused when its outline is gone or has become a hole, when a hole has become an outline or lies
in another outline, and when the outline begins with another edge than before: its first edge was
deleted or has another name, or it was drawn from another corner. It is also refused when the sketch
comes to have several regions or has only one left, since one region has no such name. Two outlines
with an edge of one name, and an outline whose first edge has no name, are told apart by nothing: no
edge over them can be picked. One region has no outline in its names, so its `top` stays the top of
the part, whichever outline that part has after a change.

A sketch with freedom left is taken as `settle` gives it, with the places as they are written. The
recipe then has a remark that says so (`LeanKernel.Note.remarks`), which `#cad` shows beside its
values, also for a part made from that solid. A sketch in conflict is refused.

An angle that has no exact cosine and sine is rounded by leancad, and the solid is marked rounded.

### Budgets

For either kind of extrusion the solver counts both heights against the solution budget.
The joint root count must fit one comparison before the solver checks the signs of the heights.

The budget bounds the solver and the profile check, not leancad's operations and measures after
them. A triangle on the base of a strip and the strip's last corner, extruded, shows the difference
(compiled): with a last corner of 8 terms, solving and the profile take 0.01 s, and leancad's solid
and its measure 0.6 s; with a last corner of 16 terms, solving and the profile take 0.05 s,
leancad's solid 0.3 s and its measure (`Brep.measure`, which the report runs) 183 s.

A refusal of the profile starts with “sketch profile”; one of leancad's own operations has its
words. The stub suite builds each sample's solid and reads its exact volume from leancad's report
(the plate with a rounded corner, extruded by 10: `7750 + 125/2·π`).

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

The equation alone says that the checker accepts the values. What this means for points of the real
plane is the subject of the next section.

## What the checker proves over the real numbers

`sketch-proofs/` is a Lake package of its own. It requires the sketch package, leancad's own proofs
and, through them, Mathlib and LeanCert. No other package requires it. Nothing of it is in the app, in the root's
package folder or in the sealed build. A file that uses its theorems belongs to a workspace that
requires it.

### The statements

`SketchProofs/Drawing.lean` says what a drawing is (a real position for each point and a real radius
for each circle and arc) and when it satisfies a sketch (`Sketch.Satisfies`). It uses real numbers
only. It asks four things.

- Every written and implied constraint holds. Lines, segments, circles and arcs are read as whole
  lines and whole circles. The direction in which an arc runs from its start to its stop is not part
  of this meaning: the same drawing satisfies the sketch with either direction. A profile depends on
  the direction, and nothing here speaks of it. An angle is one up to a half turn, so the second
  segment may be drawn either way along its line. Two circles that touch are two circles.
- Every choice holds strictly. A choice in the list of exceptions may have its point on the boundary.
- The two points of each line, segment and arc are at two places.
- Every radius is above zero.

`SketchProofs/Statements.lean` holds the statements, each a proposition to read on its own. All of
them are proved, on Lean's three standard axioms.

| Statement | What it says | Theorem |
|---|---|---|
| `Spec.Fits` | a number that `Sketch.fits` accepts is well formed as leancad's proofs ask, so its exact sign and equality are those of the real number | `Sketch.fits_spec` |
| `Spec.CosSin` | wherever `Sketch.Exact.cosSin` answers, it gives the cosine and the sine of the angle | `Sketch.cosSin_spec` |
| `Spec.CheckSound` | if the checker accepts the values, the drawing they denote satisfies the sketch, angles included, with the choices that the theorem lists as exceptions allowed on their boundary | `Sketch.check_sound` |
| `Spec.SolveUnique` | if the solver solves the sketch, its values satisfy the sketch, and every drawing that satisfies it agrees with them: there is exactly one solution, with the choices that the solver lists as exceptions allowed on their boundary | `Sketch.solve_unique` |
| `Spec.ProposalUnique` | if the checker accepts the solver's own proposal, the proposal satisfies the sketch and is the only drawing that does, with the same exceptions allowed | `Sketch.proposal_unique` |

`SketchProofs/Samples.lean` applies them to the triangle and the plate of
`SketchSamples/InKernel.lean`. For a sketch of one's own, prove by `decide +kernel` that the checker
accepts the proposal, and apply `Sketch.check_sound` and `Sketch.proposal_unique`.

### What the proofs follow

Soundness goes clause by clause through `Sketch.check`: leancad's theorems turn each exact sign and
equality into one of real numbers, which holds for numbers in the checked form.

The solver makes the same exact tests on its own values before it answers. So its values satisfy the
sketch once every number a step finds is known to be in that form (`SketchProofs/Solved.lean`). The
dimensions of the sketch are, and each kind of step keeps the form.

Uniqueness follows the planner. Each step of a plan holds in every drawing that satisfies the sketch:
the two loci of a meeting both pass through the point, so the point is one of the positions that the
step computes, and the choices that picked one position rule out the others. By induction over the
plan every drawing has the solver's points and radii. The proof covers every kind of step and every
locus that the planner uses. It rests on how the planner builds its steps, which is proved and not
assumed (`SketchProofs/Steps.lean`): each step comes from constraints of the sketch and places points
that no earlier step placed.

### What is not proved

- That the solver finds the solution of a sketch that has one. A refusal is not a theorem.
- That a drawing exists when the solver refuses, or that none does.
- Uniqueness for values that the checker accepts but the solver did not propose. `Spec.CheckSound`
  alone says that they satisfy the sketch.
- That the solver's values meet the choices in its list of exceptions strictly. Their points may be
  on the boundary, and the solver lists such choices itself.
- That the checker accepts every solution the solver gives. The solver can be given a larger budget
  than the checker's.
- Rigidity, a bound on the solver's time, and anything about a profile, a solid or a numeric fit.

### Why the statements are worded so

These sketches decided the wording.

- Constraints alone can leave infinitely many drawings, even for a sketch that the solver solves with
  its choices. Fix `A = (0, 0)`, `B = (2, 0)` and `D = (1, 1)`. Let `C` be at the distance `√2` from
  `A` and `B`, and `E` at the distance 1 from `C` and `D`. With `C = (1, 1)` the two circles about `C`
  and `D` are one, and `E` can be anywhere on it. The choice "`C` south of `A`" leaves one drawing.
  So uniqueness is about the constraints together with the choices.
- A line whose two points coincide is parallel to every line and at every distance from every point,
  if the equations are read without a condition. So the points must be at two places.
- A circle about `(0, 0)` through `(3, 4)` meets every squared equation with the radius -5 as with 5.
  So a radius is above zero.
- Two circles with one centre and one radius meet the equation of an inner tangency. So two circles
  that touch are two circles.
- `√-1` written as an exact number is not in the checked form. Mathlib reads the square root of a
  negative number as 0, so its exact and its real equality differ. So the checker's test of the form is
  a hypothesis of every law used.
- A segment drawn the other way meets an angle constraint too. So an angle is one up to a half turn.
- Fix `A = (0, 0)` and `C = (1, 1)`, and let `B` be on the circle about `C` through `A`, with `AB`
  parallel to a given direction. The exact step finds `A` itself as one of the two positions of `B`.
  The condition on the two points of a segment rules it out over the real numbers as well.

### The set-up

The package has a manifest and a package folder of its own (`sketch-proofs/.lake/packages`).
`leancad` and `leancad_proofs` are pinned at the root's revision of leancad, and rule H of
`scripts/toolchain-suites-check.py` compares both with the root's manifest. The two come from one
repository: `leancad_proofs` is the package in its folder `proofs`. The sketch package requires
leancad by git, and leancad's proofs require it by the path `..`. The package requires leancad by name
itself. Lake takes the requirement of the package it builds before those of its dependencies, so one
copy of leancad is used, the one in `sketch-proofs/.lake/packages/leancad`.

Mathlib is neither fetched nor built. `bash scripts/sketch-proofs.sh fill` makes the package folder
from what is on the same machine: a copy of the root's built leancad, a git clone of it for
leancad's proofs, and links to Mathlib and the packages it needs. The links lead to a store beside
the main checkout (`<main checkout>-packages`), which has one folder for each set of revisions.
`fill` makes that folder once, from the built packages of the proofs in the leancad checkout beside
this one, and takes its write permission away. So `lake clean` fails there, and so does Lake after a
move of the pin, started by hand or by an editor; neither changes the store or leancad's own
packages, though `lake clean` can remove this checkout's own builds. After a move of a pin, run
`fill --replace` before anything else in the folder. `scripts/cad-worktree.sh` clones the folder
into a new worktree, and with it the links, so all worktrees read one copy of Mathlib. Without the
store's folder and without such a leancad checkout the package cannot be checked: `fill`, `check`
and `gate` then fail and say what is missing, because a check that is left out can be mistaken for a
proof.

`bash scripts/sketch-proofs.sh gate` is the package's check, a stage of `scripts/qa.sh` and a step of
`scripts/gate.sh`. It runs every time, because the sketch package, leancad's pin and the package itself
can each break a proof. Lake decides what to build again. The check stops when a package differs
from its pin or when Lake would build a module of Mathlib. Otherwise it builds the library,
where a warning in one of the package's own files is an error (leancad's proofs have warnings of
their own), and runs `sketch-proofs/axioms.lean`. This program reads every declaration of the
compiled library and fails when one rests on another axiom than Lean's three standard ones (an
unfinished proof and a proof by compiled code both do), when a file is not part of the library, or
when a statement of `Statements.lean` has no theorem that proves it for all values of its
parameters.

The program also compares the statements, and every definition that their meaning uses, with the
record `sketch-proofs/statements.txt`: names, binders, types and bodies, as Lean prints them from
the compiled library. These are the definitions of `Drawing.lean` and those that it uses from
`sketch/` (which constraints the arcs imply, what a point is) and from leancad (the real number that
an exact number denotes). So a statement that is weakened, takes a new parameter or is left out
fails the gate. After a change that is meant, `bash scripts/sketch-proofs.sh record` writes the
record again, and its diff shows what the change does to the statements. The functions that the
statements are about (`Sketch.check`, `Sketch.solve`, `Sketch.proposal`, `Sketch.fits`,
`Sketch.Exact.cosSin`, `Sketch.revolveCutter` and `Sketch.extrudeCutter`) are in the record by name only: the theorems are proved of what they compute.
Lean's and Mathlib's own definitions are not in it.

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
This is a local rule. The solver can stop at a poor fit. Each equation names the coordinates that it
reads, so its derivatives and its part of the normal equations take time for these alone, and a
rejected step does not compute them again. The elimination visits the entries that the equations tie,
which are known before the first step. A fit is finished when the sum of squared errors is at
most 10⁻²⁶. A move of a live drag is finished at 10⁻²⁰: every error is then below the tolerance, and
the coordinates at a tangency, where two roots meet, are right to about four digits after the point.
A fit also ends when a nearly undamped step takes almost nothing off the errors, as when the
equations contradict each other. The attempt to pin a dragged point ends sooner than another fit.

The residual is the largest absolute scalar error. The tolerance is 10⁻⁸ in model units
for coordinates, lengths and radii, and 10⁻⁸ in signed sine for direction constraints.
A conflict means a constraint has at least one error above tolerance. To estimate rank,
orthogonalize rows in source order and count a row if its remaining length exceeds
10⁻⁷ times the larger of one and its original length. A satisfied constraint whose rows
add no rank is numerically redundant. Freedom is the scalar count less this rank.
Tangencies can have dependent derivatives even at an isolated solution. These diagnostics
describe the local approximation only. `Fit.usable` also checks the geometry and signs.

A move of a live drag (`Numeric.follow`) gives the numbers of `Numeric.preview` without these
diagnostics: the rank takes longer than the fit.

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
checks. They exclude drawing. In the app's CAD worker the
library is interpreted, and a move (`Numeric.follow`) takes longer. On a busy machine the medians were
2 ms for the triangle, 41 ms for the plate, 89 ms for the slot and 83 ms for the chain, whose targets
are all out of reach. In a plain outline of 50 parts a move took 21 ms, and one with a target out of
reach 45 to 70 ms. The tests compare coordinates within 10⁻⁵ because a double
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
