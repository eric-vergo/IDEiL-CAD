/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Sketch
import LeanTests.Support.Check

/-!
# The sketcher's exact check of constraints and choices

Run from `LeanTests/StubUnits.lean` (alone: `IDEIL_TEST_UNITS=LeanTests.SketchChecks.run`). The
solver checks every constraint and every choice on the values it finds, exactly
(`Sketch.Constraint.holds`, `Sketch.Choice.sign`). Here every point of a board of known points is
fixed and every circle is given its radius, so any further constraint is extra, and the solver must
say whether it repeats what the board fixes or conflicts with it: for each kind of constraint (both
kinds of distance, of equality, of a point on an object and of touching from outside and inside),
one that holds and one that does not. Each kind of choice is checked with a point on its side, on
its boundary and on the other side.
-/

namespace LeanTests.SketchChecks

open LeanKernel Sketch Sketch.Build
open LeanTests.Support (Check)

/-- The references of the board's entities. -/
structure Board where
  /-- `A = (0, 0)`. -/
  a : Pt
  /-- `B = (4, 0)`. -/
  b : Pt
  /-- `C = (4, 3)`. -/
  c : Pt
  /-- `D = (0, 3)`. -/
  d : Pt
  /-- `E = (1, 1)`. -/
  e : Pt
  /-- `H = (2, 3)`. -/
  h : Pt
  /-- `I = (2, 0)`. -/
  i : Pt
  /-- `P = (0, 0)`, at `A`. -/
  p : Pt
  /-- `Q = (2, -1)`. -/
  q : Pt
  /-- `R = (-1, 0)`. -/
  r : Pt
  /-- The segment `AB`, along the `x` axis. -/
  ab : Straight
  /-- The segment `BC`, vertical. -/
  bc : Straight
  /-- The segment `CD`, horizontal, of the length of `AB`. -/
  cd : Straight
  /-- The segment `AE`, at 45° to `AB`. -/
  ae : Straight
  /-- The circle about `A` of radius 2. -/
  k : Sketch.Round
  /-- The circle about `B` of radius 2. -/
  l : Sketch.Round
  /-- The circle about `C` of radius 3: it touches `AB`, and `k` from outside. -/
  g : Sketch.Round
  /-- The circle about `J = (1, 0)` of radius 1: it touches `k` from inside. -/
  n : Sketch.Round

/-- The board, every point fixed and every circle given its radius, with the constraints and
choices that `more` adds. -/
def board (more : Board → Build Unit) : Sketch := sketch do
  let a ← point "A"
  let b ← point "B"
  let c ← point "C"
  let d ← point "D"
  let e ← point "E"
  let h ← point "H"
  let i ← point "I"
  let j ← point "J"
  let p ← point "P"
  let q ← point "Q"
  let r ← point "R"
  let ab ← segment "AB" a b
  let bc ← segment "BC" b c
  let cd ← segment "CD" c d
  let ae ← segment "AE" a e
  let k ← circle "K" a
  let l ← circle "L" b
  let g ← circle "G" c
  let n ← circle "N" j
  fix a 0 0
  fix b 4 0
  fix c 4 3
  fix d 0 3
  fix e 1 1
  fix h 2 3
  fix i 2 0
  fix j 1 0
  fix p 0 0
  fix q 2 (-1)
  fix r (-1) 0
  radius k 2
  radius l 2
  radius g 3
  radius n 1
  more ⟨a, b, c, d, e, h, i, p, q, r, ab, bc, cd, ae, k, l, g, n⟩

/-- Whether `text` contains `part`. -/
def has (text part : String) : Bool := (text.splitOn part).length > 1

/-- The place of the first constraint that `more` adds to the board. -/
def extraAt : Nat := (board fun _ => pure ()).constraints.length

/-- One check that the constraint `more` adds to the board is extra and found to repeat what the
board fixes (`holds`), or to conflict with it. -/
def judged (check : Check) (what : String) (holds : Bool) (more : Board → Build Unit) :
    IO Unit :=
  let verdict := if holds then "repeats" else "conflicts"
  let name := s!"sketch check: {what} {verdict}"
  match (board more).solve with
  | .error r =>
    check name (r.kind == .overDetermined && r.constraints == [extraAt] && has r.message verdict)
      s!"{repr r.kind}: {r.message}"
  | .ok _ => check name false "solved"

/-- One check that the board with the choice `more` adds solves when the choice's point is on its
side (`sign = 1`), and is refused otherwise. -/
def chosen (check : Check) (what : String) (sign : Int) (more : Board → Build Unit) : IO Unit :=
  let side := if sign > 0 then "holds" else if sign == 0 then "on its boundary fails"
    else "on the other side fails"
  let name := s!"sketch choice: {what} {side}"
  match (board more).solve with
  | .ok _ => check name (sign > 0) "solved"
  | .error r =>
    check name (sign ≤ 0 && r.kind == .inconsistent && has r.message "does not hold")
      s!"{repr r.kind}: {r.message}"

/-- Runs the checks of this module, reporting each through `check`. -/
def run (check : Check) : IO Unit := do
  -- each kind of constraint, holding and not
  judged check "A at (0, 0)" true fun x => fix x.a 0 0
  judged check "A at (1, 0)" false fun x => fix x.a 1 0
  judged check "A coincident with P" true fun x => coincident x.a x.p
  judged check "A coincident with B" false fun x => coincident x.a x.b
  judged check "distance A to C = 5" true fun x => distance x.a x.c 5
  judged check "distance A to C = 6" false fun x => distance x.a x.c 6
  judged check "distance C to the line AB = 3" true fun x => distanceTo x.c x.ab 3
  judged check "distance C to the line AB = 2" false fun x => distanceTo x.c x.ab 2
  judged check "radius of K = 2" true fun x => radius x.k 2
  judged check "radius of K = 3" false fun x => radius x.k 3
  judged check "AE at 45° to AB" true fun x => angle x.ab x.ae 45
  judged check "AE at 30° to AB" false fun x => angle x.ab x.ae 30
  judged check "AB parallel to CD" true fun x => parallel x.ab x.cd
  judged check "AB parallel to BC" false fun x => parallel x.ab x.bc
  judged check "AB perpendicular to BC" true fun x => perpendicular x.ab x.bc
  judged check "AB perpendicular to CD" false fun x => perpendicular x.ab x.cd
  judged check "AB horizontal" true fun x => horizontal x.ab
  judged check "BC horizontal" false fun x => horizontal x.bc
  judged check "BC vertical" true fun x => vertical x.bc
  judged check "AB vertical" false fun x => vertical x.ab
  judged check "AB and CD of one length" true fun x => equalLength x.ab x.cd
  judged check "AB and BC of one length" false fun x => equalLength x.ab x.bc
  judged check "K and L of one radius" true fun x => equalRadius x.k x.l
  judged check "K and G of one radius" false fun x => equalRadius x.k x.g
  judged check "H on the line CD" true fun x => onLine x.h x.cd
  judged check "E on the line CD" false fun x => onLine x.e x.cd
  judged check "I on the circle K" true fun x => onCircle x.i x.k
  judged check "B on the circle K" false fun x => onCircle x.b x.k
  judged check "AB touching G" true fun x => tangent x.ab x.g
  judged check "BC touching G" false fun x => tangent x.bc x.g
  judged check "K touching G from outside" true fun x => touches x.k x.g
  judged check "K touching N from outside" false fun x => touches x.k x.n
  judged check "K touching N from inside" true fun x => touches x.k x.n (inner := true)
  judged check "K touching L from inside" false fun x => touches x.k x.l (inner := true)
  -- each kind of choice: on its side, on its boundary, on the other side
  chosen check "C left of A→B" 1 fun x => left x.c x.a x.b
  chosen check "I left of A→B" 0 fun x => left x.i x.a x.b
  chosen check "Q left of A→B" (-1) fun x => left x.q x.a x.b
  chosen check "Q right of A→B" 1 fun x => right x.q x.a x.b
  chosen check "I right of A→B" 0 fun x => right x.i x.a x.b
  chosen check "C right of A→B" (-1) fun x => right x.c x.a x.b
  chosen check "I ahead of A towards B" 1 fun x => ahead x.i x.a x.b
  chosen check "D ahead of A towards B" 0 fun x => ahead x.d x.a x.b
  chosen check "R ahead of A towards B" (-1) fun x => ahead x.r x.a x.b
  chosen check "R behind A away from B" 1 fun x => behind x.r x.a x.b
  chosen check "D behind A away from B" 0 fun x => behind x.d x.a x.b
  chosen check "I behind A away from B" (-1) fun x => behind x.i x.a x.b
  chosen check "B east of A" 1 fun x => east x.b x.a
  chosen check "D east of A" 0 fun x => east x.d x.a
  chosen check "R east of A" (-1) fun x => east x.r x.a
  chosen check "R west of A" 1 fun x => west x.r x.a
  chosen check "D west of A" 0 fun x => west x.d x.a
  chosen check "B west of A" (-1) fun x => west x.b x.a
  chosen check "C north of A" 1 fun x => north x.c x.a
  chosen check "I north of A" 0 fun x => north x.i x.a
  chosen check "Q north of A" (-1) fun x => north x.q x.a
  chosen check "Q south of A" 1 fun x => south x.q x.a
  chosen check "I south of A" 0 fun x => south x.i x.a
  chosen check "C south of A" (-1) fun x => south x.c x.a

end LeanTests.SketchChecks
