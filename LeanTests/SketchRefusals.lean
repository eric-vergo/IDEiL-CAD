/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Sketch
import SketchSamples.Triangle
import LeanTests.Support.Check

/-!
# The sketcher's refusals

Run from `LeanTests/StubUnits.lean` (alone: `IDEIL_TEST_UNITS=LeanTests.SketchRefusals.run`).
Each kind of refusal of the planner and the solver, on a sketch made for it, with the reason it
gives: a malformed sketch; an under-determined one, with its free points and the degrees of
freedom left, also one with no fixed point, one whose repeated angle is not counted, and a point
whose two loci are one line; an over-determined one, whose extra constraint repeats what the
others fix or conflicts with it, also where a step rested on the conflicting constraint, where two
loci of a point are one line, and where angles conflict before any number is found; one these steps
cannot construct; dimensions that do not fit; a result with a segment of no length; numbers outside
the checked form of leancad's exact numbers; dimensions, angles, constructions (a meeting, a radius
found, with the choices that pick a position) and checks (a constraint left over, the ends of a
segment) past the budget, refused before they are computed, and a check within it still judged;
choices that no position satisfies, or that do not pick one; an angle with no exact value; a
profile that is not one simple closed loop, or that a revolution cannot take.
-/

namespace LeanTests.SketchRefusals

open LeanKernel Sketch Sketch.Build
open LeanTests.Support (Check)

/-- Whether `text` contains `part`. -/
def has (text part : String) : Bool := (text.splitOn part).length > 1

/-- One check that `s` is refused with the kind `kind`, and that `ok` holds of the refusal. -/
def refused (check : Check) (what : String) (s : Sketch) (kind : Sketch.Refusal.Kind)
    (ok : Sketch.Refusal → Bool := fun _ => true) : IO Unit :=
  match s.solve with
  | .error r =>
    check s!"sketch: {what} is refused" (r.kind == kind && ok r) s!"{repr r.kind}: {r.message}"
  | .ok _ => check s!"sketch: {what} is refused" false "solved"

/-- A triangle on `A = (0, 0)`, `B` east of it on the `x` axis, with the constraints and choices
that `more` adds; `fixA` fixes `A`. -/
def triangleWith (more : Pt → Pt → Pt → Build Unit) (fixA : Bool := true) : Sketch := sketch do
  let a ← point "A"
  let b ← point "B"
  let c ← point "C"
  let base ← segment "AB" a b
  let _ ← segment "BC" b c
  let _ ← segment "CA" c a
  if fixA then fix a 0 0
  horizontal base
  distance a b 5
  east b a
  more a b c

/-- A rectangle 40 by 20 from `A = (0, 0)`, with the constraints that `more` adds about its
corners `A`, `B`, `C`, `D` and its sides. -/
def rectangleWith (more : Pt → Pt → Pt → Pt → Straight → Build Unit) : Sketch := sketch do
  let a ← point "A"
  let b ← point "B"
  let c ← point "C"
  let d ← point "D"
  let ab ← segment "AB" a b
  let bc ← segment "BC" b c
  let cd ← segment "CD" c d
  let da ← segment "DA" d a
  fix a 0 0
  horizontal ab
  vertical bc
  horizontal cd
  vertical da
  distance a b 40
  distance b c 20
  east b a
  north c b
  more a b c d cd

/-- A triangle on `A = (0, 0)` with `AB` horizontal, given by its angles only: `CA` at 120° and
`BC` at 60° to `AB`, and `BC` at `third` degrees to `CA` (which the first two fix as 120°). No
length is given, so the triangle is free in scale. -/
def anglesOnly (third : Rat) : Sketch := sketch do
  let a ← point "A"
  let b ← point "B"
  let c ← point "C"
  let ab ← segment "AB" a b
  let bc ← segment "BC" b c
  let ca ← segment "CA" c a
  fix a 0 0
  horizontal ab
  angle ab ca 120
  angle ab bc 60
  angle ca bc third
  east b a
  north c a

/-- Two strips of `n` triangles each from a common base, with independent roots in their sides, and
a last point `Z` placed from the last corner of each: its step would combine the roots of both. -/
def twoStrips (n : Nat) : Sketch := sketch do
  let p ← point "p"
  let q ← point "q"
  let base ← segment "base" p q
  fix p 0 0
  horizontal base
  distance p q 1
  east q p
  let mut (a, b, a', b') := (p, q, q, p)
  for i in [0:n] do
    let c ← point s!"strip corner {i}"
    distance a c 1
    distance b c (1 + Surd.ofRat (1 / (i + 2 : Nat)))
    left c a b
    a := b
    b := c
    let c' ← point s!"other strip corner {i}"
    distance a' c' 1
    distance b' c' (1 + Surd.ofRat (1 / (i + 7 : Nat)))
    left c' a' b'
    a' := b'
    b' := c'
  let z ← point "Z"
  distance b z 2
  distance b' z 3
  left z b b'

/-- Two strips of `n` triangles each from a common base, as in `twoStrips`, with the constraints
and choices that `more` adds about the last corner of each strip. -/
def twoStripsThen (n : Nat) (more : Pt → Pt → Build Unit) : Sketch := sketch do
  let p ← point "p"
  let q ← point "q"
  let base ← segment "base" p q
  fix p 0 0
  horizontal base
  distance p q 1
  east q p
  let mut (a, b, a', b') := (p, q, q, p)
  for i in [0:n] do
    let c ← point s!"strip corner {i}"
    distance a c 1
    distance b c (1 + Surd.ofRat (1 / (i + 2 : Nat)))
    left c a b
    a := b
    b := c
    let c' ← point s!"other strip corner {i}"
    distance a' c' 1
    distance b' c' (1 + Surd.ofRat (1 / (i + 7 : Nat)))
    left c' a' b'
    a' := b'
    b' := c'
  more b b'

/-- A number of 64 terms over six independent roots: `(1 + √2)(1 + √3)(1 + √5)(1 + √7)(1 + √11)
(1 + √13)`. -/
def wide : Surd := [2, 3, 5, 7, 11, 13].foldl (fun x p => x * (1 + root p)) 1

/-- The point `X` on two construction lines that are one line, `y = 1`, and nothing else. -/
def onlyLines : Sketch := sketch do
  let p ← point "P"
  let q ← point "Q"
  let r ← point "R"
  let t ← point "T"
  let x ← point "X"
  let l1 ← line "first line" p q
  let l2 ← line "second line" r t
  fix p 0 1
  fix q 1 1
  fix r 2 1
  fix t 3 1
  onLine x l1
  onLine x l2

/-- Runs the checks of this module, reporting each through `check`. -/
def run (check : Check) : IO Unit := do
  -- malformed
  refused check "a segment to an entity that is not a point"
    { entities := [.point "A", .segment "AB" 0 5], constraints := [] } .malformed
    (has ·.message "not both points")
  refused check "a negative distance" (triangleWith fun a _ c => distance a c (-1)) .malformed
    (has ·.message "negative distance")
  -- under-determined
  refused check "a triangle with a side missing" (triangleWith fun a _ c => do
      distance a c 4; north c a) .underDetermined
    fun r => r.unknowns == [.point 2] && r.freedom == 1 && has r.message "free: C" &&
      has r.message "1 degree of freedom left"
  refused check "a triangle with no fixed point"
    (triangleWith (fixA := false) fun a b c => do
      distance a c 4; distance b c 3; north c a) .underDetermined
    fun r => r.freedom == 2 && has r.message "can still move"
  -- over-determined
  refused check "a rectangle with its fourth side given again, the same"
    (rectangleWith fun _ _ c d _ => distance c d 40) .overDetermined
    fun r => r.constraints == [7] && has r.message "distance C to D = 40 repeats"
  refused check "a rectangle with its fourth side given again, otherwise"
    (rectangleWith fun _ _ c d _ => distance c d 41) .overDetermined
    fun r => r.constraints == [7] && has r.message "distance C to D = 41 conflicts"
  -- a step placed D on the direction that the conflicting `horizontal l` gives through
  -- `parallel l m`: the broken constraint the step used is reported with the conflict
  refused check "a sketch whose conflicting constraint gave a step its direction"
    (sketch do
      let c ← point "C"
      let e ← point "E"
      let d ← point "D"
      let b ← point "B"
      let a ← point "A"
      let n ← line "n" e a
      let l ← segment "l" a b
      let m ← segment "m" c d
      fix c 0 5
      fix e 10 0
      horizontal l
      parallel l m
      distance c d 4
      distance c b 10
      distance e b 5
      horizontal n
      distance a b 13
      east d c
      north b e
      east a e) .overDetermined
    fun r => has r.message "l horizontal conflicts" && has r.message "break l parallel to m"
  refused check "a point on two lines that are one line, and at a distance"
    (sketch do
      let a ← point "A"
      let p ← point "P"
      let q ← point "Q"
      let r ← point "R"
      let t ← point "T"
      let x ← point "X"
      let l1 ← line "first line" p q
      let l2 ← line "second line" r t
      fix a 0 0
      fix p 0 1
      fix q 1 1
      fix r 2 1
      fix t 3 1
      onLine x l1
      onLine x l2
      distance a x 2
      east x a) .overDetermined
    (has ·.message "X on second line repeats")
  refused check "a point on two lines that are one line, and nothing else" onlyLines
    .underDetermined fun r => r.unknowns == [.point 4] && r.freedom == 1 &&
      has r.message "the loci of X are one curve"
  refused check "a triangle given by its three angles and no length" (anglesOnly 120)
    .underDetermined fun r => r.freedom == 1 && has r.message "angle CA to BC = 120° repeats"
  refused check "a triangle whose three angles conflict" (anglesOnly 100) .overDetermined
    fun r => has r.message "angle CA to BC = 100° conflicts" && has r.message "directions"
  -- not constructible: B on the x axis, C on the y axis, |BC| = 5 and |AB| = |AC|
  refused check "two points that only a simultaneous solve can place"
    (sketch do
      let a ← point "A"
      let b ← point "B"
      let c ← point "C"
      let ab ← segment "AB" a b
      let ac ← segment "AC" a c
      let _ ← segment "BC" b c
      fix a 0 0
      horizontal ab
      vertical ac
      distance b c 5
      equalLength ab ac) .notConstructible
    fun r => r.unknowns == [.point 1, .point 2] && has r.message "no step reaches them"
  -- dimensions that do not fit
  refused check "a triangle with sides 5, 1 and 1" (triangleWith fun a b c => do
      distance a c 1; distance b c 1; north c a) .inconsistent
    fun r => has r.message "no position of C" && r.constraints.length == 2
  refused check "a segment of length zero" (sketch do
      let a ← point "A"
      let b ← point "B"
      let ab ← segment "AB" a b
      fix a 0 0
      horizontal ab
      distance a b 0) .inconsistent
    (has ·.message "AB comes out with its ends A and B at one place")
  -- numbers outside the checked form: √-1 and √-4
  refused check "a corner at x = √-1" (triangleWith fun a b c => do
      fix c (.ext 0 1 (-1)) 3; let _ := (a, b)) .malformed
    (has ·.message "checked form")
  refused check "an arc of radius √-4" (sketch do
      let o ← point "O"
      let p ← point "P"
      let q ← point "Q"
      let r ← arc "r" o p q
      fix o 0 0
      radius r (.ext 0 1 (-4))
      fix p 2 0
      fix q 0 2) .malformed
    (has ·.message "checked form")
  -- the budget, before anything is computed
  match (triangleWith fun a b c => do distance a c (1 + root 2); distance b c 4; north c a).solve
      { terms := 1 } with
  | .error r =>
    check "sketch: a dimension past the budget is refused before solving"
      (r.kind == .tooLarge && has r.message "a dimension is past the budget") r.message
  | .ok _ => check "sketch: a dimension past the budget is refused before solving" false "solved"
  refused check "an angle of 3/32°, whose cosine nests roots 5 deep" (triangleWith fun a _ c => do
      let ac ← segment "AC'" a c
      angle ⟨3⟩ ac (3 / 32)
      distance a c 4
      north c a) .tooLarge
    (has ·.message "nested more than 4 deep")
  refused check "a point whose step would combine the roots of two strips" (twoStrips 4) .tooLarge
    (has ·.message "placing Z would start from numbers written with 8 independent square roots")
  refused check "a side whose root has a radicand of 64 terms" (triangleWith fun a b c => do
      distance a c (.ext 0 1 wide); distance b c 4; north c a) .tooLarge
    (has ·.message "a dimension is past the budget")
  refused check "a circle about one strip's last corner through the other's"
    (twoStripsThen 6 fun b b' => do let k ← circle "K" b; onCircle b' k) .tooLarge
    (has ·.message "finding the radius of K would start from numbers written with 12")
  refused check "a distance between the last corners of two strips of six"
    (twoStripsThen 6 fun b b' => distance b b' 5) .tooLarge
    (has ·.message "checking distance strip corner 5 to other strip corner 5 = 5 would read \
      numbers written with 12")
  refused check "the same distance between two strips of three, which the budget can check"
    (twoStripsThen 3 fun b b' => distance b b' 5) .overDetermined
    (has ·.message "distance strip corner 2 to other strip corner 2 = 5 conflicts")
  refused check "a choice between the last corners of two strips of four, counted with the step"
    (twoStripsThen 4 fun b b' => north b b') .tooLarge
    (has ·.message "placing other strip corner 3 would start from numbers written with 7")
  refused check "a segment between the last corners of two strips of four"
    (twoStripsThen 4 fun b b' => do let _ ← segment "bridge" b b') .tooLarge
    (has ·.message "checking that the ends of bridge are at two places")
  -- choices
  refused check "a corner both north and south of A" (triangleWith fun a b c => do
      distance a c 4; distance b c 3; north c a; south c a) .inconsistent
    (has ·.message "satisfies the choices")
  refused check "a corner with no choice between its two positions" (triangleWith fun a b c => do
      distance a c 4; distance b c 3) .ambiguous
    fun r => has r.message "C has 2 positions" && has r.message "picks one"
  -- an angle with no exact cosine and sine
  refused check "a side at 1° to the base" (triangleWith fun a _ c => do
      let ac ← segment "AC'" a c
      let base : Straight := ⟨3⟩
      angle base ac 1
      distance a c 4
      north c a) .notExact
    (has ·.message "1°")
  -- profiles
  let open_ := sketch do
    let a ← point "A"
    let b ← point "B"
    let c ← point "C"
    let ab ← segment "AB" a b
    let bc ← segment "BC" b c
    fix a 0 0
    horizontal ab
    distance a b 1
    east b a
    vertical bc
    distance b c 1
    north c b
  match open_.solve with
  | .ok sol =>
    let ok := match sol.outline with
      | .error r => has r.message "open end"
      | .ok _ => false
    check "sketch: an open profile is refused" ok ""
  | .error r => check "sketch: an open profile is refused" false r.message
  let three := sketch do
    let a ← point "A"
    let b ← point "B"
    let c ← point "C"
    let ab ← segment "AB" a b
    let bc ← segment "BC" b c
    let _ ← segment "CA" c a
    let ac ← segment "AC" a c
    fix a 0 0
    horizontal ab
    distance a b 1
    east b a
    vertical bc
    distance b c 1
    north c b
    let _ := ac
  match three.solve with
  | .ok sol =>
    let ok := match sol.outline with
      | .error r => has r.message "three or more"
      | .ok _ => false
    check "sketch: a profile where three edges meet is refused" ok ""
  | .error r => check "sketch: a profile where three edges meet is refused" false r.message

end LeanTests.SketchRefusals
