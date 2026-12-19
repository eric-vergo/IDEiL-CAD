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
freedom left, also one with no fixed point; an over-determined one, whose extra constraint
repeats what the others fix or conflicts with it; one these steps cannot construct; dimensions
that do not fit; choices that no position satisfies, or that do not pick one; an angle with no
exact value; a profile that is not one closed loop.
-/

namespace LeanTests.SketchRefusals

open LeanKernel Sketch Sketch.Build
open LeanTests.Support (Check)

/-- Whether `text` contains `part`. -/
def has (text part : String) : Bool := (text.splitOn part).length > 1

/-- One check that `s` is refused with the kind `kind`, and that `ok` holds of the refusal. -/
def refused (check : Check) (what : String) (s : Sketch) (kind : Refusal.Kind)
    (ok : Refusal → Bool := fun _ => true) : IO Unit :=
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
    fun r => r.unknowns == [.point 2] && r.freedom == 1 && has r.message "free: C"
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
