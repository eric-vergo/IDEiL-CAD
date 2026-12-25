/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanTests.SketchRefusals
import LeanTests.SketchSolve
import SketchNumeric

/-!
# What is fixed, free or in conflict, and places

Run from `LeanTests/StubUnits.lean` (alone: `IDEIL_TEST_UNITS=LeanTests.SketchStates.run`). The
states of each sample sketch as written, with each constraint taken out in turn, with each one
written twice, and with each dimension contradicted. Then places: a free point, one on a line, one
on a circle, one at the centre of its circle, a place on a fixed point, a place against a choice,
places in an order that cannot be followed as written, and each sample with a constraint taken out
and a place near the solution at every point. `Sketch.check` accepts every solution.
-/

namespace LeanTests.SketchStates

open LeanKernel Sketch Sketch.Build SketchSamples
open LeanKernel.Solid (P2)
open LeanTests.Support (Check)
open LeanTests.SketchRefusals (triangleWith)
open LeanTests.SketchSolve (idOf shown pt)

/-- The sample sketches by name. -/
def samples : List (String × Sketch) :=
  [("triangle", triangle), ("plate", filletedPlate), ("slot", slot), ("chain", tangentChain)]

/-- The states as text, for a failure. -/
def told (s : Sketch) (st : Status) : String :=
  let word := fun | State.fixed => "fixed" | .free => "free" | .conflict => "conflict"
  s!"{st.entities.toList.zipIdx.map fun (x, i) => s!"{s.nameOf i}: {word x}"}, \
    {st.constraints.toList.map word}, repeats {st.repeats}, freedom {st.freedom}, \
    {st.refusal?.map (·.message)}"

/-- A constraint that contradicts `c`, where a changed number or a turned direction gives one. -/
def against : Constraint → Option Constraint
  | .fixed p x y => some (.fixed p (x + 1) y)
  | .distance p q d => some (.distance p q (d + 1))
  | .radius o r => some (.radius o (r + 1))
  | .angle l m a => some (.angle l m (a + 30))
  | .horizontal l => some (.vertical l)
  | .vertical l => some (.horizontal l)
  | .parallel l m => some (.perpendicular l m)
  | .perpendicular l m => some (.parallel l m)
  | _ => none

/-- The states of the samples and of their variants. -/
def states (check : Check) : IO Unit := do
  for (name, s) in samples do
    let st := s.status
    check s!"sketch states: {name} is fixed throughout"
      (st.entities.all (· == .fixed) && st.constraints.all (· == .fixed) && !st.repeats.any id &&
        st.freedom == 0 && st.refusal?.isNone && st.entities.size == s.entities.length &&
        st.constraints.size == s.constraints.length) (told s st)
    for (c, k) in s.constraints.zipIdx do
      let t := { s with constraints := s.constraints.eraseIdx k }
      let st := t.status
      check s!"sketch states: {name} without \"{c.describe s}\" has a free part and no conflict"
        (st.freedom == (c.equations : Int) && st.entities.contains .free &&
          !st.entities.contains .conflict &&
          !st.constraints.contains .conflict && !st.repeats.any id &&
          (st.refusal?.any (·.kind == .underDetermined))) (told t st)
      let t := { s with constraints := s.constraints ++ [c] }
      let st := t.status
      let twice := [st.repeats.getD k false, st.repeats.back?.getD false]
      check s!"sketch states: {name} with \"{c.describe s}\" twice says that it repeats"
        (twice.any id && (st.repeats.filter id).size ≤ 2 &&
          !st.constraints.contains .conflict && st.entities.all (· == .fixed)) (told t st)
      if let some d := against c then
        let t := { s with constraints := s.constraints ++ [d] }
        let st := t.status
        check s!"sketch states: {name} with \"{d.describe s}\" as well is in conflict there"
          ((st.constraints.getD k .free == .conflict || st.constraints.back? == some .conflict) &&
            d.names.all (fun i => st.entities.getD i .free == .conflict) &&
            !st.repeats.back?.getD true) (told t st)
  -- a conflict beside a free point, which the solver's own refusal does not name
  let s := triangleWith fun a b _ => distance a b 6
  let st := s.status
  check "sketch states: a conflict beside a free corner"
    (st.entities == #[.conflict, .conflict, .free, .fixed, .free, .free] &&
      st.constraints == #[.fixed, .fixed, .fixed, .conflict] && st.freedom == 2) (told s st)
  -- refusals that are not conflicts
  let s := triangleWith fun a b c => do distance a c 4; distance b c 3
  let st := s.status
  check "sketch states: a corner with two positions is not in conflict"
    (st.entities.all (· == .fixed) && st.refusal?.any (·.kind == .ambiguous)) (told s st)
  let s := triangleWith fun a b c => do distance a c 1; distance b c 1; north c a
  let st := s.status
  check "sketch states: sides that do not meet are in conflict"
    (st.constraints == #[.fixed, .fixed, .fixed, .conflict, .conflict] &&
      st.entities.toList.take 3 == [.conflict, .conflict, .conflict]) (told s st)

/-- One check that the places of `s` give a solution with the named points at their places, which
the exact checker accepts, while the solver alone refuses the sketch. -/
def settles (check : Check) (what : String) (s : Sketch) (points : List (String × P2)) : IO Unit :=
  match s.settle with
  | .error r => check s!"sketch places: {what}" false s!"refused: {r.message}"
  | .ok sol =>
    let v := sol.values
    check s!"sketch places: {what}"
      (s.check v sol.moot && s.solve.toOption.isNone &&
        points.all fun (n, p) => (v.point? (idOf s n)).any (Exact.same · p)) (shown s v)

/-- One check that the places of `s` do not lead to a solution. -/
def stays (check : Check) (what : String) (s : Sketch) : IO Unit :=
  match s.settle with
  | .error r => check s!"sketch places: {what}" (r.kind == .underDetermined) r.message
  | .ok sol => check s!"sketch places: {what}" false (shown s sol.values)

/-- A point `B` at the distance `5` from `A`, fixed at `(1, 0)`, with the place `(x, y)`. -/
def arm (x y : Surd) (more : Pt → Pt → Build Unit := fun _ _ => pure ()) : Sketch := sketch do
  let a ← point "A"
  let b ← point "B"
  fix a 1 0
  distance a b 5
  place b x y
  more a b

/-- Places by hand, then near the solution of every sample with a constraint taken out. -/
def places (check : Check) : IO Unit := do
  settles check "a free point goes to its place"
    (sketch do let a ← point "A"; place a (1 / 3) (root 2)) [("A", pt (1 / 3) (root 2))]
  settles check "a point on a line goes to the foot from its place"
    (sketch do
      let a ← point "A"; let b ← point "B"; let c ← point "C"
      let l ← line "l" a b
      fix a 0 0; fix b 1 1; onLine c l; place c 4 2) [("C", pt 3 3)]
  settles check "a point on a circle goes to the ray through its place"
    (arm 7 8) [("B", pt 4 4)]
  settles check "a place at the centre of the circle gives the point east of it"
    (arm 1 0) [("B", pt 6 0)]
  settles check "a point at a distance from a line goes to the nearer side"
    (sketch do
      let a ← point "A"; let b ← point "B"; let c ← point "C"
      let l ← line "l" a b
      fix a 0 0; fix b 1 0; distanceTo c l 2; place c 7 (-1)) [("C", pt 7 (-2))]
  settles check "the side that a choice asks for goes before the nearer side"
    (sketch do
      let a ← point "A"; let b ← point "B"; let c ← point "C"
      let l ← line "l" a b
      fix a 0 0; fix b 1 0; distanceTo c l 2; north c a; place c 7 (-1)) [("C", pt 7 2)]
  settles check "a triangle with no fixed point goes where its places are"
    (sketch do
      let a ← point "A"; let b ← point "B"; let c ← point "C"
      distance a b 3; distance b c 4; distance c a 5
      left c a b
      place a 1 1; place b 9 1; place c 0 0)
    [("A", pt 1 1), ("B", pt 4 1), ("C", pt 4 5)]
  settles check "a place that cannot be used first is used after the others"
    (sketch do
      let a ← point "A"; let b ← point "B"; let c ← point "C"
      fix a 0 0; distance a b 5; distance b c 5
      place c 103 4; place b 3 4) [("B", pt 3 4), ("C", pt 8 4)]
  settles check "a point whose two lines are one goes along that line"
    (sketch do
      let a ← point "A"; let b ← point "B"; let c ← point "C"; let d ← point "D"; let e ← point "E"
      let l ← line "l" a b
      let m ← line "m" c d
      fix a 0 0; fix b 1 0; fix c 2 0; fix d 3 0; onLine e l; onLine e m; place e 5 6)
    [("E", pt 5 0)]
  let fixedPoint := triangleWith fun a b c => do
    distance a c 4; distance b c 3; north c a; place a 9 9; place c 0 0
  check "sketch places: a place on a point that the constraints fix changes nothing"
    (match fixedPoint.settle, { fixedPoint with places := [] }.solve with
      | .ok x, .ok y => x.sketch.places.length == 2 && (List.range 6).all fun i =>
          match x.values.point? i, y.values.point? i with
          | some p, some q => Exact.same p q
          | none, none => true
          | _, _ => false
      | _, _ => false) ""
  stays check "a place against a choice leaves the point free" (arm (-5) 0 fun a b => east b a)
  stays check "a free point without a place stays free"
    (sketch do let a ← point "A"; let _ ← point "B"; place a 0 0)
  check "sketch places: a place takes no part in the states"
    ((arm 7 8).status.entities == #[.fixed, .free] && (arm 7 8).status.freedom == 1) ""
  check "sketch places: a place of a segment is refused"
    (match { triangleWith (fun _ _ _ => pure ()) with places := [(3, 0, 0)] }.settle with
      | .error r => r.kind == .malformed
      | .ok _ => false) ""
  -- a rectangle, each edge at a distance from the origin: it stays where it is drawn
  let framed (x y : Surd) := sketch do
    let o ← point "O"
    let a ← point "A"; let b ← point "B"; let c ← point "C"; let d ← point "D"
    let ab ← segment "AB" a b; let bc ← segment "BC" b c
    let cd ← segment "CD" c d; let da ← segment "DA" d a
    fix o 0 0
    horizontal ab; vertical bc; horizontal cd; vertical da
    place a (-x) (-y); place b x (-y); place c x y; place d (-x) y
    distanceTo o ab 15; distanceTo o bc 15
    distanceTo o cd 15; distanceTo o da 15
  settles check "a rectangle by the distances of its edges stays on its sides" (framed 14 13)
    [("A", pt (-15) (-15)), ("B", pt 15 (-15)), ("C", pt 15 15), ("D", pt (-15) 15)]
  settles check "and goes with its drawing to the other sides" (framed (-14) 13)
    [("A", pt 15 (-15)), ("B", pt (-15) (-15)), ("C", pt (-15) 15), ("D", pt 15 15)]
  check "sketch places: such a rectangle has nothing left free"
    ((framed 14 13).sided.status.refusal?.isNone &&
      (framed 14 13).status.refusal?.any (·.kind == .ambiguous)) ""
  check "sketch places: without its places it is refused"
    (match { framed 14 13 with places := [] }.settle with
      | .error r => r.kind == .ambiguous
      | .ok _ => false) ""
  -- a line, an arc about the origin and a line, drawn at half the size
  let profile := sketch do
    let o ← point "O"
    let a ← point "A"; let b ← point "B"; let c ← point "C"; let d ← point "D"
    let ab ← segment "AB" a b
    let r ← arc "arc" o c b
    let cd ← segment "CD" c d
    fix o 0 0; horizontal ab; horizontal cd
    distanceTo o ab 12; distanceTo o cd 5; radius r 13
    distance a b 3; distance c d 8
    place a 1 6; place b 3 6; place c 6 2; place d 10 2
  settles check "a drawing of half the size keeps the directions of its lines" profile
    [("A", pt 2 12), ("B", pt 5 12), ("C", pt 12 5), ("D", pt 20 5)]
  -- every sample with a constraint taken out and places near its solution
  for (name, s) in samples do
    let .ok sol := s.solve | check s!"sketch places: {name}" false "refused"
    let .ok x := Numeric.start sol | check s!"sketch places: {name} start" false "refused"
    let l := Numeric.layout s
    let near := fun (t : Float) (i : Nat) =>
      let n := Surd.ofRat (mkRat (t.abs * 10).round.toUInt64.toNat 10)
      (if t < 0 then -n else n) + Surd.ofRat (mkRat (i % 3) 10)
    let ps := (List.range s.entities.length).filter s.isPoint |>.map fun i =>
      let (a, b) := l.point x i
      (i, near a i, near b (i + 1))
    for (c, k) in s.constraints.zipIdx do
      let t := { s with constraints := s.constraints.eraseIdx k, places := ps }
      -- three of them would need a place for a radius or for one coordinate alone
      if [("plate", 5), ("plate", 6), ("slot", 4)].contains (name, k) then
        stays check s!"{name} without \"{c.describe s}\" is not constructed from its places" t
      else settles check s!"{name} without \"{c.describe s}\" goes near its places" t []

/-- The checks of this module. -/
def run (check : Check) : IO Unit := do
  states check
  places check

end LeanTests.SketchStates
