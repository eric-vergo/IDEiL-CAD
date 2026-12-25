/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import LeanTests.SketchSolve
import LeanTests.SketchRefusals
import LeanTests.Support.Timing
import LeanKernel.Trace
import SketchNumeric

/-!
# Independent checks of proposed sketch values

Exercise each way a constraint can hold on a degenerate entity. Also check exact angles
against trigonometry, and verify that the size limits precede comparisons.
-/

namespace LeanTests.SketchAcceptance

open LeanKernel Sketch LeanTests.Support

/-- A positive distance close enough to zero to require exact sign determination.
The first two coefficients satisfy the Pell equation. The other fourteen terms have
independent roots and alternate in sign. -/
def tiny (k : Nat) : Surd := Id.run do
  let mut p := 3
  let mut q := 2
  for _ in [0:k] do
    (p, q) := (3 * p + 4 * q, 2 * p + 3 * q)
  let primes := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
  let eps := Surd.ofRat (1 / 10 ^ 60)
  return primes.zipIdx.foldl (fun x (n, i) => x + (if i % 2 == 0 then eps else -eps) * root n)
    (Surd.ofRat p - Surd.ofRat q * root 2)

/-- The dimension and the candidate radius must each be refused before an expensive sign. -/
private def costs (test : Check) : IO Unit := do
  let d := tiny 50
  let s := SketchSolve.triangle 5 3 d
  let (result, elapsed) ← timeOfPure fun _ => s.solve
  test "sketch limits: a distance with fifteen independent roots is refused"
    (d.parts.length == 16 && match result with
      | .error r => r.kind == .tooLarge && r.message.contains "dimension"
      | _ => false) ""
  let circle : Sketch := ⟨[.point "O", .circle "K" 0], [], [], [], [], .xy, .exact, []⟩
  let supplied := ((Values.empty 2).place 0 (0, 0)).size 1 d
  let (why, took) ← timeOfPure fun _ => circle.rejection supplied []
  test "sketch limits: a radius with fifteen independent roots is refused"
    (why.any (·.contains "budget")) ""
  say note!"sketch limits in microseconds, solve {elapsed.usText}, check {took.usText}"
  -- An invalid sign earlier in the input cannot hide an excessive size.
  let bad := supplied.place 0 (.ext 0 1 (-1), 0)
  test "sketch limits: a bad root cannot hide an oversized radius"
    ((circle.rejection bad []).any (·.contains "budget")) ""
  let invalid : Sketch := { s with constraints := .distance 0 1 (-1) :: s.constraints }
  SketchRefusals.refused test "a large dimension after a negative one" invalid .tooLarge
  let x := root 2 + root 3
  let y := root 5 + root 7
  let u := root 11 + root 13
  let v := root 17 + root 19
  let pts : Sketch :=
    ⟨[.point "A", .point "B"], [.fixed 0 x y, .fixed 1 u v], [], [], [], .xy, .exact, []⟩
  SketchRefusals.refused test "a choice joining independent fixed points"
    { pts with choices := [.north 1 0] } .tooLarge (·.message.contains "checking the choice")
  SketchRefusals.refused test "coincidence joining independent fixed points"
    { pts with constraints := pts.constraints ++ [.coincident 0 1] } .tooLarge
    (·.message.contains "checking A on B")
  let slot := SketchSamples.slot
  -- Fixed centers let the solver reach the common tangent without a meeting first.
  let cs : List Constraint := [.fixed 0 0 0, .fixed 1 (30 + root 2) 0] ++ slot.constraints.drop 3
  let fixed := { slot with constraints := cs }
  let result := fixed.solve { roots := 0 }
  test "sketch limits: a common tangent counts both centers"
    (match result with
     | .error r => r.kind == .tooLarge && r.message.contains "placing" && r.message.contains " and "
     | .ok _ => false) ""
  let nested := (Values.empty 1).place 0 (.ext 0 1 SketchRefusals.wide, 0)
  test "sketch limits: growth counts the terms inside the root"
    ((Solve.grow nested 0).terms == 64) ""

/-- Where the algebraic relation alone holds, a collapsed entity still fails. -/
private def collapsed (test : Check) : IO Unit := do
  let s : Sketch :=
    ⟨[.point "A", .point "B", .point "C", .line "AB" 0 1, .segment "AC" 0 2,
      .circle "K" 2], [], [], [], [], .xy, .exact, []⟩
  let v := ((((Values.empty 6).place 0 (0, 0)).place 1 (0, 0)).place 2 (2, 1)).size 5 1
  let kinds : List Constraint := [.distance 2 3 5, .parallel 3 4, .perpendicular 3 4,
    .angle 3 4 45, .horizontal 3, .vertical 3, .onObject 2 3, .tangent 3 5 false,
    .tangent 5 3 false, .equal 3 4]
  for c in kinds do
    let z := match c with | .equal .. => v.place 2 (0, 0) | _ => v
    let sketch := { s with constraints := [c] }
    test s!"sketch checker: a collapsed line fails {c.describe s}"
      (c.holds s z == some true && !sketch.check z []) ""
  let arc : Sketch :=
    ⟨[.point "O", .point "P", .point "Q", .arc "K" 0 1 2 true], [], [], [], [], .xy, .exact, []⟩
  let ends := ((((Values.empty 4).place 0 (0, 0)).place 1 (1, 0)).place 2 (1, 0)).size 3 1
  test "sketch checker: distinct arc ends and both implied incidences"
    (!arc.check ends [] && !arc.check (ends.place 2 (0, 2)) [] &&
      arc.check (ends.place 2 (0, 1)) []) ""

/-- A nonpositive radius can satisfy a squared equation. Test it in both kinds of contact. -/
private def radii (test : Check) : IO Unit := do
  let s : Sketch :=
    ⟨[.point "A", .point "B", .point "C", .line "AB" 0 1, .circle "K" 0,
      .circle "L" 2], [], [], [], [], .xy, .exact, []⟩
  for r in ([0, -1] : List Surd) do
    let v := ((((Values.empty 6).place 0 (0, 0)).place 1 (2, 0)).size 4 r).size 5 3
    for (c, p) in ([(.onObject 2 4, (r, 0)), (.tangent 4 5 false, (3 + r, 0)),
        (.tangent 4 5 true, (3 - r, 0)), (.tangent 3 5 false, (0, 3))] :
        List (Constraint × Solid.P2)) do
      let z := match c with
        | .tangent 3 .. => ((v.place 2 (0, r)).size 4 1).size 5 r
        | _ => v.place 2 p
      let sketch := { s with constraints := [c] }
      test s!"sketch checker: radius {r} fails {c.describe s}"
        (c.holds s z == some true && !sketch.check z []) ""
  let t : Sketch :=
    ⟨[.point "O", .circle "K" 0, .circle "L" 0], [.tangent 1 2 true], [], [], [], .xy, .exact, []⟩
  test "sketch checker: one circle cannot touch itself"
    (!t.check ((((Values.empty 3).place 0 (0, 0)).size 1 5).size 2 5) []) ""

/-- Check the orientation after two halvings against trigonometry and complementary values. -/
private def angles (test : Check) : IO Unit := do
  for deg in ([189 / 4, 225 / 4] : List Rat) do
    let s := SketchSolve.atAngle deg
    let angle := LeanKernel.Rat.float deg * 3.141592653589793 / 180
    let (v, m) := s.proposal
    test s!"sketch checker: exact angle {deg} matches cosine and sine"
      (s.check v m && (v.point? 2).any fun (x, y) =>
        (x.float - angle.cos).abs < 1e-12 && (y.float - angle.sin).abs < 1e-12) ""
    let other := SketchSolve.atAngle (90 - deg)
    test s!"sketch checker: complementary angle fails at {deg}"
      (other.check other.proposal.1 other.proposal.2 && !s.check other.proposal.1 m) ""
  test "sketch checker: no exact cosine and sine for one degree"
    (((SketchSolve.atAngle 1).rejection (SketchSolve.atAngle 45).proposal.1 []).any
      (·.contains "no exact cosine and sine")) ""

  for a in ([1/100, 19/31, -1/128] : List Rat) do
    let s := SketchSolve.atAngle a
    test s!"sketch angles: {a} has no exact cosine and sine"
      ((s.rejection (SketchSolve.atAngle 45).proposal.1 []).any
        (·.contains "no exact cosine and sine") && match s.solve with
          | .error r => r.kind == .notExact
          | _ => false) ""
  -- 72.1° and 107.9° have the same lengths beside the first line, and 1/1000° has none so short
  for (a, words) in ([(721/10, "5.2 along the first line and 16.1 square to it"),
      (-721/10, "5.2 along the first line and 16.1 square to it"),
      (1079/10, "make an angle near it with the first line carried on backwards"),
      (20, "square to it make an angle near it")] : List (Rat × String)) do
    test s!"sketch angles: the refusal of {a} gives two lengths in its place"
      (match (SketchSolve.atAngle a).solve with
        | .error r => r.message.contains words
        | _ => false) (match (SketchSolve.atAngle a).solve with | .error r => r.message | _ => "")
  test "sketch angles: the two lengths make the angle within a tenth of a degree"
    ((List.range 89).all fun k =>
      match Sketch.Solve.triangle? (k + 1 : Nat) with
      | some (x, y) => (Float.atan2 y.toFloat x.toFloat * 180 / 3.141592653589793 -
          (k + 1).toFloat).abs < 0.1
      | none => false) ""
  test "sketch angles: no lengths for a thousandth of a degree"
    (Sketch.Solve.triangle? (1/1000)).isNone ""
  test "sketch angles: supported but deeply nested roots"
    (((SketchSolve.atAngle (3/32)).rejection (SketchSolve.atAngle 45).proposal.1 []).any
      (·.contains "nested more than 4 deep")) ""

/-- An internal contact of identical circles must fail also in direct solving. -/
private def contact (test : Check) : IO Unit := do
  let s : Sketch :=
    ⟨[.point "A", .point "B", .point "C", .line "axis" 0 1, .circle "K" 0, .circle "L" 2],
      [.fixed 0 0 0, .fixed 1 1 0, .radius 4 2, .radius 5 2, .onObject 2 3, .tangent 4 5 true],
      [], [], [], .xy, .exact, []⟩
  let v := (((((Values.empty 6).place 0 (0, 0)).place 1 (1, 0)).place 2 (0, 0)).size 4 2).size 5 2
  test "sketch solver: coincident circles have no contact or proposal"
    (!s.check v [] && s.proposal.1.points.isEmpty && match s.solve, Numeric.release s with
      | .error r, .error q => r.kind == .inconsistent && q.kind == r.kind &&
        r.message.contains "one circle cannot be tangent to itself"
      | _, _ => false) ""
  let extra := { s with constraints := s.constraints.set 4 (.fixed 2 0 0) }
  SketchRefusals.refused test "extra contact between identical circles" extra .overDetermined
    (·.message.contains "conflicts")
  let arc := { s with
    entities := s.entities.set 5 (.arc "L" 2 1 6 true) ++ [Entity.point "D"]
    constraints := [.tangent 4 5 true] }
  let z := { v with points := (v.points.push (some (0, 2))).set! 1 (some (2, 0)),
                    radii := v.radii.push none }
  test "sketch checker: the supporting circle of an arc cannot touch itself"
    (!arc.check z [] && ({ arc with constraints := [] } : Sketch).check z []) ""
  let ok := { s with constraints := s.constraints.set 3 (.radius 5 1), choices := [.east 2 0] }
  test "sketch solver: different radii allow internal contact"
    (match ok.solve, Numeric.release ok with
      | .ok sol, .ok _ => ok.check sol.values sol.moot && sol.values.point? 2 == some (1, 0)
      | _, _ => false) ""

/-- Three references to the same subtree at each level. -/
private def many : Nat → Surd
  | 0 => 1
  | n + 1 => let x := many n; .ext x x x

/-- A coefficient tree has no nested roots, and zero leaves have no terms. -/
private def repeated : Nat → Surd
  | 0 => 0
  | n + 1 => let x := repeated n; .ext x x 1

/-- Check that oversized input is never copied into the refusal. -/
private def shared (test : Check) : IO Unit := do
  let p : Sketch := ⟨[.point "A"], [], [], [], [], .xy, .exact, []⟩
  let bad := { p with constraints := [.fixed 0 (many 9) 0] }
  test "sketch limits: a shared dimension has a short refusal with its index"
    (match bad.solve with
      | .error r => r.kind == .tooLarge && r.constraints == [0] && r.message.length < 200
      | _ => false) ""
  for x in [many 12, repeated 10] do
    let v := (Values.empty 1).place 0 (x, 0)
    let (why, elapsed) ← timeOfPure fun _ => p.rejection v []
    test "sketch limits: reject a deep shared tree before checking form"
      (why.any (·.contains "budget")) ""
    say note!"sketch shared input in microseconds {elapsed.usText}"

/-- Bound each height and their joint comparison, also for an exact profile. -/
private def heights (test : Check) : IO Unit := do
  let .ok sol := SketchSamples.triangle.solve | return ← test "sketch triangle" false ""
  let lo := root 2 + root 3 + root 5 + root 7
  let hi := root 11 + root 13 + root 17 + root 19
  let over := fun a b => match sol.extrude a b with
    | .error r => r.kind == .tooLarge && r.message.length < 200
    | _ => false
  test "sketch limits: heights share a comparison budget"
    (over lo hi && over 0 (1 + lo + hi) && over (many 5) 10) ""
  test "sketch limits: refuse invalid heights and keep signed upward extrusion"
    ((sol.extrude (.ext 0 1 (-2)) 0).toOption.isNone &&
      (sol.extrude (-lo) 0).toOption.isSome) ""

/-- Check malformed, incomplete, degenerate and otherwise invalid proposals. -/
def run (test : Check) : IO Unit := do
  let s : Sketch := ⟨[.point "A", .point "B"], [], [.north 1 0], [], [], .xy, .exact, []⟩
  let v := ((Values.empty 2).place 0 (0, 0)).place 1 (1, 0)
  test "sketch checker: only a listed choice can have zero sign"
    (!s.check v [] && s.check v [0] && !s.check (v.place 1 (1, -1)) [0]) ""
  test "sketch checker: reject a missing point or a root outside the checked form"
    (!s.check ((Values.empty 2).place 1 (1, 1)) [] &&
      !s.check (v.place 1 (.ext 0 1 (-1), 1)) []) ""
  test "sketch checker: reject a malformed sketch"
    (!({ s with choices := [.east 0 0] } : Sketch).check v [0]) ""
  let padded := { s with choices := List.replicate 128 (.north 1 0) }
  let ids := List.replicate 100000 999 ++ List.range 128
  let (accepted, took) ← timeOfPure fun _ => padded.check v ids
  test "sketch checker: ignore irrelevant exceptions and duplicates without losing a zero"
    (accepted && !padded.check v (1 :: 999 :: (List.range 128).drop 1)) ""
  say note!"sketch padded exceptions in microseconds {took.usText}"

  costs test
  shared test
  heights test
  contact test
  collapsed test
  radii test
  angles test

end LeanTests.SketchAcceptance
