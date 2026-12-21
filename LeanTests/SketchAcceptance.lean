/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import LeanTests.SketchSolve
import LeanTests.SketchRefusals
import LeanTests.Support.Timing
import LeanKernel.Trace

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
  let circle : Sketch := ⟨[.point "O", .circle "K" 0], [], []⟩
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
  let pts : Sketch := ⟨[.point "A", .point "B"], [.fixed 0 x y, .fixed 1 u v], []⟩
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
      .circle "K" 2], [], []⟩
  let v := ((((Values.empty 6).place 0 (0, 0)).place 1 (0, 0)).place 2 (2, 1)).size 5 1
  let kinds : List Constraint := [.distance 2 3 5, .parallel 3 4, .perpendicular 3 4,
    .angle 3 4 45, .horizontal 3, .vertical 3, .onObject 2 3, .tangent 3 5 false,
    .tangent 5 3 false, .equal 3 4]
  for c in kinds do
    let z := match c with | .equal .. => v.place 2 (0, 0) | _ => v
    let sketch := { s with constraints := [c] }
    test s!"sketch checker: a collapsed line fails {c.describe s}"
      (c.holds s z == some true && !sketch.check z []) ""
  let arc : Sketch := ⟨[.point "O", .point "P", .point "Q", .arc "K" 0 1 2 true], [], []⟩
  let ends := ((((Values.empty 4).place 0 (0, 0)).place 1 (1, 0)).place 2 (1, 0)).size 3 1
  test "sketch checker: distinct arc ends and both implied incidences"
    (!arc.check ends [] && !arc.check (ends.place 2 (0, 2)) [] &&
      arc.check (ends.place 2 (0, 1)) []) ""

/-- A nonpositive radius can satisfy a squared equation. Test it in both kinds of contact. -/
private def radii (test : Check) : IO Unit := do
  let s : Sketch :=
    ⟨[.point "A", .point "B", .point "C", .line "AB" 0 1, .circle "K" 0,
      .circle "L" 2], [], []⟩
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
  let t : Sketch := ⟨[.point "O", .circle "K" 0, .circle "L" 0], [.tangent 1 2 true], []⟩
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

/-- Check malformed, incomplete, degenerate and otherwise invalid proposals. -/
def run (test : Check) : IO Unit := do
  let s : Sketch := ⟨[.point "A", .point "B"], [], [.north 1 0]⟩
  let v := ((Values.empty 2).place 0 (0, 0)).place 1 (1, 0)
  test "sketch checker: only a listed choice can have zero sign"
    (!s.check v [] && s.check v [0] && !s.check (v.place 1 (1, -1)) [0]) ""
  test "sketch checker: reject a missing point or a root outside the checked form"
    (!s.check ((Values.empty 2).place 1 (1, 1)) [] &&
      !s.check (v.place 1 (.ext 0 1 (-1), 1)) []) ""
  test "sketch checker: reject a malformed sketch"
    (!({ s with choices := [.east 0 0] } : Sketch).check v [0]) ""
  costs test
  collapsed test
  radii test
  angles test

end LeanTests.SketchAcceptance
