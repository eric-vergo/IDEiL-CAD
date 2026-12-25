/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import LeanTests.SketchSolve
import LeanTests.SketchChecks
import LeanTests.Support.Timing
import SketchNumeric

/-!
# Numerical sketch previews and release

Fit each sample from a displaced start, drag one corner, and compare with the exact result.
A free point follows the cursor. A constrained point cannot cross a branch silently.
-/

namespace LeanTests.SketchDrag

open Sketch Sketch.Numeric SketchSamples LeanTests.Support

/-- Largest displacement of a coordinate or radius from the reference vector. Tangency
equations can have double roots, so coordinate accuracy is weaker than residual accuracy. -/
private def close (a b : Vector) : Bool :=
  a.size == b.size && (Array.zipWith (fun x y => (x - y).abs) a b).all (· ≤ 1e-5)

/-- Fit from a displaced start and drag one corner from the solution. -/
private def sample (test : Check) (name : String) (s : Sketch) : IO Unit := do
  let .ok sol := release s | return ← test s!"{name} exact release" false "refused"
  let .ok y := start sol | return ← test s!"{name} start" false "refused"
  let x := (Array.range y.size).map fun i =>
    y[i]! + (if i % 2 == 0 then 0.3 else -0.2) / (i + 1).toFloat
  match Numeric.solve s x with
  | .error why => test s!"{name} fit" false why
  | .ok r =>
    test s!"sketch fit: {name} agrees with the exact values"
      (r.usable && close r.values y && s.check sol.values sol.moot)
      s!"{r.values} residual {r.residual}"
  let (a, b) := (layout s).point y 2
  let mut times := #[]
  let mut good := true
  for i in [0:15] do
    let drag := some (2, a + (i + 1).toFloat / 50, b + 0.3)
    let (r, elapsed) ← timeOfPure fun _ => preview s y drag
    times := times.push elapsed
    match r with
    | .ok frame =>
      good := good && frame.blocked.isNone && frame.visible.usable && close frame.visible.values y
    | .error _ => good := false
  test s!"sketch drag: {name} keeps the branch and meets the tolerance" good ""
  say note!"{name} drag in microseconds, median {(Span.median times).usText}, \
    maximum {(Span.largest times).usText}"

open Sketch.Build in
/-- Evaluate all residual kinds on a board whose coordinates are known. -/
private def board (test : Check) : IO Unit := do
  let extra := SketchChecks.board fun p => do
    coincident p.a p.p
    distanceTo p.c p.ab 3
    angle p.ab p.ae 45
    parallel p.ab p.cd
    perpendicular p.ab p.bc
    equalLength p.ab p.cd
    equalRadius p.k p.l
    onLine p.h p.cd
    onCircle p.i p.k
    tangent p.ab p.g
    touches p.k p.g
    touches p.k p.n (inner := true)
  let .ok sol := (SketchChecks.board fun _ => pure ()).solve
    | return ← test "sketch fit: fixed board" false "refused"
  let .ok x := start sol | return ← test "board start" false "refused"
  let .ok fit := Numeric.solve extra x
    | return ← test "sketch fit: redundant equations" false "refused"
  test "sketch fit: all twelve extra constraints hold on the fixed board"
    (fit.usable && fit.redundant == List.range' SketchChecks.extraAt 12) ""

/-- A triangle with no first meeting after the origin. -/
private def iso (d : LeanKernel.Surd) : Sketch :=
  ⟨[.point "A", .point "B", .point "C", .segment "AB" 0 1,
    .segment "AC" 0 2, .segment "BC" 1 2],
   [.fixed 0 0 0, .horizontal 3, .vertical 4, .distance 1 2 d, .equal 3 4],
   [.east 1 0, .north 2 0], [], [], .xy, .exact, []⟩

open LeanKernel in
/-- Compare with exact reference values even when rounding the summands loses a unit. -/
private def conversion (test : Check) : IO Unit := do
  let d : Surd := .ext 10000000000000005 (-1) (10000000000000000 * 10000000000000000)
  let u : Surd := .ext 10000000000000000 (-1) (9999999999999999 * 9999999999999999)
  let s : Sketch :=
    ⟨[.point "A", .circle "K" 0], [.fixed 0 u (-d), .radius 1 d], [], [], [], .xy, .exact, []⟩
  let y : Vector := #[1, -5, 5]
  test "sketch conversion: equivalent encodings give the same fit and start"
    (fits d && fits u && d == 5 && u == 1 && match s.solve, Numeric.solve s #[0, 0, 1] with
      | .ok sol, .ok fit => fit.usable && close fit.values y && (start sol).toOption.any (close y)
      | _, _ => false) ""
  let x : Vector := #[0, 0, 3, 0, 0, 4]
  for dist in [d, (5 : Surd)] do
    let side := (25 / 2 : Float).sqrt
    test "sketch conversion: a hypotenuse of five gives the same legs and rounded volume"
      (match Numeric.solve (iso dist) x, Numeric.extrude (iso dist) x 0 1 with
        | .ok fit, .ok solid => fit.usable && close fit.values #[0, 0, side, 0, 0, side] &&
          (solid.report.toOption.any fun r => toString r.volume == "97682/15625")
        | _, _ => false) ""
  let huge : Sketch := ⟨[.point "A"], [.fixed 0 9007199254740993 0], [], [], [], .xy, .exact, []⟩
  test "sketch conversion: refuse an unrepresentable fixed coordinate"
    ((Numeric.solve huge #[9007199254740992, 0]).toOption.isNone &&
      huge.solve.toOption.any fun sol => (start sol).toOption.isNone) ""

/-- Check the whole numeric extrusion contract, including the checks after rounding. -/
private def fallback (test : Check) : IO Unit := do
  let x : Vector := #[0, 0, 3, 0, 0, 4]
  let s := iso 5
  let free := { s with constraints := s.constraints.dropLast }
  let round := { s with
    entities := s.entities ++ [Entity.circle "K" 0],
    constraints := s.constraints ++ [Constraint.radius 6 2] }
  let reversed := { s with choices := [.west 1 0] }
  let fails := fun s v => (Numeric.extrude s v 0 1).toOption.isNone
  test "sketch fallback: reject a constructible triangle"
    (fails triangle #[0, 0, 5, 0, 3.2, 2.4]) ""
  test "sketch fallback: reject a free triangle" (fails free x) ""
  test "sketch fallback: reject a circle" (fails round (x.push 2)) ""
  test "sketch fallback: reject a wrong branch" (fails reversed x) ""
  test "sketch fallback: reject a collapsed rounded edge"
    (fails (iso (LeanKernel.Surd.ofRat (1 / 10000))) #[0, 0, 0.0001, 0, 0, 0.0001]) ""
  let far := { s with
    entities := s.entities ++ [Entity.point "P"]
    constraints := s.constraints ++ [Constraint.fixed 6 10000000000000 0] }
  let large := (x.push 1e13).push 0
  test "sketch fallback: reject an out-of-range coordinate even in a usable fit"
    ((Numeric.solve far large).toOption.any Fit.usable && fails far large) ""
  test "sketch fallback: reject two equal heights" ((Numeric.extrude s x 1 1).toOption.isNone) ""
  let root := LeanKernel.root
  let lo := root 2 + root 3 + root 5 + root 7
  let hi := root 11 + root 13 + root 17 + root 19
  test "sketch fallback: reject excessive height comparisons"
    ((Numeric.extrude s x 0 (1 + lo + hi)).toOption.isNone &&
      (Numeric.extrude s x lo hi).toOption.isNone) ""

/-- Extreme finite directions must retain their length and orientation. -/
private def extremes (test : Check) : IO Unit := do
  let s : Sketch :=
    ⟨[.point "A", .point "B", .point "C", .line "AB" 0 1, .line "AC" 0 2], [], [], [], [],
      .xy, .exact, []⟩
  let fit := fun c v => Numeric.solve { s with constraints := [c] } v
  let held := fun c v => (fit c v).toOption.any Fit.usable
  let x : Vector := #[0, 0, 1e200, 0, 1e200, 0]
  let y : Vector := #[0, 0, 1e200, 0, 0, 1e200]
  let one : Vector := #[0, 0, 1e200, 0, 1, 0]
  test "sketch scale: east is not perpendicular to east"
    (!held (.perpendicular 3 4) one) ""
  test "sketch scale: parallel, perpendicular and angle at extreme lengths"
    (held (.parallel 3 4) x && held (.perpendicular 3 4) y && held (.angle 3 4 90) y &&
      !held (.parallel 3 4) y && !held (.perpendicular 3 4) x && !held (.angle 3 4 90) x) ""
  test "sketch scale: distances use unit directions and scaled lengths"
    (held (.distance 2 3 2) #[0, 0, 1e200, 0, 0, 2] && held (.equal 3 4) y &&
      !held (.onObject 2 3) y) ""
  let error := fun c v =>
    match equations s (layout s) c with
    | .ok [f] => (f.error v).abs
    | _ => 0 / 0
  test "sketch scale: a unit difference between long edges survives cancellation"
    (error (.equal 3 4) #[1e200, 0, 1, 0, 0, 0] == 1 &&
      error (.onObject 2 3) #[0, 0, 3, 4, 300000006, 400000008] == 0) ""
  let overflow : Vector := #[-1e308, 0, 1e308, 0, 0, 2]
  test "sketch scale: finite inputs do not excuse a nonfinite displacement"
    (!regular s (layout s) overflow && !(Numeric.solve s overflow).toOption.any Fit.usable) ""
  let a := 0.01 * 3.141592653589793 / 180
  test "sketch angles: numeric fits accept an angle outside the exact family"
    ((Numeric.solve (SketchSolve.atAngle (1/100)) #[0, 0, 1, 0, a.cos, a.sin]).toOption.any
      Fit.usable) ""

/-- A large exact multiple or a perpendicular vector has no preferred side. -/
private def projections (test : Check) : IO Unit := do
  let s : Sketch :=
    ⟨[.point "A", .point "B", .point "C"], [], [.left 2 0 1], [], [], .xy, .exact, []⟩
  let x : Vector := #[0, 0, 3, 4, 300000006, 400000009]
  test "sketch drag: an exactly collinear cursor is uncertain"
    (match preview s x (some (2, 300000006, 400000008)) with
      | .ok f => f.visible.values == x && f.blocked.any fun b =>
          b.changes.isEmpty && b.uncertain == [0]
      | _ => false) ""
  let cases : List (Choice × Choice × Float × Float) :=
    [(.left 2 0 1, .right 2 0 1, 300000006, 400000008),
     (.ahead 2 0 1, .behind 2 0 1, -400000008, 300000006)]
  for (pos, neg, a, b) in cases do
    let ys := fun h => (x.set! 4 a).set! 5 (b + h)
    let fit := fun c h => (Numeric.solve { s with choices := [c] } (ys h)).toOption
    let uncertain := fun c => (fit c 0).any fun r =>
      !r.usable && r.branch.uncertain == [0] && r.branch.changes.isEmpty
    test s!"sketch projection: undecided boundary of {repr pos} and its opposite"
      (uncertain pos && uncertain neg) ""
    test s!"sketch projection: clear signs on both sides of {repr pos}"
      ((fit pos 1).any Fit.usable && (fit neg (-1)).any Fit.usable &&
        (fit pos (-1)).any fun r => r.branch.changes == [(0, neg)]) ""
  let both := { s with choices := [.left 2 0 1, .ahead 2 0 1] }
  for v in [#[0, 0, 1e200, 0, 1e-10, -1e-10], #[-1e308, 0, 1e308, 0, 0, 1],
      #[0, 0, 1, 0, 0 / 0, -1]] do
    let b := branch both (layout both) v
    test "sketch projection: overflow, nonfinite or near-zero data stay uncertain"
      (b.uncertain.length == 2 && b.changes.isEmpty) ""
  let edit : Sketch := ⟨[.point "A", .point "B"], [.fixed 0 0 0, .fixed 1 1 (-3)],
    [.north 1 0], [], [], .xy, .exact, []⟩
  let old : Vector := #[0, 0, 1, 2]
  test "sketch drag: a dimension edit that crosses after fitting holds the last pose"
    (match preview edit old with
      | .ok f => f.visible.values == old &&
        f.blocked.any fun b => b.changes == [(0, .south 1 0)]
      | _ => false) ""

/-- Check a release, branch suggestions and the numeric diagnostics. -/
def run (test : Check) : IO Unit := do
  board test
  conversion test
  fallback test
  extremes test
  projections test
  sample test "triangle" triangle
  sample test "plate" filletedPlate
  sample test "slot" slot
  sample test "tangent chain" tangentChain
  let y : Vector := #[0, 0, 5, 0, 3.2, 2.4]
  let blocked := fun (h : Float) (b : Branch → Bool) =>
    match preview triangle y (some (2, 3.2, h)) with
    | .ok frame => frame.blocked.any b && frame.visible.values == y
    | .error _ => false
  test "sketch drag: crossing suggests south and changes nothing"
    (blocked (-2.4) fun b => b.changes == [(1, .south 2 0)] && b.uncertain.isEmpty) ""
  test "sketch drag: no branch decision near zero"
    (blocked (-1e-10) fun b => b.changes.isEmpty && b.uncertain == [1]) ""
  let tiny : Sketch :=
    ⟨[.point "A", .point "B", .point "C"], [], [.left 2 0 1], [], [], .xy, .exact, []⟩
  let result := branch tiny (layout tiny) #[0, 0, 1e-10, 0, 0, -1]
  test "sketch drag: a vanishing reference direction cannot decide the side"
    (result.changes.isEmpty && result.uncertain == [0]) ""
  let edited := { triangle with constraints := triangle.constraints.set 2 (.distance 0 1 6) }
  let ok := match preview edited y, release edited with
    | .ok p, .ok sol => p.visible.usable && (start sol).toOption.any (close p.visible.values) &&
      sol.values.point? 1 == some (6, 0)
    | _, _ => false
  test "sketch drag: changing a dimension previews and releases the new exact position" ok ""
  let free : Sketch := ⟨[.point "A", .point "B", .point "C", .line "AB" 0 1],
    [.horizontal 3], [], [], [], .xy, .exact, []⟩
  let ok := match preview free #[0, 0, 1, 0, 7, 8] (some (1, 3, 4)), release free with
    | .ok p, .error r => p.visible.usable && p.visible.freedom == 5 &&
      close p.visible.values #[0, 4, 3, 4, 7, 8] && r.kind == .underDetermined
    | _, _ => false
  test "sketch drag: free motion preserves the other free coordinates" ok ""
  let repeatSide := { triangle with constraints := triangle.constraints ++ [.distance 0 1 5] }
  let conflict := { triangle with constraints := triangle.constraints ++ [.distance 0 1 7] }
  let ok := match Numeric.solve repeatSide y, Numeric.solve conflict y with
    | .ok r, .ok c => r.usable && r.redundant == [5] && r.freedom == 0 &&
      !c.usable && c.conflicting == [2, 5]
    | _, _ => false
  test "sketch fit: the duplicate and conflicting distances are named" ok ""
  test "sketch fit: missing or nonfinite inputs fail"
    ((Numeric.solve triangle #[]).toOption.isNone &&
      (Numeric.solve triangle (y.set! 2 (0 / 0))).toOption.isNone) ""

end LeanTests.SketchDrag
