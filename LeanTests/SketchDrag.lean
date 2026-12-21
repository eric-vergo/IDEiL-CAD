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
  let y := start sol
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
  let x := start sol
  let .ok fit := Numeric.solve extra x
    | return ← test "sketch fit: redundant equations" false "refused"
  test "sketch fit: all twelve extra constraints hold on the fixed board"
    (fit.usable && fit.redundant == List.range' SketchChecks.extraAt 12) ""

/-- Check a release, branch suggestions and the numeric diagnostics. -/
def run (test : Check) : IO Unit := do
  board test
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
  let tiny : Sketch := ⟨[.point "A", .point "B", .point "C"], [], [.left 2 0 1]⟩
  let result := branch tiny (layout tiny) #[0, 0, 1e-10, 0, 0, -1]
  test "sketch drag: a vanishing reference direction cannot decide the side"
    (result.changes.isEmpty && result.uncertain == [0]) ""
  let edited := { triangle with constraints := triangle.constraints.set 2 (.distance 0 1 6) }
  let ok := match preview edited y, release edited with
    | .ok p, .ok sol => p.visible.usable && close p.visible.values (start sol) &&
      sol.values.point? 1 == some (6, 0)
    | _, _ => false
  test "sketch drag: changing a dimension previews and releases the new exact position" ok ""
  let free : Sketch := ⟨[.point "A", .point "B", .point "C", .line "AB" 0 1],
    [.horizontal 3], []⟩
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
