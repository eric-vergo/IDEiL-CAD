/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

/-!
# Values, labels, refusals and links of `#cad`

What a user sees for each kind of solid: an exact closed form, approximate values with the reason
at the part that made them so, a refusal at the refused part (in a term over several lines, after
text that is not ASCII), a failure of the boundary at the whole term, an operation's result, and
theorems linked to a solid or refused by the link check.
-/

open LeanKernel Solid

/-- The unit cube with a ball of radius 1 about its corner. -/
def cubeAndBall : Solid := block (vec 0 0 0) (vec 1 1 1) ∪ ball (vec 0 0 0) 1

#cad cubeAndBall

-- Ünïcödé text, 𝔸𝔹, before the refused part on the next line
#cad block (vec 0 0 0) (vec 2 2 2) \
  (ball (vec 1 1 1) (1 / 2) ∪ /- 𝔸 -/ cylinder (vec 0 0 0) (vec 0 0 0) 1)

/-- A part with a ball of no radius inside its definition. -/
def badPart : Solid := block (vec 0 0 0) (vec 1 1 1) ∪ ball (vec 0 0 0) 0

#cad badPart ∩ block (vec 0 0 0) (vec 1 1 1)

#cad frustum (vec 0 0 (-2)) (vec 0 0 2) 1 (1 / 2) ∪
  frustum (vec (-2) (1 / 4) 0) (vec 2 (1 / 4) 0) 1 (1 / 2)

#cad (block (vec 0 0 0) (vec 1 1 1)).moved (vec 1 0 0)

/-- Two rings, each through the hole of the other. -/
def rings : Solid :=
  ring (vec 0 0 0) (vec 0 0 1) 2 (1 / 2) ∪ ring (vec 2 0 0) (vec 0 1 0) 2 (1 / 2)

#cad rings

#cad (2 : Nat)

@[cad_proves cubeAndBall]
theorem cubeAndBall_holds_corner : cubeAndBall.holds (vec 1 1 1) = true := by
  decide +kernel

@[cad_proves cubeAndBall]
theorem cubeAndBall_unproved : cubeAndBall.holds (vec 2 2 2) = true := by
  sorry

@[cad_proves cubeAndBall]
theorem cubeAndBall_compiled : cubeAndBall.holds (vec 0 0 0) = true := by
  native_decide

@[cad_proves cubeAndBall]
theorem not_about_it : (1 : Nat) + 1 = 2 := rfl

@[cad_proves cubeAndBall]
theorem about_the_rings : rings = rings := rfl

@[cad_proves cubeAndBall]
def notATheorem : Nat := 1

#cad cubeAndBall

open Lean in
#eval show CoreM Unit from do
  let text := (← getFileMap).source.toUTF8
  let env ← getEnv
  for r in CadView.Cad.records env do
    let term := String.fromUTF8! (text.extract r.start r.stop)
    IO.println s!"record: {term.length} characters, result {r.result}, held {env.contains r.decl}"

/-!
Each sign of floating point that the boundary can show: an edge whose ends leancad knows only
approximately (one warning on a part of the term, one on the whole), an end of an edge on fewer
than three surfaces, and a pair of surfaces whose crossing leancad traces (on the part that holds
them). Traced edges come next: leancad builds them but does not measure a solid that has them, so
their check is shown on the boundary itself. Last, a term that reaches more constants than the scan
looks through.
-/

-- the ends of the edges where the cylinder meets each ball are known only approximately
#cad cylinder (vec 0 0 (-3)) (vec 0 0 3) 1 ∩ ball (vec (1 / 2) 0 0) 1 ∩ ball (vec 0 (1 / 2) 0) 1

-- the curve where the ball meets the cylinder is split at points on these two surfaces only
#cad ball (vec (1 / 2) 0 0) 1 ∩ cylinder (vec 0 0 (-3)) (vec 0 0 3) 1

#cad block (vec 5 5 5) (vec 6 6 6) ∪ rings

/-- A ring cut by an inclined plane through its centre: two edges on traced curves. -/
def cutRing : Solid := ring (vec 0 0 0) (vec 0 0 1) 2 (1 / 2) ∩ halfSpace (vec 1 0 1) 0

#cad cutRing

open CadView.Cad in
#eval match Brep.make cutRing with
  | .ok b => (kernelWord b).inexact.toList.map fun
    | Inexact.traced .. => "traced" | Inexact.tips .. => "tips" | Inexact.tracer .. => "tracer"
    | Inexact.vertex .. => "vertex"
  | .error e => [e]

set_option cad.scanBudget 3 in
#cad cubeAndBall
