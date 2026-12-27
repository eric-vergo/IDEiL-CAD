/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Codex (OpenAI)
-/
import CadView.Cad.SeveralReport

/-! # What can be read from a single line of a CAD report -/

open LeanKernel CadView.Cad

/-- Exact expressions stand on their own. Only a rounded decimal needs the approximation sign. -/
def checkDecimals : IO Unit := do
  let rat (q : Rat) := Val.ofSurd (.ofRat q)
  for (v, want) in [(rat (1/3), "1/3, exact, not proved (≈ 0.333333)"),
      (4 * Val.pi, "4·π, exact, not proved (≈ 12.566371)"),
      (rat (-1/2), "-1/2 = -0.500000, exact, not proved"),
      (rat (1/1000000), "1/1000000 = 0.000001, exact, not proved"),
      (rat (1/1000001), "1/1000001, exact, not proved (≈ 0.000001)"),
      (Val.ofSurd (.sqrtRat 2), "√2, exact, not proved (≈ 1.414214)"),
      (rat (1/2), "1/2 = 0.500000, exact, not proved"), (rat 2, "2, exact, not proved"),
      (rat (1/10000000), "1/10000000, exact, not proved")] do
    let text := valueText .exact (.of v)
    unless text == want do throw (IO.userError s!"expected {want}, got {text}")

  let weak := valueText .approximate (.of (rat (1/2)))
  unless weak == "about 0.500000, approximate" do throw (IO.userError weak)

/-- Check an ordinary fraction and the boundary cases. -/
def main : IO Unit := checkDecimals
