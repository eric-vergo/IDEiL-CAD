/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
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

/-- A missing pair cannot justify an overlap claim. The name must stay on one line. -/
def checkOverlap : IO Unit := do
  let rows : Array BodyRow :=
    #[{ name := "block" }, { name := "vase, blue", inFloats := true }, { name := "cap" }]
  let notice := "Overlap was not checked for \"vase, blue\"."
  let apart := bodiesText rows (.apart .exact)
  unless apart.contains notice && !apart.contains "may overlap" do throw (IO.userError apart)
  let collision := Meets.of [{ one := "block", other := "cap" }] .exact
  unless (bodiesText rows collision).contains notice &&
      collision.warning?.any (·.contains "block and cap overlap") do
    throw (IO.userError "lost a known overlap or included the loft")
  if (bodiesText #[] (.apart .exact)).contains notice then
    throw (IO.userError "unexpected overlap notice")

/-- Check the labels in single and mixed parts. -/
def main : IO Unit := do
  checkDecimals
  checkOverlap
