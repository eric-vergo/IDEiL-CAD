/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import LeanTests.CadTree

/-!
# The state of the selected row and the boundaries of its bodies

The row gestures run as this module is elaborated, in the same window as `LeanTests.CadTree`.
The mark comparisons run in the stub suite (`LeanTests.CadFresh.run`).
-/

namespace LeanTests.CadFresh

open Lean Ideil Ideil.UI
open LeanTests.LoftMode (pane rest command within)
open LeanTests.CadTree (clickRow)

/-- A selected row precedes the other visible rows in the worker’s list. -/
private def priority (env : Environment) : IO Unit := do
  within (draws := true) (links := true) env CadTree.part do
    modify fun w => { w with st := (w.st.switchTab 0).1 }
    command .cadLayout
    rest
    clickRow "drilled"
    let wanted := (← pane).parts.wanted
    unless wanted[0]? == some `drilled && wanted.contains `base &&
        (wanted.filter (· == `drilled)).size == 1 do
      throw (IO.userError s!"the selected row must come first, once: {wanted}")

run_cmd priority (← getEnv)

open LeanKernel Solid
open CadView.Cad.Feature
open LeanTests.Support (Check)

/-- A body gives exactly the mark or refusal that the same solid on its own gives. -/
def run (check : Check) : IO Unit := do
  let box := block (vec 0 0 0) (vec 2 2 2)
  let bad := halfSpace (vec 1 0 0) (.ext 0 1 (-1))
  for clear in [false, true] do
    for s in [box, box.withMark .rounded, box.withMark .approximate, bad] do
      let part := s.bodies "one"
      let mark := (markOf clear (.ok s)).map (·.1)
      let row := (bodiesMarkOf clear (.ok part)).map (·.1)
      let same := match mark, row with
        | .ok a, .ok b => a == b
        | .error a, .error b => a == b
        | _, _ => false
      check "body and solid give the same mark or refusal" same ""
  check "malformed numbers are refused before using a boundary"
    ((CadView.Cad.badNumber? bad).isSome &&
      (bodiesMarkOf true (.ok (bad.bodies "one")) matches .error _)) ""

end LeanTests.CadFresh
