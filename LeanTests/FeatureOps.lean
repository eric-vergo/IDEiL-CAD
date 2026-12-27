/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanTests.FeatureForms
import LeanTests.FeatureOps.Copies
import LeanTests.FeatureOps.Dressed
import LeanTests.FeatureOps.Parts
import LeanTests.FeatureOps.Sketches
import LeanTests.KeepArguments

/-!
# A part made by clicks alone: the ribbon, the forms, the rows and the undo

Run from `LeanTests/StubUnits.lean` (alone: `IDEIL_TEST_UNITS=LeanTests.FeatureOps.run`). The
modules imported here check the forms (`LeanTests.FeatureForms`) and the text of a part, its rows
and its picture (`LeanTests.FeatureOps.World`) while they are elaborated. This one checks keys,
menus and first values in compiled code.
-/

namespace LeanTests.FeatureOps

open Lean
open Ideil Ideil.Core Ideil.Term Ideil.UI
open LeanTests.Support (Check)
open LeanTests.LoftMode (T pane text rest command within has send src)
open LeanTests.CadTree (rows selected says clickAt clickRow)

/-- The checks of keys, menus and first values. -/
def run (check : Check) : IO Unit := do
  let ops := Core.Cad.Ops.table.map fun o => Command.cadOperation o.id
  check "feature ops: every operation of the table is in the palette and in the Part menu"
    (ops.all fun c => Command.all.contains c &&
      (MenuTree.items true "Part").any fun i => i.action == .command c) ""
  check "feature ops: the terminal has no Part menu"
    (!(MenuTree.topItems false).any (·.title == "Part")) ""
  check "feature ops: an OK that waits for the check is not kept waiting"
    (Cad.Trial.okWaitMs ≤ 3000) ""
  check "feature ops: what a number field takes is said in plain words"
    (has ((Form.numberProblem? ".5").getD "") "0.5" &&
      Form.isLeanWords "Function expected at\n  65\nbut this term has type\n  ?m.30" &&
      !Form.isLeanWords "leancad does not know this radius") ""
  check "feature ops: the keys of a closed row are not those of a text"
    (KeyMap.lookupRow (.key .delete {}) == some .cadFeatureDelete &&
      KeyMap.lookup .editor (.key .delete {}) != some .cadFeatureDelete &&
      KeyMap.lookupRow (.key .up { alt := true }) == some .cadFeatureUp &&
      KeyMap.lookupRow (.key .down { alt := true }) == some .cadFeatureDown &&
      (KeyMap.guiBindingFor .cadFeatureDelete).isNone) ""

end LeanTests.FeatureOps
