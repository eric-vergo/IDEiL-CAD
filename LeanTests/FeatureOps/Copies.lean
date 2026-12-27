/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanTests.FeatureOps.World

/-!
# Copies and the order of a part, by clicks

Units of `LeanTests/StubUnits.lean` with the checks of `LeanTests.FeatureOps.World`.
-/

namespace LeanTests.FeatureOps

open LeanTests.Support (Check)

/-- Copies, the order of the rows, and rows that are dragged. -/
def copies (check : Check) : IO Unit :=
  LeanTests.Support.inHeader check "feature ops, copies" copyFailures

end LeanTests.FeatureOps
