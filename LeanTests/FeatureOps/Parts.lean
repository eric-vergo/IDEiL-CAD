/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanTests.FeatureOps.World

/-!
# A part made by clicks

Units of `LeanTests/StubUnits.lean` with the checks of `LeanTests.FeatureOps.World`.
-/

namespace LeanTests.FeatureOps

open LeanTests.Support (Check)

/-- A part from its first solid to its last undo. -/
def parts (check : Check) : IO Unit :=
  LeanTests.Support.inHeader check "feature ops" failures

/-- The words of steps that do nothing. -/
def idle (check : Check) : IO Unit :=
  LeanTests.Support.inHeader check "feature ops, idle steps" idleFailures

end LeanTests.FeatureOps
