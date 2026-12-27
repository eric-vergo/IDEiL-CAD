/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanTests.FeatureOps.World

/-!
# Sketches, and bodies split by them, by clicks

Units of `LeanTests/StubUnits.lean` with the checks of `LeanTests.FeatureOps.World`.
-/

namespace LeanTests.FeatureOps

open LeanTests.Support (Check)

/-- Sketches, and bodies split by them. -/
def sketches (check : Check) : IO Unit :=
  LeanTests.Support.inHeader check "feature ops, sketches" sketchFailures

end LeanTests.FeatureOps
