/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanTests.FeatureOps.World

/-!
# Edges and faces picked for rounds, chamfers, shells and drafts

Units of `LeanTests/StubUnits.lean` with the checks of `LeanTests.FeatureOps.World`.
-/

namespace LeanTests.FeatureOps

open LeanTests.Support (Check)

/-- Edges and faces picked for rounds, chamfers, shells and drafts. -/
def dressed (check : Check) : IO Unit :=
  LeanTests.Support.inHeader check "feature ops, edges and faces" dressFailures

/-- Parts whose edges end in a point. -/
def tips (check : Check) : IO Unit :=
  LeanTests.Support.inHeader check "feature ops, tips" tipFailures

end LeanTests.FeatureOps
