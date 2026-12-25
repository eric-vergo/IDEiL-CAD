/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanTests.FeatureOps.World

/-!
# Copies and the order of a part, by clicks

Checks of `LeanTests.FeatureOps.World`, which run while this module is elaborated. A failure is an
error of the build.
-/

open Lean LeanTests.FeatureOps

run_cmd do
  let bad ← copyFailures (← getEnv)
  unless bad.isEmpty do throwError String.intercalate "\n" bad.toList
