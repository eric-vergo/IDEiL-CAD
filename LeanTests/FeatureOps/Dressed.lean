/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanTests.FeatureOps.World

/-!
# Edges and faces picked for rounds, chamfers, shells and drafts

Checks of `LeanTests.FeatureOps.World`, which run while this module is elaborated. A failure is an
error of the build.
-/

open Lean LeanTests.FeatureOps

run_cmd do
  let bad ← dressFailures (← getEnv)
  unless bad.isEmpty do throwError String.intercalate "\n" bad.toList

run_cmd do
  let bad ← tipFailures (← getEnv)
  unless bad.isEmpty do throwError String.intercalate "\n" bad.toList
