/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/

/-!
# A module of a project built with the kernel's check turned off for one theorem

A false bound admitted while `debug.skipKernelTC` was set, a size read past the end of an array on
its strength, and a size read within the array on a true bound.
-/

set_option debug.skipKernelTC true in
/-- A false bound, admitted without the kernel's check. -/
theorem importedFiveLtTwo : (5 : Nat) < 2 := by decide +kernel

/-- Two sizes. -/
def importedSizes : Array Rat := #[1 / 3, 1 / 2]

/-- A false bound on the number of sizes. -/
theorem importedFiveLt : 5 < importedSizes.size := by
  have := importedFiveLtTwo
  simp [importedSizes]
  omega

/-- A size read past the end of `importedSizes`, without a check. -/
def importedPastEnd : Rat := importedSizes[5]'importedFiveLt

/-- A true bound on the number of sizes. -/
theorem importedOneLt : 1 < importedSizes.size := by simp [importedSizes]

/-- The second size, read without a check. -/
def importedLast : Rat := importedSizes[1]'importedOneLt
