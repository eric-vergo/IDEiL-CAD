/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/

/-!
# A module of a project with a declaration that the kernel refused, its error not shown

Lean keeps the declaration that it elaborated and puts an axiom of its name into the kernel's
environment; the module is built without an error.
-/

set_option linter.defProp false in
/-- Unsafe code defined through itself, which proves `False`. -/
unsafe def importedUnsafeFalse : False := importedUnsafeFalse

#guard_msgs (drop error) in
set_option linter.defProp false in
/-- `False`, from unsafe code, which the kernel refuses. -/
def importedRefusedFalse : False := importedUnsafeFalse

/-- Three sizes. -/
def importedThreeSizes : Array Rat := #[1, 2, 3, 4, 5, 6].pop.pop.pop
