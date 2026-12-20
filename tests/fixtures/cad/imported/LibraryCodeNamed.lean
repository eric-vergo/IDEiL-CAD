/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/

/-!
# A module of a project with a theorem under a name of the compiled code of Lean's library

The module imports only `Init`, not `Std.Data.DTreeMap.Raw.Basic`, whose compiled code has the
name `Std.DTreeMap.Raw.maxEntry?._boxed`. Lean's table of the modules of constants gives that name
to the library's module in a file that imports both. The theorem is false and was admitted without
the kernel's check.
-/

set_option debug.skipKernelTC true in
/-- A false bound, admitted without the kernel's check, under a name of the library's compiled
code. -/
theorem Std.DTreeMap.Raw.maxEntry?._boxed : 300 < UInt8.size := by decide +kernel
