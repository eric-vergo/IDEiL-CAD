/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView
import Lake

/-!
# Proofs that Lean's kernel did not check

A declaration admitted while `debug.skipKernelTC` is set, or added by a metaprogram without the
kernel's check, rests on the three standard axioms and can still be false. Compiled code relies on
proofs, and the compiler on the equation of a `@[csimp]` lemma, without checking them, so before it
evaluates a term `#cad` has Lean's kernel check again every declaration that the term relies on
outside leancad and Lean's own library, and it evaluates no term whose reach holds one that the
kernel does not accept: a lemma that puts other code in a definition's place, also one two theorems
above the false one and one on a function of leancad; an index read past the end of an array; the
proof written in the term; a theorem that a metaprogram adds. The same recipes with true proofs,
admitted the same way, keep "exact, not proved". Last, an opaque constant of a module of the
toolchain that is not on the list of Lean's own library is approximate.
-/

open LeanKernel Solid

set_option debug.skipKernelTC true in
/-- A false statement, admitted without the kernel's check. -/
theorem oneIsTwo : (1 : Nat) = 2 := by decide +kernel

/-- The identity on naturals. -/
def same (x : Nat) : Nat := x

/-- One more than its argument. -/
def next (x : Nat) : Nat := x + 1

/-- A false lemma of the form of a `@[csimp]` lemma, from the unchecked theorem. -/
theorem same_eq_next : @same = @next := absurd oneIsTwo (by decide)

section

attribute [local csimp] same_eq_next

/-- One as its value, two as the code compiled under the lemma. -/
def bentSize : Rat := same 1

end

-- the lemma acted on a definition compiled before
#cad block (vec 0 0 0) (vec (Surd.ofRat bentSize) 1 1)

/-- The false statement again, two theorems below the lemma. -/
theorem oneIsTwoAgain : (1 : Nat) = 2 := oneIsTwo

/-- Another false statement that follows from it. -/
theorem twoIsThree : (2 : Nat) = 3 := by have := oneIsTwoAgain; omega

/-- The false lemma again, from the theorem two below it. -/
theorem same_eq_next_deep : @same = @next := absurd twoIsThree (by decide)

section

attribute [local csimp] same_eq_next_deep

/-- One as its value, two as the code compiled under the lemma. -/
def bentDeep : Rat := same 1

end

#cad block (vec 0 0 0) (vec (Surd.ofRat bentDeep) 1 1)

set_option debug.skipKernelTC true in
/-- A false bound, admitted without the kernel's check. -/
theorem fiveLtTwo : (5 : Nat) < 2 := by decide +kernel

/-- Two sizes. -/
def sizes : Array Rat := #[1 / 3, 1 / 2]

/-- A false bound on the number of sizes. -/
theorem five_lt_size : 5 < sizes.size := by have := fiveLtTwo; simp [sizes]; omega

/-- A size read past the end of `sizes`, without a check. -/
def pastEnd : Rat := sizes[5]'five_lt_size

#cad block (vec 0 0 0) (vec (Surd.ofRat pastEnd) 1 1)

-- the proof written in the term, admitted without the kernel's check
set_option debug.skipKernelTC true in
#cad block (vec 0 0 0) (vec (Surd.ofRat (#[(1 : Rat) / 3, 1 / 2][5]'(by decide +kernel))) 1 1)

/-- A block of side two from its corners. -/
def wideBlock (a _b : P3) : Solid := block a (vec 2 2 2)

/-- A false lemma that puts `wideBlock` in the place of leancad's `block`. -/
theorem block_eq_wide : @block = @wideBlock := absurd oneIsTwo (by decide)

section

attribute [local csimp] block_eq_wide

-- a lemma on a function of leancad that the term names
#cad block (vec 0 0 0) (vec 1 1 1)

end

open Lean in
run_cmd Lean.Elab.Command.liftCoreM do
  let ty ← Meta.MetaM.run' (Meta.mkAppM ``LT.lt #[mkNatLit 5, mkNatLit 2])
  let decl := Declaration.thmDecl
    { name := `fiveLtTwoAdded, levelParams := [], type := ty, value := mkConst ``True.intro }
  match (← getEnv).addDeclCore 0 0 decl none (doCheck := false) with
  | .ok env => setEnv env
  | .error _ => throwError "the theorem could not be added"

/-- A false bound from the theorem that the metaprogram added. -/
theorem five_lt_added : 5 < sizes.size := by have := fiveLtTwoAdded; simp [sizes]; omega

/-- A size read past the end of `sizes` on the strength of the added theorem. -/
def pastEndAdded : Rat := sizes[5]'five_lt_added

#cad block (vec 0 0 0) (vec (Surd.ofRat pastEndAdded) 1 1)

/-! ### The same recipes with true proofs -/

set_option debug.skipKernelTC true in
/-- A true statement, admitted without the kernel's check. -/
theorem oneIsOne : (1 : Nat) = 1 := by decide +kernel

/-- The identity on naturals, again. -/
def alike (x : Nat) : Nat := x

/-- The identity on naturals, under another name. -/
def alsoAlike (x : Nat) : Nat := x

/-- A true lemma of the form of a `@[csimp]` lemma, from the theorem admitted without the check. -/
theorem alike_eq : @alike = @alsoAlike := by have := oneIsOne; rfl

section

attribute [local csimp] alike_eq

/-- One, also as the code compiled under the lemma. -/
def keptSize : Rat := alike 1

end

#cad block (vec 0 0 0) (vec (Surd.ofRat keptSize) 1 1)

set_option debug.skipKernelTC true in
/-- A true bound, admitted without the kernel's check. -/
theorem oneLtTwo : (1 : Nat) < 2 := by decide +kernel

/-- A true bound on the number of sizes. -/
theorem one_lt_size : 1 < sizes.size := by have := oneLtTwo; simp [sizes]

/-- The second size, read without a check. -/
def lastSize : Rat := sizes[1]'one_lt_size

#cad block (vec 0 0 0) (vec (Surd.ofRat lastSize) 1 1)

set_option debug.skipKernelTC true in
#cad block (vec 0 0 0) (vec (Surd.ofRat (#[(1 : Rat) / 3, 1 / 2][1]'(by decide +kernel))) 1 1)

/-! ### A module of the toolchain outside Lean's own library -/

-- an opaque constant of Lake, which is scanned like a module of the project
#cad block (vec 0 0 0) (vec (Surd.ofRat (Lake.DSL.dummyDir.toString.length + 1 : Nat)) 1 1)
