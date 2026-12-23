/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView
import Lake

/-!
# Proofs that Lean's kernel did not check

A declaration admitted while `debug.skipKernelTC` is set, or added without the kernel's check, can
be false on the three standard axioms; compiled code relies on proofs, and the compiler on csimp
lemmas, unchecked. So `#cad` has the kernel check again every declaration that a term relies on
outside leancad and Lean's own library and evaluates no term whose reach holds one it refuses: a
false csimp lemma, two theorems above the false one, on leancad's `block`; a read past the end of
an array, in the term too; a theorem that a metaprogram adds; unsafe code behind `implemented_by`,
also a body under the compiler's name; a cycle; a missing name; more than `cad.kernelBudget`. The
same recipes with true proofs keep "exact, not proved", and the body of a `partial` definition is
checked as a safe definition. An opaque constant of Lake, a module of the toolchain off the list
of Lean's own library, is approximate.
-/

open LeanKernel Solid set_option cad.bounds false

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

/-! ### Unsafe code that `implemented_by` names

The kernel checks unsafe code without the rules that keep a proof true: a definition defined through
itself, or a type that is not positive, proves a false bound with the three standard axioms. A body
that compiled code runs in a constant's place is checked as a safe definition instead. -/

/-- Two sizes, read by unsafe code. -/
def unsafeSizes : Array Rat := #[1 / 3, 1 / 2]

/-- A false bound, from an unsafe definition defined through itself. -/
unsafe def bogusBound : 5 < unsafeSizes.size := bogusBound

/-- The sixth of two sizes, on the strength of `bogusBound`. -/
unsafe def readSelfImpl (_ : Unit) : Rat := unsafeSizes[5]'bogusBound

/-- A third in Lean's logic; compiled code runs `readSelfImpl`. -/
@[implemented_by readSelfImpl] def readSelf (_ : Unit) : Rat := 1 / 3

#cad block (vec 0 0 0) (vec (Surd.ofRat (readSelf ())) 1 1)

/-- A type that is not positive. -/
unsafe inductive NotPositive
  | mk : (NotPositive → False) → NotPositive

/-- Applies a value of `NotPositive` to itself. -/
unsafe def selfApply : NotPositive → False := fun b => match b with | .mk f => f b

/-- A proof of `False` from `NotPositive`, without a definition defined through itself. -/
unsafe def notPositiveFalse : False := selfApply (.mk selfApply)

/-- The sixth of two sizes, on the strength of `notPositiveFalse`. -/
unsafe def readTypeImpl (_ : Unit) : Rat := unsafeSizes[5]'notPositiveFalse.elim

/-- A third in Lean's logic; compiled code runs `readTypeImpl`. -/
@[implemented_by readTypeImpl] def readType (_ : Unit) : Rat := 1 / 3

#cad block (vec 0 0 0) (vec (Surd.ofRat (readType ())) 1 1)

/-- The sixth of two sizes, on the strength of `bogusBound`, in a body that the file declares
under the name whose code compiled code runs in the place of `spoofed`. -/
unsafe def spoofed._unsafe_rec (_ : Unit) : Rat := unsafeSizes[5]'bogusBound

/-- A third in Lean's logic; compiled code runs `spoofed._unsafe_rec`. -/
def spoofed (_ : Unit) : Rat := 1 / 3

#cad block (vec 0 0 0) (vec (Surd.ofRat (spoofed ())) 1 1)

/-- A partial definition, whose body the kernel checks as a safe definition. -/
partial def countUp (n : Nat) : Rat := if n ≥ 3 then sizes[1]'one_lt_size else countUp (n + 1)

-- approximate (a partial definition), and evaluated
#cad block (vec 0 0 0) (vec (Surd.ofRat (countUp 0)) 1 1)

/-! ### Cycles, a missing name and the budget -/

/-- Two sizes, read on the strength of theorems that the kernel accepts none of. -/
def cycleSizes : Array Rat := #[1 / 3, 1 / 2]

open Lean in
run_cmd Lean.Elab.Command.liftCoreM do
  for (c, v) in [(`cycleA, `cycleB), (`cycleB, `cycleA), (`selfCycle, `selfCycle),
      (`missingRef, `nowhereDeclared)] do
    match (← getEnv).addDeclCore 0 0
        (.thmDecl { name := c, levelParams := [], type := mkConst ``False, value := mkConst v })
        none (doCheck := false) with
    | .ok env => setEnv env
    | .error _ => throwError "{c} was not added"

/-- A size read past the end on the strength of a cycle of two theorems. -/
def pastEndCycle : Rat := cycleSizes[5]'cycleA.elim

#cad block (vec 0 0 0) (vec (Surd.ofRat pastEndCycle) 1 1)

/-- A size read past the end on the strength of a theorem defined through itself. -/
def pastEndSelf : Rat := cycleSizes[4]'selfCycle.elim

#cad block (vec 0 0 0) (vec (Surd.ofRat pastEndSelf) 1 1)

/-- A size read past the end on the strength of a theorem that names what no one declared. -/
def pastEndMissing : Rat := cycleSizes[3]'missingRef.elim

#cad block (vec 0 0 0) (vec (Surd.ofRat pastEndMissing) 1 1)

-- the reach of `lastSize` holds more declarations than two
set_option cad.kernelBudget 2 in
#cad block (vec 0 0 0) (vec (Surd.ofRat lastSize) 1 1)

set_option cad.kernelBudget 8 in
#cad block (vec 0 0 0) (vec (Surd.ofRat lastSize) 1 1)

-- the term's own definition alone, one declaration
set_option cad.kernelBudget 0 in
#cad block (vec 0 0 0) (vec 1 1 1)

/-! ### A declaration that the kernel refused, with its error not shown -/

set_option linter.defProp false in
/-- Unsafe code defined through itself, which proves `False`. -/
unsafe def unsafeFalse : False := unsafeFalse

-- the kernel refuses the declaration; Lean keeps it for the elaborator and an axiom for the kernel
#guard_msgs (drop error) in
set_option linter.defProp false in
/-- `False`, from unsafe code, which the kernel refuses. -/
def refusedFalse : False := unsafeFalse

/-- Three sizes. -/
def threeSizes : Array Rat := #[1, 2, 3, 4, 5, 6].pop.pop.pop

#cad block (vec 0 0 0) (vec (Surd.ofRat (threeSizes[4]'refusedFalse.elim)) 1 1)
