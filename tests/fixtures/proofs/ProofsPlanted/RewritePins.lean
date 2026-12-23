/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/

/-!
# Rewrites of compiled code outside the module that may have them

Planted for the proofs check's self-test: a true `csimp` lemma, one about a function of Lean's
library, and one that rests on an axiom. None is on the list of allowed rewrites, and the check must
refuse each. The self-test then judges them with a list that has them, to see that each other rule
of the list refuses by itself (`ProofsCheck.rewriteSelftest`).
-/

namespace ProofsPlanted.RewritePins

/-- Twice `n`. -/
def twice (n : Nat) : Nat := n + n

/-- Twice `n`, as a product. -/
def twiceFast (n : Nat) : Nat := 2 * n

/-- A true rewrite of a function of this file. -/
@[csimp] theorem twice_eq : @twice = @twiceFast := by
  funext n; simp only [twice, twiceFast]; omega

/-- The sum of two numbers. -/
def addAgain (a b : Nat) : Nat := a + b

/-- A true rewrite of a function of Lean's library. -/
@[csimp] theorem add_eq : @Nat.add = @addAgain := rfl

/-- A number. -/
def assumed (n : Nat) : Nat := n

/-- The next number. -/
def assumedFast (n : Nat) : Nat := n + 1

/-- A false equality, assumed. -/
axiom assumed_same : ∀ n, assumed n = assumedFast n

/-- A rewrite that rests on the axiom above. -/
@[csimp] theorem assumed_eq : @assumed = @assumedFast := funext assumed_same

end ProofsPlanted.RewritePins
