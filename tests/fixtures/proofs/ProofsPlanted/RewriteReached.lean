/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanKernel.Quick

/-!
# A theorem about a function that an allowed rewrite replaces

Planted for the proofs check's self-test: a true theorem whose statement reaches
`LeanKernel.Quick.ratLe`, which compiled code replaces by a lemma on the list of allowed rewrites. The
check must refuse the theorem.
-/

namespace ProofsPlanted.RewriteReached

/-- Whether `a` is at most `b`. -/
def le (a b : Rat) : Bool := LeanKernel.Quick.ratLe a b

/-- Every rational is at most itself. -/
theorem le_refl (a : Rat) : le a a = true := (LeanKernel.Quick.ratLe_iff a a).2 Rat.le_refl

end ProofsPlanted.RewriteReached
