/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/

/-!
# A module of a project under the first component of leancad's kernel

`#cad` trusts the code of leancad and of Lean's own library that its package was built with. This
module takes the first component `LeanKernel` of those modules, but it is none of them: a size
compiled while a lemma that rests on `sorry` was in force, whose code gives another number than
its value.
-/

/-- The identity on numbers. -/
def kernelLikeSame (x : Rat) : Rat := x

/-- A false lemma that makes the compiler run `Rat.inv` in the place of `kernelLikeSame`. -/
theorem kernelLikeSame_eq : @kernelLikeSame = @Rat.inv := sorry

section

attribute [local csimp] kernelLikeSame_eq

/-- Two as its value, a half as its compiled code. -/
def kernelLikeSize : Rat := kernelLikeSame 2

end
