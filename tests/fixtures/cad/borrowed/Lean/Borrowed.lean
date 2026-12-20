/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/

/-!
# A module of a project under the first component of Lean's own library

`#cad` trusts the code of leancad and of Lean's own library that its package was built with. This
module takes the first component `Lean` of those modules, but it is none of them: a size
compiled while a lemma that rests on `sorry` was in force, whose code gives another number than
its value.
-/

/-- The identity on numbers. -/
def leanLikeSame (x : Rat) : Rat := x

/-- A false lemma that makes the compiler run `Rat.inv` in the place of `leanLikeSame`. -/
theorem leanLikeSame_eq : @leanLikeSame = @Rat.inv := sorry

section

attribute [local csimp] leanLikeSame_eq

/-- Two as its value, a half as its compiled code. -/
def leanLikeSize : Rat := leanLikeSame 2

end
