/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/

/-!
# A module of a project, rebuilt

The same values as the first version, but `bentSize` and `bentSame` are compiled while a lemma
that rests on `sorry` is in force, so their code inverts where their values do not.
-/

/-- The identity on numbers. -/
def same (x : Rat) : Rat := x

/-- A false lemma that makes the compiler run `Rat.inv` in the place of `same`. -/
theorem same_eq_inv : @same = @Rat.inv := sorry

section

attribute [local csimp] same_eq_inv

/-- Two as its value, a half as its compiled code. -/
def bentSize : Rat := same 2

/-- The identity on numbers as its value, the inverse as its compiled code. -/
def bentSame (x : Rat) : Rat := same x

end
