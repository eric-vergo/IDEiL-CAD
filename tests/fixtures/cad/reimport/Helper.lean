/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/

/-!
# A module of a project, first version

Sizes whose compiled code computes their values.
-/

/-- The identity on numbers. -/
def same (x : Rat) : Rat := x

/-- Two. -/
def bentSize : Rat := same 2

/-- The identity on numbers, through `same`. -/
def bentSame (x : Rat) : Rat := same x
