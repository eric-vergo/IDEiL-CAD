/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/

/-!
# A module of a project with declarations exported under a symbol

A definition exported under the symbol of a function of Lean's own library, a size that uses it,
and a constant exported under the symbol that Lean gives the code of `victimSize`, a definition of
a file that imports this module.
-/

/-- One more than its argument, exported under the symbol of a function of Lean's own library. -/
@[export l_Nat_nextPowerOfTwo] def importedOneMore (n : Nat) : Nat := n + 1

/-- Six in Lean's logic, eight in the code that the process holds under the symbol. -/
def importedSize : Rat := importedOneMore 5

/-- Ninety, exported under the symbol of the code of `victimSize`. -/
@[export l_victimSize] def importedNinety : Rat := 90
