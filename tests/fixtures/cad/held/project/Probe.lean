/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/

/-!
# A definition under a name of the app's own package

The module of a package named as the app's own. Its `String.displayWidth` is compiled under the
symbol that the app's programs hold for their own function of that name.
-/

/-- One more than the length, never inlined. -/
@[noinline] def String.displayWidth (s : String) : Nat := s.length + 1

/-- Three in Lean's logic. -/
def widthSize : Nat := "ab".displayWidth
