/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

open LeanKernel Solid

/-- A corner piece: the tetrahedron with the origin and the three unit points as its corners. -/
def corner : Res Solid := feature do return hull [vec 0 0 0, vec 1 0 0, vec 0 1 0, vec 0 0 1]

#cad corner
