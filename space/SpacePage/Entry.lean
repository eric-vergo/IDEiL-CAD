/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean

/-!
# An entry of the page "Workspace is R^3"

The page lists theorems about the space in which a recipe of the kernel has its meaning, and the
goals that are open, under headings. An entry names a statement and says in plain words what it is.
Whether a statement is proved is not written in an entry: `axioms.lean` looks for its theorem in the
compiled library, so an entry cannot say more than the library holds.

## Main definitions

* `SpacePage.Entry`: one entry.
-/

namespace SpacePage

/-- One entry of the page. -/
structure Entry where
  /-- The theorem of `Holds` that states it in full, or, for a goal, the definition of the
  goal. -/
  name : Lean.Name
  /-- What it says, in plain words. -/
  words : String
  deriving Inhabited, Repr

/-- A heading of the page with its entries. -/
structure Section where
  /-- The heading. -/
  title : String
  /-- What is proved. -/
  theorems : Array Entry := #[]
  /-- What is not proved. -/
  goals : Array Entry := #[]
  deriving Inhabited, Repr

end SpacePage
