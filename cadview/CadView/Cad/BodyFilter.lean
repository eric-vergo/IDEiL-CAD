/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/

/-!
# The bodies that an export asks for

The one filter by which the exports for printing and for STEP choose the bodies of a part. It is in a
file of its own that imports nothing, so that what is stated about it needs no part of the command
`#cad`.

## Main definitions

* `CadView.Cad.View.exportBody`: whether an export holds a body.

## Tags

CAD, export, body
-/

namespace CadView.Cad.View

/-- The name filter for both printing and STEP. An empty selection requests the whole part. -/
def exportBody (only : Array String) (name : String) : Bool :=
  only.isEmpty || only.contains name

end CadView.Cad.View
