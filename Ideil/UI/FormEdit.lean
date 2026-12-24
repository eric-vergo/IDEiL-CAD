/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Core.CadOps
import Ideil.UI.State
import Ideil.UI.FormOp

/-!
# The change that the answer of a form asks for

OK and the preview of a form ask the writer of the features for the same change
(`State.writeFeature`). `State.formEdit` is the one place that makes it from the values of the
form.

## References

* `docs/design/form.md`: the form.
* `docs/design/cad-features.md`: the writer of the features.
-/

namespace Ideil.UI

open Ideil.Core

/-- The change of the features that the answer `a` asks for, or why there is none, in a sentence.
A form about a definition changes it. Another one makes a new feature after the one that it
changes, or after the last one when it changes none. -/
def State.formEdit (_ : State) (a : Form.Answer) : Except String Cad.FeatureEdit := do
  let some vs := a.values? | throw "The form was cancelled."
  let some op := Cad.Ops.find? a.op | throw s!"No writer takes the form {a.op}."
  let make ← op.make (Form.opValues vs)
  return match a.target? with
    | some d => .change d make
    | none => .insert make "" make.input .one

end Ideil.UI
