/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.State

/-!
# What becomes of the answer of a form

The one place that gets the answer of every form. A form itself writes nothing.

## References

* `docs/design/form.md`: the form.
-/

namespace Ideil.UI.State

/-- Takes the answer `a` of a form. It is kept in `State.formAnswer?`; nothing is written, and the
message line says so when values were given. -/
def formAnswered (s : State) (a : Form.Answer) : State × Array Cmd :=
  let s := { s with formAnswer? := some a }
  if a.values?.isNone then (s, #[]) else s.say "Nothing was written: no writer takes this form yet"

end Ideil.UI.State
