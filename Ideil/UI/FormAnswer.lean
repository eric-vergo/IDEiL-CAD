/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.CadPrint
import Ideil.UI.FormEdit
import Ideil.UI.RunFeature

/-!
# What becomes of the answer of a form

The one place that gets the answer of every form. The answer of an operation of the table becomes a
change of the document (`State.formEdit`), which the writer of the source makes as one undo step
(`State.writeFeature`). The answer of Export STEP and that of Export for Printing ask the CAD worker
for the files (`State.startPrint`). A form of anything else writes nothing.

## References

* `docs/design/form.md`: the form.
-/

namespace Ideil.UI.State

/-- Takes the answer `a` of a form, which is kept in `State.formAnswer?`. The number is that of the
change of the document that was asked for (`Cad.Writing.serial`), or that of the files of an export
(`Cad.Pane.printing`), and `none` when there is none to wait for. An error is a sentence for the
form, and then nothing was asked for. -/
def formAnswered (s : State) (a : Form.Answer) :
    Except String (State × Array Cmd × Option Nat) := do
  let kept := { s with formAnswer? := some a }
  if a.values?.isNone then return (kept, #[], none)
  if a.op == CadPrint.formOp || a.op == CadPrint.stepOp then
    let (s, serial) ← kept.startPrint a
    return (s, #[.redraw], some serial)
  if (Core.Cad.Ops.find? a.op).isNone then
    let (s, c) := kept.say "Nothing was written: no writer takes this form"
    return (s, c, none)
  let edit ← s.formEdit a
  if let some why := s.featureRefusal? a.src then throw why
  let (s, c) := kept.writeFeature a.src edit
  return (s, c, (s.cadPane? a.src).bind (·.writing?) |>.map (·.serial))

end Ideil.UI.State
