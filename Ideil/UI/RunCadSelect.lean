/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.CadLayer

/-!
# The selection of a CAD view: the pointer, the keys and the commands

The pointer lights and selects the parts of the solid shown, and the source text that made them is
marked in the editor (`Cad.Selection`, `Cad.Links`).

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.UI

open Ideil.Core Ideil.Term

namespace State

/-- The mouse of the selection. `none` means that the event is not for it. -/
def cadSelectMouse (_s : State) (_a : Cad.At) (_m : Mouse) : Option (State × Array Cmd) := none

/-- The keys of the selection. `none` means that the key is not for it. -/
def cadSelectKey (_s : State) (_k : Key) : Option (State × Array Cmd) := none

/-- The ranges of the document `src` that made what is selected in its CAD view, for the text view
to mark. None while the view is out of date. -/
def cadSpans (_s : State) (_src : System.FilePath) : Array (Pos × Pos) := #[]

end State

namespace RunCadSelect

/-- The commands of the selection. -/
def handle (_c : Command) (_s : State) : Option (State × Array Cmd) := none

end RunCadSelect

end Ideil.UI
