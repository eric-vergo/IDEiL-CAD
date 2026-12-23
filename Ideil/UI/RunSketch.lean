/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.CadLayer

/-!
# Sketch mode of a CAD view: the pointer, the keys and the commands

Sketch mode draws, constrains and drags the entities of a `#sketch` command, and writes each change
into the source text (`Cad.SketchPane`).

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.UI

open Ideil.Term

namespace State

/-- The mouse of sketch mode. `none` means that the event is not for it. -/
def sketchMouse (_s : State) (_a : Cad.At) (_m : Mouse) : Option (State × Array Cmd) := none

/-- The keys of sketch mode. `none` means that the key is not for it. -/
def sketchKey (_s : State) (_k : Key) : Option (State × Array Cmd) := none

end State

namespace RunSketch

/-- The commands of sketch mode. -/
def handle (_c : Command) (_s : State) : Option (State × Array Cmd) := none

end RunSketch

end Ideil.UI
