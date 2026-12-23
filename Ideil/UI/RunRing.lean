/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.CadLayer

/-!
# Rings of commands: the pointer, the keys and the commands

A press that may open a ring belongs to this layer until its release (`Cad.Layer.ring`). The ring
itself is `State.ring`.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.UI

open Ideil.Term

namespace State

/-- The mouse of the ring layer; `run` runs a command. `none` means that the event is not for a
ring. -/
def ringMouse (_run : Command → State → State × Array Cmd) (_s : State) (_a : Cad.At)
    (_m : Mouse) : Option (State × Array Cmd) := none

/-- The keys of an open ring; `run` runs a command. `none` means that the key is not for a ring. -/
def ringKey (_run : Command → State → State × Array Cmd) (_s : State) (_k : Key) :
    Option (State × Array Cmd) := none

/-- The rings after time passed: `update` runs it at each tick of the clock. -/
def ringTick (s : State) : State := s

/-- The time on the clock of `State.nowMs` at which `ringTick` has to run at the latest, when it has
something to do. -/
def cadWakeAt? (_s : State) : Option Nat := none

end State

namespace RunRing

/-- The commands of the rings. -/
def handle (_c : Command) (_s : State) : Option (State × Array Cmd) := none

end RunRing

end Ideil.UI
