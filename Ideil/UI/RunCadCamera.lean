/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.CadLayer

/-!
# The camera of a CAD view: the pointer and the keys

The pointer turns, moves and zooms the camera of the view (`Cad.Camera.orbit`, `Cad.Camera.pan`,
`Cad.Camera.zoomAt`).

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.UI

open Ideil.Term

namespace State

/-- The mouse of the camera. `none` means that the event does not move it. -/
def cadCameraMouse (_s : State) (_a : Cad.At) (_m : Mouse) : Option (State × Array Cmd) := none

/-- The keys of the camera. `none` means that the key does not move it. -/
def cadCameraKey (_s : State) (_k : Key) : Option (State × Array Cmd) := none

end State

end Ideil.UI
