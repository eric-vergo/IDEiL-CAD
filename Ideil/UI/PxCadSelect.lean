/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.View

/-!
# The selection of a CAD view in pixels

The selected parts over the picture of the CPU, and the words beside the pointer. The 3D pass draws
its own marks (`PxCad.GpuView.marks`).

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.UI

open Ideil.Term

namespace PxCadSelect

/-- What the layer draws over the picture of the active tab's CAD view, in window points. -/
def ops (_s : State) (_l : Layout) : Array ChromeOp := #[]

end PxCadSelect

end Ideil.UI
