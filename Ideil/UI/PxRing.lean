/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.View

/-!
# A ring of commands in pixels

The open ring of a CAD view (`State.ring`), over the solid and all other marks.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.UI

open Ideil.Term

namespace PxRing

/-- What the layer draws over the picture of the active tab's CAD view, in window points. -/
def ops (_s : State) (_l : Layout) : Array ChromeOp := #[]

/-- The masks of the ring's icons. -/
def formulaMasks (_s : State) (_l : Layout) : Array FormulaDraw := #[]

end PxRing

end Ideil.UI
