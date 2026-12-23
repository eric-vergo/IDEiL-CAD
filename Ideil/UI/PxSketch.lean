/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.View

/-!
# A sketch in pixels

The entities of the sketch shown (`Cad.SketchPane`), in the plane of the camera.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.UI

open Ideil.Term

namespace PxSketch

/-- What the layer draws over the picture of the active tab's CAD view, in window points. -/
def ops (_s : State) (_l : Layout) : Array ChromeOp := #[]

end PxSketch

end Ideil.UI
