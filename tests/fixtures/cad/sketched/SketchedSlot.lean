/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Sketch
import SketchSamples.Slot
import CadView

/-!
# A solid that the sketcher makes

The slot of the sketcher's samples, solved and extruded two high: its values are exact, not
proved. The sketcher's modules are looked into as a project's own.
-/

open LeanKernel Sketch.Build SketchSamples

/-- The slot, two high, or a refused part when the sketch does not solve. -/
def slotSolid : Solid := match slot.solve with
  | .ok sol => match sol.extrude 0 2 with
    | .ok s => s
    | .error _ => Solid.refused default
  | .error _ => Solid.refused default

#cad slotSolid
