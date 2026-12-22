/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Sketch
import SketchSamples.Slot
import CadView

/-!
# A solid that the sketcher makes

The slot of the sketcher's samples, solved and extruded two high. The engine suite asks Lake
whether the sketcher's modules are up to date, and then runs the verified private `lean` of the app
with them on its search path: the values are exact, not proved. Stock `lean` with the same libraries
reports approximate values, with a warning that the compiler could not confirm the origin of the CAD
command. The sketcher's modules are looked into as a project's own.
-/

open LeanKernel Sketch.Build SketchSamples

/-- The slot, two high, or a refused part when the sketch does not solve. -/
def slotSolid : Solid := match slot.solve with
  | .ok sol => match sol.extrude 0 2 with
    | .ok s => s
    | .error _ => Solid.refused default
  | .error _ => Solid.refused default

#cad slotSolid
