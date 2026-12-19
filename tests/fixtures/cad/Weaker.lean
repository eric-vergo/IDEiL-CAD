/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView

/-!
# Each function whose use makes the label weaker

One `#cad` for each function of `CadView.Cad.weakerList`: the term names the function in a binding
that it does not use, so the solid is the same exact block each time, and the label is
"approximate" with a warning that names the function. The list is complete for the kernel: no
function of leancad that reads a boundary is left out (the `#eval` at the end prints the ones that
are, none).
-/

open LeanKernel Solid

/-- A block whose values are exact. -/
def part : Solid := block (vec 0 0 0) (vec 1 2 3)

#cad part

#cad let _ := @LeanKernel.degrees; part

#cad let _ := @LeanKernel.acosDeg; part

#cad let _ := @LeanKernel.Solid.bevelled; part

#cad let _ := @LeanKernel.Solid.bevelledEach; part

#cad let _ := @LeanKernel.Solid.bevelledTo; part

#cad let _ := @LeanKernel.Solid.blended; part

#cad let _ := @LeanKernel.Solid.filleted; part

#cad let _ := @LeanKernel.Solid.eased; part

#cad let _ := @LeanKernel.Solid.rounded; part

#cad let _ := @LeanKernel.Solid.opened; part

#cad let _ := @LeanKernel.Solid.filled; part

#cad let _ := @LeanKernel.Solid.drafted; part

#cad let _ := @LeanKernel.Solid.edited; part

#cad let _ := @LeanKernel.Solid.shell; part

#cad let _ := @LeanKernel.Solid.hollowed; part

#cad let _ := @LeanKernel.Solid.wrapped; part

#cad let _ := @LeanKernel.Solid.sharply; part

#cad let _ := @LeanKernel.Solid.grown; part

#cad let _ := @LeanKernel.Solid.grownRod; part

#cad let _ := @LeanKernel.Solid.shrunk; part

#cad let _ := @LeanKernel.Solid.Sheet.thickened; part

#cad let _ := @LeanKernel.Solid.boxed; part

#cad let _ := @LeanKernel.Solid.unite; part

/-- A part that uses a rounding function through a definition of its own. -/
def turnedPart : Res Solid := part.turned (degrees 7).1 (degrees 7).2

#cad turnedPart

open Lean in
#eval show CoreM Unit from do
  IO.println s!"uncovered: {CadView.Cad.uncoveredReaders (← getEnv)}"
