/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Sketch
import SketchProofs.Cutters

/-!
# The bodies of the sample `samples/SketchedCut.lean`

The sample is a cube cut about three axes by a sketch. Its definitions are read here from the
sample's own file, so the theorem is about the part that a user opens, and follows a change of its
numbers. The sample imports the CAD view, which this package does not have. The lines that only show
something (`#sketch`, `#cad`) are left out, and anything else that Lean does not take is an error.
-/

namespace SketchedCut

open Lean Elab Command Parser in
/-- `definitions_of "FILE"` elaborates a Lean file here, without its imports. The path starts at the
folder of this file. Lines that show something, which begin with `#` or `set_option`, are read as
blank. -/
elab "definitions_of " file:str : command => do
  let path := ((System.FilePath.mk (← getFileName)).parent.getD ".") / file.getString
  let shows (l : String) : Bool := l.startsWith "#" || l.startsWith "set_option"
  let lines := (← IO.FS.readFile path).splitOn "\n"
  let input := "\n".intercalate (lines.map fun l => if shows l then "" else l)
  let ctx := mkInputContext input path.toString
  let (_, start, bad) ← parseHeader ctx
  if bad.hasErrors then throwErrorAt file "the header of {path} is not read"
  let mut state := start
  repeat
    let scope ← getScope
    let names := { env := ← getEnv, options := scope.opts, currNamespace := scope.currNamespace,
                   openDecls := scope.openDecls }
    let (stx, next, msgs) := parseCommand ctx names state {}
    for m in msgs.toList do logMessage m
    if isTerminalCommand stx then break
    withReader ({ · with fileName := path.toString, fileMap := ctx.fileMap }) do
      withEnableInfoTree false (elabCommand stx)
    state := next

definitions_of "../../samples/SketchedCut.lean"

/-- The bodies that the three cuts of the sample leave divide its cube. -/
theorem aboutX_divides : aboutX.Divides cube := by split_chain

end SketchedCut
