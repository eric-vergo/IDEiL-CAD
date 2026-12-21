/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import Lean.Elab.Term
import Ideil.Kernel.BuildHash

/-!
# Protected inputs of the CAD command

The host embeds its own record of each compiled module and program. A second
record in the command identifies the exact bytes required for measurement.
-/

namespace Ideil.Engine.CadPins

open System Lean Elab Term

/-- The distribution-relative file, byte count and SHA-256. Only the toolchain uses
the prefix `tool/`. -/
abbrev Pin := String × Nat × String

private def collect (build tc : FilePath) : IO (Array Pin) := do
  let mut names := #["tool/bin/lean", "tool/bin/lake", "bin/cad-measure",
    "lib/libleancad_LeanKernel.dylib", "lib/libcadview_CadView.dylib"]
  for pkg in #["cadview", "leancad"] do
    let root := build / "lean-libs" / pkg
    for path in ← root.walkDir do
      if path.extension == some "olean" then
        names := names.push (path.toString.drop (build.toString.length + 1)).toString
  names := names.qsort (· < ·)
  let paths := names.map fun n =>
    if n.startsWith "tool/" then tc / (n.drop 5).toString else build / n
  let some sums ← Ideil.Kernel.BuildHash.sha256Files paths
    | throw <| IO.userError "missing CAD build hashes"
  let mut pins := #[]
  for n in names, f in paths, h in sums do
    pins := pins.push (n, (← f.metadata).byteSize.toNat, h)
  return pins

/-- Compute the protected file list in the toolchain that builds the host. -/
elab "cad_host_files%" : term => do
  let some dir := (FilePath.mk (← getFileName)).parent | throwError "missing source directory"
  let some tc := (← IO.appPath).parent.bind (·.parent) | throwError "missing toolchain"
  let build ← IO.FS.realPath (dir / ".." / ".." / ".lake" / "build")
  return toExpr (← collect build tc)

/-- The exact files of this build. No workspace path supplies a pin. -/
def files : Array Pin := cad_host_files%

end Ideil.Engine.CadPins
