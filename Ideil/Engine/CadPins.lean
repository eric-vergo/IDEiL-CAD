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

private def inputs := include_str "../../.lake/build/cad-inputs.txt"

private def collect (build tc : FilePath) : IO (Array Pin) := do
  let mut names := #["tool/bin/lean", "tool/bin/lake", "bin/cad-measure"]
  names := names ++ (inputs.splitOn "\n").toArray
  names := names.qsort (· < ·)
  let signed ← (build / "cad-final" / "plugins.receipt").pathExists
  let paths := names.map fun n =>
    if n.startsWith "tool/" then tc / (n.drop 5).toString
    else if signed && n.startsWith "lib/" then build / "cad-final" / (n.drop 4).toString
    else build / n
  let some sums ← Ideil.Kernel.BuildHash.sha256Files paths
    | throw <| IO.userError "missing CAD build hashes"
  let mut pins := #[]
  for n in names, f in paths, h in sums do
    pins := pins.push (n, (← f.metadata).byteSize.toNat, h)
  return pins

/-- The protected file list as an array of distribution-relative paths and digests. -/
syntax (name := cadHostFilesTerm) "cad_host_files%" : term

private def buildFiles (file : String) : IO (Array Pin) := do
  let some dir := (FilePath.mk file).parent | throw (IO.userError "missing source directory")
  let some tc := (← IO.appPath).parent.bind (·.parent) | throw (IO.userError "missing toolchain")
  let build ← IO.FS.realPath (dir / ".." / ".." / ".lake" / "build")
  collect build tc

/-- Compute the protected file list in the toolchain that builds the host. -/
@[term_elab cadHostFilesTerm] def elabCadHostFiles : TermElab := fun _ _ => do
  return toExpr (← buildFiles (← getFileName))

/-- The exact files of this build. No workspace path supplies a pin. -/
def files : Array Pin := cad_host_files%

end Ideil.Engine.CadPins
