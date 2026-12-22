/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import Lean.Elab.Term

/-!
# The identity of the CAD measuring program

The build links the program before compiling this module. The host verifies the
complete file, including its signature, before making a private executable copy.
-/

namespace CadView.Cad.Measure

open Lean Elab Term

/-- Embed the size and the SHA-256 of the final measuring program. -/
elab "cad_measure_identity%" : term => do
  let some dir := (System.FilePath.mk (← getFileName)).parent | throwError "no CAD source"
  let root := dir / ".." / ".."
  let subdir := if ← (dir / "helper.receipt").pathExists then "cad-final" else "bin"
  let file ← IO.FS.realPath (root / ".lake" / "build" / subdir / "cad-measure")
  let bytes := (← file.metadata).byteSize.toNat
  unless bytes > 0 && bytes ≤ 64 * 1024 * 1024 do throwError "invalid CAD program size"
  let out ← IO.Process.output {
    cmd := "/usr/bin/env", args := #["-i", "/usr/bin/shasum", "-a", "256", file.toString] }
  let digest := (out.stdout.take 64).toString
  unless out.exitCode == 0 && digest.length == 64 &&
      digest.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) do
    throwError "cannot identify the CAD measuring program"
  return toExpr (bytes, digest)

/-- Required byte size and lowercase SHA-256 of the executable, with its signature. -/
def programIdentity : Nat × String := cad_measure_identity%

end CadView.Cad.Measure
