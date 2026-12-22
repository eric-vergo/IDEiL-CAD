/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import CadView.Cad.MeasurePin
import Ideil.Engine.CadPins
import Ideil.Engine.RuntimePins

/-!
# The compiled CAD identities

Read the literals from the built modules without starting an editor, a project, or a CAD plugin.
The delivery check compares the complete records and their order with the files it stages.
-/

open Lean Ideil.Engine

/-- Print the helper record followed by the host's ordered identity input. -/
def main : IO Unit := do
  let runtime := SharedRuntime.buildPins.map fun p => (p.name, p.bytes, p.sha256)
  IO.println (toJson CadView.Cad.Measure.programIdentity).compress
  IO.println (toJson (CadPins.files ++ runtime)).compress
