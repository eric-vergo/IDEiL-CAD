/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import CadView.Cad.Dispatch

/-!
# The `#cad` command

An ordinary import supplies the elaborator without host permission. A protected host
installs its callback before processing any project options and imports. The command
never selects a host or a measuring program from project input.
-/

namespace CadView.Cad

open Lean Elab Command

initialize
  let entries := (← commandElabAttribute.tableRef.get).findD `CadView.Cad.cad []
  if entries.isEmpty then
    commandElabAttribute.addBuiltin `CadView.Cad.cad `CadView.Cad.elabCad elabCad
  else
    unless entries.length == 1 && entries.all (·.isBuiltin) do
      throw (IO.userError "Duplicate CAD command registration")

end CadView.Cad
