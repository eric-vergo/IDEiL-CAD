/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView.Cad.Start
import Ideil.Engine.Embedded.CadHost

/-!
# The callback of the engine and that of the CAD library

The engine calls a function of the CAD library that it does not import. It evaluates
`CadView.Cad.start` in an environment of its own, and Lean compares only the name of the function's
type with the name that the engine gives, `CadView.Cad.Installer`. The engine then uses the value
with the type that it has written out itself (`Ideil.Engine.Embedded.CadHost.Bridge`). A difference
between the two types would not be noticed there: a call would hand over other values than the
library reads.

This module sees both types, and it does not build when they differ. It also does not build when
`CadView.Cad.Start` grows: an engine keeps what it imports for its start as long as its process
lives.

No program imports this module: a program of the engine contains no module of the library
(`docs/design/bundled-libraries.md`, "Two copies in one process"). The library `LeanTests` builds
it.
-/

namespace LeanTests

/-- The engine gives the library a callback of the type that the library takes. -/
example : Ideil.Engine.Embedded.CadHost.Bridge = CadView.Cad.HostBridge := rfl

/-- The function that the engine evaluates has the type under whose name it asks for it. -/
example : CadView.Cad.Installer = (Ideil.Engine.Embedded.CadHost.Bridge → IO Unit) := rfl

-- The module that the engine imports for its start reads `Lean.CoreM` and no other module, also not
-- `Init` by itself (`prelude`). It has no external declaration, because Lean does not compare the
-- type of such a declaration with that of the function that it calls.
open Lean in
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `CadView.Cad.Start | throwError "no module CadView.Cad.Start"
  let data := env.header.moduleData[idx]!
  let imports := data.imports.map (·.module)
  unless imports == #[`Lean.CoreM] do throwError "CadView.Cad.Start imports {imports}"
  if let some n := data.constNames.find? (isExtern env) then
    throwError "CadView.Cad.Start has the external declaration {n}"

/-! This module imports `CadView.Cad.Start` without the module of the command. So nothing is offered
here, and a host has no start. No function can be offered any more either, now that the imports are
initialized. -/

/-- error: no CAD library is offered -/
#guard_msgs in
#eval CadView.Cad.start fun _ _ _ => return (0, .empty, none, fun _ _ => pure (), none)

/-- error: the CAD library is offered too late -/
#guard_msgs in
#eval CadView.Cad.offer fun _ => pure ()

end LeanTests
