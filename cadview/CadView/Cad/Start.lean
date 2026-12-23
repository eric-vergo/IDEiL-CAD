/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
prelude
import Lean.CoreM

/-!
# The start of the CAD library in a host

A verified host gives the library its callback one time, before the first import of a file. For
that it needs one function of the library, with a type that it knows: `start`, of the type
`Installer`. This module declares both over `Lean.CoreM` alone. So a host whose process has the
compiled code of the library imports this module, and not the modules of the command and of leancad.

The function that takes the callback is `installCadBridge` in `CadView.Cad.Dispatch`. That module
imports this one and offers the function when it is initialized (`offer`), and `start` calls the
function that was offered. So Lean checks that the two have one type, which it does not do for an
external declaration.

`offer` accepts one function in the life of a process, and only during initialization. Code that
runs before the initialization of `CadView.Cad.Dispatch` and offers another one makes that
initialization fail, and with it the start of the host.

## Implementation notes

`prelude` keeps the imports of this module to those of `Lean.CoreM`. A host keeps what it imports
for its start in memory as long as its process lives.
-/

namespace CadView.Cad

open Lean

/-- Startup type for a host that does not link the CAD library. The host supplies the
generation, build identity, optional verified executable and scratch paths, an action
that serializes each access check, and what hears of a command that did not wait to the end
(`Measure.Lease.late?`). The two answers of an access check are currency and authorization. -/
abbrev HostBridge := Nat × String → Environment → Core.Context → BaseIO
  (UInt64 × ByteArray × Option (IO (System.FilePath × System.FilePath × IO Unit)) ×
    (Bool → (Bool → Bool → BaseIO Unit) → BaseIO Unit) × Option (Task Unit → BaseIO Unit))

/-- Entry type for a host that resolves the installer in a private environment. -/
abbrev Installer := HostBridge → IO Unit

/-- The function that was offered, from the initialization of `CadView.Cad.Dispatch` on. -/
private initialize installer : IO.Ref (Option Installer) ← IO.mkRef none

/-- Offers the function that installs the callback of a host. `CadView.Cad.Dispatch` calls it when
it is initialized. A second offer, or one after initialization, is an error. -/
def offer (install : Installer) : IO Unit := do
  unless ← Lean.initializing do throw (IO.userError "the CAD library is offered too late")
  if (← installer.get).isSome then throw (IO.userError "the CAD library is offered twice")
  installer.set (some install)

/-- Installs the callback of a host with the function that was offered. It is an error when none
was: then the process does not have the compiled code of `CadView.Cad.Dispatch`, or did not
initialize it. -/
def start : Installer := fun bridge => do
  let some install ← installer.get | throw (IO.userError "no CAD library is offered")
  install bridge

end CadView.Cad
