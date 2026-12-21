/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.App
import Ideil.UI.EngineBridge.Config
import Ideil.UI.EngineBridge.Convert
import Ideil.UI.EngineBridge.Guard
import Ideil.UI.EngineBridge.Types
import Ideil.UI.EngineBridge.Ops
import Ideil.UI.EngineBridge.Kernel
import Ideil.UI.EngineBridge.Build
import Ideil.UI.EngineBridge.Requests
import Ideil.UI.EngineBridge.GoalsPace
import Ideil.UI.EngineBridge.Goals
import Ideil.UI.EngineBridge.Poll

/-!
# Engine bridge

Owns one `Ideil.Engine.Engine` and implements the `Hooks` of the editor.

## Threads

The hooks run on the UI thread. They never call an engine function that can block. On the external
engine, `openDoc`, `update` and `restart` write to a pipe, and `restart` waits for the
`initialize` handshake. `goalsAt` waits up to 5 s. These functions run in
`IO.asTask (prio := .dedicated)` tasks:

* **ops** (create and `openDoc`, `update`, `restart`): at most one in progress. The UI thread
  starts the next one from `poll` only when the previous one is finished. Thus engine mutations
  stay serialized, as the engine contract asks.
* **goals** (`goalsAt`): at most one in progress. It has a request id and the key (cursor, op
  epoch, width) that it was asked for. IDEiL discards an answer whose key does not agree with the
  editor now, and a new request goes out on the next tick. `pollGoals` runs on each tick. IDEiL
  asks about a cursor that moves only when it stops (`GoalsPace`).

`status` and `diagnostics` only read refs, so `poll` calls them directly.

## Cursor moves

The reducer emits no command for cursor moves. `Hooks.pollGoals` (on each tick) and `Hooks.poll`
receive the `State` instead. The bridge compares `s.buf.cur` with the position of the last goals
request (`docs/design/product-build.md`).

## The re-check

The re-check starts after Ctrl-S, and once after an open, even for a file with errors
(`Config.checker`). The next idle `poll` with nothing pending starts one background task. The task
exports the constants of the file and runs con-leche on them (`Ideil.Kernel.Verify`). The result
becomes `checkLabel`. Lean's own kernel checks each declaration while the file is elaborated,
as in the language server. IDEiL shows no mark of its own for that check.

## Lake projects

`createEngine` goes through `Ideil.Project.createExternal` or `createEmbedded`. The external
server gets the workspace root as cwd and the toolchain of the project. The embedded engine gets
the search path of Lake. Its `ProjectInfo` goes into `Shared.project`. `poll` shows the warning
one time, and appends a foreign toolchain tag to the engine label.

F7 (`onBuild`) starts `lake build` in the root (`Ideil.Project.Build`, background tasks). `poll`
turns the output of the run into `EngineUpdate.build` while the output changes. When a build
finishes and the open file had a setup warning or an import error, the engine restarts. Thus the
engine imports the new `.olean`s.

## Modules

The bridge is split by responsibility. An import of this module imports all of it, and each name
stays in the namespace `Ideil.UI.EngineBridge`. The lowest module is first:

* `EngineBridge/Config.lean`: `EngineKind`, `Config`, the guards, `createEngine`.
* `EngineBridge/Convert.lean`: engine data to UI data (diagnostics, goals, tokens, positions).
* `EngineBridge/Guard.lean`: the record that goes with each engine (what it says about its
  documents), and the engine wrapped with it.
* `EngineBridge/Types.lean`: `Shared`, `Local`, `Bridge`.
* `EngineBridge/Ops.lean`: the serialized ops and the document hooks.
* `EngineBridge/Kernel.lean`: kernel checks and declaration status.
* `EngineBridge/Build.lean`: `lake build` and the blueprint.
* `EngineBridge/Requests.lean`: goals, semantic tokens and navigation requests.
* `EngineBridge/GoalsPace.lean`, `EngineBridge/Goals.lean`: when IDEiL asks for the goals at the
  cursor, on each tick (`pollGoals`).
* `EngineBridge/Poll.lean`: `poll`, the work of each tick.

This module assembles them into the `Hooks` of the editor (`hooks`, and `offHooks` for
`IDEIL_ENGINE=off`).
-/

namespace Ideil.UI

open Ideil.Core

namespace EngineBridge

/-- The `Hooks` of the editor, implemented by bridge `br`. -/
def hooks (br : Bridge) : Hooks where
  onOpen := onOpen br
  poll := poll br
  pollGoals := fun s => pollGoals br s
  pollSymbols := pollWsTick br
  onDocChanged := onDocChanged br
  onDocReloaded := onDocReloaded br
  onSaved := onSaved br
  onRestart := onRestart br
  onBuild := onBuild br
  onBlueprint := onBlueprint br
  onDocSwitched := onDocSwitched br
  onQuit := onQuit br

/-- `IDEIL_ENGINE=off` or `--engine off`. There is no engine, but the workspace features that do not
need one still run. These are the detection, build, serve and freshness of the blueprint, and `lake
build` (the Build panel). `poll` only mirrors the build slot and the blueprint. -/
def pollOff (br : Bridge) (s : State) : IO (Array EngineUpdate) := do
  let loc0 ← br.loc.get
  let (loc1, d?, firstDone) ← pollBuild br s loc0
  let (loc2, bp?) ← pollBlueprint br s loc1
  br.loc.set loc2
  if firstDone then if let some r ← br.sh.build.get then Project.invalidate r.root
  let msg? := if firstDone then d?.map fun d => s!"Build: {d.summary}" else none
  return if d?.isSome || bp?.isSome then #[{ build := d?, blueprint := bp?, message := msg? }] else
    #[]

/-- The hooks without a document engine. The CAD workers, builds and served sites still
stop when the user withdraws trust. -/
def offHooks (br : Bridge) : Hooks where
  poll := pollOff br
  onRestart := fun _ => stopRefused br
  onBuild := onBuild br
  onBlueprint := onBlueprint br
  onQuit := onQuit br

end EngineBridge

end Ideil.UI
