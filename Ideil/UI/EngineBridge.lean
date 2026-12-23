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

/-- `Hooks.poll`: `poll` on the followed tab (`State.engineView`). When this tab is the one beside
the focused tab (`State.followsBeside`), these steps come first:

* a followed tab that is not the document of the bridge is opened as one just shown. A tab can
  come into the group without the focus, or leave it, with no switch of the active tab;
* a text of the followed tab that its engine does not have is marked as edited (a drag in a
  sketch, Replace in Files), or as loaded again from the disk. No hook of the focused tab tells of
  it;
* a request of the focused tab, which has no engine, gets its answer. It is never asked of the
  followed file. -/
def pollFollowed (br : Bridge) (s : State) : IO (Array EngineUpdate) := do
  let beside := s.followsBeside
  let v := s.engineView
  let l ← br.loc.get
  if (beside || l.followedAt.2) && v.doc.path != l.path then onDocSwitched br v
  br.loc.modify ({ · with followedAt := (v.cur.uid, beside) })
  if !beside then return ← poll br v
  let l ← br.loc.get
  if !l.noEngine && !l.switchWanted && !l.pending && l.sentGen.any (· != v.cur.editGen) then
    if v.cur.checkSource?.isSome then onDocReloaded br v else onDocChanged br v
  let (l, refused) := refuseNav s (← br.loc.get)
  br.loc.set l
  return refused ++ (← poll br { v with navReq? := none })

/-- `Hooks.onDocSwitched` for the followed tab. Nothing is opened again when the focus only moved
between the followed file and a tab beside it that uses no engine: the bridge follows the same tab
as before, and its check goes on. -/
def followSwitch (br : Bridge) (s : State) : IO Unit := do
  let v := s.engineView
  let l ← br.loc.get
  let beside := s.followsBeside
  let kept := v.cur.uid != 0 && l.followedAt.1 == v.cur.uid && l.followedAt.2 != beside &&
    v.doc.path == l.path && !l.noEngine
  br.loc.modify ({ · with followedAt := (v.cur.uid, beside) })
  unless kept do onDocSwitched br v

/-- The `Hooks` of the editor, implemented by bridge `br`. Each one that is about a document is
about the followed tab (`State.followed`). An edit, a reload or a save of a focused tab that is not
the followed one says nothing of that tab. -/
def hooks (br : Bridge) : Hooks where
  onOpen := fun s => onOpen br s.engineView
  poll := pollFollowed br
  -- (the infoview shows the goals of the focused tab)
  pollGoals := fun s => if s.followsBeside then pure #[] else pollGoals br s
  pollSymbols := pollWsTick br
  onDocChanged := fun s => unless s.followsBeside do onDocChanged br s
  onDocReloaded := fun s => unless s.followsBeside do onDocReloaded br s
  onSaved := fun s =>
    if s.followsBeside && s.followed.doc.dirty then pure #[] else onSaved br s.engineView
  onRestart := fun s => onRestart br s.engineView
  onBuild := onBuild br
  onBlueprint := onBlueprint br
  onDocSwitched := followSwitch br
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
