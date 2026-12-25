/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.Project.BlueprintCache
import Ideil.Project.Build
import Ideil.UI.EngineBridge.Config
import Ideil.UI.EngineBridge.GoalsPace
import Ideil.UI.EngineBridge.Guard
import Ideil.UI.State.Doc
import Std.Data.HashMap
import Std.Data.HashSet
import Ideil.Engine.Pool

/-!
# Bridge state

The state of the engine bridge:

* `Shared`: the refs that the background tasks write and the UI thread reads. These are the engine,
  the document pool, the single-flight flags and the answers of the tasks;
* `Local`: the state that only the UI thread touches (the document that the engine follows, its
  versions and the schedule of requests);
* `DocMember`: what the pool keeps next to the engine of each document;
* `BpRun`: a blueprint build as the bridge started it;
* `Bridge`: the configuration with the two states.

## Implementation notes

Each background task runs with a `…Busy` flag set, so at most one of each kind is in flight. A task
is an op, or a goals, tokens, status, navigation or re-check request. It leaves its answer in a
`…Answer` ref with the op epoch (`Shared.opEpoch`) that it was asked at. `poll` takes the answer. It
drops an answer that describes the text by position (semantic tokens, declaration status, goals,
rename edits) when the epoch moved on. The epoch moves on when an edit, a restart or a tab switch
occurs. Thus the answer is not applied to a text that it was not computed for.
-/

namespace Ideil.UI

open Ideil.Core

namespace EngineBridge

/-- A blueprint build as the bridge started it. It has the fingerprint of the inputs that it builds
from (recorded when it exits 0). It also has the page hashes of the site before it, to report the
pages that it changed. `run? = none` means that no `vbp` ran (Blueprint: Build found the site up to
date). -/
structure BpRun where
  /-- The number of the build (`Shared.bpSeq` when it started, `BlueprintFinished.seq`). -/
  seq : Nat
  /-- The `vbp` process (`none`: none ran). -/
  run? : Option Project.Run
  /-- The workspace built. -/
  ws : Project.Workspace
  /-- Its blueprint, as detected. -/
  info? : Option Project.BlueprintInfo
  /-- The fingerprint of the inputs when the build started. -/
  fp? : Option Project.BlueprintCache.Fingerprint
  /-- The generator's flags (part of what the fingerprint records). -/
  flags : Array String
  /-- The site's pages and their hashes before the build (relative path, hash). -/
  pages : Array (String × UInt64)
  /-- True if the result was reported to the reducer (`BlueprintUpdate.finished?`). -/
  reported : Bool := false
  /-- The report, after it is made. -/
  finished? : Option BlueprintFinished := none

/-- What decides if Lake is asked again about an import that was refused (`importRetry`). -/
structure ImportState where
  /-- `State.inputsWanted`. It moves with each save, also the one that makes the file, and each time
  the window comes back to the front. -/
  wanted : Nat := 0
  /-- The header of the text (`cadHeader`), read when it is first needed. -/
  header : Thunk String := Thunk.pure ""

/-- The state of a document with the lines `lines` when the counter of the saves is `wanted`. The
header is looked for in the first 4000 lines, so no more of a long text is kept. -/
def ImportState.of (wanted : Nat) (lines : Array String) : ImportState :=
  let first := lines.extract 0 4000
  { wanted, header := Thunk.mk fun _ => cadHeader ("\n".intercalate first.toList) }

/-- True if nothing happened between the two states that could change the answer of Lake. There was
no save, no return to the window and no edit of the header. -/
def ImportState.same (a b : ImportState) : Bool :=
  a.wanted == b.wanted && a.header.get == b.header.get

/-- State only touched by the UI thread. -/
structure Local where
  /-- The document the engine follows (`State.followed`). -/
  path : System.FilePath := "untitled.lean"
  /-- The followed tab at the last poll (its `EditorDoc.uid`), and whether it was the one beside the
  focused tab (`State.followsBeside`). -/
  followedAt : Nat × Bool := (0, false)
  /-- Its engine (`Config.kind` after the guards). -/
  kind : EngineKind := .embedded
  /-- Read-only or unreadable tab, or one in restricted mode: no engine work at all. -/
  noEngine : Bool := false
  /-- True if the tab has no engine because its folder is in restricted mode (`engineAllowed`). -/
  restricted : Bool := false
  /-- The tab has no engine because its project names no toolchain and elan gives none, or one
  that is not installed (`toolchainRefusal?`): the message. -/
  noToolchain : Option String := none
  /-- True if the no-engine labels were sent for this tab (`pollNoEngine` sends them one time). -/
  noEngineShown : Bool := false
  /-- True if the "not responding" message was shown for the engine in creation. -/
  stallShown : Bool := false
  /-- True if the active tab changed. The next poll with no op in flight opens it. -/
  switchWanted : Bool := false
  /-- The guard message for the tab that the user switches to. -/
  switchMsg : String := ""
  /-- Answers (diagnostics, goals) are for the previous document until `opEpoch` reaches
  this: the switch op's epoch. -/
  switchEpoch : Nat := 0
  /-- True if the text was edited and not sent yet. `poll` sends the text of the state (`stateText`)
  after the edits stopped for `Config.debounceMs`. Only the mark is kept, not the buffer. Thus an
  edit never shares the lines of the tab with this record (else the next edit copies the full
  array). -/
  pending : Bool := false
  /-- When the last edit came (ms): `pending` goes out `Config.debounceMs` after it. -/
  lastEditMs : Nat := 0
  /-- Last version handed to `update` (`openDoc` is version 0). -/
  version : Nat := 0
  /-- The engine's diagnostics at the last poll. -/
  lastDiags : Array Engine.Diagnostic := #[]
  /-- When the diagnostics were last read (ms). -/
  lastDiagPollMs : Nat := 0
  /-- True if the engine was busy at the last poll (a busy-to-idle transition reads the
  diagnostics). -/
  wasBusy : Bool := true
  /-- The op epoch at the last poll that found the engine not busy. A poll that is not busy at a
  different epoch, with no busy poll between them (`wasBusy`), still ends a "busy". An op started
  and ended, and the engine finished its text, between two reads of the status (`poll`, step 4). -/
  idleEpoch? : Option Nat := none
  /-- When the engine last went busy (ms). -/
  busySinceMs : Nat := 0
  /-- The engine label last sent (`supervised idle`, …). -/
  label : String := ""
  /-- Why the engine checks the followed document again, when a change found outside the editor
  started that check (`rebuiltWhy`: an import was rebuilt; the settings of its project changed);
  `""` for every other check. It stays from that change until the engine states a finished check
  again, stops or fails, whatever the message line shows meanwhile (`EngineUpdate.recheckWhy`). -/
  recheckWhy : String := ""
  /-- The `recheckWhy` last sent (`none`: not sent for this document yet). -/
  recheckWhySent : Option String := none
  /-- The engine error last announced (an error is announced one time). -/
  shownError : Option String := none
  /-- True if the engine reported the document's worker stopped at the last poll
  (`Engine.EngineStatus.stopped`): the label says so, no goals are asked. -/
  stopped : Bool := false
  /-- True if one automatic restart is permitted until the engine next becomes idle without errors.
  -/
  armed : Bool := true
  /-- When the scheduled restart runs (ms, `none`: none scheduled). -/
  restartAt : Option Nat := none
  /-- True if the text waiting to be sent was loaded again from the file (`onDocReloaded`): it goes
  out as `Engine.refresh` when the tab has no unsaved changes. -/
  reloaded : Bool := false
  /-- The id of the last goals request. -/
  goalsReq : Nat := 0
  /-- (position, op epoch, width) of the last goals request (the position is the pinned
  one when the infoview is pinned). -/
  goalsKey : Option (Pos × Nat × Nat) := none
  /-- When the next goals request can go out (`GoalsPace`: immediately from rest, else after the
  cursor rested). -/
  goalsPace : GoalsPace := {}
  /-- True if the engine elaborated at the last poll (its own status, `Engine.EngineStatus.busy`,
  not an op in flight or an unsent edit). The goals of a position that it passed are asked for in
  this time (`EngineBridge.goalsReached`). Until the first poll, it counts as in elaboration with no
  progress known. Thus no goals are asked before the status of the engine is read. -/
  elaborating : Bool := true
  /-- The line that the engine elaborated at the last poll (`Engine.EngineStatus.progressLine`,
  0-based). The lines above it are elaborated. -/
  progressAt : Option Nat := none
  /-- True if the last goals request went out when the engine elaborated. It is asked again after
  the engine is idle. The answer stays as it was, and then a mark added at the end, such as "goals
  accomplished", shows. -/
  goalsWhileBusy : Bool := false
  /-- The goals key last marked as waiting (`(updating…)`: its position is not elaborated yet, or
  the engine does not hold the current text). Thus the mark is sent one time for each key. -/
  goalsWaitKey : Option (Pos × Nat × Nat) := none
  /-- The goals key whose position the check had not reached when last seen. The infoview was sent
  `EngineBridge.waitingGoalsNote` for it, one time for each key. -/
  goalsNoteKey : Option (Pos × Nat × Nat) := none
  /-- `IDEIL_INFOVIEW_AUTO=off` stops the automatic show (read one time, `none` until then). -/
  autoShow? : Option Bool := none
  /-- True if a check is due on the next idle poll (Ctrl-S, or the one after open). -/
  checkWanted : Bool := false
  /-- The automatic check after open is decided. -/
  openCheckDone : Bool := false
  /-- Re-checks run again after a lost answer (at most 2 for this document). -/
  kernelRetries : Nat := 0
  /-- True if the first check label (and the engine's refusals) was sent. -/
  checkLabelSent : Bool := false
  /-- True if the project info was shown (warning message, toolchain tag). -/
  projectShown : Bool := false
  /-- The tag after the engine label when the project is on a different toolchain than that of
  IDEiL. It has the toolchain and the route (`Engine.External.Limits.routeTag`:
  ` [v4.34.1 · Lean server]`). Else it is `""`. -/
  toolchainTag : String := ""
  /-- The toolchain of the project when it is not that of IDEiL (`Workspace.shortToolchain`:
  `v4.34.1`). Else it is `""`. The labels and refusals of the external engine name it. -/
  toolchain : String := ""
  /-- The setup of the project had a warning (a failed setup, missing dependencies). The next
  finished build restarts the engine, as an import error on line 1 does. -/
  projectWarning : Bool := false
  /-- Last build output sent (line count, finished, elapsed tenths of a second). -/
  buildSent : Option (Nat × Bool × Nat) := none
  /-- The lines of the text last given to the engine (`openDoc` / `update` / restart). This is the
  text that the semantic tokens describe, kept with them for the stale check of each line. -/
  sentLines : Array String := #[]
  /-- When the last semantic-tokens request went out (ms). -/
  lastSemMs : Nat := 0
  /-- The semantic tokens of the text that the engine finished are still to be asked for. This is
  set at the end of a busy stretch. It is kept when a different request is in flight, or when an
  answer was dropped as out of date. Thus the tokens of a finished text are always fetched (as
  `declWanted` does for the statuses). -/
  semWanted : Bool := false
  /-- The last `State.navReq?` id started (or answered without the engine). -/
  navSeen : Nat := 0
  /-- When the bridge first saw the pending request (id, ms): completion waits 150 ms. -/
  navFirstSeen : Option (Nat × Nat) := none
  /-- A references request taken when the file was in its check. It starts after the file is checked
  (automatic requests can take `State.navReq?` in this time). -/
  refsWaiting : Option NavRequest := none
  /-- An audit request that waits for the answer of Lake that was asked for it. -/
  auditWaiting : Option NavRequest := none
  /-- The audit for which Lake was last asked again (`NavRequest.audit`). -/
  auditAsked? : Option Nat := none
  /-- The files that the import read, as one number, when Lake's answer accounts for each of them
  (`ProjectInfo.importStamp?`). -/
  importStamp? : Option UInt64 := none
  /-- The value that the reducer has for the shown document (`none`: not told since it is shown). -/
  importStampSent? : Option (Option UInt64) := none
  /-- The last `State.wsSymReq?` id started. -/
  wsSeen : Nat := 0
  /-- When the last `declStatus` request went out (ms). -/
  lastDeclMs : Nat := 0
  /-- Last declaration statuses (op epoch, line texts) before the re-check's merge. -/
  lastDecl? : Option (Nat × Array String × Engine.DeclStatuses) := none
  /-- The text generation the engine held (`sentGen`) when the statuses in `lastDecl?` were asked
  for (`UIDeclStatuses.gen?`). -/
  lastDeclGen? : Option Nat := none
  /-- The run number of the engine of the document at the last read of its status
  (`Engine.EngineStatus.run`, `none`: not read yet for this document). A status that names a
  different run was made by a different process than all that is kept here. The engine replaced its
  worker by itself, also when the tab was hidden. The number is kept next to the kept engine of the
  document (`DocMember.run`), and brought back when its tab is shown. `poll` then forgets what the
  run before said, and moves the op epoch, as an op on the engine does. -/
  runSeen : Option Nat := none
  /-- The text generation the engine held (`sentGen`) when the declaration statuses were last
  asked for. -/
  declRunGen? : Option Nat := none
  /-- The engine run (`EngineUpdate.run`: the op epoch) the declaration statuses were last asked
  in. -/
  declRunRun? : Option Nat := none
  /-- The engine run the statuses in `lastDecl?` were asked in (`UIDeclStatuses.run?`). -/
  lastDeclRun? : Option Nat := none
  /-- The declaration statuses of the text that the engine finished are still to be asked for. This
  is set at the end of a busy stretch, and kept when a different request is in flight. Thus the
  statuses of a finished text are always fetched. -/
  declWanted : Bool := false
  /-- The saved input and request of the most recent audit. -/
  auditSource? : Option (Nat × CheckSource) := none
  /-- Publication and generation of the request or the verdict kept on a switch. -/
  checkSource? : Option CheckSource := none
  /-- Last checker verdict, with its op epoch. -/
  lastVerdict? : Option (Nat × Engine.Checked) := none
  /-- Op epoch of the check last started. -/
  checkRunEpoch? : Option Nat := none
  /-- The text generation the engine held (`sentGen`) when the check last started: its answer is
  a verdict on that generation only. -/
  checkRunGen? : Option Nat := none
  /-- A re-check for the current epoch was in flight at the last poll. -/
  kernelRunning : Bool := false
  /-- Last progress line sent (`none`: nothing sent yet for this document). -/
  lastProgress : Option (Option Nat) := none
  /-- The last blueprint mirror sent: (detected, outDir, url?, serving, building, exit?, outExists,
  latex). -/
  bpSent : Option (Bool × String × Option String × Bool × Bool × Option UInt32 × Bool × Bool) :=
    none
  /-- True if `<outDir>/index.html` exists (checked on detection and when a blueprint run ends). -/
  bpOutExists : Bool := false
  /-- True if the workspace has a LaTeX blueprint and no Verso one (checked on detection). -/
  bpLatex : Bool := false
  /-- True if the build slot's blueprint run was seen building (to refresh `bpOutExists` when it
  ends). -/
  bpWasBuilding : Bool := false
  /-- True if a blueprint build started off the UI loop at the last poll (`Shared.bpStarting`), or
  it was asked for immediately before. The poll that sees that the start finished sends the run of
  the build slot again. `buildSent` is reset on the UI thread, never by the thread that starts the
  build. -/
  bpWasStarting : Bool := false
  /-- The `seq` of the last finished blueprint build sent. -/
  bpFinSent : Nat := 0
  /-- The worker of this document was replaced after it died. Its last diagnostics stay (the label
  says `stale`) until the new worker checked the file. -/
  staleUntilIdle : Bool := false
  /-- The check label last sent for this document (restored with it on a return). -/
  lastCheckLabel : Option String := none
  /-- `lastCheckLabel` as data. -/
  lastCheckRun : Option CheckRun := none
  /-- When the pool's memory was last read (ms). -/
  lastMemMs : Nat := 0
  /-- The pool's memory as last sent (`EngineUpdate.workers`). -/
  workersSent : Array Engine.Pool.Usage := #[]
  /-- When the pool's members were last checked against the open tabs (ms). -/
  lastUpkeepMs : Nat := 0
  /-- When the statements of the tabs that are not followed were last read from their engines, and
  the tab paths last resolved (ms, `publish`). -/
  lastHoldMs : Nat := 0
  /-- When the path of the followed tab was last resolved again (ms, the status step of `poll`,
  every `Config.holdMs`). -/
  lastKeyMs : Nat := 0
  /-- The version counter of the bridge (`Shared.rev`) when those statements were last read (`none`:
  never). A different value means that a record changed after that. -/
  boardRev : Option Nat := none
  /-- The rows of the tabs that are not the followed one, as last read (`publish`). -/
  hiddenRows : Array Board.Row := #[]
  /-- The rows last sent to the reducer (`EngineUpdate.board`). -/
  boardSent : Option (Array Board.Row) := none
  /-- The paths of the open tabs whose folder workspace trust refuses, as last asked
  (`Shared.trustDue`). -/
  refused : Std.HashSet String := {}
  /-- The engine and re-check items of the followed document as the bridge recorded them on this
  visit. Each has the generation of the text that it was said of (`DocVerdict.record`, as each
  report is made). They are what its row says, and what is written into the record of its engine
  (`Guard.say`) when the engine itself stands behind them. -/
  said : DocVerdict := {}
  /-- The followed document is to be opened again, with its project looked up again (the reason is
  for the message line). Its path leads to a different file than its engine holds. Or the project
  settings are not the ones that its engine was created for. The next poll with no op in flight does
  this. -/
  reopen? : Option String := none
  /-- True if the user asked for the scheduled restart (Restart Engine). Lake is asked about the
  file again, whatever answer is cached for it, and a new engine is created with what Lake says. -/
  relookup : Bool := false
  /-- The import that the last automatic restarts were for, and how many there were since a check
  last confirmed its inputs. When there were `maxRebuilt`, the next one would find the same state
  (`takeInputs`). -/
  rebuilt? : Option (String × Nat) := none
  /-- The import that Lake was asked about after the engine made it (**The answer of Lake** in
  `Poll.lean`): the run of the engine and the number of the import in it (`EngineStatus.run`,
  `EngineStatus.imported?`). No two imports have the same, thus nothing takes it back. -/
  lakeFor? : Option (Nat × Option Nat) := none
  /-- The files of the open tabs at the last poll (`lakeUpkeep`). -/
  tabs : Array System.FilePath := #[]
  /-- The state in which the engine of the document was last given an order to import (an open or a
  restart). -/
  importedAt : ImportState := {}
  /-- The state in which the document was last opened again because its import of the CAD library
  needed another setup than the engine had. -/
  reopenedAt? : Option ImportState := none
  /-- The warning of a project that the message line got last. The next lookup that gives none takes
  it away. -/
  projectMessage : String := ""
  /-- The `EditorDoc.editGen` of the text last handed to the engine (`openDoc`, `update`, a
  restart, a return): the generation the engine's statements are about (`EngineUpdate.gen`). -/
  sentGen : Option Nat := none
  /-- The op epoch at which the active engine last confirmed the build products that its check
  imported. It answered that they are the ones on disk, or that it does not track them. The document
  is `ready` only when this is the current epoch. It is cleared when a build ends. -/
  inputsEpoch? : Option Nat := none
  /-- Why the answer that confirmed `inputsEpoch?` did not cover every input of the check, when it
  did not (`Engine.InputsState.incomplete`, or no list from an engine that lists its inputs). It is
  set with `inputsEpoch?`, and read only while that is the current epoch. The document is then
  `uncovered`, never `ready`. -/
  inputsGap? : Option String := none
  /-- When the engine in front was last asked about the inputs of the part `own` (ms): in a
  round of that part alone, or of every input (`Engine.InputsScope`). -/
  lastOwnMs : Nat := 0
  /-- When the engine in front was last asked about the inputs of the part `packages` (ms): in a
  round of that part alone, or of every input. -/
  lastPkgMs : Nat := 0
  /-- True if the engine in front is to be asked about every input in the next round, at once
  (`State.inputsWanted` moved: the window came back to the front, or a file was saved; or the
  settings of a project changed). A round of every input clears it. -/
  inputsAllNow : Bool := false
  /-- The value of `State.inputsWanted` that the bridge last saw. -/
  wantedSeen : Nat := 0
  /-- When the settings of the projects of the engines were last compared (ms): every
  `Config.inputsPollMs`, also while the question about the inputs waits longer. -/
  lastSettingsMs : Nat := 0
  /-- True if a build ended. Each kept engine is asked about its inputs immediately, and the
  documents of an engine that does not track them count as changed. -/
  inputsSweep : Bool := false

/-- What the bridge keeps next to each engine of its document pool (`Shared.pool`):

* the kind and workspace that it was created for;
* its project;
* the text that it holds;
* the view state of the document (`Local`) as it was when the tab was left, restored on the return.
-/
structure DocMember where
  /-- The engine's kind. -/
  kind : EngineKind
  /-- The Lake workspace root of its document (`none`: a loose file). -/
  root : Option System.FilePath
  /-- Its project (`Shared.project` when it is the active engine). -/
  info : Project.ProjectInfo := {}
  /-- The text last given to the engine. Each `openDoc` and `update` records it (`noteActive`, and
  the upkeep of the pool for a tab that is not the focused tab). Thus a return compares the text of
  the tab with what the engine holds. -/
  text : String := ""
  /-- The `EditorDoc.editGen` of the tab when `text` was taken from it (`none`: not known). Thus the
  upkeep of the pool reads the text of a tab that is not the focused tab only after it changed. -/
  gen : Option Nat := none
  /-- The document's absolute path as its tab names it (the key is the canonical one). -/
  shown : String := ""
  /-- The document's `Local` when its tab was left (`none` before the first switch away). -/
  snap : Option Local := none
  /-- The documents that an engine for each project holds open (canonical paths, `docKey`). Each is
  closed on the engine (`Engine.closeDoc`) after no tab holds it (`poolUpkeep`). -/
  docs : Array String := #[]
  /-- The engine's record (`Guard.wrap`, which made `Pool.Member.engine`): what it says of its
  documents. It leaves the bridge with the member. -/
  guard : IO.Ref Guard
  /-- The tab whose text is `text` (`EditorDoc.uid`, `0`: not known). Of more than one tab that
  names the file of the member, only this tab is given to the engine when it is hidden
  (`sendHidden`). -/
  uid : Nat := 0
  /-- True if the project's settings are no longer the ones the engine was created for
  (`settingsToken`). Then a new engine takes its place when its tab is shown. -/
  stale : Bool := false
  /-- A note of the status of the engine, read when its tab was not the followed tab
  (`Engine.EngineStatus.note?` is given one time). It shows when the tab becomes the followed tab.
  -/
  note? : Option String := none
  /-- The run number of the engine (`Engine.runs`) at the last read of its status when its document
  was the shown document (`none`: never read). It is kept here, and not only with the view state
  (the `Local.runSeen` of `snap`). Thus the first read after a return finds a run that began in that
  time. -/
  run : Option Nat := none

/-- One engine's answer to a round of questions about the inputs (`startInputs`). -/
structure InputsAnswer where
  /-- The engine asked: its pool key (`""` for an engine outside the pool, which follows the shown
  tab). -/
  key : String
  /-- True if it was asked as the engine in front, at op epoch `epoch`. Its answer confirms the
  followed document only when that is still the epoch. -/
  front : Bool
  /-- The op epoch at the question (`0` for an engine that was not in front). -/
  epoch : Nat
  /-- True if the round followed a build. -/
  afterBuild : Bool
  /-- The record of the engine asked (`none`: an engine used without a record, which says nothing of
  any document). For an engine that gave no answer, what it said is taken back there, wherever the
  engine is at the time the round is read. -/
  guard? : Option (IO.Ref Guard)
  /-- The answer (`none`: it gave none in time, or threw). -/
  answer : Option Engine.InputsState

/-- Refs written by background tasks (and read by the UI thread). -/
structure Shared where
  /-- The engine (`none` before the first op created it, and after it was shut down). -/
  engine : IO.Ref (Option Engine.Engine)
  /-- Kind and Lake workspace root the current engine was created for: a tab switch
  re-points it with `openDoc` when both match, else recreates it. -/
  engineTag : IO.Ref (Option (EngineKind × Option System.FilePath))
  /-- The absolute path of the document that the current engine has open (its last `openDoc`). The
  value is `none` with no engine. -/
  engineDoc : IO.Ref (Option System.FilePath)
  /-- True if an op (create and `openDoc`, `update`, `restart`) is in flight. `runOp` starts one
  only when this is clear, which keeps the mutations of the engine serialized. -/
  opBusy : IO.Ref Bool
  /-- When the op in flight started (ms). -/
  opSinceMs : IO.Ref Nat
  /-- The exception thrown by the last op (for example, the engine was not created). -/
  opError : IO.Ref (Option String)
  /-- Why nobody waits for the op in flight any more (`EngineBridge.endLookup`). The question to
  Lake before the start of an engine ends then, and the op with it. `runOp` clears it. -/
  opEnded : IO.Ref (Option String)
  /-- Incremented after each op on the active document or its engine. It is not incremented when the
  text of a hidden tab goes to its kept engine. It is part of the goals key, so goals refresh after
  each new version or restart. -/
  opEpoch : IO.Ref Nat
  /-- True if a goals request is in flight. -/
  goalsBusy : IO.Ref Bool
  /-- Last goals answer, already converted for the infoview, with its request id. -/
  goalsAnswer : IO.Ref (Option (Nat × UIGoals))
  /-- True if a verified re-check is in flight. -/
  checkBusy : IO.Ref Bool
  /-- The re-check in flight: its number (`startCheck` counts them in `checkCount`) and the record
  of the engine that it was asked of. It also has the path of the document of that engine, and its
  pool key. A re-check that is given up leaves no answer, and its end frees nothing.
  `dropSilentCheck` gives it up when its engine gave no answer about its inputs and a different tab
  is shown. -/
  checkOwner : IO.Ref (Option (Nat × Option (IO.Ref Guard) × System.FilePath × String))
  /-- How many re-checks were started (`checkOwner`). -/
  checkCount : IO.Ref Nat
  /-- The label of the last finished check, taken by `poll`. It has the path of the document that it
  checked and the op epoch that it ran at. A check that finishes after a tab switch is dropped. A
  check of an older epoch is not the verdict of the current version. -/
  checkAnswer : IO.Ref (Option (System.FilePath × Nat × Nat × String × CheckRun ×
    Option Engine.Checked))
  /-- Set when the supervised worker was replaced when a check ran (the request failed). `poll` runs
  the check again on the new worker. -/
  checkLost : IO.Ref Bool
  /-- The Lake project of the current engine's document, set by `createEngine`. -/
  project : IO.Ref (Option Project.ProjectInfo)
  /-- The current or last build run: `lake build`, a blueprint build, or a `vbp --serve` run when
  no build held the slot. -/
  build : IO.Ref (Option Project.Run)
  /-- True if a `semanticTokens` request is in flight (single-flight, like `goalsBusy`). -/
  semBusy : IO.Ref Bool
  /-- Last answer: the op epoch and the line texts it was asked for, and the tokens. -/
  semAnswer : IO.Ref (Option (Nat × Array String × Option Engine.Tokens))
  /-- The navigation request kinds in flight (`NavKind.tag`, single-flight for each kind). -/
  navBusy : IO.Ref (Array Nat)
  /-- Finished navigation answers with the op epoch they were asked at. -/
  navAnswers : IO.Ref (Array (Nat × EngineUpdate))
  /-- True if a workspace symbol search runs (one at a time, and the newest request waits for it).
  -/
  wsBusy : IO.Ref Bool
  /-- Workspace symbol answers not handed to the reducer yet. -/
  wsAnswers : IO.Ref (Array WsAnswer)
  /-- True if a `declStatus` request is in flight (single-flight, like `semBusy`). -/
  declBusy : IO.Ref Bool
  /-- Last answer: the op epoch and the line texts it was asked for, and the statuses. -/
  declAnswer : IO.Ref (Option (Nat × Array String × Option Engine.DeclStatuses))
  /-- The supervised engine did not start (`some msg` until `poll` shows it, then `some none`).
  Later tabs that ask for it get the embedded engine (`effKind`). -/
  supervisedFailed : IO.Ref (Option (Option String))
  /-- The blueprint detected for `blueprintRoot` (`none` means not looked up yet, and `some none`
  means none). -/
  blueprintInfo : IO.Ref (Option (Option Project.BlueprintInfo))
  /-- The workspace root `blueprintInfo` was computed for (a root switch re-detects). -/
  blueprintRoot : IO.Ref (Option String)
  /-- The running (or last) `vbp build --serve`. It is also in `build` when nothing else builds. -/
  serve : IO.Ref (Option Project.Run)
  /-- The blueprint builds started (`BlueprintFinished.seq` counts them). -/
  bpSeq : IO.Ref Nat
  /-- True if a blueprint build starts off the UI loop now (`startBlueprintBuild` takes the
  fingerprint of its inputs on its own thread). A second request in this time is dropped. -/
  bpStarting : IO.Ref Bool
  /-- The last blueprint build: what was known when it started (`BpRun`). -/
  bpRun : IO.Ref (Option BpRun)
  /-- The engines kept for the open documents (`Ideil.Engine.Pool`): one per document for the
  supervised engine. `engine` is the active document's member. -/
  pool : IO.Ref (Engine.Pool DocMember)
  /-- The pool key of the member whose engine is `engine` (`none`: no engine, or an engine outside
  the pool). It is stored when the engine becomes the active engine, and never computed again. Thus
  the member is known as the active engine (`closeMember`), whatever occurs to its file in that
  time. -/
  activeKey : IO.Ref (Option String)
  /-- The document key (`docKey`) of the absolute path of each open tab. It is computed one time,
  and kept when a tab holds the path. Thus the key of a member stays the same for the life of its
  tab. This is also true when the file is deleted, moved or renamed outside IDEiL. -/
  keys : IO.Ref (Std.HashMap String System.FilePath)
  /-- The projects (workspace roots) whose banner (`Engine.External.Limits.banner`) was shown in
  this run: one time for each project. -/
  bannerShown : IO.Ref (Array String)
  /-- A round of questions about the engines' inputs is in flight (`startInputs`). -/
  inputsBusy : IO.Ref Bool
  /-- The answers of the last round (`InputsAnswer`). -/
  inputsAnswers : IO.Ref (Array InputsAnswer)
  /-- The engines (`InputsAnswer.key`) whose question about their inputs was not answered in
  `Config.inputsAnswerMs` and is still out. They count as unable to say, and they are not asked
  again until that question returns. They are kept by engine, never by place. The engine in front is
  under its own pool key. Thus a silent engine that leaves the front does not delay the engine that
  takes its place. -/
  inputsSilent : IO.Ref (Array String)
  /-- How many rounds of questions about the inputs of the engines were answered in full
  (`startInputs`). The periodic question continues when the bridge is at rest (`quiescent`). A
  reader that waits until each engine was asked counts the rounds. A round that compares the
  settings alone, while the question to the engine in front is not due, is not counted. -/
  inputsRounds : IO.Ref Nat
  /-- The times (ms) the engine in front took to answer the last periodic rounds of the part `own`
  alone (`Engine.InputsScope.own`, `startInputs`), the oldest first, at most
  `Config.inputsCostWindow` of them (`pushCost`), for the followed document they were measured
  for (`PartCosts`): the rounds of a different document count for nothing (`PartCosts.of`). A
  round that the engine answered after `Config.inputsAnswerMs` counts with its whole time when its
  answer comes. An engine that gave no answer at all (it threw, or it never returned) adds nothing,
  and no other round is measured: not a round of every input (the first question of an op epoch,
  which makes the list; the round after a build; a round asked for at once), and not the reading
  of the projects' settings. The next periodic round of that part waits for `inputsIntervalMs` of
  their `leastCost`. -/
  ownCosts : IO.Ref PartCosts
  /-- The same for the part `packages` (`Engine.InputsScope.packages`): measured from its own
  periodic rounds only. -/
  pkgCosts : IO.Ref PartCosts
  /-- The record of the engine in `engine` (`Guard.wrap`): set and cleared with it. -/
  guard : IO.Ref (Option (IO.Ref Guard))
  /-- The version counter of the records of the bridge. Each guard moves it with each change of what
  its engine holds or says (`Guard.wrap`). The bridge moves it when the engine in front changes
  (`detach`). `publish` reads the statements of the engines again when it is not the value that it
  last read them at. -/
  rev : IO.Ref Nat
  /-- True if workspace trust is to be asked again for each open tab (`publish`). It is set when it
  is possible that trust changed:

  * `onRestart`, the end of **Stop Trusting**;
  * `onDocSwitched`, the end of **Trust**;
  * the end of each change of a tab to a different path. -/
  trustDue : IO.Ref Bool
  /-- The kept engines (pool keys, `""`: the engine in front) whose project settings changed after
  they were created. The last round of questions (`startInputs`) found these changes. Each has the
  number that it was created for (`Guard.tokenOf`). Thus an answer about an engine that was replaced
  in that time can be told apart. -/
  settingsChanged : IO.Ref (Array (String × UInt64))

/-- The engine bridge: its configuration, the refs it shares with its tasks and its UI-thread
state. `EngineBridge.hooks` turns it into the editor's `Hooks`. -/
structure Bridge where
  /-- The configuration (fixed for the run). -/
  cfg : Config
  /-- The refs the background tasks write. -/
  sh : Shared
  /-- The state only the UI thread touches. -/
  loc : IO.Ref Local

/-- What `Engine.External.Limits.checkLabel` says, as data: no re-check for the external engine. -/
def externalCheckRun (toolchain : String) : CheckRun :=
  .unavailable (if toolchain.isEmpty then "external" else toolchain)

/-- The UI's kind for an engine one. -/
def uiUnjudgedKind : Kernel.Verify.UnjudgedKind → UnjudgedKind
  | .unsafeDecl => .unsafeDecl | .partialImpl => .partialImpl | .exampleCmd => .exampleCmd
  | .discardedDecl => .discardedDecl | .unseenCmd => .unseenCmd

/-- The UI's item for an engine one. -/
def uiUnjudgedOf (u : Kernel.Verify.Unjudged) : UnjudgedItem :=
  { kind := uiUnjudgedKind u.kind, name := u.name, line := u.line }

/-- What a checker's verdict (`Kernel.Verify.Verdict.label`) says, as data. -/
def checkRunOf (v : Kernel.Verify.Verdict) : CheckRun :=
  match v.outcome with
  | .accepted =>
    if v.unjudged.isEmpty then .accepted
    else .acceptedExcept v.judgedDecls (v.unjudged.map uiUnjudgedOf)
  | .declined =>
    .declined (if Kernel.Verify.declinedForSorry v.reason then v.sorryCause else v.reason)
  | .rejected => .rejected v.reason
  | .noAnswer => .noAnswer v.reason
  | .error => .failed (if v.reason.isEmpty then "error" else s!"error: {v.reason}")
  | .timeout => .failed "timeout"
  | .tooLarge => .failed s!"too large: {v.reason}"
  | .unavailable => if v.checker == .off then .off else .unavailable v.reason

end EngineBridge

end Ideil.UI
