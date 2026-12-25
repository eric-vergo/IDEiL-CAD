/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.EngineBridge.Build
import Ideil.UI.EngineBridge.Ops
import Ideil.UI.EngineBridge.Goals
import Ideil.UI.EngineBridge.Symbols
import Ideil.UI.State.Engine
import Ideil.Engine.Pool

/-!
# Engine poll

`poll` is the work of the bridge on each tick of the UI thread. It does these steps, in the order of
its numbered comments, and merges the results into `EngineUpdate`s:

* (0) open the active tab;
* (1) a scheduled restart;
* (1b) the late Lake answer of the file: a warning shown late, or one restart with the setup of the
  file itself;
* (2) the debounced edit;
* (3) the status, error and engine label;
* (4) the diagnostics, semantic tokens, declaration status and kernel checks. Here Lake is asked
  again about an import of the CAD library that was refused (`importRetry`);
* the answers that the background tasks left, and the Lake build and blueprint mirror;
* (5) the goals at the cursor;
* (6) the navigation requests.

`pollNoEngine` is its counterpart for a tab without an engine.

## Implementation notes

The steps run in this order for a reason:

* the switch (0) and the restart (1) must see that no op is in flight before the edit (2) can start
  one;
* the status (3) decides `busy`, which the diagnostics, tokens, status and kernel steps (4) use;
* goals (5) and navigation (6) are asked only when the engine holds the current text.

`switching` holds back each answer, because until the switch ends the engine still describes the
previous tab. It is set when a switch is wanted, or the epoch of its op is not reached yet. The
returned updates carry `path`, so the reducer drops doc-level fields meant for a tab that is not
active now.

**The marks of a tab are what an engine says of it now.** No tab keeps a verdict. Each engine has
its record (`Guard.lean`). On each poll that reads the engine, the bridge writes in the record what
the engine says of the followed document (`Guard.say`). The record tells for which tab, which
generation of its text, and in which run. Each hand-over of a text and each shutdown empty the
record before the engine sees the call.

`publish` builds the board that the tabs read (`EngineUpdate.board`) from only those records:

* the row of the followed tab comes from the reading of this poll;
* for each other tab, the row is the statement that the engine of its file holds. The engine is
  found through the identity of the file, read from the disk again on that round. The statement is
  held against the engine itself (`liveVerdict`: it runs, in the same run, and states the same
  version finished).

A tab has no statement in these cases, whatever the cause: its engine is gone, was given a different
text, or began a different run. The engine can also hold the text of a different tab of the same
file.

**The op epoch numbers a run of an engine.** Each op on the engine of the shown document moves it.
The engine also moves it when it starts a different process by itself (`Engine.EngineStatus.run`
against `Local.runSeen`). The cause can be its memory limit, or a loop that did not stop, also when
the tab was hidden. Each answer of a background task carries the epoch that it was asked at, and
counts only at that epoch. Thus nothing that a process said is read as said by the process after it.

Some answers assert something of one version of the text (the verdict of the re-check). Such an
answer is reported only when the engine still holds the text of the question. The op epoch alone
does not show this. It moves when an op ends, but `Local.sentGen`, the generation that each report
names, moves when the op starts. Thus such an answer also must have no op in flight, and the
generation that its question started at (`Local.checkRunGen?`). An answer about the text before an
edit can arrive when the edit goes to the engine. Without these two conditions, the bridge records
that answer as a verdict on the text after the edit.

The end of "busy" is the one signal of the bridge that a text was finished. The bridge then reads
the diagnostics, asks for the tokens and statuses, and starts the checks. A poll can find the engine
not busy at a different op epoch than the last such poll, with no busy poll between the two. Such a
poll is also an end of "busy" (`Local.idleEpoch?`). Thus an edit given and finished between two
reads of the status is not reported as checked with the diagnostics of the text before it.
-/

namespace Ideil.UI

open Ideil.Core

namespace EngineBridge

private def firstLine (s : String) : String :=
  match s.splitOn "\n" with
  | l :: _ => l
  | [] => s

/-- The refusals that the UI core gets for an engine of `kind` (`EngineUpdate.engineRefusals`). For
the external engine, these are the features that only the engines of IDEiL itself have, and they
name the `toolchain` of the project (`Engine.External.Limits.ownEngineRefusals`). There are none for
the other kinds. -/
def refusalsFor (kind : EngineKind) (toolchain : String) : Array (String × String) :=
  if kind == .external then Engine.External.Limits.ownEngineRefusals toolchain else #[]

/-- The answer to a new navigation request of the active tab of `s`, which has no engine, and `loc`
that has seen it. -/
def refuseNav (s : State) (loc : Local) : Local × Array EngineUpdate := Id.run do
  let some r := s.navReq? | return (loc, #[])
  if r.id == loc.navSeen then return (loc, #[])
  let loc := { loc with navSeen := r.id }
  if r.auto then return (loc, #[])
  let what := if loc.restricted then "(restricted mode)"
    else if loc.noToolchain.isSome then "(no toolchain)"
    else if !s.cur.lang.hasEngine then s!"({s.cur.lang.name})"
    else if s.cur.isUntitled then "(untitled: save it first)" else "(read-only)"
  return (loc, #[{ path := some s.doc.path, message := some s!"No engine for this file {what}",
                   symbols := if r.kind == .symbols then some (r.id, #[]) else none,
                   codeActions := if r.kind.tag == 7 then some (r.id, #[]) else none }])

/-- `poll` for a tab without an engine: it says so one time. -/
def pollNoEngine (br : Bridge) (s : State) (loc : Local) : IO (Array EngineUpdate) := do
  -- no open tab needs the engine (a tab's language changed away from Lean): it is shut down
  -- (its worker exits); a Lean tab later creates a new one (`switchOp`). A kept engine is the
  -- pool's to stop (`poolUpkeep`)
  let pooled := (← br.sh.engineTag.get).any fun (k, _) => (poolSharing k).isSome
  if !anyEngineTab s && !pooled && !(← br.sh.opBusy.get) && (← br.sh.engine.get).isSome then
    runOp br fun eng? => do
      if let some e := eng? then release br e (background := false)
      detach br
  -- a navigation request on a tab without an engine gets an answer at once
  let (loc, nav) := refuseNav s loc
  br.loc.set loc
  if loc.noEngineShown then return nav
  br.loc.set { loc with noEngineShown := true, recheckWhy := "", recheckWhySent := some "" }
  -- an untitled tab gets its engine once saved
  let why := if loc.restricted then "restricted"
    else if loc.noToolchain.isSome then "no toolchain"
    else if !s.cur.lang.hasEngine then s!"{s.cur.lang.name}"
    else if s.cur.isUntitled then "untitled"
    else if s.readOnly then "read-only" else "unreadable"
  let label := if !s.cur.lang.hasEngine && !loc.restricted then "engine: -"
    else s!"engine: - ({why})"
  let note := if loc.restricted then s!"({Trust.refusal .engine})"
    else if let some w := loc.noToolchain then s!"({w})"
    else s!"({why} file; no engine)"
  return #[{ path := some loc.path, engineLabel := some label, message := loc.noToolchain,
             engineRefusals := some #[],
             checkLabel := some "check: -", diagnostics := some #[],
             engineRun := some (if loc.restricted then .restricted else .none),
             recheckWhy := some "",
             checkRun := some .none,
             goalsText := some #[note],
             goals := some ({ note? := some note }, s.buf.cur) }] ++ nav

/-- The ` L42` (1-based) of the label when elaboration is at 0-based line 41. There is nothing when
the engine is idle, when the line is unknown, or after an error. -/
def progressTagOf (progress? : Option Nat) (errored : Bool) : String :=
  match progress?, errored with
  | some l, false => s!" L{l + 1}"
  | _, _ => ""

/-- ` (pid N) rss=NM` from the supervised engine's label `supervised (pid N) rss=NM`. -/
def supervisedDetail (label : String) : String :=
  match label.splitOn " (pid " with
  | _ :: rest :: _ => s!" (pid {rest}"
  | _ => ""

/-- Why the Comparator audit gives no verdict for a file whose engine does not run. -/
def auditStoppedWhy : String := "its engine stopped; Restart Engine checks the file again"

/-- The message when a references request waits for the file to be checked. -/
def refsWaitMessage : String := "Finding references when the file is checked…"

/-- `cur` (the state that `onDocSwitched` reset for the document that the user switched to) with the
view state for each document of `snap`. `snap` is the `Local` of the same document when its tab was
left. It has the versions and the text that its kept engine holds, its diagnostics, its labels, and
the records of its project and check. The engine is read again on the next poll (`wasBusy`), as
after any switch. -/
def restoreDoc (cur snap : Local) : Local :=
  { cur with
    version := snap.version, sentLines := snap.sentLines, lastDiags := snap.lastDiags,
    openCheckDone := snap.openCheckDone, kernelRetries := snap.kernelRetries,
    checkWanted := snap.checkWanted, armed := snap.armed, staleUntilIdle := snap.staleUntilIdle,
    projectShown := snap.projectShown, toolchainTag := snap.toolchainTag,
    toolchain := snap.toolchain,
    projectWarning := snap.projectWarning,
    lastCheckLabel := snap.lastCheckLabel,
    lastCheckRun := snap.lastCheckRun, restartAt := snap.restartAt,
    rebuilt? := snap.rebuilt?, importedAt := snap.importedAt, reopenedAt? := snap.reopenedAt?,
    lakeFor? := snap.lakeFor?, importStamp? := snap.importStamp? }

/-- Equality of engine strings alone does not identify a saved file. A different physical
layout, publication or lifetime also invalidates a result. -/
def sameSource (source current : Option CheckSource) : Bool :=
  source.isSome && source == current

/-- The request number also distinguishes two checks started in one engine epoch. -/
def Local.acceptAnswer (l : Local) (d : EditorDoc) (request latest : Nat) : Bool :=
  request == latest && sameSource l.checkSource? d.checkSource? &&
    l.checkRunGen? == l.sentGen && l.sentGen == some d.editGen && sameLines l.sentLines d.buf.lines

/-- `cur` with the verdict of the re-check of `snap`, moved to op epoch `epoch`, the epoch of the
switch that showed the document again. `snap` is the `Local` of the same document when its tab was
left. The verdict is kept only when it described the text of that moment and was not taken back
after that. `sendHidden` drops it when the text of the tab was given to its engine again (also on a
reload from the disk).

This applies when the kept engine still holds that text (`sameText`: nothing was sent on the
return). Else the result is `cur` without the verdict label of the re-check (`CheckRun.isVerdict`),
which then describes a different version. The kept verdict carries the declaration statuses
of the run it judged. A return to the same text can show these marks without a new check. -/
def restoreKernel (cur snap : Local) (epoch : Nat) (sameText : Bool) : Local :=
  -- a re-check's verdict label comes back only with the result it names (kept by `onDocSwitched`
  -- only when it described the text left, and only for that same text); else the label starts
  -- again from the initial one (`checkLabelSent`), never an older version's
  let keepCheck := sameText && snap.lastVerdict?.isSome
  let cur := if !keepCheck && cur.lastCheckRun.any CheckRun.isVerdict then
      { cur with lastCheckLabel := none, lastCheckRun := none } else cur
  if !sameText then { cur with lastVerdict? := none, checkSource? := none } else
  { cur with checkSource? := snap.checkSource?,
             lastVerdict? := snap.lastVerdict?.map fun (_, v) => (epoch, v) }

/-- True if the worker of a document must start again after a build of its workspace finished. This
is true when its last check failed at the imports (an error on the first line), or its project
warned (an import not built). -/
def needsRestartAfterBuild (l : Local) : Bool :=
  l.projectWarning || l.lastDiags.any fun d => d.severity == .error && d.range.start.line == 0

/-- After a build of the workspace at `root` finished, a restart is marked in some kept engines.
These are the kept engines of documents of that workspace, other than the shown document
(`activeKey`), whose view state satisfies `needsRestartAfterBuild`. The restart runs when the tab is
shown again (`restoreDoc` carries `restartAt`). The worker of a hidden tab is not restarted
immediately. Thus a build does not start the elaboration of each kept worker side by side. -/
def markRestartAfterBuild (br : Bridge) (root : System.FilePath) (activeKey : String) :
    IO Unit := do
  let rootR ← realOr root
  for m in (← br.sh.pool.get).members do
    if m.key == activeKey then continue
    let some r := m.state.root | continue
    let some sn := m.state.snap | continue
    if !needsRestartAfterBuild sn || (← realOr r) != rootR then continue
    br.sh.pool.modify (·.modifyState m.key fun st =>
      { st with snap := some { sn with restartAt := some 0, projectWarning := false } })

/-- The tail of the engine label with more than one kept worker: ` (pid N, K workers) rss=TM`. This
is the pid of the active worker, how many workers are kept, and their memory together. With one
worker or none, it is `single` (the ` (pid N) rss=NM` of the active worker itself). -/
def poolDetail (single : String) (workers : Nat) (totalMb? : Option Nat) : String :=
  if workers ≤ 1 then single else
  let pid := match single.splitOn " (pid " with
    | _ :: rest :: _ => ((rest.splitOn ")").headD "")
    | _ => ""
  let head := if pid.isEmpty then s!" ({workers} workers)" else s!" (pid {pid}, {workers} workers)"
  match totalMb? with
  | some t => s!"{head} rss={t}M"
  | none => head

/-- The mark of the engine item when the engine holds a finished check: a word, not a tick. -/
def idleMark : String := "idle"

/-- The tag after the mark of the engine item when the engine finished a file that Lake gave no
answer for (`EngineRun.noProject`). The file was elaborated without the settings of the project. -/
def noProjectTag : String := " [no project settings]"

/-- The tag after the busy mark when the engine finished the text and the answer of Lake for the
file itself is still to come. The engine started with the settings of an earlier answer, for the
file or for a different one of the project (`Project.startSetup`). The file counts as still in the
check until Lake confirms them. -/
def awaitingLakeTag : String := " [awaiting Lake]"

/-- The tag after the mark of the engine item when the file is checked and leancad still computes in
the process of the engine (`Engine.EngineStatus.computing`). That process uses a core, and in the
embedded engine it is the editor. -/
def computingTag : String := " [leancad computing]"

/-- The status detail `supervised ○ (not answering)`. It shows when the engine of the followed
document states a finished check, but gave no answer about its inputs. Its worker is stopped or
hangs. -/
def notAnsweringNote : String := "not answering"

/-- Why the tab of a file is not confirmed when it was hidden before Lake answered for the file
(`EngineRun.awaitingLake`). -/
def awaitingLakeWhy : String :=
  "Lake had not answered for this file yet; its engine started with the settings of an \
    earlier answer"

/-- The message when a document's worker stopped and a new one took its place. -/
def workerRestartedMessage : String :=
  "Engine worker stopped and was restarted: the diagnostics shown are from before, \
    until the file is checked again"

/-- What the message of an engine error says when the worker stopped again after its one automatic
restart: the file is not checked. Only a finished check arms the restart again. -/
def stoppedAgainNote : String := "stopped again after its one automatic restart; "

/-- The note of the infoview when the worker of the document is stopped
(`Engine.EngineStatus.stopped`). -/
def stoppedGoalsNote : String :=
  "The worker for this file stopped: no goals until the file is edited or the engine restarts"

/-- How often (ms) the bridge reads the pool's memory for the status bar (the workers' own
samples are refreshed every few seconds by their watchdogs). -/
def memoryPollMs : Nat := 2000

/-- How often (ms) the bridge checks the pool against the open tabs (`poolUpkeep`). -/
def upkeepMs : Nat := 250

/-- The documents of the open tabs of the two editor groups that use an engine (their keys,
`docKey`). Also the documents shown in a group (the active tab of each group). -/
def openEngineDocs (br : Bridge) (s : State) : IO (Array String × Array String) := do
  let groups := #[(s.docs, s.active)] ++ (s.other?.map fun g => #[(g.docs, g.active)]).getD #[]
  let mut held := #[]
  let mut shown := #[]
  for (docs, active) in groups do
    for h : i in [0:docs.size] do
      let d := docs[i]
      if d.usesEngine then
        let k := (← docKey br d.doc.path).toString
        held := held.push k
        if i == active then shown := shown.push k
  return (held, shown)

/-- The kept engines of the open tabs, other than the focused tab (`focus`, its key), whose text
generation is not that of their engine. For example, a tab was loaded again from the disk when it
was hidden (after a git checkout in a terminal). Or an edit was not sent before the tab was left.
Each such engine gets the text of the tab as an `update`, in one op: as `Engine.refresh` when the
tab has no unsaved changes, because that text came from the disk, and its check after an open runs
again when the tab is shown. The version is the version after that of the view state of its tab.
The view state forgets its verdict of the re-check and its declaration statuses.

A generation is a version in time, not a content. Thus a reload whose text is the text that the
engine holds is also given to the engine. When the tab is followed again, what it shows rests on a
new statement of its engine and a new re-check. It never rests on an answer of the generation
before. The op does not change the op epoch (`runOp` with `onActive := false`), because nothing of
the active document changed. An engine that does not take its text (its worker ended, or workspace
trust refuses the text) is closed, and its tab gets a new one when it is shown. This is not an error
of the active document. The `EditorDoc.editGen` of a tab is compared first, so an unchanged tab
costs nothing. -/
def sendHidden (br : Bridge) (s : State) (focus : Option String) : IO Unit := do
  let mut sends : Array (String × Engine.Engine × Nat × DocText × Nat × Bool) := #[]
  for d in s.allDocs do
    if !d.usesEngine then continue
    let k := (← docKey br d.doc.path).toString
    if focus == some k || sends.any (·.1 == k) then continue
    let some m := (← br.sh.pool.get).find? k | continue
    -- of several tabs that name one file, the one whose text the engine was handed
    if m.state.uid != 0 && m.state.uid != d.uid then continue
    if m.state.gen == some d.editGen then continue
    let t : DocText := { text := textOf d.buf d.doc.finalNewline, readAt? := d.doc.readAt }
    let some sn := m.state.snap | continue
    let v := sn.version + 1
    -- a clean tab's new text is its file's (a reload): elaborated afresh, checked as after an open
    let fresh := d.checkSource?.isSome
    sends := sends.push (k, m.engine, v, t, d.editGen, fresh)
    br.sh.pool.modify (·.modifyState k fun st =>
      { st with snap := some { sn with version := v, lastVerdict? := none, lastCheckLabel := none,
                                       lastCheckRun := none, lastDecl? := none,
                                       openCheckDone := sn.openCheckDone && !fresh } })
  if sends.isEmpty then return
  -- not an op on the active document: its epoch, and with it its re-check verdict, stays
  runOp br (onActive := false) fun _ => do
    for (k, e, v, t, gen, fresh) in sends do
      try
        t.giveTo e v fresh
        br.sh.pool.modify (·.modifyState k fun st => { st with text := t.text, gen := some gen })
      catch _ => closeMember br k

/-- The pool against the open tabs, at most every `upkeepMs`:

* the engine of a document that no tab holds now is shut down. When a tab closes, its worker stops.
  An engine for each project closes that document, and it is shut down with the last tab of its
  project;
* each kept engine gets its level: active when its document is shown in an editor group, else parked
  (`Engine.setParked`);
* the kept engine of a tab other than the focused tab gets the text of its tab when it changed
  (`sendHidden`).

Nothing occurs when an op is in flight. Thus the active engine is never taken from under the op. -/
def poolUpkeep (br : Bridge) (s : State) (loc : Local) (now : Nat) : IO Local := do
  if now < loc.lastUpkeepMs + upkeepMs || (← br.sh.opBusy.get) then return loc
  let loc := { loc with lastUpkeepMs := now }
  let pool ← br.sh.pool.get
  if pool.size == 0 then return loc
  let (held, shown) ← openEngineDocs br s
  -- a document that a link in the project leads to is outside the project's folder: the engine for
  -- each project that holds it is found by its list, and stands in with the project's folder
  let withProjects (docs : Array String) : Array String :=
    docs ++ pool.members.filterMap fun m =>
      if m.key.startsWith "project:" && m.state.docs.any docs.contains then
        some (m.key.drop 8).toString else none
  let (heldIn, shownIn) := (withProjects held, withProjects shown)
  for key in pool.unheld heldIn do closeMember br key
  -- a per-project engine closes the documents of its project no tab holds any more
  for m in (← br.sh.pool.get).members do
    let gone := m.state.docs.filter (!held.contains ·)
    if gone.isEmpty then continue
    for d in gone do releaseDoc br m.engine d
    br.sh.pool.modify (·.modifyState m.key fun st =>
      { st with docs := st.docs.filter (held.contains ·) })
  for (key, parked) in (← br.sh.pool.get).levelChanges shownIn do
    if let some m := (← br.sh.pool.get).find? key then
      m.engine.setParked parked
      br.sh.pool.modify (·.setLevel key parked)
  -- the kept engines of the other tabs get the text their tab holds now
  let focus ← if loc.noEngine then pure none else pure (some (← docKey br loc.path).toString)
  sendHidden br s focus
  return loc

/-- Tells the questions to Lake which document is in front (`LakeTurns.setFront`), and ends those
about a document whose tab was closed since the last poll. -/
def lakeUpkeep (br : Bridge) (s : State) (loc : Local) : IO Local := do
  Project.LakeTurns.setFront (← Project.absolutize loc.path)
  let tabs := s.allDocs.map (·.doc.path)
  if tabs == loc.tabs then return loc
  for path in loc.tabs do
    if tabs.contains path then continue
    let file ← Project.absolutize path
    Project.LakeTurns.endFor file
    if let some info := (← br.sh.project.get).filter (·.checkFile? == some file) then info.endCheck
  return { loc with tabs }

/-- The kept workers and their memory (`EngineUpdate.workers`), when they changed after `loc` last
sent them, at most every `memoryPollMs`. Also the total for the engine label. -/
def poolMemory (br : Bridge) (loc : Local) (now : Nat) :
    IO (Local × Option (Array EngineWorker)) := do
  if now < loc.lastMemMs + memoryPollMs then return (loc, none)
  let pool ← br.sh.pool.get
  let us ← pool.usage
  let loc := { loc with lastMemMs := now }
  if us == loc.workersSent then return (loc, none)
  -- each worker under the path its tab shows (the key is the canonical one); a project's server
  -- under its project's folder
  let shown (k : String) := ((pool.find? k).map (·.state.shown)).getD k
  return ({ loc with workersSent := us },
    some (us.map fun u =>
      if u.key.startsWith "project:" then
        { file := (u.key.drop 8).toString, mb? := u.mb?, parked := u.parked, server := true }
      else { file := shown u.key, mb? := u.mb?, parked := u.parked }))

/-! ### The inputs of a check

A document shows as checked only when these conditions are true:

* its engine confirms that the build products that its check imported are the ones on disk
  (`Engine.inputs`);
* the settings of the project are the ones that the engine was created for (`settingsToken`);
* IDEiL watches every input of the check: the engine listed every build product that the check
  imported, and the scan of the settings was complete. Else the finished check is
  `EngineRun.uncovered` with the reason (`Local.inputsGap?`, `Guard.settingsGapOf`).

The bridge asks the active engine about every input one time in each op epoch before it reports
`EngineRun.ready`. After that it asks about two parts of the inputs on two intervals
(`Engine.InputsScope`): the part `own` (the workspace's own build products and those of its
dependencies outside `.lake/packages`) and the part `packages` (the build products under
`.lake/packages`), each every `inputsIntervalMs` of the measured time of its own rounds, so that it
takes at most one part in `Config.inputsCoreShare` of one core up to `Config.inputsCeilingMs`. The
part `own` of most workspaces stays at `Config.inputsPollMs`. It asks about every input at once
when a build ends, when the window comes back to the front, after a save and when the settings of
a project change (`askInputs`). The kept engines of the other tabs are asked only when a build ends.
Such a tab shows no positive mark, and its engine is asked when its tab is shown. Each round also
compares the settings of the project of each engine.

An answer of `changed` restarts the engine of the active document. It takes back what the engine of
a hidden document said (`Guard.qualify`), with a restart for when its tab is shown. Changed settings
open the active document again with its project looked up again, and take back what the other
engines of that project said.

**A record never says more than the bridge knows.** The record of an engine holds a statement that
claims a finished check only in one case. The last thing that the bridge learned from or about that
engine must be a confirmation. Whatever else it learns takes the statement back in the record at
that moment (`Guard.qualify`). This applies to the engine in front and to a kept engine alike. Thus
no later reader must notice it. These are the things that take a statement back:

* no answer about its inputs (`noAnswerWhy`);
* an answer `changed`;
* changed settings;
* a path that leads to a different file;
* a different run;
* a status that shows an error, a stop or a different finished version (`liveVerdict`, written back
  by `publish`). The status step says `stopped` of the followed document itself.

The row of the followed tab is made from that same record when its engine is not confirmed
(`takenBack?`). -/

/-- The message when the active document is opened and checked again because of `why`. -/
def checkingAgain (why : String) : String := s!"Checking again: {why}"

/-- The message when the active document is checked again because an import was rebuilt. -/
def inputsChangedMessage (what : String) : String :=
  s!"Checking again: {what} was rebuilt since this file was checked"

/-- Why the check of a document is not confirmed when a settings file of its project changed after
its engine was created. -/
def settingsWhy : String :=
  "its project's settings changed since this file was checked"

/-- Why the check of a document is not confirmed after its path leads to a different file than its
engine opened. A symbolic link on the path was given a different target. -/
def identityWhy : String := "its path leads to another file than the one that was checked"

/-- Why a document's check is not confirmed when its engine gave no answer about its inputs. -/
def noAnswerWhy : String := "its engine does not answer"

/-- Why the followed document is opened anew when no engine is kept for the file its path leads
to. -/
def noEngineWhy : String := "no engine was kept for the file its path leads to"

/-- Why the check of a document is not confirmed after its project was built and its engine does not
list what it imported. -/
def builtWhy : String := "the project was built since this file was checked"

/-- Why a finished check of one of IDEiL's own engines is not confirmed as current when the engine
lists nothing that the check imported (`Engine.InputsState.untracked`). -/
def noListWhy : String := "its engine listed no imports"

/-- The tag of the engine item for a finished check of which IDEiL cannot watch every input
(`EngineRun.uncovered`, `why`). -/
def uncoveredTag (why : String) : String := s!" [not confirmed: {why}]"

/-- Why the check of a hidden document is not confirmed now after `i`, the answer of its engine
about its inputs. `afterBuild` means that the round followed a build. `tracks` means that the engine
lists its imports. The result also tells if its engine restarts when the tab is shown. The value
`none` means still confirmed. -/
def unconfirmedWhy (i : Engine.InputsState) (afterBuild tracks : Bool) :
    Option (String × Bool) :=
  match i with
  | .changed what => some (s!"{what} was rebuilt since this file was checked", true)
  | .unchanged _ | .incomplete _ => none
  | .untracked =>
    if afterBuild then some (builtWhy, true)
    else if tracks then some ("its engine has not reported a finished check", false)
    else none

/-- One engine to ask in a round (`startInputs`). It has its key (`InputsAnswer.key`), if it is
asked as the engine in front and at which op epoch, the engine and its record. -/
structure InputsAsk where
  /-- The engine's pool key (`""` outside the pool). -/
  key : String
  /-- True if the engine was asked as the engine in front. -/
  front : Bool
  /-- The op epoch at the question (`0` when not in front). -/
  epoch : Nat
  /-- The part of the inputs asked about (`Engine.InputsScope`). -/
  scope : Engine.InputsScope := .all
  /-- The engine. -/
  engine : Engine.Engine
  /-- Its record, when it has one. -/
  guard? : Option (IO.Ref Guard)

/-- The least time (ms) that a periodic round of questions about the inputs of the followed
document `doc` counts as: the test hook `inputsCostFloor` (`<file name>=<ms>`) for a document of
that file name, else `0` (always `0` in the product, which reads no hook). -/
def costFloor (doc : String) : IO Nat := do
  let some v ← Ideil.Rt.TestHooks.get .inputsCostFloor | return 0
  match v.splitOn "=" with
  | [name, ms] =>
    return if (System.FilePath.mk doc).fileName == some name then ms.toNat?.getD 0 else 0
  | _ => return 0

/-- Asks engines about their inputs on one background task (single-flight). These are the engines of
`asks`: the engine in front with the op epoch, and kept engines. The answers are left in
`Shared.inputsAnswers`. An engine that throws, or that did not answer when the wait for the answers
ends, gave none.

On the same task, the settings of each project in `tokens` are read again (`settingsToken`). Each
entry has the pool key (`""` for the engine in front) and a path of its project. It also has the
number from the creation of the engine. The keys whose number is different now are left in
`Shared.settingsChanged`, with the number compared.

`cost?` is where the time the engine in front took to answer goes (`Shared.ownCosts` or
`Shared.pkgCosts`, through `PartCosts.push`), with the followed document and op epoch it is measured
for, for a periodic round of one part; `none` for every other round. The reading of the settings is
not part of it. An engine in front that answers after the round stopped waiting
(`Config.inputsAnswerMs`) adds its whole time when its answer comes: its question ran to the end,
and the next round is asked once it has returned, so the interval stretches by what the round
really took. An engine that threw, or never returns, adds nothing. -/
def startInputs (br : Bridge) (asks : Array InputsAsk) (afterBuild : Bool)
    (tokens : Array (String × System.FilePath × UInt64) := #[]) (counts : Bool := true)
    (cost? : Option (IO.Ref PartCosts × String × Nat) := none) : IO Unit := do
  br.sh.inputsBusy.set true
  let _ ← IO.asTask (prio := .dedicated) do
    try
      -- one reading per folder in a round
      let mut seen : Array (Option System.FilePath × UInt64) := #[]
      for (k, p, t) in tokens do
        let now ← match seen.find? (·.1 == p.parent) with
          | some (_, n) => pure n
          | none => do
            let n ← try settingsToken p catch _ => pure t
            seen := seen.push (p.parent, n)
            pure n
        if now != t then br.sh.settingsChanged.modify (·.push (k, t))
      -- every engine is asked on a task of its own, and the round waits for the answers only
      -- `Config.inputsAnswerMs`: an engine that has not answered by then (its worker is stopped
      -- or hangs) counts as one that cannot say (`untracked`), is not asked again while that
      -- question is still out (`Shared.inputsSilent`), and holds up no other engine's answer
      -- (each question with a cell its task fills when the engine has answered, before the task
      -- takes the engine off the list of silent ones: the round reads the cell, so an engine
      -- that the round puts on that list is always taken off it by its own task afterwards)
      -- (the time the engine in front took to answer, for the interval of the periodic rounds:
      -- taken once, by the round when the answer came in time, else by the question's own task
      -- when it returns; `measured` before `over` on one side, `over` before `measured` on the
      -- other, so at least one of the two sees the other's write, and `taken` lets one of them
      -- add it)
      let measured ← IO.mkRef (none : Option Nat)
      let over ← IO.mkRef false
      let taken ← IO.mkRef false
      let takeCost : IO Unit := do
        if let some (cost, doc, epoch) := cost? then
          if let some ms ← measured.get then
            if !(← taken.modifyGet fun t => (t, true)) then
              let floor ← costFloor doc
              cost.modify (PartCosts.push br.cfg.inputsCostWindow · doc (max ms floor) epoch)
      -- (a round without an engine in front has the time of the kept engines)
      let timed (a : InputsAsk) : Bool := a.front || asks.all (!·.front)
      let mut waiting : Array (InputsAsk × IO.Ref (Option (Option Engine.InputsState))) := #[]
      for a in asks do
        let k := a.key
        let e := a.engine
        let cell ← IO.mkRef (none : Option (Option Engine.InputsState))
        let _ ← IO.asTask (prio := .dedicated) do
          let s0 ← IO.monoMsNow
          -- (an engine that throws gave no answer)
          let i ← try some <$> e.inputs a.scope catch _ => pure none
          if timed a && i.isSome then measured.set (some ((← IO.monoMsNow) - s0))
          cell.set (some i)
          -- (an answer after the round stopped waiting: its time is added here)
          if timed a && (← over.get) then takeCost
          br.sh.inputsSilent.modify (·.filter (· != k))
        waiting := waiting.push (a, cell)
      let deadline := (← IO.monoMsNow) + br.cfg.inputsAnswerMs
      while !(← waiting.allM fun (_, c) => return (← c.get).isSome) &&
          (← IO.monoMsNow) < deadline do
        IO.sleep 5
      over.set true
      for (a, cell) in waiting do
        let answer (i : Option Engine.InputsState) : InputsAnswer :=
          { key := a.key, front := a.front, epoch := a.epoch, afterBuild, guard? := a.guard?,
            answer := i }
        match ← cell.get with
        | some i => br.sh.inputsAnswers.modify (·.push (answer i))
        | none =>
          -- an answer that comes after this is read by nobody: the engine is asked again once
          -- its question has returned
          br.sh.inputsSilent.modify fun ks => if ks.contains a.key then ks else ks.push a.key
          -- (answered meanwhile: its task may have taken it off the list before it was put
          -- there, so it is taken off here; a task that answers after this takes it off itself)
          if (← cell.get).isSome then br.sh.inputsSilent.modify (·.filter (· != a.key))
          br.sh.inputsAnswers.modify (·.push (answer none))
      -- (a round that did not ask the engine in front, the settings alone, measures nothing; an
      -- engine in front that has not answered yet adds its time when it does)
      takeCost
      if counts then br.sh.inputsRounds.modify (· + 1)
    finally
      br.sh.inputsBusy.set false

/-- The pool key of the engine whose document is that of the shown tab: that of the active engine
(`Shared.activeKey`). There is none when the shown tab has no engine (a Markdown tab, a restricted
tab). The engine that was active before it is then the engine of a hidden tab, asked as the others
are. -/
def shownKey (br : Bridge) (loc : Local) : IO (Option String) := do
  if loc.noEngine then return none
  br.sh.activeKey.get

/-- Why the check of a document is not confirmed after `what`, which it imported, was built again.
-/
def rebuiltWhy (what : String) : String := s!"{what} was rebuilt since this file was checked"

/-- How many times in a row an engine imports again because of the same import, with no check
between them that confirms its inputs. A build writes the files of a module one after the other, so
two can be necessary. -/
def maxRebuilt : Nat := 3

/-- How long (ms) the next restart of an engine waits when `n` restarts in a row for the same import
did not settle its files. -/
def rebuiltDelayMs (n : Nat) : Nat := 1000 * n

/-- Why the check of a document is not confirmed when its engine imported again `maxRebuilt` times
because of `what` and then named `what` again. Its files do not settle (a modification time in the
future), and another restart would end in the same state. -/
def stillRebuiltWhy (what : String) : String :=
  s!"the compiled files of {what} are not those that this file was checked with, also after a \
    restart; Restart Engine checks again"

/-- The key the engine in front is asked and kept silent under (`InputsAnswer.key`): its pool key,
`""` for an engine outside the pool. -/
def frontKey (br : Bridge) : IO String := return (← br.sh.activeKey.get).getD ""

/-- Gives up the re-check in flight in this case. Its engine gave no answer about its inputs, and
its document is not the document that `loc` follows. The engine gave no answer when its key is among
the silent keys, or what its record holds was taken back with `noAnswerWhy`.

That answer is not taken in any case. A tab that is left when its re-check runs owes the re-check,
and the re-check runs again when the tab is shown. Thus the re-check of the shown tab does not wait
behind a worker that is stopped or hangs. The re-check that was given up leaves no answer when it
ends (`Shared.checkOwner`). -/
def dropSilentCheck (br : Bridge) (loc : Local) : IO Unit := do
  if !(← br.sh.checkBusy.get) then return
  let some (_, g?, path, key) ← br.sh.checkOwner.get | return
  if path == loc.path then return
  let silentKey := (← br.sh.inputsSilent.get).contains key
  let takenBack ← match g? with
    | some g => do
      match ← Guard.saidOf g (← docKey br path).toString with
      | some sd => pure (sd.verdict.engine.any fun (e, _) => e == .unconfirmed noAnswerWhy)
      | none => pure false
    | none => pure false
  if silentKey || takenBack then
    br.sh.checkOwner.set none
    br.sh.checkBusy.set false

/-- Takes the answers about the inputs of the engines and the settings of their projects
(`startInputs`):

* **No answer**: the engine threw, or stayed silent past `Config.inputsAnswerMs` (its worker ended,
  is stopped or hangs). What the engine said is taken back in its record (`Guard.qualify`,
  `noAnswerWhy`), in front or kept. The followed document is not confirmed.
* The engine in front, at the current op epoch: `changed` takes back what it said, schedules its
  restart now and says why. When the last restarts were for the same import and no check confirmed
  its inputs since then (`Local.rebuilt?`), the restart waits (`rebuiltDelayMs`), and after
  `maxRebuilt` of them there is none, but a reason (`stillRebuiltWhy`). Else a state that no restart
  changes would give restarts without end. The count starts again after a build that IDEiL ran. Any
  other answer confirms the epoch (`Local.inputsEpoch?`). An answer of the engine in front that
  comes at a different epoch confirms nothing. But `changed` in it still takes back what the engine
  said.
* The engine of a hidden tab: when its check is not confirmed now (`unconfirmedWhy`), what it said
  is taken back in its record. A restart is marked for when its tab is shown.
* Changed settings: the engine in front is asked about every input in the next round
  (`Local.inputsAllNow`), and what the engine said is taken back. The followed document is to be
  opened again (`Local.reopen?`). The engine of a different tab is not used again
  (`DocMember.stale`, and an engine shared by the documents of a project is closed). -/
def takeInputs (br : Bridge) (_s : State) (loc : Local) (now : Nat) :
    IO (Local × Array EngineUpdate) := do
  let mut loc := loc
  let mut ups : Array EngineUpdate := #[]
  let activeKey ← shownKey br loc
  -- the projects' settings: a changed manifest or lakefile can come with other packages (a
  -- `lake update`), so the engine in front is asked about every input at once
  let changedSettings ← br.sh.settingsChanged.swap #[]
  if !changedSettings.isEmpty then loc := { loc with inputsAllNow := true }
  for (key, token) in changedSettings do
    if key.isEmpty then
      -- (still the engine that was asked about: not one created since)
      let g? ← br.sh.guard.get
      let same ← match g? with
        | some g => pure ((← Guard.tokenOf g) == token)
        | none => pure false
      if same && !loc.noEngine && loc.reopen?.isNone then
        if let some g := g? then Guard.qualify g settingsWhy
        loc := { loc with reopen? := some settingsWhy }
    else
      if activeKey == some key then continue
      let some m := (← br.sh.pool.get).find? key | continue
      if (← Guard.tokenOf m.state.guard) != token || m.state.stale then continue
      Guard.qualify m.state.guard settingsWhy
      if poolSharing m.state.kind == some Engine.Sharing.perProject then closeMember br key
      else br.sh.pool.modify (·.modifyState key fun st => { st with stale := true })
  let answers ← br.sh.inputsAnswers.swap #[]
  if answers.isEmpty then return (loc, ups)
  let epoch ← br.sh.opEpoch.get
  -- a kept engine whose tab is hidden is checked again when the tab is shown
  let restartWhenShown (key : String) : IO Unit := do
    if key.isEmpty || activeKey == some key then return
    br.sh.pool.modify (·.modifyState key fun st =>
      { st with snap := st.snap.map fun sn => { sn with restartAt := some 0 } })
  for a in answers do
    -- asked as the engine in front, and still the question of this epoch (every op on the engine
    -- in front and every switch moves it)
    let front := a.front && a.epoch == epoch && !loc.noEngine
    -- no answer: nothing the engine said is confirmed, wherever the engine is now
    let some i := a.answer
      | if let some g := a.guard? then Guard.qualify g noAnswerWhy
        if front then loc := { loc with inputsEpoch? := none }
        continue
    if a.front then
      if !front then
        -- an answer about another epoch confirms nothing; that an import was rebuilt is true of
        -- the engine whatever happened since
        if let .changed what := i then
          if let some g := a.guard? then Guard.qualify g (rebuiltWhy what)
          restartWhenShown a.key
        continue
      match i with
      | .changed what =>
        let before := match loc.rebuilt? with
          | some (m, n) => if m == what && !a.afterBuild then n else 0
          | none => 0
        if before ≥ maxRebuilt then
          loc := { loc with inputsEpoch? := some a.epoch,
                            inputsGap? := some (stillRebuiltWhy what) }
          continue
        if let some g := a.guard? then Guard.qualify g (rebuiltWhy what)
        if loc.restartAt.isNone then
          loc := { loc with restartAt := some (now + rebuiltDelayMs before), inputsEpoch? := none,
                            rebuilt? := some (what, before + 1),
                            recheckWhy := rebuiltWhy what }
          ups := ups.push { path := some loc.path, message := some (inputsChangedMessage what) }
      | .untracked =>
        -- an engine that lists no imports: its documents are checked again after a build
        if a.afterBuild && loc.kind == .external && loc.restartAt.isNone then
          if let some g := a.guard? then Guard.qualify g builtWhy
          loc := { loc with restartAt := some now, inputsEpoch? := none }
        -- (one of IDEiL's own engines that lists nothing for a check it states finished: what
        -- the check rests on is not watched)
        else
          let gap? := if loc.kind == .external then none else some noListWhy
          loc := { loc with inputsEpoch? := some a.epoch, inputsGap? := gap? }
      | .unchanged _ =>
        loc := { loc with inputsEpoch? := some a.epoch, inputsGap? := none, rebuilt? := none }
      | .incomplete why =>
        loc := { loc with inputsEpoch? := some a.epoch, inputsGap? := some why, rebuilt? := none }
    else
      if activeKey == some a.key then continue
      let some m := (← br.sh.pool.get).find? a.key | continue
      let some (why, restart) := unconfirmedWhy i a.afterBuild (m.state.kind != .external)
        | continue
      -- what the engine said of its documents is taken back, in its own record
      Guard.qualify m.state.guard why
      if restart then restartWhenShown a.key
  return (loc, ups)

/-- The tabs that the shown result of the Comparator audit rests on, or the answers that an audit in
progress has already (`EditorDoc.uid`). -/
def auditTabs (s : State) : Array Nat :=
  (if s.panel.auditRows.isEmpty then s.auditCache else s.auditOf).map (·.version.1)

/-- Starts the next round of questions about the inputs of the engines when one is due and none is
in flight. It asks these engines:

* the active engine (`active?`, given only when it states its check finished), about **every
  input** (`Engine.InputsScope.all`) at once when its epoch is not confirmed (the first question
  of an op epoch, which makes the engine's list), after a build, and when a round of every input is
  asked for (`Local.inputsAllNow`: the window came back to the front, a file was saved, the
  settings of a project changed);
* else the active engine about **one part** when its interval is over: the part `own` every
  `inputsIntervalMs` of its own measured time (`leastCost` of `Shared.ownCosts`, of the rounds
  measured for the followed document only: a document that just became the followed one starts at
  `Config.inputsPollMs`), which is
  `Config.inputsPollMs` while a round of it takes at most a share of `Config.inputsCoreShare`, and
  at most `Config.inputsCeilingMs`; the part `packages` in the same way from its own measured time
  (`Shared.pkgCosts`), and not before the test hook's floor (`inputsPackagesFloorMs`, the test
  build only). The part `own` goes first when both are
  due; the part `packages` follows in the next round. Only these periodic rounds of one part are
  measured (`startInputs`, `cost?`);
* after a build (`Local.inputsSweep`): each kept engine of a different tab that claims a finished
  check (`Guard.claims`), about every input;
* in each periodic round, about the same part: the kept engine of each tab of `watched` that claims
  a finished check. These are the tabs that a shown result of the Comparator audit rests on
  (`auditTabs`).

A kept engine is asked at no other time. Its tab shows no positive mark (`State.verdictOf`), and the
engine is asked before anything is said of it after its tab becomes the followed tab. Every
`Config.inputsPollMs`, and in each periodic round, a round also compares the settings of the
project of each kept engine and of the followed document (`startInputs`), with no question to an
engine when none is due. A round of every input that is asked for while no engine in front states
a finished check is dropped: that engine is asked about every input when it states one, because its
op epoch is then not confirmed. -/
def askInputs (br : Bridge) (loc : Local) (now : Nat) (active? : Option Engine.Engine)
    (watched : Array Nat := #[]) : IO Local := do
  if ← br.sh.inputsBusy.get then return loc
  let loc := if active?.isNone && !loc.inputsSweep then { loc with inputsAllNow := false } else loc
  let epoch ← br.sh.opEpoch.get
  let unconfirmed := active?.isSome && loc.inputsEpoch? != some epoch
  let cfg := br.cfg
  -- (each part from the shortest of its last rounds, so one slow round stretches nothing)
  let iv (costs : Array Nat) : Nat := inputsIntervalMs cfg.inputsPollMs cfg.inputsCoreShare
    cfg.inputsCeilingMs (leastCost cfg.inputsCostWindow costs)
  -- (only the rounds measured for the document followed now, in this op epoch, count)
  let doc := loc.path.toString
  let ownIv := iv ((← br.sh.ownCosts.get).of doc epoch)
  let pkgIv := max (← Ideil.Rt.TestHooks.nat .inputsPackagesFloorMs 0)
    (iv ((← br.sh.pkgCosts.get).of doc epoch))
  -- (the settings are compared every `inputsPollMs`, whatever the intervals of the inputs)
  let settingsDue := now ≥ loc.lastSettingsMs + cfg.inputsPollMs
  -- every input at once: the first question of an epoch, after a build, or asked for
  let sweep := loc.inputsSweep
  let whole := unconfirmed || sweep || loc.inputsAllNow
  let ownDue := now ≥ loc.lastOwnMs + ownIv
  let pkgDue := now ≥ loc.lastPkgMs + pkgIv
  if !whole && !ownDue && !pkgDue && !settingsDue then return loc
  let scope : Engine.InputsScope :=
    if whole then .all else if ownDue then .own else .packages
  let periodic := whole || ownDue || pkgDue
  let activeKey ← shownKey br loc
  -- (an engine whose last question is still out is not asked another; the engine in front is
  -- kept under its own key, so one that left the front silent holds up nothing of the next)
  let silent ← br.sh.inputsSilent.get
  let fk ← frontKey br
  let guard? ← br.sh.guard.get
  let front? : Option InputsAsk := match active? with
    | some e =>
      if silent.contains fk || !periodic then none
      else some { key := fk, front := true, epoch, scope, engine := e, guard? }
    | none => none
  let others := (← br.sh.pool.get).members.filter fun m =>
    some m.key != activeKey && !silent.contains m.key
  let hidden ← others.filterM fun m => Guard.claims m.state.guard
  -- the kept engines of the other tabs are asked only when a build ends: such a tab shows no
  -- positive mark, and its engine is asked before anything is said of it once it is shown. But the
  -- result of an audit is shown while its two tabs are hidden
  let picked : Array (Engine.Pool.Member DocMember) := if sweep then hidden
    else if periodic then hidden.filter (watched.contains ·.state.uid) else #[]
  -- the settings of every project an engine was created for
  let mut tokens : Array (String × System.FilePath × UInt64) := #[]
  if periodic || settingsDue then
    for m in others do
      if m.state.stale || m.state.shown.isEmpty then continue
      tokens := tokens.push (m.key, m.state.shown, ← Guard.tokenOf m.state.guard)
    if !loc.noEngine && !loc.switchWanted && epoch ≥ loc.switchEpoch && loc.reopen?.isNone &&
        !(← br.sh.opBusy.get) then
      if let some g ← br.sh.guard.get then tokens := tokens.push ("", loc.path, ← Guard.tokenOf g)
  let lastSettingsMs := if periodic || settingsDue then now else loc.lastSettingsMs
  -- (a round of every input looks at both parts)
  let lastOwnMs := if periodic && scope != .packages then now else loc.lastOwnMs
  let lastPkgMs := if periodic && scope != .own then now else loc.lastPkgMs
  let loc := { loc with inputsSweep := false, lastSettingsMs, lastOwnMs, lastPkgMs,
                        inputsAllNow := if whole && front?.isSome then false else loc.inputsAllNow }
  -- (a round of the settings alone, with a question to the engine in front not due, is no round
  -- of questions about the inputs: a reader that waits for the engines to be asked does not count
  -- it)
  let counts := periodic || active?.isNone
  if front?.isNone && picked.isEmpty && tokens.isEmpty then
    -- a round with no engine to ask is answered in full at once
    if counts then br.sh.inputsRounds.modify (· + 1)
    return loc
  let asks := front?.toArray ++ picked.map fun m =>
    ({ key := m.key, front := false, epoch := 0, scope := if sweep then .all else scope,
       engine := m.engine, guard? := some m.state.guard } : InputsAsk)
  -- only a periodic round of one part is measured, for the interval of that part
  let cost? := if whole then none
    else if scope == .own then some (br.sh.ownCosts, doc, epoch)
    else some (br.sh.pkgCosts, doc, epoch)
  startInputs br asks sweep tokens counts cost?
  return loc

/-- A build of a workspace ended. Nothing counts as confirmed until the engines were asked again
(`askInputs`, each engine immediately). -/
def afterBuild (loc : Local) : Local :=
  { loc with inputsSweep := true, inputsEpoch? := none }

/-- `loc` with nothing of the re-check results of its engine. The label is sent again (`check: -`),
the results and the items recorded on this visit (`Local.said`) go, and the check after open runs
again. This is for an engine that starts again. Examples are a restart, a new engine with the setup
of the file itself, or a worker that the engine replaced. What the run before it found was found
against the imports of that run. The caller also sends the tab empty declaration statuses
(`forgotStatuses`). Thus no mark of the run before stays in the gutter. -/
def forgetCheck (loc : Local) : Local :=
  { loc with openCheckDone := false, checkWanted := false,
             checkLabelSent := false, lastCheckLabel := none,
             lastCheckRun := none, lastVerdict? := none,
             lastDecl? := none, lastDeclGen? := none,
             lastDeclRun? := none, declWanted := false, kernelRetries := 0, said := {} }

/-- The declaration statuses that a tab gets when its engine starts a different run (`forgetCheck`):
none, of no text. Thus the marks of the run before leave the gutter until those of the new run
arrive. -/
def forgotStatuses : UIDeclStatuses := {}

/-- Why the check of a tab is not confirmed when its kept engine began a different run by itself.
Its worker was replaced because of its memory limit, or a loop that did not stop. -/
def newRunWhy : String := "its engine started again since this file was checked"

/-- Why the check of a tab is not confirmed when its engine, asked now, does not state its earlier
finished check. Its worker ended, does not answer, or is busy again. -/
def notStatedWhy : String := "its engine does not state a finished check"

/-- Why the check of a tab is not confirmed when its re-check had not ended when a different tab was
shown. The answer is not taken then, and the check runs when the tab is shown again. -/
def pendingWhy : String := "its second check had not ended when its tab was hidden"

/-- Why a tab that was in its check when it was hidden says nothing after its engine is not busy
now. What the engine found is read when the tab is shown. -/
def hiddenBusyWhy : String :=
  "it was being checked when its tab was hidden; the result is read when the tab is shown"

/-- `hiddenBusyWhy` of a tab that is on the screen, in the editor group that is not followed. -/
def besideBusyWhy : String :=
  "it was being checked when another file got the focus; the result is read when you click into it"

/-- `pendingWhy` of a tab that is on the screen, in the editor group that is not followed. -/
def besidePendingWhy : String :=
  "its second check had not ended when another file got the focus"

/-- `v`, the verdict of a tab that is on the screen and not followed, with words that do not call it
hidden. -/
def besideWords (v : DocVerdict) : DocVerdict :=
  { v with engine := v.engine.map fun
    | (.unconfirmed why, n) =>
      (.unconfirmed (if why == hiddenBusyWhy then besideBusyWhy
        else if why == pendingWhy then besidePendingWhy else why), n)
    | e => e }

/-- Why a tab's check is not confirmed when the engine of its file holds the text of another tab
that names the same file. -/
def otherTabWhy : String := "its file is open in another tab, whose text its engine holds"

/-- **What a statement is worth now, by the word of the engine itself.** `sd` is what the record of
engine `e` holds of a document that is not followed. The status of `e` is read here (it does not
block), and `lines` is the text that its tab holds now.

A statement that claims a finished check stands only when all of these are true:

* the text of the tab is the text that it was made of (`Said.lines`). The lines are the same by
  object or by content, whatever the version tags say;
* the engine is in the run that the statement was made in, has no error and is not stopped;
* for an engine that holds one document (`single`), it states that same version finished and is not
  busy;
* there is no re-check still pending behind it. The engine stands behind its own check then, so
  the record keeps the statement, and the verdict says this (`DocVerdict.onlyRecheck`).

A statement that the document is in its check stands only when the engine says that it is busy, in
that run. Any other case is `unconfirmed`, with the reason.

The result also has the note of the status read, which is given one time. It also has why the
statement is to be taken back in the record (`none`: it is not). This is when the engine itself does
not stand behind a statement that claimed something of a check now. The cause is a different run, an
error, a stop, a different finished version, or not busy now. No later reading of the engine can
make this good again. -/
def liveVerdict (e : Engine.Engine) (sd : Said) (single : Bool) (lines : Array String) :
    IO (DocVerdict × Option String × Option String) := do
  let st ← e.status
  let v := sd.verdict
  let un (why : String) : DocVerdict :=
    { v with engine := v.engine.map fun (_, n) => (EngineRun.unconfirmed why, n) }
  let halted := st.lastError.isSome || st.stopped
  let (v', back?) := match v.engine with
    | some (.ready, n) | some (.noProject _, n) | some (.uncovered _, n) =>
      -- the tab's text is the text the statement is of: the same lines, whatever its version
      -- tag says (a text changed since is changed since its last check)
      if !sameLines sd.lines lines then ({ v with engine := some (EngineRun.unread, n) }, none)
      else if st.run != sd.run then (un newRunWhy, some newRunWhy)
      else if halted then (un notStatedWhy, some notStatedWhy)
      else if single && (st.busy || st.finished.isNone || st.finished != sd.version) then
        (un notStatedWhy, some notStatedWhy)
      else if v.check.any (·.1.isPending) then
        ({ un pendingWhy with onlyRecheck := v.engine.any (·.1 == .ready) }, none)
      else (v, none)
    -- (while its tab is hidden, nothing takes the answer of Lake)
    | some (.awaitingLake, n) =>
      if !sameLines sd.lines lines then ({ v with engine := some (EngineRun.unread, n) }, none)
      else (un awaitingLakeWhy, none)
    | some (.busy, _) =>
      if single && st.busy && st.run == sd.run && !halted then (v, none)
      else (un hiddenBusyWhy, some hiddenBusyWhy)
    | _ => (v, none)
  return (v', st.note?, back?)

/-- The tabs of `paths` that `publish` makes a row for, in order: the index of the first tab of
each path, and whether workspace trust refuses its folder (`refused`). A later tab of a path that
came before is left out: the same path gives the same row. Each tab costs one look-up in a hash set
and one in `refused`, so the work is linear in the number of tabs. -/
def hiddenTabs (paths : Array String) (refused : Std.HashSet String) : Array (Nat × Bool) :=
    Id.run do
  let mut seen : Std.HashSet String := {}
  let mut out : Array (Nat × Bool) := #[]
  for h : i in [0:paths.size] do
    let p := paths[i]
    if seen.contains p then continue
    seen := seen.insert p
    out := out.push (i, refused.contains p)
  return out

/-- The kept engine of each document key: by the member's own key and by each document that its
engine holds (`DocMember.docs`), the first member in the pool's order. This is the member that
`Array.find?` on the members gives for that key, from one pass over the members. -/
def memberIndex (pool : Engine.Pool DocMember) :
    Std.HashMap String (Engine.Pool.Member DocMember) :=
  pool.members.foldl (init := {}) fun idx m =>
    (#[m.key] ++ m.state.docs).foldl (init := idx) fun idx k =>
      if idx.contains k then idx else idx.insert k m

/-- How often (ms) the rows of the tabs that are not followed are read again from their engines,
whatever occurred. It is four times `Config.holdMs` (one second). Such a tab shows no positive mark,
so this reading only moves it between the states that are not positive (`·`, `?`, `⟳`, `Δ`).
-/
def hiddenHoldMs (cfg : Config) : Nat := 4 * cfg.holdMs

/-- **The one place where what the tabs show is made** (`EngineUpdate.board`): the rows of the board
from the records of the engines, and nothing else. `active?` is the row of the followed tab, the
reading of its engine on this poll (or what a tab without an engine says).

The rows of the other tabs that use an engine are read again at these times:

* when a record changed (`Shared.rev`);
* when it is possible that trust changed (`Shared.trustDue`);
* every `hiddenHoldMs`, whatever occurred.

None of these rows is published as `ready` (`DocVerdict.notFollowed`). Only the row of the followed
tab, read from its engine on this poll, can be `ready`. The rules are these:

* the identity of the file of each open tab is read from the disk (`rekey`);
* when trust is due, workspace trust is asked for each such tab (kept in `Local.refused`). A tab of
  a refused folder says `restricted`;
* a tab that names the file that the followed tab names (two tabs of one file) says so
  (`otherTabWhy`). The engine of the file holds the text of the followed tab, or an op that is still
  in flight gives that text to it;
* the statement of a tab is the statement that the record of the engine holds for the identity of
  its file (`Guard.saidOf`). It counts to the extent that the engine itself stands behind it now
  (`liveVerdict`). What the engine does not stand behind now is also taken back in the record
  (`Guard.qualify`). When the statement is of a different tab, the tab also says so;
* a tab of which the engine of its file says nothing is `EngineRun.unread`: changed after its last
  check. Its text was given to the engine when the tab was hidden;
* a tab for whose file no engine is kept has no row.

The board is returned only when its rows are not the rows last sent. Before it makes the row of the
followed tab, the status step checks its engine (`Local.reopen?`, `identityWhy`). The engine must
point at the file that the path of the tab leads to now. -/
def publish (br : Bridge) (s : State) (loc : Local) (now : Nat) (active? : Option Board.Row) :
    IO (Local × Option Board) := do
  let mut loc := loc
  let rev ← br.sh.rev.get
  let trust ← br.sh.trustDue.swap false
  if trust || loc.boardRev != some rev || now ≥ loc.lastHoldMs + hiddenHoldMs br.cfg then
    -- every tab's file, as its path leads to it now
    let mut keys : Std.HashMap String System.FilePath := {}
    for d in s.allDocs do
      if !d.usesEngine then continue
      let abs ← Project.absolutize d.doc.path
      keys := keys.insert abs.toString ⟨← docIdentity abs⟩
    br.sh.keys.set keys
    if trust then
      let mut refused : Std.HashSet String := {}
      for d in s.allDocs do
        if d.usesEngine && !(← engineAllowed d.doc.path d.doc.readAt) then
          refused := refused.insert d.doc.path.toString
      loc := { loc with refused }
    let owners := memberIndex (← br.sh.pool.get)
    let followed ← if loc.noEngine then pure none
      else pure (some (← docKey br loc.path).toString)
    let mut rows : Array Board.Row := #[]
    let hidden := s.allDocs.filter fun d => d.usesEngine && d.doc.path != loc.path
    for (i, isRefused) in hiddenTabs (hidden.map (·.doc.path.toString)) loc.refused do
      let some d := hidden[i]? | continue
      let path := d.doc.path.toString
      if isRefused then
        rows := rows.push
          { path, uid := d.uid, verdict := { engine := some (.restricted, d.editGen) } }
        continue
      let key := (← docKey br d.doc.path).toString
      -- a second tab of the file the followed tab names: the file's engine holds, or is being
      -- handed, the followed tab's text, whatever its record still says of this one
      if followed == some key then
        rows := rows.push
          { path, uid := d.uid,
            verdict := { engine := some (.unconfirmed otherTabWhy, d.editGen) } }
        continue
      let some m := owners[key]?
        | continue
      let single := poolSharing m.state.kind != some Engine.Sharing.perProject
      let some sd ← Guard.saidOf m.state.guard key
        | -- an engine is kept for the file and says nothing of it: it was handed the tab's text
          -- while the tab was hidden (a reload from the disk, Replace in Files), or was left
          -- before anything was said: not checked in this version until the tab is shown
          if m.state.uid != 0 && m.state.uid != d.uid then
            rows := rows.push
              { path, uid := d.uid,
                verdict := { engine := some (.unconfirmed otherTabWhy, d.editGen) } }
          else
            rows := rows.push
              { path, uid := d.uid, verdict := { engine := some (.unread, d.editGen) } }
          continue
      if sd.uid != d.uid then
        rows := rows.push
          { path, uid := d.uid,
            verdict := { engine := some (.unconfirmed otherTabWhy, d.editGen) } }
        continue
      let (v, note?, back?) ← liveVerdict m.engine sd single d.buf.lines
      if note?.isSome then
        br.sh.pool.modify (·.modifyState m.key fun st => { st with note? })
      -- what the engine no longer stands behind is taken back in its record, not only in this
      -- reading of it: the record never says more than the bridge knows
      if let some why := back? then Guard.qualify m.state.guard why (some key)
      -- not the followed tab: a finished check its engine still stands behind is published as
      -- seen when the tab was last followed, never as `ready`, which is the followed tab's alone
      let v := if s.otherCur?.any (·.uid == d.uid) then besideWords v else v
      rows := rows.push { path, uid := sd.uid, verdict := v.notFollowed }
    loc := { loc with hiddenRows := rows, boardRev := some rev, lastHoldMs := now }
  let rows := loc.hiddenRows ++ active?.toArray
  if loc.boardSent == some rows then return (loc, none)
  return ({ loc with boardSent := some rows }, some (Board.ofRows rows))

/-- How long (ms) a supervised engine can take to start before the status says that it does not
respond. -/
def stallMs : Nat := 10000

/-- The status detail when the supervised engine is still in creation after `stallMs`. The lookup of
the file by Lake (`lake setup-file`, `lake env`) is what runs then. -/
def lookupWaitNote : String := "waiting for Lake's lookup"

/-- The message, one time, when the supervised engine is still in creation after `ms`. -/
def lookupWaitMessage (ms : Nat) : String :=
  s!"Engine: still starting: Lake's lookup of this file (lake setup-file) has taken more than \
    {ms / 1000} s"

/-- The project warning as the message line shows it. After the lookup of Lake took longer than its
limit (`Project.isLookupTimeout`), it tells how to try again (`key`: the key of Restart Engine). A
lookup that was stopped because workspace trust was taken back (`Project.isLookupStopped`) says only
that. A restart is refused when the folder is restricted. -/
def projectWarningMessage (w key : String) : String :=
  if Project.isLookupTimeout w then s!"project: {w}; Restart Engine ({key}) looks it up again"
  else s!"project: {w}"

/-- What the bridge does about an import of the CAD library that the engine did not make
(`importRetry`). -/
inductive ImportRetry where
  /-- Nothing: the reason stands as it is shown. -/
  | none
  /-- The engine starts again in place, and asks Lake about the import again. -/
  | restart
  /-- The document is opened again with a new lookup of its project. -/
  | reopen
  deriving DecidableEq, Repr

/-- What follows from the messages `ms` of a finished check, when one of them says that an import of
the CAD library was refused (`Engine.Embedded.isCadRefusal`).

* The engine has another setup than the file needs (`Engine.Embedded.cadSetupNeeded`). The document
  is opened again, because a new lookup can give the engine the right one.
* Every other refusal is what Lake just answered for this header. Lake is asked again after a save
  or a return to the window, since what was missing can have been built or declared meanwhile. (An
  edit of the header imports again by itself, and a build that ends or a compiled file that changes
  restarts the engine.)

Each is done once for a state `now` of the document. Lake can keep its refusal, or answer something
else each time, and then the reason stays shown until the state changes. `asked` is the state when
the engine was given its last order to import, and `reopened?` the one when the document was last
opened again. With `warned`, the lookup for the engine ended with a warning, and a new one in the
same state has nothing to add. -/
def importRetry (ms : Array String) (now asked : ImportState) (reopened? : Option ImportState)
    (warned : Bool) : ImportRetry :=
  if ms.any (·.startsWith Engine.Embedded.cadSetupNeeded) then
    if reopened?.any now.same || (warned && now.same asked) then .none else .reopen
  else if ms.any Engine.Embedded.isCadRefusal && now.wanted != asked.wanted then .restart
  else .none

/-- True if the supervised engine does not respond. That is, its worker never said `hello` (the
status label ends in `Supervised.noAnswerTag`), or it is still in creation after `stallMs`
(`creatingStalled`). -/
def supervisedStalled (kind : EngineKind) (label? : Option String) (creatingStalled : Bool) :
    Bool :=
  kind == .supervised && (creatingStalled || label?.any (·.endsWith Engine.Supervised.noAnswerTag))

/-- `Hooks.poll`: the work of the bridge on each tick (the module docstring gives the steps). It
starts the ops and background requests that are due. It returns what changed as `EngineUpdate`s, for
the active document (`path`) and the navigation answers. -/
def poll (br : Bridge) (s : State) : IO (Array EngineUpdate) := do
  let now ← IO.monoMsNow
  let cfg := br.cfg
  let mut loc ← lakeUpkeep br s (← br.loc.get)
  -- a round of every input is asked for (the window came back to the front, a save)
  if s.inputsWanted != loc.wantedSeen then
    loc := { loc with wantedSeen := s.inputsWanted, inputsAllNow := true }
  if loc.noEngine then
    -- what the tasks of the document followed before still answer is of a tab that is no longer
    -- followed: nothing of it is shown here, and its re-check stays owed to it (`onDocSwitched`),
    -- so the answers are dropped as they come and none waits for a tab with an engine
    discard <| br.sh.declAnswer.swap none
    discard <| br.sh.semAnswer.swap none
    discard <| br.sh.checkAnswer.swap none
    discard <| br.sh.checkLost.swap false
    -- the hidden tabs' engines are still asked about their inputs
    let (locI, inputUps) ← takeInputs br s loc now
    br.loc.set (← poolUpkeep br s locI now)
    let base ← pollNoEngine br s (← br.loc.get)
    -- the Build panel and the blueprint mirror also for tabs without an engine
    let loc0 ← br.loc.get
    let (loc1, d?, firstDone) ← pollBuild br s loc0
    let (loc2, bp?) ← pollBlueprint br s loc1
    let loc2 := if firstDone then afterBuild loc2 else loc2
    let loc3 ← askInputs br loc2 now none (auditTabs s)
    if firstDone then
      if let some r ← br.sh.build.get then
        Project.invalidate r.root
        markRestartAfterBuild br r.root (← docKey br loc1.path).toString
    -- what the tabs show: the followed tab has no engine and says so (restricted, or nothing);
    -- the others as their engines' records say
    let gen := s.cur.editGen
    let v : DocVerdict :=
      { engine := some (if loc3.restricted then .restricted else .none, gen),
        check := some (.none, gen) }
    let row? : Option Board.Row :=
      if s.cur.kind == .text then
        some { path := loc3.path.toString, uid := s.cur.uid, verdict := v }
      else none
    let (loc4, board?) ← publish br s { loc3 with said := v } now row?
    br.loc.set loc4
    let msg? := if firstDone then d?.map fun d => s!"Build: {d.summary}" else none
    return base ++ inputUps ++
      (if d?.isSome || bp?.isSome || board?.isSome then
        #[{ build := d?, blueprint := bp?, message := msg?, board := board? }] else #[])
  let mut out : EngineUpdate := {}
  let source := s.cur.checkSource?
  if loc.checkSource?.isSome && loc.checkSource? != source then
    loc := { loc with checkSource? := none, lastVerdict? := none,
                      lastCheckLabel := none, lastCheckRun := none }
    out := { out with checkLabel := some "check: -", checkRun := some .none }
  -- the engines' answers about their inputs, first: a changed import restarts the engine in
  -- this same poll (step 1), so the document is never reported ready in between
  let (locI, inputUps) ← takeInputs br s loc now
  loc := locI
  -- the followed document has no engine and nothing under way will give it one: its engine was
  -- closed as the engine of a file no tab names any more (the pool's upkeep, after a link on the
  -- tab's path was given another target, before this step saw it). It is opened anew too
  if loc.reopen?.isNone && !loc.switchWanted && loc.restartAt.isNone &&
      (← br.sh.engine.get).isNone && !(← br.sh.opBusy.get) && (← br.sh.opError.get).isNone &&
      (← br.sh.opEpoch.get) ≥ loc.switchEpoch then
    loc := { loc with reopen? := some noEngineWhy }
  -- the followed document is to be opened anew (its path leads to another file than its engine
  -- holds, or its project's settings are not the ones its engine was created for): its engine
  -- goes, its project is looked up again, and the switch to it is made as for a tab just shown
  if let some why := loc.reopen? then
    if !(← br.sh.opBusy.get) then
      if let some ws ← (try Project.engineWorkspace? loc.path (toolchain := false)
          catch _ => pure none) then
        Project.invalidate ws.root
        Project.invalidate (← realOr ws.root)
      match ← br.sh.activeKey.get with
      | some k => closeMember br k
      | none =>
        if let some e ← br.sh.engine.get then
          detach br
          release br e
      let reopenedAt? := loc.reopenedAt?
      br.loc.set { loc with reopen? := none, switchWanted := true }
      onDocSwitched br s
      loc := { ← br.loc.get with reopenedAt? }
      -- (no mark of the engine that went stays beside a declaration)
      if loc.noEngine then
        -- (no engine may start for it as things are now: the next poll says so)
        return inputUps.push { path := some loc.path, message := some (checkingAgain why),
                               declStatus := some forgotStatuses, diagnostics := some #[] }
      out := { out with message := some (checkingAgain why),
                        declStatus := some forgotStatuses, diagnostics := some #[] }
      -- (the reason stays where the check state is described while that check runs)
      loc := { loc with recheckWhy := why }
  -- too many imports in this process; move this tab to the external engine
  if loc.kind == .embedded && !loc.switchWanted then
    let maxI ← maxImports
    let n ← Ideil.Engine.Embedded.importCount.get
    if maxI > 0 && n > maxI then
      loc := { loc with kind := .external, switchWanted := true, switchMsg := importGuardMessage n,
                        label := "" }
      br.loc.set loc
  -- 0. the active tab changed: open it once no op is in flight. An op that has waited for Lake
  -- longer than `stallMs` ends: the tab does not wait for the answer about another file, about
  -- which Lake is asked again when its tab is shown
  if loc.switchWanted && now ≥ (← br.sh.opSinceMs.get) + stallMs then
    endLookup br "another file is shown"
  if loc.switchWanted && !(← br.sh.opBusy.get) then
    let epoch ← br.sh.opEpoch.get
    -- the document's kept engine, if the pool has one, and its view state from when it was left
    -- (a per-document key needs no workspace root)
    let key ← rekey br loc.path
    -- a kept engine created for other settings than its project has now is not used again, nor is
    -- that of the same file opened from another project (a folder of sources that both link to)
    if let some m := (poolKey loc.kind key none).bind (← br.sh.pool.get).find? then
      if m.state.stale || m.state.root != (← poolRoot loc.path) then
        if let some r := m.state.root then Project.invalidate r
        out := { out with diagnostics := some #[] }
        closeMember br m.key
    let pool ← br.sh.pool.get
    let kept? := (poolKey loc.kind key none).bind pool.find?
    let kept? := kept?.filter (·.state.kind == loc.kind)
    let text := docText s
    let gen := some s.cur.editGen
    let uid := s.cur.uid
    match kept?.bind (·.state.snap) with
    | some snap =>
      -- the kept engine holds the text it had: the switch sends nothing (`switchOp`)
      let sameText := kept?.any (·.state.text == text.text) &&
        sameSource snap.checkSource? source && snap.sentGen == gen
      loc := { restoreKernel (restoreDoc loc snap) snap (epoch + 1) sameText with
                switchWanted := false, pending := false, version := snap.version + 1,
                switchEpoch := epoch + 1, sentLines := s.buf.lines, sentGen := gen }
      -- a file reloaded while its tab was hidden is elaborated afresh (`switchOp`): its check
      -- after an open runs again on that run
      if !sameText && source.isSome then loc := { loc with openCheckDone := false }
      -- its question to Lake ended when the tab was closed (`lakeUpkeep`), and the tab is open
      -- again before its engine was closed: Lake is asked once more for the import that it has
      if let some m := kept? then
        if ← m.state.info.checkEnded then loc := { loc with lakeFor? := none }
    | none =>
      loc :=
        { loc with switchWanted := false, pending := false, version := 0, switchEpoch := epoch + 1,
                        sentLines := s.buf.lines, sentGen := gen, importedAt := importStateOf s }
    -- the run its kept engine was in when the document was last the shown one: another one by
    -- now is found at the first read of its status after the switch
    loc := { loc with runSeen := kept?.bind (·.state.run) }
    if !loc.switchMsg.isEmpty then out := { out with message := some loc.switchMsg }
    -- the statuses the tab kept are of an earlier visit: no dash or mark of them stays beside a
    -- declaration while this visit's engine has confirmed nothing (they are asked for again once
    -- it has, below)
    out := { out with declStatus := some forgotStatuses }
    runOp br (switchOp br loc.kind loc.path text (version := loc.version) (gen := gen)
      (uid := uid) (clean := source.isSome))
  loc ← poolUpkeep br s loc now
  let switching := loc.switchWanted || (← br.sh.opEpoch.get) < loc.switchEpoch
  -- 1. scheduled or forced restart
  if let some t := loc.restartAt then
    -- workspace trust asked again first, the path made canonical now: a trusted folder replaced
    -- by a link to an untrusted one is in restricted mode at the restart, as at a fresh open
    if now ≥ t && !(← br.sh.opBusy.get) && !switching &&
        !(← engineAllowed loc.path s.doc.readAt) then
      -- the document's engine stops, and each kept engine that holds a text which is refused too
      -- (another document of the project can run when only the place of this text lost its trust).
      -- A server that is kept for the project leaves the pool by its own key, which is not that of
      -- the document: the other tabs of the project get a new one when they are shown
      stopRefused br
      if let some k ← br.sh.activeKey.get then closeMember br k
      closeMember br (← docKey br loc.path).toString
      runOp br fun eng? => do
        if let some e := eng? then release br e (background := false)
        detach br
      -- (nothing its engine said stands from here on: no confirmation of this visit either)
      loc := { loc with restartAt := none, relookup := false, pending := false, noEngine := true,
                        noEngineShown := false, restricted := true, said := {},
                        recheckWhy := "" }
    else if now ≥ t && !(← br.sh.opBusy.get) && !switching then
      -- unsent edits ride along with the restart
      let edited := loc.pending
      let v := loc.version + 1
      -- (the import after the restart needs an answer of its own)
      if let some info ← br.sh.project.get then info.endCheck
      -- a supervised worker that died is replaced for this document only; its last diagnostics
      -- stay, marked stale, until the new worker has checked the file
      let died := loc.kind == .supervised && loc.shownError.isSome
      if died then out := { out with message := some workerRestartedMessage }
      -- (the engine in the editor's own process: what leancad computes there goes on)
      if loc.kind == .embedded then
        if let some e ← br.sh.engine.get then
          if (← e.status).computing.any then
            out := { out with message := some (cadRestartMessage cfg.gui) }
      -- `shownError` stays: the old error is still in the refs until the restart
      -- op clears it, and must not be re-announced as a new one
      let gen := some s.cur.editGen
      let uid := s.cur.uid
      -- a restart imports again: no kernel or re-check verdict of the run before it stays
      let fresh := forgetCheck loc
      let fresh := if loc.relookup then { fresh with rebuilt? := none } else fresh
      out := { out with declStatus := some forgotStatuses }
      -- Restart Engine asks Lake again, whatever was cached for the file: the answers kept for
      -- its workspace are forgotten first. (Not for the external engine: its server asks Lake
      -- itself when it starts again.) So does every restart of an engine whose imports Lake names
      -- in its artifact cache: a new build names other files there, which only Lake knows
      let cached := (← br.sh.project.get).any (·.setup?.any (!·.importArts.isEmpty))
      let asked := (loc.relookup || cached) && loc.kind != .external
      if asked then
        if let some ws ← (try Project.engineWorkspace? loc.path (toolchain := false)
            catch _ => pure none) then
          Project.invalidate ws.root
          Project.invalidate (← realOr ws.root)
      loc := { fresh with
                        restartAt := none, relookup := false, pending := false, version := v,
                        importedAt := importStateOf s, sentLines := s.buf.lines,
                        sentGen := gen, staleUntilIdle := loc.staleUntilIdle || died }
      -- the text made in the op's task (`stateTextLater`)
      let later := docTextLater s
      -- after a lookup Lake gave no answer to (too long, stopped, failed, imports not built), and
      -- whenever the user asked for the restart, the file is looked up again: a new engine (a
      -- pooled one replaces the document's member, which is shut down)
      let relookup := asked || (← br.sh.project.get).any (·.warning?.isSome)
      if relookup then
        out := { out with diagnostics := some #[] }
        loc := { loc with projectShown := false, projectWarning := false, lastDiags := #[] }
      runOp br fun eng? => do
        let text ← later
        match eng? with
        | some e =>
          -- a pooled engine that is no longer in the pool was stopped: a new one takes its place
          -- (restarting it would start a worker no rule of the pool reaches)
          let pooled := (← br.sh.engineTag.get).any fun (k, _) => (poolSharing k).isSome
          let kept ← match ← br.sh.activeKey.get with
            | some k => pure ((← br.sh.pool.get).contains k)
            | none => pure false
          -- (nor is an engine started again that holds a text which trust refuses by now)
          let orphan := (pooled && !kept) || !(← e.allowed)
          -- (a build product of an import is gone: a new engine asks Lake, which can put it back)
          let gone ← match (← br.sh.project.get).bind (·.setup?) with
            | some r => pure (loc.kind != .external && !(← r.filesThere))
            | none => pure false
          if relookup || orphan || gone then
            if (poolSharing loc.kind).isNone || orphan then release br e (background := false)
            detach br
            openOp br loc.kind loc.path text gen uid none
          else
            e.restart
            if edited then
              text.giveTo e v false
              noteActive br text.text gen uid
        | none => openOp br loc.kind loc.path text gen uid none
  -- 1b. the file's own Lake answer, late: its engine started from the project record
  -- (not while a round of questions about the inputs is out or its answer is not taken: that round
  -- can have looked at the files before Lake did. Each round adds its answer before it ends)
  let roundOver := !(← br.sh.inputsBusy.get) && (← br.sh.inputsAnswers.get).isEmpty
  if !(← br.sh.opBusy.get) && !switching && roundOver then
    if let some info ← br.sh.project.get then
      -- (the last question is about an import that the engine does not have any more. "The answer
      -- of Lake" asks about the new one when the engine states its check, and the tab waits)
      if ← info.checkIsVoid then
        info.endCheck
      else if let some v ← info.lateVerdict? (← br.sh.engineDoc.get) then
        -- (Lake's answer is about the files that it found, and the import read the ones that were
        -- there before. So the engine is asked about all of them after the answer, and the tab is
        -- not ready before it says that they are unchanged)
        if v == .same then
          loc := { loc with importStamp? := ← info.importStamp?, inputsEpoch? := none }
        let info := { info with check? := none, account? := none }
        br.sh.project.set (some info)
        match v with
        | .same =>
          -- (the engine was created for a file without an answer of Lake, for example because an
          -- import was not built: now there is one, and a new engine starts with it)
          if info.warning?.isSome && info.ws?.all (·.foreignToolchain?.isNone) &&
              loc.restartAt.isNone then
            loc := { loc with restartAt := some now }
        | .warn w =>
          br.sh.project.set (some { info with warning? := some w })
          loc := { loc with projectShown := false }
        | .restart why =>
          -- a new engine with the file's own setup (cached now); the old one's answers are
          -- dropped like a switch's
          out := { out with message := some s!"project: {why}" }
          let epoch ← br.sh.opEpoch.get
          let fresh := forgetCheck loc
          out := { out with declStatus := some forgotStatuses, diagnostics := some #[] }
          loc := { fresh with pending := false, version := 0, switchEpoch := epoch + 1,
                              importedAt := importStateOf s,
                              sentLines := s.buf.lines, sentGen := some s.cur.editGen,
                              runSeen := none }
          let later := docTextLater s
          let gen := some s.cur.editGen
          let uid := s.cur.uid
          runOp br fun eng? => do
            if let some e := eng? then release br e (background := false)
            br.sh.engine.set none
            br.sh.guard.set none
            openOp br loc.kind loc.path (← later) gen uid none
  -- 2. debounced edit
  let eng? ← br.sh.engine.get
  if loc.pending then
    if let some eng := eng? then
      if now - loc.lastEditMs ≥ cfg.debounceMs && !(← br.sh.opBusy.get) && !switching then
        let v := loc.version + 1
        let gen := some s.cur.editGen
        -- the file's text, loaded again from the disk: elaborated afresh, and checked again as
        -- after an open (`onDocReloaded`)
        let fresh := loc.reloaded && source.isSome
        -- a question to Lake about the header before the edit has no use any more: it ends now, and
        -- the next one is asked when the engine states the check of this text
        if let some info := (← br.sh.project.get).filter (·.check?.isSome) then
          unless (ImportState.of 0 loc.sentLines).same (.of 0 s.buf.lines) do
            info.endCheck
            loc := { loc with lakeFor? := none }
        loc := { loc with pending := false, version := v, sentLines := s.buf.lines,
                          sentGen := gen, reloaded := false,
                          openCheckDone := loc.openCheckDone && !fresh }
        -- the text made in the op's task (`stateTextLater`), not in this frame
        let later := docTextLater s
        let uid := s.cur.uid
        runOp br fun _ => do
          let text ← later
          text.giveTo eng v fresh
          -- what the engine holds now, for a return to this tab
          noteActive br text.text gen uid
  -- the supervised engine could not be started; this tab runs embedded
  if let some (some m) ← br.sh.supervisedFailed.get then
    br.sh.supervisedFailed.set (some none)
    if loc.kind == .supervised then loc := { loc with kind := .embedded, label := "" }
    out := { out with message := some m }
  -- 3. status, errors, label
  let opBusy ← br.sh.opBusy.get
  -- the record's serial number before the engine is read: what is said below is recorded only
  -- if nothing was handed to the engine since (`Guard.say`)
  let guard? ← br.sh.guard.get
  let serial? ← guard?.mapM Guard.serialOf
  let st? ← eng?.mapM (·.status)
  -- a note the engine gave while its tab was not the followed one (`publish` reads its status)
  let st? ← match st?, ← br.sh.activeKey.get with
    | some st, some k =>
      match ((← br.sh.pool.get).find? k).bind (·.state.note?) with
      | some n =>
        br.sh.pool.modify (·.modifyState k fun m => { m with note? := none })
        pure (some (if st.note?.isSome then st else { st with note? := some n }))
      | none => pure (some st)
    | st?, _ => pure st?
  -- a one-shot engine note (`worker restarted at N MB`)
  if let some n := st?.bind (·.note?) then
    if out.message.isNone then out := { out with message := some n }
    -- the watchdog replaced the worker (memory, a loop that did not stop): the same stale rule
    if n.startsWith "worker restarted" then loc := { loc with staleUntilIdle := true }
  -- the engine's own run number against the one last read for this document (kept with its view
  -- state while its tab was hidden): another one means the engine started a process by itself
  -- since, which imported again. Nothing the run before said stays (`forgetCheck`: no kernel or
  -- re-check verdict, no declaration statuses; a re-check that is owed stays owed), and the op
  -- epoch moves as after an op on the engine, so every answer still on its way from the process
  -- before is out of date, the inputs are confirmed again by the new one, and the next poll that
  -- finds it not busy ends a busy stretch (`idleEpoch?`) even when no poll saw it busy. (Not
  -- while a switch runs: the engine read then may still be the document's left.)
  if !switching then
    if let some st := st? then
      if loc.runSeen.any (· != st.run) then
        -- (what the run before said is taken back in the engine's record too)
        if let some g := guard? then Guard.qualify g newRunWhy
        br.sh.opEpoch.modify (· + 1)
        loc := { forgetCheck loc with checkWanted := loc.checkWanted }
        out := { out with declStatus := some forgotStatuses }
      if loc.runSeen != some st.run then
        loc := { loc with runSeen := some st.run }
        -- kept beside the document's engine, for the audit of the tabs while it is hidden
        if let some k ← br.sh.activeKey.get then
          br.sh.pool.modify (·.modifyState k fun m => { m with run := some st.run })
  let err := (st?.bind (·.lastError)) <|> (← br.sh.opError.get)
  -- the engine's own statement that it finished the version it holds (`EngineStatus.finished`):
  -- the only thing that ends `busy`. An engine that is merely silent (its worker ended and the
  -- exit is not reported yet, a worker just started, a status not read) has not finished.
  let stated := (st?.any (·.finished.isSome)) && err.isNone
  let halted := err.isSome || (st?.any (·.stopped))
  let busy := opBusy || switching || loc.pending || (st?.map (·.busy)).getD false ||
    (st?.isSome && !stated && !halted)
  -- an op started and ended, and the engine finished its text, between two reads of the status:
  -- no poll saw it busy, yet this poll ends a "busy" as any other does (step 4: the diagnostics,
  -- the tokens and statuses, the checks); otherwise the new text would be reported checked with
  -- the diagnostics of the text before. (Not busy means no op in flight, so the epoch read here
  -- is stable: ops start on this thread only.)
  let epochNow ← br.sh.opEpoch.get
  let missed := st?.isSome && !busy && !loc.wasBusy && loc.idleEpoch? != some epochNow
  if st?.isSome && !busy then loc := { loc with idleEpoch? := some epochNow }
  if busy && !loc.wasBusy then
    loc := { loc with busySinceMs := now }
    -- the infoview shows `(updating…)` until fresh goals arrive
    out := { out with infoStale := some true }
  if !loc.checkLabelSent then
    loc := { loc with checkLabelSent := true }
    out := { out with engineRefusals := some (refusalsFor loc.kind loc.toolchain) }
    if cfg.checker == .off then
      out := { out with checkLabel := some "check: off", checkRun := some .off }
    else if loc.kind == .external then
      out := { out with checkLabel := some (Engine.External.Limits.checkLabel loc.toolchain),
                        checkRun := some (externalCheckRun loc.toolchain) }
    else out := { out with checkLabel := some "check: -", checkRun := some .none }
    -- a document back on its kept engine shows its label as it was
    if let some c := loc.lastCheckLabel then
      out := { out with checkLabel := some c,
                        checkRun := loc.lastCheckRun.orElse (fun _ => out.checkRun) }
  if err != loc.shownError then
    -- recovered: drop the stale "engine error" message
    if err.isNone && s.message.startsWith "engine error" then
      out := { out with message := some "" }
    loc := { loc with shownError := err }
    if let some e := err then
      -- a dead worker or `lean --server` restarts once by itself; an embedded error does not
      let auto := loc.kind != .embedded && loc.armed && loc.restartAt.isNone
      if auto then
        loc := { loc with armed := false, restartAt := some (now + cfg.autoRestartDelayMs) }
        -- what the document showed before the worker stopped stays until its replacement is idle
        if loc.kind == .supervised then loc := { loc with staleUntilIdle := true }
      -- a worker that stops again after its restart says so: the restart message before it
      -- must not read as if a worker were running
      let again := if loc.kind != .embedded && !loc.armed && loc.restartAt.isNone then
        stoppedAgainNote else ""
      let hint := if auto then " (restarting in 1 s)"
        else s!" ({again}{KeyMap.keyName cfg.gui .restartEngine} restarts)"
      -- the goals will not be updated by this engine: no `(updating…)`
      out :=
        { out with message := some s!"engine error: {firstLine e}{hint}", infoStale := some false }
  -- a document whose worker stopped is not checked: its goals are dropped, none are asked
  let stopped := err.isNone && !busy && (st?.any (·.stopped))
  if stopped && !loc.stopped then
    out := { out with goals := some ({ note? := some stoppedGoalsNote }, s.buf.cur),
                      infoStale := some false }
  loc := { loc with stopped }
  -- checked: the engine stated so, and confirmed its inputs at this op epoch (`takeInputs`)
  let confirmed := loc.inputsEpoch? == some (← br.sh.opEpoch.get)
  -- **The answer of Lake.** The import that the engine made is one that Lake would make now only by
  -- an answer that Lake gave after it, for the header of that import. No answer from before does: a
  -- kept one, the project record, the one that the engine was created with, or the one for an
  -- import before an edit. The source of an import can have been edited since then, or a build can
  -- have written its files between the answer and the import. So Lake is asked here, one time for
  -- each import, in the first poll that finds its check stated. The engine tells which import that
  -- is, not the words of the header: an engine imports the same modules again when a line above
  -- them moves them. What is built after the import is a change of the inputs, and the engine is
  -- asked about them again when Lake's answer is there (step 1b). Until then the file is still in
  -- the check (`ProjectInfo.check?`, `confirmed`)
  if stated && !busy && !stopped then
    let made := st?.map fun st => (st.run, st.imported?)
    if loc.lakeFor? != made then
      loc := { loc with lakeFor? := made, importStamp? := none }
      recheckProject br (← Project.absolutize loc.path) ("\n".intercalate loc.sentLines.toList)
        (made? := eng?.map ({ engine := ·, number? := st?.bind (·.imported?) }))
  let project? ← br.sh.project.get
  let awaiting := !switching && project?.any (·.check?.isSome)
  let ready := stated && !busy && !stopped && confirmed && !awaiting
  -- the engine states a finished check that is not confirmed at this epoch, and what it said of
  -- this tab was taken back in its record (it gave no answer about its inputs, an import was
  -- rebuilt, its settings changed): the tab's row says that, from the same record a hidden tab's
  -- row is read from, and not that the file is being checked
  let takenBack? : Option String ←
    if stated && !busy && !stopped && err.isNone && !confirmed && !switching && !opBusy then
      match guard? with
      | some g => do
        match ← Guard.saidOf g (← docKey br loc.path).toString with
        | some sd =>
          match sd.verdict.engine with
          | some (.unconfirmed why, _) => pure (if sd.uid == s.cur.uid then some why else none)
          | _ => pure none
        | none => pure none
      | none => pure none
    else pure none
  let silent := takenBack? == some noAnswerWhy
  -- the idle mark is a word, never a tick: the item says what the engine does, not that the
  -- file has no problems
  let mark := if err.isSome || stopped then "✗" else if ready then idleMark
    else if eng?.isNone && !busy then "-" else "⟳"
  -- `embedded ⟳ L42` while busy with a known progress line (1-based)
  let progress? := if busy && !switching then st?.bind (·.progressLine) else none
  let progressTag := progressTagOf progress? err.isSome
  -- the worker's pid and RSS after the label (`View.statusText` drops them when the bar
  -- is narrow)
  let (loc', workers?) ← poolMemory br loc now
  loc := loc'
  if workers?.isSome then out := { out with workers := workers? }
  let detail := if loc.kind == .supervised then
    poolDetail ((st?.map fun st => supervisedDetail st.label).getD "") loc.workersSent.size
      (Engine.Pool.totalMb loc.workersSent)
    else ""
  -- a supervised engine that is still being created after `stallMs` (Lake's lookup of the file
  -- runs then), or a worker that never said `hello` (its own note says why, `Supervised.status`):
  -- `supervised ○ (…)`, and the lookup's message once
  let creatingStalled := loc.kind == .supervised && opBusy && eng?.isNone &&
    now ≥ (← br.sh.opSinceMs.get) + stallMs
  let stalled := err.isNone && supervisedStalled loc.kind (st?.map (·.label)) creatingStalled
  let stallNote := if creatingStalled then lookupWaitNote else Engine.Supervised.noAnswerNote
  let (mark, detail) := if stalled then ("○", s!" ({stallNote})")
    else if silent then ("○", s!" ({notAnsweringNote})")
    else (mark, (detail.splitOn Engine.Supervised.noAnswerTag).head!)
  if creatingStalled && !loc.stallShown && out.message.isNone then
    out := { out with message := some (lookupWaitMessage stallMs) }
  loc := { loc with stallShown := creatingStalled }
  -- the replacement of a worker that stopped is idle: its diagnostics are read (step 4)
  if loc.staleUntilIdle && !busy && err.isNone then
    loc := { loc with staleUntilIdle := false }
    -- the restart message has done its job: the message line shows the cursor's diagnostic again
    if s.message == workerRestartedMessage && out.message.isNone then
      out := { out with message := some "" }
  let staleTag := if loc.staleUntilIdle then " stale" else if stopped then " stopped" else ""
  -- Lake gave no answer for this file (its lookup took too long, was stopped, failed, or named
  -- imports that are not built): the engine elaborated it without the project's settings, so its
  -- finished check is said as that and never as `ready` (read here, before the report, so no
  -- poll states `ready` first; while a switch runs the record is the previous document's)
  let projectWhy? := if switching then none else project?.bind (·.warning?)
  -- not every input of the check is watched: an import the engine could not list or find, or
  -- settings of the project its scan did not read in full. A change there could go unseen, so
  -- the finished check is said as that and never as `ready`
  let settingsGap? ← match guard? with
    | some g => Guard.settingsGapOf g
    | none => pure none
  let coverWhy? := if switching then none else loc.inputsGap? <|> settingsGap?
  let finished := ready && !stalled && !loc.staleUntilIdle
  -- the engine finished and only Lake's own answer is missing: the file is still in the check (no
  -- dash, no tick anywhere) until the answer arrives
  let awaitingOnly := awaiting && stated && !busy && !stopped && confirmed && err.isNone &&
    !stalled && !loc.staleUntilIdle
  let projectTag := if finished && projectWhy?.isSome then noProjectTag
    else if awaitingOnly then awaitingLakeTag
    else if finished then (coverWhy?.map uncoveredTag).getD "" else ""
  let cadTag := if finished && st?.any (·.computing.any) then computingTag else ""
  let label :=
    s!"{loc.kind.name} {mark}{progressTag}{staleTag}{projectTag}{cadTag}{loc.toolchainTag}{detail}"
  -- the same facts as data, read on every poll: the followed tab's row and its engine's record
  -- say this (below), and the status bar's colours read it when the label changes
  let item : EngineRun := if err.isSome || stopped then .stopped
    else if finished then
      match projectWhy?, coverWhy? with
      | some why, _ => .noProject why
      | none, some why => .uncovered why
      | none, none => .ready
    else if awaitingOnly then .awaitingLake
    else if let some why := takenBack? then .unconfirmed why
    else if eng?.isNone && !busy then .none else .busy
  if label != loc.label then
    loc := { loc with label }
    out := { out with engineLabel := some label, engineRun := some item }
  -- why the engine checks the file again, while it does: only while the engine run is busy (not
  -- once it states a finished check, stops, fails, has no engine, is taken back or waits for
  -- Lake's answer; the message line may say something else meanwhile)
  let recheckWhy := if item matches .busy then loc.recheckWhy else ""
  -- (that the import needed another setup is over with that check: the file says what is left)
  if recheckWhy.isEmpty && loc.recheckWhy == Engine.Embedded.cadSetupNeeded &&
      s.message == checkingAgain loc.recheckWhy && out.message.isNone then
    out := { out with message := some "" }
  loc := { loc with recheckWhy }
  if loc.recheckWhySent != some recheckWhy then
    loc := { loc with recheckWhySent := some recheckWhy }
    out := { out with recheckWhy := some recheckWhy }
  -- the next round of questions about the inputs (the active engine only once it finished)
  loc ← askInputs br loc now
    (if stated && !busy && !stopped && !switching then eng? else none) (auditTabs s)
  -- a re-check's answer waiting now is taken in this poll, after the diagnostics are read (below):
  -- the engine's diagnostics of the text are then its fresh elaboration's
  let answer? ← br.sh.checkAnswer.swap none
  let answerDue := answer?.isSome
  -- 4. diagnostics: on every idle transition, then on change
  if let some eng := (if switching then none else eng?) then
    let finished := (loc.wasBusy || missed) && !busy
    -- one automatic restart is allowed again only once the engine stated a finished check:
    -- never by a worker that went silent
    if finished && stated then loc := { loc with armed := true }
    let due := answerDue || if busy then now - loc.busySinceMs ≥ cfg.progressiveAfterMs
      else finished || now - loc.lastDiagPollMs ≥ cfg.idlePollMs
    -- a replaced worker's document keeps its last diagnostics until the new worker is idle
    if due && !loc.staleUntilIdle then
      let ds ← eng.diagnostics
      -- Lake is asked again about an import of the CAD library that was refused, once for each
      -- state of the document (of a finished check only, and not before Lake answered for the file
      -- that the engine has)
      if stated && !busy && !stopped && !awaiting && loc.restartAt.isNone && loc.reopen?.isNone then
        let state := ImportState.of s.inputsWanted loc.sentLines
        match importRetry (ds.map (·.message)) state loc.importedAt loc.reopenedAt?
          projectWhy?.isSome with
        | .none => pure ()
        | .restart => loc := { loc with restartAt := some now }
        | .reopen =>
          loc := { loc with reopen? := some Engine.Embedded.cadSetupNeeded
                            reopenedAt? := some state }
      loc := { loc with lastDiagPollMs := now }
      if finished || ds != loc.lastDiags then
        loc := { loc with lastDiags := ds }
        out := { out with diagnostics := some (ds.map convertDiag) }
    -- 4a. semantic tokens: on the idle transition and every `progressiveAfterMs` while
    -- busy; only when the engine holds `sentLines` (no op in flight), single-flight.
    -- On a big file the progressive refreshes (each a full token / status list over the
    -- worker's JSON, then a highlight rebuild) come less often: every `progressiveAfterMs` per
    -- 5000 lines (10 s on a 50 000-line file); the idle transition still refreshes at once
    let every := cfg.progressiveAfterMs * max 1 (loc.sentLines.size / 5000)
    -- (the tokens of a finished text stay wanted while another request is in flight, as the
    -- statuses below)
    if finished then loc := { loc with semWanted := true }
    let semDue := loc.semWanted || (busy && now - loc.lastSemMs ≥ every)
    if semDue && err.isNone && !opBusy && !(← br.sh.semBusy.get) then
      loc := { loc with lastSemMs := now, semWanted := false }
      startSemTokens br eng (← br.sh.opEpoch.get) loc.sentLines
    -- 4a'. declaration status: the same schedule as the semantic tokens
    -- (the statuses of a finished text stay wanted while another request is in flight: a
    -- request of the tab shown before, a progressive one)
    if finished then loc := { loc with declWanted := true }
    -- (of an engine that is not busy only once its inputs are confirmed at this epoch: what it
    -- finished against other inputs, or says while it gives no answer about them, puts no mark
    -- beside a declaration)
    let confirmedNow := loc.inputsEpoch? == some (← br.sh.opEpoch.get)
    let declDue := (loc.declWanted && (busy || confirmedNow)) ||
      (busy && now - loc.lastDeclMs ≥ every)
    if declDue && err.isNone && !opBusy && loc.kind != .external && !(← br.sh.declBusy.get) then
      let ep ← br.sh.opEpoch.get
      loc := { loc with lastDeclMs := now, declWanted := false, declRunGen? := loc.sentGen,
                        declRunRun? := some ep }
      startDeclStatus br eng ep loc.sentLines
    -- 4b. the re-check: embedded and supervised (through `verify`)
    if finished && err.isNone && loc.kind != .external then
      if !loc.openCheckDone then
        -- An error elsewhere in the file need not affect the declaration being judged.
        loc := { loc with openCheckDone := true,
                          checkWanted := loc.checkWanted || cfg.checker != .off }
    -- a re-check lost to a worker respawn runs again (twice at most)
    if ← br.sh.checkLost.swap false then
      if loc.kernelRetries < 2 then
        loc := { loc with checkWanted := true, kernelRetries := loc.kernelRetries + 1 }
        out := { out with checkLabel := some "check: pending", checkRun := some .pending }
      else out := { out with checkLabel := some s!"check: n/a ({loc.kind.name})",
                             checkRun := some (.unavailable loc.kind.name) }
    -- the engine can be asked: no op in flight, no edit waiting to be sent, no error (its own run
    -- of the text may still be busy: the re-check's fresh elaboration runs beside it)
    let ready := err.isNone && !loc.pending && !opBusy && !switching
    -- (a re-check of another tab's engine that gave no answer holds this one up no longer)
    if ready && loc.checkWanted then dropSilentCheck br loc
    -- the re-check of the saved file: the engine is handed exactly the saved text (the tab has no
    -- unsaved changes and the engine holds its text) and elaborates it afresh (`recheckStep`)
    let eligible := source.isSome && loc.sentGen == some s.cur.editGen &&
      sameLines loc.sentLines s.buf.lines
    match recheckStep loc.checkWanted eligible ready (← br.sh.checkBusy.get) with
    | .check | .supersede =>
      loc := { loc with checkWanted := false }
      out := { out with checkLabel := some "check: running", checkRun := some .running }
      let ep ← br.sh.opEpoch.get
      loc := { loc with checkRunEpoch? := some ep, checkRunGen? := loc.sentGen,
                         checkSource? := source, lastVerdict? := none }
      startCheck br eng (stateTextLater s) ep
    | .wait => pure ()
  if let some (epoch, lines, toks?) ← br.sh.semAnswer.swap none then
    -- an answer from before the latest op (edit, restart, switch) is dropped
    if epoch == (← br.sh.opEpoch.get) && !switching then
      if let some toks := toks? then
        out := { out with semTokens := some (semLinesOf toks lines) }
  let mut declChanged := false
  if let some (p, ep, request, label, run, checked?) := answer? then
    -- a check of the previous tab's document finishing after a switch is dropped; one of an
    -- older version of this document (an edit, a restart or a return since it started) is not
    -- its verdict: the item says the check is still to come (a save asked for it again) or that
    -- none was made of this version. It is this version's only when the engine still holds the
    -- text it held when the check started: no op has ended since (the epoch), none is in flight
    -- (an op in flight has moved `sentGen` to the text on its way, and the epoch moves only at its
    -- end), no edit waits to be sent, and the generation the report will name (`sentGen`) is the
    -- one the check started at
    let latest ← br.sh.checkCount.get
    if p == loc.path && request == latest then
      if ep == (← br.sh.opEpoch.get) && !loc.pending && !opBusy && !switching &&
          loc.acceptAnswer s.cur request latest then
        out := { out with checkLabel := some label, checkRun := some run }
        -- A verdict and the declaration ranges it judges travel in a single answer.
        loc := { loc with lastVerdict? := checked?.map (ep, ·) }
        declChanged := true
      else if loc.checkWanted then
        out := { out with checkLabel := some "check: pending", checkRun := some .pending }
      else out := { out with checkLabel := some "check: -", checkRun := some .none }
  -- declaration statuses and the re-check's verdict, merged and re-sent when either changes
  let curEpoch ← br.sh.opEpoch.get
  if let some (epoch, lines, ds?) ← br.sh.declAnswer.swap none then
    -- the statuses are the present run's, of the text the engine holds, only when no op has ended
    -- and the engine has not replaced its worker since they were asked for (the epoch, which
    -- both move), and no op is in flight (an op in flight has not moved the epoch yet: a restart
    -- on its way would let the statuses of the run before it through)
    let current := epoch == curEpoch && !switching && loc.declRunRun? == some curEpoch
    match ds? with
    | some ds =>
      if current && !opBusy then
        loc := { loc with lastDecl? := some (epoch, lines, ds),
                          lastDeclGen? := if loc.declRunGen? == loc.sentGen then loc.sentGen
                            else none,
                          lastDeclRun? := loc.declRunRun? }
        declChanged := true
      -- dropped for an op in flight that may leave the epoch (a hidden tab's hand-over): the
      -- statuses are asked for again once it has ended
      else if current then loc := { loc with declWanted := true }
    | none => pure ()
  let kernelRunning := (← br.sh.checkBusy.get) && loc.checkRunEpoch? == some curEpoch
  if kernelRunning != loc.kernelRunning then
    loc := { loc with kernelRunning }
    declChanged := true
  -- what the re-check waits for now: a file that uses much of Mathlib keeps the checker busy long
  if kernelRunning && loc.lastCheckRun == some .running && out.checkLabel.isNone then
    if let some stage := st?.bind (·.checking?) then
      if loc.lastCheckLabel != some stage.label then
        out := { out with checkLabel := some stage.label, checkRun := some .running }
  if declChanged && !switching then
    -- Even a late incremental answer with identical names and ranges can describe a
    -- different environment. Use the whole table from the judgement whenever it is present.
    let checked := loc.lastVerdict?.filter fun (epoch, _) =>
      epoch == curEpoch && sameSource loc.checkSource? source
    if let some ds := checked.bind (·.2.statuses?) then
      loc := { loc with lastDecl? := some (curEpoch, loc.sentLines, ds),
                        lastDeclGen? := loc.sentGen, lastDeclRun? := some curEpoch }
    if let some (epoch, lines, ds) := loc.lastDecl? then
      if epoch == curEpoch then
        let verdict := checked.bind fun (ep, v) =>
          if v.statuses?.any (·.complete) then some (ep, v.toVerdict) else none
        let merged := match checked.bind (independentPart? ·.2) with
          | some (_, _, fresh) => fresh
          | none => mergeKernel ds verdict epoch kernelRunning
        out :=
          { out with declStatus :=
                       some (uiDeclStatusesOf (demoteDependentSorry merged loc.lastDiags) lines
                         loc.lastDeclGen? loc.lastDeclRun?) }
  -- progress line, sent when it changes (`none` while idle)
  if !switching && loc.lastProgress != some progress? then
    loc := { loc with lastProgress := some progress? }
    out := { out with progressLine := some progress? }
  loc := { loc with wasBusy := busy }
  -- 4c. Lake project: warning, toolchain tag, build output; read once the switch op is done
  -- (until then the project record is the previous document's)
  if !loc.projectShown && !switching then
    if let some info ← br.sh.project.get then
      let tc := info.toolchainTag?.getD ""
      let route := (info.route?.map (·.name)).getD ""
      loc := { loc with projectShown := true, projectWarning := info.warning?.isSome,
                        toolchain := tc, toolchainTag := Engine.External.Limits.routeTag route tc }
      -- the external engine's labels and refusals name the project's toolchain
      -- (the external engine's check item never changes after this)
      if loc.kind == .external then
        out := { out with engineRefusals := some (refusalsFor loc.kind tc) }
        if cfg.checker != .off then
          out := { out with checkLabel := some (Engine.External.Limits.checkLabel tc),
                            checkRun := some (externalCheckRun tc) }
      -- (the warning of the lookup before this one says nothing any more)
      if info.warning?.isNone && !loc.projectMessage.isEmpty then
        if s.message == loc.projectMessage && out.message.isNone then
          out := { out with message := some "" }
        loc := { loc with projectMessage := "" }
      if let some w := info.warning? then
        if out.message.isNone then
          let message := projectWarningMessage w (KeyMap.keyName cfg.gui .restartEngine)
          out := { out with message := some message }
          loc := { loc with projectMessage := message }
      else if let some b := Engine.External.Limits.banner route tc
          ((info.ws?.map (·.elanReason)).getD "") then
        -- once per project and run
        let key := (info.ws?.map (·.root.toString)).getD ""
        if out.message.isNone && !(← br.sh.bannerShown.get).contains key then
          br.sh.bannerShown.modify (·.push key)
          out := { out with message := some b }
  if let some r ← br.sh.build.get then
    -- `pollBuild` is shared with the no-engine path
    let (loc', d?, firstDone) ← pollBuild br s loc
    loc := loc'
    if let some d := d? then
      out := { out with build := some d }
      if firstDone then
        if out.message.isNone then out := { out with message := some s!"Build: {d.summary}" }
        Project.invalidate r.root
        loc := afterBuild loc
        if needsRestartAfterBuild loc && eng?.isSome && loc.restartAt.isNone then
          loc := { loc with projectWarning := false, restartAt := some now }
        markRestartAfterBuild br r.root (← docKey br loc.path).toString
  -- the blueprint mirror
  let (loc', bp?) ← pollBlueprint br s loc
  loc := loc'
  if bp?.isSome then out := { out with blueprint := bp? }
  -- 5. goals: accept a fresh answer, then ask again if the key moved (`goalsStep`, which
  -- `pollGoals` also runs on every tick between the polls); while the engine elaborates, the
  -- goals of the lines it has passed
  -- (the engine's progress counts only from a poll where it holds the current text: without a
  -- status, or with an op in flight, an unsent edit or a switch, it is not known, so `pollGoals`
  -- waits for the next poll rather than trust a status of the text before)
  let stale := opBusy || switching || loc.pending
  let elaborating := stale || (st?.map (·.busy)).getD true
  let progressAt := if stale then none else st?.bind (·.progressLine)
  -- a request made while elaborating is made again once the engine is idle
  let again := loc.goalsWhileBusy && !elaborating && !busy
  loc := { loc with elaborating, progressAt,
                    goalsKey := if again then none else loc.goalsKey,
                    goalsWhileBusy := loc.goalsWhileBusy && !again }
  let (loc', goals?, waiting) ←
    goalsStep br s loc stale elaborating progressAt (err <|> stoppedErr loc) eng? now
  loc := loc'
  if goals?.isSome then out := { out with goals := goals? }
  if waiting && out.infoStale.isNone then out := { out with infoStale := some true }
  let gwidth := max 28 s.infoWidth
  -- the references request's waiting message
  let mut navOut0 : Array EngineUpdate := #[]
  -- 6. navigation requests: start the latest one once the engine holds the current text
  -- (completion 150 ms after it first appeared); every engine gets them (the external engine
  -- says itself what its server does not answer)
  if let some r := s.navReq? then
    if r.id != loc.navSeen then
      if r.path != loc.path || switching then
        if r.path != loc.path then loc := { loc with navSeen := r.id }
      else
        let first := match loc.navFirstSeen with
          | some (i, t) => if i == r.id then t else now
          | none => now
        loc := { loc with navFirstSeen := some (r.id, first) }
        let waited := r.kind != .completion || now ≥ first + 150
        let ready := waited && !(← br.sh.opBusy.get) && !loc.pending && err.isNone
        if r.kind == .references && busy then
          -- references wait until the file is checked: the engine's answer covers only the
          -- finished prefix until then, and an empty one would read as "no references"; the
          -- request is kept here, as automatic requests take the slot meanwhile
          loc := { loc with navSeen := r.id, refsWaiting := some r }
          if !r.auto then navOut0 := navOut0.push { message := some refsWaitMessage }
        else if r.kind == .audit && loc.kind != .external then
          -- an audit is a new judgement of the file, and it rests on the import of its engine: Lake
          -- is asked again ("The answer of Lake", from the next poll on), and the request is kept
          -- until it answered (6c). One time for each audit: a later request of the same audit (its
          -- first answer was of no use, or another request took its place) has that answer
          if loc.auditAsked? != some r.audit then
            loc := { loc with lakeFor? := none, auditAsked? := some r.audit }
          loc := { loc with navSeen := r.id, auditWaiting := some r }
        else if ready && !(← br.sh.navBusy.get).contains r.kind.tag then
          if let some eng := eng? then
            loc := { loc with navSeen := r.id }
            if r.kind == .audit then loc := { loc with auditSource? := source.map (r.id, ·) }
            startNav br eng r (← br.sh.opEpoch.get) loc.sentLines busy (goalWidth := gwidth)
  -- 6b. the references request kept while the file was checked starts once it is (dropped when
  -- the tab changed)
  if let some r := loc.refsWaiting then
    if r.path != loc.path then loc := { loc with refsWaiting := none }
    else if !busy && err.isNone && !(← br.sh.navBusy.get).contains r.kind.tag then
      if let some eng := eng? then
        loc := { loc with refsWaiting := none }
        startNav br eng r (← br.sh.opEpoch.get) loc.sentLines false (goalWidth := gwidth)
  -- 6c. the audit request that waits for Lake: it starts when the file counts as checked, and is
  -- refused when no verdict can rest on the imports of the file, or when its engine stopped. (An
  -- engine that is about to start again has its answer still to come)
  let auditGap? : Option String := if loc.restartAt.isSome then none else match item with
    | .noProject why | .uncovered why => some why
    | .stopped => some auditStoppedWhy
    | _ => none
  if let some r := loc.auditWaiting then
    if r.path != loc.path then loc := { loc with auditWaiting := none }
    else if loc.lakeFor?.isSome || item == .stopped then
      if auditGap?.isSome then
        loc := { loc with auditWaiting := none }
        navOut0 := navOut0.push { audit := some (r.id, #[]), auditReady := some true,
                                  auditGap := some auditGap? }
      else if item == .ready && !loc.pending && !(← br.sh.opBusy.get) &&
          !(← br.sh.navBusy.get).contains r.kind.tag then
        if let some eng := eng? then
          loc := { loc with auditWaiting := none }
          let audit := source.isSome && loc.sentGen == some s.cur.editGen &&
            sameLines loc.sentLines s.buf.lines
          if audit then loc := { loc with auditSource? := source.map (r.id, ·) }
          startNav br eng r (← br.sh.opEpoch.get) loc.sentLines busy (goalWidth := gwidth)
            (saved? := if audit then some (stateTextLater s) else none)
  let mut navOut : Array EngineUpdate := navOut0.map ({ · with path := some loc.path })
  for (epoch, u) in ← br.sh.navAnswers.swap #[] do
    -- rename edits are positions in the text they were computed for
    if u.renameEdits.isSome && (epoch != (← br.sh.opEpoch.get) || loc.pending) then
      navOut := navOut.push { path := u.path, message := some "Rename cancelled: the file changed" }
    else if let some (id, _) := u.audit then
      if epoch != (← br.sh.opEpoch.get) || loc.pending || opBusy || switching ||
          source.isNone || loc.auditSource? != source.map (id, ·) ||
          !(item == .ready || auditGap?.isSome || loc.kind == .external) then
        navOut := navOut.push { path := u.path, audit := some (id, #[]), auditReady := some false }
      else navOut := navOut.push { u with auditGap := some auditGap? }
    else navOut := navOut.push u
  -- the label this document shows, kept with it for a return (`restoreDoc`)
  if let some c := out.checkLabel then
    loc := { loc with lastCheckLabel := some c, lastCheckRun := out.checkRun }
  -- what the bridge says of the followed document now: this poll's engine item, and the
  -- re-check item as it was reported on this visit, each with the generation of the text
  -- the engine holds (`DocVerdict.record`; a finished check of no known generation is none)
  let epochNow ← br.sh.opEpoch.get
  -- a finished check is of the text the engine was handed: the tab's lines must be those lines
  -- (`sameLines`: the same object, or equal), whatever its version tag says; a tab whose text
  -- is another is still being checked. (An equal copy takes the handed lines' place, so the
  -- next poll compares one pointer.)
  let claimsText := match item with
    | .ready | .noProject _ | .uncovered _ | .awaitingLake => true
    | _ => false
  let sameText := !claimsText || sameLines loc.sentLines s.buf.lines
  if claimsText && sameText && !samePtr loc.sentLines s.buf.lines then
    loc := { loc with sentLines := s.buf.lines }
  let item := if !sameText || (loc.sentGen.isNone && item == .ready) then EngineRun.busy else item
  -- and of the file the tab's path leads to now: read from the disk again every
  -- `Config.holdMs`. An engine pointed at another file (a link on the path was
  -- given another target) says nothing of this one, and the document is opened anew
  let settledNow := !switching && !(← br.sh.opBusy.get) && !opBusy
  let mut item := item
  if settledNow && loc.reopen?.isNone then
    if let some g := guard? then
      let due := now ≥ loc.lastKeyMs + br.cfg.holdMs
      let key ← if due then rekey br loc.path else docKey br loc.path
      if due then loc := { loc with lastKeyMs := now }
      if !(← Guard.pointsAt g key.toString) then
        -- (what the engine said is of the file it holds, not of the one the path leads to now)
        Guard.qualify g identityWhy
        loc := { loc with reopen? := some identityWhy,
                          said := { loc.said with confirmed := none } }
        item := .busy
  let v := loc.said.record loc.sentGen s.cur.editGen (some item) out.checkRun
    (some epochNow)
  loc := { loc with said := v }
  -- written into the engine's own record, for when another tab is followed: while the engine
  -- itself stands behind it (it states a finished check that the bridge confirmed, it stopped,
  -- or it is busy); a finished engine the bridge has not confirmed yet on this visit leaves the
  -- record as it was. Never while a switch runs or an op is in flight (the engine read may be
  -- another document's, or about to be handed another text)
  let settled := settledNow
  if settled then
    if let (some g, some serial, some st) := (guard?, serial?, st?) then
      let claims := match item with
        | .ready | .noProject _ | .uncovered _ | .awaitingLake | .stopped => true
        | _ => false
      if claims || st.busy || !stated then
        let key := (← docKey br loc.path).toString
        discard <| Guard.say g key serial
          { uid := s.cur.uid, verdict := v, run := st.run, version := st.finished,
            lines := loc.sentLines }
        -- the tab whose text the engine holds (of several that name the file)
        if let some k ← br.sh.activeKey.get then
          if ((← br.sh.pool.get).find? k).any (·.state.uid != s.cur.uid) then
            br.sh.pool.modify (·.modifyState k fun m => { m with uid := s.cur.uid })
  -- what the tabs show: the followed tab's row from this poll, the others from their engines'
  -- records
  let (locB, board?) ← publish br s loc now
    (some { path := loc.path.toString, uid := s.cur.uid, verdict := v })
  loc := locB
  if board?.isSome then out := { out with board := board? }
  -- the files behind the check and the settings that its engine was created with, for what else
  -- rests on them (the rows of the Audit tab). A file without a project has no answer of Lake: its
  -- imports are the toolchain's and the app's, and one of IDEiL's own engines watches them
  let noLake := item == .ready && loc.kind != .external && project?.any (·.ws?.isNone)
  let importStamp? ← match loc.importStamp? <|> if noLake then some 0 else none, guard? with
    | some files, some g => pure (some (mixHash (← Guard.tokenOf g) files))
    | _, _ => pure none
  if loc.importStampSent? != some importStamp? then
    loc := { loc with importStampSent? := some importStamp? }
    out := { out with importStamp := some importStamp? }
  br.loc.set loc
  let empty := out.importStamp.isNone && out.board.isNone &&
    out.engineLabel.isNone && out.workers.isNone && out.diagnostics.isNone &&
    out.goalsText.isNone && out.goals.isNone && out.infoStale.isNone &&
    out.message.isNone && out.checkLabel.isNone && out.build.isNone &&
    out.semTokens.isNone && out.symbols.isNone &&
    out.declStatus.isNone && out.progressLine.isNone && out.audit.isNone &&
    out.blueprint.isNone
  -- the document these answers are for: the reducer drops doc-level fields for another tab
  -- with the generation of the text the engine holds: what its items are about
  -- and the engine run they are of: the op epoch (every op on the document's engine ends by
  -- moving it, and so does a worker the engine replaced by itself)
  let run ← br.sh.opEpoch.get
  return (if empty then #[]
    else #[{ out with path := some loc.path, gen := loc.sentGen, run := some run }]) ++
    inputUps ++ navOut

/-- What keeps the bridge from rest for state `s`, as of its last `poll` (`none`: it is at rest).
This is something that it owes the marks, which is pending, in flight or queued:

* an op runs or is wanted. Examples are a switch, a restart, an edit not sent, or a document to open
  again. Others are a hidden tab whose engine does not hold its text, or a kept engine without a
  tab;
* what the engines say is to be published again (`publish`: a record changed, or trust is to be
  asked);
* the engine of the shown document was busy at the last poll;
* the inputs of that engine are not confirmed at the present op epoch. This does not apply when it
  is stopped, or when it gave no answer and its question is still out;
* a re-check or declaration-status request runs, or is wanted of an engine that is not stopped (a
  re-check owed by a tab with unsaved changes waits for its save, `recheckStep`, and is not waited
  for). A stopped engine is asked nothing until its restart. The bridge also does not wait for an
  engine that gave no answer about its inputs when that question is out;
* one of their answers waits to be taken, or an answer of a round of questions about the inputs
  that changes what the marks say (`Shared.inputsAnswers`: no answer, or an input that changed, or
  a confirmation for an engine that gave no answer before, `Shared.inputsSilent`; the next poll
  reads it and only then takes the statement back or lets it stand again);
* the answer of Lake for the file itself is still to come.

The periodic question about the inputs continues at rest, and it is not part of this.
`Shared.inputsRounds` counts its rounds. The requests that feed no mark (goals, tokens, navigation)
are also not part of this. A later poll or round finds what the world changed without a signal to
the bridge (a file, an import, the death of a worker). Thus a reader lets those pass before it asks.
-/
def unrest? (br : Bridge) (s : State) : IO (Option String) := do
  let loc ← br.loc.get
  let sh := br.sh
  let epoch ← sh.opEpoch.get
  if ← sh.opBusy.get then return some "an op is in flight"
  -- an answer about the inputs not read yet that changes what the marks say: one that takes back
  -- what an engine said (no answer, or an input that changed), or one that confirms the inputs of
  -- an engine that gave no answer before (`inputsSilent`: the next poll takes it out of that set
  -- and its marks can come back). The marks are not settled before the next poll reads it. Any
  -- other confirming answer changes nothing (the periodic questions go on at rest; a confirmation
  -- still owed is "the inputs are not confirmed" below)
  let silentKeys ← sh.inputsSilent.get
  let unsettles (a : InputsAnswer) : Bool := match a.answer with
    | none | some (.changed _) => true
    | some _ => silentKeys.contains a.key
  if (← sh.inputsAnswers.get).any unsettles then return some "an answer about the inputs waits"
  if loc.switchWanted || epoch < loc.switchEpoch then return some "a tab switch is under way"
  if loc.inputsSweep then return some "the engines are to be asked about their inputs"
  if ← sh.trustDue.get then return some "trust is to be asked again for the tabs"
  if loc.boardRev != some (← sh.rev.get) then
    return some "what the engines say is to be published"
  if loc.reopen?.isSome then return some "the document is to be opened anew"
  if !(← sh.settingsChanged.get).isEmpty then
    return some "a project's changed settings are to be acted on"
  -- the engine in front gave no answer about its inputs and that question is still out: what it
  -- said was taken back, it is asked again when the question returns, and nothing that is still
  -- out with it (a re-check, its declaration statuses) is waited for
  let silent := !loc.noEngine && (← sh.inputsSilent.get).contains (← frontKey br)
  if !silent then
    if ← sh.checkBusy.get then return some "a re-check runs"
    if ← sh.declBusy.get then return some "the declaration statuses are being asked for"
  if (← sh.checkAnswer.get).isSome then
    return some "a re-check's answer waits"
  if (← sh.declAnswer.get).isSome then return some "declaration statuses wait"
  if ← sh.checkLost.get then return some "a lost check is to run again"
  if !loc.noEngine then
    -- (a restart asked for on a tab without an engine starts nothing and is dropped at the next
    -- switch)
    if loc.restartAt.isSome then return some "a restart is scheduled"
    if loc.pending then return some "an edit is not sent"
    if loc.wasBusy then return some "the engine is busy"
    -- an engine that is stopped or failed is asked nothing (`poll` starts no re-check or status
    -- request on it): what is still wanted of it waits for its restart, which is not due
    let halted := loc.stopped || loc.shownError.isSome
    if !halted && !silent then
      -- (a re-check owed while the tab has unsaved changes waits for its save: `recheckStep`)
      if loc.checkWanted && s.cur.checkSource?.isSome then return some "a re-check is wanted"
      if loc.declWanted then return some "the declaration statuses are wanted"
    if !halted && !silent && loc.inputsEpoch? != some epoch then
      return some "the inputs are not confirmed"
    if (← sh.project.get).any (·.check?.isSome) then return some "Lake's answer is to come"
  -- the pool against the open tabs (`poolUpkeep`)
  let pool ← sh.pool.get
  let (held, _) ← openEngineDocs br s
  if !(pool.unheld held).isEmpty then return some "a kept engine no tab holds is to be closed"
  let focus ← if loc.noEngine then pure none else pure (some (← docKey br loc.path).toString)
  for d in s.allDocs do
    if !d.usesEngine then continue
    let k := (← docKey br d.doc.path).toString
    if focus == some k then continue
    let some m := pool.find? k | continue
    if m.state.uid != 0 && m.state.uid != d.uid then continue
    if m.state.gen != some d.editGen && m.state.snap.isSome then
      return some "a hidden tab's text is to be handed to its engine"
  return none

/-- True if the bridge is at rest for state `s` (`unrest?` names nothing). -/
def quiescent (br : Bridge) (s : State) : IO Bool := return (← unrest? br s).isNone

end EngineBridge

end Ideil.UI
