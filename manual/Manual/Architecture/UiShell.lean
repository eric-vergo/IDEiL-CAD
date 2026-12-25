/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import Manual.Meta
import Ideil.UI.App
import Ideil.UI.EngineBridge

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open IdeilManual

#doc (Manual) "The Shell Loop and the Engine Bridge" =>
%%%
tag := "arch-ui-shell"
htmlSplit := .never
%%%

All parts up to this point were pure. This chapter is about the modules where the effects occur:

* the loop that the two front ends run. It reads input, gives it to the reducer, does the commands
  of the reducer, and presents frames.
* the jobs that run the requests of the reducer on other threads
* the terminal front end
* the *engine bridge*. It connects the editor to an engine, and never lets the reducer, or the
  thread on which it runs, wait for one.

These modules are in their own layer above the project services
({ref "arch-overview-layers"}[The Layers]), and the reducer cannot import them.

# The Loop
%%%
tag := "arch-ui-shell-loop"
%%%

A {name}`Ideil.UI.Shell` is the state of the loop around the pure state. It holds these items:

* the last frame presented (`none` forces a full repaint), and if something can have changed after
  it
* the running jobs
* the last press, to count double clicks
* the pending writes of recovery copies
* the running shell of the terminal panel
* the GUI's own records: the title shown, the shape of the pointer, the font size.

One iteration is {name}`Ideil.UI.tickOnce`:

```
  readInput               the front end's events
  drainJobs               answers of finished jobs
  drainTerminal           the terminal panel's output
  applyEvents             the tick, then each event through
                          update, and runCmds on its commands
  (quit?)                 end the panel's shell, write the
                          recovery copies (hot exit) or
                          remove them (Discard), stop
  afterTick               tell the engine about an edit,
                          schedule the recovery copy, compare
                          the active tab with the disk, poll
                          the engine hooks
  prepareFrame, present   the caches; the front end draws
```

{name}`Ideil.UI.runWith` repeats it until quit, as a loop and not as a recursion. Thus a long
session does not make the stack grow. All that the two front ends share is here. A
{name}`Ideil.UI.Platform` holds the differences: the clipboard, the title, the crash-recovery
hook, the font size, the native dialogs and the web tabs. The two functions that read input and
present a frame are also different, and the front end gives them as arguments.

The clock tick goes first in each iteration, so that the reducer sees the time before the events
of that time. On the way in, IDEiL stamps mouse presses with their click count
({name}`Ideil.UI.stampClicks`). Presses on the same cell in 350 ms count up to three. Thus the
reducer knows a double or triple click without its own clock.

```lean (name := uiClicksEx)
open Ideil.Core Ideil.Term Ideil.UI in
#eval
  let sh : Shell := { st := State.ofDoc {} }
  let m : Mouse := { kind := .press, button := .left,
                     col := 5, row := 2 }
  let presses := [(1000, m), (1200, m), (1400, m),
    (1500, m), (2500, m), (2600, { m with col := 6 })]
  let step := fun ((sh, out) : Shell × List Nat) (t, m) =>
    let (sh, m) := stampClicks sh t m
    (sh, out ++ [m.clicks])
  (presses.foldl step (sh, [])).2
```

```leanOutput uiClicksEx
[1, 2, 3, 1, 1, 1]
```

# Commands and Jobs
%%%
tag := "arch-ui-shell-jobs"
%%%

{name}`Ideil.UI.runCmds` runs the commands of a step in order, and stops at a quit. The commands do
these tasks:

* save through the project services
* open a file. For an image, it first probes the header.
* tell the engine hooks about a switch, a change, a save or a restart
* set the clipboard and the title
* compare the tabs with the disk
* open a URL with the handler of the system
* give {name Ideil.UI.Cmd.io}`Cmd.io` to {name}`Ideil.UI.runJob`.

IDEiL answers a paste immediately. It gives the text of the clipboard back through the reducer.

`runJob` has one case for each {name}`Ideil.UI.AppJob`. A job that can take time runs in a task
(`IO.asTask`). Jobs that block in a process or in a long walk of the file system use
`prio := .dedicated`. Thus they do not hold threads of the pool of the runtime.

The result of the task is the one event that answers the job. The task joins
{name Ideil.UI.Shell.jobs}`Shell.jobs`, and `drainJobs` collects the finished tasks at the start of
each iteration. A job that fails answers nothing, and does not stop the loop.

The synchronous jobs run before the next command. These are the small writes that must be on disk
before a quit, and the native dialogs. IDEiL puts their answer in the queue in the same way.
Directory lists, the workspace scan, searches, git, file operations, sessions, the site server and
page queries all get to the reducer only as events.

A job does its work in its task. The task gets the values of the state, never a calculation of
them on the main thread. A large answer is marked shared in its task (`App.sharedHere`). Thus the
first frame of a job costs what any frame costs.

Some of the jobs, by what they keep off the main thread:

* The find bar in a document of more than {name Ideil.UI.Find.bigLines}`Find.bigLines` (20,000)
  lines. {name Ideil.UI.AppJob.findSearch}`AppJob.findSearch` searches
  {name Ideil.UI.Find.batchLines}`Find.batchLines` lines for each answer
  ({name Ideil.UI.AppMsg.findBatch}`AppMsg.findBatch`,
  {name Ideil.UI.Find.searchRange}`Find.searchRange`,
  {name Ideil.UI.Find.literalInLine}`Find.literalInLine`).
  * A newer search stops an older one through `findLatest`, and
    {name Ideil.UI.AppJob.findCancel}`AppJob.findCancel` stops it.
  * The find state records what was asked and how far it got
    ({name Ideil.UI.FindState.searchWanted}`FindState.searchWanted`, `searchJob`, `searchedTo`,
    `searchNear`, `showWhenFound`, `pendingStep`, and
    {name Ideil.UI.State.findTask}`State.findTask`).
  * An edit during the search moves it ({name Ideil.UI.FindState.followEdit}`FindState.followEdit`).
  * Replace All replaces each match of the document as one undo step
    ({name Ideil.UI.Find.replaceEvery}`Find.replaceEvery`), not only the 10,000 that the highlight
    keeps.
* {name Ideil.UI.AppJob.releaseSymbols}`AppJob.releaseSymbols` frees a replaced large outline on a
  job thread.
* The `themeWork` and `themeMap` of the theme designer ({ref "arch-ui-themes"}[Themes]).
* The catch-up lexing and the outline merge of a large file
  ({ref "arch-ui-views-caches"}[Frame Caches]).

The shell also does the file work that the reducer cannot do:

* the bytes that a save writes: each line with its own line end
  ({name}`Ideil.Core.Document.Layout.payload`, also for a recovery copy and for the crash handler).
  {api}`Ideil.UI.App.Publish` freezes the text, writes it and gives the answer to the tab
* the recovery copies of each unsaved buffer (`wantedCopies`): the tab of a file, a tab that was
  never saved, and the input of the scratchpad. IDEiL writes a copy one second after the last
  change, and at most three seconds after the first change that is not yet copied. It writes a copy
  again when its source changes or a write fails. For a tab the source includes its identity,
  buffer generation, both line ending settings and its place in the workspace. Changing the line
  ending sequence alone is enough to replace the copy. The copies are in the settings folder
  ({ref "arch-project-modules"}[{api}`Ideil.Project.Recovery`]).
* the disk check. It reads the metadata of the open files and gives the results to the pure rule
  of the reducer ({ref "arch-ui-editing-disk"}[Files Changed on Disk]).

The shell of the terminal panel starts on a pseudo-terminal ({ref "arch-rt-pty"}[Pseudo-Terminals])
with the environment of the editor. IDEiL reads its output without blocking on each iteration.

*Recovery copies and hot exit.* IDEiL never writes a copy on the main thread. `writeCopyLater` gives
the buffer to a task. The task serializes it, puts the header in front ({name}`Ideil.UI.Backup`),
and writes the copy durably ({name Ideil.Rt.IO.writeDurable}`Rt.IO.writeDurable`). A durable write
is a temporary name, `fcntl(F_FULLFSYNC)` through {file}`c/ideil_flush.c`, a rename, and the entry
of the folder flushed. The tasks are one chain, so copies are written in the order in which they
were made. A removal of a copy, and the read of File ▸ Restore from Recovery Copy, wait for the
chain.

The shell removes the copies that it owns when no unsaved buffer wants them. It owns a copy if it
wrote it, or if the state restored it ({name Ideil.UI.State.restoredCopies}`State.restoredCopies`).
Each write reads its copy back ({name Ideil.Project.Recovery.writeChecked}`Recovery.writeChecked`),
and records how it ended. The records are `Files.copyOutcomes` by the path of the copy, and
`Files.copyReports` by the tab, each a `CopyResult`.

* {name Ideil.UI.State.recoveryOn}`State.recoveryOn` tells if IDEiL keeps copies at all. IDEiL
  restores them at the start and on Open Folder.
* {name Ideil.UI.State.backupsOn}`State.backupsOn` tells if IDEiL can write them now. A probe of the
  folder at the start decides it first ({name Ideil.Project.Recovery.probe}`Recovery.probe`), and
  then the outcome of each write (`noteCopyResults`). Thus a folder that becomes unwritable, or a
  full disk, sets it to off with one message.

Each quit dialog records the text that it names when it opens
({name Ideil.UI.State.quitNamed}`State.quitNamed`, a {name}`Ideil.UI.QuitRule.Named`): the unsaved
tabs, and the input of the Scratchpad when no copy keeps it
({name Ideil.UI.State.scratchUnkept}`State.scratchUnkept`,
{name Ideil.UI.State.quitNamedNow}`State.quitNamedNow`). A quit without a dialog records nothing.
Every quit but a signal's runs `Files.quitChecked`, which applies the quit rule of
{api}`Ideil.UI.QuitRule`:

1. It writes the copy of each item it keeps ({name Ideil.UI.QuitRule.keeps}`QuitRule.keeps`: the
   unsaved items that the record does not name), when its text changed, and waits for the chain.
   Each write reads its copy back.
2. It reads each kept copy again and compares it with the text that it must hold and with this
   instance as its writer (`copyTrouble`). A copy that another program changed, removed or replaced
   by a link is written again. Only a copy that still fails is not current, with the true reason.
3. It asks {name Ideil.UI.QuitRule.mustName}`QuitRule.mustName` which items the record does not
   name and have no current copy. If there are some, the `uncopiedQuit` of the state shows the
   dialog that lists those items, and adds them to the record. When the only such item is the
   input, the dialog offers {menu}[Quit] and {menu}[Cancel]
   ({name Ideil.UI.State.inputOnlyDialog}`State.inputOnlyDialog`).
4. It removes the copies of what the record names
   ({name Ideil.UI.QuitRule.removes}`QuitRule.removes`), and each copy of the shell that no kept
   item has (`clearRecovery`).
5. A copy that it cannot remove goes into the marker beside the recovery folder
   ({name Ideil.Project.Recovery.markDiscarded}`Recovery.markDiscarded`), and `removeFailedQuit`
   of the state tells the user one time. The next start does not restore such a copy
   ({name Ideil.Project.Recovery.loadFor}`Recovery.loadFor`).

Thus the close button and a quit from the system wait on a dialog only when an unsaved item has no
current copy. A quit through the {menu}[Discard] of the dialog removes the copies of what the
dialog named, and keeps the others.

Every quit but a signal's passes these steps. These theorems are about the decision of steps 3
and 4 and about the quit question ({ref "proved-properties"}[Proved Properties]):

* `IdeilProofs.UI.QuitRule.named_or_kept`: when `mustName` gives no entry, the item of each entry
  is named by the record and is in `removes`, or the entry's copy is current and its item is in
  `keeps`.
* `IdeilProofs.UI.QuitRule.mem_removes`, `mem_keeps` and `not_mem_keeps_of_mem_removes`: an item
  is in `removes` exactly when the record names it and an entry has it, and in `keeps` exactly
  when the record does not name it and an entry has it. No item is in both.
* `IdeilProofs.UI.QuitRule.quitNamedNow_has`: the record of the quit question names an item
  exactly when it is the item of a row of {name Ideil.UI.State.quitItems}`State.quitItems`.
  `uncopiedQuit_has`: the record after
  the dialog of the items without a current copy names an item exactly when the record before it
  names it or one of those entries has it.
* `IdeilProofs.UI.QuitRule.quitDialog_of_tab`, `quitDialog_inputOnly` and
  `quitCommand_record_dialog`: when a row of `quitItems` is a tab, the dialog offers
  {menu}[Save All] and its list is the names of exactly the rows, in order; the dialog is the
  input's {menu}[Quit] and {menu}[Cancel] only when every row is the input; the quit command makes
  its record and its dialog from the same rows.
* `IdeilProofs.UI.QuitRule.listed_perm` and `listed_input_first`: the order of a dialog's list is a
  permutation of the entries, with no tab before the input of the Scratchpad.
* `IdeilProofs.UI.QuitRule.rowsApart_spec` and `fitRows_apart`: two equal rows that `fitRows` gives
  a dialog's list are rows of equal lines.
* `IdeilProofs.UI.QuitRule.composingEntries_mustName`: a composition of the input method that is
  not in its tab makes `mustName` give that tab.

The theorems stop at the shell and speak of the entries and the record they are given. The tests
examine that the entries cover every unsaved item and tell truly what each copy holds, that the
record is that of a dialog the user answered, that the shell removes and keeps the copies that the
functions name, and that the view draws the dialog's list.

A quit dialog names each item by a label
({name Ideil.UI.QuitRule.labels}`QuitRule.labels`), in the visible form of its name
({name}`Ideil.Core.Invisible.visibleName`). The dialog marks the lines of its list
({name Ideil.UI.Dialog.listSpan}`Dialog.listSpan`). It draws them as the rows of
{name Ideil.UI.QuitRule.fitRows}`QuitRule.fitRows` at the width of its box: in cells in the terminal
({name Ideil.UI.Dialog.fitList}`Dialog.fitList`), in points in the GUI
({name Ideil.UI.PxDialog.bodyLines}`PxDialog.bodyLines`). Two items do not show as the same row.
When the box cannot hold such rows, the terminal dialog is too small
({name Ideil.UI.Dialog.tooSmall}`Dialog.tooSmall`) and shows no row of the list.
At the start, `initialState` reads the copies of the workspace root
({name Ideil.Project.Recovery.loadFor}`Recovery.loadFor`). It sets aside as `.bad` a copy that does
not decode. The pure {name Ideil.UI.State.applyBackups}`State.applyBackups` puts the copies in their
tabs. A tab refuses a copy only when it holds a change that its file does not hold
({name Ideil.UI.EditorDoc.holdsChange}`EditorDoc.holdsChange`): lines that are not the saved
lines, or an end-of-line sequence that is not the sequence of the file. A tab that has unsaved
changes only because Lean reads its file as a different text holds no such change. It takes the
copy, and the shell writes no copy of it (`copyPlan`). An Open Folder asks for the copies of the
new root with
{name Ideil.UI.AppJob.loadBackups}`AppJob.loadBackups`.

# The Terminal Front End
%%%
tag := "arch-ui-shell-tui"
%%%

{api}`Ideil.UI.App` is the side of the terminal. It holds these functions:

* {name}`Ideil.UI.initialState`, shared with the GUI. It holds the files and folder from the command
  line, the restored session, the settings and the recent lists. It also holds the Welcome tab when
  there is nothing to show.
* {name}`Ideil.UI.run`. It sets raw mode, the alternate screen, bracketed paste, and mouse and focus
  reporting to on. Then it runs the loop with the input and output of a terminal.

Input waits at most 100 ms for standard input or for the pty of the terminal panel. Thus a tick
comes at least ten times a second, and the output of the panel shows when it arrives. The bytes go
through the incremental decoder. A single Esc arrives after 50 ms without more bytes.

IDEiL draws a frame only when something changed, as the difference from the last frame
({ref "arch-term-ansi"}[Terminal Output]). A resize signal forces a full repaint. IDEiL restores the
terminal in a `finally`, before the engine shuts down. Thus a slow shutdown never leaves the user in
raw mode.

{api}`Main` parses the command line and selects the engine and the checker (`con-leche` or `off`,
from the flag, then the environment variable, then the default). It creates the bridge and runs the
editor. {api}`Ideil.UI.Launch` holds what the two executables decide before the bridge exists:

* the default engine, the supervised worker ({ref "arch-engine"}[The Engines])
* the start message of the first tab
* that a single unreadable path opens with no engine.

# The Engine Bridge
%%%
tag := "arch-ui-shell-bridge"
%%%

The bridge keeps the engines of the open documents. With the supervised engine, there is one for
each document ({ref "arch-engine-pool"}[A Worker per Open Document]). It speaks to the engine of the
active tab, and implements the {name}`Ideil.UI.Hooks` of the loop. IDEiL calls the hooks in these
cases:

* on open, on each change, save, switch and restart, and on a build or blueprint command
* one time for each engine tick, to *poll*. This is every 100 ms, and also in the tick of a tab
  switch. Thus the frame after a switch shows the engine item of the new tab.
* on each tick of the loop, for the goals at the caret (`pollGoals`), and then for the search of
  workspace symbols ({name Ideil.UI.Hooks.pollSymbols}`Hooks.pollSymbols`,
  {name Ideil.UI.EngineBridge.pollWsTick}`EngineBridge.pollWsTick`).

An answer of either of the last two marks the frame as the frame of an answer
({name Ideil.UI.Shell.answerFrame}`Shell.answerFrame`). Thus the background pacing never holds the
frame that shows it.

The rule of the bridge is that no hook blocks. An engine call that can wait runs on its own task.
Examples are the open of a document, an edit sent, a restart, a request for goals, and any request.
The hooks only record what is wanted, and look at what the tasks left.

: Operations, serialized

  The calls that change the view of the engine on the document (create and open, update, restart)
  are *operations*. At most one is in flight. `poll` starts one only when the previous one is
  finished, as the rules of the engine interface say ({ref "arch-engine-interface"}[The Interface]).

  Each operation on the shown document or its engine ends with an increase of an *operation epoch*,
  also when it failed. The operation that gives the kept engine of a hidden tab its changed text
  does not change the epoch. Thus what was answered about the shown document stays current.

  The rows of the hidden tabs come from one look-up in a hash table for each tab: the first tab
  of each path, the folders that trust refuses, and the kept engine of each file
  ({name}`Ideil.UI.EngineBridge.hiddenTabs`, {name}`Ideil.UI.EngineBridge.memberIndex`). Thus the
  work is linear in the number of open tabs.

  The end of "busy" reads the diagnostics and starts the checks. A poll that finds the engine not
  busy at a different epoch than the last such poll counts as such an end. This is true also when no
  poll between them saw it busy ({name Ideil.UI.EngineBridge.Local.idleEpoch?}`Local.idleEpoch?`).
  Assume that the text was given and finished between two reads of the status. Even then, IDEiL
  never reports the text as checked with the diagnostics of the text before it.

: Requests, single-flight

  The kinds are goals at the caret, semantic tokens, declaration statuses, navigation requests and
  re-checks. Each kind has a busy flag, so at most one of each is in flight. Each leaves its answer
  in a slot, with the epoch at which it was asked.

  Some answers describe the text by position: tokens, statuses, goals and rename edits. Such an
  answer is dropped if the epoch moved on. That is, an edit, a restart or a tab switch occurred
  after the question. Thus IDEiL never applies it to text for which it was not calculated.

  An answer that is a verdict on one version of the text (of the re-check, of the replay) must
  meet more conditions. The epoch moves when an operation ends, but the generation that each report
  names
  ({name Ideil.UI.EngineBridge.Local.sentGen}`Local.sentGen`) moves when it starts. The answer
  counts
  only with all of these conditions:

  * the epoch is unchanged
  * no operation is in flight
  * no edit waits to be sent
  * the generation is the generation at which its question started
    ({name Ideil.UI.EngineBridge.Local.checkRunGen?}`Local.checkRunGen?`).

  Without these conditions, IDEiL can record an answer about the text before an Undo as a verdict on
  the text after it. This occurs when the answer arrives while the text after the Undo goes to the
  engine.

  Goals also have a tag with the caret for which they were asked. The bridge asks for them and shows
  them on each tick of the loop, not only at the engine poll. A caret that moves from rest is asked
  for in the frame of its move. The answer is drawn in the first frame after it came.

  A caret that continues to move (a held arrow key) is asked for after it rested for 50 ms, the
  infoview delay of VS Code. It is asked for only at the position where it rests. With one request
  in flight, a newer position replaces any that waited ({name}`Ideil.UI.EngineBridge.GoalsPace`).

  The bridge asks for goals while the file is still checked, when the check has passed the line of
  the caret. `goalsStep` separates three facts
  ({name Ideil.UI.EngineBridge.Local.elaborating}`Local.elaborating`,
  {name Ideil.UI.EngineBridge.Local.progressAt}`Local.progressAt`). These are if the bridge holds
  the current text (`stale`), if the engine elaborates, and its progress line (`goalsReached`). The
  progress line counts only from a poll that holds the current text:

  * Before the check passes the line, it shows `waitingGoalsNote` ("Waiting for Lean…") instead of
    the old goals, one time for each key
    ({name Ideil.UI.EngineBridge.Local.goalsNoteKey}`Local.goalsNoteKey`).
  * While the bridge does not hold the current text, the progress is unknown. Then it keeps the last
    goals, marked `(updating…)`
    ({name Ideil.UI.EngineBridge.Local.goalsWaitKey}`Local.goalsWaitKey`).
  * It asks one more time when the check ends
    ({name Ideil.UI.EngineBridge.Local.goalsWhileBusy}`Local.goalsWhileBusy`).

  The task of the operation makes the text of the document for an update, an open or a restart
  ({name Ideil.UI.EngineBridge.stateTextLater}`EngineBridge.stateTextLater`), not the main thread.

: The debounce

  `onDocChanged` only marks the text as edited. It keeps no buffer. Thus an edit never shares the
  lines of the tab with the bridge, and the next edit does not copy them. `poll` sends the text of
  the tab after 200 ms without an edit. Thus typing sends one update for each pause, not one for
  each key. The engine guards of a tab that opens read the tab's own lines, not the file
  again.

: Following the active tab

  A tab switch resets the state of the bridge for each document, and starts a switch operation.
  Until the operation runs, the bridge holds back each answer, because the engine still describes
  the previous tab. With the supervised engine, the document that you left keeps its engine and
  its state in the pool. The switch operation makes the new tab's own engine the active
  engine when it has one. Nothing is elaborated again, and its state comes back. If it has none,
  the operation creates it.

  Each tick also checks the pool against the open tabs. The bridge stops the engine of a closed
  tab, and parks an engine whose document is not shown. Updates hold the path that they are about,
  and the reducer drops document fields for a different tab
  ({ref "arch-ui-state-engine"}[Engine Updates]).

`poll` does its steps in a fixed order, numbered in the code:

1. open the active tab
2. a scheduled restart
3. the debounced edit
4. the status and the label of the engine
5. the diagnostics, tokens, statuses and re-checks
6. the answers that the tasks left, together with the output of the build
7. the goals at the caret
8. the navigation requests.

The order keeps it correct. The switch and the restart must see no operation in flight before an
edit can start one. The status decides if the engine is busy, and the next steps use this. Goals
and requests are asked only when the engine holds the current text.

The bridge also does the work that runs next to the engine:

* *Re-checks* ({ref "arch-kernel"}[Kernel Checks]). An idle poll starts a background export and a
  re-check by con-leche after a save. It also does this one time after an open or an engine restart,
  even if some declarations have errors. IDEiL merges its verdict into the declaration statuses. It
  asks again if a worker was replaced during the check.
* *Builds*. F7 starts a build in the root of the workspace. Its output becomes the data of the
  Build panel while it changes. When a build finishes and the open file had an import error, the
  engine restarts, so that it imports the new `.olean`s.
* The builds of the *blueprint* and its `vbp` server share the build slot. The bridge reports their
  state as the blueprint mirror.

The bridge sends each of these to the reducer only when it changed. Thus an idle tick sends
nothing.

The bridge also decides which engine a tab gets ({name}`Ideil.UI.EngineBridge.kindFor`). The
embedded engine runs in the process of the editor itself. There, IDEiL cannot stop a runaway
`#eval`, never frees an imported environment, and can import only `.olean`s of the editor's own
toolchain. Thus a file that can hit one of these limits goes to a different engine. A workspace set
to a different Lean gets the external server.

The supervised engine runs the same code in a worker that a restart replaces, so only the toolchain
rule applies to it. The conversions from the types of the engine to the mirrors of the user
interface are pure ({api}`Ideil.UI.EngineBridge.Convert`). This keeps the reducer free of `Lean.*`.

# Testing
%%%
tag := "arch-ui-shell-tests"
%%%

Each GUI stub test tests the loop, because it runs the frames of the GUI shell over it. The pty
suite also tests it, because it runs the terminal editor through a pseudo-terminal
({ref "arch-testing-layers"}[The Test Layers]). The bridge has unit tests with a fake engine for the
scheduling rules. These rules are one operation at a time, the epoch, answers held back during a
switch, and the debounce. The engine suite runs it against the three real engines.

# Modules
%%%
tag := "arch-ui-shell-modules"
%%%

: {api}`Ideil.UI.App`, {api}`Main`, {api}`Ideil`

  The terminal front end, `initialState`, and the umbrella of the parts of the shell. The `ideil`
  executable. The root module of the library, which imports what the executables and tests use.

: {api}`Ideil.UI.App.Shell`, {api}`Ideil.UI.App.Loop`

  `Hooks`, `Platform`, `Shell`. `applyEvents`, `afterTick`, `drainJobs`, `tickOnce`, `runWith`.

: {api}`Ideil.UI.App.Commands`, {api}`Ideil.UI.App.Jobs`, {api}`Ideil.UI.App.Files`,
  {api}`Ideil.UI.App.Terminal`

  `runCmds`. `runJob`. Recovery copies, save bytes, the disk check and the open of URLs. The
  process of the terminal panel.

: {api}`Ideil.UI.App.Cad`, {api}`Ideil.UI.App.CadLive`

  The CAD views' sessions with their CAD workers: the requests, each in a task of its own, the
  checks of a picture before it is decoded, and the pictures kept in the picture store.

: {api}`Ideil.UI.App.CadPreview`

  The one CAD worker for the preview of an operation: opened with the form, ended with it.

: {api}`Ideil.UI.Launch`

  The engine choice and start message that the two executables share.

: {api}`Ideil.UI.EngineBridge`, {api}`Ideil.UI.EngineBridge.Config`,
  {api}`Ideil.UI.EngineBridge.Types`

  The hooks. The engine kinds, the configuration, the guards and the creation of engines. The
  shared and UI-thread state of the bridge.

: {api}`Ideil.UI.EngineBridge.Ops`, {api}`Ideil.UI.EngineBridge.Requests`,
  {api}`Ideil.UI.EngineBridge.GoalsPace`, {api}`Ideil.UI.EngineBridge.Goals`,
  {api}`Ideil.UI.EngineBridge.Poll`

  The serialized operations and the document hooks. The single-flight requests. When the goals are
  asked for, on each tick. The poll of each tick.

: {api}`Ideil.UI.EngineBridge.Kernel`, {api}`Ideil.UI.EngineBridge.Build`,
  {api}`Ideil.UI.EngineBridge.Convert`

  Re-checks and declaration statuses. `lake build` and the blueprint. Engine data to the mirrors of
  the user interface.
