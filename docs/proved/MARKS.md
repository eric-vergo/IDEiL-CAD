# Every mark and wording in the editor

What each display in the editor says, the exact state condition behind it (in words), the code that decides
it, and the tests that hold it. "Tab" is the tab of a Lean file; "the bar" is the status bar, which is **hidden
by default** (`manual/Manual/Guide/Window.lean`); while it is hidden each Lean tab carries the file's check
state after its name (`Ideil/UI/State/TabCheck.lean` `State.tabChecksShown`). Pictures of each state are in
`shots/` (`MATRIX.md` lists them; the terminal UI has the same marks as text). The design and the alternatives
that were weighed are in `docs/design/proved-and-marks.md`.

Words used below:

- **generation**: a counter on each open tab's text (`EditorDoc.editGen`), moved by every change of its lines
  in the one function that changes them (`Ideil/UI/State/Doc.lean` `EditorDoc.withText`: an edit, Undo, Redo, a
  reload from disk, a restored recovery copy, Replace in Files). Everything an engine says of a document is
  recorded with the generation of the text it was about (`Ideil/UI/EngineReport.lean` `DocVerdict`,
  `DocVerdict.record`) and counts only while the tab's text is still at that generation. A statement that
  asserts something of a version and names no generation is dropped, never stamped with the current one. A
  statement also carries the lines the engine was handed (`Said.lines`), and counts only for a tab whose
  lines are those (next section).
- **stated finished**: the engine's own statement that it finished the version it holds
  (`Ideil/Engine/Types.lean` `EngineStatus.finished`). Producers: the supervised engine keeps what its *live*
  worker pushed for the version it was last given and clears it on every edit sent, start, kill and end of
  the worker (`Ideil/Engine/Supervised.lean` `handleMsg`, `mutate`, `kill`, the reader's end, `status`); the
  embedded engine sets it when the reporter of the current generation finished without failure
  (`Ideil/Engine/Embedded.lean`, `status`); the external engine derives it from the server's progress or
  its answer for the current version (`Ideil/Engine/External.lean`, `status`). An engine that is merely not
  busy has stated nothing.
- **inputs confirmed**: the engine was asked, at the current operation epoch, whether the build products its
  header imported (outside the toolchain's own library) still have the modification time and size they had
  when they were loaded, and said yes (`Engine.inputs`; the bridge: `Ideil/UI/EngineBridge/Poll.lean`
  `askInputs`, `takeInputs`; how often: "The interval of the question about the inputs" below). For
  each module these are all the files its import reads, as Lean 4.36's `importModules` reads them
  (`Ideil/Engine/Embedded.lean` `importParts`): the `.olean`; for a `module` file (the `.olean`
  records it), the `.olean.server` and `.olean.private` beside it (`Lean.OLeanLevel.adjustFileName`;
  for any other file the import reads the `.olean` alone, `readModuleDataPartsOfMod`); and the
  compiled code, `.ir.sig`, and `.ir` when `.ir.sig` is there (`readIRPartsOfMod`, for any file). A
  part a module does not have is watched for its arrival (`.ir` only once `.ir.sig` is there). A
  module that Lake takes from its artifact cache is imported from the files Lake names there
  (`Lean.importModules`'s `arts`, from `lake setup-file`'s `importArts`), which are its inputs, with
  Lake's record of its build (`M.trace`) beside them (item 3 of "What is not detected"). The native libraries of the project that the engine's process loaded
  (Lake's plugins and the `dynlibs`, which the engine is given with the project's setup) are inputs too:
  each keeps the stamp it had before its load (`Embedded/Plugins.lean` `loadedLibs`). A file is the
  toolchain's by the folder it is in (the `lib/lean` folder of the engine's sysroot, by whole path components,
  both as the path is spelled and as its real path with its links and `..` components resolved: `inToolchainLib`;
  a path whose real path cannot be found is not the toolchain's), never by the name of its module: a project's own module named under `Lean.`, `Std.`,
  `Lake.` or `LeanSearchClient.` is an input like any other (`listInputs`, `listLookedFor`). The external
  engine does not list its inputs (`untracked`) and counts as confirmed except right after a build IDEiL ran.
- **every input watched**: the answer that confirmed the inputs covered all of them, and the scan of the
  project's settings was complete. An engine that could not list every build product its check imported, or
  whose native library changed after its process loaded it, answers `incomplete why`
  (`InputsState.incomplete`): a header it did not read; a module the search path no longer leads to (a
  defence: in Lean 4.36 `Lean.findOLean` answers from the package folder it found for the import, without a
  look at the file, so this does not occur after an import that loaded); a library rebuilt after the load
  (`libChangedWhy`: a process loads a library one time, so a new check in it would run the old code). One of
  IDEiL's own engines that lists nothing for a check it states finished counts the same (`noListWhy`). A
  scan of the settings that left a folder out or did not read a file's text says so
  (`Project.SettingsScan.gap?`, kept with the engine's record when the engine is created,
  `Guard.settingsGapOf`). Either makes a finished check `uncovered why` (below), never `ready`. What is
  watched has limits, stated in "What is not detected" (items 3, 4, 5, 15 and 18).

## The construction: where a verdict lives and what a tab compares

No tab keeps a verdict. A mark is derived, each time it is drawn, from what an engine says at that moment.

1. **The engine's record** (`Ideil/UI/EngineBridge/Guard.lean`). Every engine the bridge uses is wrapped
   with a record when it is created (`Guard.wrap`, called in `openOp`, the one place an engine is created).
   The record holds, per document the engine has open, one statement (`Said`): the tab it is of
   (`EditorDoc.uid`: a tab closed and opened again is another tab), the engine and re-check items with
   the generation each was said of, **the lines of the text the engine was handed**, the engine's own run
   number, and the version it stated finished. The wrapped engine's `openDoc`, `update`, `restart`,
   `closeDoc` and `shutdown` drop the statements of the documents they touch *before* the engine sees the
   call, so whoever hands an engine a text or ends it, what it said before is gone. Two functions write a
   statement: `Guard.say`, called by the status step of `poll` for the followed document only, which records
   nothing unless the engine is pointed at that document's file as its path leads to it now and nothing was
   handed to the engine since its status was read (a serial number); and `Guard.qualify`, which turns a
   statement into `unconfirmed why`. **A record never says more than the bridge knows**: it holds a statement
   that claims a finished check only while nothing was handed to the engine and it was not shut down since
   (the wrapping), and while the last thing the bridge learned from or about that engine was a confirmation.
   Everything else it learns takes the statement back in the record at that moment, for the engine in front
   and for a kept one alike, so no later reader has to notice: no answer about its inputs within 1.5 s, an
   answer that an import changed, changed settings of its project (`takeInputs`); another run of the engine,
   or a path that leads to another file than the engine holds (the status step of `poll`, which also says
   `stopped` of a followed document whose engine reports an error or a stop); and a status of a kept engine
   that shows another run, an error, a stop, another finished version or that it is busy again (`publish`,
   which writes back what `liveVerdict` found). The record's fields are private to that module.
2. **The board** (`Board`, `Ideil/UI/EngineReport.lean`; `State.board`). One function makes it, `publish`
   (`Ideil/UI/EngineBridge/Poll.lean`): the followed tab's row from this poll's reading of its engine, and for
   every other tab the statement that the record of its file's engine holds. The engine is found through the
   file's identity, which is **read from the disk again on that round** (`docIdentity`: the real path, every
   link resolved), and the statement is held against the engine itself at that moment (`liveVerdict`): the
   tab's lines are the statement's lines (the same object, or equal); the engine is in the run the statement
   was made in, reports no error, and (an engine that holds one document) states that same version finished
   and is not busy; no re-check is pending behind it. What the engine no longer stands behind is
   taken back in its record too, not only in that reading. A tab that names the same file as the
   followed tab never reads that file's record (the engine holds the followed tab's text, or an operation
   still in flight is handing it over). The rows of the other tabs are read again
   whenever any record changed (a version counter that every record moves, `Shared.rev`), when trust may have
   changed, and whatever happened at the first poll one second after the last such reading
   (`hiddenHoldMs`). None of them is written as `ready` (point 4). The reducer replaces its board with the
   published one as a whole (`State.applyEngineUpdate`); a `Board` can only be made by `Board.ofRows`.
3. **The tab** (`State.verdictOf`, `State.tabCheck?`). Its verdict is the board's row for the path the tab
   names its file by, when that row is of this very tab; then the rule of the tick compares the row's
   generations with the tab's own, the saved flag and the diagnostics. One hash of the path per tab drawn; no
   text is read.
4. **Only the followed tab can be positive.** The followed tab is the one document whose engine the bridge
   reads on every poll (`State.followed`): the active tab of the focused editor group, or, when that tab
   uses no engine (a CAD view, a picture, a Markdown file), the Lean file that the other group shows. One
   function decides this for the marks, for the bridge and for the updates that it sends
   (`State.followsBeside`). Every positive mark
   starts from the engine item `ready` (`DocVerdict.finishedAt`), and `ready` exists for that tab alone:
   `publish` writes the row of every other tab with `seen` in its place (`DocVerdict.notFollowed`: "its
   engine finished this text while the tab was last the followed one"), and `State.verdictOf` reads `ready`
   as `seen` for every tab but the followed one, whatever the board holds (the board of the moment between a
   tab switch and the next poll still has the left tab's row). So a hidden tab, and a tab on the screen that
   is not the followed one, show no tick and no dash, on the tab or beside a declaration: where they
   were clean when last followed they show one neutral dim mark, `·` (T16). A tab that is shown starts from
   `seen` and becomes `ready` only by the status step's own reading of its engine, which needs the engine's
   answer about its inputs at the epoch of that visit: no mark of an earlier visit is shown on the way.

So a tick is on screen only on the followed tab, and only while a record of an engine that runs, and that
answered when it was last asked, holds a statement of this tab, of these lines, in that engine's present
run. The followed tab's row is
this poll's reading of its engine, and while that engine states a finished check that is not confirmed, the
row says what the record says: `?` with the reason once what the engine said was taken back. What two reviews found one case at a time follows from the rule and has
no code of its own: a renamed file or folder (another path: no row), a tab closed and opened again (another
tab), a second tab of the same file (the statement is of the first; the second says `?`, "its file is open in
another tab, whose text its engine holds"), an engine closed, stopped by trust, replaced by one of another
kind, or restarted (the record is emptied or gone), a worker the engine replaced by itself (another run), a
text handed over while its tab was hidden (the statement is dropped: `Δ`).

**Who can write.** `lake exe ideil-reach check` (the class `verdict`, `LeanTests/Reach/Allow.lean`) holds
the built programs to this list: `Guard.wrap` is called by `openOp`, `Guard.say` by `poll`, `Guard.qualify`
by `takeInputs`, `poll` and `publish`, `Board.ofRows` by `publish` and by `Scene.Build.said` (the sample board of the Color Theme
tab's preview scenes, a state of their own). A new caller is a gate failure until it is listed with its
reason; the gate's self-test plants three.

**What is bounded in time and not impossible.** Each is a change of the world that nothing tells the editor;
the mark from before can stand for about as long as the bound says. The bounds are the intervals the polls and
questions are scheduled at (`Config`): an answer is taken at the first poll after it came, and a loaded machine
stretches every interval; they are not measured deadlines.

| What changes | Bound |
|---|---|
| the tab's text, by the editor | none: the generation is compared when the mark is drawn |
| which tab is the followed one | none: decided when the mark is drawn (`State.follows`); a tab that is not followed has no positive mark |
| the followed tab's lines without its generation moving (a defect in the editor) | the next poll (the lines are compared) |
| the followed tab's engine ends, stops or begins another run | the next poll |
| a link on the followed tab's path is given another target | the first poll 250 ms after the path was last resolved (`Config.holdMs`), so at most 300 ms in the terminal and 450 ms in the GUI (250 ms plus the longest gap between polls, below), then up to 500 ms more before the GUI draws the changed mark: the tab is opened anew with its project looked up again ("Checking again: its path leads to another file than the one that was checked") |
| the project's settings: the `lean-toolchain`, `lakefile.lean`, `lakefile.toml` or `lake-manifest.json` of the workspace's own folder or of a package it has on local disk (a dependency outside `.lake/packages`, a clone under it), or the `.lake/package-overrides.json` of the workspace, within the scan's bounds (at most 64 folders; the text of a file of at most 1 MiB, while the texts read so far come to at most 8 MiB; a regular file, not a link) | 2 s (`Config.inputsPollMs`): every round compares the settings of every project an engine was created for (`settingsToken` over `Project.settingsScan`: each file's name, a 64-bit hash of its text, its modification time and size, and the workspace root). Outside those bounds there is no tick to bound: a scan that is not complete gives the finished check the neutral dot (`uncovered`) |
| the followed tab's worker stops answering without ending (it is stopped, or hangs) while it states a finished check | its next question about its inputs plus 1.5 s (`Config.inputsAnswerMs`): 3.5 s in all while the shortest of the last four rounds of the part `own` takes at most 20 ms, whatever the packages ("The interval of the question about the inputs"); for a larger part `own` its interval plus 1.5 s, at most 31.5 s: an engine of IDEiL's own that does not answer in that time has what it said taken back in its record. The tab says `?` ("its engine does not answer") and its status item reads `supervised ○ (not answering)`. The engine is asked again when its question returns (after 12 s at most for a stopped worker), and an answer that comes after the 1.5 s is read by nobody |
| an import rebuilt by a build IDEiL ran | at once, every engine |
| an import rebuilt outside IDEiL, of the part `own` (a module of the workspace or of a dependency outside `.lake/packages`) | 2 s and one round for the followed tab (`Config.inputsPollMs`; below), while the shortest of the last four rounds of that part takes at most 20 ms (a few thousand listed files); a round of the part `packages` in flight when it is due delays it by that round (about 0.15 s for all of Mathlib). A larger part `own` has the bound of the packages, `min(30 s, max(2 s, 100 T₁)) + T₁`: a file of Mathlib opened inside the Mathlib project lists all its 45,600 files as its own (measured below) |
| an import rebuilt outside IDEiL, of the part `packages` (under `.lake/packages`: a `lake build` of a package, a cache fetch, `lake update`) | the interval of that part plus one round for the followed tab (below: `min(30 s, max(2 s, 100 T₂)) + T₂`, 15.0 to 18.6 s measured for a file that imports all of Mathlib at a load average of 6 to 12 on 24 cores; a loaded machine stretches T₂ and with it the interval, up to 30 s); at once (one round) when the window comes back to the front, after a save, after a build IDEiL ran, and within 2 s and one round when `lake-manifest.json` or a lakefile changes (the settings comparison asks about every input) |
| an import rebuilt outside IDEiL while the followed tab's check ran and could not load it | the bound of its part, as above: the files the import looked for are then its inputs, each listed as absent, and their appearance is a change (`Embedded.listLookedFor`; `test_import_missing_then_built_supervised`, `…_embedded`: 1.1 to 1.2 s from the file's return to the double tick). The engines of the other tabs are not asked: those tabs show no positive mark, and each is asked when its tab is shown, before anything is said of it |
| the file on disk | 2 s (the loop's look at the disk, "The file behind a tab") |
| trust taken back by **Stop Trusting** | at once (every engine of the folder is stopped) |

**The tabs that are not followed** show no positive mark, so nothing above is a bound on a tick of theirs.
Their rows are read again from their engines when a record changed, when trust may have changed, and at the
first poll one second after the last such reading (`hiddenHoldMs`, four times `Config.holdMs`): that is how
long such a tab can go on saying `·` after its worker ended or began another run (it then says `?`), or
after a link on its path was given another target. A worker of such a tab that stops answering is found
when the tab is shown.

**The interval of the question about the inputs.** The bridge asks the followed tab's engine about
**every** input once in each operation epoch before it reports `ready` (the first question of an
epoch, which makes the engine's list), and then periodically about **two parts** of the list
(`Engine.InputsScope`, `askInputs`), split by the folder of each file: the part `own`, every listed
file that is not under the `.lake/packages` folder of the workspace (the build products of the
workspace's own modules and of its dependencies outside `.lake/packages`, Lake's records of their
builds, their files in Lake's artifact cache; `Embedded.inPackagesOfAny`), and the part
`packages`, the files under it (with their records and cache files). A document that is itself
under that `.lake/packages` folder, in the spelling it was opened by or in its real path (a
package opened through a link), keeps every file under that folder in the part `own`. The native libraries the engine loaded are looked at in every
round. A periodic round of a part starts `inputsIntervalMs` after the start of the last round of
that part (`Config.lean`): the larger of 2 s (`Config.inputsPollMs`) and 100 times T
(`Config.inputsCoreShare`), and at most 30 s (`Config.inputsCeilingMs`). T is the shortest time the
engine in front took to answer one of the last four **periodic rounds of that part alone**
(`Shared.ownCosts`, `Shared.pkgCosts`, `leastCost`, `Config.inputsCostWindow`; wall time), and 0
until four such rounds were measured: one round that a busy moment of the machine made slow
stretches nothing, and a part is stretched once four rounds in a row were slow. No other round is
measured: not the first question of an epoch (the listing: 413 ms supervised and 474 ms
embedded for all of Mathlib, which would give an interval of 41 to 47 s), not a round after a build
or one asked for at once, not an engine that threw or never returned, and not the reading of the
projects' settings. A round that the engine answers after the round stopped waiting for it (1.5 s,
`Config.inputsAnswerMs`: for that round the engine counts as not answering) counts with its whole
time when its answer comes, and no round asks that engine while its question is out. The times
count only for the followed document and the op epoch they were measured for (`PartCosts`,
`PartCosts.of`): a document that becomes the followed one starts at 2 s, whatever the rounds of the
document before it took, and so does a new epoch of the same document (an edit that removes a large
import restarts its engine), so the long interval of the old imports does not outlast the edit. When both parts are due the part `own` goes first and the part `packages` follows in the next
round. So, once four rounds of the followed document were measured and while they take the same
time, each part takes at most 1 % of one core while 100 T is at most 30 s (together at most 2 %, of
the app's idle budget of 3 %, `tests/gui/idle_cpu.sh`). Two cases take more: the first four
periodic rounds of a document that became the followed one come every 2 s (T is 0 until then: a
round of R takes R / 2 s of one core), and a part whose rounds vary takes more by the difference
(the share is that of the shortest of the last four). Past 30 s the ceiling holds the interval at
30 s and the part takes R / 30 s of one core for a round of R: 5 % for a round of 1.5 s, more for a
longer one; a round longer than 30 s is followed by the next one as soon as it returns. Every file of a part is looked
at again within `min(30 s, max(2 s, 100 T)) + T` of any moment, plus a round of the other part in
flight when it is due; the answer is taken at the next poll after it came. T grows with the number N of files of the part
(5 for a `module` file, 2 or 3 for any other, about 3.3 µs a file): the part `own` stays at 2 s up
to about 6,000 files (some 1,200 `module` files of the workspace) and above that its interval is
about 0.33 ms times N, the same rule as the packages, up to 30 s. Measured with the probe
`ideil-engine-test --inputs-cost` on a file that imports all of Mathlib and one module of its
workspace (9,138 modules, N = 45,586 files), at a load average of 6 to 12 on 24 cores:

| question | supervised | embedded |
|---|---|---|
| the listing (first question of an epoch, every input) | 413 ms | 474 ms |
| a round of the part `own` (interval) | 1 ms (2 s) | 0 ms (2 s) |
| a round of the part `packages` (interval) | 146 to 151 ms (14.6 to 15.1 s) | 153 to 186 ms (15.3 to 18.6 s) |
| a round of every input | 149 to 161 ms | 170 to 190 ms |
| a hover alone, and during a round of the packages | 4 ms, 1 ms | 1 ms, 1 ms |

The machine was not idle; under more load T grows, and with it the interval of the packages, up to
30 s (the part `own` stays at 2 s while the shortest of its last four rounds takes at most 20 ms).
A large part `own`, measured: `Mathlib.lean` opened in the Mathlib package of a copy of a Mathlib
project, so that every one of its imports is of the part `own`, and one imported `.olean` touched
(its time changed, no build) at a random moment; the tab's mark changed 0.91 to 13.8 s after the
touch with the supervised engine (six touches, load average 8.6 to 14.8 on 24 cores) and 0.38 to
7.1 s with the embedded one (five touches, load average 4.5 to 8.1), within the bound
`min(30 s, max(2 s, 100 T₁)) + T₁`. The rounds run on tasks of their own,
never on the UI thread, and a request made while one runs is not held up by it (the hover row).

**Why the slow interval of the packages is sound, and what bounds it.** A file under
`.lake/packages` changes by a build (`lake build` of a package, in IDEiL or in a terminal; another
IDEiL window, or another editor's Lean server, that builds the workspace), by `lake update`, by a
cache fetch (`lake exe cache get`), by `lake clean`, by a removal by hand or by `git clean`, or by
a restore from a backup or a file sync. A build IDEiL ran asks every engine about every input when
it ends. `lake update` rewrites `lake-manifest.json`, which the comparison of the settings sees
within 2 s; a changed manifest or lakefile asks the engine in front about every input in the next
round (`takeInputs`, `Local.inputsAllNow`) and opens its document anew. The usual way back from a
terminal brings the window to the front, which asks about every input at once, and so does a save
(`State.wantInputs`). Several such requests before the next round give one round. The focus
trigger has conditions, and without them the interval is what is left:

- the GUI: the window's focus (`State.noteWindowFocus`), which the pixel chrome reports;
  `IDEIL_PX_CHROME=off` turns it off;
- the terminal UI: the terminal's focus report (DECSET 1004, `Event.focus`), which IDEiL asks for
  only with mouse support on (`IDEIL_NO_MOUSE=1` turns it off) and which only a terminal that sends
  focus reports gives (tmux sends them with `focus-events on`).

What is left to the interval is any change of those kinds made while IDEiL stays in front and
nothing is saved, whatever made it: it waits for at most the interval of the packages and a round,
at most 30 s and a round. No hidden run changes the focus, so the GUI's trigger is checked by hand
(`docs/hand-tests/marks.md`). The answer keeps its meaning: `unchanged` says that the part asked is as it
was listed now and that the other part was so when it was last looked at; a change found in either
part stays a change for every later question of that import (`InputsBase.check`). The projects'
settings are compared every 2 s whatever the intervals (`Local.lastSettingsMs`), in a round that
asks no engine when no question is due.

**How often a poll comes, and when a changed mark is on screen.** In the terminal the loop polls the bridge on
every tick, and a tick waits at most 50 ms for input. In the GUI the bridge is polled every 100 ms while
input or frames are recent, and every 200 ms once they are not (`IdeilGui.bgIdleMs`); a frame that only
background work asks for (a mark that changed while nothing was typed or moved) is drawn at most every 500 ms
(`bgFrameMs`). So "the next poll" above is at most 50 ms in the terminal; in the GUI it is at most 200 ms, and
the changed mark is on screen at most 500 ms after that. These GUI figures are derived from the loop's
constants, not measured.

**One silent engine and the others.** Each engine is asked about its inputs on a task of its own, and an
engine that gave no answer is kept by its own key (`Shared.inputsSilent`), in front or not: its silence
holds up no other engine's answer about its inputs, beyond the round that was in flight (1.5 s at most). The
tab shown after a tab whose worker is stopped is asked at once; shown with nothing changed, a tab that was
checked holds its double tick again without a new check of the file (measured in the terminal: 0.23 to 0.26 s
after the press over 24 presses, `test_hidden_tab_shows_no_tick_and_none_before_its_engine_confirms`). The bridge's other requests are one at a
time for the editor (the declaration statuses, the re-check): one that is out with a worker that
stopped is waited for until its own limit (12 s for the statuses; for the re-check its 30 s and the ten
minutes its export may take) before the same request is made for another tab. That delays a dash or a
tick of the tab shown next; it grants none. The re-check has one exception: when another tab asks for one
and the re-check in flight is of an engine that gave no answer about its inputs (its key is silent, or its
record says `noAnswerWhy`), that re-check is given up (`dropSilentCheck`; its answer, if it ever comes, is
taken by nobody, `Shared.checkOwner`) and the new one starts; the tab left owes its re-check and runs it
when shown (`test_recheck_of_a_stopped_worker_does_not_hold_up_another_tab`). A worker stopped while its tab
was hidden is not asked, so its re-check is not found silent: the next re-check waits for its limit. Restart
Engine on that tab, or closing it, ends the wait.

**What is still held by a list and not by the construction**: that a statement is *made* only on the grounds
the next section lists (the status step of `poll` is one function, and its conditions are read there); and
the questions the engine itself answers (`EngineStatus.finished`, `Engine.inputs`).

## The engine's verdict for a document

The bridge reports the engine item as data (`EngineRun`, `Ideil/UI/EngineReport.lean`) with the generation it
handed the engine (`EngineUpdate.gen`). `Ideil/UI/EngineBridge/Poll.lean` (the status step of `poll`):

- `ready` ⇔ the engine **stated finished**, no engine error, not busy (no operation in flight, nothing waiting
  to be sent, the engine not busy), not stopped, the **inputs confirmed** at this epoch with **every input
  watched**, not stalled, not
  showing the diagnostics of a replaced worker (`staleUntilIdle`), and the file has its project's settings
  (below). An engine that is merely silent (a worker whose output ended and whose exit is not reported yet, a
  worker just started) is busy, never ready.
- A poll that finds the engine not busy at another operation epoch than the last such poll counts as the end
  of a busy stretch, so the diagnostics of a text are read in that poll before it is reported finished
  (`Local.idleEpoch?`).
- `stopped` ⇔ an engine error, or the engine says stopped. A dead worker is restarted once automatically;
  the restart is armed again only after a stated finish (`Local.armed`), so a worker that dies every time is
  restarted once and then stays stopped. Its message then reads "engine error: worker exited (exit code 0)
  (stopped again after its one automatic restart; Cmd-R restarts)" ("Ctrl-R" in the terminal;
  `stoppedAgainNote`).
- `uncovered why` ⇔ the conditions of `ready` hold except that **not every input is watched** (the words
  at the top): the engine answered `incomplete`, or listed nothing although it lists its inputs, or the
  scan of the project's settings the engine was created with was not complete. The followed tab shows the
  neutral dot `·` with the reason (T16b), the engine item reads `idle [not confirmed: WHY]` in the warning
  slot, the bar's check item shows no tick (`check: - (not confirmed)`), and the gutter shows neither the
  dash nor the tick (`Chrome.declMark`). `noProject` is read first: a check without the project's settings
  says that. A statement `uncovered` is recorded, published and taken back as `ready` is (`Guard.say`,
  `Guard.qualify`, `liveVerdict`), and a tab that is not followed shows the same dot.
- `noProject why` ⇔ the conditions of `ready` hold except that Lake gave no answer for the file
  (`ProjectInfo.warning?`). It is read before the report in the same poll, so no poll states
  `ready` first. `VOCABULARY.md`, "A qualifier: checked without the project's settings", lists the causes,
  among them a project whose toolchain is not installed (route `missing`).
- `awaitingLake` ⇔ the engine has finished and Lake's own answer for the file is still to come
  (`ProjectInfo.check?`). The tab reads `⟳`, as in the check, whatever the engine found. The gutter shows
  what was found wrong and neither the dash nor the tick, and the confirmation of the visit is taken back
  (`DocVerdict.record`). A tab that was hidden in this state is `unconfirmed` (`awaitingLakeWhy`).
- `unconfirmed why` ⇔ no running engine's statement stands behind the tab now. The followed tab says `busy`
  while its engine's finished check is being confirmed, and `unconfirmed why` once what its engine said was
  taken back in its record and is not confirmed again (`takenBack?` in the status step: its engine gave no
  answer about its inputs, `noAnswerWhy`; or, for the moment before its restart or its opening anew, an import
  was rebuilt or its settings changed). Any other tab, shown in the other editor group or hidden, has it
  when: its engine gave no answer about its inputs (`noAnswerWhy`), answered that an
  import changed, or (after a build) that it cannot say, or that it has no finished check (`unconfirmedWhy`,
  `takeInputs`); its project's settings are not the ones its engine was created for
  (`settingsWhy`); its engine, read when the board is made, is in another run, reports an error, or does not
  state the same finished version (`liveVerdict`: `newRunWhy`, `notStatedWhy`); its re-check had
  not ended when another tab was shown (`pendingWhy`: the answer is not taken then, and the check runs when
  the tab is shown again; the record keeps the engine's own check, `DocVerdict.onlyRecheck`); it was being checked when it was hidden and its engine is no longer busy
  (`hiddenBusyWhy`); the engine of its file holds another tab's text (`otherTabWhy`); or an engine has
  reported on the tab and none is kept for its file under the name it has now (`State.notKeptWhy`: the
  engine followed another tab, was closed, or the file was renamed).
- `seen` ⇔ the tab is not the followed one and the record of its file's engine holds a `ready` statement of
  it that the engine still stands behind (`liveVerdict`). It is what `publish` writes in the place of `ready`
  for every tab but the followed one, and what `State.verdictOf` reads in the place of `ready` for every tab
  but the followed one. It is never positive: `DocVerdict.finishedAt` is false of it, so the rule of the
  tick and the dash both fail.
- `unread` ⇔ an engine is kept for the file and has made no statement of the text it holds: the text was
  handed to it while the tab was hidden (a reload from the disk, Replace in Files). The tab shows `Δ`.
- **A hidden tab says "checking" only while its engine says so.** A statement `busy` is published as `busy`
  only while the engine's own status says busy in that same run. Showing a tab and leaving it again before
  its engine's finished check was confirmed changes nothing in the engine's record (the status step writes
  a statement only when the engine itself stands behind it: it states a finished check the bridge
  confirmed, it stopped, or it is busy), so a tab passed over by quick tab switches says what it said:
  that it was checked when last in front (T16).
- **The view state of a tab that is left is kept once.** `onDocSwitched` keeps the followed document's view
  state beside its engine only when the switch to it was carried out; a second switch that comes before
  the first was carried out leaves what was kept at its last visit (its versions, labels, a restart that is
  marked, a re-check that is owed). A re-check that was asked for or runs when a tab is left stays owed and
  runs when the tab is shown again.
- For the shown tab a changed import restarts its engine at once with the message "Checking again: P.A was
  rebuilt since this file was checked" (`inputsChangedMessage`). The reason stays in the hover of the tab and of the engine item
  only while the engine's run is busy (`State.recheckWhy`, never read by a mark): it is cleared when the engine
  states a finished check, stops, has no engine (restricted mode included), is taken back or waits for Lake. Every restart of the shown tab's engine
  forgets the kernel and re-check verdicts and the declaration statuses of the run before (`forgetCheck`; the
  tab is sent empty statuses), and so does a worker its engine replaced by itself (its memory limit, a loop
  that did not stop), found at the next read of the engine's status by the engine's own run number
  (`Engine.EngineStatus.run`, the workers it has started, against `Local.runSeen`): the new worker imported
  again. A hidden tab's kept view state is forgotten when its tab is shown again (the first read of its
  engine's status then names another run); until then its row says `unconfirmed`, from the first reading of
  its engine after the worker was replaced (one is made at the first poll one second after the last).
- The supervised engine states a finished check only from the worker that runs now: the statement is kept
  with the number of the worker that made it, and one left by a worker since replaced is not reported
  (`Ideil/Engine/Supervised.lean` `handleMsg`, `status`).
- **A run of an engine is numbered by the operation epoch** (`Shared.opEpoch`). It moves at the end of every
  operation on the shown document's engine (an edit sent, a restart, a tab switch) and when the engine is
  found in another run of its own (a replaced worker). Every statement carries it (`DocVerdict.run`), beside
  the engine's own run number (`Said.run`).
- **Every answer of a background task is taken only at the epoch it was asked at**: the re-check's label and
  verdict, the declaration statuses, the semantic tokens, the goals, the engine's answer
  about its inputs and the edits of a rename. So an answer of the worker before a replacement, still on its
  way or waiting to be taken, is dropped; the re-check that was owed stays owed and runs on the new worker.
- A re-check's answer is a verdict only at the epoch and the generation its question started at,
  with no operation in flight (`checkAnswer`, `Local.checkRunGen?`): an answer about the
  text before an Undo is never recorded for the text after it.

## The rule of the tick

A second checker's acceptance is shown for a document exactly when **all** of these hold, decided by one
function, `DocVerdict.recheckAccepted` (`Ideil/UI/EngineReport.lean`; `EditorDoc.recheckAccepted` for a
tab, `Ideil/UI/State/Doc.lean`):

1. the engine item of the tab's verdict (its row of the board, the section before the last) is `ready` for
   the text's **current generation** (a running engine stated it finished this text, its inputs confirmed,
   with the project's settings: the section above);
2. no line of a check in progress is set for the document;
3. the buffer is **saved**;
4. the re-check item of that verdict is `accepted` for **that same generation**; the item is one
   value, and reads `pending` or `running` while a re-check is asked for or runs, so no re-check of this
   text is pending or in flight behind an acceptance.

**The re-check judges a fresh elaboration of the saved text.** An engine handed a changed text elaborates
it incrementally: it takes the results of the commands before the first change from its run before. A
command whose result depends on text after it (one that reads the whole file, as a `run_cmd` that reads the
file map can) then keeps a result that the saved text does not give, and an incremental run's "no errors"
is no statement about the saved text alone. So the acceptance in item 4 is of a **fresh elaboration**: one
of exactly the saved text that takes nothing from an earlier run of a command.

- The bridge hands the engine the saved text: it starts an owed re-check only for a tab without unsaved
  changes, when the engine holds its text and can be asked (no op in flight, no edit waiting, no error), and
  hands that text (`recheckStep`, `startCheck`; `Engine.verify text`). A re-check owed while the tab has
  unsaved changes waits for the save, or for an Undo back to the saved text. A later save supersedes a
  re-check in progress: the new one starts in its place, and the earlier one's answer is never taken.
- The engine elaborates that text afresh beside its own run (`Embedded.sideRun`): Lean's processor of the
  document from the current run's snapshot cut back to its header (`Language.Lean.truncateToHeader`), so
  the import is shared and every command is elaborated again. When its current run is already such an
  elaboration of that text (an open, a restart or a refresh, finished, with nothing handed since), that
  run is judged as it is. A re-check that a later one or a version of another text superseded answers an
  error that says so (`supersededReason`), never an acceptance.
- The engine's own run is not touched: goals, diagnostics, the gutter and the declaration statuses go on
  coming from it while the fresh elaboration runs, and the tab shows `K⟳` until the re-check answers, never
  `✓✓`. Once the fresh elaboration finished, its diagnostics are the engine's diagnostics while it holds
  that text, so an error only it finds is shown; the bridge reads them before it takes the re-check's
  answer. Edit-time marks (errors, warnings, the dash, the gutter's marks of an unsaved text) still come
  from the engine's own run; none of them says that the saved file was checked.
- A file loaded again from the disk (another program changed it; a hard link saved through another tab) is
  elaborated afresh as an open is (`Engine.refresh`), when its tab has no unsaved changes: the active tab at
  once (`Hooks.onDocReloaded`), a hidden one when its kept engine is handed the new text (`sendHidden`) or
  when it is shown again with a text its engine does not hold.

Every display of the acceptance is decided by this rule and by no other computation: the tab's double tick
(T13; `State.tabCheck?` calls its two halves, `EditorDoc.checked` and `DocVerdict.checkAccepts`), the tick
beside a declaration and the words of a press on it, the status bar's `check: … ✓` label, and the hovers
and menus that quote that label (all through `EditorDoc.recheckAccepted`). The tab adds its own conditions (no errors, no warnings, no rejection);
the gutter adds that the declaration statuses are those of the engine run the finished check was
reported in (`UIDeclStatuses.run?` equal to `DocVerdict.run`: the bridge numbers the runs, and a restart,
an edit handed over, a tab switch and a replaced worker each begin another) and of this generation, and
that the declaration has constants (below). `LeanTests/VerdictCurrency.lean` ("one rule") takes one clean,
saved, accepted file whose statuses are of the present run and holds the four displays (the tab's double
tick, the tick beside its first declaration, the words of a press on it, the `✓` of the bar's check item) to
show the acceptance in that state and in none of these twelve: a re-check asked for; a re-check running; the
engine checking again; stopped; not confirmed; restricted; the file renamed; the tab closed and opened again;
checked without the project's settings; an acceptance of another version; unsaved changes; a check in
progress. Outside those
states the four are not the same display: with errors or warnings the tab shows the count and no tick while
the bar's item reads `partial` in place of its `✓`; and between a run's finished check and the arrival of
that run's statuses the tab and the bar show the acceptance and the gutter shows no tick yet.
`LeanTests/VerdictOracle.lean` (`forcedRestart`) forces that order of events (statuses of a run before a
restart still on hand when the engine reports its finished check), and holds every state at rest to "the
shown tab's double tick comes with the tick beside its declaration".

**What is proved of the ticks.** Three theorems in `proofs/` (standard axioms only, checked by
`scripts/proofs-check.sh`; the manual's chapter "Proved properties") hold each tick to the rule
behind it, about the functions the views call:

- the tab's `✓✓` (T13): `IdeilProofs.UI.State.TabCheck.tabCheck?_passed`, about `State.tabCheck?`: a
  tab whose check state is `passed` is the followed tab, the engine item of its verdict is `ready`
  for its current generation, the rule of the tick holds for it (`EditorDoc.recheckAccepted`) and
  its diagnostics count no error and no warning;
- the gutter's `✓✓`: `IdeilProofs.UI.Chrome.declMark_proved`, about `Chrome.declMark`: a declaration
  whose mark is of kind `proved` is of the active document, which is the followed tab, whose engine
  item is `ready` for its current generation, under the rule of the judged part
  (`EditorDoc.judgedAccepted`), with statuses of that run and generation (`EditorDoc.declCurrent`)
  and of the confirmed visit (`DocVerdict.confirmsStatuses`), and the declaration shown is
  `verified`, has constants and holds no item that was not judged;
- `IdeilProofs.UI.Chrome.Separate.recoveryVerified_requires_acceptance` proves the row decision
  for a separate export. It requires con-leche's decline for a local placeholder, a separate
  acceptance covering the export, a complete status table, and an elaborated declaration without
  axioms or omitted parts whose nonempty list of constants lies in the root set. Classification of
  terms, computation of the dependency graph, export, process execution and the connection between
  the checked table and the editor are tested at runtime.
- the bar's `✓` and its `partly judged` label: `IdeilProofs.UI.View.StatusBar.checkForm_asIs_tick`
  and `checkForm_asIs_partlyJudged`, about `checkForm`, which decides the form `checkShown` shows:
  the label shown as it is (`asIs`) with a `✓` has the followed tab, the engine item `ready` for
  its current generation, the rule of the tick, no `noProject` and no error; the label of a file
  judged in part shown as it is has the same with the rule of the judged part. The other forms are
  fixed texts without a `✓` and, for a file with an error, the label with `partial` in the place
  of the `✓` (`String.replace`, read in `checkShown`, not proved).

Each comes with evaluated examples each way: a ready document shows the tick, and an `uncovered`
one and one that is not followed (`seen`) do not. What the theorems do not reach: that the engine
item `ready` is true of the world (that is the construction above and its tests), and the marks
that are not ticks.

Twelve more theorems are about what the rule of the tick rests on, and say less than the rule:

- nine, in `proofs/IdeilProofs/Core/Document.lean`, are about a document's pure functions: a document
  whose `Document.unsaved` is false encodes to the text that was loaded or saved, and the engine is handed
  that text. That the tab's flag of unsaved changes is `Document.unsaved` of its document after every change
  (an edit, Undo, Redo, a save, a restored recovery copy) is held by the tests of `LeanTests/LineEndings.lean`
  ("final newline") and the plants `final-newline-clean` and `final-newline-same-version`;
- three, in `proofs/IdeilProofs/UI/EngineBridge/Kernel.lean`, are about `recheckStep` as a rule over four
  Booleans: the re-check starts exactly for an owed re-check of a saved tab whose engine can be asked, in
  place of one in progress when one runs, and never for a tab with unsaved changes. That `poll` passes the
  tab's and the engine's state as its arguments, and that the engine judges a fresh elaboration of exactly
  the text it is handed, are held by the engine units (`LeanTests/Engine.lean` `freshCheckTests`,
  `supersededCheckTests`, `queuedSwitchTests`, `queuedRestartTests`), the verdict oracle and the terminal
  tests (above).

**The rule of the judged part.** con-leche's export leaves out `unsafe` constants, `partial` definitions
(the helper `X._unsafe_rec` that holds a `partial def`'s body) and adds nothing for an `example`; the file's
other declarations are judged. When the re-check accepted an export and the file holds such items, its answer is
`CheckRun.acceptedExcept decls items` (`Ideil/UI/EngineReport.lean`), not `accepted`. `DocVerdict.judgedAccepted`
(with `judgedAccepts`) is the rule of the tick with either answer in place of `accepted`: it is true of both,
and the rule of the tick (`recheckAccepted`, `checkAccepts`) is false for `acceptedExcept`. The tab's double tick
(T13) and the bar's `✓` follow the rule of the tick, so **no tick of the whole file is shown for a file with an
item that was not judged**. The rule of the judged part decides the tick beside a declaration all of whose
constants were judged, the `∅` beside one that holds an item that was not judged, the tab's `K∅` (T13b) and the
bar's `partly judged` label. What is left out, how it is found and why the tab and the gutter differ are in
`docs/design/second-checker.md`; the words are in `VOCABULARY.md`, item 3.

## Tab marks

Decided by `State.tabCheck?` (`Ideil/UI/State/TabCheck.lean`), first matching row wins; for an engine item
`ready`, `State.checkOf` decides from the diagnostics and what the kernel says (`State.kernelOf`). Terminal mark
(`TabCheck.mark`), GUI codicon (`Ideil/UI/PxTabs.lean` `checkIcon?`), colour (`checkColor?`, `TabCheck.style?`),
hover text (`TabCheck.describe`).

| # | Mark (terminal / GUI) | Colour | Exact condition | Hover |
|---|---|---|---|---|
| T1 | `RO` / lock | dim | the file is read-only (a toolchain or package source, IDEiL's own source) | "Read-only" or "Read-only: IDEiL source" |
| T2 | (count only) / (count only) | error / warning | **the board says nothing of this tab** and no engine has reported on it yet: its diagnostics name errors (`⊗N`) or warnings (`⚠N`); otherwise no mark at all. A tab an engine has reported on (`EditorDoc.heard`) of which the board says nothing shows its problems, else T5 | as T8, T10 |
| T3 | `⊘` / shield | warning | the engine item is `restricted`: the folder is not trusted. Said of the followed tab when it is opened, shown or restarted, and of every other Lean tab that would be checked (a saved file, not read-only) when the board is made after trust may have changed (`publish`: **Stop Trusting**, a tab switch and the start ask for it) | "Restricted mode: not checked until the folder is trusted" |
| T4 | `✗` / circle-slash | error | the engine item is `stopped` | "Not checked: its engine stopped (Lean: Restart Engine)" |
| T5 | `?` / question | dim | the engine item is `unconfirmed why`, or the board says nothing of a tab an engine has reported on. A tab of either editor group; the followed tab shows T6 while its engine's finished check is being confirmed, and T5 once what its engine said was taken back (its engine does not answer) | "Not confirmed: WHY (it is checked again when its tab is shown)"; WHY is one of "P.A was rebuilt since this file was checked", "the project was built since this file was checked", "its engine has not reported a finished check", "its project's toolchain or lakefile changed since this file was checked", "its engine started again since this file was checked", "its engine does not state a finished check", "its engine does not answer", "its second check had not ended when its tab was hidden", "it was being checked when its tab was hidden; the result is read when the tab is shown", "its file is open in another tab, whose text its engine holds", "no engine is kept for it under its present name" |
| T5b | `L?` / question | dim | the engine item is `noProject why` for this generation, no progress line, and the diagnostics name no error (with errors: T8; with another generation or a progress line: T6, T7) | "Not checked with the project's settings: WHY (Lean: Restart Engine asks Lake again)"; WHY is Lake's message ("imports not built: P.A; run build (F7)", "Lake's lookup of this file (lake setup-file) took longer than its N s limit", "… was stopped before it answered: REFUSAL", "lake setup-file failed (N): …"), IDEiL's own warning (a toolchain that is not installed, dependencies not downloaded), or, while Lake's own answer is still to come, "Lake has not answered for this file yet; its engine started with the settings of an earlier answer" |
| T6 | `⟳` / sync | dim | **the followed tab**: the engine item is `busy` (its engine is elaborating, an edit or a switch is on its way, or its finished check is not confirmed yet: its inputs are being asked about, Lake's answer is to come); or `ready` with a progress line still set; or `ready` for another generation. **Any other tab**: its statement is `busy` and its engine, read when the board is made (the first poll one second after the last reading), says it is busy in that same run; never otherwise | "Checking… (line N)" on the followed tab while a line is known, else "Checking…" |
| T7 | `Δ` / diff-modified | dim | on a tab that is **not** the followed one: `seen` for another generation (its text changed while hidden: Replace in Files, a reload), or for other lines than the tab holds; or the engine item `unread` (the changed text was handed to its engine, which has said nothing of it) | "Changed since its last check: not checked yet (it is checked when its tab is shown)" |
| T8 | `⊗N` / the count, name in the error colour | error | `ready` (or `noProject`) for this generation and N > 0 errors | "N errors, M warnings" |
| T9 | `K✗` / error | error | `ready` for this generation, no errors, and the re-check rejected it: con-leche exited 1 with its rejection wording for the file (also one of an earlier generation, said so), or a declaration's verdict is `failed` (con-leche named one of its constants) | "Rejected by the re-check: the verified re-check: REASON" (+ " (of an earlier version; it runs again after a save or an engine restart)") / "… N declarations failed" |
| T10 | `⚠N` / the count | warning | `ready`, no errors, no rejection, N > 0 warnings (a `sorry` is a warning) | "No errors, N warnings" |
| T11 | `K⟳` / clock | dim | `ready`, clean, and a re-check of this text is asked for or runs | "No errors or warnings; the re-check by con-leche is still running" |
| T12 | `K-` / unverified | warning | `ready`, clean, and the re-check gave no verdict: con-leche declined (exit 2), gave no answer (exit 3: its fuel ran out, a usage or parse error), or the run ended without a verdict (an error, among them an exit 0 that did not say it accepted every record written, an exit 1 without the rejection wording; a timeout) | "Lean's elaborator reported no errors or warnings for this text; the second checker gave no verdict: WHY"; WHY is "the verified re-check declined: REASON", "con-leche gave no answer: REASON" or "the verified re-check ended without a verdict: REASON" |
| T13 | `✓✓` / check-all (**the only tick**) | **success** | **the followed tab only** (the active tab of the focused editor group, or the Lean file beside it when that tab uses no engine): the rule of the tick (`ready` for this generation, the buffer **saved**, the re-check's verdict for **this generation** `accepted`, which it is only when the file holds nothing the re-check does not judge), and no errors, no warnings, nothing pending, declined or unanswered (`kernelOf`: `accepted?`); the acceptance is con-leche's by the rule of `Ideil.Kernel.Verify.judge` (exit 0, its line "accepted N declarations" with N at least the declarations written, counted as con-leche counts them, the export read back first) | "No errors or warnings; this saved version was re-checked by con-leche (the verified re-check of the saved file), which accepted it" |
| T13b | `K∅` / eye-closed (**not a tick**) | **dim, never the success colour** | the followed tab only: as T13 up to the re-check, but the re-check's verdict for **this generation** is `acceptedExcept`: con-leche accepted what the export held and the file holds items it does not judge (an `unsafe` declaration, a `partial` definition's body, an `example` wherever Lean's information tree records that it elaborated one: written, under `#guard_msgs in` or a command combinator, from a macro or `macro_rules`, from `elabCommand` in `run_cmd`, an `elab` command or a tactic; a declaration Lean elaborated whose constant it did not keep; a command of which Lean kept no record; not found: an `example` that a command's own code elaborates and then removes the record of, see `docs/design/second-checker.md`, "What the tree cannot show"); the buffer saved, no errors, no warnings, nothing pending, declined or unanswered (`kernelOf`: `acceptedExcept?`; the rule of the judged part, `DocVerdict.judgedAccepted`). One function decides it, `State.partlyJudgedTab` (`TabCheck.partlyJudged`) | "No errors or warnings; con-leche accepted N declaration(s) of this saved version; M item(s) were not judged (the first three, then \"K more\"): not in the export, so only Lean's own kernel can have checked it/them" (`TabCheck.partlyJudgedText`); an item reads `` `unsafe` NAME (line L) ``, `` `partial` NAME (line L) ``, ``an `example` (line L)``, ``NAME, whose constant was not kept (line L)`` (``a declaration whose constant was not kept (line L)`` for an internal name) or ``a command with no record of what it elaborated (line L)`` |
| T14 | `–` / dash (**a dash, not a tick**) | **dim, never the success colour** | the followed tab only: as T13 but without that acceptance: unsaved, re-check off, no checker on this route or a checker that is not the pinned program, not run yet, the text changed since | "Lean's elaborator reported no errors or warnings for this text; not checked by a second checker: WHY"; WHY is "the saved file is not confirmed as the checker input" (it has unsaved changes, its file changed or was not read, or Lean reads the file as another text), "the re-check is switched off", "no second checker on this route (REASON)" (REASON: the toolchain on the external engine, why the checker program was refused, `stageChecker`, or that the file declares no constant for the re-check to check), "not re-checked yet (the re-check runs after a save, open or engine restart, with the saved tab shown)" (`CheckRun.recheckWhen`), "the text changed since the re-check (it runs again after a save or an engine restart)". No word of it says kernel, accepted, verified or proved |
| T16b | `·` / circle-small-filled (**a dot: not a tick, not a dash**) | **dim, never the success colour** | the engine item is `uncovered why` for this generation (its engine finished this text, and IDEiL cannot watch every input of that check: an import its engine could not list or find, or settings of the project its scan did not read in full), no progress line, and the diagnostics name no error, no warning and no kernel rejection (with those: T8, T9, T10). On any tab, the followed one included; whatever a second checker said | "No errors or warnings; not confirmed as current: WHY. IDEiL cannot watch every input of this check" (`TabCheck.uncoveredText`); WHY is one of "its engine did not read the file's header", "its engine listed no imports", "L changed after its engine loaded it" (L a native library of the project), "no build product of M on the search path" (a defence, above), "two build folders hold a compiled file of M, and Lake was not asked which one is its own", "the compiled file of M is an old one: no folder of the project holds its source", "F is over 1 MiB, not read", "settings files over 8 MiB in all, not read", "F is a symbolic link, not read", "F is a directory, not read", "F is not a regular file, not read", "F: E, not read" (E the error of the open, as "permission denied (error code: 13)"), "F went away during the scan, not read", "more than 64 package folders" (F is the file's path under the workspace's folder) |
| T16 | `·` / circle-small-filled (**a dot: not a tick, not a dash**) | **dim, never the success colour** | **a tab that is not the followed one** (hidden, or shown in the other editor group): the engine item is `seen` for this generation (its engine finished this text, against inputs it confirmed, while the tab was last the followed one, and still holds that statement: the same lines, the same run, no error, the same finished version), no progress line, and the diagnostics name no error, no warning and no kernel rejection (with those: T8, T9, T10, which err on the safe side). Whatever the tab showed when it was last followed (`✓✓`, `–`, `K⟳`, `K-`) is this one mark: nothing confirms it now | "No errors or warnings when this tab was last in front. A tab that is not in front is not confirmed: it is checked again when it is shown" |

The hover also lists the engine and check items and the engine's workers with their memory
(`manual/Manual/Guide/Window.lean`, the status bar section). A press on the tab's mark shows the same
sentence as a notification.

Tests: `LeanTests/TabCheckStates.lean` (each state and its words; the table of every combination of the
engine and check items against an independent statement of the rules, `acceptedExcept` and `uncovered` among them (1452 combinations); the four words "kernel",
"accepted", "verified", "proved" absent from the dash's text; the only mark with a tick is the accepted
state's), `LeanTests/VerdictCurrency.lean` (reports of another generation, another document, the bridge's
restore on a tab switch), `LeanTests/VerdictOracle.lean` (the property below, against ground truth, for the tabs of the focused editor group only: that the tab shown in the other group shows no positive mark is held by a stub check in `LeanTests/TabCheckStates.lean`),
`LeanTests/StatusBarHidden.lean`, `LeanTests/CheckedWords.lean` (section 6: the words of each kind, the tab's `partlyJudged` state, the bar's label), `tests/pty/test_project_settings.py` (`L?`),
`tests/engine/run.sh` lane `lookup`, and `tests/pty/test_verdict_currency.py`, the end-to-end cases in the
terminal UI with the real supervised engine and checker:

| Property | Test (`tests/pty/test_verdict_currency.py`; the last five rows: `tests/pty/test_verdict_ground.py`) |
|---|---|
| a changed import rebuilt outside the editor takes the double tick away, then the errors show | `test_changed_import` |
| a lakefile over the 1 MiB IDEiL reads of a settings file: the bar says why the check is not confirmed, the tab shows the neutral dot, and no tick comes after the lakefile is rewritten with its size and time kept | `test_settings_not_read_in_full_give_no_double_tick` |
| a worker that dies never reads as checked, and is restarted once | `test_dead_worker_never_reads_as_checked` |
| the same while a process that the document's code started with the default streams still runs | `test_dead_worker_with_a_process_on_its_default_streams` |
| a worker that stops again says so, and is not restarted until Restart Engine | `test_worker_that_stops_again_says_so` |
| an unsaved forgery shows the dash, saved it shows `K✗` and no line keeps a tick | `test_unsaved_forgery_gets_the_weaker_mark` |
| with the re-check off a forgery never gets more than the dash | `test_checker_off_never_gets_the_stronger_mark` |
| a theorem resting on a constant an import forged is rejected by the re-check: `K✗`, no tick anywhere | `test_forged_import_is_rejected_by_the_recheck` |
| `✓✓` after the re-check accepted the save, on the tab and beside the theorem; the dash after an edit | `test_marks_follow_what_was_checked` |
| a file changed on disk: `Δ` while hidden, checked when shown, unsaved edits kept | `test_file_changed_on_disk_while_hidden`, `test_file_changed_on_disk_while_shown` |
| a file deleted or replaced while hidden; a `git checkout` of several open files | `test_file_deleted_or_replaced_while_hidden`, `test_git_checkout_changes_many_open_files` |
| a re-check's answer held back across an Undo never marks the other text | `test_recheck_answer_before_an_undo`, `test_recheck_answer_with_an_undo`, `test_recheck_answer_after_an_undo` |
| a hidden tab whose file, or whose folder, is renamed in the Explorer says `?` at once, keeps no tick when its import is rebuilt, and is checked afresh when shown | `test_renamed_file_of_a_hidden_tab`, `test_renamed_folder_of_a_hidden_tab` |
| after Stop Trusting every tab of the folder, the hidden one too, shows `⊘` and no worker runs | `test_stop_trusting_marks_every_tab_of_the_folder` |
| a worker the engine replaced by itself (a runaway Scratchpad evaluation over its memory limit): no tick on the tab or beside the theorem until the new worker's check and re-check | `test_worker_replaced_by_the_engine` |
| a file with an `unsafe` declaration: no tick beside it, `K∅` on the tab, the other declarations keep their ticks | `test_unsafe_declaration_gets_no_tick` |
| a lone `example : 1 = 1 := rfl` adds no constant for the re-check, so the tab and gutter show `–` | `test_example_alone_has_no_constant_to_judge` |
| a file of an `example` and judged declarations: the tab takes no double tick, the judged declarations keep theirs | `test_example_takes_the_tick_from_the_tab` |
| a `partial` definition gets no tick, the tab `K∅` | `test_partial_definition_gets_no_tick` |
| a file of judged declarations only (a structurally recursive definition among them, whose compiler copy is left out but is no item) keeps the double tick and the ticks | `test_file_with_only_judged_declarations_keeps_its_tick` |
| a project's own module named under `Lean.` (supervised engine) or `LeanSearchClient.` (embedded engine), rebuilt outside the editor so that Lake rejects the proof that imports it: the double tick goes and the error shows | `test_project_module_under_a_toolchain_root_rebuilt_supervised`, `…_embedded` |

**The property the tests aim at** (`LeanTests/VerdictOracle.lean` module docstring): the dash and the double
tick on a tab, and the double tick in the gutter of the shown tab, each imply that a running engine finished
exactly the text the tab holds, against the inputs that are current and with the settings its project gives
the file, and found it clean; the double tick, on the tab or beside a declaration, implies also that the
independent check accepted exactly that text and those inputs, that the buffer is saved, and (once the loop
had its two seconds to look) that Lean reads exactly that text from the file on disk (the file as Lean reads
it, `String.crlfToLf`, is the text the engine was handed as Lean reads it: "What Lean reads from the file",
below); and every positive mark implies
that the bridge keeps an engine for the tab's file as it is named now, which was handed exactly the tab's
text, **that the tab is the shown one** (a positive mark on any other tab is a failure, on every step),
and that its engine is answering: at rest no tab whose stand-in gives no answer has a positive mark or a
dash beside a declaration, and none comes back on it on any later step while the stand-in stays silent. The oracle runs the real application loop and the real bridge, with
**stand-in engines** that keep the ground truth, over random operations (typing, Undo, Redo, Save, tab
switches, files changed or deleted on disk with nothing telling the editor, Replace in Files, recovery, Restart
Engine, a worker that dies silently, an import that changes, a build that ends, Lake's answer arriving late or
not at all, the Explorer's rename of a shown or hidden tab's file and of the folder that holds the files,
Stop Trusting followed by Trust, an engine that replaces its worker by itself between two reads of its status,
one that does so while a re-check's answer of the worker before waits to be taken, a worker that stops
answering (its status frozen, its questions unanswered) and goes on later, answers about the inputs held
back past the bridge's wait and delivered late with what was true when they were asked, and the lakefile of
a package the project requires by path rewritten). Directed cases (`noAnswer`) hold the silent, the late and
the restart-crossing answer one at a time. `python3 -I scripts/verdict-plants.py run <scratch>` puts each
of 48 planted faults into a scratch copy and requires a check to fail on each (a stub check, or for a plant in
the engine a check of the engine's own suite: `toolchain-names` and `toolchain-names-looked-for`, which take
a module for the toolchain's by its name in the list of a loaded header and of a failed one,
`inputs-gap-dropped`, which reads an incomplete list as a full one, and `olean-only`, which watches only the
`.olean` of an import, and `cache-record-dropped`, which lists a module of Lake's artifact cache
without the record of its build, fail the `lookup` lane). The directed case `uncovered` holds an engine that cannot
list every input of its check, and one that lists nothing for a check it states finished: the shown tab
leaves the double tick and shows no positive mark until the engine lists every input again (plants
`uncovered-ready` and `lists-nothing-ready`; plant `settings-gap` fails the settings checks of
`LeanTests/ProjectSettings.lean`). After every operation the oracle steps the loop until the bridge itself reports that it is at
rest (`EngineBridge.quiescent`: nothing pending, nothing in flight, no answer waiting) and every engine was
asked about its inputs again (`Shared.inputsRounds`), then holds every mark to the property in full. No
count of polls and no clock decides what a mark must be or when the product is at rest; one bound exists, a
cap of 20,000 loop steps per wait (`stepCap`), and a wait that reaches it is reported as a failure of its own
("the bridge never came to rest", with what the bridge still owed), never as a pass. The seeds and the
length of the random runs can be set from the environment (`IDEIL_ORACLE_SEEDS`, `IDEIL_ORACLE_STEPS`), so
runs that vary them, beside other load or not, use this same file.
A planted run with the loop's look at the disk switched off must be caught (`planted`); three orders
of events that random runs meet only under load are forced (`forced`, `forcedFast`, and `forcedRestart`: an
engine that starts again on changed imports and reports its finished check before its declaration
statuses arrive); the cases of an engine that goes away or begins another run are made on purpose too
(`renamed`, `trust`, `replaced`), and so are the cases of what a tick rests on besides the text and the
imports (`ground`: one file open under two names, a link given another target, the project's
`lean-toolchain` or lakefile rewritten, quick tab switches, a tab passed over with its re-check owed) and a
tab's lines replaced without its generation moving (`silentText`). A stand-in's text may carry the letter `J`: its one declaration is then `unsafe`, and the stand-in checker accepts the export. The oracle's property fails any tick beside, or on the tab of, a file whose declaration is not judged, and the directed case `unjudged` holds the whole set: the tab `partlyJudged`, the gutter `unjudged`, the words of a press, the bar's label without a tick. The plants `unjudged-gutter` (the gutter ticks an unjudged declaration), `unjudged-tab` (the tab takes the double tick for a file with items) and `unjudged-dropped` (the bridge drops the items of an acceptance) each fail a stub check. The oracle's engines are created by the
bridge itself, through the one seam it has for it (`Config.spawn?`), for the file the bridge names, and the
oracle finds a tab's engine by its own reading of the disk (the file's real path), not through anything the
bridge keeps. That only the bridge's own steps write an engine's record or make the board is checked on the
built programs (`ideil-reach`, the class `verdict`). The oracle does not exercise
the real engines' production of "finished"; the end-to-end tests above do, for the supervised engine.

## Gutter marks (one per declaration)

`Ideil/UI/Chrome.lean` `declGlyph` and `declMark`; drawn by `Ideil/UI/PxGutter.lean`; the message on a press
by `Ideil/UI/RunMouse.lean` `declStatusText`. The declaration's state comes from the engine
(`Ideil/Engine/Embedded/Status.lean` `classify`), its re-check verdict from the bridge's merge of the re-check
**of the current operation epoch only** (`Ideil/UI/EngineBridge/Kernel.lean` `kernelFacts`,
`mergeKernel`; `Ideil/UI/DeclStatus.lean` `kernelStateOf`). The verdict carries the complete declaration
table from the fresh elaboration that supplied the export. These ranges, statuses and constants replace
the incremental ones together. An incremental answer for the same text cannot substitute another
declaration with the same name. Absent or incomplete statuses cannot give an acceptance.

A theorem such as `SketchSamples.triangle_accepted` in `sketch/SketchSamples/InKernel.lean`
uses this same gutter mark. The followed tab shows its ordinary verdict for the file.
The equation says that the exact checker accepts the given values with the specified
boundary exceptions. It makes no claim about real coordinates. A theorem such as
`SketchSamples.triangle_satisfies` or `SketchSamples.triangle_unique` in
`sketch-proofs/SketchProofs/Samples.lean` does: that the drawing satisfies the sketch over the real
numbers, and that no other drawing does. It has the same mark, for its own statement
(`VOCABULARY.md`, "Sketch values"). A numeric preview has no proof mark. See `docs/design/sketcher.md`.

**The tab and the gutter agree about an acceptance, in this sense:** a tick beside a declaration is shown
only while the document's rule of the judged part holds (the rule of the tick, or the acceptance of what the
export held when the file holds items it does not judge), so never without the tab's double tick or its `K∅`
being due on a clean file; and at rest the shown tab's double tick comes with the tick beside its declaration (the oracle
holds this at every settled state, for the stand-in's one declaration). A file with an item that was not judged
has no double tick on its tab by design, while its judged declarations keep their ticks (the alternatives are in
`docs/design/second-checker.md`). In between (the statuses of a new
run not yet arrived) the gutter shows less than the tab, never more. An acceptance is decided for both by the rule of the tick: the bridge's
merge below supplies a rejection and a run in flight, and its `verified`
alone draws no tick (`EditorDoc.declKernel`). The operation epoch counts the operations on the shown document and its
engine: an edit sent, a restart, a tab switch (`runOp` in `Ideil/UI/EngineBridge/Ops.lean`). Handing the kept
engine of a hidden tab its text of a new generation (`sendHidden`, after Replace in Files or a reload from disk, also of the very text it held) is no
operation on the shown document and leaves the epoch, so the shown tab's double tick and the ticks beside its
declarations stay together; the hidden tab's own kept verdicts are dropped with its old text and its tab says
"Changed since its last check". The oracle holds every settled state to this agreement and has the case on
purpose (`LeanTests/VerdictOracle.lean`, `hiddenOp`; picture `editor-04-hidden-replaced-hover.png`).

| Mark | Colour | Condition (first match) | Message ("KIND NAME: …") |
|---|---|---|---|
| `✗` / error | error | an error inside the declaration, or a kernel rejected one of its constants | "error" / ", kernel check failed" |
| `?` / question | warning | it uses `sorry` (the warning, or `sorryAx` among its axioms) | "contains sorry" |
| `!` / warning | warning | a warning inside it | "warning" |
| `⟳` / sync | dim | not elaborated yet | "elaborating" |
| (none) | | the re-check rejected the file without naming one of this declaration's constants: no positive mark on any declaration of that file | "…, not accepted: the re-check rejected this file" |
| `✓✓` / check-all, or check where the column is narrow | success | the rule of the judged part holds of the document (`DocVerdict.judgedAccepted`: the rule of the tick, or an acceptance of a file with items that were not judged), the statuses are those of the run the finished check was reported in and of this generation (`EditorDoc.declCurrent`), the declaration has constants and **every constant it introduced was judged and accepted** (`EditorDoc.declKernel`: none of them is an item that was left out): a theorem with Lean's silent "goals accomplished" message, or a definition without any message | "no errors reported by Lean's elaborator, accepted by a second checker" / "no errors reported, accepted by a second checker" |
| `∅` / eye-closed (`UIKernelState.notJudged`, `MarkKind.unjudged`) | **dim** | the rule of the judged part holds of the document and the statuses are current, and the declaration holds an item con-leche does not judge (`UIDeclStatus.unjudged`: an `unsafe` constant, a `partial` definition's body, an `example`, a constant it named that was not kept, a command not seen), so no tick; also at a command that is no declaration, for an item Lean elaborated there that no declaration of it owns (an `example` under `#guard_msgs in` or from a macro, a macro's `unsafe` declaration, a command not seen: an entry of kind `other`) | "KIND NAME: no errors reported; not judged by con-leche: an `unsafe` declaration is not in the export, so only Lean's own kernel can have checked it" (or "a `partial` definition's body is not in the export", "an `example` is not in the export", "a declaration whose constant was not kept is not in the export", "Lean kept no record of what this command elaborated"; several are joined with "; "); an entry of kind `other` is named "NAME: …" (or "declaration: …") |
| `–` / dash | **dim** | "goals accomplished", no second checker's acceptance | "no errors reported by Lean's elaborator; not checked by a second checker" |
| (none) | | no message and no second checker | |

Further rules (`declShown`, `declMark`): **the tick is shown only under the document's rule
and from statuses of the engine's present run**: not while the engine checks again after a restart (an
import built again restarts it), not after it reported its finished check and before the statuses of that
run arrived, not while it is stopped or no longer confirmed, not while a re-check is asked for or runs,
not with unsaved changes, and not for a document of which no engine item was reported at all (statuses
alone are no statement that an engine finished this text; the dash, errors, `sorry` and warnings of such
a document are shown). The words of a press on a mark come from the same decision
(`RunMouse.declStatusText` of `declShown`). For a file whose engine item is
`noProject` neither the tick
nor the dash is shown (errors, `sorry` and warnings stay). **The dash and the "elaborating" mark are
the word of an engine that runs and answers**: neither is shown while the document's engine item says
stopped, no longer confirmed, restricted or none (what was found wrong stays shown). The item is the tab's
own, from the same row of the board: a followed tab whose engine gave no answer about its inputs says "no
longer confirmed", and its gutter shows no dash from then on. (A worker that stops answering after it was
handed an edit still reads as busy: item 17 of "What is not detected".) A declaration whose lines no longer match
the lines the statuses were computed for has no mark (`declAt`); a declaration reaching below the first edited
line has no mark until the next statuses (`EditorDoc.declFresh`), and while no count of the lines the
statuses still describe is kept (after a reload from disk, a rename, a change of the language mode) no
declaration has a mark. When the engine starts another run (a restart, a replaced worker) the tab's
statuses are emptied at once, so no mark of the run before stays until the new run's arrive. The same is done
when a tab is shown: the statuses it kept from its last visit are emptied by the poll that starts the switch,
and an engine that is not busy is asked for them again only once its inputs are confirmed at this epoch
(`poll`, `confirmedNow`). **The gutter's positive marks belong to the visit that confirmed.** The tab's
verdict carries the run in which its engine first stated a finished check that the bridge confirmed since
the tab was shown (`DocVerdict.confirmed`: set by the first `ready`, kept while the engine is `busy`,
cleared by every other engine item, by a switch, a restart, a new run, Stop Trusting and a path that leads
elsewhere, and never set for a tab that is not followed, `notFollowed`); `declMark` draws a tick or
a dash only from statuses asked for in that run or a later one (`DocVerdict.confirmsStatuses`), decided when
the mark is drawn. So between the press and the engine's confirmation no dash or tick of the last
visit stands beside a declaration, whatever holds the switch up (Lake's lookup that is slow or hangs after a
change of the project's settings, an op of another tab in flight); after Stop Trusting none stands while
the tab reads `⟳` before `⊘`; and over a worker whose word was taken back none comes back while an op of
another tab makes the tab read `⟳`. Errors, `sorry`, warnings and the mark of a declaration being elaborated
are shown as found. While an edited file is checked again the dash above the edit stays (item 17 of "What
is not detected"): the visit was confirmed and the statuses are of it. Tests:
`tests/pty/test_gutter_confirmation.py` (the tab row and the gutter read every 4 ms: a lookup held after a
settings change, five seconds or until released; a stopped worker and an import rebuilt; Stop Trusting),
`LeanTests/VerdictOracle.lean` (`heldVisit`: a tab shown while an op is held), `LeanTests/VerdictCurrency.lean`
(a busy engine's dash only after it confirmed the visit); plants `visit` and `visit-kept`. On the external engine there are no gutter
marks (the manual's engine table, `manual/Manual/Guide/Lean.lean` "Engines and Toolchains").

A declaration under `open … in` has no mark at all (`declsOfStx` lists no declaration there), whatever
its constants; the items it adds still count for the tab and the bar.

**Shapes in the GUI gutter.** A tick, single (`check`) where the line-number column is narrow and double
(`check-all`) where it has room (`PxGutter.lean`), always means "accepted by a second checker" and is always in
the success colour; the state without a second checker is the codicon `dash`; a declaration con-leche did not judge is the dim `eye-closed`. The two states differ by shape at
every width. Tests: `LeanTests/CheckedWords.lean` (the messages), `tests/engine/run.sh` (the statuses on
fixtures under both engines; `tests/engine/fixtures/unjudged.lean` with `unjudged.status.expected`: the `--decl-status` lines end ` unjudged=unsafe|partial|example`), `tests/kernel/run.sh` (the fixtures of `tests/fixtures/unjudged/`: `Unsafe`, `Example`, `Partial`, `Mixed` with namespaces, sections, a mutual `partial`, an `unsafe instance`, `@[implemented_by]`, `open … in` and `set_option … in`, and `Recursion`, which has no item), `test_unsaved_forgery_gets_the_weaker_mark` (no tick kept after a rejection).

## Status bar items (when the bar is shown)

| Item | Texts | Condition | Code |
|---|---|---|---|
| Engine | `supervised idle`, `embedded idle`, `external idle` (+ ` [TOOLCHAIN · Lean server]`, ` [TOOLCHAIN · lean-beam]` or ` [TOOLCHAIN not installed]` on the external engine, `Limits.routeTag`) | `ready` as above; **a word, not a tick**: it says what the engine does, not that the file has no problems | `Poll.lean` `idleMark`, the label line |
| | `⟳`, `⟳ L42` | busy, with the 1-based progress line | `progressTagOf` |
| | `✗`, ` stopped`, ` stale` | an engine error or stopped; ` stale` while a replaced worker's old diagnostics are shown | |
| | `○ (…)` | the engine is still being created or its worker never answered (the reason in brackets) | `supervisedStalled`, `lookupWaitNote`, `Supervised.noAnswerNote` |
| | `idle [no project settings]`, the item in the warning slot | the engine item is `noProject` with a warning | `Poll.lean` `noProjectTag`; `StatusBar.lean` `statusItemSlot?` |
| | `⟳ [awaiting Lake]` | the engine finished and Lake's own answer for the file is still to come: the engine item is `awaitingLake`, and the tab reads `⟳` | `Poll.lean` `awaitingLakeTag` |
| | `idle [not confirmed: WHY]`, the item in the warning slot | the engine item is `uncovered why`: not every input of the finished check is watched (the reasons of T16b) | `Poll.lean` `uncoveredTag`; `StatusBar.lean` `statusItemSlot?` |
| | `idle [leancad computing]` | the file is checked, and leancad still computes a solid in the process of the engine: one whose `#cad` command did not wait for it to the end, or whose command is gone. It says nothing about the file | `Poll.lean` `computingTag` |
| Check | `check: -`, `check: off`, `check: pending`, `check: running` (with what it waits for: `: writing the declarations for con-leche`, `: con-leche checks N MB`), `check: too large: …`, `check: con-leche ✓ N (T ms)`, `check: partly judged: con-leche accepted N, M not judged (T ms)`, `check: skipped: the file uses sorry`, `check: skipped: error recovery`, `check: partial · 1 declaration accepted · file declined (error recovery and sorry)`, `check: declined: …`, `check: rejected: …`, `check: no answer: …`, `check: error: …`, `check: timeout`, `check: n/a (…)` | the re-check's last answer for this document, of the current epoch | `Ideil/Kernel/Verify.lean` `Verdict.label`, `Ideil/UI/EngineBridge/Kernel.lean` `checkedResult` |
| | `check: partly judged: con-leche accepted N, M not judged (T ms)` | con-leche accepted an export and the file holds M items it does not judge; **no tick**; shown under the rule of the judged part (`checkShown` reads `State.checkRun`, `acceptedExcept`), and replaced by the same `- (unsaved)`, `- (text changed)` and `- (not confirmed)` forms when that rule does not hold | `Verdict.label`; `StatusBar.lean` `checkShown` |
| | `check: - (no project settings)` | shown instead of a label with a `✓` while the engine item is `noProject` | `StatusBar.lean` `checkForm`, `checkNoProject`, `checkShown` |
| | `check: - (unsaved)`; `check: - (text changed)`; `check: - (not confirmed)`; `✓` replaced by `partial` | shown instead of a `✓` label while the buffer has unsaved changes; while the re-check's acceptance is of another generation (an Undo back to the saved text); while no finished check of this text is on record (the engine checks again, stopped); while the file has errors | `StatusBar.lean` `checkShown`, `checkTextChanged`, `checkNotConfirmed` |

The bar's check item keeps a `✓` only under the rule of the tick, as the tab's double tick does
(`QUESTIONS.md` Q5); its `partly judged` label is shown under the rule of the judged part.

## Other displays

| Display | Text | Condition | Code / test |
|---|---|---|---|
| Infoview | "Goals accomplished ✓" | Lean's own phrase: no goals at the caret, as the elaborator sees it at that point; the title says `(updating…)` until fresh goals; "Waiting for Lean…" before the check reached the caret | the manual, `manual/Manual/Guide/Lean.lean`; `LeanTests/VerdictCurrency.lean` |
| Problems tab, empty | "No problems in the open files or the last build" / "No problems found in the open files or the last build; N open Lean files are not checked" | the second form whenever some open Lean file has no finished check of its current text (`State.uncheckedOpen`) | `TabCheck.lean` `problemsEmptyText`; `LeanTests/VerdictCurrency.lean` |
| Sorry Tracker, empty | "Scanning the project for sorry…" until a scan answered; then "No sorry in the project's .lean files (Refresh or F5 scans again)" | a **text search** of the project's files, refreshed on save and F5; not an axiom check | `Ideil/UI/RunSorries.lean` `scanningMsg`, `Ideil/UI/Sorries.lean`; `LeanTests/SorryTracker.lean` |
| Comparator audit | "✓ Printed statements match: N declarations, 0 sorry, axioms of T: …" / "✗ Solution differs: …"; rows "missing in Solution", "type differs: …", "uses sorry", "extra axioms: …", "helper", "axiom (not in Challenge)" | names equal, **printed** types equal, no `sorry`, no axiom outside the standard three, Challenge without errors, answers of both files' current text, each over an import that Lake named again after the audit was asked for (else "✗ Audit incomplete: FILE: WHY", the reason of the `L?` or `?` of the tab, a stopped engine, or a file that Lean reads as another text). The rows go away with an edit of one of the two files, when a tab of the pair is closed, when it is checked over other compiled files, and when its engine says that a build came after its check. The `✓` is there only while, for each of the two files, an engine that lists the files of its import has finished the present text, over the files of the audit's import and with the settings that the project had then. The audit does not rest on the re-check, so a tab that was left before its re-check ended does not take the `✓` away. In every other state (an engine that is busy, stopped or off, the external engine, no engine kept for the file, no answer of Lake or of the engine yet, a folder in restricted mode) each row has `·` in place of `✓`, and the verdict reads "· Matched when the audit ran, not confirmed now (WHY): N declarations, …". With the embedded engine it always reads so, because only the tab in front has an engine; after a build its rows go away when the file whose imports were built is shown | `Ideil/UI/Diff.lean` `compare`; `Ideil/UI/State/Groups.lean` `auditUnheld?`, `auditSettled`; `LeanTests/ComparatorSearchRegressions.lean`; `manual/Manual/Guide/Lean.lean` "The Comparator Audit"; `LeanTests/CheckedWords.lean` |
| Scratchpad | `✓` before a result that is not an error or a warning, `✗` before an error | the sign says only that Lean ran the command over the import that the engine has. The words after it are Lean's, also those of `#print axioms`. It is no mark of the file, and it is there also when the tab reads `L?`. A result is a record of that one run: an import that is built again later does not take it back | `Ideil/UI/Scratch.lean` `mark` |
| Help ▸ Verify This Build | "This build matches its build manifests."; per group "matches", "matches in what was checked; not checked here: Signature" | hashes of this copy of IDEiL's own files against its manifests; nothing about a Lean project | `Ideil/UI/VerifyBuild.lean`; `LeanTests/BuildVerify.lean` |
| Image tab (a PILean picture) | the source line, "matches its manifest · fingerprint … · Generated by "NAME" — "FILE":LINE" (or "stale", "source differs from its manifest", "not in manifest", "invalid manifest", "no manifest", "manifest not read: the file is outside the folder" in the first place; " · p: figure page" after the fingerprint when the workspace's built blueprint site has the figure's page), and above it, on its own rows, the standing the file records: "Recorded in the file; not checked by IDEiL.", then PILean's lead "Claimed by the build:" and PILean's labels (linked, linked with floating parts, partial, conditional, an illustration, and "Theorem linked by the author, unchecked under the present rules" for a record of an older format, never linked), then the theorems. Each text of the file is a quoted field in printable ASCII; the fixed words of the standing are never cut, and a pane too small for them shows "Unchecked claim in the file" in front of the source line and no other word of the standing | a `manifest.json` beside the file (for a file in the open folder, inside that folder by real path; for one outside any open folder, in its real folder or up to eight above), parsed whole, lists its path with the SHA-256 of the bytes the tab read and shows (one read for header, record, hash and picture) and with the source record those bytes carry; a file changed on disk loses the words until it is read again; the manifest ships with the image, so this is self-attested; the standing is the file's own claim (IDEiL checks no theorem), the manifest must record the same one (else "source differs from its manifest"), an older record's `linked`, `conditional`, `proved` and `partial` read as the weaker label, and an unknown standing or record format, a standing that is not well formed, or a declaration, theorem or library without the shape of a name makes the record no record at all (`LeanTests/ImageStanding.lean` holds the reader to PILean's own on generated records and manifests: the same standing, or IDEiL refuses a text without that shape; `LeanTests/ImageRows.lean` holds the rows: what is outside the quoted fields does not depend on the file's texts); the key `p` opens `Figures/<slug>/index.html` of the built site through Blueprint: Open | `Ideil/UI/ImageSource.lean` `ManifestVerdict.text`, `Standing`; `Ideil/UI/RunImageSource.lean`; `docs/SECURITY.md` S-28; `LeanTests/ImageSource.lean` |
| Blueprint freshness | no badge (fresh), a count or `!` (stale), "freshness unknown" with a `?` badge and the banner "Whether this page is up to date is not known: no check of its sources has answered" | the inputs' fingerprint on disk; unknown before any check answered or after a failed one; the check asks workspace trust | `Ideil/UI/RunBlueprintFresh.lean` `unknownLabel`, `unknownBanner`; `LeanTests/HiddenBarSignals.lean` |
| Trust prompt | "Trust this folder?", "This folder can run code when IDEiL checks it:", the subjects (Lake project, Git repository, Lean file), "Trust it only if you trust the authors.", "After Trust, IDEiL runs its lakefile and Lean files; / Lake may run its update hooks and fetch dependencies; / your commits and stashes run its git hooks.", "Trusting a folder also trusts every folder inside it.", "Restricted mode: you can read, search and edit; / Lean, Lake, Git and the blueprint site stay off." | a permission, not a check | `Ideil/UI/TrustPrompt.lean` `body`, `afterTrust`; `LeanTests/TrustPrompt.lean` |
| Restricted folder's banner | "Restricted mode: Lean, Lake, Git and the blueprint site are off for NAME" | the folder is not trusted | `Ideil/UI/TrustPrompt.lean` (the banner's `text`); `LeanTests/TrustPrompt.lean` |
| Restricted folder's terminal | first line "IDEiL: DIR is in restricted mode, so this shell starts in your home folder (a prompt there could run the folder's git settings). To go there: cd DIR" | the shell's folder or its Lake workspace or its git repository is not trusted | `Ideil/UI/App/Terminal.lean` `restrictedShellNotice`, `termStart`; `LeanTests/TermToolchain.lean` |
| Git commit, stash, add, reset from IDEiL in a repository with filter drivers | refused: "This repository's configuration defines git filter drivers (…), which IDEiL does not run: use git in a terminal for this repository" | the repository's own configuration (scope local or worktree) defines a filter driver | `Ideil/Project/Git.lean` `filtersRefusal`; `LeanTests/RepoHardening.lean` |
| A `#cad` command in a Lean file (`import CadView`) | information starting with "volume" and the labeled value on the first line, with each value and its label, "exact, not proved" or "approximate", and the bounds on the volume: "volume 12.5664 ± 0.0005, guaranteed" in the place of an approximate volume or of a boundary that leancad does not build, "(guaranteed: 12.5664 ± 0.0005)" under an exact one, "guaranteed, for a recipe marked rounded" (or "approximate") and "guaranteed, for a recipe that can hold rounded numbers" where that is so, "computed bounds, not confirmed" where nothing confirms them, "(bounds on it are being computed)", "(no bounds: WHY)"; then "Exact, not proved: closed forms from leancad's exact arithmetic, each with a decimal rounded to 6 places. No proof checks them." or "Approximate: the warnings say why."; warnings "Not exact here, so the values of this solid are approximate: WHY"; errors "leancad refused this part: WHY" at the refused part, and "leancad did not build or measure the boundary of this solid: WHY. It is about SURFACES." at the term, with a second error at the smallest part that holds those surfaces, also for a recipe with a number that leancad's exact arithmetic does not cover (WHY then names the number), which has no value; an error "The two volumes that leancad computes for this solid disagree: …" when an exact volume lies outside the bounds, with no value; errors "leancad's reported volume of this solid, about V, lies outside the bounds that leancad computes for this recipe at depth N, from LO to HI. …" and "leancad measured a negative volume (area) for this solid, about V, which is wrong for every recipe. …", each with "This recipe gives a part a box by hand (NAMES): check first that the box holds the part." or "This recipe gives a surface by hand (NAMES): check first that its numbers are those of a surface of its kind." where it does, and with no value; an error "#cad compares the volume of a solid with bounds at a depth of at most 16, and cad.boundsDepth is N: …" for a greater depth, with no value; warnings "The volume of this solid was not compared with bounds: …" (not decided at the depth, not finished in time, or a recipe for which leancad has no box of its whole, or one that holds no point: a box given by hand whose lower corner lies above its upper one); with linked theorems, "Theorems linked to this solid" and "A link means only that the statement mentions this solid. See the mark beside each theorem for IDEiL's re-check. This message gives no verdict.", then names, statements (first 256 characters, with a notice if cut) and any axiom notes; in the editor, words before "volume" while the engine does not say that it finished this text: the reason of the tab's verdict ("Dimensions was rebuilt since this file was checked: "), "not confirmed yet: " while a check runs, else "from the last check: ", always so for a tab that is not the followed one | leancad's mark on the boundary, leancad's mark on each visible angle of `degrees`, the scan of the term with its boxes and surfaces given by hand, and the exact comparison of the reported volume with the bounds on the volume of the recipe (of `volumeWithin`, or where there are none at `cad.boundsDepth`), which can only hide values (`docs/proved/VOCABULARY.md`, "The labels of a CAD value"); exactness also requires a live verified host and confirmation of the recipe and results by the separate measuring program. The editor and private compiler show these messages as diagnostics. Stock `lean` gives at most approximate values with a reason; never "proved" | `cadview/CadView/Cad/Command.lean`, `Report.lean` `reportText`, `compareWithBounds`; `docs/design/cad-command.md`; `tests/engine/run.sh` lane `cad`; the words before "volume": `Ideil/UI/State/Groups.lean` `resultLead?`, `shownDiags`; `LeanTests/VerdictCurrency.lean`; `tests/pty/test_verdict_ground.py` |
| `@[cad_proves s]` on a declaration | error "cad_proves: the statement of T does not mention S, so it is not about that solid" (or "mentions S only in an equality of that solid with itself" or "is not a theorem") | the link check; a link that passes adds no mark: the theorem keeps its own | `cadview/CadView/Cad/Link.lean`; `tests/engine/run.sh` lane `cad` |
| CAD view (a tab beside a Lean file with `#cad`) | the row under the picture "Approximate: a picture of the recipe, ray-cast in floating point, and its edges, drawn approximately"; the status "line N: the picture and its edges." (the solid by its line, or by its place "solid N"; or "no picture; the edges are drawn alone", "no picture and no edges", "no picture: WHY."), led by "Out of date (the document or its project changed; the new answer is coming): " from an edit, or from a change of the project that the view saw, until the new answer comes, by "Out of date (there is no new answer): " when a request for it failed, and by "The document's tab is closed; this is the last text the view took: " while no tab holds the document; "Restricted Mode: nothing in this folder is evaluated, so the CAD view shows no geometry (trust the folder, then Refresh)"; the worker's words after "CAD worker: "; no check state on its tab | nothing is judged: every picture and line is approximate whatever the scene's label bytes say; the out-of-date lead whenever the document was edited since what the view shows was computed, or a look at the project found a compiled file behind the imports or a settings file changed (every two seconds, and at once after a save or a return to the window; an imported source that is edited and not built is seen at the next import) | `Ideil/UI/RunCad.lean` `approxText`, `statusText`, `workerText?`; `docs/design/cad-view.md`; `LeanTests/CadView.lean` |
| Build panel | "exit 0 in 0.9 s, 0 errors", "up to date: nothing to build" | Lake's exit code and output, a record of the last build that IDEiL ran. A later edit or a build in a terminal does not take it back, also not Lean's output in it | `manual/Manual/Guide/Lean.lean` "Building the Project" |
| Command line | `ideil-engine --check`: "con-leche: accepted 26 declarations (… ms, export … bytes in … ms)"; with items left out the line ends "; not judged: `unsafe` ug (line 2), an `example` (line 4)" | the checker's own words, and what the export left out. The command asks Lake one time, before the check, and gives no verdict when an import is not built. It does not compare the modules of the import with Lake's answer as the app does: over a compiled file whose module no library has any more, it can say "accepted" where the tab reads `L?` | `Ideil/Kernel/Verify.lean` `Verdict.line`; `tests/kernel/run.sh` |
| Web tab on a blueprint site IDEiL serves, slim row | "⚠ This site's marks come from the project's own generator (WHY); IDEiL has not checked them" (short form "⚠ IDEiL has not checked this site's marks" where the whole does not fit), in IDEiL's own chrome, in the warning colour | the site's Project Stats page (`Project-Stats/index.html`) has no stats element (class `bp_project_stats`) whose one `data-bp-schema-version`, the only one of the page, is exactly `"11"` (the generator IDEiL ships: the two-checker replay and one headline band per Comparator challenge): another schema (a site of an earlier revision of the fork has an earlier schema, one of its Lean 4.35 revision schema 7), none, or no page; WHY names which ("its Project Stats page has schema 9, not 11", for one). For schema 11 there is no line. The record is the generator's own word, so a false one is not detected; the system browser shows no row | `Ideil/Project/SiteMarks.lean`; `Ideil.UI.SiteMarks.ofStatsPage`, `SiteMarks.note?` (`Ideil/UI/BlueprintFresh.lean`); `State.siteNote?`; `LeanTests/WebSlimRow.lean`, `LeanTests/TrustPrompt.lean`; the hidden flow `sitemarks` of `tests/gui/app-flows.sh` |

## The file behind a tab

Every open tab, shown or not, is compared with its file every two seconds (`Ideil/UI/RunDisk.lean` `decide`,
`pollMs`; `Ideil/UI/App/Loop.lean` `afterTick`, `Shell.diskPollMs`), and at once when the window comes to the
front, the active tab changes, on Refresh and before a diff or an audit.

| The file | The tab | Its mark |
|---|---|---|
| changed, the tab has no unsaved changes, **hidden** | reloaded (a new generation); the new text is handed to its kept engine, whose record then says nothing of it | `Δ` until it is shown, then checked from the start of the file (`Engine.refresh`) and re-checked as after an open (T7) |
| changed, no unsaved changes, **shown** | reloaded, sent to the engine as a refresh: elaborated afresh from the start of the file (`Engine.refresh`) | `⟳`, then what that check finds; the re-check runs as after an open, and the tab gets `✓✓` only with no warnings or errors and an acceptance |
| changed, the tab has unsaved changes | keeps its text; notice "NAME: file changed on disk (Revert File to reload)" once | whatever an unsaved text has: never `✓✓` |
| deleted or moved away | keeps its text **as unsaved changes** (`RunDisk.goneDoc`); notice "NAME: file deleted on disk (Save writes it again)" | the dash (or its problems): never `✓✓` |
| replaced by another file (a rename over it), a `git checkout` of several open files | as "changed", each tab by itself | as above |

Tests: the `disk` and `gone` operations and `planted` of `LeanTests/VerdictOracle.lean`; the file tests of
`tests/pty/test_verdict_currency.py` (table above).

### What Lean reads from the file

"Saved" in the rule of the double tick is a statement about the file: **a tab with the double tick holds the
text that Lean reads from its file.** Lean reads a file, and a text an editor hands it, with
`String.crlfToLf`: `\r\n` is a line end, and a carriage return that no line feed follows is not (in white
space it is the error "isolated carriage returns are not allowed"; in a comment the comment goes on after
it). The editor shows a lone carriage return as a line end, as VS Code does (`Ideil/Core/Document.lean`); the
engine is handed the buffer's lines with `\n` between them (`EngineBridge.textOf`). Two questions are kept
apart for a tab with an acknowledged file (`Document.SavedTab`): does it have *unsaved changes* (are the bytes
that a save writes those of the file, `SavedTab.byteDirty`), and does *Lean read the file as the text shown*
(`Baseline.inputAgrees`, kept as `Document.leanDiffers`). The double tick needs both answers
(`EditorDoc.checkSource?`):

- **A load and a reload** (`EditorDoc.readText`). The tab keeps the kind of each line end. A tab just loaded has
  no unsaved changes. When the file has no lone carriage return, the buffer's text is `String.crlfToLf` of the
  file's text. When it has one, the tab carries `leanDiffers`: it says why, and it never takes `✓✓`.
- **A save** (`EditorDoc.publish`). The bytes written are the lines with their own line ends
  (`Document.Layout.payload`). `leanDiffers` is computed again from the bytes written. So a save that keeps a
  lone carriage return keeps the reason and no double tick; Change End of Line Sequence and a save end both.
- **Every change after them** (an edit, Undo, Redo, Change End of Line Sequence, a recovery copy restored
  at a start or by Restore from Recovery Copy) changes the lines and their line ends together, and the tab has
  unsaved changes exactly when a save would write other bytes than the file's (`FileState.dirty`; the law
  `IdeilProofs.Core.SavedTab` states it for every sequence of events). A tab without an acknowledged file (a new
  file, a file that is gone or could not be read) has the older rule: its lines, its final newline and its
  sequence against those last saved (`Document.unsaved`, through `State.dirtyAfter`), and a change of mixed
  line ends counts as a change until a save.

The file is not written by being opened: its bytes and its modification time stay until a save.

| The file's bytes | The tab after a load | Its mark |
|---|---|---|
| `\n` line ends; `\r\n` line ends; both mixed; no final newline | no unsaved changes; the buffer is the text Lean reads | as any saved file: `✓✓` exactly when the checks of that text pass |
| a carriage return that no line feed follows, inside the text (`a\rb`) | no unsaved changes; notice "NAME: a carriage return without a line feed is shown as a line end, but Lean does not read it as one. Saving preserves these line ends. Use Change End of Line Sequence, then save, to make the displayed text agree with Lean." (on the open, on a reload, and each time the tab is shown; a read-only tab is told instead that the checks of the displayed text do not cover the saved file; the reason stays on the row of the tab's sequence in the pick of Change End of Line Sequence) | `–` or the problems of the text shown: never `✓✓` |
| a carriage return at the end of the file; before a CRLF (`\r\r\n`); after a line feed (`\n\r`) | the same | the same |
| a byte order mark, a NUL | kept as they are in the buffer and in the text the engine gets; no unsaved changes | the engine's verdict of the same characters Lean reads from the file |
| bytes that are not UTF-8 | opened from the editor (quick open, the sidebar, Open File): no tab, and the message "Not opened: NAME is not UTF-8 text". Named at the start: a tab with an empty buffer and the message "Cannot open NAME: not valid UTF-8 text. Empty buffer; saving is disabled"; a save of that tab is refused ("Save failed: NAME was not loaded (not valid UTF-8 text); not overwriting it") and the file keeps its bytes; the session does not reopen it. (A file that stops being UTF-8 under an open tab: "The file behind a tab", above.) | none |

Positions that Lean, Lake and git compute from the file on disk (a definition in another file, the references
and workspace symbols of the `.ilean` files, the lines of a build's messages, the hunks of `git diff`) count
lines as Lean reads them. A tab without unsaved changes has exactly those lines, unless its file has a lone
carriage return; then the positions are the file's, as in a tab with unsaved changes. Revert Hunk compares
the lines of the HEAD text with the lines that git counts (`Document.leanLines`) and refuses when they differ.

Tests: `tests/pty/test_verdict_ground.py` `test_lone_carriage_return_that_lake_rejects` (Lake rejects the
file on disk, the editor's text is a correct proof: the notice, no `✓✓`, also after a save, which keeps the
bytes; after Change End of Line Sequence and a save Lake accepts it and the tab takes `✓✓`), `test_lone_carriage_return_that_lake_accepts`
(the reverse: Lake accepts the file, the editor's text has a false theorem: the notice, the error
of the shown text), `test_tab_and_lake_agree_for_each_kind_of_line_end` (each row of the table with the real
engine and the toolchain's `lake build`: a tab without the notice shows `✓✓` exactly when Lake accepts
the bytes on disk); `LeanTests/LineEndings.lean` "lean reading" (every file text of at most nine characters
over `a`, `\r` and `\n`, every small buffer saved with each sequence, and every sequence of at most four
operations through the reducer: a tab without unsaved changes writes its file's bytes, and `leanDiffers` is set
exactly when Lean reads them as another text); the oracle's settled check compares
`String.crlfToLf` of the file with that of the engine's text, over files rewritten with each kind of line
end (`withLineEnds`), and `diskUnits` holds a reload of a file with a lone carriage return to "unmodified,
told why, no double tick"; plants `lone-cr-clean`, `lone-cr-checked`, `cr-kept-saved-clean` and `eol-change-clean` of
`scripts/verdict-plants.py`; `tests/gui/lone_carriage_return.txt` (the hidden GUI: the notice, the
conversion, the save). The final newline: `LeanTests/LineEndings.lean` "final newline" (every sequence of at most
four operations among edits, Undo, Redo, Save and recovery copies, restored at a start and by the command,
on seven file texts: a tab without unsaved changes holds the text Lean reads from its file and a save of it
writes the text that was loaded or saved; the copy of a line break at the end of a file without a final
newline restored, undone to the file's bytes and redone; the other direction, a copy without the file's
final newline: a new generation, unsaved changes after Undo); `tests/pty/test_verdict_ground.py`
`test_restored_line_end_undone_agrees_with_lake` (the real engine and the toolchain's `lake build`: after
the restore and Undo the tab shows the error Lake gives for the bytes on disk, never `✓✓`; Redo and a save
make both accept the file); `tests/pty/test_hot_exit.py` `test_line_break_at_the_end_of_a_file_without_a_final_newline`
and `test_line_break_in_an_empty_file`; the hidden GUI flow `hotexit-newline` (`tests/gui/app-flows.sh`); plants
`final-newline-clean` and `final-newline-same-version` of `scripts/verdict-plants.py`. The fresh elaboration
behind the re-check ("The rule of the tick"): `LeanTests/VerdictOracle.lean` (a stand-in whose incremental
runs keep the result of a command that reads the file and whose re-check elaborates the text it is handed
afresh; the double tick held to a fresh elaboration of the text; the directed cases `incremental`, a save
with unsaved changes and a superseded re-check), `LeanTests/Engine.lean` `freshCheckTests`,
`supersededCheckTests`, `queuedSwitchTests` and `queuedRestartTests` (the embedded engine: the re-check and
the audit of a fresh elaboration of the text handed, a refresh, a superseded re-check, and runs queued behind
an import), `tests/pty/test_verdict_ground.py` `test_saved_file_verdict_rests_on_a_fresh_elaboration`,
`test_fresh_check_of_a_file_that_imports_a_library`, `test_file_reloaded_through_a_hard_link_is_elaborated_afresh`,
`test_file_reloaded_through_a_hard_link_while_hidden`,
`test_checked_declaration_belongs_to_the_saved_run`, `test_repeat_audit_after_final_newline_change`,
`test_audit_judges_the_saved_files_afresh`, `test_embedded_engine_switch_after_a_restart`,
`test_embedded_engine_switch_after_a_save` and `test_edit_feedback_during_the_recheck` (the real engine and
Lake), the hidden GUI flow `saved-verdict`, and the plants `recheck-while-dirty`, `verify-current-run`,
`side-run-keeps-commands`, `superseded-counts`, `processor-read-late`, `reload-incremental` and
`audit-current-run`.

## Before trust: what no mark can rest on

A folder opened in IDEiL runs none of its code until the user trusts it: no engine, no Lake, no git command of
IDEiL's, no site generator (`docs/design/workspace-trust.md`; `docs/SECURITY.md` S-1). Each of its Lean tabs
that would be checked (a file on disk, not read-only) shows `⊘` (T3), shown or hidden; a read-only tab shows
its lock, an untitled one nothing. So no mark of a restricted folder comes from a program of that folder.
When trust is taken back (**Stop Trusting**) every engine of the folder is stopped at once and every such
tab goes to `⊘`, whatever it showed: the hidden ones at the next poll, the shown one a poll later (it reads
checking, `⟳`, while its engine is stopped, with no dash or tick beside a declaration: the restart
that stops it clears the confirmation of the visit, and from then on the gutter's rule refuses them).

The rule is held by a type and checked on the built programs:

- **The permit.** Every start of a folder's code (`Permit.spawn`, `Permit.run`, `Permit.loadDynlib`,
  `Permit.loadPlugin`) takes an `Ideil.Rt.Permit e`, whose constructor is private to `Ideil/Rt/Permit.lean`;
  safe code gets one only from `Permit.ask` (the process's one trust decision, installed at start by
  `Ideil/Project/Trust.lean`; without it `ask` throws `notInstalled`) or from `Permit.ofInvocation` (a process
  whose own start is the authority: the engine worker, a file named on `ideil-engine`'s command line). A start
  site whose trust check is removed does not compile: `lake exe ideil-reach plants` removes the check from each
  start site in turn and requires the compiler to refuse each planted module.
- **The reach gate.** `lake exe ideil-reach check` (`LeanTests/Reach.lean`, rules in
  `LeanTests/Reach/Rules.lean`, C objects in `LeanTests/Reach/CObjects.lean`, lists in
  `LeanTests/Reach/Allow.lean`) reads the environment `lake build` wrote and finds every declaration outside
  the toolchain's library from which a process start, a code load, an import, an elaboration, an evaluation, a
  file open or a folder listing is reachable; each must be a gate (it takes a permit) or listed with its kind
  and reason. `lake exe ideil-reach selftest` compiles a module of ways around the rule and requires each to be
  reported. A long-running Lake lookup asks its permit again every 250 ms and ends when trust is taken back
  (`Permit.stillHeld`; `LeanTests/LookupPermit.lean`).
- **The hostile project.** `tests/gui/app-flows.sh` flows `trust` and `hostile` (`tests/gui/hostile-project.sh`): a
  restricted folder leaves no marker, no `.lake`, no git call and no Lake, git or worker process; in the test
  build one gate at a time is left open (the `trustHole` hook) and that gate's detector must fire.

What this establishes about marks: in a restricted folder no mark's input (an engine's report, a re-check's
export, a Lake answer, a generated site) comes from a program of that folder. What it does not establish: that
a gate uses its permit for the right folder and effect (that is read in its code; `QUESTIONS.md` Q13); anything
reached through a constant on none of the gate's lists of primitives; and anything about a **trusted** folder,
whose metaprograms run in the engine's process and whose build writes the compiled modules every check reads
(`VOCABULARY.md`, items 1 to 3).

## What is not detected

Stated as plainly as the positives. Each is either a design choice or a limit.

Two of them bound what every tick means, so they come first:

* **What a check reads besides its imports is not watched** (item 18): files read while the file
  elaborates, what `#eval`, `run_cmd` and `initialize` blocks compute, and the environment variables of
  the engine's process. A tick says the file and the build products it imported are the ones the check
  read, not that anything else it read is unchanged.
* **The re-check's export is made in the engine's process, which runs the project's code** (item 6):
  con-leche checks what that process exported. A tick says con-leche accepted that export, not that a
  metaprogram of the project could not have changed what the export holds.

1. **A forged declaration is not detected until the file is saved with the re-check on.** A buffer with a
   theorem whose proof uses a constant added with the kernel switched off (`set_option debug.skipKernelTC true`
   with `Lean.addDecl`, the text `FORGED` of `tests/pty/test_verdict_currency.py`) shows the dash while
   unsaved, the dash when saved with the re-check switched off (`IDEIL_CHECKER=off`), and always the dash on the
   external engine (no second checker there). The gutter shows the dash beside the false theorem. The dash
   claims only that the elaborator reported no errors or warnings, which is true of that buffer. Saved with the
   re-check on, the tab shows `K✗` and no line keeps a mark.
2. **An imported source edited but not rebuilt** changes no mark of a tab that is already checked: Lean itself
   would still import the old `.olean`, so the mark keeps saying what Lean would say; it changes once the import
   is built (the module docstring of `TabCheck.lean`). A file whose engine starts in that state (opened then, also
   for a second time, or Restart Engine), or imports again because another import was built, the header was edited or a line above the imports was typed, asks Lake, gets
   no answer ("imports not built") and shows `L?`: no dash and no tick. A kept answer of Lake lets the engine
   start, but no mark rests on it: Lake is asked after each import that an engine makes, for the header of
   that import, and there is no dash and no tick before it answers (`Local.lakeFor?`).
3. **Imports are identified by modification time and size** of the files Lean read for them (every part
   of each module's build product, "inputs confirmed" at the top), not by contents. Every module of the
   header is resolved again through the search path to its `.olean`; a module the search path no longer
   leads to makes the engine's answer `incomplete` (no tick, T16b). A rebuilt import whose files all keep
   both is not noticed. With Lake's artifact cache on (`enableArtifactCache`, `LAKE_ARTIFACT_CACHE`), a
   module Lake takes from the cache has its build products in the cache, named by their content, and
   `lake setup-file` names those files (`importArts`): the engines import that module from them, as Lean's
   server does, and list them; beside them they watch Lake's record of the module's build (`M.trace`
   under the build folder the search path leads to), which Lake writes again with every build. A new
   build of the module names other files in the cache and leaves the old ones as they were, so it is
   found by the record's change: the shown tab is checked again with Lake asked anew (every restart of
   an engine with such imports asks Lake again), and a hidden tab's engine is no longer confirmed. The
   record also names the files of the last build. The engine compares them with the ones it imported when
   it first lists its inputs, so a build between Lake's answer and the import counts as changed, and a
   record that does not name them makes the answer `incomplete` ("Lake's record of its build of M does not
   name its files"). Lake's answer for such a file is never kept: a file closed and opened again asks Lake.
   Lake also leaves the compiled file of a module that moved to another package or was taken away. A module
   that Lake names is imported from the file it names when two build folders hold one. For an import written
   into the header after Lake's answer, Lake is asked again (item 2). The engine by itself makes the answer
   `incomplete` (T16b) when two folders hold a compiled file of the module, or when no source folder of the
   project holds its source. Lake's answer counts for the mark only when it accounts for every
   module that the import loaded, direct and transitive (`Account`): it names the module, and the file it names
   is the one that was loaded, by its real path. Only the modules of the toolchain and of the app's own
   libraries need no name, and the real path of the file decides that. (When Lake names a module that came from
   the app, the files are compared.) Anything else is `L?` with the reason: a
   module that no library of the project has any more, another file, an answer that is not there or cannot be
   read. For a header with `module`, Lake names only a part of what Lean loads, so it is asked for the same
   imports without `module` too, and the two answers must agree. The files that an import read are listed when
   it is over, so other files that take their place during the check, also older ones, are a change. A file outside each project has no Lake to
   ask, and its mark rests on the files that the search path leads to.
   The same move leaves an old record of a build. The record in the package that has the module's source is
   the module's; when that does not tell, the answer is `incomplete` ("two build folders hold a record of
   Lake's build of M, …"). A setup whose `importArts` differ from the ones the engine started with is another build: Lake's late
   answer for the file restarts the engine with it (`lateVerdict`). A module of the cache whose record
   the search path does not lead to makes the answer `incomplete` ("no record of Lake's build of M on the
   search path", T16b). The followed tab's engine is asked about the workspace's own build products
   every 2 s (a larger part `own` as the packages) and about those under `.lake/packages` every
   `min(30 s, max(2 s, 100 T))`, T the shortest of the last four rounds of that part ("The interval
   of the question about the inputs": 15 to 19 s for a file that imports all of Mathlib on a machine
   at a load average of 6 to 12), about every input at
   once when the window comes back to the front, after a save and when the settings change, and every
   engine at once when a build IDEiL ran ends. When Lake's answer about an import arrives, the engine is asked about
   every input once more before the tab gets a mark, so a build that ended while Lake was asked gives no new mark.
   Later, until the next answer, the followed tab's mark is the one from before (the
   bounds are in "The construction"). The other tabs
   show no positive mark and their engines are asked when they are shown. The rows of the Audit tab rest on two tabs
   that can both be hidden, so the engines of these two are asked at the same intervals as the followed tab's while the
   rows are shown: after a build in a terminal, a `✓` of the audit stays until the next answer.
   A file written while or after the import ran counts as changed.
   An import that is named as changed again after three such restarts, with no confirmed check between them (a
   file with a time in the future), gives the reason and no tick, and the restarts end.
4. **The toolchain's own library** (the build products under the `lib/lean` folder of the engine's
   sysroot; Mathlib and its dependencies, `LeanSearchClient` among them, are *not* part of it) is assumed not
   to change under a running IDEiL; it is not listed. What is in that folder decides it, not a module's
   name. Nor are the toolchain's own programs and libraries listed (the shared runtime the worker runs on).
5. **Builds outside IDEiL on the external route.** A project on another toolchain (plain `lean --server`,
   lean-beam) does not list its imports; its documents are checked again when a build IDEiL started ends,
   and a build made in a terminal is not noticed there. On that route the strongest mark is the dash `–`.
6. **The re-check is of the saved file and of what the file uses.** Imported declarations the file does not
   use are not checked; the export is made in the engine's process, which runs the project's metaprograms
   (`VOCABULARY.md` §3).
7. **Lean's kernel claims nothing in IDEiL.** It checks every declaration while the file is elaborated, and
   IDEiL shows no mark or item for it: a file that switches the kernel off for one declaration looks the same
   while it is edited; only the re-check notices, after a save (item 1).
8. **The Sorry Tracker is a text search**; the Comparator audit compares **printed** types and no definition
   bodies; "matches its manifest" is the image shipper's own manifest.
9. **The oracle uses stand-in engines** (above): the property is tested end to end only by the pty cases and
   the scripted GUI flows.
10. **A file is identified by one `stat`: its device, inode, size and modification time** (seconds and
    nanoseconds; `Stamp.matches`), never by its content. A file rewritten in place (the same inode) with
    a text of the same size, whose modification time is then set back to what it was, is not noticed: the
    tab keeps its text and its mark, the double tick included, until it is saved, reverted or its engine
    starts again. A tab restored from a recovery copy records the time alone, so for it any file of the
    same time is the same file. After a change on disk a tab shows the mark
    from before until the next look at the disk (scheduled every two seconds). A file that changed and can no
    longer be read (not UTF-8, too large) keeps the tab's text as unsaved changes at a new generation: the tick
    leaves at that look, and the message line says why once.
11. **A reloaded file is re-checked as after an open.** An error keeps the tab at its errors. A declaration
    independent of that error can still earn its own tick if the re-check accepts it and everything it uses.
12. **An earlier acceptance of identical text is not reused.** After an Undo back to text the checker accepted,
    the tab shows the dash until the next save; a file written again on disk with the very text its tab holds
    is a reload, a new generation, whether its tab is shown or hidden: the tick returns only after a re-check
    of that generation. A generation is a version in time, not a content.
13. **A declaration's `sorry` after an error elsewhere in the file** is shown without a mark
    (`demoteDependentSorry`, a heuristic: an error elaborates to `sorryAx`); the tab shows the file's errors
    either way.
14. **A tab that is not the followed one shows no positive mark, and little is asked about it.** Its
    engine is read (not asked) at the first poll one second after the last such reading, for every such tab
    whatever their number: a worker that died or was replaced turns `·` into `?` then, plus the time the
    engine needs to see its worker's output end. Its engine is asked about its imports only when a build
    IDEiL ran ends; an import rebuilt outside, or a worker that stops answering, is found when the tab is
    shown, before anything positive is said of it. **On the external routes** (plain `lean --server`,
    lean-beam) one server serves every file of the project, and that reading sees the server: its end, or an
    error it reports. It does not see the end of one file's worker inside the server, nor a server that is
    stopped without ending; such a hidden tab keeps saying `·`, which claims only what was true when it was
    last in front, until it is shown and its file is opened on the server again. A worker of IDEiL's own
    engine under the followed tab that stops answering without ending is found by the questions about the
    inputs (the bounds above); one that stops while it is busy with a text it was handed reads as busy for
    as long as it stays so.
15. **A project's settings that change** are noticed within 2 s under every tab, followed or not: the
    followed tab is opened anew with its project looked up again (another engine kind when the toolchain
    asks for one) and says "Checking again: its project's settings changed since this file was checked";
    every other tab of the project says `?` and gets a new engine when it is shown, also when the
    change is one that would not alter that file's result. The settings are `lean-toolchain`,
    `lakefile.lean`, `lakefile.toml` and `lake-manifest.json` in the workspace's own folder and in the folder
    of every package Lake has on local disk for it, and Lake's package overrides
    (`.lake/package-overrides.json`) of the workspace (`Project.settingsScan`). Those packages are the ones
    of the root's manifest and overrides (a path package, a clone under `.lake/packages`) and the folders a lakefile requires by path,
    followed through those packages' lakefiles. The scan has bounds (`Project.settingsScan`): at most 64
    folders (the workspace's own and the first 63 it finds); the text of a file only when the file is
    at most 1 MiB and the texts read before it in that scan come to at most 8 MiB with it; and only a
    regular file (the reader follows no link). Nothing is fetched and Lake is not run to find them. The
    files read are compared by a 64-bit hash of their text (not a cryptographic one: two different texts
    give the same number with a chance of about one in 2⁶⁴, and a pair made on purpose is not defended
    against) and by modification time and size, so a file touched without a change is checked again for
    nothing. **A scan that reaches a bound is not complete, and says so** (`SettingsScan.gap?`): a folder
    after the 64th is not looked at, and a file whose text was not read is compared by its time and size
    alone, so a change there can go unseen; every finished check of an engine created with such settings
    is `uncovered` (T16b), never `ready`. Not compared, and not counted as a gap: a file `import`ed by a
    Lean lakefile, a toolchain elan picks for a project without a `lean-toolchain`, and a package required
    by a path the lakefile computes (anything but a quoted folder name) while no manifest names it.
    **Restart Engine** asks Lake about the file again whatever answer IDEiL kept (the kept answers of the
    workspace are forgotten and a new engine is created), as the hover of `L?` says.
16. **Two tabs of one file.** A file named twice at launch (through a linked folder, as `/tmp/…` and
    `/private/tmp/…`, in two letter cases on a volume that ignores case), by a session saved under another
    spelling, or opened again from the editor gets one tab, under the first spelling. Two tabs can still come
    to name one file after both are open (a link created or given another target, Save As onto another
    spelling). They do not share a buffer: the engine holds the text of the one last shown, and only that tab
    can show a mark; the other says `?` ("its file is open in another tab, whose text its engine holds").
17. **The dash beside a declaration while its file is checked again.** After an edit the tab says `⟳` and a
    declaration that ends above the edit keeps its dash (`EditorDoc.declFresh`): the engine elaborated it in
    this run and the text up to it is the same. It is a statement about that declaration, not about the
    file. A worker that stops answering after it was handed an edit is not told apart from one that is
    still elaborating: the tab stays at `⟳` and those dashes stay. No dash is shown for a tab of which no
    engine says anything, for a tab whose engine gave no answer about its inputs, nor after **Restart
    Engine** until the
    new run's statuses arrive.
18. **What a check reads while it elaborates, and the environment.** The inputs IDEiL watches are the
    build products of the imports, the project's native libraries and its settings ("inputs confirmed"
    and "every input watched" at the top). What the check reads besides is not watched: a file that
    `include_str` reads, a file that an elaborator, a macro or a tactic of the project opens, what an
    `#eval`, `run_cmd` or `initialize` block reads or computes when it runs (files, the clock, the
    network, other programs), in the file or in an imported module, and the environment variables of
    the engine's process. A change of any of these after the check gives no new check: the mark stays
    until the file, an import or the settings change, or the engine starts again (**Restart Engine**).
    An `initialize` block of an imported module runs once, when the engine's process imports the
    module, so what it read stays what it was for every later check in that process.
19. **The embedded engine's limit on imports.** The embedded engine imports in IDEiL's own process
    and never frees what an import loaded, so IDEiL counts the imports of the process
    (`Embedded.importCount`; each new file, header change, Restart Engine and restart on a rebuilt
    import is one, and a header that is refused is none) against `IDEIL_EMBEDDED_MAX_IMPORTS` (default 4, `0` no limit;
    `EngineBridge.maxImports`). Past it the session goes on with the external engine: a file opened
    after the fourth import gets the external engine (`guardEngine`), and the followed tab moves to it
    after the fifth (the status step of `poll`); the message line says "Imports loaded N times
    (memory is not freed): using the external engine (IDEIL_EMBEDDED_MAX_IMPORTS)". There the
    strongest mark is the dash `–` (item 5: no second checker on that route, and a build outside
    IDEiL is not noticed). The limit applies only where the embedded engine runs: with
    `IDEIL_ENGINE=embedded`, or when no worker is found beside the program. The terminal UI written
    beside the app bundle runs the app's worker through links beside it (`scripts/build-manifest.py
    beside`), so it reaches the limit only when it is moved away from the app (it then says once that
    it uses the embedded engine). The marks come back when IDEiL is quit and started again (the count is of the
    process; Restart Engine does not reset it), or with a larger `IDEIL_EMBEDDED_MAX_IMPORTS` set
    before the start. The supervised engine (the default wherever its worker is found: the app, a
    checkout's builds) imports in its worker, whose memory goes with it, and has no such limit.
20. **The external engine normalizes the text twice.** With `IDEIL_ENGINE=external`, IDEiL hands the
    server `String.crlfToLf` of the buffer's text and the server applies `crlfToLf` again. A buffer line
    that ends in two carriage returns (only an edit made by a command can leave one; a load, a paste and
    a restored copy never do) is elaborated there without them, while Lean reads the saved LF file with
    one. `Document.encodeDiffers` does not mark that case. No positive mark rests on it: the external
    route has no second checker, so its strongest mark is the dash (item 5).
