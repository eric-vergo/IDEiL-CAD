# The engine worker

An *engine* is what runs Lean for IDEiL: it elaborates one document and answers questions about it
(diagnostics, goals, hovers, definitions, completions, semantic tokens, the outline, references,
renames, declaration status, code actions, re-checks by the second checker). `Ideil.Engine.Engine`
(`Ideil/Engine/Types.lean`) is one interface, a structure of `IO` closures; three implementations
differ in where Lean runs:

- **embedded** (`Ideil/Engine/Embedded.lean`, `Ideil/Engine/Embedded/*.lean`): in the calling process,
  through the toolchain's incremental elaboration API;
- **supervised** (`Ideil/Engine/Supervised.lean`, `Ideil/Engine/Worker.lean`,
  `Ideil/Engine/Protocol.lean`): the embedded engine in a child process, `ideil-engine --serve`, driven
  over a line-based JSON protocol. This is the default of both shells (`Ideil.UI.Launch.defaultEngine`,
  `Ideil/UI/Launch.lean`);
- **external** (`Ideil/Engine/External.lean`, `Ideil/Engine/Beam.lean`): the project toolchain's own
  `lean --server` over LSP. It is described in `engine-pool-and-lake.md`.

This note covers the worker process and everything that keeps it safe to run: which executable is
started (the shared-runtime worker and its fallback), the protocol, the supervisor and its watchdog,
crash handling, the client core shared with the external engine, the guards that keep risky files out of
the editor's own process, the `#eval` display through IDEiL's IR interpreter, the rules that make a kept
engine always describe its tab's text, and the JSON nesting cap. The pool of engines (one per open tab)
and the Lake lookup are in `engine-pool-and-lake.md`; the Lean features built on the engine are in
`lean-features.md`; workspace trust, which gates every engine start, is in `workspace-trust.md`.

## The problem

1. **Memory.** Lean keeps an imported environment for the life of the process. Every re-import (a change
   of the `import` lines, a restart, a second document) adds a whole environment: about 0.4 GB for
   `Init` alone, several GB for Mathlib. An editor that elaborates in its own process grows without
   bound during a session.
2. **Code that does not stop.** Interpreted code does not check Lean's cancellation token, so a
   superseded `#eval` loop keeps running after the edit that removed it; only ending its process stops
   it.
3. **Crashes.** Elaboration can end its process (deep recursion, a native plugin that faults). The
   editor and the user's unsaved text must survive that.
4. **Lake's plugins.** Lake lists the shared libraries of a file's precompiled imports under `plugins`
   (a Verso blueprint chapter lists 14). Loaded, those packages' elaborators run natively; left out,
   they run interpreted from their `.olean` files, with the same diagnostics but several times slower.
   A plugin is linked against the toolchain's shared Lean runtime (`libleanshared.dylib`), so only a
   process that runs on that runtime can load it.
5. **Responsiveness.** The UI thread must never wait on elaboration; a slow answer must be a missing
   answer, never a frozen window.

## The design

### The interface

`Engine` has eight required fields (`openDoc`, `update`, `status`, `diagnostics`, `goalsAt`,
`waitIdle`, `restart`, `shutdown`); every later field defaults to "unsupported". The contract, stated in
`Ideil/Engine/Types.lean`:

- `openDoc`, `update` and `refresh` hand the text over and return; elaboration runs in background tasks.
  `refresh` elaborates every command of its text afresh (a file loaded again from the disk).
- `verify text` judges a fresh elaboration of exactly `text`, made beside the current run with the
  header's import shared (`docs/design/second-checker.md`, "Which run the re-check judges").
- `status` and `diagnostics` only read state and never wait.
- `EngineStatus.finished` is the version whose check the running engine *states* as finished; `busy =
  false` alone means nothing. The editor shows a file as checked only on that statement.
  `EngineStatus.imported?` is the import that this check rests on: another number after each import,
  also after one of the same modules (a comment typed above the imports moves them).
- Queries (`goalsAt`, `hoverAt`, …) wait at most for the goal timeout (5 s by default) and answer a
  default (`none`, an empty array) when it passes.
- Queries may run concurrently; mutations come from one thread. A new version cancels the queries
  still running on the old one.
- Positions are `Ideil.Engine.Pos`: 0-based lines and 0-based codepoint columns.

Answer types (`Diagnostic`, `StructuredGoals`, `HoverInfo`, `Completions`, `Tokens`, `CodeAction`, …)
are plain data with derived `ToJson`/`FromJson`, which is what lets the supervised engine send them over
a pipe unchanged.

### The embedded engine

`Ideil.Engine.Embedded.create` wraps `Lean.Language.Lean.process` in
`Lean.Language.mkIncrementalProcessor`, so an edit re-elaborates from the first changed command and
an unchanged header reuses the imported environment. Each version gets a *reporter*, a dedicated task
that walks the snapshot tree in preorder, waits on each child, and converts messages with the same
toolchain code the language server uses (`Widget.msgToInteractiveDiagnostic`, then
`InteractiveDiagnostic.toDiagnostic`), so the embedded and server texts agree by construction. The
reporter sets `done` only after the whole tree, asynchronous proofs included, has been walked.

Setup choices:

- **Imports from the header only.** `setupImports` takes the header's imports; it does not run `lake
  setup-file`. The search path, shared libraries, plugins and options come from the caller, which
  resolved the project before creating the engine (`engine-pool-and-lake.md`). The search path is
  process-global (`Lean.initSearchPath`), so one embedded engine exists per process. An import that
  leads to the CAD library is the exception: the engine asks Lake about the header just before it,
  with the function that the caller gives it (`Embedded.create`'s and `Worker.serve`'s `confirm`,
  `Ideil.Project.confirmImport`; `project-settings.md`, "The question before an import of `CadView`").
  A header that is refused stays refused while it is unchanged, as an imported one stays imported,
  until a restart.
- **Main module name** from `Lean.Server.moduleFromDocumentUri`, as the file worker computes it, so
  private and auxiliary names are the server's.
- **Options** are built as `Lean.Server.FileWorker.setupImports` builds them (`Embedded.elabOpts`): the
  project's Lake options, then `Elab.async` on unless they set it (`IDEIL_ELAB_ASYNC=0` forces it off),
  then `Elab.inServer`. `internal.cmdlineSnapshots` stays off, so info trees and per-command state are
  kept for goals, hovers and incremental re-elaboration. Asynchronous elaboration meets messages out of
  source order; `sortDiagnostics` sorts by position, then message, before anyone reads them.
- **Re-import.** `importModules` clears the initializer flag when it finishes, so `setupImports` calls
  `enableInitializersExecution` before every import, as `Lean.Elab.runFrontend` does. The flag belongs
  to the process, so its imports run one at a time (`Embedded.takeImportTurn`), whatever engine they
  are for: "Lean: Restart Engine", a switch to a file of another project and changed settings of the
  project close an engine while its import can still run, and Lean cannot stop an import. (The
  settings change at the first file of a project that has no `lake-manifest.json`: Lake writes this
  file when it is asked.) The next engine asks Lake in the meantime, and its import starts when the
  other one has ended. An import that never ends (an `initialize` that loops) thus holds back every
  later import of its process: only the end of the process ends it. In the supervised engine Restart
  Engine does that; in the embedded engine it is the end of the editor.
  `Embedded.importCount` counts the imports of the process, without the headers that were refused.
- **State location.** `DocState`, `ReportState`, `State` and `toEditableDocument` live in
  `Ideil/Engine/Embedded/Requests.lean`, the base module that every request module (`Goals`, `GoTo`,
  `Completion`, `Tokens`, `Status`, `CodeActions`, `GoalHover`) imports; `Embedded.lean` imports them all
  and builds the `Engine` record. This avoids an import cycle between the core and the request modules.
- **Requests** run the toolchain's handlers in process (`runRequest`): each gets a fresh request
  context and a cancellation token registered in `State.inflight`; `startRun` cancels the in-flight ones
  on every new version (`cancelByEdit`), and `cancelDoc` cancels the previous snapshot tree whenever a
  fresh processor is built.

### Guards for the editor's own process

The embedded engine runs in the editor's process, so `Ideil.UI.EngineBridge.guardEngine`
(`Ideil/UI/EngineBridge/Config.lean`) routes risky files elsewhere. It runs at launch for the first tab
(`Ideil.UI.Launch.chooseEngine`) and on every open and tab switch (`kindFor`), on the tab's own lines
when it has them. In order:

1. A project on another toolchain than IDEiL's gets the external engine (embedded and supervised alike:
   neither can import another toolchain's `.olean` files).
2. Embedded only: past `IDEIL_EMBEDDED_MAX_IMPORTS` imports in the process (default 4, `0` no limit)
   the tab moves to the external engine, with the message `Imports loaded N times (memory is not freed):
   using the external engine (IDEIL_EMBEDDED_MAX_IMPORTS)`. A count, not a memory threshold: it is known
   in advance, independent of the project, and explainable in one line; the memory already taken cannot
   be returned, so the cap stops growth and does not undo it.
3. Embedded and supervised: a file of more than `IDEIL_EMBEDDED_MAX_LINES` lines (default 10,000, `0`
   no limit) opens with the external engine. A line count is known before anything is allocated.
4. A line whose code (outside a `--` comment) has a word `#eval…` or `#cad…` (`lineHasEval`,
   `lineHasCad`) follows `IDEIL_EVAL_GUARD`. A word ends at every character that cannot continue a
   name, and a `#` always begins one, so the word is found at the start of the line, after `… in`
   and glued to its neighbours (`set_option maxRecDepth 600 in#cad part`, `#cad@part`, a block
   comment just before it). A `--` starts a comment only at the start of its line or after a space,
   where no `"`, no `«` and no opening of a block comment comes before it on its line and no
   `"`, no `»` and no end of a block comment after it, so `#check "a--b" #cad part`,
   `#check «x--y» #eval 7`, a token that a file declares with `--` in it (`#check 1 <-- 2 #eval 7`,
   `#check x-- #eval 8`) and the line `--" #eval 7` that closes a string begun on the line before are
   found too (`Core.codeOfLine`, `Core.codeWords`). The test goes by these words: the macros and elaborators of a
   file also run when it is elaborated, and the trust rules, not this guard, cover them. `warn` (the
   default) keeps the embedded engine and says once that a runaway `#eval` (`evalWarnMessage`), or a
   slow `#cad` whose computation of leancad goes on after its wait (`cadWarnMessage`), cannot be
   stopped by Restart Engine, and that the supervised engine can stop it (`supervisedStops`);
   `external` sends the file to the external engine; `off` says nothing. Restart Engine says it
   again while leancad computes in the editor (`cadRestartMessage`). The supervised engine needs no
   warning (Restart replaces its worker) and gets none.

Two refusals complete the guards. The embedded engine refuses a file whose imports bring precompiled
libraries it cannot load (`embeddedRefusal?`), because their code would otherwise run interpreted in
IDEiL's process; the message names the supervised engine as the one that checks the file. And
`Engine.guardEmbeddedScratch` makes the embedded engine's scratchpad refuse text that runs code
while it is elaborated, by the same words (`Engine.scratchRunsCode`): `#eval…`, `#cad…`,
`run_cmd`, `run_elab`, `run_meta`, the tactic `run_tac`, the term `by_elab`, `#guard` (not
`#guard_msgs`), the tactics `native_decide`, `bv_decide…` and `bv_check…` (which run compiled code of their
check), the option `native` of `decide` (`decide +native`, `(native := true)`, also written
`«native»` or after a block comment), `decide` with its options given as a whole
(`decide (config := …)`, whose `native` field can be set by position or by a definition), also after
other options or a block comment, the widget commands, which evaluate their widget and its props
(`#widget…`, `show_panel_widgets`), the attribute `widget_module`, which evaluates the module it
is given, and `include_str`, which evaluates the term of its path. If
the supervised engine cannot be created (no worker executable), `openOp` falls back to the embedded
engine, says so once (`supervisedFallbackMessage`), and later tabs get the embedded engine without
retrying (`effKind`).

### The worker process

`ideil-engine --serve` (`Ideil.Engine.Worker.serve`, from `EngineMain.lean`) runs the embedded engine
and serves one request per line on standard input:

    ideil-engine --serve [--search-path P]* [--dynlib D]* [--plugin L]* [--options JSON]
                         [--src-root R]* [--lake-sources] [--interp] [--goal-timeout MS]

The parent resolves the project once and passes the result as arguments (`Worker.Args.toList`), so the
worker never runs Lake. The options name the document that they belong to, and an import of `CadView`
compares it with the open file (`project-settings.md`, "The document of a setup"). Mutations (`openDoc`,
`update`) run inline on the reader thread, in order; queries run on dedicated tasks, so a slow goal
request never delays an update. Every line to standard output is written under one mutex. A 50 ms poller
pushes `Notify.diagnostics` and `Notify.status` when they change (diagnostics at most every 100 ms while
busy). The diagnostics go first, so a parent that reads a finished check already has its messages.
The same push runs, forced, right before every response; so when `waitIdle` answers `true`, the parent already holds the final diagnostics and `busy = false`. This ordering is what makes the CLI
outputs of the embedded and supervised engines byte-identical.

The worker ends with exit code 0 on `shutdown` (after answering), on end of input (the parent died: no
orphan workers) and on a failed write to standard output. Process exit and the pid are passed in by the
caller, which keeps the module off the list of users of the toolchain's process API (`docs/PURITY.md`).
Before it reads anything, the worker moves the two pipes of the protocol off descriptors 0 and 1, to
descriptors that no child gets (`Worker.protocolFds`); 0 then reads `/dev/null` and 1 writes to stderr.
So a process that the document's code starts with the default streams of `IO.Process.spawn`, and that
outlives the worker, does not keep the output of the ended worker open (its supervisor would wait for
that end and show no stop), does not keep a write to it blocked, and does not read or write lines of the
protocol. Native code of the folder (a plugin of its project) can still give a child the descriptors on
purpose. The engine suite's lane `helpers` runs a document with such a process, with the pipes moved and
with them kept on 0 and 1.

Three faults for tests (`worker-exit-on-goals`: exit 3 on the first `goalsAt`; `worker-hang-hello`: sleep
before `hello`; `worker-keep-stdio`: the pipes stay on 0 and 1) are read only by the test build
`ideil-engine-hooks` (`EngineTestMain.lean`), never by the shipped program.

**Bounded writes.** The parent reads each line with a cap (`Ideil.Rt.IO.maxLineBytes`, 16 MiB), so the
worker cuts message texts first (`Worker.capMessages`): each message at most `msgMaxBytes` (256 KiB),
each push at most `pushMaxBytes` (2 MiB) of message text in all, after which each message keeps
`msgTailBytes` (256); a cut message ends with a line saying how many bytes are not shown. A line that
still reaches the cap replaces the diagnostics with `Supervised.lostMessagesDiag`, one error at the
file's start, so a file never looks checked with its messages missing.

### The protocol

`Ideil/Engine/Protocol.lean`: one compact JSON object per line (`Json.compress` never emits a newline).

    parent → worker   {"id": n, "req": <Req>}
    worker → parent   {"id": n, "resp": <Resp>}   and   {"notify": <Notify>}  (status, diagnostics, hello)

Every `Engine` field the worker answers is one `Req` constructor answered by one `Resp` constructor (the
others: `status` and `diagnostics` are pushed, `restart` is done by replacing the worker, `setParked` is a
signal, `memoryMb` is the supervisor's own sample, and `projectReferencesAt`, `workspaceSymbols` and
`closeDoc` keep their defaults on the supervised engine); adding a field adds one of each,
one case in `Worker.query` (or `Worker.serve` for a mutation) and one line in `Supervised`. `elabResult`
(an environment) never crosses the wire: the supervised engine answers `none`. `Req.autoBlueprint` is
the one request that is not an `Engine` field; the worker answers it through a handler its caller
passes. The JSON is the derived instance, so renaming a constructor or parameter changes the wire
format. Semantic tokens travel flattened as `WireTokens` (`[line, col, len, kindIdx]*`, about five
times smaller than objects).

A re-check response carries the verdict and the complete declaration table from the same elaboration
(`Engine.Checked`). A saved-text audit response carries the declarations and the error count from
the audit elaboration. The editor builds the saved text inside the task that sends the request.

Each push carries `seq`, the number of mutations the worker had applied when it read the state. The
worker reads `seq`, then the state, then `seq` again, and pushes nothing that round if a mutation
slipped in between; the parent drops pushes older than its own last mutation. Without this a stale
`busy = false` from the previous version could overwrite the `busy = true` the parent set on `update`,
and the UI would show a file idle while it is still elaborating.

### The supervisor

`Ideil.Engine.Supervised.create` spawns the worker (through the permit its trust gate gives, asked
before every start) and returns an `Engine` whose fields are requests. One reader task decodes the
worker's output, resolves request promises and folds pushes into refs; one stderr task keeps the last
20 lines (and notes a stack-overflow report); one waiter task reaps the child. A request to a dead
worker is refused at once (`no worker`), so the caller gets its default without waiting. Queries time
out after `queryTimeout` = 2 × goal timeout + 2 s (the worker can wait once for the processor hand-off
and once for the request); `waitIdle t` waits `t + 2 s`; the re-check and `verify` wait
`IDEIL_WORKER_KERNEL_TIMEOUT_MS` (default 600,000 ms; `verify` adds its own timeout). A timeout drops
the promise, and a late answer is ignored. `mutLock` serialises every mutation and respawn, because the
UI thread and the watchdog both respawn.

**Respawn is memory reclaim.** The supervisor replaces the worker, and replays the current document
(`openDoc`, then `update` to the current version so version numbers keep matching the editor's),
whenever the worker would import again:

- `restart`;
- an `openDoc` on a worker that already has a document;
- an `update` whose `Protocol.importKey` differs: the header's words (`module`, `prelude`, `public`,
  `private`, `meta`, `import`, `all`, the module names) with comments and layout dropped, so a comment
  or whitespace edit in the header does not respawn (`IDEIL_WORKER_RESPAWN_ON_HEADER=0` disables this);
- the watchdog (below).

**Status.** The label is `supervised (pid N) rss=NM` (`rss=` once sampled). `lastError` is the
supervisor's own error, else the worker's. `note?` is one-shot: `status` returns it once and clears
it, which is why only the bridge's `poll` reads `status`. `run` is the number of the worker the status is
of (the workers started so far, `Client.genCounter`; `Engine.runs` reads the same number and takes
nothing): `finished` is reported only when the worker of that number stated it (the statement is kept with
the generation of the connection that received it), and the bridge reads a change of the number as another
run of the engine, whatever the note says and also for an engine whose tab is hidden. A worker that has not said `hello` within
`IDEIL_WORKER_HELLO_MS` (10,000 ms) is labelled `[no answer]` and noted once; the note names a waiting
cause (on macOS, a permission prompt) only when the worker has used almost no CPU since it started
(`idleSince`: at most 250 ms, or under 5 % of the elapsed time), else it says the worker is still
starting.

**Scheduling.** The worker's threads run at user-initiated priority; `Engine.setParked true` lowers them
to utility priority (SIGUSR1, `Ideil.Rt.Qos.park`), `false` raises them. The level is kept in
`State.parked` and sent once the worker has said `hello`, so a replacement starts at the right level.

### The watchdog

A dedicated task samples the worker every `IDEIL_WORKER_RSS_POLL_MS` (3000; `0` disables it) through
`Ideil.Rt.Proc.sample` (resident size and CPU time). Its policy is pure, so the unit tests check it on
made-up samples:

- **Memory** (`WatchCfg`, `watchDecide`, `watchLimit`). A worker is judged against its own baseline, the
  RSS at its first idle poll after an import. An idle worker with no request in flight is replaced when
  it grew more than `growthMb` (`IDEIL_WORKER_GROWTH_MB`, 2048) over the reference, or is above the hard
  cap `hardMb` (`IDEIL_WORKER_MAX_RSS_MB`, default 60 % of physical memory, 14,000 MB when unknown); a
  cap the baseline already exceeds applies only as growth. What an elaboration or a request grew while
  it ran is not held against the worker: the first idle poll after work re-measures the reference
  (`rebase`). Never within `graceMs` (5000) of a spawn, at most once per `minGapMs` (60,000), and
  re-checked under `mutLock` before the kill. The note is `worker restarted at N MB (baseline M MB)`.
- **A worker that does not stop** (`StuckPoll`, `StuckRun`, `stuckStep`, `stuckDecide`). Each poll has the
  CPU time that the worker used after the poll before. When nothing explains this time, and it is at
  least `stuckFloorPct` (5 %) of the wall time between the two, the poll extends a run and adds its CPU
  time; any other poll ends the run. The worker is stuck when the run has two or more polls and at least
  `stuckCpuMs` (2000 ms) of CPU, and the last update went out `stuckMs` (`IDEIL_WORKER_STUCK_MS`, 5000)
  or more ago. Counting CPU *time* rather than a share of a core finds a loop that a saturated machine
  schedules on a fraction of a core, while an idle worker adds nothing however busy the machine is. The
  note is `worker restarted (previous elaboration did not stop)`.

  Three kinds of work explain CPU time (`StuckPoll.explained`): the elaboration (the reporter reports
  `busy` until the whole tree is done), a request in flight, and leancad's computations for solids of the
  present text. A computation goes on after the wait of its `#cad`, so an idle worker can have it, and a
  new worker would start the solid again from the start, after each edit below it. The worker counts the
  commands that still compute (`EngineStatus.computing`), those of the present text and those that are
  gone. As soon as one that is gone computes too, only a new worker ends that, and nothing is explained.

  The time of a poll belongs to all that ran since the poll before, so it counts only when nothing
  explained it at the start and at the end. The poll in which a long elaboration, a request or a solid
  ends has the CPU time of that work, and so has one in which an update went out or in which a
  computation that is gone ended by itself. An edit above a solid that is computed leaves the computation
  without a command of the present text, until the commands above are through and the new command asks
  for the solid (`cad-command.md`, "Cost"). The worker elaborates all that time, so no poll counts,
  however slow these commands are.
- **Scratchpad growth.** While a scratch evaluation is pending the worker is sampled every
  `IDEIL_SCRATCH_RSS_POLL_MS` (500) and replaced once it grew more than `IDEIL_SCRATCH_RSS_MB` (8192;
  `off` disables) over its RSS at the start. A scratch evaluation that times out also replaces the
  worker, because the evaluation keeps spinning otherwise.

### Failure and crash handling

At the end of a worker's output the reader waits up to `exitReportMs` (1000 ms) for the exit code and
the rest of stderr, then sets `lastError` to `worker exited (exit code N): <stderr tail>`, ends `busy` and
fails every pending request. The reason is the exit code only. The worker and the processes that the
document's code starts write to the same stderr, so no line there can be known to be the worker's: the
report quotes the lines as output, each cut to 200 characters. After an abort (exit code 134) a line of
Lean's stack overflow report stands for the tail, which a backtrace can fill (`exitReport`). Lean's report
of a deep recursion is one too: the exit report then says `Stack overflow detected` with Lean's words
(`overflowReport?`). Until that report the status is busy and states nothing finished, so a dead worker never
reads as idle and clean. A failed write (the pipe closed) sets `lastError` only if none is set and leaves the
report to the reader; the Lean runtime ignores SIGPIPE, so a write to a dead worker returns an error
instead of ending the parent.

The bridge (`Ideil/UI/EngineBridge/Poll.lean`) restarts a dead supervised or external engine once by
itself after `autoRestartDelayMs` (1000) and re-arms that only when the engine next states a finished
check; a worker that dies on every replay is therefore restarted once and then shown stopped with
`stopped again after its one automatic restart`. While the replacement checks the file the document
keeps the diagnostics it showed, the label says ` stale` and the message line says
`workerRestartedMessage`; the same holds when the watchdog replaced the worker. Shutdown
(`Supervised.shutdown`, `Client.stop`) sets `stopped` first (so neither the watchdog nor a pending
scratch evaluation respawns), sends `shutdown`, waits up to 2 s for the answer, detaches the connection
so the expected end is not reported as a crash, waits up to 2 s for the exit, then kills. A shut-down
engine starts no worker any more and reports `Supervised.stoppedError`, so its tab can never show ✓.

The editor's own crash path (the dirty buffer written to a recovery copy, the terminal restored) is in
`recovery-and-hot-exit.md`.

### The client core

`Ideil/Engine/Client.lean` holds what the supervised and external engines would otherwise do twice;
each keeps its transport and its document model. It is generic in the id type (`Nat` for the worker,
`RequestID` for LSP) and the answer type; differences are parameters, not flags (`request`'s `refuse?`,
`await`'s `onTimeout`, `kill`'s `signal`, `endOfOutput`'s deadline and report):

- frames: `lineFrame` (one JSON line), `lspFrame` and `readLspBody` (`Content-Length`, the body read as
  bytes; a header announcing more than `maxLspBodyBytes`, 256 MiB, throws before the body is read; a
  stream that ends inside a header ends the reading), `FrameReader` (header lines capped at 64 KiB);
- `Client`: id allocation, one promise per pending request, `await` with a timeout (the promise is
  removed, so a late `resolve` never reaches the caller), `failPending`, writes under one write lock,
  spawn generations, the 20-line stderr tail;
- `Link`: one child's generation, alive flag, exit code (set by one waiter task, the only caller of
  `wait`, because a second reap of the same child fails), end of stderr; `watchWrites` kills the child
  when one frame has waited `writeDeadlineMs` (10 s; the external engine, and the CAD worker's supervisor
  through `State.writeDeadlineMs?`). The blocked write then fails and frees the write lock if no other
  process holds the child's input. That holds for a CAD worker, which moves its pipes; the language
  server of the external engine is not IDEiL's program, and a process that it started can hold its input;
- `readLoop`, `background`, `stop` (orderly shutdown with bounded waits, the kill last), `exitReport`.

What differs is kept: the worker refuses a request to a dead child at once and has no cancellation; the
LSP client sends `$/cancelRequest` on a timeout and re-sends the document for recovery
(`engine-pool-and-lake.md`).

### Which worker runs: the shared-runtime worker and its fallback

`Ideil.Engine.SharedRuntime.workerCommand` chooses, in order:

1. the test build's `workerExe` hook (`IDEIL_WORKER_EXE`; the product reads none);
2. `IDEIL_WORKER_RUNTIME=builtin`: the built-in `ideil-engine`, no message (the user's way back);
3. not macOS, or no runtime pins recorded: the built-in engine;
4. the launcher and engine library beside the program (`findShared`) and the installed toolchain's
   runtime libraries matching the build (`check`): the **shared-runtime worker**, with the built-in
   engine as its fallback;
5. otherwise the built-in engine, with a message once per run (`fallbackMessage`: the toolchain and its
   folder, what was wrong, and that Lake's plugins are not loaded, so Verso documents and blueprints
   check slower).

The shared-runtime worker is started as

    ideil-engine-rt <toolchain>/lib/lean <bundle>/Contents/Frameworks/libideil_engine.dylib --serve …

`ideil-engine-rt` (`c/ideil_engine_rt.c`) is plain C linked against the system libraries only, with no
rpath. It refuses to run when any `DYLD_` variable is set (exit 70), loads `libleanshared.dylib`,
`libleanshared_1.dylib`, `libleanshared_2.dylib`, `libInit_shared.dylib` and `libLake_shared.dylib` from
the given folder by absolute path with `RTLD_GLOBAL`, then the engine library, and calls its exported
`ideil_engine_main` (`c/ideil_engine_entry.c`). The engine library (the lakefile's `ideil-engine-lib`)
is `ideil-engine`'s own objects linked as Lake links a plugin, with `@rpath/…` install names, which dyld
binds to the copies already loaded; the project's plugins bind to the same copies. The supervisor starts
the launcher with every `DYLD_` variable removed (`loaderEnv`). The worker knows it may hand plugins to
the import because the image that holds its Lean runtime is `libleanshared.dylib`
(`Ideil.Rt.runtimeIsShared`, `dladdr` in `c/ideil_rtcheck.c`); the built-in engine and the embedded
engine find their own executable there and leave the plugins out (`Embedded.hostsPlugins`,
`takePlugins`, `pluginsLeftOut` in `Ideil/Engine/Embedded/Plugins.lean`). Lean never unloads a plugin
and refuses to load one twice, so each is handed to the first import of a process only. The blueprint
site generator (`Ideil/Project/SiteGenerator.lean`) runs `libideil_vbp.dylib` through the same launcher
after the same check.

**The check.** `Ideil.Engine.SharedRuntime.buildPins` (`Ideil/Engine/RuntimePins.lean`) is a constant of
the program: the name, size and sha256 of the five libraries, computed by the `build_runtime_pins%` term
while the module is compiled, from the toolchain whose `lean` compiles it (the one Lake links the engine
library with); Lake recompiles the module when the toolchain changes. A copy of the hashes beside the
libraries would show nothing; a constant inside the signed app does. Before the first shared-runtime
worker of a run the supervisor compares sizes, and only when every size matches, each sha256
(`Ideil.Rt.sha256File`, CommonCrypto, 1 MiB blocks). The verdict is kept with each file's path, size and
modification time (`FileState`); a later engine stats the five files and reuses it while they are
unchanged. `ideil-engine --runtime-pins` prints the pins; the bundle's test compares them with
`BUILD-INPUTS.json` (`scripts/build-manifest.py`). The check guards against running the engine on
another build of the runtime (a locally built toolchain of the same version, a damaged download), whose
layout or symbols could differ in ways no message would explain.

**A launch that fails.** A shared-runtime worker whose launcher exits with `launchFailedCode` (70)
before it said `hello` is replaced, for the same document, by the built-in engine (`Supervised.Fallback`,
`switchToFallback`, `relaunchAfter`): the new worker starts only after the failed one's requests were
failed, so no answer of the new worker is lost, and `waitIdle` waits for it. The message names the
library and the loader's reason (`launchReason`), and the rest of the run uses the built-in engine
(`noteLaunchFailure`).

**Entitlements a notarized build would need.** The bundle is signed ad hoc. Under the hardened runtime,
`ideil-engine-rt` alone would need `com.apple.security.cs.disable-library-validation`, because it loads
the installed toolchain's libraries and the project's plugins, which are signed ad hoc by the linker on
the user's machine. It needs nothing else: no `DYLD_` variable is used, and Lean's interpreter
generates no machine code. Entitlements belong to an executable, not a library, which is one more reason
for a launcher of its own. The GUI app needs none of them: it only starts the worker as a child. The
built-in `ideil-engine` loads a project's `dynlibs` and would need the same entitlement to keep doing so.

### The `#eval` display and the IR interpreter

`Ideil.Engine.Embedded.interpDiags` runs in the reporter after a version is fully reported, never on the
UI thread. Lean's `#eval` elaborator keeps no auxiliary declaration in the command's environment, so each
`#eval t` is re-elaborated as `def _ideil_interp_eval : String := Std.Format.pretty (repr (t))` (or
`toString (t)` when there is no `Repr`), in the command state *before* the `#eval` (so `open`,
`namespace` and `variable` apply), with `Elab.async` off so the IR is in the resulting environment. Then
`Ideil.Rt.Interp.evalString` runs it with fuel 2,000,000 and depth 2000. If Lean printed an info message
with the same text on that line, its message is replaced by `interp: <value>`, so the prefix itself says
"IDEiL's interpreter computed exactly what Lean printed"; otherwise an `interp:` info diagnostic is added
on the `#eval` keyword. Anything that does not elaborate as a `String`, any interpreter error (an
unsupported extern, IO, out of fuel or depth) and any exception leaves Lean's output unchanged. The
display is off unless the editor turns on the process-global `Embedded.interpDisplay` (the worker gets
`--interp`); `IDEIL_INTERP=off` turns it off; `ideil-engine --diags` stays Lean's own output, so the
engine suite's comparison between engines is unaffected. Re-elaborating costs one small `def` per
`#eval` and adds no state.

`Ideil.Rt.Interp` (`Ideil/Rt/Interp/*.lean`) is a readable interpreter that agrees with Lean on pure
programs (`Value.lean` documents the representation):

- every unsigned scalar, `Bool`, `Char`, enumeration tag, scalar constructor and `Nat` is `Value.num n`;
  the primitive that produces a fixed-width value keeps it in range, so `box`/`unbox` are the identity;
  `Nat` is the toolchain's `Nat`;
- constructor objects are `Value.ctor tag objs scalars`, the scalar area a list of `(byteOffset, value)`
  with `lean.h`'s offset arithmetic on a 64-bit target; closures are `Value.pap`;
- `inc`/`dec` are no-ops and values are immutable: a destructive update rebinds the variable, which the
  IR only emits on unshared objects;
- a tail call returns to the caller's loop, so loops run in constant native stack; other calls count
  against `Config.maxDepth`, and every step against `Config.fuel`, so an interpreted program always ends;
- zero-parameter declarations are evaluated once and cached; `[init]` declarations are not run;
- the primitive table (`Prim.lean`) is consulted before a declaration's own IR; an extern not in it is
  `Error.unsupported`, never guessed. IR comes from `Lean.IR.findEnvDecl` on the elaborated environment.

### Kept engines always show their tab's text

The bridge keeps an engine per open tab (`engine-pool-and-lake.md`). These rules make what a kept tab
shows belong to the text it holds (`Ideil/UI/EngineBridge/Ops.lean`, `Poll.lean`):

- **A key read from the disk.** A document's key is its real path (`EngineBridge.docIdentity`, over
  `ConfigDir.canonicalPath`: symbolic links resolved; a path that does not exist keys as its nearest existing
  folder's real path plus the rest, so a file deleted outside IDEiL keeps its worker). `Shared.keys` holds
  what was last read; it is read again for every open tab every `Config.holdMs`, at every hand-over of a
  text, and at a save, a restart and a tab switch (`rekey`). Keeping a key for the life of its tab was the
  design before: a link on the tab's path given another target then went unnoticed, and the tab kept the
  marks of a file it no longer named. The active member is known by the key stored when it became active
  (`Shared.activeKey`); when the followed tab's path leads to another file than that engine opened, the tab
  is opened anew. Storing the key in the tab's `EditorDoc` was rejected: it would be a UI-core field
  written from the bridge, which only reads tabs.
- **Every hand-over recorded.** Every text handed to an engine (open, debounced edit, the edit that rides
  with a restart, the text sent on a return) is recorded beside it with the tab's `editGen`
  (`noteActive`, `DocMember.text`, `gen`). A hidden tab whose `editGen` moved (a reload from the disk, an
  edit not sent before the tab was left) has its text sent at once by the pool's upkeep (`sendHidden`), as
  VS Code sends every document change to the language server whatever editor is shown; the return still
  compares the full text.
- **Revocation.** `onRestart` (Ctrl-R and the end of Stop Trusting) runs `stopRefused`: every kept engine
  whose document trust now refuses stops, whatever tab is shown, and a build or served site of a refused
  folder is cancelled. The board made after it (`publish`, with trust asked for every tab) says
  `restricted` of every tab of the refused folder, the hidden ones too.
- **A change of engine kind** closes the document's member of the other kind (`closeOtherKinds`).
- **A Restart** on an active pooled engine that is no longer in the pool creates a new pooled engine
  rather than restarting one no rule of the pool reaches.
- **A late Lake answer's restart** resets the check bookkeeping as a switch does (`forgetCheck`).

### The JSON nesting cap

IDEiL reads JSON from projects and their build products (`.ilean` files, the Verso manifest and HTML
cache, the built site's prelude, the code-site and blueprint caches,
`lake-manifest.json`, Lake's `setup-file` answer). `Ideil.Core.JsonDepth.depthWithin`
(`Ideil/Core/JsonDepth.lean`) scans the bytes once before any parser runs, counting `[`/`{` up and
`]`/`}` down outside strings (escapes honoured), and stops at the first level past `maxDepth` (512).
`Ideil.Project.JsonCap.parse`, `parseBytes` and `parsePruned` (`Ideil/Project/JsonCap.lean`) put Lean's
parser behind it; a deeper text is refused with `JsonDepth.refusal` and each reader handles it as a
malformed file. The real files nest at most 10 deep (a Verso manifest) and 5 (an `.ilean` file).
`parsePruned` also builds only the object members a reader asks for, so a large manifest read for a few
fields costs little memory.

## Alternatives considered

- **Embedded as the default.** Rejected for memory (every re-import keeps its environment), for runaway
  `#eval` (no way to stop it in process) and for crashes (they take the editor down). The supervised
  engine keeps the same code and answers, and ending its process solves all three.
- **An import cache inside one process** (reuse an environment for an import list seen before): would
  need changes inside `Language.Lean.process`'s header step. Not done; a new process per import is what
  Lean's server does too.
- **An RSS threshold for the embedded engine**: depends on the project (Mathlib against `Init`) and would
  have to stop an in-process elaboration that cannot be cancelled reliably; the import count and the line
  count are predictable.
- **A share-of-a-core stuck rule** (at least 80 % of a core in two polls): never fires on a saturated
  machine, where the runaway thread gets a fraction of a core. **A progress-based rule** (no messages for
  N seconds while a request is pending) does not fit: the stuck worker has nothing pending; it reports
  the new version idle while the old thread spins.
- **Several documents in one worker**: an imported environment is never freed, and two documents with
  different imports cannot share one environment.
- **Finding the toolchain's runtime for the shared-runtime worker:**
  - an rpath to the toolchain in the worker puts the builder's home folder in a shipped binary and is
    the wrong folder for every other user;
  - `DYLD_LIBRARY_PATH` set by the supervisor would need the entitlement that lets the environment
    choose the loaded libraries, is inherited by everything the worker starts (checkers, `git`), and a
    search path finds whatever is there first instead of the file that was checked;
  - a copy of the runtime in the bundle adds 190 MB, makes IDEiL distribute the runtime library, and is
    not the installed toolchain's runtime that the project's plugins were built against;
  - a run-time folder of links named by a fixed rpath would have to live in a fixed absolute place
    outside the signed bundle, which another local user could fill first.
  The launcher that loads by absolute path, with the path an argument from the supervisor that has just
  checked those files, has none of these costs.
- **A writer task with a queue** instead of a write deadline: it would reorder `didClose` and `didOpen`
  of one document unless the queue also carried the UI thread's order; the deadline bounds every writer
  the same way.
- **Capturing the `#eval` IR from inside Lean's `#eval`** for the display: needs an elaborator change;
  re-elaborating one `def` does not.
- **An iterative JSON parser of IDEiL's own**: a parallel implementation of Lean's; a byte scan in front
  of Lean's parser is one pass and no second parser.

## Measurements

Where a figure below names no machine or no date, it was not recorded.

Each figure is as recorded, with its method. Loads are one-minute load averages.

**Repeated imports in the embedded engine** (macOS arm64, Lean 4.35.0). `B.lean` of a copy of
`tests/fixtures/lakeproj` without `.lake`, its import line alternately commented out and restored,
waiting for idle each time: RSS 132 MB at open, then 552, 925, 1336, 1710, 2121, 2494 MB after header
edits 1 to 6; four body edits after that left it at 2494 MB. Each header change adds about 0.4 GB (one
`Init` import); edits below the header add nothing.

**Snapshot memory per declaration in the embedded engine** (macOS, Apple Silicon, 24 GB, Lean 4.35.0).
Generated files (every fifth line `theorem tN : N + 1 = N+1 := rfl`, the others `def dN : Nat := N`),
RSS sampled every second until idle: 5,000 declarations 4.1 s and 0.98 GB peak; 10,000 declarations
5.1 s and 2.0 GB. About 200 KB per declaration, held by the snapshot tree that incrementality and goal
lookup need; this is the basis of the 10,000-line guard.

**Supervised against embedded over header cycles** (Apple Silicon). `ideil-engine --header-cycles 6` on
`tests/fixtures/lakeproj/Lakeproj/B.lean`: the supervised parent stayed at 49 MB every cycle, its worker
about 385 MB, with 6 distinct worker pids; the embedded engine grew 791 → 1196 → 1602 → 2007 → 2413 →
2818 MB. The engine suite's memory section requires the supervised parent below 400 MB with 6 pids.

**The stuck-worker rule** (Apple M2 Ultra, 24 cores, November 2026). `tests/engine/watchdog.sh` part 2
(`infinite_loop.lean` with its `#eval`, then the file without it, poll 1000 ms); "saturated" is 72 busy
`yes` processes (load 21.8). The share-of-a-core rule: quiet (load 14), worker at about 100 % of a core,
replaced 5.3 s after the update; saturated, about 30 % of a core, never replaced in 20 s. The CPU-time
rule: quiet, replaced after 5.7 s; saturated, after 7.0 s. False positives over 30–40 s of an idle worker
after real work: none in three runs; the worker's CPU time grew 760 → 770 ms in 32 s (quiet), 1040 →
1060 ms in 31 s (saturated), 700 → 720 ms in 41 s (saturated, after a Mathlib import and a `norm_num`).

**Idle cost of a worker** (Apple M2 Ultra). A worker with nothing to do used 0.01 s of user and 0.01 s of
system time in 30 s, with its 50 ms status poller and the priority loop running.

**A runaway `#eval` stopped by Restart** (pty test `test_supervised_runaway_eval_stopped_by_restart`):
after Ctrl-R replaced the worker, the CPU time of the whole process tree over 3 s was 0.01 s.

**The runtime check** (Apple M2 Ultra, November 2026, load 15–22). `ideil-engine --runtime-check` in
five processes: the first check 87.8, 88.7, 88.0, 91.3 and 89.1 ms; the kept verdict 0.0 ms each time.
Per tab after that: five `stat` calls.

**A blueprint chapter with Lake's plugins** (Apple M2 Ultra, November 2026, load 8.7–20.1).
`scripts/elab-parity.sh --runs 3` on `blueprint/RokickiBlueprint/PartialSums.lean` of a Rokicki project
copy, both `lean` columns given the chapter's 14 plugins; the engine column is the whole
`ideil-engine --engine supervised --diags` run, Lake's lookup included:

| Worker | `lean`, server options, plugins | engine | ratio (pairs) | engine user + sys | peak RSS lean / engine | diagnostics |
|---|---|---|---|---|---|---|
| shared-runtime | 7.44 s | 8.61 s | 1.16 (1.11) | 12.25 s | 3,357 / 3,363 MB | same, 0 errors |
| built-in | 7.75 s | 25.99 s | 3.35 (3.35) | 30.00 s | 3,359 / 3,360 MB | same, 0 errors |

The plugin fixture of the engine suite answers `#plug_mode` with `native 42` in the default worker.

**Worker memory against `lean` in server mode** (Apple M2 Ultra, load 13–45). `scripts/elab-parity.sh
--runs 3 --gate` on three files of a PrimeNumberTheoremAnd copy, the baseline `lean` with the server's
options (`-Dinternal.cmdlineSnapshots=false -DElab.inServer=true`) and the project's options: peak RSS
`Wiener.lean` 3,095 against 3,096 MB, `IEANTN/Erdos392.lean` 4,586 against 4,581 MB,
`IEANTN/ZetaAppendix.lean` 4,015 against 4,017 MB (ratio 1.00 each), with the same diagnostics. The same
gate with the shared-runtime worker gave ratios 0.99–1.00 (3,096, 4,583 and 4,013 MB). Sampled every
0.5 s until the run ended, the resident size once the file is checked equals the peak: nothing is
released after the check (the snapshots serve later requests) and nothing grows. Against plain `lean`
the worker is 1.34×, 1.12× and 1.40×: `-Dinternal.cmdlineSnapshots=false` alone takes `Wiener.lean`
from 2.30 to 2.90 GB, and `-DElab.inServer=true` to 3.09 GB.

## What is tested and what is proved

Tested:

- `tests/engine/run.sh`: every fixture of `tests/engine/fixtures/` in the embedded, supervised and
  external engines against `.expected` files, supervised against embedded directly; the worker crash
  (`worker-exit-on-goals` gives `worker exited (exit code 3)`), a missing worker, the header-cycle memory
  check, the plugin lane (`tests/fixtures/pluginproj`), the runtime lane against stand-in toolchains.
- `tests/engine/watchdog.sh`: the RSS rule with a faked figure (no respawn below the limit, one above,
  none inside the gap) and the stuck rule on a deleted runaway `#eval`.
- `LeanTests/LeftRunning.lean`: a solid that leancad computes after the wait of its command, in both
  engines (the count of the present and of the past commands, text typed around the solid, a restart,
  another import, another file and the end of trust), and the end of `ideil-engine` while a solid or an
  `#eval` runs.
- `LeanTests/Engine.lean` (`ideil-engine-test`): JSON round trips of every `Req`, `Resp` and `Notify`,
  `WireTokens`, `importKey`, `watchDecide`, `stuckStep`/`stuckDecide` (including a loop starved to 30 %
  of a core, an idle worker on a busy machine, and the end of an elaboration and of a solid).
- `LeanTests/EngineClient.lean`: the client core against an in-process fake peer, and what each
  out-of-process engine writes and reports against scripted fake children.
- `LeanTests/SharedRuntime.lean`: pins against the installed toolchain, the check's verdicts and when it
  is recomputed, the default worker, stand-in toolchains with a library missing or replaced, a launcher
  that cannot load the libraries.
- `LeanTests/LakeServerSetup.lean`: the worker's `--options` and `--plugin`, the Mach-O check.
- `LeanTests/EmbeddedRefusal.lean`, `LeanTests/KeptEngines.lean`, `LeanTests/JsonNesting.lean` (a text
  nested eight million levels deep is refused by each reader; one at the cap is read),
  `LeanTests/ProcSample.lean`, `LeanTests/WorkerStop.lean`, `LeanTests/EngineStartMessages.lean`,
  `LeanTests/HeaderDiags.lean`.
- `LeanTests/Interp.lean` (`ideil-interp-test`): the interpreter against `Lean.Environment.evalConst` on
  `tests/interp/corpus.lean`; it fails below 45 of 50 matches.
- `tests/pty/test_crash.py` (the `#eval` guard's `external` and default `warn` modes, the line guard, runaway `#eval` under embedded and
  supervised, a deleted runaway `#eval`, a solid that leancad never finishes and text typed around a slow
  solid under both, a stack overflow under supervised), `tests/pty/test_engine_ui.py`
  (`SupervisedEngineUI`, including a killed worker that recovers), `tests/pty/test_interp.py`,
  `tests/pty/test_kernel.py`, `tests/pty/test_stress.py` (a 60 s key and resize monkey on a small file;
  RSS must stay within three times its start; the history keeps up to 1000 steps across undo and redo.
  Each stack keeps up to 2,000,000 lines or its newest step alone if that step exceeds the budget), scenarios `tests/scenarios/46_supervised_default.txt`,
  `47_supervised_worker_crash.txt`, `embedded_stack_overflow_survives.txt`, and the GUI flows
  `tests/gui/worker_kill_check.txt`, `tests/gui/worker_kill_goals.txt`.

Proved: nothing in this note is proved in `proofs/`. The watchdog policy, the protocol's round trips and
the depth scan are pure functions checked by tests only.

## Known limits

- The embedded engine never returns the memory of an import; the import cap stops the growth at the cap,
  and the line and `#eval` guards are decided at open (or switch) from the text then: a file that grows
  past the line limit, or an `#eval` typed later, stays on the embedded engine.
- In the embedded engine a runaway `#eval`, or a solid that leancad does not finish, keeps a thread
  spinning until the process exits, and each Restart Engine starts one more beside it; the default
  `warn` says so, and names the supervised engine, which stops it by replacing the worker.
- The runtime check is not a security boundary: whoever can change the user's toolchain can change `lean`
  and `lake` too, and the window between the check and the launcher's `dlopen` is not closed.
- The shared-runtime worker exists on macOS only; elsewhere, and when the check fails, the built-in engine
  runs and precompiled packages are interpreted (slower, same diagnostics). On the built-in worker a file
  whose elaborators need a precompiled library's native code ends that worker; a crash inside a plugin
  ends the shared-runtime worker. In both cases only the worker ends.
- A worker that dies on every replay is restarted once, then stays stopped until Restart Engine.
- The engine label's memory total is the sum of the workers' resident sizes; pages they share (the
  mapped `.olean` files) count in each.
- The `#eval` display shows only values that elaborate as a `String` through `Repr` or `ToString` and use
  supported primitives; IO, `Task`, signed fixed-width integers, `Float32` and initialisers are not
  interpreted.
