# Engines per tab, Lake, and other toolchains

How the editor keeps engines for its open tabs, how it learns from Lake what an engine needs to
elaborate a project's file, which Lean runs for a project on another toolchain than IDEiL's, and how
IDEiL's elaboration compares with `lean`. The code:

- the document pool: `Ideil/Engine/Pool.lean` (pure decisions), carried out by the engine bridge in
  `Ideil/UI/EngineBridge/Ops.lean`, `Poll.lean` and `Types.lean`;
- the Lake lookup and its reuse: `Ideil/Project/Setup.lean`, `Ideil/Project/Engines.lean`,
  `Ideil/Project/Workspace.lean`, `Ideil/Project/ElanToolchain.lean`;
- the LSP client for other toolchains: `Ideil/Engine/External.lean`, `Ideil/Engine/Beam.lean`,
  `Ideil/Engine/External/Nav.lean`, `Ideil/Engine/External/Limits.lean`, over the client core in
  `Ideil/Engine/Client.lean`;
- the parity measurement: `scripts/elab-parity.sh`.

The worker process itself, the supervisor and the guards are in `engine-worker.md`; the Lean features
the engines serve are in `lean-features.md`; the trust gate in front of every engine start and every
Lake run is in `workspace-trust.md`.

## The problem

1. **Switching must not re-elaborate.** With one engine per editor, every switch to another file, every
   Go to Definition into the project and Back, elaborates the file again from its imports (tens of
   seconds on a Mathlib file). VS Code keeps a Lean file worker per open document.
2. **An engine needs Lake's answer.** IDEiL's own engines import from the header only; they must be
   given the `.olean` roots, shared libraries, plugins, options and source roots of the file's
   imports. Lean's server runs `lake setup-file` for every file it opens; on a Mathlib-sized project
   that is about two seconds of Lake's up-to-date check before the first line elaborates.
3. **Other toolchains.** IDEiL's own engines run the Lean 4.36.0 that IDEiL is built with and can import
   only that toolchain's `.olean` files. A project pinned to another Lean must still get diagnostics,
   goals, hovers and navigation, from that toolchain's own Lean, and never have Lake run under a
   toolchain other than its own.
4. **Parity.** Elaboration in IDEiL should cost what it costs in VS Code, which runs `lean` as the
   language server runs it.

## The design

### The document pool

`Ideil.Engine.Pool` is plain data, generic in the caller's state: members (an `Engine` under a key, the
caller's state, the level last sent), insertion that replaces, removal, `unheld` (members no open tab
holds), `levelChanges` (members whose parked level must change), `usage` and `totalMb` (memory, from
`Engine.memoryMb`), `covers`/`coversIn`, and `shutdownAll` (several engines shut down side by side,
bounded by a deadline). The functions decide; the bridge runs the engine calls they name.

`Sharing` says how an engine kind enters the pool (`EngineBridge.poolSharing`):

- `perDocument` for the supervised engine: one worker per document. Several documents in one worker
  are impossible: an imported environment is never freed, and two documents with different imports
  cannot share one.
- `perProject` for the external engine: one member per workspace root, because Lean's server keeps a
  worker per open file itself. The member is re-pointed at each of the project's documents (`openDoc`
  of a document it holds only makes it current), its documents stay open on the server until their
  tabs close (`Engine.closeDoc`), and it is shut down with the project's last tab. A document of a
  nested Lake project counts only for the innermost project's member (`coversIn`).
- none for the embedded engine: the search path is process-global, so one embedded engine follows the
  active tab.

The bridge keeps the pool in `Shared.pool` with a `DocMember` per engine: its kind, workspace root,
project (`ProjectInfo`), the text it holds and the tab's `editGen` at that text, the path the tab shows,
the documents a per-project member holds, and the document's view state (`Local`) when the tab was left.

- `openOp` creates an engine through the single start path `createEngine` (trust and the Lake lookup
  apply), wraps it with its record (`Guard.wrap`: what it says of its documents, emptied by every
  hand-over and shutdown) and adds it under its document's key (`docKey`: the file's real path, read from
  the disk again at every hand-over and on every round the tabs are held against the engines;
  `engine-worker.md` gives the rules). A tab opened through a symbolic link and one reached by Go to
  Definition through the resolved path are one tab and one worker.
- `switchOp` leaves the active pooled engine in the pool with its project and makes the new document's
  own member active, when the file is still in the project of that member. Nothing is elaborated: only a
  text that changed since the tab was left is sent.
- Each text goes to an engine with the place at which it was read (`DocText`), and the engine asks trust
  about both (`workspace-trust.md`, "The place of a text"). A hidden tab that trust refuses loses its own
  engine, or its document in a server; the other tabs keep theirs.
- `onDocSwitched` stores the left document's `Local` in its member; the next poll restores it
  (`restoreDoc`: versions, diagnostics, labels, project and check bookkeeping) and reads the engine
  afresh. `restoreKernel` brings back the kernel results only when the engine still holds the text
  they described; otherwise the verdict labels start over.
- `poolUpkeep` (every `upkeepMs`, 250 ms, never while an op is in flight) shuts down the engine of a
  document no tab holds (closing a tab stops its worker), closes the documents a per-project member no
  longer needs, sends each member its level, active while its document is the active tab of an editor
  group and parked otherwise (`Engine.setParked`), and sends hidden tabs their changed text
  (`sendHidden`).
- Every engine is shut down by `release` (`releaseDoc` lets one document of a per-project member go,
  `releaseAll` runs at quit). Nothing has to be told to the tabs: a tab's marks are derived from the
  record of the engine that holds its file (`publish`: whenever a record changed, and for the tabs that
  are not the followed one at the first poll one second after the last reading), and an engine that is gone has no record (`docs/design/proved-and-marks.md`, "The
  verdict lives with the engine").
- `poolMemory` reads the pool every `memoryPollMs` (2000) and sends `EngineUpdate.workers` when it
  changed. With several workers the engine label's tail is ` (pid N, K workers) rss=TM` (`poolDetail`);
  with one it stays ` (pid N) rss=NM`, so the status bar's fitting rules, which drop that tail first,
  apply unchanged. The GUI's hover on the engine item lists each worker (`Ideil/UI/EngineWorkers.lean`),
  and *Lean: Show Engine Workers* puts the list on the message line in both shells.
- After a Lake build, a hidden member whose last check failed at the imports (an error on line 1, or
  the project's import warning) is marked to restart, which runs when its tab is shown again
  (`markRestartAfterBuild`, `needsRestartAfterBuild`); a build does not start every kept worker's
  elaboration at once.
- `onQuit` shuts every kept engine down side by side and kills every remaining descendant.

The rules follow VS Code: a tab's worker starts the first time the tab is shown in a group (not when a
session restores a tab in the background); "shown" is the active tab of each editor group, so a split
keeps two active workers; nothing stops or evicts a worker to save memory. Parking (lower scheduling
priority) is the only thing a hidden tab's worker loses. Memory grows with the open tabs, and the status
bar shows it.

### Lake as a subprocess

IDEiL runs the `lake` program (`lake --no-build setup-file`, `lake env printenv`, `lake build`); it does
not link Lake:

- a project can pin another toolchain, and only that toolchain's Lake can load its lakefile and manifest;
- loading a `lakefile.lean` elaborates it and `lake build` runs arbitrary build code: a crash or hang
  there must not take down the editor;
- linking Lake would add a large dependency to every IDEiL executable.

Workspace detection is IDEiL's own (`Ideil.Project.find?`): walk up from the file to the nearest folder
with `lakefile.lean` or `lakefile.toml`, read `lean-toolchain` there (with `Ideil.Rt.IO.readControl`: a
regular file, never through a link, without blocking, bounded, because this runs before the folder is
trusted). `engineWorkspace?` resolves a path package of an enclosing workspace to that workspace.
The walk follows the physical path of the folder that holds the file, so a file has one workspace
whatever path leads to its folder, and only a symbolic link to a file belongs to the folder that holds
the link. Where the place decides (a folder of sources in no project, a package behind a link), the
walk follows the path as it is spelled (`project-settings.md`, "The document of a setup"). The pool keys
a document by its physical path, so a kept engine whose workspace is not that of the path being shown is
closed, not used again. A server for a whole project counts as used while a tab holds a document that it
has open, also one outside the project's folder. The workspace's folder keeps the spelling of the file's path when that path goes through it
(`spelledIn`), for the messages and the file tree. Two workspaces are equal when
their folders have one physical path (`Workspace.realRoot`) and their lakefile and toolchain agree:
`/tmp/p` and `/private/tmp/p` are one workspace.

**The lookup** (`Ideil.Project.computeFull`): `lake --no-build setup-file <file>` and one `lake env
printenv`, in parallel once the workspace has a manifest. Only the first writer needs an extra
`lake env printenv` to create that file. All commands of the lookup share a deadline and run under
the trust permit. No Lake runs while dependencies are missing or the toolchain cannot be used.
What is asked, how the answer is read, cached and reused across a project's files (the project record),
and what a file without an answer may show are described once, in `project-settings.md`.

What the answer carries goes to the engine as Lean's file worker uses it: the roots, `dynlibs`
(`--dynlib`), `plugins` (`--plugin`, loaded only by a process that can host them, `engine-worker.md`),
and `options` (the lakefile's `leanOptions` for the file's package and library, `--options`), which the
engine merges as `FileWorker.setupImports` does. When a build finishes and the file had the "not built"
warning or an error on line 1, the bridge restarts its engine so the new `.olean` files are imported.
The lookup makes the engine. An engine asks Lake again before each import that leads to the CAD library,
because what the lookup found can be out of date by then (`project-settings.md`, "The question before an
import of `CadView`").

### Reusing the lookup across a project's files

The first lookup in a workspace fills its project record; a later file of the same project starts from
it, and a file that was open before starts from the answer kept for it. Lake is asked about the file
itself behind the engine, which is replaced once when the late answer needs it
(`project-settings.md`, "The project record"). Until that answer arrives the engine item carries
` [awaiting Lake]` (`EngineRun.awaitingLake`), and a file Lake gave no answer for shows
` [no project settings]` (`EngineRun.noProject`). Whether a precompiled project's files may start from the record depends on the
engine: `servePrecompiled := !hostsPlugins` (`createSupervised`, `createEmbedded`), so the built-in
worker and the embedded engine do, and the shared-runtime worker, which loads plugins, takes the full
lookup for each of them.

### Toolchains and routes

Opening the app, editing, saving and recovery do not require a Lean installation. At a tab open
or switch, a route that needs IDEiL's own toolchain (including a loose file) needs a usable
`bin/lean` and the matching version in the header of `lib/lean/Init.olean`. Otherwise the tab gets
the no-engine state and a reason. A foreign installation can still serve its project. The explicit
`LEAN_SYSROOT` selects one installation even if it is incomplete. Without it, the search uses
the pinned elan directory, then a direct installation from an absolute `PATH` entry. It resolves
links and reads a bounded header. Asking a candidate for its prefix could run a toolchain manager
and start an installation. A launcher alone is insufficient and the search starts no program.
The engine rechecks its cached root on use, after checking for an explicit override. An elan
manager or hard link to its proxy cannot supply Lean or Lake. A link from the proxy directory to
a direct installation leaves that installation usable. This test of availability does not
authenticate programs or replace the runtime and checker pins.

`Ideil.Project.route` decides which Lean serves a workspace's files, from its `lean-toolchain`
(`Route`, `routeOf`):

- `own` (IDEiL's 4.36.0, or no toolchain named): IDEiL's engines, supervised by default; the external
  engine, when chosen, runs IDEiL's own `lean --server` by full path (`ownLean`).
- `beam` (a toolchain other than IDEiL's, of 4.36 or newer, whose folder has lean-beam's plugin: a
  release candidate of 4.36.0 such as 4.36.0-rc2, a later release, a nightly): that toolchain's
  `lean --server --plugin=<toolchain>/lib/lean-beam/libbeam_Beam_LSP.dylib -Dexperimental.module=true`
  (`Beam.serverArgs`). A toolchain whose name has no version (a nightly, a linked toolchain) gets Beam
  when its folder carries the plugin; one older than 4.36 gets the plain server.
- `plain` (any other installed toolchain): that toolchain's `lean --server`.
- `missing` (a `lean-toolchain` naming a toolchain that is not installed, or one that is empty,
  malformed or not read): IDEiL's own `lean`, started in `/`, outside the project, with a warning;
  imports from the project are not found and nothing of it is built.
- `unresolved` (no `lean-toolchain`, and elan names no toolchain for the folder or one that is not
  installed): nothing starts (`engine: - (no toolchain)`, one message).

The editor's guard gives every project on another toolchain the external engine; the route then
chooses between Beam and the plain server. IDEiL never installs a toolchain.

Lean 4.36.0 itself ships lean-beam, but it is IDEiL's own toolchain, so its projects take `own` and IDEiL's
engines, which answer everything Beam adds and the re-check besides. Loading the plugin into the external
engine of the `own` route (the engine a file too long for the others gets) was set aside: that engine is
the fallback for IDEiL's own toolchain, and its requests are the plain server's. A project on 4.35.0, the
release before, is an ordinary other toolchain on the `plain` route; the engine suite keeps a lane for it
(`oldtc435`) beside 4.34.1, 4.8.0 and 4.3.0, and the Beam lane runs on 4.36.0-rc2 (`beam436`).

**Lake never runs under another toolchain than the project's.** Lean's file worker runs `lake
setup-file` with the `lake` beside it when a lakefile is in the server's working directory, so the server
runs in the project root only on the project's own toolchain (`own`, `beam`, `plain`) and only when no
dependency is missing (`serverCwd`); otherwise in `/`. Every server and Lake process gets
`toolchainEnv`: `LEAN_SYSROOT` set to the toolchain's root, and `LEAN_WORKER_PATH`, `LAKE`, `LAKE_HOME`,
`LAKE_OVERRIDE_LEAN`, `LEAN`, `LEAN_GITHASH`, `LEAN_PATH`, `LEAN_SRC_PATH` unset, so nothing inherited
from IDEiL's environment points it at another toolchain. On `beam` and `plain` the server also gets
Lake's `LEAN_PATH` and `LEAN_SRC_PATH` from `lake env printenv`, as `lake serve` gives them to the
server under VS Code. The server and Lake run by absolute path. For IDEiL's release, project
setup and builds (including F7) use the same validated root as the engine. A different release
uses `$ELAN_HOME/toolchains/<name with / → -- and : → --->` (`toolchainDir?`), always one path
component (proved, below).

**A project without `lean-toolchain`** takes the toolchain elan would use for its folder, as `lake build`
in a terminal and VS Code do (`ElanToolchain.forDir`): `ELAN_TOOLCHAIN`, then from the folder up an
override in elan's settings or a `lean-toolchain` file, then `default_toolchain`. A name without origin
is `leanprover/lean4`'s unless a toolchain folder of that exact name exists (a linked toolchain). IDEiL
only reads elan's settings file and its `toolchains/` folder; it never runs `elan` (which may go to the
network for a channel), so a channel (`stable`, `beta`, `nightly`) is its newest installed release.
`Workspace.find?` fills `toolchain?` from this and records `Workspace.origin`, so the route, the builds
and the Lake lookups all follow it. A loose file outside any workspace uses IDEiL's own toolchain by full
path, never elan's default.

### The LSP client for other toolchains

`Ideil.Engine.External` is IDEiL's LSP client for Lean's language server, as VS Code's Lean extension
uses it. lean-beam is that same server with a plugin, so both routes share the client and differ only in
the server's arguments and in the requests Beam adds (`Beam.extend`, `lean-features.md`). Its parts:

- **Start.** By full path, in the directory `serverCwd` gives, through `Ideil.Rt.Permit.spawn` (the
  trust permit; the crash-port reset of IDEiL's children). `initialize` (no widgets) and
  `initialized`; the server's own requests (`client/registerCapability`, `workspace/*/refresh`) are
  answered with `null`, and one that arrives before `initialized` is answered right after it is sent.
- **Documents.** `didOpen`, full-text `didChange`, `didClose`. Each open document keeps its own
  diagnostics (folded with `publishDiagnostics`), progress (`$/lean/fileProgress`) and the texts of its
  last eight versions, against which each late message's UTF-16 positions are converted. Versions on the
  wire are the engine's own counter (`State.nextVersion`), so a re-send for recovery never collides with
  the editor's next version.
- **Requests** (`call`, `callDoc`) each have a deadline, after which they are cancelled with
  `$/cancelRequest`; error answers keep their LSP code (`Reply.error`); `contentModified` is retried
  once on the current version; a request to a server that is not running is refused at once.
  `waitIdle` is `textDocument/waitForDiagnostics {uri, version}`, which the server answers only after
  every diagnostic of that version was sent; goals are `$/lean/plainGoal`, falling back to
  `$/lean/plainTermGoal`; the outline is `textDocument/documentSymbol`.
- **Progress.** The reader recognises a `$/lean/fileProgress` frame from its bytes without parsing
  (`fastProgressBytes?`) and drops busy ones within `progressEveryMs` (100 ms) of the last handled one;
  the newest dropped one is kept for `status`, and the final one is always read.
- **Recovery after a killed file worker.** A request made with `recover := true` (goals, the position
  requests) that reaches its deadline re-sends its document as a new version with the same text
  (`resend`, at most every `recoverEveryMs`, 2 s, per document); the server starts a new worker for it.
  Restarting the whole server was rejected: it would end every other open document's worker.
- **A worker that stops.** The server reports a stopped file worker with one `fatalError` progress; the
  same report is sent when the file's imports could not be built (the worker stays alive) and when the
  worker exited, and the report itself does not say which. So the document becomes `Stop.probing`
  (requests answer nothing at once, the status is busy) and the engine asks the worker
  (`probeStopped`: `textDocument/waitForDiagnostics` with a `stopProbeMs`, 2 s, deadline). An alive
  worker answers: the document is `Stop.stopped` until its next edit, with one note
  (`Limits.workerCrashed`), `waitIdle` returns, and the bridge shows `✗ stopped` and the infoview note
  `stoppedGoalsNote`. A dead one does not answer: the document is sent again as a new version
  (`sendAgain`), once per text within `crashLoopMs` (60 s); a second crash in that time stops it
  (`Limits.workerCrashLoop`). A report for an older version than the one last sent is ignored. A
  build (which restarts the engine after an import error) or Restart Engine starts a stopped document
  again.
- **Blame.** A request that was pending when its own document's worker crashed is a strike against
  that (document, method); two strikes for the same text switch the feature off for that document until
  it is edited, closed or the engine restarts (`crashOff`, `crashStrikes`, `Nav.blameCrash`,
  `Limits.crashedOn`). A timeout never blames, and a crash of another document never does; so an
  automatic request does not crash a worker over and over, and a feature is never switched off for a
  crash it did not cause.
- **A missing method.** A request answered "method not found" (`-32601`) switches its feature off for
  that server (`State.off`, `Nav.switchOff`) with one note naming the feature, the server and the
  request (`Limits.serverLacks`); later requests throw `Limits.unavailable` with the same message at
  once. The bridge shows the message for an explicit request and nothing for an automatic one, and
  answers empty so nothing waits. A side request that only adds to an answer (`completionItem/resolve`,
  `codeAction/resolve`) is dropped silently. A capability check on the `initialize` answer was
  rejected: a server need not list everything it answers, and an absent key would switch off a feature
  the server has.
- **Writes with a deadline.** `Client.Link.watchWrites` kills the server when one frame has waited
  `writeDeadlineMs` (10 s); the blocked write then fails at once and frees the write lock, and the exit
  is reported (`stoppedReadingNote`). The quit kills a server whose frame is still being written instead
  of an orderly shutdown through a full pipe.
- **Memory** is the resident size of the server's whole process tree, from one `/bin/ps -ax` per sample
  (`treeRssKb`, at most every 3 s).
- **Exit.** A server that exits answers every pending and later request at once, its exit is the engine
  error (`lean --server exited (exit code N): <stderr tail>`, after waiting up to 500 ms for the exit
  code), and the bridge restarts it once.

**Words.** Every message about a project on another toolchain is worded in `Limits.lean` and names the
project's Lean version: what the server lacks (`serverLacks`), what needs a project on Lean 4.36.0
(`needsOwnEngine` for the features only IDEiL's own engines have: the kernel replay, Verify, declaration
status, the Comparator audit, hover in the goals, goal spans), what needs lean-beam (`needsBeam`: the
scratchpad, structured goals), the status tag after the engine item (`routeTag`: ` [v4.34.1 · Lean
server]`, ` [v4.36.0-rc2 · lean-beam]`, ` [v4.99.0 not installed]`), the check item
(`checkLabel`), the banner shown once per project and run (`banner`,
`Shared.bannerShown`), and the two no-toolchain messages. The UI core cannot import the engine layer, so
the bridge hands it the active engine's refusals (`EngineUpdate.engineRefusals`, worded by
`Limits.ownEngineRefusals`) instead of the UI core reading the engine label's text.

### Elaboration parity with `lean`

`scripts/elab-parity.sh` measures against `lean` *as the language server runs it*, because that is what
VS Code does: `lake env lean -Dinternal.cmdlineSnapshots=false -DElab.inServer=true` plus the project's
own options (the `options` of `lake --no-build setup-file`'s answer, as `-D` arguments). That is the
baseline of every ratio and of `--gate`; plain `lake env lean` with the project's options is the second
column. The project's options belong in the baseline because Lean's file worker elaborates with them, as
IDEiL's engines do: without them the baseline would elaborate a different file (with
`warn.sorry = false` set by a project, plain `lean` reports `sorry` warnings VS Code does not show).
Runs are interleaved pairs; the script reports medians, the median of pairwise ratios, user and system
time, peak RSS and diagnostic positions. `--gate` holds wall time within 1.1×, RSS within 1.1×, user +
system within 1.3×, and the same diagnostics at the same positions.

What the engine needs that plain `lean` does not do:

- **Server-mode snapshots.** `internal.cmdlineSnapshots`, on in `lean` only, drops each command's syntax,
  parser state and full elaboration state, and the per-tactic snapshots. The server keeps them, because
  an edit inside a proof re-elaborates from that tactic and goals, hover and references are answered from
  them. IDEiL keeps them for the same reasons; against VS Code that is parity, against plain `lean` it is
  the price of incremental re-elaboration.
- **`Elab.inServer`**, which makes the elaborator log `goalsAccomplished` per theorem (the "proof
  complete" mark of the declaration status) and import with the server's rules. Dropping it and deciding
  "proof complete" from each declaration's diagnostics and `sorry` markers would change `#eval` and
  initializer rules in `module` files; not done.
- **The Lake lookup** per worker start; the project record puts it behind the engine for later files.
- **`Elab.async`** is on, as in the server and `lean`; with it off the engine used one thread and was
  about 3× slower on the large files. The single-threaded order is kept behind `IDEIL_ELAB_ASYNC=0`.
  With asynchronous elaboration the reporter meets messages in an order that depends on scheduling; the
  engine sorts by position, then message, so the order is never visible, and the reporter's walk waits on
  every child, so `done` still means every task of the version finished. With it on, a kernel error is
  reported on the declaration, as `lean` and `lean --server` report it.
- **One code action per unused variable.** With asynchronous elaboration the linter's hint also reaches
  the toolchain's `Try this` provider; IDEiL keeps its own "Prefix unused variable" action and drops the
  identical edit (`sameAsUnusedFix`).

Worker start (`ideil-engine --version`: 20 ms), the reporter, the 50 ms status poller and the pipe (the
CLI parent used 0.08 s of CPU for a whole run) are below the measurement noise. Both processes start
Lean's task manager with its default size and map, rather than read, the `.olean` files.

## Alternatives considered

- **Keying supervised workers by project**: the same import problem as several documents in one worker.
- **An eviction policy** (least recently used, a memory budget): nothing stops a worker to save memory;
  the status bar shows the memory instead.
- **Keeping snapshots on disk and re-elaborating faster on return**: keeping the process is the reference
  behaviour (VS Code).
- **Clearing a dead worker's diagnostics, or keeping them only until the new worker's first push**: the
  first push holds only the commands checked so far, so the list would shrink and grow again; keeping
  them until the new worker is idle shows one consistent list (` stale`, `engine-worker.md`).
- **Linking Lake** for workspace loading and `setup-file`: see "Lake as a subprocess".
- **Passing the whole per-module artifact map of `setup-file` to the import**: only the modules that the
  search path does not surely lead to go there with their files (`SetupResult.importArts`).
- **Starting a precompiled project's later files from the record and relying on the restart**: measured
  slower for blueprint chapters and briefly wrong (`project-settings.md`, Measurements). A finer rule,
  starting from the record
  unless the file's library is one whose files listed plugins, would give a project's math files the
  quick start without touching its chapters; not built.
- **A lookup cache on disk**, or `lake env printenv` first with `setup-file` in the background for every
  file: the in-process record gives later files the quick start without a disk format to keep valid.
- **lean-beam's CLI or MCP server** as the engine: both read the file on disk only and offer no
  completion; an editor must answer on the buffer as typed. The plugin inside Lean's server, spoken to
  over LSP, is what VS Code does.
- **A separate Beam engine beside the external one**: two clients would duplicate the framing, documents,
  deadlines and recovery for one set of arguments.
- **Spawning the server through `lake serve` or `lake env lean --server`**: leaves a `lake` parent (about
  55 MB) alive for the server's lifetime and makes the signalled child not the server; one `lake env
  printenv` gives the same environment.
- **One document at a time on the server** (`didClose` on every switch): every switch back would
  re-elaborate from the imports.
- **The editor's version numbers on the wire**: a recovery re-send needs a version the editor's next edit
  never reuses.
- **Judging a stopped worker by its diagnostics** (an import error on line 1 means alive): the order of
  the diagnostics and the report varies, and a file with an error on line 1 killed mid-check would never
  recover. **Always re-sending once** would run `lake setup-file` again for an alive import failure.
- **Running `elan show` or `elan which lean`** to resolve a folder's toolchain: it runs elan, which may go
  to the network.
- **The external engine's messages in a pure module under `Ideil/Core/`**: it would split the wording over
  two layers; the bridge passing refusals keeps one place.

## Measurements

Loads are one-minute load averages on a 24-core machine; ratios are IDEiL over the baseline.

**Elaboration against `lean` in server mode** (Apple M2 Ultra, 24 cores, 64 GB, load 13–45).
`scripts/elab-parity.sh --runs 3 --gate` on a PrimeNumberTheoremAnd copy (toolchain 4.35.0), baseline
`lean` with the server's and the project's options:

| File | baseline wall | engine wall | ratio (pairs) | user + sys ratio | RSS ratio | diagnostics |
|---|---|---|---|---|---|---|
| `Wiener.lean` | 12.80 s | 13.46 s | 1.05 (1.07) | 0.98 | 1.00 | same, 0 errors |
| `IEANTN/Erdos392.lean` | 31.55 s | 27.86 s | 0.88 (0.77) | 1.26 | 1.00 | same, 0 errors |
| `IEANTN/ZetaAppendix.lean` | 28.06 s | 21.91 s | 0.78 (0.78) | 0.82 | 1.00 | same, 16 errors |

Every per-file gate check passed in that run. Two more runs of the same gate, one with the built-in
worker and one with the shared-runtime worker (load 9.9–31.0), did not pass its wall bound of 1.10 on
every file: wall ratios (pairs) 0.87 (1.10) and 1.12 (1.40) on `Wiener.lean`, 0.95 (0.93)
and 1.11 (0.96) on `Erdos392.lean`, 1.36 (1.36) and 0.98 (0.97) on `ZetaAppendix.lean`; RSS ratios
0.99–1.00 throughout; the same diagnostics. The wall ratios moved both ways with the load on both sides
(single `lean` runs ranged from 22.9 to 54.7 s on one file in the same stretch); the same objects run on
both workers, only the runtime's linkage differs.

**Where the gap to plain `lean` was** (Apple M2 Ultra, November 2026, `Wiener.lean`, 4,391 lines;
medians of three locked runs for the `lean` variants at load 8–10, five pairs for the engine at load
5.6–6.9; `/usr/bin/time -l`):

| Run | wall | user | sys | RSS |
|---|---|---|---|---|
| `lake env lean` | 8.69 s | 33.8 s | 5.5 s | 2.30 GB |
| `lean -Dinternal.cmdlineSnapshots=false` | 10.16 s | 37.1 s | 7.7 s | 2.90 GB |
| `lean -DElab.inServer=true` | 9.59 s | 34.9 s | 6.1 s | 2.48 GB |
| `lean` with both | 10.46 s | 37.1 s | 8.7 s | 3.09 GB |
| engine, `Elab.async` off | 30.39 s | 33.0 s (user + sys) | — | 3.07 GB |
| engine, `Elab.async` on | 11.80 s | 39.4 s | 13.7 s | 3.09 GB |

Against plain `lean` without the project's options, the three large files took 2.3–3.5× with
`Elab.async` off and 1.25 / 1.23 / 0.99–1.15 with it on (pair
ratios 1.10 / 1.23 / 0.98–1.15) over two campaigns, with the diagnostics at the same positions as
`lean`'s in every run; `ZetaConj.lean` (74 lines) 4.23 s against 2.99 s (1.41), the rest of a small
file's gap being the fixed cost of a worker start. In the same measurement `lake --no-build setup-file`
took 1.9 s wall (1.4 s user, 2.6 s system) and `lake env printenv LEAN_SRC_PATH` 1.0 s; run side by side
instead of one after the other, the lookup went from 2.9 s to 1.9 s. Ten runs each of `--diags`,
`--decl-status` and `--symbols` on four fixtures with `Elab.async` on gave one output per query.

**A blueprint chapter with and without plugins**: measured in `engine-worker.md`;
the built-in worker takes 3.35× `lean`'s time with plugins, the shared-runtime worker 1.16×, with the
same diagnostics (none). Without plugins `lean` itself took 22.7–25.9 s on that chapter against 6.7–7.9
s with them: the packages' elaborators run interpreted.

**Later files of a project, and the start rule for precompiled projects**: measured in
`project-settings.md` (a later file's engine starts in 20–43 ms from the project record against 5–60 s
with a full lookup each; a blueprint chapter's quick start is restarted and costs more than it saves).

**The external engine on the Beam fixture** (Apple M2 Ultra, load 12.5–15.6).
`scripts/elab-parity.sh --kind external --server` on a copy of `tests/fixtures/beam436` (Lean
4.36.0-rc2), baseline `leansrv` with Beam's plugin arguments too:

| File | `lean` | `leansrv` | IDEiL | ratio | diagnostics |
|---|---|---|---|---|---|
| `Uses.lean` (12 lines, 5 runs) | 0.28 s | 0.24 s | 0.53 s | 2.21 | same |
| `Broken.lean` (5 runs) | 0.23 s | 0.23 s | 0.51 s | 2.22 | same (2 errors) |
| `Big.lean` (900 lines made for the run, 3 runs) | 1.60 s | 1.75 s | 2.13 s | 1.22 | same |

On a quarter-second file the ratio is the server mode's fixed start (a second `lean` process, its file
worker's own `lake setup-file`, 0.14 s alone, the handshake), which any LSP client pays: a raw 40-line
session with the same server (initialize, didOpen, waitForDiagnostics, shutdown) took a median of 0.56 s
on `Uses.lean`, IDEiL 0.58 s in the same stretch.

**What each server answers** (single runs of `ideil-engine-test --external-nav`,
`LeanTests/ExternalNav.lean`, at load 10–28): on 4.36.0-rc2 with Beam, 4.34.1 and 4.8.0, hover (1–4 ms),
definition into another file (2–10 ms), references in other files, completion with types (536–646 ms),
rename, semantic tokens and code actions were all answered; structured goals with removed marks, `Try
exact? here` and the scratchpad on Beam only.

## What is tested and what is proved

Tested:

- `LeanTests/DocumentPool.lean`: the pool's decisions, `poolDetail`, `restoreDoc`, the worker list; with
  real supervised workers on two files, the first file's worker kept and parked while the second is shown,
  Back reaching the same process within 1 s without elaborating again, closing a tab stopping its worker,
  a killed worker's document keeping its diagnostics marked ` stale` until the replacement has checked it.
- `LeanTests/KeptEngines.lean`: the text a kept engine holds after reloads and unsent edits, a key that
  survives deletion and renaming, Stop Trusting stopping kept workers.
- `LeanTests/LakeReuse.lean`: the record, its invalidation by each watched file, `merge`, `lateVerdict`,
  `parseEnvDump`, `lakefilePrecompiles`, and a fast start against a stand-in `lake` whose `setup-file`
  is held. `LeanTests/LakeServerSetup.lean` and `LeanTests/NotBuiltImports.lean`: options, plugins, the
  "not built" message early and late. `LeanTests/LookupPermit.lean`: Lake runs under the trust permit.
- `LeanTests/ExternalEngine.lean`: framing, the routing table, Beam's structured goals, the handshake
  order, open documents, no server in a restricted folder. `LeanTests/ExternalProbe.lean` (the engine
  suite's lanes `beam436`, `oldtclsp`, `oldtc48` in `tests/engine/run.sh`): diagnostics, goals, a killed
  file worker recovered, the server killed and restarted, shutdown, one server for two files through the
  bridge. `LeanTests/ExternalNav.lean`: the navigation conversions and a fake server without hover.
  `LeanTests/OtherToolchains.lean`: the messages, elan's toolchain with three scratch elan homes, crash
  blame against a fake server. `LeanTests/WorkerStop.lean`: stopped documents, a server that stops reading,
  the process-tree memory. `LeanTests/ProjectToolchain.lean`, `LeanTests/ToolchainSources.lean`,
  `LeanTests/TermToolchain.lean`.
- `tests/engine/run.sh` lanes `lakeproj`, `nested`, `lakerule` (Lake never runs under another toolchain; a
  project on a toolchain that is not installed is checked outside the project), `lookup`, `plugins`.
- `tests/pty/test_other_toolchains.py`, `tests/pty/test_project.py`, `tests/scenarios/45_nav_external.txt`,
  the GUI flow `tests/gui/bad_toolchain.txt`.
- `scripts/elab-parity.sh --gate` is the parity measurement; it is run by hand, not by a gate.

Proved (`proofs/IdeilProofs/Project/Workspace.lean`):

- `IdeilProofs.Project.Workspace.toolchainDir_one_component`: the folder under `toolchains/` that a
  `lean-toolchain` text names is not empty, not `.` or `..`, and holds no `/` and no NUL, so
  `toolchains/<d>/bin` names a folder directly under `toolchains/` (as a path: links there are not
  considered);
- `IdeilProofs.Project.Workspace.parseToolchain_no_dot`: an accepted toolchain name never starts with `.`.

Nothing else here is proved; the pool's decisions and `lateVerdict` are pure and tested only.

## Known limits

- A kept worker that dies while its tab is hidden is noticed, and restarted, when the tab is shown again.
- After a build, a hidden tab whose imports had failed restarts only when it is shown again.
- Memory grows with the open tabs; nothing evicts a worker. The total counts pages the workers share in
  each worker.
- The record and the per-file answers live in the app's process only: the first file of each project
  pays the full lookup in every run.
- A precompiled project's files take the full lookup on the shared-runtime worker, its math files
  included.
- A channel default (`stable`) is the newest *installed* release; elan online would first install a newer
  one if it exists, so the two can differ until it is installed.
- On the external engine the features only IDEiL's own engines have (`needsOwnEngine`) are unavailable,
  and the scratchpad and structured goals need lean-beam. Rename edits only the open file there, as with
  IDEiL's own engines.
- The parity ratios were measured on a shared machine; wall-time ratios moved with the load by more than
  the 1.1× bound, RSS ratios did not.
