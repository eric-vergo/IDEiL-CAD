/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import VersoManual
import Manual.Meta
import Ideil.UI.EngineBridge.Types
import Ideil.UI.EngineBridge.Poll
import Ideil.UI.EngineBridge.Ops
import Ideil.Engine
import Ideil.Engine.Types
import Ideil.Engine.Client
import Ideil.Engine.Protocol
import Ideil.Engine.Embedded
import Ideil.Engine.Embedded.Requests
import Ideil.Engine.Embedded.Goals
import Ideil.Engine.Embedded.GoTo
import Ideil.Engine.Embedded.Tokens
import Ideil.Engine.Embedded.Completion
import Ideil.Engine.Embedded.Status
import Ideil.Engine.Embedded.Spans
import Ideil.Engine.Embedded.GoalHover
import Ideil.Engine.Embedded.CodeActions
import Ideil.Engine.External
import Ideil.Engine.Beam
import Ideil.Engine.External.Nav
import Ideil.Engine.Supervised
import Ideil.Engine.SharedRuntime
import Ideil.Engine.RuntimePins
import Ideil.Engine.Pool
import Ideil.Engine.Worker
import Ideil.Engine.CadAnswer
import Ideil.Engine.CadPrepared
import Ideil.Engine.Embedded.CadHost
import Ideil.Engine.SrcPath
import Ideil.Project.Engines

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open IdeilManual

#doc (Manual) "The Engines" =>
%%%
tag := "arch-engine"
htmlSplit := .never
%%%

An *engine* is what runs Lean for IDEiL. It elaborates one document and answers questions about it.
These are about diagnostics, goals, hovers, definitions, completions, semantic tokens and the
outline. Others are about references and renames, declaration status, code actions and re-checks.

{api}`Ideil.Engine` defines one interface for this and three implementations of it. The editor
speaks only to the interface. The three implementations are different in where Lean runs:

: Embedded ({api}`Ideil.Engine.Embedded`)

  In the process of IDEiL, through the incremental elaboration API of the toolchain. This engine
  gives the fastest and the most complete answers, because it can look at the elaborated
  environment directly. The cost is that Lean shares the memory of the editor.

: Supervised ({api}`Ideil.Engine.Supervised`, {api}`Ideil.Engine.Worker`)

  The embedded engine in a child process, `ideil-engine --serve`, controlled through a line-based
  JSON protocol. It gives the same answers as the embedded engine, but IDEiL can get its memory back
  when it ends the process. This is the default of IDEiL.

: External ({api}`Ideil.Engine.External`, {api}`Ideil.Engine.Beam`)

  The language server of the toolchain of the project, `lean --server`, controlled through LSP as VS
  Code controls it. On a toolchain of 4.36 or newer that has the plugin of lean-beam, it runs with
  that plugin. On all other toolchains, it runs plain. It answers diagnostics, goals, the outline,
  hovers, definition, references, completion, rename, code actions and semantic tokens.

  Structured goals and the scratchpad are only available with Beam. It has no second checker and no
  declaration marks. It runs the server of the toolchain of the project, so it is the engine for
  projects on a Lean version other than the version of IDEiL.

```
                ┌────────────── Engine ──────────────┐
  editor ─────▶ │ openDoc · update · status · diags  │
  (UI thread)   │ goalsAt · hoverAt · … · shutdown   │
                └───┬────────────┬────────────┬──────┘
                    │            │            │
                Embedded     Supervised    External
              (in process)       │            │
                           JSON lines     LSP over
                            on a pipe      a pipe
                                 │            │
                       ideil-engine      lean --server
                        --serve
```

# The Interface
%%%
tag := "arch-engine-interface"
%%%

{name}`Ideil.Engine.Engine` is a structure of `IO` functions. It is a record of closures over the
state of the implementation, not a type class. Thus the editor can hold one engine, and replace it
by a different one while it runs (Restart, a change of engine). It can also wrap it in tests. Its
contract, stated in {api}`Ideil.Engine.Types`, is what makes an editor that uses it responsive:

* *One document.* {name}`Ideil.Engine.Engine.openDoc` opens (or replaces) the document.
  {name}`Ideil.Engine.Engine.update` replaces all of its text under an increasing version.
  {name}`Ideil.Engine.Engine.refresh` does the same and checks each command again (a file loaded
  again from the disk). The
  editor keeps one supervised engine, and thus one worker, for each open tab
  ({ref "arch-engine-pool"}[A Worker per Open Document]). A tab switch makes the engine of that tab
  the active engine, and does not elaborate the file again. The embedded engine (one for each
  process) and the external server of a project are shared, and follow the document that is shown.
* *Mutations never block on elaboration.* `openDoc`, `update` and `refresh` give the text and
  return. Elaboration runs in background tasks. These two functions only read state and never
  wait:
  * {name}`Ideil.Engine.Engine.status`: busy, how far elaboration got, the last error, a label for
    the status bar, a one-shot note.
  * {name}`Ideil.Engine.Engine.diagnostics`: the latest diagnostics, which can be partial while the
    engine is busy.
* *Finished is said, never inferred.*
  {name Ideil.Engine.EngineStatus.finished}`EngineStatus.finished`
  is the version whose check the running engine states as finished:
  * The embedded engine states it at the end of a reporter that walked the full tree of that
    version.
  * The supervised engine states it from what its live worker pushed for the version that it last
    received. Each mutation, start, kill and end of the worker clears it.
  * The external engine states it from the progress or the answer of the server for the current
    version.

  `busy = false` alone means nothing. A worker whose output ended and whose exit is not reported
  yet, or a worker that just started, has finished nothing. The editor shows a file as checked only
  on this statement.
* *You can ask about the inputs.* {name}`Ideil.Engine.Engine.inputs` tells if the built files
  that the current check imported are still the files on disk. For each module, these are the
  parts that the import of Lean reads ({name}`Ideil.Engine.Embedded.importParts`): the `.olean`,
  the `.olean.server` and `.olean.private` of a `module` file, and the compiled code. It does not
  look at the library of the toolchain itself. The folder of a file decides this, by whole path
  components, not the name of its module ({name}`Ideil.Engine.Embedded.inToolchainLib`): a module
  of the project under `Lean` or `Std` is an input. The folder must hold the file both as the path
  is spelled and as its real path, with its links and `..` parts resolved. A path that leads out of
  the library is an input, and so is a path whose real path the engine cannot find. It compares by
  modification time and size, as they were when the header was imported
  ({name}`Ideil.Engine.InputsState`). The engine process
  makes one `stat` for each file, and makes the list one time for each import. A file written
  while the import ran counts as changed. The native libraries of the project that the process
  loaded are inputs too. The process keeps the stamp of each library from before the load
  ({name}`Ideil.Engine.Embedded.loadedLibs`). In these cases, the engine answers `incomplete`
  with the reason: it did not read the header, or a library changed after the load. The editor
  then shows no tick for the check.

  If the imports of a header did not load, the list holds what the engine looked for, each file as
  absent. When such a file comes into view, it counts as changed
  ({name}`Ideil.Engine.Embedded.listLookedFor`). Thus IDEiL sees a build that still wrote the
  imports when the build is complete. The external engine does not track the inputs.
* *Queries block at most for a timeout.* {name}`Ideil.Engine.Engine.goalsAt`, `hoverAt`,
  `definitionAt`, `completionsAt` and the other queries wait at most for the goal timeout of the
  engine. This timeout is five seconds by default. When it passes, they answer a default, `none` or
  an empty array. Thus a slow answer is a missing answer, never a frozen window.
* *Threads.* More than one background task can call queries at the same time. Mutations must come
  from one thread. A new version cancels the queries that still run on the old version.
* *Positions* are {name}`Ideil.Engine.Pos`: 0-based lines and 0-based *codepoint* columns, as in
  all of IDEiL. The engines convert to and from UTF-8 offsets and the UTF-16 units of the LSP at
  their boundary ({name}`Ideil.Engine.Pos.toLsp`, {name}`Ideil.Engine.Pos.ofLsp`). They normalize
  `\r\n` to `\n` before they elaborate.

Each field other than the core eight has a default that answers "unsupported". Thus an engine
implements what it can, and the editor continues with less. The external engine answers each field
for which the language server of Lean has a request
({ref "arch-engine-external-nav"}[Navigation over the Language Server]).

Some features only the engines of IDEiL have: declaration status, audits, re-checks, verification,
goal hovers and goal spans. These use the environments and info trees of the elaborator in the
process of IDEiL. For a different project, they tell you that they need a project on Lean 4.36.0.

The answer types are {name}`Ideil.Engine.Diagnostic`, {name}`Ideil.Engine.StructuredGoals`,
{name}`Ideil.Engine.HoverInfo`, {name}`Ideil.Engine.Location`, {name}`Ideil.Engine.Completions`,
{name}`Ideil.Engine.Tokens`, {name}`Ideil.Engine.Symbol`, {name}`Ideil.Engine.DeclStatuses`,
{name}`Ideil.Engine.CodeAction` and others. They are plain data with JSON instances. Because of
this, the supervised engine can send them over a pipe without change.

# The Embedded Engine
%%%
tag := "arch-engine-embedded"
%%%

The embedded engine elaborates with `Lean.Language.Lean.process`, wrapped in the incremental
processor of the toolchain. Thus an edit elaborates again only from the first changed command. The
engine uses again the snapshots of the unchanged prefix. When the `import` lines are unchanged, it
also uses the imported environment again.

Each version gets a *reporter*. This is a background task that walks the tree of elaboration
snapshots in order and waits on each snapshot. It changes the messages of each snapshot into
diagnostics with the same toolchain code that the language server uses. `status` and
`diagnostics` only read what the reporter filled in.

Elaboration is asynchronous (`Elab.async`), as in the language server and in `lean`. Proofs and
kernel checks run as tasks on all cores. Thus the snapshot tree gets children whose messages arrive
out of source order. The engine sorts the diagnostics by position before anyone reads them.
`IDEIL_ELAB_ASYNC=0` gives the single-threaded order back.

A version that uses the header again reports the messages of the header again
({name Ideil.Engine.Embedded.headerAgain}`Embedded.headerAgain`). Thus the warning of a deprecated
import stays after an edit below the header.

A process does one import at a time. Lean runs the initializers of the imported modules only while a
flag of the process permits it, and the end of each import clears this flag. A restart of the engine
does not end an import that runs. Thus the import of the new engine waits for its turn
({name Ideil.Engine.Embedded.takeImportTurn}`Embedded.takeImportTurn`). An engine that you close
while it waits imports nothing.

{file}`scripts/elab-parity.sh` measures the elaboration of a file against `lean`, run as the
language server runs it, which is what VS Code does. This is `lake env lean` with the options of
the server (`-Dinternal.cmdlineSnapshots=false -DElab.inServer=true`) and the options of the
project. It is the baseline of the gate of the script. The script also reports plain `lean` next
to it.

The requests of the editor run the request handlers of the toolchain in process
({api}`Ideil.Engine.Embedded.Requests`). Each request gets a new request context over the current
snapshot and a cancellation token. A new version cancels the requests that still run, and they then
answer `none`. Where the handlers of the toolchain do not give what an editor needs, the engine has
its own code, each part in its own module:

: Goals (`Embedded.Goals`, `Embedded.Spans`, `Embedded.GoalHover`)

  Structured goals: hypotheses and targets printed at the width of the infoview, with marks on what
  is new or gone after the tactic. For each printed type, the engine also gives the spans of its
  subterms, read from the tags of the delaborator. Thus IDEiL can answer a hover over a subterm of
  a goal lazily, on request, with its type, docstring and definition.

: Navigation (`Embedded.GoTo`)

  Go to definition, references, rename and the outline. The engine finds the source files of
  definitions through the source roots of the project ({ref "arch-project-workspace"}[Workspaces and
  Lake]). It does not use the lookup of the toolchain. That lookup searches next to the running
  executable, and loses each toolchain target when that executable is IDEiL.

: Completion and tokens (`Embedded.Completion`, `Embedded.Tokens`)

  Completion ranks items by how well they match what is typed, because the server sets no ranking
  of its own. It resolves the first few items for their types. The engine decodes semantic tokens
  from the delta encoding of the LSP into codepoint tokens for the lexer overlay
  ({ref "arch-lang-lex"}[the Lean lexer]). The two features use the finished prefix of a file that
  still elaborates, and never wait.

: Declaration status (`Embedded.Status`)

  For each declaration, worst first, one of these: pending, an error, a `sorry`, a warning,
  accomplished or ok. Accomplished means that the proof has the goals-accomplished mark of Lean.
  Also its axioms, and the verdict of the re-check when a re-check ran. The engine walks the command
  chain without blocking. A command counts as finished only when its full subtree of tasks is
  finished. The engine classifies each finished command one time for each version.

: Code actions (`Embedded.CodeActions`)

  Each registered provider: "Try this" of core, `#guard_msgs`, and the providers of Mathlib and
  Batteries through the environment. Also the fix of IDEiL for unused variables. The engine
  normalizes each action to codepoint edits of this document. An action that touches a different
  file stays in the list, marked unavailable.

The embedded engine is also where `#eval` results meet the IR interpreter of IDEiL
({ref "arch-rt-interp"}[The IR Interpreter]). One limit is on purpose. In the process of the editor,
IDEiL refuses a scratchpad command that runs code (`#eval`, `run_cmd`, `#cad`, …). The reason is
that IDEiL cannot stop such an evaluation there, or stop it from making the memory of the editor
grow. The
supervised engine runs such a command in the worker.

For the same reason, the embedded engine of the editor refuses some files. These are files whose
imports bring precompiled libraries that it cannot load in the process of IDEiL. It tells you that
the supervised engine checks that file. The embedded engine of the editor is in use with
`IDEIL_ENGINE=embedded`, or as the fallback when the supervised worker cannot start.

# Starting in a Lake Project
%%%
tag := "arch-engine-start"
%%%

The embedded and supervised engines do not ask Lake for their setup. They get the `.olean` roots,
the shared libraries and the source roots when they start
({ref "arch-project-workspace"}[Workspaces and Lake]). They ask Lake only before they import the CAD
library (below). The server of Lean runs the full
`lake setup-file` for each file that it opens, and keeps nothing between files. On a project of
the size of Mathlib, this is about two seconds before the first line elaborates. Most of this time
is Lake, which checks that each import is up to date. IDEiL pays this cost one time for each
project:

: The first file of a project

  The full lookup ({name}`Ideil.Project.searchPath`). This is `lake --no-build setup-file` for the
  file and one `lake env printenv`. Its `LEAN_PATH` (the library directory of each
  package) and `LEAN_SRC_PATH` fill the record of the project
  ({name}`Ideil.Project.ProjectRecord`). The commands can run in parallel once Lake has
  written the manifest. If the manifest is missing, one request runs `lake env printenv`
  to create it. IDEiL discards this first answer. It compares the settings after the write
  with those when both commands end. A change prevents reuse of the answers. The wait
  for the writer and all commands of the lookup share one time limit.

: A later file of the same project

  {name}`Ideil.Project.startSetup` returns the project-wide path of the record immediately, and the
  engine starts from it. The `setup-file` of the file then runs behind it at utility class
  ({name}`Ideil.Project.checkFile`, kept in {name}`Ideil.Project.ProjectInfo.check?`). When it
  answers, {name}`Ideil.Project.lateVerdict` decides:

  * The same roots and no library that the engine does not have: nothing visible occurs.
  * Imports not built: the usual warning comes into view, late. It names the module and the
    command that builds it.
  * Different roots or a shared library: the bridge replaces the engine one time with the setup of
    the file, which is now kept. The message line tells why. IDEiL drops the answers of the
    replaced engine, as on a tab switch. Thus no diagnostic from the quick start stays on the
    screen.

: A file that was open before

  The answer of Lake for the file is kept while the settings of the project and the header of the
  file are the same. The engine starts from it immediately. Lake is asked after the import (below):
  the source of an import can be edited and not built since then. Until Lake answers, the file has
  no dash and no tick.

: A running engine that changes to a different file

  A tab switch in one workspace keeps the engine (the `switchOp` of the bridge), whose setup is the
  setup of the first file. {name}`Ideil.Project.ProjectInfo.recheck` asks Lake about the new file
  and judges the answer in the same way.

: Each import that an engine made

  No mark rests on an answer from before the import. The source of an import can be edited and not
  built since then, or a build can write its files between the answer and the import. So the bridge
  asks Lake again when the engine finished the first check after an import, with the header of that
  import (`recheckProject`). An engine imports when it is created, when it starts again, and when
  it gets a text with another header. A new comment or empty line above the imports is enough. The
  engine gives each import a number
  ({name Ideil.Engine.EngineStatus.imported?}`EngineStatus.imported?`), and the bridge keeps the
  number of the import that it asked about. An edit below the header asks nothing. The marks wait
  for this answer, so this question runs in the ordinary scheduling class: on a busy machine, the
  utility class makes Lake many times slower. Its limit is
  {name}`Ideil.Project.behindLimitMs`, for both questions of a file with a `module` header
  together. After it, the tab shows `L?`, and the message says that Restart Engine asks again.

: An import that leads to the CAD library

  A number of the library depends on each module behind the header, and a module can become old at
  any time. Thus the engine asks Lake before each such import
  ({name}`Ideil.Project.confirmImport`): the first one, one after an edit of the header or a
  restart, and one in a new worker. The question is about the header that the engine is going to
  import. If Lake does not take a module as up to date, or if the settings of the project are not
  those of the engine, the engine does not import the library. The message in the file gives the
  reason. The bridge asks again when something changes
  ({name}`Ideil.UI.EngineBridge.importRetry`). No other file has this question.

The engine uses the other parts of the answer of `setup-file` as the file worker of Lean uses
them:

* Its `options` become the options of the elaboration, under `Elab.async` and `Elab.inServer`
  ({name}`Ideil.Engine.Embedded.elabOpts`). These are the `leanOptions` of the lakefile for the
  package and the library of the file. Examples are `autoImplicit`, `warn.sorry` and the linter set
  of Mathlib. A later file starts with the options of the record. A late answer with different
  options restarts its engine.
* Until that answer arrives, the editor shows the file as in the check, with no positive mark
  ({name Ideil.UI.EngineRun.awaitingLake}`EngineRun.awaitingLake`). Each time that Lake gives no
  answer for a file, the editor shows the results of the engine as found without the settings of
  the project ({name Ideil.UI.EngineRun.noProject}`EngineRun.noProject`). In this case, the
  `ideil-engine`
  program exits with 3 and gives no verdict in its kernel modes.
* Its `plugins` are the shared libraries of precompiled packages. A Verso blueprint chapter imports
  fourteen of them. The import gets each plugin one time for each process, when the process can
  load them ({name}`Ideil.Engine.Embedded.hostsPlugins`, in {api}`Ideil.Engine.Embedded.Plugins`).
* Its `importArts` name the files of each imported module. With the artifact cache of Lake on, a
  module that Lake takes from the cache has its files only in the cache. IDEiL keeps these modules
  ({name}`Ideil.Project.SetupResult.importArts`). The import reads their files, as the server of
  Lean does. The worker reads them from its standard input before the first request, because they
  can be too long for a command line. A restart of such an engine asks Lake again, because a new
  build puts new files in the cache. IDEiL does not keep such an answer for the next time that the
  file opens ({name}`Ideil.Project.SetupResult.keeps`).

A plugin is linked against the shared Lean runtime of the toolchain, `libleanshared.dylib`. Thus
only a process that runs on that runtime can load it. The default worker of the supervised engine
does this ({ref "arch-engine-shared-runtime"}[The Shared-Runtime Worker]). The built-in
`ideil-engine` and the embedded engine hold the runtime statically, as each Lake executable on
macOS does. They elaborate such a file with those packages interpreted from their `.olean` files.
The diagnostics are the same as those of the server of Lean, in about three times its time on a
blueprint chapter.

A project can have precompiled libraries. This is so if a lakefile of the workspace sets
`precompileModules` to on or declares an `extern_lib`. It is also so if the answer for a file listed
shared libraries or plugins. Such a project starts a later file from the record only when the engine
cannot load plugins. In that case, a file elaborates the same way with or without its own answer.

An engine that loads plugins uses the full lookup for the files of such a project. A quick start
does not have the plugins and, for a blueprint chapter, the Lake options of the library. It then
shows incorrect diagnostics until its late answer restarts it. It also saves nothing on the chapters
that it restarts. This was measured on the Rokicki blueprint: the restart costs each chapter more
than the quick start saves on a math file.

The Lake runs of the lookup use four threads ({name}`Ideil.Project.lookupThreads`), unless
`LEAN_NUM_THREADS` is set. Assume one thread for each core, on an import graph of the size of
Mathlib.
Then the up-to-date check of Lake can use tens of seconds of system time. This time goes to the
locks of
the kernel on file metadata, when other programs use the disk at the same time.

The record and the answers for each file are only in the process of the app. Their key is the
workspace root. They stay valid while the settings files of the project
({name}`Ideil.Project.settingsScan`) keep their modification times, sizes and texts.
A finished build forgets them ({name}`Ideil.Project.invalidate`). Each path that runs Lake here
starts behind the workspace-trust check of `createEngine` and `openOp`. Thus a folder in
restricted mode runs no Lake and gets no record.

# The Supervised Engine and Its Worker
%%%
tag := "arch-engine-supervised"
%%%

Lean never frees an imported environment in a process. Thus each new import adds the full
environment again: a change of `import` lines, a restart, a second file. For Mathlib, this is
gigabytes. An embedded engine in a long editing session grows without a limit.

The supervised engine solves this. It runs the embedded engine in a child process, and *replaces the
process* each time that it must import again. This occurs on a restart, on an `openDoc` after the
first, and on an `update` whose import header is different
({name}`Ideil.Engine.Protocol.importKey`). The comparison uses the words of the header, and ignores
comments and layout. A new worker gets the current document at its current version. Thus, for the
editor, a respawn looks like a slow update.

The worker (`ideil-engine --serve`, {name}`Ideil.Engine.Worker.serve`) reads one request on each
line of standard input:

* Mutations run inline on the reader thread, in order.
* Queries run on dedicated threads. Thus a slow goal request never delays an update.
* Each line that the worker writes goes out under one lock.
* A poller pushes `status` and `diagnostics` every 50 ms when they change. While the worker is
  busy, it pushes diagnostics at most ten times a second.
* The same push runs, forced, immediately before each response. Thus the answer to `waitIdle`
  always comes after the final diagnostics.
* The end of standard input (the parent stopped) ends the worker.

The worker cuts the text of a message before it goes on the wire, in diagnostics pushes and in the
answers of the scratchpad:

* It cuts each message to {name}`Ideil.Engine.Worker.msgMaxBytes` (256 KiB), keeps its tail
  (`msgTailBytes`), and adds a line `… [n more bytes of this message not shown: N in all]`.
* It cuts one push to {name}`Ideil.Engine.Worker.pushMaxBytes` (2 MiB).

The parent cuts a line that still gets to its cap (16 MiB) there. The diagnostics of the file then
show {name}`Ideil.Engine.Supervised.lostMessagesDiag`, so that no message is lost without a trace.
The busy state that the line held ends with it (`busy` and the progress line cleared).

## The Shared-Runtime Worker
%%%
tag := "arch-engine-shared-runtime"
%%%

{name}`Ideil.Engine.SharedRuntime.workerCommand` selects the worker that a supervised engine
starts. By default, it is the engine of IDEiL on the shared runtime of the installed Lean
toolchain. Thus the worker can load the plugins of Lake as the server of Lean loads them:

```
  ideil-engine-rt  <toolchain>/lib/lean  …/libideil_engine.dylib  --serve …
     │ dlopen by absolute path: libleanshared, _1, _2, libInit_shared, libLake_shared
     │ dlopen: libideil_engine.dylib (its @rpath/… references bind to those copies)
     └ ideil_engine_main → the engine's main; plugins later bind to the same copies
```

`ideil-engine-rt` ({file}`c/ideil_engine_rt.c`) is a small C program. It is linked only against the
libraries of the system, with no rpath. The supervisor gives it the library folder of the toolchain
and the engine library. Thus no path of a user is built into anything that IDEiL supplies.

`libideil_engine.dylib` is the objects of `ideil-engine` linked as Lake links a plugin (the
`ideil-engine-lib` of the lakefile). It has `@rpath` install names and an exported entry
({file}`c/ideil_engine_entry.c`). A worker knows that it can load plugins, because the image that
holds its Lean runtime is `libleanshared.dylib` ({name}`Ideil.Rt.runtimeIsShared`).

Before the first such worker, the supervisor checks the five runtime libraries of the toolchain. It
compares them with the sizes and sha256 that the build of IDEiL recorded
({name}`Ideil.Engine.SharedRuntime.buildPins`). This is a constant calculated while
{api}`Ideil.Engine.RuntimePins` is compiled, from the toolchain that compiles it. The check reads
the sizes first. It calculates the hashes (about 0.09 s for all five) only when each size matches
({name}`Ideil.Engine.SharedRuntime.verify`).

IDEiL keeps the verdict for the process with the path, size and modification time of each file
({name}`Ideil.Engine.SharedRuntime.check`). A later engine reads the metadata of the five files and
uses the verdict again. Thus a new tab costs nothing more.

The engine runs the built-in `ideil-engine` instead in these cases:

* A library is missing or is different.
* The launcher and the engine library are not next to the running program.

The first engine of the run then shows the message one time. The message gives the toolchain and
its folder and what was incorrect. It also says that the plugins of Lake are not loaded, so files
that import precompiled packages check more slowly.

Assume that the launcher of a shared-runtime worker exits with
{name}`Ideil.Engine.SharedRuntime.launchFailedCode` before the worker said `hello`. An example is a
library that passed the check but does not load. Then the built-in engine replaces the worker for
its document ({name}`Ideil.Engine.Supervised.Fallback`), and the remaining part of the run uses the
built-in engine. The message names the file of the library and the reason of the loader
({name}`Ideil.Engine.SharedRuntime.launchReason`).

The loads of the launcher read no `DYLD_` variable. IDEiL starts the launcher with each `DYLD_`
variable removed from its environment ({name}`Ideil.Engine.SharedRuntime.loaderEnv`). The launcher
itself refuses to run when one is set (exit status 70).

The blueprint site generator loads the generator library in the same way, and IDEiL starts it in the
same way. `IDEIL_WORKER_RUNTIME=builtin` selects the built-in engine from the start. In the test
build, {env}`IDEIL_WORKER_EXE` names a worker program of your own. The product ignores it.

The code of a plugin runs in the worker. A crash in it ends only the worker of that document. The
supervised engine replaces that worker, as it replaces each worker that stopped. The document keeps
its diagnostics ({ref "arch-engine-pool"}[A Worker per Document]).

## The Protocol
%%%
tag := "arch-engine-protocol"
%%%

{api}`Ideil.Engine.Protocol` is the wire format: one compact JSON object on each line.

```
  parent → worker   {"id": n, "req": <Req>}
  worker → parent   {"id": n, "resp": <Resp>}
                    {"notify": <Notify>}
                      (status, diagnostics, hello)
```

Each field of `Engine` is one constructor of {name}`Ideil.Engine.Protocol.Req`, and one constructor
of {name}`Ideil.Engine.Protocol.Resp` answers it. To add a field to the interface, add one
constructor of each, one case in the worker and one line in the supervised engine. On the wire,
semantic tokens are a flat array of numbers ({name}`Ideil.Engine.Protocol.WireTokens`), about five
times smaller than objects.

The parent never requests status and diagnostics. The worker pushes them. Each push holds `seq`,
the number of mutations that the worker applied when it read the state. The parent drops pushes
older than its own last mutation. Thus a stale "not busy" can never replace the "busy" that the
parent set when it sent an update.

Before it reads a request, each worker moves the two pipes of the protocol from descriptors 0 and 1
to descriptors that no child process gets ({name}`Ideil.Engine.Worker.protocolFds`). Then
descriptor 0 reads `/dev/null` and descriptor 1 writes to stderr. Thus a process that the code of a
document starts with the default streams reads an empty input and writes to the stderr of the
worker. It does not get the pipes, also when it continues after the worker ends. The parent reports
the end of the worker with its reason, and the tab shows the stopped mark, while that process runs.
The text that the process writes does not reach the messages and the goals of the document. Only
native code of the folder can give the pipes to a child process.

## Scheduling
%%%
tag := "arch-engine-qos"
%%%

The worker runs its threads at the priority of user-initiated. This is above the default class of
the work of other programs, for example a concurrent build of a different project. The supervised
engine can park the worker. `Engine.setParked true` lowers its threads to the priority of utility
(SIGUSR1), and `false` raises them again.

The engine keeps the choice, and sends it after the worker said `hello`, because before that the
signal ends the worker. Thus a worker replaced while it is parked starts parked. See
{ref "arch-rt-qos"}[Scheduling Classes and Crash Ports].

## Memory and the Watchdog
%%%
tag := "arch-engine-watchdog"
%%%

A watchdog thread samples the resident memory and CPU time of the worker every few seconds
({ref "arch-rt-proc"}[Processes]). Its policy is a pure function,
{name}`Ideil.Engine.Supervised.watchDecide`. Thus the tests check it on samples that they make. The
watchdog compares a worker with its own *baseline*. This is the memory at which the worker settled
after its first elaboration that followed an import. An import of Mathlib alone takes several
gigabytes.

The watchdog replaces an idle worker with no open request in these cases:

* It grew more than `growthMb` (2 GB) past the baseline.
* It is above a hard cap (60 % of the memory of the machine by default).

The watchdog does not count against a worker what an elaboration or a request added while it ran.
The first idle sample after work measures the reference again. It never replaces a worker in a
grace period after a spawn, and it replaces a worker at most one time a minute.

```lean (name := engineWatchEx)
open Ideil.Engine.Supervised in
#eval
  let cfg : WatchCfg := { hardMb := 14000 }
  let s : WatchSample :=
    { nowMs := 90000, rssMb := 3000, idle := true }
  [watchDecide cfg s,
   watchDecide cfg { s with baseline? := some 3000 },
   watchDecide cfg { s with baseline? := some 3000,
                            rssMb := 5500 },
   watchDecide cfg { s with baseline? := some 3000,
                            rssMb := 5500, idle := false }]
```

```leanOutput engineWatchEx (whitespace := Lean.Elab.Tactic.GuardMsgs.WhitespaceMode.lax)
[Ideil.Engine.Supervised.WatchAct.setBaseline 3000,
 Ideil.Engine.Supervised.WatchAct.none,
 Ideil.Engine.Supervised.WatchAct.kill 5500 3000,
 Ideil.Engine.Supervised.WatchAct.none]
```

The same poll replaces a worker that reports itself idle but continued to use CPU after an update
({name}`Ideil.Engine.Supervised.stuckDecide`). An interpreted loop in a deleted `#eval` never checks
for cancellation, and the only way to stop it is to end the process. The rule adds CPU time, not a
share of a core. Thus it still finds a loop that a loaded machine starves. An idle worker uses
almost no CPU, for any load of the machine, so its total never grows.

leancad can continue to compute a solid after its `#cad` stopped waiting. The worker counts these
computations ({name}`Ideil.Engine.Computing`). While one of them is for a solid of the present text,
the rule does not replace the worker, because a new worker would start the same computation again.
When such a computation ends, the engine elaborates the same text again from that `#cad` on
({name}`Ideil.Engine.Embedded.cutFrom?`). Thus the number comes by itself.
This also applies when you type around the solid: the computation goes on for the new text, and
leancad computes the solid one time. When the text no longer has the solid, the rule replaces the
worker.

During a scratchpad evaluation, the watchdog samples the worker more frequently. It replaces the
worker when it grows by more than a cap (8 GB by default). Each replacement leaves a one-line note
in the status, so that the user knows why an answer took longer. The thresholds are environment
variables ({env}`IDEIL_WORKER_GROWTH_MB`, {env}`IDEIL_WORKER_MAX_RSS_MB`,
{env}`IDEIL_WORKER_RSS_POLL_MS`, {env}`IDEIL_SCRATCH_RSS_MB`, …). The
{ref "env-worker"}[environment variables] chapter of the User Guide lists them.

## Failure
%%%
tag := "arch-engine-failure"
%%%

The status reports a worker that stops one time
(`worker exited (exit code N): <the last lines of its stderr>`). Its pending requests answer their
defaults immediately. The engine refuses a request to a stopped worker without a wait for its
timeout. Restart starts a new worker.

Between the end of the output and that report, the status is busy and states nothing finished. The
reader waits up to a second for the exit code and the remaining part of the stderr. Thus a stopped
worker never reads as idle and clean. The bridge restarts a stopped worker one time by itself. It
arms this again only when an engine states a finished check. Thus a worker that stops each time is
restarted one time and then shown stopped.

If a worker does not say `hello` in ten seconds, IDEiL shows it as not responding. The note tells
which case it is:

* A worker that used no CPU after it started waits for something. On macOS, this is usually a
  permission prompt.
* A worker that used CPU still starts on a busy machine.

If, after 10 s, IDEiL still creates the engine itself because the lookup of Lake
(`lake setup-file`) did not answer, the status detail is `(waiting for Lake's lookup)`. The message
tells this. A lookup that goes past its limit of ten minutes ends with a warning that names Restart
Engine. This command creates the engine with a new lookup. One operation on an engine runs at a
time, so a restart and a switch to a different tab wait for this creation. A restart ends its lookup
immediately, and a switch ends it when it took more than 10 s
({name Ideil.UI.EngineBridge.endLookup}`EngineBridge.endLookup`).

## A Worker per Open Document
%%%
tag := "arch-engine-pool"
%%%

The editor keeps one supervised engine, and thus one worker process, for each open document, as the
server of Lean does in VS Code. Each open tab keeps its worker until you close the tab. Nothing
stops or evicts a worker to save memory.

{api}`Ideil.Engine.Pool` holds the engines. Each member is an engine under a key, with the state of
the caller next to it ({name}`Ideil.Engine.keyFor`). The key is the absolute path of the document.
For an engine that keeps the workers of its files itself, such as the server of Lean, the key is its
workspace root.

The pool only decides. The engine bridge does its decisions
({ref "arch-ui-shell-bridge"}[the engine bridge]):

* The first visit to a tab creates its engine and adds it to the pool. The bridge creates it
  through its single engine start path, where workspace trust and the Lake lookup apply.
* Some actions make a member the active engine again:
  * a switch to a tab whose document has a member
  * a jump into a different file of the project, and Back
  * focus that moves to the other editor group.

  The file is not elaborated again. The bridge sends only a text that changed after
  you left the tab. The view state of the document comes back with it: its diagnostics, labels,
  versions and project.
* A member whose document is not shown in an editor group is parked
  ({ref "arch-engine-qos"}[Scheduling]). It is active again when it is shown
  ({name}`Ideil.Engine.Pool.levelChanges`).
* After a Lake build, a hidden member whose imports failed is marked to restart. Such a member has
  an error on the first line, or the import warning of the project. It restarts when its tab is
  shown again
  ({name Ideil.UI.EngineBridge.markRestartAfterBuild}`EngineBridge.markRestartAfterBuild`, and the
  saved view state holds `restartAt`).
* When you go back to a checked tab, the kernel marks of the declaration statuses come back with the
  view state. No new check occurs
  ({name Ideil.UI.EngineBridge.restoreKernel}`EngineBridge.restoreKernel`).
* The bridge shuts down a member whose document no open tab holds
  ({name}`Ideil.Engine.Pool.unheld`). The quit shuts down all members in parallel
  ({name}`Ideil.Engine.shutdownAll`).

Thus memory grows with the open tabs. A worker on a large Mathlib file takes several gigabytes. The
status bar shows this:

* Each engine reports the resident size of its process, as its watchdog last sampled it
  ({name Ideil.Engine.Engine.memoryMb}`Engine.memoryMb`).
* The end of the engine label becomes `(pid N, K workers) rss=TM`, with the total of all workers.
* The hover of the item, and the command *Lean: Show Engine Workers*, list the file and size of
  each worker, with the parked workers marked.

The embedded engine stays outside the pool. There is one for each process, because the search path
is global to the process. The external engine is one member for each project, and its key is the
workspace root. The server of Lean itself keeps a worker for each open file. Thus:

* The member changes to each document of its project.
* A document that it already holds is shown again without elaboration.
* When the last tab of a document closes, the document is closed on the server
  ({name Ideil.Engine.Engine.closeDoc}`Engine.closeDoc`), and its worker ends.
* The member is shut down with the last tab of the project ({name}`Ideil.Engine.Pool.covers`).

When the worker of a document stops, IDEiL restarts the supervised engine for that document only.
The document keeps the diagnostics that it showed. The engine label says `stale`, and the message
line says that the worker was restarted. When the new worker has checked the file, its diagnostics
replace them. The same is true when the watchdog replaces a worker.

The engine gives numbers to its runs ({name Ideil.Engine.Engine.runs}`Engine.runs`,
{name Ideil.Engine.EngineStatus.run}`EngineStatus.run`). For the supervised engine, these are the
workers that it started, and only the worker of that number states a finished check. `poll` keeps
the number that it last read for the shown document
({name Ideil.UI.EngineBridge.Local.runSeen}`Local.runSeen`). When the next status names a different
number, the engine started a process by itself.

The bridge then does what the end of an operation on the engine does. It moves the operation epoch,
so that each answer of the old process is out of date. It also forgets the kernel and re-check
verdicts and the declaration statuses of the old run (`forgetCheck`).

A kept tab always shows the results of its own text. The pool keeps this with these rules:

* The key of a member is the identity of its document, the real path
  ({name Ideil.UI.EngineBridge.docIdentity}`EngineBridge.docIdentity`, over
  {name Ideil.Project.ConfigDir.canonicalPath}`ConfigDir.canonicalPath`). A file that no longer
  exists has the key of its nearest existing folder.
  * The bridge reads the key from the disk again for each open tab on each round in which it makes
    the board from the engines. It also reads it at each hand-over of a text, and at a save, a
    restart and a tab switch ({name Ideil.UI.EngineBridge.rekey}`EngineBridge.rekey`).
  * Between those times, {name Ideil.UI.EngineBridge.docKey}`EngineBridge.docKey` answers from
    {name Ideil.UI.EngineBridge.Shared.keys}`Shared.keys`.
  * A file deleted outside IDEiL keeps its worker while its tab is open.
  * A tab whose path goes to a different file (a link with a new target) has no engine for that
    file. IDEiL opens the followed file as new.
  * {name Ideil.UI.EngineBridge.Shared.activeKey}`Shared.activeKey` finds the active member.
* Each hand-over records the text and generation that the member received
  ({name Ideil.UI.EngineBridge.DocMember.text}`DocMember.text`, `gen`, `noteActive`). If a hidden
  tab reloaded its file from the disk, the bridge sends its new text immediately (`sendHidden`,
  from `poolUpkeep`). It closes members of a different kind for the same document
  (`closeOtherKinds`).
* A restart stops the members that trust now refuses (`stopRefused` in `onRestart`). Stop Trusting
  stops each member of the folder, also those of hidden tabs, for any shown tab. A supervised engine
  that was shut down refuses `respawn` and reports {name}`Ideil.Engine.Supervised.stoppedError`.
* *No engine without its record.* Each engine that the bridge keeps or uses is the engine that
  {name Ideil.UI.EngineBridge.Guard.wrap}`Guard.wrap` returned, in `openOp`. This is the one place
  where IDEiL creates an engine.
  * Its `openDoc`, `update`, `restart`, `closeDoc` and `shutdown` first drop what its record
    ({name}`Ideil.UI.EngineBridge.Guard`) says about the documents that they touch. Thus a
    statement on record is about the text that the engine holds, and about an engine that was not
    shut down.
  * A statement ({name}`Ideil.UI.EngineBridge.Said`) names the tab, the generation and the lines of
    the text given. It also names the run of the engine and the version that it stated finished.
  * The status step of `poll` writes the statement of the followed document
    ({name Ideil.UI.EngineBridge.Guard.say}`Guard.say`). It is refused if the bridge gave anything
    to the engine after it read the status.
  * `takeInputs` takes a statement back when the inputs or the settings of the project changed
    ({name Ideil.UI.EngineBridge.Guard.qualify}`Guard.qualify`).
* *The board is made in one place.* {name Ideil.UI.EngineBridge.publish}`EngineBridge.publish`
  builds what the tabs read from the records.
  * The row of the followed tab comes from this poll.
  * For each other tab, the row is the statement of the engine of its file. IDEiL holds it against
    that engine as it is read at that time ({name Ideil.UI.EngineBridge.liveVerdict}`liveVerdict`).
    The lines of the tab must be the lines of the statement, with the same run, no error, and the
    same finished version.
  * The bridge does this each time that a record changed
    ({name Ideil.UI.EngineBridge.Shared.rev}`Shared.rev`), and when trust can have changed. It also
    does this at the first poll {name Ideil.UI.EngineBridge.hiddenHoldMs}`hiddenHoldMs` (one second)
    after the last such read.
  * Only the row of the followed tab is written as {name Ideil.UI.EngineRun.ready}`ready`. The other
    rows say {name Ideil.UI.EngineRun.seen}`seen` instead
    ({name Ideil.UI.DocVerdict.notFollowed}`DocVerdict.notFollowed`).
    {name Ideil.UI.State.verdictOf}`State.verdictOf` reads `ready` only for the followed tab
    ({name Ideil.UI.State.follows}`State.follows`). Thus no other tab has a positive mark.
  * There, the bridge takes back in its record what an engine no longer supports
    ({name Ideil.UI.EngineBridge.Guard.qualify}`Guard.qualify`).

  Thus each of these events leaves the tab without a mark, with no code of its own:

  * a file or folder renamed in the Explorer
  * trust taken back
  * a worker that ended or was replaced under a hidden tab
  * a second tab of the same file.

  `lake exe ideil-reach check` (the class `verdict`) lists the
  declarations that can call {name Ideil.UI.EngineBridge.Guard.wrap}`Guard.wrap`,
  {name Ideil.UI.EngineBridge.Guard.say}`Guard.say`,
  {name Ideil.UI.EngineBridge.Guard.qualify}`Guard.qualify` and
  {name Ideil.UI.Board.ofRows}`Board.ofRows`.
* `release` and `releaseAll` shut down an engine. `releaseDoc` lets a document go, and `detach`
  takes an engine out of the front.
* The settings of the project are inputs. Each round of questions about the inputs compares, for
  each engine, the {name Ideil.UI.EngineBridge.settingsToken}`settingsToken` of its project with
  the token for which the engine was created.
  * The token is a 64-bit hash of the text, the modification time and the size of each file that
    {name Ideil.Project.settingsScan}`Project.settingsScan` lists. These files are
    {file}`lean-toolchain`, the lakefiles, the manifest and the package overrides
    ({name Ideil.Project.overridesFile}`.lake/package-overrides.json`) of the folder of the
    workspace. They are also the first three of each package that Lake has on local disk for the
    workspace: a path dependency, or a clone under `.lake/packages`. The scan reads at most 64
    folders, downloads nothing, and does not run Lake.
  * The scan has limits: 64 folders, 1 MiB of text of one file, 8 MiB of text in all, and only a
    regular file that it can open ({name Ideil.Project.unreadWhy}`Project.unreadWhy` gives the
    cause). A scan that reaches a limit records the reason
    ({name Ideil.Project.SettingsScan.gap?}`SettingsScan.gap?`). The bridge keeps that reason with
    the record of the engine
    ({name Ideil.UI.EngineBridge.Guard.settingsGapOf}`Guard.settingsGapOf`). While the reason is
    there, the bridge says `uncovered` for each finished check of that engine, not `ready`.
  * IDEiL keeps the answers of Lake in its cache under the stamps of that same list
    ({name Ideil.Project.stampOf}`Project.stampOf`). Restart Engine forgets them and creates a new
    engine ({name Ideil.UI.EngineBridge.Local.relookup}`Local.relookup`).
  * A difference opens the followed document again, with a new lookup of its project
    ({name Ideil.UI.EngineBridge.Local.reopen?}`Local.reopen?`). It also takes back what the other
    engines of the project said. The bridge replaces such an engine when its tab is shown.
* The bridge asks each engine about its inputs on its own task. A round waits
  {name Ideil.UI.EngineBridge.Config.inputsAnswerMs}`Config.inputsAnswerMs` (1.5 s) for the
  answers.
  * An engine of IDEiL's own can fail to answer, because its worker is stopped or hangs. Then the
    bridge takes back in its record what the engine said, in front or kept
    ({name Ideil.UI.EngineBridge.noAnswerWhy}`noAnswerWhy`).
  * The bridge does not ask that engine again while that question is open
    ({name Ideil.UI.EngineBridge.Shared.inputsSilent}`Shared.inputsSilent`, by the key of the
    engine). Thus it asks the engine of the next shown tab immediately.
  * While its engine is not confirmed, the bridge reads the row of the followed tab from that
    record. Thus the tab says `?`, and its gutter shows no dash.
  * A record holds a statement that claims a finished check only while the last thing that the
    bridge learned about its engine was a confirmation.
  * The bridge gives up an open re-check with such an engine when a different tab asks for one
    ({name Ideil.UI.EngineBridge.dropSilentCheck}`dropSilentCheck`,
    {name Ideil.UI.EngineBridge.Shared.checkOwner}`Shared.checkOwner`).
* A mark next to a declaration needs the run in which the engine of the followed tab confirmed the
  current visit ({name Ideil.UI.DocVerdict.confirmed}`DocVerdict.confirmed`). Statuses of an
  earlier run draw no tick, ring or dash
  ({name Ideil.UI.DocVerdict.confirmsStatuses}`DocVerdict.confirmsStatuses`).
* The bridge asks the engines of the tabs that are not followed about their inputs only when a
  build ends. It asks each one when its tab is shown, before its row can say `ready`.
* Assume that a second switch comes before the bridge did the first. Then the bridge drops what it
  kept of the tab that you passed over. `onDocSwitched` keeps a view state only of a tab whose
  switch the bridge did. A re-check asked for or running when you leave a tab stays owed.
* A late answer of the Lake lookup that restarts an engine also resets the records of the check.
  `startNav` takes the lines of the text and `busy` from `poll`.
* The external member of the innermost project that covers a document holds that document
  ({name}`Ideil.Engine.Pool.coversIn`). This includes nested projects.

## How the Engine Checks CAD Measurements
%%%
tag := "arch-engine-cad-measurement"
%%%

A process that starts the command checks its installation before the first CAD import.
{api}`Ideil.Engine.CadPins` records the files and their digests at build time.
{api}`Ideil.Engine.CadInstall` checks the installed programs, modules and libraries.
{api}`Ideil.Engine.CadPrepared` names the folder in the cache of the app that has its private copy
of Lake, and removes such folders that no installation uses.
The private compiler starts the command with a plugin. In the editor,
{api}`Ideil.Engine.Embedded.CadHost` gives each command of a document its permission. A document is
the file of one engine over one import. The shared worker loads the command before project plugins.
It imports only the small module `CadView.Cad.Start` to start it, because an engine keeps what it
imports there in memory.
An engine that interprets it loses this permission if it tries to load native code.

The permission of a command stays while the text up to the end of the command is that of the present
document. Text that you type below the command does not end it. An edit above the command or in it
ends it, and so do a new import, a restart of the engine and a change of trust. A measurement that
loses its permission gives no result. Workspace trust alone never authorizes an exact label.

The project supplies a candidate recipe. Lean's kernel checks it against the term, including
each eligible angle. A separate program, `cad-measure`, takes data on a pipe and measures
the recipe without loading the project. A cached measurement needs the same checks. A
disagreement has a warning. A refusal or contradiction suppresses the values. Without
confirmation a completed ordinary calculation can give only approximate measurements.
See {ref "marks"}[the labels] and {file}`docs/design/cad-measurement.md`.

## The CAD Worker
%%%
tag := "arch-engine-cad-worker"
%%%

A document whose solids IDEiL shows as geometry gets a second worker, its CAD worker. It is the same
program with the flag `--cad` ({name}`Ideil.Engine.Worker.Args.cad`). It runs on the shared runtime
and elaborates the same text as the main worker. Thus the kernel that comes with the app runs
natively in it. In this worker, `#cad` records each solid and does not calculate it. The worker
calculates a solid only when its supervisor asks for it.

{api}`Ideil.Engine.CadAnswer` gives the answers to three of its requests:

* {name}`Ideil.Engine.Protocol.Req.cadSolids`: the list of the solids of the document, each with the
  range of its term in the document.
* {name}`Ideil.Engine.Protocol.Req.cadScene` requests one solid at a specified resolution.
  The worker returns polylines for edges and triangles for supported faces. Each part is labeled
  approximate. The message identifies missing geometry.
* {name}`Ideil.Engine.Protocol.Req.cadPicture`: a PNG of one solid from the requested direction,
  with the requested up vector. The worker uses leancad's ray tracing and returns the frame of
  the picture. For a request naming a scene by hash, version and solid, it also reports
  which edge points are visible. A replacement worker can regenerate a scene and check the
  hash before classifying its points.

Four more requests are about the source text of a solid:
{name}`Ideil.Engine.Protocol.Req.cadLinks` (which source text made each face of a scene),
{name}`Ideil.Engine.Protocol.Req.cadSketch` (a sketch of the document),
{name}`Ideil.Engine.Protocol.Req.cadDrag` (the numbers of a sketch while a point moves) and
{name}`Ideil.Engine.Protocol.Req.cadLoft` (the kinds that a loft can have, with the new text for each).
{api}`Ideil.Engine.LinksAnswer`, {api}`Ideil.Engine.SketchAnswer` and
{api}`Ideil.Engine.LoftAnswer` hold the answers.

The worker gives an answer only for a version that its engine states as finished. It evaluates only
the entry points of the cadview package that have the types that it expects, and only for a solid
that a `#cad` of the document recorded. It writes a scene or a picture into the folder that the
request names. The name of the file is the SHA-256 of its bytes.

The worker cannot stop a calculation of leancad. Thus it does not limit its own work. Its supervisor
ends the process ({ref "arch-project-cad-worker"}[The CAD Worker and Its Supervisor]).
{name}`Ideil.Engine.Supervised.Handle` gives the supervisor the requests, the signal that ends the
worker, and the reason when the worker stopped by itself. The signal takes no lock. Thus a write
that the worker does not read cannot stop the signal. When the worker exits, the handle gives the
report of the exit, for example a stack overflow. If another process keeps the output of the worker
open, there is no report, and the handle gives the exit code after 1 second
({name}`Ideil.Engine.Supervised.exitReportMs`). The supervised engine
of a CAD worker also ends the worker when a message waits too long for the worker to read it
({name}`Ideil.Engine.Supervised.stoppedReadingNote`).

A CAD worker keeps the pipes of its protocol from the processes that the code of the folder starts,
as each worker does ({ref "arch-engine-protocol"}[The Protocol]). Thus, when the worker ends, its
output ends, and a write to the worker fails. The design is in {file}`docs/design/cad-worker.md`.

# The External Engine
%%%
tag := "arch-engine-external"
%%%

The external engine is the LSP client of IDEiL for the language server of Lean. It speaks to the
server as the Lean extension of VS Code does. It controls `lean --server` over standard input and
output, as `Lean.Lsp.Ipc` does, but with a background reader. Thus the UI thread never waits on the
pipe.

The *route* of the workspace ({name}`Ideil.Project.route`) decides which server starts. The route
comes from the {file}`lean-toolchain` of the project:

* 4.36.0, the version of IDEiL (route `own`): the engines of IDEiL by default. The external engine
  runs the `lean --server` of IDEiL by full path ({name}`Ideil.Project.ownLean`).
* 4.36 or newer, with the plugin of lean-beam in the toolchain (`beam`): the
  `lean --server --plugin=…/libbeam_Beam_LSP.dylib -Dexperimental.module=true` of that toolchain.
* Any other installed toolchain (`plain`): the `lean --server` of that toolchain.
* A toolchain that the {file}`lean-toolchain` of the project names but that is not installed
  (`missing`). The same route applies to a {file}`lean-toolchain` that is empty, malformed or not
  read. The server is the `lean` of IDEiL, started in `/` outside the project
  ({name}`Ideil.Project.serverCwd`), with a warning ({name}`Ideil.Project.missingWarning`). The
  server does not find imports from the project, and
  nothing of the project is built.
* No {file}`lean-toolchain`, and elan names no toolchain for the folder or names one that is not
  installed (`unresolved`): nothing starts, and no build runs ({name}`Ideil.Project.noEngineWhy?`).

The routes `own` and `missing` and a file outside a project need the toolchain of IDEiL.
If it is unavailable, the editor gives the reason and starts no engine for that tab.

Lake never runs under a toolchain other than the toolchain of the project. No server runs a
toolchain that it inherited from the environment of IDEiL. Each server and each Lake call gets
{name}`Ideil.Project.toolchainEnv`:

* It clears the variables through which Lean and Lake select a different toolchain, worker or search
  path ({name}`Ideil.Project.toolchainVars`). These are `LEAN_WORKER_PATH`, `LAKE`, `LAKE_HOME`,
  `LAKE_OVERRIDE_LEAN`, `LEAN`, `LEAN_GITHASH`, `LEAN_PATH` and `LEAN_SRC_PATH`.
* It sets `LEAN_SYSROOT` to the root of the toolchain.

The environment of the server itself is {name}`Ideil.Project.serverEnv`, with the search paths of
the project added. `Setup.lakeFor` refuses a workspace whose toolchain IDEiL cannot use
({name Ideil.Project.Workspace.toolchainProblem?}`Workspace.toolchainProblem?`). It does not fall
back to a different `lake`. On the `missing` route, the messages of the server of the external
engine name the server of IDEiL ({name}`Ideil.Engine.External.Limits.outsideProject`). The status
tag keeps the toolchain of the project.

A Lake project without {file}`lean-toolchain` uses the toolchain that elan uses for its folder, as
`lake build` in a terminal and VS Code do ({name}`Ideil.Project.ElanToolchain.forDir`). This is, in
this order:

1. the `ELAN_TOOLCHAIN` variable
2. from the folder up, an override in the settings of elan, or a {file}`lean-toolchain` file
3. the default of elan.

IDEiL only reads the settings file of elan and its `toolchains/` folder. It never runs `elan` and
never asks the network. Thus a channel (`stable`, `beta`, `nightly`) is its newest installed
release. The workspace records where its toolchain came from
({name}`Ideil.Project.Workspace.origin`). IDEiL routes that toolchain as it routes a toolchain that
the project names itself, and the build commands also run its `lake`.

On the `beam` and `plain` routes, the server starts by full path in the project root. It gets the
search paths of Lake (`LEAN_PATH`, `LEAN_SRC_PATH` from `lake env printenv`), as `lake serve`
gives them to the server in VS Code. On the `own` route the server needs no extra paths. IDEiL
runs the command there only to create a missing manifest. It waits for an active writer.
The server's file workers can then run `lake setup-file` themselves. Each start
goes through {name}`Ideil.Rt.Permit.spawn` (with the permit that its gate gives, and the crash-port
reset of the children of IDEiL). It also goes through the single start path of the engine bridge.

Thus a folder in restricted mode starts no server. The server runs the code of the project, and the
`$/lean/runAt` of Beam runs any Lean, IO included.

The two routes share all of the client:

* On spawn, it sends `initialize` (without widgets) and `initialized`.
* It answers the requests of the server itself (`client/registerCapability`,
  `workspace/*/refresh`) with `null`. It sends the answers to requests that arrive before
  `initialized` immediately after it, because an older server reads nothing else first.
* Documents go out as `didOpen` and full-text `didChange`. The server keeps a worker for each open
  document. Thus the engine keeps more than one document open. `openDoc` of a document that it
  holds only makes it current again, and `closeDoc` closes one.
* The engine puts `publishDiagnostics` and `$/lean/fileProgress` into the state of each document.
  `status` and `diagnostics` read this state for the current document.
* `waitIdle` is `textDocument/waitForDiagnostics` (`{uri, version}`).
* Goals are `$/lean/plainGoal`, with `$/lean/plainTermGoal` as the fallback. On the Beam route,
  goals are also structured, from the `$/lean/goalsPrev` of Beam.
* The outline is `textDocument/documentSymbol`.

Each request has a deadline ({name}`Ideil.Engine.External.call`). When the deadline passes, the
engine cancels the request with `$/cancelRequest`. The error answers of the server keep their LSP
code. The engine tries again one time on the current version if an answer says that the document
changed meanwhile (`contentModified`).

A file worker that is killed makes the server silent: no error, no notification, and its requests
never get an answer. Thus a goal request that gets to its deadline sends its document again, as a
new version with the same text. The server then starts a new worker for it.

The engine reports a server that exits through `status.lastError`. Its pending requests fail
immediately, and `restart` starts a new server. The versions on the wire come from the engine's own
counter. Thus such a re-send never collides with the next version of the editor.

# Navigation over the Language Server
%%%
tag := "arch-engine-external-nav"
%%%

Some requests of the engine interface have a request in the server of Lean. On the two routes, the
engine maps these onto the answer types of the embedded engine ({api}`Ideil.Engine.External.Nav`:
{name}`Ideil.Engine.External.Nav.extend`). {name}`Ideil.Project.createExternal` applies it to each
external engine. Thus these functions of the editor take the same paths for each engine. The
functions are the hover, Go to Definition, Find All References, completion, rename, code actions and
semantic highlighting. The paths are:

:::table +header
* * Engine field
  * Request
* * `hoverAt`
  * `textDocument/hover`. The engine splits its Markdown into signature and docstring, as the
    embedded engine splits it.
* * `definitionAt`
  * `textDocument/definition` (`Location` or `LocationLink`), converted against the text of the
    target file
* * `referencesAt`, `projectReferencesAt`
  * `textDocument/references` with the declaration. This covers each file that the server knows:
    its index of the `.ilean` files of the built modules, and the open documents. The References
    tab groups them by file. It uses this instead of the `.ilean` reader of the embedded engines.
* * `completionsAt`
  * `textDocument/completion`, ranked as the embedded engine ranks. The types of the first items
    come from `completionItem/resolve`.
* * `renameAt`
  * `textDocument/rename`, the edits of this document. As with the embedded engine, the editor
    renames in the open file and counts the other files that name the declaration.
* * `codeActionsAt`
  * `textDocument/codeAction` with the diagnostics in the range. Lazy actions go through
    `codeAction/resolve`.
* * `semanticTokens`
  * `textDocument/semanticTokens/full` after the file is checked, decoded through the legend that
    the server sent in its `initialize` answer
:::

On the Beam route, the requests of lean-beam itself come on top
({name}`Ideil.Engine.Beam.extend`):

* the structured goals of `$/lean/goalsPrev`, marked where `$/lean/goalsAfter` shows that the
  tactic removes them
* `Try exact? here` on each `sorry` of `$/lean/todo`. `$/lean/runAt` runs `exact?` in its place,
  without an edit of the file.
* the scratchpad. `$/lean/runAt` runs its commands at the end of the file, one at a time.

An older server answers "method not found" (`-32601`) to a request that it does not know. The engine
then sets that feature to off for that server ({name}`Ideil.Engine.External.Nav.ask`). The status
note names the feature, the server and the request one time. Each later request throws
{name}`Ideil.Engine.External.Limits.unavailable` with the same message immediately, without a new
question to the server. The bridge of the editor shows that message instead of an error, and shows
no message for an automatic request.

One module, {api}`Ideil.Engine.External.Limits`, has the words of each message about what the
external engine cannot answer ({name}`Ideil.Engine.External.Limits.serverLacks`,
{name}`Ideil.Engine.External.Limits.needsOwnEngine`). This includes the features that only the
engines of IDEiL have.

The engine is also hardened against a worker that stops. The state of each document tells if its
worker runs, is probed, or was stopped by a crash
({name Ideil.Engine.External.Stop}`External.Stop`).
The server reports a stopped file worker in one of these ways
({name}`Ideil.Engine.External.reportStopped`):

* a `fatalError` progress, which is never rate-limited (`fatalProgress`)
* on newer servers, a `workerCrashed` or `workerExited` answer.

The engine drops such an answer about an older version. It first probes a crash with
`textDocument/waitForDiagnostics` for {name}`Ideil.Engine.External.stopProbeMs` (2 s,
{name}`Ideil.Engine.External.probeStopped`):

* A worker whose imports were not built answers the probe and stays stopped, with the note
  {name}`Ideil.Engine.External.Limits.workerCrashed`.
* The engine sends the text of a crashed worker again as a new version
  ({name}`Ideil.Engine.External.sendAgain`). It does this one time for each text in
  {name}`Ideil.Engine.External.crashLoopMs` (a minute,
  {name Ideil.Engine.External.DocInfo.crashResentAt}`DocInfo.crashResentAt`).
* A second crash in that time stops the document with
  {name}`Ideil.Engine.External.Limits.workerCrashLoop`.

The status of a stopped document is {name Ideil.Engine.EngineStatus.stopped}`EngineStatus.stopped`.
The bridge shows it as `✗ stopped`, never as checked, with no goals
({name Ideil.UI.EngineBridge.Local.stopped}`Local.stopped`, `stoppedGoalsNote`). The bridge shows
its note one time (`stopNoted`). For a document that stopped while it was hidden, it shows the note
when the document is shown.

`callDoc` answers each request about a stopped document, also the requests of Beam, immediately with
`failed` and {name}`Ideil.Engine.External.stoppedReason`. It does not wait for the deadline.
{name}`Ideil.Engine.External.waitIdle` returns. The server continues to run, so this is not an
engine error and causes no restart. `callDocWith` returns the document for which a request was made,
so that IDEiL blames a late answer on the correct document.

If the worker crashes during a request, the engine blames the document and the method of the
request ({name}`Ideil.Engine.External.Nav.blameCrash`). Two strikes for the same text set that
feature to off for that document only (`crashOff`, `crashStrikes`, keyed by URI), with
{name}`Ideil.Engine.External.Limits.crashedOn`. An edit or a close clears them
({name}`Ideil.Engine.External.forgetCrashes`). Thus an automatic request cannot crash a worker
again and again, and a crash in one file leaves the feature on in the others.

A request that the server never answers ends at its deadline. The engine also stops a server that
stops to read what IDEiL writes:

* It writes each frame under a deadline
  ({name Ideil.Engine.Client.Link.writingSince}`Client.Link.writingSince`,
  {name Ideil.Engine.Client.Link.watchWrites}`Link.watchWrites`,
  {name Ideil.Engine.Client.writeDeadlineMs}`Client.writeDeadlineMs`, 10 s).
* It kills and reports such a server ({name}`Ideil.Engine.External.stoppedReadingNote`).
* {name Ideil.Engine.External.shutdown}`External.shutdown` kills a server while the engine still
  writes a frame to it.

A server that exits answers each pending and later request immediately. Its exit is the engine
error, which restarts it one time. {name Ideil.Engine.Client.Client.endOfOutput}`Client.endOfOutput`
waits for the exit code, and then checks that the child is still the current one. The memory of
the external engine is the resident size of the full process tree of the server. One
`/bin/ps -ax` for each sample reads it ({name}`Ideil.Engine.External.treeRssKb`).

The other words of the editor about such a project come from the same module:

* the tag of the status bar after the engine item, which names the toolchain and the route
  ({name}`Ideil.Engine.External.Limits.routeTag`: `[v4.34.1 · Lean server]`,
  `[v4.36.0-rc2 · lean-beam]`)
* the check item
* the message at the first open of the project in a run
  ({name}`Ideil.Engine.External.Limits.banner`).

The UI core cannot import the engine layer. Thus the bridge gives it, in the `engineRefusals` of the
UI state, the refusals that it shows itself. Examples are the Comparator audit and the hover in the
goals.

To add a request, write a function over the state of the engine. The function builds its
parameters with {name}`Ideil.Engine.External.docPosParams` and sends them with
{name}`Ideil.Engine.External.callDoc`. Then add it as a field of the record that
{name}`Ideil.Engine.External.engineOf` returns. {name}`Ideil.Engine.Beam.extend` adds the goals of
Beam in this way.

Two details make the engine hold on large files:

* The positions of the server are UTF-16, and refer to the version for which the server calculated
  them. Thus each document keeps the texts of its last few versions. The engine converts each late
  message against the text of its own version.
* The server sends a progress notification for each command that it elaborates. On a long file of
  short declarations, this is thousands a second. Thus the reader recognizes a progress message
  from its bytes, without a parse of the JSON. It drops busy messages that arrive in 100 ms after
  the last message that it handled, but it always reads the final one.

# The Shared Client Core
%%%
tag := "arch-engine-client"
%%%

The two out-of-process engines share their client machinery, {api}`Ideil.Engine.Client`. Each
engine keeps only what is specific to it: the child process type, the frame format, the message
types and its document state.

: Frames

  * {name}`Ideil.Engine.Client.lspFrame` and {name}`Ideil.Engine.Client.readLspBody`: the
    `Content-Length` framing. The body is returned as bytes, so that the caller can look at it
    before the parse. A body over 256 MiB is refused before it is read. A stream that ends in a
    header ends the read.
  * {name}`Ideil.Engine.Client.FrameReader`: the buffered reader of a pipe, with header lines capped
    at 64 KiB.
  * {name}`Ideil.Engine.Client.lineFrame`: one line for each message.

: Requests

  {name}`Ideil.Engine.Client.Client` holds these items:

  * the allocation of ids
  * the table of pending requests, with one promise for each
  * {name}`Ideil.Engine.Client.Client.await` with a timeout. After the timeout, the client forgets
    the request and ignores a late answer.
  * {name}`Ideil.Engine.Client.Client.failPending`, for when the child goes away
  * the write lock under which the client sends each frame
  * the generation counter of spawns
  * a bounded tail of the stderr of the child.

: The lifetime of the child

  * {name}`Ideil.Engine.Client.Link`: the alive flag, the exit code, and the end of its stderr. One
    waiter task sets the exit code, and it is the only caller of `wait`.
  * {name}`Ideil.Engine.Client.Client.endOfOutput`: the epilogue of the reader. It waits a short
    time for the exit code, reports it with the tail of the stderr, and fails what is pending.
  * `kill`.
  * {name}`Ideil.Engine.Client.stop`: an orderly shutdown with bounded waits, and the kill last, in
    each case.

The threads are the same for the two engines. The UI thread sends and awaits. For each child, one
dedicated task reads its output and resolves promises, one task reads its stderr, and one task
waits for its exit. All shared state is an `IO.Ref` or is behind the write lock. Only `await`, the
wait for an exit, and `stop` block, and a deadline bounds each of them.

Generations make a replacement safe. The client ignores the output of an older child. An orderly
shutdown detaches the child first, so that IDEiL does not report its expected end as a crash. The
engines are different only where the module gives them a parameter:

* how ids look on the wire
* what a timed-out request does. For the server, this is `$/cancelRequest` and a document sent
  again. For the worker, which has no cancellation, it is nothing.
* how the kill is sent
* the texts of the exit report.

The two engines refuse a request to a stopped child immediately.

```lean (name := engineClientEx)
open Ideil.Engine.Client in
#eval show IO _ from do
  let cl : Client Nat String ← Client.new (firstId := 1)
  let (a, pa) ← cl.request id (fun _ => pure ())
  let (b, pb) ← cl.request id (fun _ => pure ())
  cl.resolve b (.ok "second")  -- out of order
  let rb ← cl.await b pb 1000
  let ra ← cl.await a pa 10  -- times out
  return (a, b, rb, ra, ← cl.inFlight)
```

```leanOutput engineClientEx
(1, 2, some (Except.ok "second"), none, false)
```

The core has its own tests, against an in-process fake peer whose reads return what the test
selects. The tests cover these cases:

* frames split across reads, and more than one frame in one read
* answers out of order
* a timeout, and a child that stops
* the order of a shutdown.

# The `ideil-engine` Tool
%%%
tag := "arch-engine-tool"
%%%

{file}`EngineMain.lean` is the `ideil-engine` executable, which has two roles. With `--serve`, it
is the worker of the supervised engine. If not, it runs one query against a file without a user
interface. The queries are `--diags`, `--goals L:C`, `--hover`, `--goals-structured`, `--def`,
`--refs`, `--rename`, `--symbols`, `--tokens`, `--complete`, `--decl-status`, `--audit`,
`--code-actions`, `--scratch`, `--inputs` and `--check`, with
`--engine embedded|supervised|external`. `--inputs` prints the answer of the engine about the
inputs of its check: `inputs: unchanged N`, `inputs: changed M`, `inputs: incomplete WHY` or
`inputs: untracked`.

The tool prints the answer in a stable text form, which the engine suite compares with expected
output. Positions are 1-based, and machine paths are replaced by `$SYSROOT`, `$ROOT` and `$DIR`.
More modes exist for the memory tests:

* `--header-cycles N` toggles the first import N times, and each time prints the memory of the
  parent and of the worker.
* `--watch` prints the process id, busy flag, CPU time and notes of the worker every 250 ms.
* `--runtime-pins` prints the runtime libraries against which IDEiL was built.
* `--runtime-check [DIR]` checks the installed libraries against them two times, with the time of
  each check. The tool prints the one-time message of a supervised engine as `engine note: …`.

With `--engine external`, only `--decl-status`, `--audit` and `--hover-goal` print `unavailable`,
because they need the engine of IDEiL. The other queries ask the server of the project. A feature
that the server does not have prints `unavailable: <why>`. `--code-site` generates a site from code.
It prints on standard error when it waits for a different generation of the same site. The exit
codes are 0 for success, 1 for usage, and 2 for an engine failure or a timeout.

{api}`Ideil.Project.Engines` creates the engines for a file. It first finds the search path, the
source roots and the toolchain of the project ({ref "arch-project-workspace"}[Workspaces and
Lake]). The editor and `ideil-engine` both go through it, so both see a project in the same way.

# Testing
%%%
tag := "arch-engine-tests"
%%%

{file}`tests/engine/run.sh` runs `ideil-engine` in all three modes over the files of
{file}`tests/engine/fixtures/`. It compares each answer with its `.expected` file. It also compares
the output of the supervised engine directly with the output of the embedded engine. The worker
runs the same code, so the two must agree in all places.

{file}`tests/engine/watchdog.sh` tests the watchdog through `ideil-engine --watch`. With a fake
memory figure, there must be no respawn below the limit, exactly one above it, and none again in
the gap. An update that deletes a runaway `#eval` must stop it through a replacement of the
worker.

`ideil-engine-test` ({file}`LeanTests/Engine.lean`) covers the pure parts that use `Lean.*`. These
are message tags, declaration classification, the JSON round trips of the protocol, `WireTokens`
and `importKey`. They are also goal spans and the decisions of the watchdog.
{file}`LeanTests/EngineClient.lean`
tests the client core, and what each out-of-process engine puts on the wire, against scripted fake
children.

{file}`LeanTests/ExternalEngine.lean` checks these items against a fake server:

* the routing table of the external engine, and the framing
* the structured goals of Beam
* the handshake order and the documents that the engine keeps open.

 It also checks that a restricted folder starts no server. The lanes
`beam436`, `oldtclsp` and `oldtc48` of the engine suite run `ideil-engine-test --external-suite`
({file}`LeanTests/ExternalProbe.lean`) against the real servers of Lean 4.36 with Beam, 4.34.1 and
4.8.0. They test these items:

* diagnostics, and goals at a position
* a killed file worker: the request answers without a goal, within its deadline (the server
  answers it at once with the worker's crash), and the document is sent again and checked again
* the server killed and restarted
* shutdown.

`--external-pool` controls the bridge with one server for two files of a project.

{file}`LeanTests/ExternalNav.lean` checks the conversions of the navigation answers and the extras
of Beam. It also checks a fake server without hover: the feature is set to off one time, with one
note. The same lanes and `oldtc43` (4.3.0, whose server has no rename) run its probe
`--external-nav` against the real servers. The probe tests hover, definition, references in other
files, completion with types, rename, semantic tokens and code actions on each route. On Beam, it
also tests the removed goals, `Try exact? here` and the scratchpad.

{file}`LeanTests/DocumentPool.lean` checks the decisions of the pool. It also controls the bridge
with real workers on two files:

* The bridge keeps and parks the worker of the first file while the second file is shown.
* Back gets to it in a second, without a new elaboration.
* A tab close stops its worker.
* The document of a killed worker keeps its diagnostics, marked stale, until the replacement has
  checked it.

The {env}`IDEIL_FAULT` test hooks of the worker let these suites make crashes and stalls on request.
These are an exit on the first goal request, and a hang before `hello`. Only the test build of the
engine program, `ideil-engine-hooks` ({file}`EngineTestMain.lean`), obeys them. The `ideil-engine`
that IDEiL supplies never does.

{file}`LeanTests/SharedRuntime.lean` checks the shared-runtime worker:

* the pins of the build against the installed toolchain
* the verdicts of the check, and when it is made again
* the worker selected by default, and its diagnostics against the diagnostics of the built-in
  engine
* substitute toolchain folders with a library missing or replaced: the built-in engine, and the
  message one time
* a launcher that cannot load the libraries: the built-in engine takes the file.

The lane `plugins` of the engine suite builds `tests/fixtures/pluginproj`, a precompiled library
whose elaborator can only run natively. The default worker runs it, and the built-in engine cannot.
A crash in it ends only the worker. The lane `runtime` runs the supervised engine and
`--runtime-check` against substitute toolchains (`LEAN_SYSROOT`).

The toolchain rules have their own lanes:

* `lakerule` checks that Lake never runs under a different toolchain. It also checks that a project
  on a toolchain that is not installed is checked outside the project, with nothing of it built.
* `ideil-engine-test --project-toolchain` checks the {file}`lean-toolchain` of the project in the
  short forms and channels of elan, and the control files that are refused.
* The engine suite fails when the toolchain of the suite itself is not installed.
* `ideil-engine-test --worker-stop` ({file}`LeanTests/WorkerStop.lean`) tests the stopped documents
  of a fake server and a server that stops to read. It also tests the memory from the process table,
  and the server of IDEiL on a missing toolchain.
* `--external-routes DIR DIR` (lane `beam436`) checks that each tab shows the route, check item and
  banner of its own project.
* The lanes `oldtclsp`, `oldtc48` and `beam436` check that a killed file worker is started again
  (`recovered: …`).
* The misc lane checks a stopped server through a scratch toolchain.

`ideil-engine-test --kept-engines` checks these items:

* A kept tab shows the results of its own text.
* A file renamed or deleted outside IDEiL keeps its worker.
* Stop Trusting stops the kept workers of the folder.

`--lake-reuse` checks that IDEiL uses the lookup of Lake again. `--goals-slow-tail` checks that
goals show while the file is checked. {file}`LeanTests/ToolchainSources.lean` checks that the
sources of Lean itself ask no trust question. The GUI flows `worker_kill`
({file}`tests/gui/worker_kill_check.txt`, `worker_kill_goals.txt`) and `toolchain_back` run in
{file}`scripts/gui-smoke.sh`.

# Modules
%%%
tag := "arch-engine-modules"
%%%

: {api}`Ideil.Engine`, {api}`Ideil.Engine.Types`

  The root import. The `Engine` interface, its threading contract and answer types, position
  conversions.

: {api}`Ideil.Engine.Embedded`, {api}`Ideil.Engine.Embedded.Requests`

  The in-process engine: incremental elaboration, the reporter, goals, `waitIdle`, the scratchpad,
  the `#eval` display. Its state and the request plumbing.

: {api}`Ideil.Engine.Embedded.Goals`, {api}`Ideil.Engine.Embedded.Spans`,
{api}`Ideil.Engine.Embedded.GoalHover`

  Structured goals with their changes, tagged goal text, hover in goals.

: {api}`Ideil.Engine.Embedded.GoTo`, {api}`Ideil.Engine.Embedded.Completion`,
  {api}`Ideil.Engine.Embedded.Tokens`, {api}`Ideil.Engine.Embedded.Status`,
  {api}`Ideil.Engine.Embedded.CodeActions`

  Navigation and the outline, completion, semantic tokens, declaration status, code actions.

: {api}`Ideil.Engine.SrcPath`

  Module names to source files for go to definition, from the roots that IDEiL selects
  ({ref "arch-project"}[Project Services] describes the roots). It also finds the folders of a
  search path that hold a compiled file of a module.

: {api}`Ideil.Engine.Supervised`, {api}`Ideil.Engine.Worker`, {api}`Ideil.Engine.Protocol`

  The supervised engine and its watchdog. The worker process. The wire format.

: {api}`Ideil.Engine.CadAnswer`, {api}`Ideil.Engine.LinksAnswer`,
  {api}`Ideil.Engine.SketchAnswer`, {api}`Ideil.Engine.LoftAnswer`

  The answers of a CAD worker: the list of the solids of a document, and the scene and the picture
  of one solid. The answers about the source text of a scene, about a sketch
  and about the kinds of a loft.

: {api}`Ideil.Engine.SharedRuntime`, {api}`Ideil.Engine.RuntimePins`

  Which worker a supervised engine starts. This is the shared-runtime worker, after the runtime
  libraries of the toolchain pass the check against the pins of the build. If not, it is the
  built-in engine with a message.

: {api}`Ideil.Engine.Pool`

  The engines kept for the open documents, their levels and their memory.

: {api}`Ideil.Engine.External`, {api}`Ideil.Engine.Beam`, {api}`Ideil.Engine.Client`

  The LSP engine over the server of Lean, with the plugin of lean-beam and its requests. The client
  core that the two out-of-process engines share.

: {api}`EngineMain`

  The `ideil-engine` executable: the worker, and the command-line queries that the engine suite
  uses.
