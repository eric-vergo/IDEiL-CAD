/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import Manual.Meta
import Ideil.Project.Build
import Ideil.Engine.Types
import Ideil.Rt.IO
import Ideil.Rt.CheckedWrite
import Ideil.Rt.Pty
import Ideil.Rt.Net
import Ideil.Rt.Proc
import Ideil.Rt.Interp
import Ideil.Rt.Signal
import Ideil.Rt.Sysroot
import Ideil.Rt.Qos
import Ideil.Rt.SharedRuntime

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open IdeilManual

#doc (Manual) "The Runtime Layer" =>
%%%
tag := "arch-rt"
htmlSplit := .never
%%%

`Ideil.Rt` is the runtime library of IDEiL. It holds files and directories, processes and pipes,
the clock and the environment, pseudo-terminals, loopback sockets and process sampling. It also
holds, separately, an interpreter for the intermediate representation of Lean.

The layer exists because the aim of IDEiL is to be Lean as far down as is reasonable. The toolchain
has `IO.FS` and `IO.Process`, which use libuv and C++. IDEiL does not use them. Instead, each call
to the operating system goes through a small number of C files of wrappers. Each wrapper makes one
system call, and each C file has fewer than a hundred lines. All *policy* is Lean in this
directory:

* buffering and whole-file reads
* UTF-8 validation
* `mkdir -p` and recursive removal
* the merge of environments
* timeouts and line splitting
* the write queue and the close sequence of the pty.

A gate enforces the rule. {file}`scripts/purity-check.sh` fails when a module under
{file}`Ideil/Rt/` names `IO.FS`, `IO.Process` or `Std.Internal`. It also fails when a different
module names them without a row on the allow list of {file}`docs/PURITY.md`. The same gate keeps
each C file under a hundred lines and documented. See {ref "arch-overview-io"}[Where IO Happens].

# What Stays on the Lean Runtime
%%%
tag := "arch-rt-runtime"
%%%

Some things stay with the Lean runtime on purpose, and the layer tells this openly:

* *Objects and allocation*: `ByteArray`, `String`, `Array` and their reference counting.
* *UTF-8 validation*: `String.fromUTF8?`, the validator of the runtime. The function
  {name}`Ideil.Rt.IO.firstInvalidUtf8` of IDEiL only finds the incorrect byte for the error
  message.
* *Errors*: the C side changes `errno` into an `IO.Error` with the decoder of the runtime. Thus the
  messages read exactly like the messages of the toolchain
  (`no such file or directory (error code: 2)`).
* *Tasks*: concurrent readers are `IO.asTask` threads with `prio := .dedicated` (a blocking `read`
  on its own thread). The thread pool of the runtime and `IO.sleep` stay.
* *Paths*: `System.FilePath` is plain Lean data.

# Files and Directories
%%%
tag := "arch-rt-files"
%%%

{name}`Ideil.Rt.IO.Fd` is an owned file descriptor. It has `openRead`, `openWrite` (truncate or
append), `readSome`, `readToEnd`, `writeAll` (a loop over short writes), `seek`, `stat` and
`close`. {name}`Ideil.Rt.IO.withFd` closes it in all cases. These functions use it:

: Whole files

  {name}`Ideil.Rt.IO.readFile` reads the file in one `read` of its size where it can, and decodes
  UTF-8. It fails with the byte offset of the first byte that is not valid.
  {name}`Ideil.Rt.IO.readBytes` returns the bytes. {name}`Ideil.Rt.IO.writeFile` and `writeBytes`
  truncate and write.

: Metadata

  {name}`Ideil.Rt.IO.stat` (kind, size, modification time to the nanosecond),
  {name}`Ideil.Rt.IO.mtime?`, `fileExists` and `isDir`. The last three answer and do not throw.
  Thus the question "does it exist" never uses a `try`.

: Directories

  {name}`Ideil.Rt.IO.listDir`, `mkdir`, {name}`Ideil.Rt.IO.mkdirAll`, `remove`,
  {name}`Ideil.Rt.IO.removeAll`, `rename`, and {name}`Ideil.Rt.IO.createTempDir` (a new directory
  under `$TMPDIR`).

: Control files

  IDEiL must read some files before a folder is trusted: a {file}`lean-toolchain`, a lakefile
  probe, the settings of elan, a settings file. It reads them with
  {name}`Ideil.Rt.IO.readControl` or {name}`Ideil.Rt.IO.readControlText`. `readControl` gives a
  {name}`Ideil.Rt.IO.ControlRead`: absent, refused with the reason, or the bytes. The rules are
  these:

  * Only a regular file is read. IDEiL decides this without following a link, and again on the
    open descriptor.
  * The file is opened without blocking ({name}`Ideil.Rt.IO.Fd.openNoFollow`,
    `O_NONBLOCK | O_NOFOLLOW`, open kind 4 of {file}`c/ideil_sys.c`).
  * At most a cap is read ({name}`Ideil.Rt.IO.controlFileMax`, 4 KiB by default).

  Thus a FIFO, a device, a link or a very large file cannot stop the editor.
  {name Ideil.Rt.IO.Fd.readToEnd}`Fd.readToEnd` keeps a file that one read gives completely as it
  is, without a copy.

IDEiL writes settings files completely to their own temporary file, flushes it to the disk, and
renames it over the target (see {ref "arch-project-config"}[Settings Files]). That policy is part
of the settings code. It uses {name Ideil.Rt.IO.writeDurable}`Rt.IO.writeDurable`, which makes its
own temporary name with an exclusive create.

{name}`Ideil.Rt.IO.writeChecked` ({file}`c/ideil_save.c`) writes editor documents:

* Where there is no file, it creates the file exclusively.
* If not, it writes next to the recorded file and swaps the two in one step.
* If the file that the swap moved aside is a different file, it undoes the swap
  ({ref "arch-core-document"}[Files on Disk]).

# Processes
%%%
tag := "arch-rt-proc"
%%%

The two primitives are *ungated*. They ask for no workspace trust. IDEiL uses them directly only for
its own tools and for the programs of the user. A program that runs the code of a folder starts
through {name}`Ideil.Rt.Permit.spawn` and {name}`Ideil.Rt.Permit.run`. These take the proof that
workspace trust permitted it ({api}`Ideil.Rt.Permit`, {ref "arch-project-trust"}[Workspace Trust]).

{name}`Ideil.Rt.IO.spawnUngated` starts a program from {name}`Ideil.Rt.IO.SpawnArgs`. The arguments
are these:

* the command, found on `PATH` when it has no `/`
* the arguments and the working directory
* environment overrides. `(k, some v)` sets a variable, and `(k, none)` removes it.
* for each standard stream, `null`, `inherit` or `piped`.

The {name}`Ideil.Rt.IO.Child` holds the ends of the pipes of the parent. It also holds a reference
that records the exit status when the child is reaped. Thus {name}`Ideil.Rt.IO.Child.kill` can
never send a signal to a process id that the system used again.
{name}`Ideil.Rt.IO.Child.tryWait` never blocks, and `wait` blocks.

A child gets exactly the descriptors 0, 1 and 2 that its `SpawnArgs` name:

* Each other descriptor is close-on-exec.
* {name Ideil.Rt.IO.Stdio.inherit}`Stdio.inherit` gives the stream of the parent as itself.
* Each signal is at its default action, and no signal is blocked.
* If a step fails, `spawn` closes each descriptor that it opened.

With {name Ideil.Rt.IO.SpawnArgs.ownGroup}`SpawnArgs.ownGroup`, the child runs in its own process
group. Builds and the resident blueprint session use this. A stopped `/bin/sleep` placeholder leads
the group ({name Ideil.Rt.IO.Child.guard?}`Child.guard?`). When the editor ends in any way, the
group becomes an orphan with a stopped member. The system then sends it SIGHUP and SIGCONT, and
this ends the child and all that it started. IDEiL kills the placeholder when it reaps the child.

{name}`Ideil.Rt.IO.runUngated` is the usual case. It runs a program to completion and captures the
two streams. An optional timeout kills and reaps the child. Its readers are dedicated threads. Thus
there is no deadlock when a child fills one pipe while the parent reads the other.

{name}`Ideil.Rt.IO.LineReader` splits a pipe into lines when they arrive. The build panel follows
`lake build` with it. The project selects the output of a child, so the reader has limits:

* It returns a line longer than its `maxLine` (16 MiB) cut, followed by
  {name}`Ideil.Rt.IO.truncationMarker`. It drops the remaining part of the line.
* It appends each read in place, and searches each byte for a newline only one time
  ({name}`Ideil.Rt.IO.LineCut.find`). Thus a long line costs linear time.

{name}`Ideil.Rt.IO.writePrivate` writes a file for this user only, with mode 0600 and never through
a symbolic link. The crash-recovery copies use it.

{name}`Ideil.Rt.IO.descendants` and {name}`Ideil.Rt.IO.killAll` find a process tree and send it a
signal. IDEiL uses this to stop a build or an engine. It collects the grandchildren that a worker
leaves (`lake`, `git`) while they are still its processes.

A child can start another child while IDEiL ends it, for example during Cancel in the Library while
git fetches. {name}`Ideil.Rt.IO.killTree` handles this case. It stops each process (SIGSTOP) before
it lists the children of that process ({name}`Ideil.Rt.IO.stopTree`). Thus the list is the full
tree. It then sends SIGKILL to each stopped process. A list first and a signal after can miss a
child that started between them.

```lean
open Ideil.Rt.IO in
/-- The current commit of the repository at `root`. -/
def ArchRt.gitHead (permit : Ideil.Rt.Permit .git)
    (root : System.FilePath) : IO (Option String) := do
  let args : SpawnArgs :=
    { cmd := "git", args := #["rev-parse", "HEAD"],
      cwd := some root,
      env := #[("GIT_OPTIONAL_LOCKS", some "0")] }
  let o? ← permit.run args (timeoutMs? := some 5000)
  return o?.bind fun o =>
    if o.exitCode == 0 then
      some o.stdout.trimAscii.toString
    else none
```

This is how the git integration of IDEiL calls `git` (see {ref "arch-project-git"}[Git]). The
manual compiles the example. But, as with each example on this page that touches the system, the
build of the manual does not run it.

{api}`Ideil.Rt.Signal` registers each child that {name}`Ideil.Rt.IO.spawnUngated` starts with
{name}`Ideil.Rt.Signal.track`, and forgets it when it is reaped. At an exit, and when a quit
signal is not handled in time, it ends each child that still runs. Thus no child continues after
the app ends. {name}`Ideil.Rt.Signal.install` changes SIGTERM, SIGHUP and SIGINT into a flag
({name}`Ideil.Rt.Signal.pending`). The loop of the shells polls this flag for an orderly quit. The
C side is {file}`c/ideil_signal.c`, because a signal handler can run only async-signal-safe C.

{api}`Ideil.Rt.Sysroot` finds the Lean toolchain of IDEiL, {name}`Ideil.Rt.sysroot`. It uses the
installation that `LEAN_SYSROOT` names if the variable is set and not empty. An invalid value stops
the lookup. Otherwise it tries the installation under elan for the version of IDEiL, then direct
installations on absolute entries of `PATH`. It checks execute permission on `bin/lean` and the
version in the header of `lib/lean/Init.olean`. No program runs during this lookup. The engine
rechecks a cached installation before use. Projects on IDEiL's Lean release use that installation
for Lake too, including builds started with F7. (The private Lake of an installed app, which builds
a module over a library of the app, works with the same installation.) Other releases use their own
installations under elan. If the toolchain is missing, IDEiL reports it and does not download it.

The clock is {name}`Ideil.Rt.IO.monoMs` (monotonic milliseconds, or `monoNanos` for nanoseconds).
{name}`Ideil.Rt.IO.environ` and `getEnv` read the environment of the process itself.

{name}`Ideil.Rt.Proc.sample` reads the resident memory and CPU time of a process from the task
information of the system, in this process ({file}`c/ideil_procinfo.c`).
{name}`Ideil.Rt.Proc.psSample` reads them from one `ps -o rss=,time=` run, when the first answers
nothing. The watchdog of the supervised engine samples its worker every three seconds with the
first function. Thus an idle editor starts no process for this. The engine test tool reads the
same numbers through `ps` in its memory checks.

# Scheduling Classes and Crash Ports
%%%
tag := "arch-rt-qos"
%%%

macOS schedules by quality-of-service class. Under load, the higher classes keep the performance
cores. {api}`Ideil.Rt.Qos` gives the threads and children of IDEiL the class of their work. The
rules of the system decide how:

: The loop of the editor

  The Lean thread that runs the loop of the terminal or of the GUI asks for user-interactive
  ({name}`Ideil.Rt.Qos.setSelf`) at start-up. AppKit already gives that class to the main thread of
  the GUI.

: Builds

  A build that the user starts runs at the normal priority, as a build typed in a terminal does.
  The user starts a build with F7, Build, Blueprint: Build, Rebuild (force), or Build and Serve.
  IDEiL also starts builds itself. These are a blueprint rebuild on save or when you open a stale
  site, and the builds of the Library and of the code site. IDEiL starts these with a utility clamp
  ({name}`Ideil.Rt.IO.SpawnQos`,
  {name}`Ideil.Project.buildQos`), and each process that they start inherits the clamp.

  A clamp is the only class that a spawn can set. It can lower a child, but never raise it. Thus
  the resident blueprint session keeps the class at which it started. A build that the user starts
  replaces a session that an automatic build started.

: The engine worker

  Three facts limit the worker:

  * Only a thread itself can set its class.
  * The threads that the Lean runtime starts for tasks, where elaboration runs, start without a
    class.
  * The system caps a process that is not an application in front at the default class.

  Thus the worker cannot ask for user-initiated. Instead, it sets each of its threads to a priority
  relative to the default class ({name}`Ideil.Rt.Qos.threads`, the precedence policy of Mach).
  This is the priority of user-initiated while its file is active, and the priority of utility
  while the worker is parked. The worker applies it again every {name}`Ideil.Rt.Qos.periodMs`
  milliseconds, so that the later threads of the runtime follow
  ({name}`Ideil.Rt.Qos.keepWorkerClass`).

  The parent parks and unparks the worker with SIGUSR1 and SIGUSR2 ({name}`Ideil.Rt.Qos.parkSignal`,
  {name Ideil.Engine.Engine.setParked}`Engine.setParked`). The signals get to it immediately, also
  while its reader thread is busy. The main thread of the process is not changed. In a Lean program,
  this thread only waits for the thread that runs `main`. A waiting thread lends its priority to the
  thread for which it waits. Thus the reader thread of a parked worker stays at the priority of the
  default class.

IDEiL also starts each child clear of the crash reporter of a terminal. A process in the terminal of
VS Code has a task-level `EXC_CRASH` handler (Crashpad). Children inherit it across fork and exec.
Thus a child that aborts, for example a worker on a runaway recursion, can leave a memory dump of
up to 2 GiB.

When {name}`Ideil.Rt.IO.spawnUngated` finds such a handler on its own task
({file}`c/ideil_spawn.c`),
it resets the crash, resource and guard exception ports of the child. The crash then goes to the
small report of the system. When you start IDEiL from Finder or the Dock, there is no such handler
and nothing changes. The test suites do the same for their full process tree with
{file}`scripts/crashpad_off.py`.

# Pseudo-Terminals
%%%
tag := "arch-rt-pty"
%%%

{name}`Ideil.Rt.Pty` runs a program on a pseudo-terminal for the terminal panel. The C side
({file}`c/ideil_pty.c`) opens the pair. It forks a child that becomes a session leader with the
slave as its controlling terminal. Thus Ctrl-C in the line discipline is a `SIGINT` to the
foreground job, as in any terminal. The C side also wraps the window-size call and `poll(2)`. All
other parts are Lean:

* {name}`Ideil.Rt.Pty.resolveProgram` finds a program on `PATH`. The child gets the full
  environment.
* Writes go into a queue. The master accepts only about a kilobyte of input at a time. Thus
  {name}`Ideil.Rt.Pty.write` puts the bytes in a queue and writes what the master accepts now. The
  shell calls {name}`Ideil.Rt.Pty.flush` each tick while bytes wait.
* Nothing ever blocks the UI thread. The master is non-blocking only so that a write larger than
  the free space returns short. A read occurs only after `poll` reports that the master is
  readable.
* {name}`Ideil.Rt.Pty.readAvailable` answers the bytes ready now, nothing, or end of stream. End of
  stream is an empty read, or the `EIO` that a master reports after the last slave descriptor
  closes.
* {name}`Ideil.Rt.Pty.busy` tells if a program other than the shell holds the terminal. This is
  true if the foreground process group is not the group of the shell. If so, the editor asks before
  it
  quits.
* {name}`Ideil.Rt.Pty.close` closes the master (a `SIGHUP` to the session) and waits for a grace
  period. Then it sends `SIGKILL` and reaps the child.

{name}`Ideil.Rt.poll` itself is general. It waits on up to 64 descriptors, each for input or
output. It reports hang-ups and errors as ready, so that a reader sees the end of the stream.

# Loopback Sockets
%%%
tag := "arch-rt-net"
%%%

{name}`Ideil.Rt.Net.listen` opens a TCP socket on `127.0.0.1`, only on loopback by construction,
at a given port or a free port. {name}`Ideil.Rt.Net.accept` returns a pending connection or
`none`. A connection is an ordinary {name}`Ideil.Rt.IO.Fd`, and IDEiL reads and writes it with the
same calls as a file. The C side gives it read and write timeouts of ten seconds, so that a client
that stops frees its thread. The in-process web server ({ref "arch-project-serve"}[Serving Sites])
uses these two calls.

# The IR Interpreter
%%%
tag := "arch-rt-interp"
%%%

{api}`Ideil.Rt.Interp` is an interpreter for `Lean.IR`, the intermediate representation of the
compiler, written in Lean. It gets an environment and the name of a declaration. It then finds the
IR lazily ({name}`Ideil.Rt.Interp.findDecl?`: the IR of the file and of the imported modules) and
runs it:

* Values ({name}`Ideil.Rt.Interp.Value`) are immutable. Each unsigned scalar, `Bool`, `Char`,
  enumeration tag and `Nat` is a number. Constructor objects hold their fields and a scalar area.
  The area uses the same offset arithmetic as `lean.h`. Closures are partial applications.
* Reference-counting instructions do nothing. A destructive update only binds the variable again,
  because the IR guarantees that the value is not shared.
* A call in tail position does not make the native stack larger. The evaluator returns the call,
  and a loop does it. Other calls count against a depth limit. Each step counts against a *fuel*
  limit ({name}`Ideil.Rt.Interp.Config`). Thus an interpreted loop always ends.
* Declarations with zero parameters (constants and closed terms) are evaluated one time and kept
  in a cache.
* A table of pure functions implements the `@[extern]` declarations. The key is the Lean name of
  the declaration ({api}`Ideil.Rt.Interp.Prim`: numbers, strings, arrays, byte arrays and similar
  types). The interpreter reports each declaration that is not in the table as unsupported. It
  does not guess.

{name}`Ideil.Rt.Interp.evalConst` and {name}`Ideil.Rt.Interp.evalString` run a declaration with
zero parameters. Here the interpreter evaluates a definition of this page:

```lean (name := rtInterpEx)
def ArchRt.demo : String :=
  let xs := (List.range 10).map fun x => x * x
  s!"{xs.foldl (· + ·) 0} from {xs.length} squares"

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  match Ideil.Rt.Interp.evalString env ``ArchRt.demo with
  | .ok s => logInfo m!"interp: {s}"
  | .error _ => logInfo "unsupported"
```

```leanOutput rtInterpEx
interp: 285 from 10 squares
```

The embedded engine uses the interpreter to show `#eval` results. When a file is fully checked,
the engine elaborates each `#eval t` again as a definition with a `String` value, and runs it here.
If a result agrees with the output of Lean, the engine marks it `interp:`. The engine skips without
a message all that the interpreter does not support: IO, an unknown primitive, no more fuel. Thus
the answer of Lean always stays.

The display is on in the editor (`IDEIL_INTERP=off` sets it to off), and off in the command-line
engine tool. The interpreter is the first part of a longer plan, a backend written in Lean. Now,
its value is that IDEiL can execute Lean code without the native compiler.

# Testing
%%%
tag := "arch-rt-tests"
%%%

`ideil-rt-test` ({file}`LeanTests/Rt.lean`) tests the file and process calls against the real
system:

* `mkdirAll`, reads and writes of small and large files, `stat`
* the UTF-8 error with its offset
* `rename`, `listDir`, `removeAll`, and the error for a missing file
* `run` with a working directory, an environment, a timeout and a missing program
* the line-by-line read of the output of a child.

The unit suite runs real programs on pseudo-terminals, and closes and reaps each one. The engine
suite tests the `ps` time parser.

`ideil-interp-test` ({file}`LeanTests/Interp.lean`) elaborates the fifty programs of
{file}`tests/interp/corpus.lean`. It evaluates each program with the evaluator of Lean and with the
interpreter, and fails when fewer than 45 agree.

{file}`LeanTests/SpawnClass.lean` (in the engine suite) reads with `ps` the priorities of a build,
of a parked and an active worker, and of clamped children. {file}`tests/pty/test_spawn_attrs.py`
installs a substitute crash reporter. It then checks that an aborting worker does not get to it.

# Modules
%%%
tag := "arch-rt-modules"
%%%

: {api}`Ideil.Rt.IO`

  Descriptors, files, directories, metadata, the environment, the clock, processes, pipes, line
  reading, process trees.

: {api}`Ideil.Rt.CheckedWrite`

  The one writer of a file of the user. It finds what is at the path ({name}`Ideil.Rt.IO.observe`).
  It does the create, the swap and the write in place that follow the save decision
  ({name}`Ideil.Rt.IO.writeChecked`, {file}`c/ideil_save.c`).

: {api}`Ideil.Rt.Pty`

  Pseudo-terminals and `poll(2)`.

: {api}`Ideil.Rt.Qos`

  The scheduling classes of the threads and the park signals of the worker.

: {api}`Ideil.Rt.Net`, {api}`Ideil.Rt.Proc`

  Loopback listen and accept. The memory and CPU time of a process.

: {api}`Ideil.Rt.SharedRuntime`

  The sha256 of a file and of the image that holds the Lean runtime, for the check of the
  shared-runtime worker ({ref "arch-engine-shared-runtime"}[The Shared-Runtime Worker]).

: {api}`Ideil.Rt.TestHooks`, {api}`Ideil.Rt.TestBuild`

  The test hooks: step scripts, injected input, the URL program, the shell of the terminal panel,
  shots, background instances, trust set to off. IDEiL reads them through a table that only the
  roots of the test build fill. `TestBuild` is the one module that names their variables, and the
  product does not link it ({ref "arch-gui-launch"}[Launch and the Bundle]).

: {api}`Ideil.Rt.Interp`, {api}`Ideil.Rt.Interp.Env`, {api}`Ideil.Rt.Interp.Eval`,
{api}`Ideil.Rt.Interp.Prim`,
  {api}`Ideil.Rt.Interp.Value`

  The IR interpreter: configuration and declaration lookup, the evaluator, the primitive table,
  run-time values.
