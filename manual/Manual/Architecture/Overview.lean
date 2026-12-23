/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import Manual.Meta
import Manual.Figures.Arch
import Manual.Figures.Legend
import Ideil.UI.App

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open IdeilManual

#doc (Manual) "The Overall Picture" =>
%%%
tag := "arch-overview"
htmlSplit := .never
%%%

This chapter is the map of IDEiL. It shows these items:

* the programs of IDEiL and the processes that they start
* the layers of the code
* the one rule that the user interface obeys
* the threads
* the places where IDEiL speaks to the operating system outside Lean. There are few such places.

# Three Programs
%%%
tag := "arch-overview-programs"
%%%

IDEiL is one Lake package. It builds three programs from one code base:

: `ideil` — the terminal editor ({file}`Main.lean`, with its body in {api}`Ideil.Cli`)

  This program runs in a terminal that uses the escape sequences of xterm. It uses raw mode, writes
  escape sequences, and reads key and mouse sequences.

: `ideil-gui` — the macOS app ({file}`IdeilGui/Main.lean`)

  This program is the same editor in a native window, drawn with Metal and AppKit. It has the
  pixel chrome, web views for blueprints and the manual, and rendered math. The app bundle
  `IDEiL.app` is this program. When it starts as `ideil-gui --viewer <url>`, it is only a web
  view. The terminal editor uses this mode to show a site
  ({ref "arch-sites-viewer"}[The Viewer for the Terminal Editor]).

: `ideil-engine` — the engine worker and tool ({file}`EngineMain.lean`)

  With `--serve`, this program is the process in which the default engine elaborates Lean.
  Without it, the program is a command-line tool that runs one engine query on a file. The engine
  tests use this tool ({ref "arch-engine-tool"}[The `ideil-engine` Tool]).

The app also contains two programs for `#cad`. `cad-entry` ({file}`CadEntry.lean`) is the Lean and
the Lake of the app's own installation, with which a project is checked and built outside the
editor. `cad-measure` measures a solid from data on a pipe, and it loads no code of the project
({ref "arch-cad"}[CAD Inside IDEiL]).

The build makes the terminal editor and the app two times each from the same modules:

* as the *product* (`ideil-product` and `ideil-gui-product`, with the roots {file}`ProductMain.lean`
  and {file}`IdeilGui/ProductMain.lean`). The bundle contains this build.
* as the *test build* (`ideil`, `ideil-gui`, with the roots above). This build also obeys the
  test hooks that the suites use. The hooks are step scripts, injected input, a URL program, the
  shell of the terminal panel, shots and background instances.

The product reads none of these hooks and does not contain their names
({ref "arch-gui-launch"}[Launch and the Bundle]).

The editor also starts and supervises other programs. It starts each one only through its own
process layer ({ref "arch-rt-proc"}[Processes]), and never on the UI thread. The picture is drawn
from the code. A start that can run the code of a folder must have a permit
({api}`Ideil.Rt.Permit`), and only the trust decision makes a permit. The picture lists the
declarations that call it. The lists of the reach gate ({file}`LeanTests/Reach/Allow.lean`) name
every other start, and the picture puts each start under the process that it starts:

:::drawn IdeilManual.Figures.Arch.processPicture
The app and what it starts. Each start by the app goes through the primitives of the runtime
layer. A start of the code of the folder must have a permit, and restricted mode never gives one.
A box with "started by" shows a process that the library `CadView` or the program `cad-entry`
starts. These two do not use the runtime layer for their starts.
:::


IDEiL also serves sites over loopback HTTP from inside its own process
({ref "arch-project-serve"}[Serving Sites]).

# The Layers
%%%
tag := "arch-overview-layers"
%%%

The code is a stack of layers, with one directory for each layer. The directory of the user
interface holds two layers. The picture is drawn from the layer table ({file}`scripts/layers.txt`)
and from the real imports of the modules. Each edge is an import that the table permits directly.
The label of an edge is the number of module imports between its two layers. The build of the
manual fails if a module has no layer or imports a module above its own layer.

:::drawn IdeilManual.Figures.Arch.layerGraph
The layers, with the number of modules in each and of imports along each permitted edge.
:::


: `Ideil.Core`

  The text buffer, undo, the document record and its file rules, small shared helpers, the
  regular-expression engine. {ref "arch-core"}[The Text Core], {ref "arch-regex"}[Regular
  Expressions].

: `Ideil.Lang`, `Ideil.Term`

  Languages: the Lean lexer and six other lexers, declaration heads, the math scanner, TeX as
  Unicode, the abbreviation table. The terminal: the screen model and its GUI layers, display
  width, terminal output, keys and input decoding, the terminal emulator.
  {ref "arch-lang"}[Languages and Lexers], {ref "arch-term"}[The Terminal Layer].

: `Ideil.Edit`

  Editing operations on buffers: Unicode abbreviations, indentation, comments, line and word
  operations, bracket matching, the line diff. {ref "arch-edit"}[Editing Operations].

: `Ideil.UI`, the core

  The editor. This layer holds:

  * the state and events of the editor ({ref "arch-ui-state"}[State and Events])
  * the reducer and its command handlers, commands and key maps
    ({ref "arch-ui-reducer"}[The Reducer and Commands])
  * the features ({ref "arch-ui-editing"}[Editing and Navigation],
    {ref "arch-ui-workspace"}[Around the Editor])
  * the views ({ref "arch-ui-views"}[Layout and Cell Views])
  * the pixel chrome and hit tests ({ref "arch-ui-chrome"}[Pixel Chrome and Hit Testing])
  * themes and the math preview.

  This layer is pure. {ref "arch-ui"}[The User Interface] is its map.

: `Ideil.Rt`

  The runtime calls of IDEiL through small C shims, and the IR interpreter.
  {ref "arch-rt"}[The Runtime Layer].

: `Ideil.Kernel`, {api}`Ideil.Engine`

  The verified re-check by con-leche. The engine interface and its three implementations, which
  give the re-check what they elaborated. {ref "arch-kernel"}[Kernel Checks],
  {ref "arch-engine"}[The Engines].

: `Ideil.Project`

  Workspaces and Lake, builds, files and search, git, settings, sessions and themes on disk.
  Blueprints, the site server, the viewer. {ref "arch-project"}[Project Services],
  {ref "arch-sites"}[Blueprints and Sites].

: The shell loop: {api}`Ideil.UI.App`, {api}`Ideil.UI.EngineBridge`, {api}`Ideil.UI.Launch`

  The loop that the terminal and the GUI share, and the engine bridge. The loop does the commands
  of the reducer with the project services. {ref "arch-ui-shell"}[The Shell Loop and the Engine
  Bridge].

: {api}`IdeilGui`

  The macOS shell. This layer holds:

  * the backend through AppKit and Metal, the threads and the frame loop
    ({ref "arch-gui"}[The GUI Shell])
  * rendering and input ({ref "arch-gui-render"}[GUI Rendering and Input])
  * menus and web views ({ref "arch-gui-native"}[Web Tabs and Native Integration])
  * the stub backend and scripted runs ({ref "arch-gui-testing"}[Testing the GUI]).

The rule is that a module imports only modules of its own layer and of the layers below it, along
the lines of the picture. No import goes up, and no two layers import each other. The left column
is pure Lean, but the raw mode of the terminal layer is not. Thus a build and a test of the core
of the user interface have no runtime, engine or file system in them. The right column is where
IDEiL meets the operating system and the elaborator.

The project services can use both columns. The reason is that they read and write the formats of
the user interface: settings, sessions, themes, the hits of the search. The shell loop on top
connects the
reducer to the project services. The table of layers is {file}`scripts/layers.txt`, and the gate
is {file}`scripts/layer-check.sh`, a stage of the QA suite. The gate fails on these items:

* an import that goes up
* a cycle between layers
* a module that the table does not place
* an import of the `Lean` library anywhere in the core of the user interface.

The table has no exceptions.

Two names do not follow their module, so that their many users did not have to change:

* The {name}`Ideil.Term.Event` of the reducer is defined in {api}`Ideil.UI.Event`. The reason is
  that one of its cases holds the message type of the user interface. The decoder of
  the terminal makes the narrower {name}`Ideil.Term.InputEvent`.
* {name}`Ideil.Core.Document.load` and `save` are defined in {api}`Ideil.Project.Document`,
  because they do IO.

The chapters tell you about these names where they are important.

# The Pure Reducer
%%%
tag := "arch-overview-reducer"
%%%

The user interface never does an effect. All of its behavior is one function,

```
  update : State → Event → State × Array Cmd
```

({name}`Ideil.UI.State.update`). A key press, a mouse event, a resize, a clock tick or the answer of
a background job is an {name}`Ideil.Term.Event`. The function `update` changes the current
{name}`Ideil.UI.State` and the event into the next state and a list of {name}`Ideil.UI.Cmd` values.
Examples of commands are save, quit, put this on the clipboard, open this file, start a build, and
run this asynchronous job. Examples of an asynchronous job ({name}`Ideil.UI.AppJob`) are a directory
list, a search of the project and a git call. Other examples are a site to serve and a session to
load.

A thin *shell* does the commands. The answer of a job comes back as one more event
({name}`Ideil.UI.AppMsg` inside {name Ideil.Term.Event.app}`Event.app`). All other messages from the
outside world also come back as events.

```
  input ─▶ Event ─▶ update ─▶ State′ + Cmds ─▶ the shell runs
  (keys,     ▲      (pure)                    the Cmds (IO)
   mouse,    │                                     │
   ticks)    └──── Event.app ◀─── jobs (tasks) ◀───┘

  State ─▶ views (pure) ─▶ Screen ─▶ ANSI text, or pixels
```

The terminal editor and the macOS app are two shells around the same reducer and the same views.
They also share the loop ({api}`Ideil.UI.App`: {name}`Ideil.UI.runWith`, {name}`Ideil.UI.tickOnce`,
{name}`Ideil.UI.runCmds`). A {name}`Ideil.UI.Platform` holds the differences: the clipboard, the
window title, the font size, the native file dialogs and the web views. The two shells also read
input and draw a frame differently.

```lean (name := overviewReducerEx)
open Ideil.Core Ideil.Term Ideil.UI in
#eval do
  let s := State.ofDoc
    { buf := Buffer.ofString "def x := 1" }
  let (s, c1) := s.update (.key .endKey)
  let (s, c2) := s.update (.key (.char '0'))
  let (_, c3) := s.update (.key (.ctrl 's'))
  IO.println s.buf.toString
  for (k, cs) in [("End", c1), ("0", c2), ("Ctrl-S", c3)] do
    IO.println s!"{k}: {cs.map reprStr}"
```

```leanOutput overviewReducerEx
def x := 10
End: #[]
0: #[Ideil.UI.Cmd.docChanged, Ideil.UI.Cmd.setTitle "IDEiL - untitled.lean*"]
Ctrl-S: #[Ideil.UI.Cmd.save]
```

A cursor movement asks for nothing. A typed character asks the shell to tell the engine and to
change the window title, because the document is now modified. Ctrl-S asks the shell to save. The
reducer itself wrote nothing to disk.

The rule gives three advantages:

* *Testability*. A test of the editor sends events to `update` and compares states, commands and
  frames, with no terminal and no window. Most tests of IDEiL work this way
  ({ref "arch-testing"}[The Test System]).
* *Two shells for the price of one*. Each feature written for the reducer works in the terminal
  and in the app.
* *Responsiveness by construction*. Because `update` cannot block, nothing that it does can stop
  the window. Slow work is a job by definition.

*Hooks* connect the engines, not commands ({name}`Ideil.UI.Hooks`). One time in each tick, the
shell gives the state to the engine bridge. The bridge finds edits and cursor moves and speaks to
the engine on its own tasks. It then returns updates, and the shell merges them into the state.
The bridge is part of the layer of the user interface, and its chapter tells about it.

# Threads
%%%
tag := "arch-overview-threads"
%%%

One thread owns the state: the UI thread, which runs the loop. Each iteration of the loop does
these steps:

1. It reads the input. The terminal editor waits at most 100 ms on standard input, and this wait
   is its clock tick. The app runs one iteration for each frame.
2. It collects the answers of finished jobs and the output of the terminal panel.
3. It sends all of these through `update`.
4. It runs the commands.
5. It polls the engine hooks.
6. It draws the frame.

All work that can take time runs in other places:

* Each asynchronous job is a task that answers with exactly one event. The loop collects the event
  when the job is finished.
* The engine bridge runs engine mutations one at a time. It also runs goal requests one at a time.
  Each request has a tag for what it asked for, so the bridge drops a late answer for an old
  cursor position.
* Each engine runs its own tasks:
  * the reporters and requests of the embedded engine
  * the readers of the out-of-process engines, and their stderr readers and waiters
  * the watchdog of the supervised engine.
* A build sends its output through two tasks and waits for the exit on a third task.
* The site server runs an accept loop and one task for each connection, at most 32 at a time.

IDEiL creates the tasks that block in a system call (a `read` on a pipe, a `poll`) with
`prio := .dedicated`. Thus each such task gets its own thread and does not hold a thread of the
pool of the runtime. State that more than one thread shares is an `IO.Ref`, which one side writes
and the other side reads. Where more than one side writes, a mutex holds the state (the write lock
of the engines). Each wait has a limit: a query to an engine, a subprocess run, a shutdown.

# Where IO Happens
%%%
tag := "arch-overview-io"
%%%

The aim of IDEiL is to be Lean down to the system calls. IDEiL also keeps a record of the places
where it is not Lean.

* The *reducer and the views* do no IO, and import neither `Lean.*` nor the engines. Their import
  closure is the core library, `Std`, and the pure modules of IDEiL. The layer gate checks this.
  The core of the user interface can import only the pure layers. Nothing that it imports,
  transitively, can come from the `Lean` library or from the runtime, kernel, engine and project
  layers. The user interface has its own copies of a few small types, for example diagnostic
  severities. Thus it does not use the types of the engine.
* *File, process, socket and pty calls* go through `Ideil.Rt` and its three C files of wrappers.
  Each wrapper makes one system call. A fourth C file, {file}`c/ideil_term.c`, is for the raw mode
  and the signals of the terminal ({ref "arch-rt"}[The Runtime Layer]). The policy is Lean.
* The IO of the toolchain (`IO.FS`, `IO.Process`, `Std.Internal`) occurs in a small number of
  named places. Each place has its reason on the allow list of {file}`docs/PURITY.md`. The places
  are these:
  * the pipes of the external engine to `lean --server`, because the toolchain types the LSP
    framing on its streams
  * the output stream of the terminal
  * `realpath(3)`
  * the capture of the printed output of a library.
* The *native layer of the GUI* (AppKit, Metal, WebKit) is C and Objective-C behind Lean
  bindings. Each of these files has fewer than a hundred lines.

{file}`scripts/purity-check.sh` enforces all of these rules:

* no runtime IO under {file}`Ideil/Rt/`
* in other files, no more uses than the count for each file on the allow list
* each C file has fewer than a hundred lines and is in the ledger
* each file that is not Lean has its documentation, down to its functions.

The manual publishes the ledger as its {ref "non-lean-surface"}[Non-Lean Surface] part.

# The Chapters
%%%
tag := "arch-overview-chapters"
%%%

The next chapters go up the stack, with one subsystem in each chapter. Each chapter tells you
these items:

* what the subsystem is for
* its data types and their invariants
* how control and data go through it
* why it has this design
* how to use it from your own code. The examples are compiled when this manual is built, and most
  of them also run.
* its limits and how it is tested.

Each chapter ends with the list of its modules. The user interface and the GUI shell each have
more than one chapter. Each of these two parts starts with a map of its chapters. The chapter
{ref "arch-cad"}[CAD Inside IDEiL] goes across the layers. It follows a solid from the text of a
file to its label and to its picture.
