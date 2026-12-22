/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import VersoManual
import Manual.Meta

open Verso.Genre Manual
open IdeilManual

#doc (Manual) "Environment Variables" =>
%%%
tag := "environment"
htmlSplit := .never
%%%

Environment variables change the behavior of IDEiL for one run. They do not change its files. You
can use them to try another engine, to keep a test away from your settings, or to tune the worker
of the engine. They all start with `IDEIL_`. Set them in the shell before `ideil`, or for the app
with the `--env` flag of `open`:

```
IDEIL_ENGINE=external ideil ~/src/my-project
open -a IDEiL --env IDEIL_THEME=light --env IDEIL_MATH_PREVIEW=off ~/src/my-project
```

This chapter lists every variable that IDEiL reads. The build of the manual checks that none is
missing. A variable marked *App* applies only to IDEiL.app. The others apply to both editors.

# Lean and the Engines
%%%
tag := "env-lean"
%%%

These variables set how Lean runs. The options `--engine` and `--checker` on the command line have
priority over the variables.

IDEiL's own Lean toolchain has its library, its `lean` for a file that no project governs,
and its checker programs. The toolchain is the folder that `LEAN_SYSROOT` names when that variable
is set. Otherwise it is the elan folder for the Lean version that IDEiL was built with
(`ELAN_HOME`, default `~/.elan`).

Whatever folder that is, IDEiL takes the verdict of the second checker only from the checker
program that this IDEiL was built with. The build records the size and SHA-256 of `con-leche`.
IDEiL reads that program once and compares those bytes with the record. It runs the same bytes
from a private folder that it makes for the run. A program that differs gives `check: n/a` with
the reason (`unavailable:` on the command line), never a tick.

The same holds for the runtime libraries that the worker of the supervised engine loads from that
folder. They must be the libraries of the build. Otherwise IDEiL uses the worker that carries its
own runtime.

When you use the private Lake executable to build a file with `#cad`, each
measurement says “at compilation”. Lake can print that saved message later.
Both the private and stock executables can say `Replayed`. Stock Lake with
`--old` can repeat a saved result even after an input changes. Use the private
executable to check the current build. It checks the inputs of the job even
with `--old`. If it reports an untracked import, declare that module in the
project and rebuild. Opening a file in the editor checks the document itself.

:::table +header
* * Variable
  * Effect
* * {env}`IDEIL_CAD_STOCK`
  * Leave this unset. Its presence makes the private compiler use ordinary Lean
    without authorizing an exact CAD report.
* * {env}`IDEIL_ENGINE`
  * `supervised` (default), `embedded`, `external` or `off`. This sets the engine that checks Lean
    files ({ref "engines"}[Engines and Toolchains]). `off` opens files without Lean. An unknown
    name is an error. The embedded engine refuses a file whose imports bring precompiled code that
    it cannot load inside IDEiL, because running it there can stop IDEiL, and a file whose imports
    reach a project's own copy of the CAD view library, part of which IDEiL holds. It says that the
    supervised engine checks the file.
* * {env}`IDEIL_CHECKER`
  * `con-leche` (default) or `off`. This sets the independent checker that re-verifies the
    declarations of a file after a save ({ref "decl-status"}[Declaration Marks]).
* * {env}`IDEIL_TOOLCHAIN`
  * Test build only: a toolchain directory whose `bin` holds the checkers. The shipped app runs the
    checkers of IDEiL's own toolchain. The test build does the same by default.
* * {env}`IDEIL_DEBOUNCE_MS`
  * The number of milliseconds that IDEiL waits after the last keystroke before Lean checks the
    text again (default 200).
* * {env}`IDEIL_EMBEDDED_MAX_LINES`
  * Files longer than this number of lines use the external engine (default 10000). `0` means no
    limit.
* * {env}`IDEIL_EMBEDDED_MAX_IMPORTS`
  * The embedded engine switches to the external engine after this many loads of imports, because
    that memory is never freed (default 4). `0` means no limit.
* * {env}`IDEIL_EVAL_GUARD`
  * This sets what IDEiL does with a file that has `#eval` or `#cad` under the embedded engine.
    `warn` (default) says once that a runaway `#eval` or a slow `#cad` affects the editor.
    `external` checks such files with the external engine. `off` does nothing.
* * {env}`IDEIL_ELAB_ASYNC`
  * `0` sets the asynchronous elaboration of Lean to off in the embedded and supervised engines.
    It is on by default, as in the language server of Lean and in `lean`. With `0`, the engines use
    one thread for each file, which is slower on large files.
* * {env}`IDEIL_INTERP`
  * `off` means that IDEiL does not show `#eval` values in the messages of the embedded and
    supervised engines.
* * {env}`IDEIL_INFOVIEW_AUTO`
  * `off` means that the infoview does not open by itself when a file first has goals.
:::

# The Supervised Engine's Worker
%%%
tag := "env-worker"
%%%

These variables tune the worker process of the supervised engine. The defaults are correct for
most machines.

:::table +header
* * Variable
  * Effect
* * {env}`IDEIL_WORKER_RUNTIME`
  * `builtin` means that the supervised engine runs the built-in engine of IDEiL (`ideil-engine`)
    instead of the shared-runtime worker. IDEiL then does not load the plugins of Lake. Thus files
    that import precompiled packages (Verso documents, blueprints) check slower. By default, IDEiL
    uses the shared-runtime worker whenever the runtime libraries of the Lean toolchain are the
    libraries that IDEiL was built with. If they are not, IDEiL switches to the built-in engine by
    itself, with a message.
* * {env}`IDEIL_WORKER_EXE`
  * Test build only: the worker program, which runs with the arguments of the worker. The shipped
    app runs the shared-runtime worker (`ideil-engine-rt` next to IDEiL). If that program is not
    there, it runs `ideil-engine` next to IDEiL. The test build does the same by default.
* * {env}`IDEIL_WORKER_HELLO_MS`
  * The time that IDEiL waits for a new worker to answer before it says that the worker is not
    responding (default 10000 ms). The status line then says why. A worker that used no CPU since
    it started waits for something, for example when a macOS permission prompt waits for an answer.
    A worker that did not finish its start yet says so (the machine is busy).
* * {env}`IDEIL_WORKER_RSS_POLL_MS`
  * How often the memory and CPU watchdog looks at the worker (default 3000 ms). `0` stops the
    watchdog.
* * {env}`IDEIL_WORKER_GROWTH_MB`
  * IDEiL replaces an idle worker that grew by more than this since it loaded its imports (default
    2048 MB).
* * {env}`IDEIL_WORKER_MAX_RSS_MB`
  * IDEiL replaces an idle worker that is larger than this (default 60 % of the memory of the
    machine).
* * {env}`IDEIL_WORKER_GRACE_MS`
  * IDEiL never replaces a new worker for its memory in this time after the worker started
    (default 5000 ms).
* * {env}`IDEIL_WORKER_RESPAWN_GAP_MS`
  * IDEiL makes at most one replacement for memory in this interval (default 60000 ms).
* * {env}`IDEIL_WORKER_STUCK_MS`
  * IDEiL replaces a worker that keeps a processor busy this long after an edit while it has nothing
    to do (default 5000 ms). An example is an endless `#eval`.
* * {env}`IDEIL_WORKER_RESPAWN_ON_HEADER`
  * `0` means that IDEiL keeps the worker when the `import` lines of a file change. By default, a
    new worker loads the new imports.
* * {env}`IDEIL_WORKER_KERNEL_TIMEOUT_MS`
  * The time that the worker gets to export a file and to let con-leche check it. This time is
    added to the re-check's own limit (default 600000 ms).
* * {env}`IDEIL_SCRATCH_RSS_MB`
  * IDEiL stops a scratchpad command that makes the worker grow by more than this. It does this
    when it replaces the worker (default 8192 MB). `off` or `0` means no limit.
* * {env}`IDEIL_SCRATCH_RSS_POLL_MS`
  * How often IDEiL does this check while a scratchpad command runs (default 500 ms).
:::

# The Window and Its Look
%%%
tag := "env-look"
%%%

:::table +header
* * Variable
  * Effect
* * {env}`IDEIL_THEME`
  * The theme at start ({ref "theme-file"}[The Theme File]). If the variable is unset, IDEiL uses
    the saved theme or the default. The values are `light`, `dark`, a path to a theme file, or
    `off` (the default theme, with no theme file read or written).
* * {env}`IDEIL_MATH_PREVIEW`
  * `on` or `off` for the math preview in this run. This does not change the saved choice.
* * {env}`IDEIL_ERROR_LENS`
  * `off` means no error lens.
* * {env}`IDEIL_CHROME`
  * `on` or `off` for the VS Code style chrome (title row, activity bar, breadcrumbs, status items)
    in this run. By default, it is on in the app and off in the terminal, unless the settings file
    says otherwise.
* * {env}`IDEIL_COMMAND_BAR`
  * `on` or `off` for the title row. By default, it is always on in the app, and on from 100
    columns in the terminal.
* * {env}`IDEIL_GUI_FONT`
  * App: a `.ttf` or `.ttc` font for the editor text instead of Menlo. A path that is not a file
    keeps Menlo. IDEiL says so in the status bar and on the standard error.
* * {env}`IDEIL_GUI_SIZE`
  * App: the size of the first window in character cells, `COLSxROWS` (default `140x40`).
* * {env}`IDEIL_TITLEBAR`
  * App: `native` keeps the standard macOS title bar instead of the unified one.
* * {env}`IDEIL_PX_CHROME`
  * App: `off` draws the chrome of the window with the character grid, as the terminal does.
* * {env}`IDEIL_CODICONS`
  * App: the icon font (by default, the bundled Codicons). `off` shows text glyphs.
* * {env}`IDEIL_LOGO`
  * App: the logo of the Welcome tab (a PNG). `off` shows the title alone.
* * {env}`IDEIL_FILE_ICONS`
  * App: the file of drawn file icons (by default, the bundled one). `off` shows the glyphs.
* * {env}`IDEIL_GUI_LIVE`
  * App: `off` stops the redraw while you resize the window. IDEiL stretches the old frame until
    you release the mouse button.
:::

# Files, State and Tools
%%%
tag := "env-files"
%%%

These variables set where IDEiL keeps what it remembers ({ref "settings"}[Settings and Files]) and
which outside programs it uses. A path moves the file. `off` means that IDEiL does not read or
write it.

:::table +header
* * Variable
  * Effect
* * {env}`IDEIL_HOME`
  * This is the folder of every settings file (default `~/.config/ideil-cad`). The files are config,
    theme, recent files and folders, sessions, and command and scratchpad history. The folder also
    holds the workspace trust records (the file `trust`) and the blueprint cache. `off` keeps none.
    If you move the folder, the trust records move with it. IDEiL trusts what the `trust` file of
    the given folder lists. Thus set this variable only to a folder of your own. The web views then
    keep no website data. Each file below has its own variable, and that variable still has
    priority. A `HOME` that is unset, empty or not an absolute path also means no settings folder
    ({ref "no-settings-folder"}[Without a Settings Folder]).
* * {env}`IDEIL_CONFIG`
  * The settings file (default `~/.config/ideil-cad/config`). A path also moves the other settings
    files and the blueprint cache next to it, unless {env}`IDEIL_HOME` is set. With a path or
    `off`, the web views of the app keep no website data.
* * {env}`IDEIL_SESSION`
  * The folder of the per-project sessions (default `~/.config/ideil-cad/sessions`).
* * {env}`IDEIL_RECENT`
  * The recent-files list (default `~/.config/ideil-cad/recent`). The recent folders are the file
    `projects` beside it.
* * {env}`IDEIL_SCRATCH_HISTORY`
  * The history of the scratchpad (default `~/.config/ideil-cad/scratch`).
* * {env}`IDEIL_RECOVERY`
  * `off` means no recovery copies of unsaved changes, and none restored at the start. A quit with
    unsaved files then asks. By default, IDEiL keeps the copies in `recover/` of the settings
    folder. With no settings folder, it keeps them in `ideil-cad-recover/` of the temporary folder.
* * {env}`IDEIL_BLUEPRINT_CACHE`
  * The blueprint freshness records (default `~/Library/Caches/ideil-cad/blueprint` on macOS). `off`
    keeps them in memory.
* * {env}`IDEIL_AUTOBP`
  * The declarations that Blueprint: Extract from Code reads (default
    `~/Library/Caches/ideil-cad/autobp` on macOS). `off` keeps them in memory.
* * {env}`IDEIL_AUTOBP_TIMEOUT_MS`
  * How long one extraction can take before IDEiL ends its process (default 600000, which is ten
    minutes).
* * {env}`IDEIL_BLUEPRINT_GENERATOR`
  * Test build only: the verso-blueprint `vbp` that generates a site from code. It must know
    `code-site`. `off` means none. The shipped app uses the generator that it includes. If that
    generator is not there, it uses the project's own VersoBlueprint build. The test build
    does the same by default.
* * {env}`IDEIL_SITE_CON_LECHE`, {env}`IDEIL_SITE_CON_RON`
  * Test build only: a program that the kernel replay of the generated site runs instead of the
    `con-leche` or `con-ron` of the project toolchain. These are the stand-in checkers of the
    replay flow. The shipped app gives the generator no checker from the environment. It runs the
    two checkers of the project toolchain.
* * {env}`IDEIL_SITE_KERNEL_CHECKER`
  * Test build only: the value of the switch of the generator for its kernel replay. The value
    `off` is valid. The generator refuses any other value with a reason. The shipped app passes
    none.
* * {env}`IDEIL_CODE_SITE_TIMEOUT_MS`
  * How long one generation of the site can take before IDEiL ends it (default 900000, which is
    fifteen minutes).
* * {env}`IDEIL_LIBRARY`
  * The folder of the downloads of the Library (default `~/Library/Caches/ideil-cad/library` on
    macOS). `off` stops the downloads, but the links still open.
* * {env}`IDEIL_TRASH`
  * Where the Delete of the Explorer, and the Remove and Update of the Library, put things. By
    default, this is the macOS Trash (through `/usr/bin/trash`). A folder is also possible. In a
    folder, nothing is replaced: a second item of the same name gets the next free name (`book 2`,
    `a 2.lean`). `off` deletes for good. The dialogs then say so, with the permanent-delete wording
    of VS Code.
* * {env}`IDEIL_DOCS`
  * The folder of the built manual that {menu}[Help ▸ Documentation] serves (by default, the one in
    the app). `off` stops it. IDEiL serves a manual named here without the bundled books.
* * {env}`IDEIL_BOOKS`
  * The folder of the Lean books that {menu}[Help ▸ Documentation] serves with the manual, with one
    site for each book (`reference/index.html`). By default, it is the folder of the app. `off`
    means that IDEiL does not serve the books.
* * {env}`IDEIL_SOURCE`
  * The folder of IDEiL's own source that the source links of the manual open, read-only. By
    default, it is the folder in the app. If that is not there, it is the checkout that a binary
    was built in. `off` stops the links ({ref "own-source"}[Reading IDEiL's Own Source]).
* * {env}`IDEIL_GIT`
  * `off` means no git integration.
* * {env}`IDEIL_TRUST`
  * The file of trusted folders for workspace trust. It has one path for each line. The default is
    `trust` in the settings folder. The value `off` is for the test build only. The shipped app
    treats it as unset. A folder that no line covers is in restricted mode. In restricted mode, git,
    Lake, the Lean engine and blueprint builds do not run. IDEiL does not serve a blueprint site
    that was built in the folder. The editor, the tree, search, Markdown, images and the terminal
    work as always. IDEiL asks before it trusts a folder ({ref "workspace-trust"}[Workspace Trust]).
    Trust is on by default. The shipped app reads only the file of the settings folder and ignores a
    path that is named here. If there is no settings folder and no file named here, a folder that
    you trust stays trusted until IDEiL quits. IDEiL says so once.
* * {env}`IDEIL_QUICKOPEN_IGNORED`
  * `show` means that Go to File also lists the files that {file}`.gitignore` ignores.
* * {env}`IDEIL_SHELL`
  * Test build only: the shell of the terminal panel. The default is `$SHELL`, or `/bin/zsh` if
    there is no `$SHELL`. The shipped app always uses this default.
* * {env}`IDEIL_SHELL_ARGS`
  * Test build only: the arguments of the shell, separated by spaces (default `-l`, a login shell).
    An empty value means no arguments.
* * {env}`IDEIL_OPEN_URL`
  * Test build only: the program that opens a URL in the browser. The default is `/usr/bin/open` on
    macOS and `xdg-open` on other systems. The shipped app always uses this default.
* * {env}`IDEIL_VIEWER`
  * Terminal editor: `off` opens web pages in the browser, never in the viewer window. `force`
    skips the check for a window session.
* * {env}`IDEIL_GUI_BIN`
  * Terminal editor, test build only: the `ideil-gui` program that serves as the viewer window. The
    shipped editor uses the one next to `ideil`. If that one is not there, it uses the one in
    `/Applications/IDEiL-CAD.app`. The test build does the same by default.
:::

# The Terminal Editor
%%%
tag := "env-terminal"
%%%

:::table +header
* * Variable
  * Effect
* * {env}`IDEIL_COLORS`
  * `16`, `256` or `24` for the color depth of the terminal. IDEiL then does not detect it from
    `COLORTERM` and `TERM`.
* * {env}`IDEIL_NO_MOUSE`
  * `1` leaves the mouse to the terminal (its own selection). IDEiL then has no mouse.
* * {env}`IDEIL_NO_ALT_SCREEN`
  * `1` draws on the normal screen instead of the alternate screen.
* * {env}`IDEIL_TERM_COLORS`
  * `off` means that IDEiL does not ask the terminal for its colors at start-up. The theme designer
    then reports the contrast against the terminal's own colors as not measurable.
:::

# Blueprints
%%%
tag := "env-blueprint"
%%%

:::table +header
* * Variable
  * Effect
* * {env}`IDEIL_BLUEPRINT_RESIDENT`
  * `off` means that every rebuild runs `vbp build` on its own. It does not use a resident build
    session.
* * {env}`IDEIL_BLUEPRINT_REPRODUCIBLE`
  * `off` means that IDEiL does not pass `--reproducible` to `vbp build`. By default, IDEiL passes
    it when the VersoBlueprint of the project supports it. Then rebuilds of unchanged pages are the
    same, byte for byte.
* * {env}`IDEIL_BLUEPRINT_RESIDENT_IDLE`
  * The number of minutes after which an idle resident build session ends (default 20). `off`
    means that it stays until IDEiL quits.
* * {env}`IDEIL_BLUEPRINT_TRACE`
  * A file to which IDEiL appends a line for every freshness check and blueprint build.
:::

# Testing and Scripted Runs
%%%
tag := "scripted-runs"
%%%

The tests of IDEiL drive the real app from scripts and inspect what it draws. These variables are
the interface of the tests.

Some variables drive the app or run a program in its place. These variables are *test hooks*. Only
the test build honors them. The test build is `lake build ideil ideil-gui ideil-engine-hooks` and
`scripts/bundle-app.sh --flavour test`.

Its window and terminal titles then end with "test mode". The shipped app (`dist/`, `lake build
ideil-product ideil-gui-product ideil-engine`) ignores them. Thus a program that can change your
environment cannot use them to drive IDEiL, or to run something whenever IDEiL opens a link. The
other variables here are diagnostics and work in both.

These are the test hooks:

* the step script, the demo, shots, the timed close, the unfocused look, injected input and
  background instances
* the two sub-point drawing tests ({env}`IDEIL_GUI_TILE_SHIFT`, {env}`IDEIL_GUI_SUBPT_SAMPLE`)
* the test catalog of the Library ({env}`IDEIL_LIBRARY_CATALOGUE`)
* these variables from other tables: {env}`IDEIL_OPEN_URL`, {env}`IDEIL_SHELL`,
  {env}`IDEIL_SHELL_ARGS`, {env}`IDEIL_WORKER_EXE`, {env}`IDEIL_BLUEPRINT_GENERATOR`,
  {env}`IDEIL_SITE_CON_LECHE`, {env}`IDEIL_SITE_CON_RON`, {env}`IDEIL_SITE_KERNEL_CHECKER`,
  {env}`IDEIL_GUI_BIN`, {env}`IDEIL_TRUST` and {env}`IDEIL_TOOLCHAIN`
* these variables of the table below: {env}`IDEIL_GUI_NO_DIALOGS`, {env}`IDEIL_WEB_TEST_URL`,
  {env}`IDEIL_WEB_EXTERNAL`, {env}`IDEIL_DOCS_BASE`, {env}`IDEIL_GOALS_DELAY_MS`,
  {env}`IDEIL_STATUS_BAR`, {env}`IDEIL_KEEP_CRASH_PORTS`, {env}`IDEIL_TRUST_HOLE`,
  {env}`IDEIL_SPAWN_LOG`, {env}`IDEIL_FAULT`, {env}`IDEIL_FAULT_HANG_MS`,
  {env}`IDEIL_WORKER_RSS_FAKE`, {env}`IDEIL_TEST_HOST_ID`, {env}`IDEIL_INPUTS_PACKAGES_FLOOR_MS`,
  {env}`IDEIL_INPUTS_COST_FLOOR` and {env}`IDEIL_SAVE_PLANT`.

{env}`IDEIL_GUI_SCRIPT` names a file of steps, one for each line:

* `wait <ms>`
* `key <name>`
* `type <text>`
* `mouse press|release|drag|wheel <col> <row>` (or `@<target>`, a named item of the window such as
  `@status:gotoLine` or `@web:back`)
* `move`
* `menu <Menu> <Item>`
* `resize`
* `shot <file.png>`
* `expect <probe> <op> <text>` (wait until the state of the window matches, else fail)
* `probe`
* `web <tab> <action>`
* `quit`.

The {file}`docs/QA-GUI.md` of the repository describes the format in full.

:::table +header
* * Variable
  * Effect
* * {env}`IDEIL_GUI_SCRIPT`
  * App: IDEiL runs the steps of this script file.
* * {env}`IDEIL_GUI_SHOT_DIR`
  * App: the folder for the relative `shot` paths of a script.
* * {env}`IDEIL_GUI_SHOT`
  * App: IDEiL saves one screenshot to this PNG file after {env}`IDEIL_GUI_SHOT_MS` milliseconds
    (default 6000).
* * {env}`IDEIL_GUI_SHOT_MS`
  * The delay of {env}`IDEIL_GUI_SHOT`.
* * {env}`IDEIL_GUI_SHOT_CANVAS`
  * `1` means that screenshots hold only the drawn canvas, without the native parts of the window.
* * {env}`IDEIL_GUI_QUIT_MS`
  * App: IDEiL quits after this number of milliseconds.
* * {env}`IDEIL_GUI_DEMO`
  * App: `1` plays a built-in demonstration.
* * {env}`IDEIL_GUI_NO_DIALOGS`
  * App, test build only: `1` uses the path prompt instead of the macOS file dialogs.
* * {env}`IDEIL_GUI_UNFOCUSED`
  * App: `1` draws the window of a scripted run as inactive. By default, the window counts as
    focused, for repeatable screenshots.
* * {env}`IDEIL_GUI_SCALE`
  * App: `1` draws at 1× even on a Retina display.
* * {env}`IDEIL_GUI_TILE_SHIFT`
  * App: `dx,dy` in hundredths of a point. IDEiL draws every tile of the cell canvas that far from
    its place. This is the test for the way that IDEiL draws at positions finer than a point.
* * {env}`IDEIL_GUI_SUBPT_SAMPLE`
  * App: `1` draws a fixed sample of rules, glyphs and canvas blocks at half points below the text
    of the editor in every frame. This is the same test.
* * {env}`IDEIL_LIBRARY_CATALOGUE`
  * A Library catalog file that IDEiL reads instead of the one that comes with IDEiL. Thus the book
    of a test can be a local repository (a test hook).
* * {env}`IDEIL_GUI_REFRESH`
  * App: IDEiL paces frames that follow each other (scrolling, a drag, a fade) at this number of
    frames per second (24 to 480). Without this variable, it uses the refresh rate of the display
    that the window is on. Tests use `60` for a 60 Hz display.
* * {env}`IDEIL_GUI_PACE`
  * App: `timer` paces frames with a timer at the refresh rate, not with the display link of the
    window. Without this variable, the display link paces them, and the timer paces them only when
    there is no display link. Tests use `timer` to compare the two.
* * {env}`IDEIL_GUI_BACKGROUND`
  * App: `1` runs a test instance in the background. It never becomes the active app, and its
    window is never on screen. The test scripts set it, so several scripted runs can go at once.
    `watch` is the same test instance, shown on screen for watch mode
    ({file}`scripts/watch.sh`).
* * {env}`IDEIL_WATCH_CAPTION`
  * App: with `IDEIL_GUI_BACKGROUND=watch`, a one-line caption below the window. It says which
    suite and flow runs. {file}`scripts/watch.sh` sets it.
* * {env}`IDEIL_WATCH_NORAISE`
  * App: with `IDEIL_GUI_BACKGROUND=watch`, `1` opens the window but does not bring it to the
    front. {file}`scripts/watch.sh` sets it after it brings another app to the front.
* * {env}`IDEIL_GUI_INJECT`
  * App: a file of input lines that the app replays as its own events (the real-input tests use
    it). `wheel <x> <y> l|p <ms> <dx>,<dy> …` lines give scroll events to the windowing
    library's own scroll input. `l` is for notches and `p` is for trackpad points. `ms` is the time
    between the events, and 0 is for one frame.
* * {env}`IDEIL_GUI_STDERR`
  * App: `log` writes the standard error to `ideil-gui-stderr-<pid>.log` in `$TMPDIR`. If `TMPDIR`
    is not set, IDEiL uses your own temporary folder, never the shared `/tmp`. Only you can read
    the file. IDEiL removes it when it is empty. If the variable is unset, the app keeps the
    standard error that it inherited (none for a Finder launch).
* * {env}`IDEIL_GUI_TRACE`
  * App: `1` logs the phases of the launch and the frame trace. For every drawn frame, it logs the
    timestamps, the layout as drawn and the wheel events. The timestamps are the start of the step,
    its event poll, the end of its work and the present. They also include the arrival of its first
    input and the pace. It also logs each commit of text that the native view refuses.
    {file}`scripts/trace-stats.py` reads the trace.
* * {env}`IDEIL_GUI_LIVE_LOG`
  * App: `1` logs the frames that IDEiL draws during a live resize. It logs the time of each part
    and the line of the frame trace for each frame. It also logs what the title row did with each
    press on it: a resize left to the system, a control, or a window drag.
* * {env}`IDEIL_GUI_LIVE_MARK`
  * App: `1` draws a small pattern that encodes the canvas size, to check captures for stretch.
* * {env}`IDEIL_WEB_TRACE`
  * App: `1` logs the calls and page events of the web views.
* * {env}`IDEIL_WEB_TEST_URL`
  * App, test build only: the address that {cmd}[View: Open URL in Web View…] starts with.
* * {env}`IDEIL_WEB_EXTERNAL`
  * App, test build only: `tab` keeps links to other sites in the web tab instead of the browser.
* * {env}`IDEIL_DOCS_BASE`
  * Test build only: the documentation site whose pages {cmd}[Go: Open Documentation] opens,
    instead of the site of Mathlib. Tests use a local copy.
* * {env}`IDEIL_GOALS_DELAY_MS`
  * Test build only: IDEiL delays the goals answer of the infoview by this number of milliseconds
    (for timing runs, default 0).
* * {env}`IDEIL_STATUS_BAR`
  * Test build only: `on` or `off`. It sets if the status bar shows when the settings file does
    not say. The app hides it. The test suites set `on`. This variable does not make the title say
    "test mode".
* * {env}`IDEIL_KEEP_CRASH_PORTS`
  * Test build only: `1` lets the programs that IDEiL starts (workers, the server of Lean, builds)
    keep a crash handler that they inherit. Without it, IDEiL resets the handler, as under the
    crash reporter of a terminal. A test that makes one of them crash on purpose answers the crash
    itself. Thus no crash report is written and no dialog shows.
* * {env}`IDEIL_TRUST_HOLE`
  * Test build only: the name of one workspace-trust gate to leave open. The gates are `engine`,
    `lake`, `git`, `blueprint`, `tex`, `image` and `symbols`. The trust suites check a deliberately
    hostile project once for each gate, with that gate alone open. They check that the detector of
    the check fires. Thus a detector that can never fire is found. A GUI flow does this for the
    gates that it can reach (`engine`, `lake`, `git`, `image`, `symbols`). Unit checks do this for
    `tex` and `blueprint`. The shipped app has no such switch.
* * {env}`IDEIL_SPAWN_LOG`
  * Test build only: a file that gets one line for each program that IDEiL starts. The line has the
    program as started, a tab and its working folder. It does not depend on what `PATH` holds. This
    is the record of the trust suites for every start.
* * {env}`IDEIL_BUILD_TRACE`
  * If set, IDEiL logs the processes that a build cancellation stops.
* * {env}`IDEIL_INTERP_DEBUG`
  * If set, IDEiL logs the work of the `#eval` display.
* * {env}`IDEIL_SPANS_CHECK`
  * `1` means that IDEiL checks the colored goal text of the infoview against the plain text of
    Lean and logs the differences.
* * {env}`IDEIL_FAULT`
  * Test build only: a fault to inject. It applies in the test build of the editor, and in the
    test build of the engine program (`ideil-engine-hooks`). `worker-hang-hello` makes the engine
    worker hang before it starts. `worker-exit-on-goals` makes it exit on the first goal request.
    `worker-keep-stdio` keeps the messages of an engine worker or a CAD worker on its standard
    input and output.
    `cad-file-alter` changes one byte of each file that the CAD worker wrote. `cad-file-vanish`
    removes each such file before IDEiL reads it. `cad-start-pause` makes the CAD view wait after
    it starts its worker. `cad-no-metal` makes the CAD view of the GUI use the picture of the CAD
    worker, as on a Mac without the Metal pass. `blueprint-throws` makes the blueprint command
    fail as an unforeseen error does. These are all the values. The shipped app, with its engine,
    reads none of the three variables.
* * {env}`IDEIL_FAULT_HANG_MS`
  * Test build only: how long `worker-hang-hello` hangs and `cad-start-pause` waits (default
    60000 ms).
* * {env}`IDEIL_WORKER_RSS_FAKE`
  * Test build only: a file whose number the watchdog reads as the memory of the worker in MB.
* * {env}`IDEIL_TEST_HOST_ID`
  * Test build only: 16 lowercase hex digits that IDEiL uses as the computer's id in the names of
    its recovery folders. A suite uses it to put a second computer on one settings folder.
* * {env}`IDEIL_INPUTS_PACKAGES_FLOOR_MS`
  * Test build only: IDEiL waits at least this number of milliseconds between two periodic
    questions about the build products under `.lake/packages` (default 0). A test with a small
    project uses it in place of the long interval of a project with many packages.
* * {env}`IDEIL_INPUTS_COST_FLOOR`
  * Test build only: `<file name>=<ms>`. IDEiL counts each periodic question about the build
    products of a followed file with this name as at least this number of milliseconds long. A
    test with a small project uses it in place of a large file whose questions are slow.
* * {env}`IDEIL_SAVE_PLANT`
  * Test build only: a text. When IDEiL saves a new file, it first writes the text of the tab to
    a new file next to the path. Then this variable makes a stand-in for a different program
    write its text at the path. A test uses it to show that the save then asks, and does not
    replace that file.
* * {env}`IDEIL_WATCH_THEN_LINE`
  * The `ideil-engine` test tool switches to its second file only after the engine elaborates this
    line of the first file.
* * {env}`IDEIL_WATCH_THEN_MS`
  * The delay of the `ideil-engine` test tool between its two files.
* * {env}`IDEIL_AEGUARD_LOG`
  * The log file of a test-only library that refuses Apple Events (never part of the app).
:::
