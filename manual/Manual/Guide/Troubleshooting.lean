/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import Manual.Meta

open Verso.Genre Manual
open IdeilManual

#doc (Manual) "Troubleshooting" =>
%%%
tag := "troubleshooting"
htmlSplit := .never
%%%

This chapter gives answers to the most frequent questions. Each section has the questions about
one topic. These places usually tell you what is wrong:

* the notification at the bottom right
* the tab of the file: its mark, and its hover with the engine and check items
* the status bar, when it is shown ({menu}[View ▸ Status Bar]).

The Build tab shows what Lake printed.

# Lean
%%%
tag := "trouble-lean"
%%%

: The file says its imports are out of date, or to build first.

  Lean checks a file only if its imports are built. To build the imports:

  1. If the project uses Mathlib, run `lake exe cache get` in the Terminal panel. This command
     downloads the Mathlib build files, so you do not compile Mathlib.
  2. Press {kbd}[Cmd-Shift-B] to run `lake build`.

  When the build is complete, IDEiL restarts the engine of the file.

: I rebuilt a dependency in a terminal and Lean still sees the old version.

  Press {kbd}[Cmd-R] to restart the engine. Lean then loads the imports again.

: A feature says `… is not available on Lean v4.x: its server does not answer …`.

  The external engine checks the file. This engine is the Lean language server of the project. The
  server of that Lean version has no answer for the request (for example, rename on Lean 4.3).
  IDEiL tells you this one time and keeps the feature off for the project. All other features
  work. IDEiL uses the external engine in these cases:

  * The project uses a Lean version that is different from the version of IDEiL (4.36.0). The
    notification tells you this when the project opens.
  * The file has more than 10,000 lines.
  * You selected the external engine.

  See {ref "toolchains"}[Which Engine a Project Gets].

: A file's Lean worker `stopped with a fatal error`, or `crashed again`.

  The Lean server of the project stopped the check of that file. The engine item shows
  `external ✗ stopped […]`.

  * `stopped with a fatal error`: usually the build of one of the imports of the file failed. The
    first error of the file names it. Correct the import and build the project ({kbd}[Cmd-Shift-B],
    or {kbd}[F7] in the terminal). The engine restarts when the build is complete. Or press
    {kbd}[Cmd-R] to restart the engine.
  * `crashed again after it was started again`: the worker crashes each time on this text (a stack
    overflow or a fault in the worker). An edit or {kbd}[Cmd-R] starts it again.

  Until the worker starts again, the file shows no goals, and requests about the file get no
  answer immediately.

: The project's {file}`lean-toolchain` is not read: `cannot resolve the toolchain of …`.

  IDEiL reads the control files of a project ({file}`lean-toolchain`, the lakefile, the
  `settings.toml` of elan) before you trust the folder. Thus it reads only regular files of at
  most 4 KiB (64 KiB for the elan settings). IDEiL does not read a file that is a symbolic link, a
  FIFO or a device, or a file that is larger. The message gives the reason: "cannot resolve the
  toolchain of /x: /x/lean-toolchain is a symbolic link". Replace the link with a copy of its
  target file.

: A file says `toolchain v4.x is not installed`.

  The project names a toolchain that elan does not have. IDEiL does not install toolchains. Install
  the toolchain with `elan toolchain install v4.x`. The message gives the command. Until you
  install it, the Lean of IDEiL can check the file outside the project if Lean 4.36.0 is
  available. This check does not find the imports of the project
  ({ref "toolchains"}[Which Engine a Project Gets]).

: The status bar says `engine: - (no toolchain)` (with the bar hidden, the file's tab shows no check
mark).

  Read the message line. If it names the missing toolchain of IDEiL, see the instructions
  for Lean 4.36.0 below. If the project has no {file}`lean-toolchain` file and elan gives
  no installed toolchain for the folder, do one of these steps:

  * Add a {file}`lean-toolchain` file.
  * Set the default toolchain of elan in a terminal (`elan default leanprover/lean4:v4.36.0`).
  * Install the toolchain that elan names.

: The engine shows `○` and nothing happens.

  The process of the engine does not answer. On macOS, the usual cause is a system prompt. The
  prompt asks if IDEiL can read a folder (Documents, Desktop, an external disk). Answer the prompt.
  The engine then continues. If there is no prompt, press {kbd}[Cmd-R] to start a new engine.

: An `#eval` never finishes, or the machine runs out of memory.

  Press {kbd}[Cmd-R] to stop the `#eval`. With the supervised engine, IDEiL replaces the worker
  process, and the editor keeps your text. IDEiL also replaces the worker automatically when the
  worker becomes too large while it is idle.

: Elan is missing, or Lean 4.36.0 is not installed.

  You can edit, save and recover files. A tab that needs the missing toolchain has no engine.
  If you set `LEAN_SYSROOT`, check that it names an absolute path to a Lean 4.36.0 installation.
  Otherwise, IDEiL looks for that version under elan and on `PATH`. To install elan, use its
  [instructions](https://github.com/leanprover/elan). Then run
  `elan toolchain install leanprover/lean4:v4.36.0`.

# Blueprints
%%%
tag := "trouble-blueprint"
%%%

: {cmd}[Blueprint: Open] says `No Verso blueprint in this workspace`.

  IDEiL looks for a `BlueprintMain.lean` or a `VbpMain.lean`, or for VersoBlueprint in the
  dependencies of the project. A `blueprint/` folder alone is not a Verso blueprint. A project
  without a Verso blueprint gets a site generated from its build
  ({ref "blueprint-generated-site"}[A Site for Any Project]). This is also true when its
  `blueprint/` folder is a LaTeX (leanblueprint) blueprint, which IDEiL does not build. The build
  itself is `lake exe vbp build`. Run this command in the Terminal panel to see if the project
  builds its blueprint.

: The blueprint build fails.

  The Build tab has the output of VersoBlueprint. A `file:line:col` in that output is a link. After
  you correct the error, run {cmd}[Blueprint: Rebuild (force)]. This command builds even when
  IDEiL thinks that the site is fresh.

: A node's Lean link, or Reveal in Blueprint, does not find the declaration.

  The links must come from a VersoBlueprint that writes them into the pages. Without these links,
  Reveal uses the manifest of the site. IDEiL finds a declaration that you added after the last
  build when you build the blueprint again.

# The App
%%%
tag := "trouble-app"
%%%

: macOS says the app cannot be opened.

  The app has an ad hoc signature and Apple does not notarize it. On recent macOS versions, try to
  open the app one time. Then click *Open Anyway* in *System Settings ▸ Privacy & Security*. On
  older versions, right-click the app one time and select {menu}[Open]
  ({ref "install"}[Install the App]).

: A key does nothing.

  macOS keeps some keys for itself:

  * {kbd}[Cmd-Space] (Spotlight)
  * {kbd}[Ctrl-Space] when it changes the input source
  * {kbd}[Ctrl-Left] and {kbd}[Ctrl-Right] (the spaces of Mission Control)
  * {kbd}[Cmd-H] (Hide).

  Set the system shortcut to off in System Settings, or use the command from the palette or the
  menus. In the editor, {kbd}[Cmd-Left] and {kbd}[Cmd-Right] always go to the start and the end of
  the line, as in all Mac text fields.

: Where are the app's error messages?

  If you start the app from a shell, the app writes its error messages to the shell. For a start
  from the Finder, use `open --env IDEIL_GUI_STDERR=log -a IDEiL`. The app then writes the messages
  to `ideil-gui-stderr-<pid>.log` in `$TMPDIR`. This is your own private temporary folder. The app
  never writes them to a shared folder, and it removes an empty log.

  The log is always a new file (`ideil-gui-stderr-<pid>-<n>.log` when the name is in use). The app
  removes its other files in `$TMPDIR` when it exits. One day after an app was killed, IDEiL
  removes the files of that app.

: I want to start from a clean slate.

  Quit IDEiL. Delete the files under `~/.config/ideil-cad/` that you want to reset (see
  {ref "config-dir"}[Files IDEiL Keeps]). For each file that IDEiL does not find, it starts with
  its defaults.

# The Terminal Editor
%%%
tag := "trouble-tui"
%%%

: Colors look wrong.

  IDEiL selects the color depth from `COLORTERM` and `TERM`. If your terminal can show 24-bit
  color but does not say so, set `IDEIL_COLORS=24`. Over SSH, make sure that the connection sends
  `TERM`.

: Some keys do not work.

  Many terminals send the same bytes for different keys ({kbd}[Ctrl-Shift-P] as {kbd}[Ctrl-P],
  {kbd}[Ctrl-J] as {kbd}[Enter]). Thus the terminal editor has its own keys for some commands, for
  example {kbd}[F1] for the palette. The {ref "key-reference"}[Key Reference] lists them. For
  {kbd}[Alt] keys, the terminal must send {kbd}[Option] as {kbd}[Alt] (Meta). In Terminal.app,
  this is a profile setting.

: Copy does not reach the system clipboard.

  The terminal must accept the OSC 52 escape sequence. In some terminals, you must set this
  function to on (in tmux: `set -g set-clipboard on`).

: I cannot select text with the mouse.

  IDEiL takes the mouse. Hold the override key of your terminal while you drag (often
  {kbd}[Option] or {kbd}[Shift]). Or start IDEiL with `IDEIL_NO_MOUSE=1`.

# Math
%%%
tag := "trouble-math"
%%%

: A formula is shown as TeX.

  IDEiL shows the source while the cursor or the selection is in the formula. It also shows the
  source when the formula has an error. Hover over the formula to see the message of KaTeX. Also
  make sure that the formula is in a place where IDEiL recognizes math
  ({ref "math-syntax"}[Where Math Is Recognized]). Math is not recognized in code, and in Verso text
  only as `` $`…` ``. If the preview is off, {cmd}[Lean: Toggle Math Preview] sets it to on.
