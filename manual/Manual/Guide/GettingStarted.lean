/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import Manual.Meta

open Verso.Genre Manual
open IdeilManual

#doc (Manual) "Getting Started" =>
%%%
tag := "getting-started"
htmlSplit := .never
%%%

This chapter starts from zero and ends when you edit a Lean project. It tells you what IDEiL
must have, how to install it, how to open a project, and which keys to learn first.

# What You Need
%%%
tag := "requirements"
%%%

: Lean through elan

  IDEiL does not include its own Lean. It uses the toolchains that
  [elan](https://github.com/leanprover/elan) manages in `~/.elan`, in the same way as `lake` on
  the command line. Thus each project gets the Lean version that its {file}`lean-toolchain` file
  names. IDEiL itself runs on Lean 4.36.0. Install this toolchain one time with
  `elan toolchain install leanprover/lean4:v4.36.0`. You can edit, save and recover files
  without Lean. The editor tells you when a missing toolchain prevents a check.

: A Mac with Apple silicon, for the app

  IDEiL-CAD.app is built for macOS 26 or later on Apple silicon. The terminal editor is built and
  tested only on macOS. Its C files also have code for Linux, but no test runs on Linux.

# Install the App
%%%
tag := "install"
%%%

No binary of this app is published. You build it from a clone of the repository, on your own Mac:

```
git clone https://github.com/eric-vergo/IDEiL-CAD.git
cd IDEiL-CAD
bash scripts/bootstrap.sh
lake build
bash scripts/fetch-packages.sh
bash scripts/docs-build.sh
bash scripts/generator-build.sh --fetch
bash scripts/bundle-app.sh --no-books
```

`bootstrap.sh` installs elan and the toolchain. If it installed elan, open a new terminal before you
continue. `fetch-packages.sh` gets the full history of the pinned packages, which the build of the
app examines.

`bundle-app.sh` writes `dist/IDEiL-CAD.app`, with this manual in it. To install the app, copy it
to `/Applications`. The script refuses `--dmg` and `--install`, because they would put the app
there under the name `IDEiL.app` of another app. `bundle-app.sh` downloads nothing. A first
`lake build` clones the pinned packages when they are not on the machine.
{file}`scripts/generator-build.sh` builds the blueprint generator that the app includes. With
`--fetch`, it clones a package that is not on the machine. Without `--fetch`, it uses only the
checkouts that are already there. It looks for them in this order:

1. the folders named in `IDEIL_GENERATOR_SOURCES` (colon-separated)
2. the package folders of the checkout itself
3. the clones of the forks next to the checkout.

Without `--fetch`, if a package is not there, the build stops and gives the name of the package.
`--no-generator` builds the app without the generator, and `--no-books` without the Lean Language
Reference.

A copy that you built on your own Mac opens directly. The app has an ad hoc signature (with no
developer identity), and Apple does not notarize it. Thus macOS does not open a copy from a
different Mac the first time that you double-click it. On recent macOS
versions, macOS tells you that it cannot verify the app. To open the app on these versions:

1. Close the message.
2. Open *System Settings ▸ Privacy & Security*.
3. Scroll to the message about IDEiL near the bottom.
4. Click *Open Anyway*.
5. Confirm.

On older macOS versions, right-click the app (or Control-click it) and select {menu}[Open]. Then
confirm. macOS keeps your choice.

## The Disk Image's Window
%%%
tag := "install-dmg-window"
%%%

This repository makes no disk image. This section is about the disk image of IDEiL, the editor
without the CAD workspace, which the same scripts build in its own repository.

When you open the disk image, it shows one window. The window is drawn as a blueprint drafting
sheet in the colors of the app icon. It has these parts:

* *IDEiL.app* on the left and the *Applications* folder on the right, both as large icons in their
  corner brackets
* a gold arrow between them, with the text DRAG TO INSTALL
* the steps, in the NOTES block at the lower left
* the version and the architecture of this build, in the title block at the lower right.

The window has no toolbar, sidebar or status bar. While the disk is mounted, macOS shows the icon
of the app on the desktop and in the Finder sidebar. When the app is copied, eject the disk. Then
open IDEiL from Applications.

The build makes this window without control of Finder and without an open image.
{file}`scripts/dmg-build.sh` does these steps:

1. It creates a blank image.
2. It attaches the image in the scratch folder of the build. Nothing is mounted under `/Volumes`.
   Thus the desktop and the Finder sidebar do not show the image during the build.
3. It copies the app into the image.
4. It draws the picture for the version of the build (`ideil-art dmg`, which draws it in Lean).
5. It writes the layout file of the window ({file}`scripts/dmg-layout.py`).
6. It compresses the image.
7. It checks the result as supplied, attached read-only in the same scratch folder.

Next to the image, the script writes `IDEiL-<version>-arm64.dmg.sha256`. To make sure that a copy
is the one that was built, run `shasum -a 256 -c` on that file in the same folder.

# Open a Project
%%%
tag := "open-project"
%%%

IDEiL starts on its *Welcome* tab. This tab shows {menu}[Open Folder…], {menu}[Open File…] and
{menu}[New File], and then your recent folders and files. Open the folder of a Lake project. This
is the folder that holds its {file}`lakefile.lean` or `lakefile.toml`. You can also drop a folder or
a `.lean` file on the Dock icon of the app. Or you can select IDEiL under {menu}[Open With] in the
Finder.

Open a Lean file from the Explorer, or press {kbd}[Cmd-P] and type part of its name. IDEiL starts
an engine for the file. The diagnostics of the file come into view while Lean checks it. Lean
cannot check a project whose dependencies were never built. IDEiL tells you about this. To build
the project:

1. If the project uses Mathlib, run `lake exe cache get` in the project one time. You can use the
   *Terminal* panel for this ({menu}[Terminal ▸ Toggle Terminal]). This command downloads the
   Mathlib build, so you do not compile Mathlib.
2. Select {menu}[Lean ▸ Build Project] ({kbd}[Cmd-Shift-B]). This runs `lake build` and shows its
   output in the *Build* panel.

Move the cursor into a proof. The infoview then shows the goals at that position. Hover over a
name to see its type and docstring. {kbd}[F12] goes to its definition.

# The First Keys
%%%
tag := "first-keys"
%%%

These keys are sufficient for a first day. Each command is in the command palette. Thus the
first key is the one key that you must remember.

: {kbd}[Cmd-Shift-P] or {kbd}[F1]

  The command palette: all commands by name, with their keys.

: {kbd}[Cmd-P]

  Go to a file of the folder by name.

: {kbd}[Cmd-Shift-O]

  Go to a declaration of the current file.

: {kbd}[F12]

  Go to the definition of the name at the cursor. {menu}[Go ▸ Back] goes back.

: {kbd}[Cmd-K Cmd-I]

  Show the hover (type and docstring) of the name at the cursor ({kbd}[F4] in the terminal).

: {kbd}[Ctrl-Space]

  Completion.

: {kbd}[Cmd-.]

  Quick fixes: the code actions of Lean at the cursor, for example "Try this" suggestions.

: {kbd}[Cmd-Shift-Enter]

  Show or hide the infoview.

: {kbd}[Cmd-Shift-B]

  Build the project with Lake.

: {kbd}[Cmd-R]

  Restart the engine (for example, after you build a dependency again).

: {kbd}[Cmd-F] and {kbd}[Cmd-Shift-F]

  Find in the file. Find and replace in all files.

To type Unicode, use the backslash abbreviations of other Lean editors. For example, `\to`
becomes `→`, `\a` becomes `α` and `\N` becomes `ℕ`. {menu}[Help ▸ Key Reference] lists all keys.

# The Terminal Editor
%%%
tag := "terminal-editor"
%%%

The terminal editor is the `ideil` program. Build it with `lake build` in the repository. Then
run it on a folder, on a file, or on the two:

```
.lake/build/bin/ideil ~/src/my-project
.lake/build/bin/ideil ~/src/my-project/MyProject/Basic.lean
```

This `ideil` is the test build. The test suites control it through test hooks (environment
variables, {ref "scripted-runs"}[Testing and Scripted Runs]). `bundle-app.sh` also writes a
terminal editor next to the app, `dist/ideil`, from `lake build ideil-product`. That copy is the
product build, which obeys none of the test hooks.

Next to the product copy, `bundle-app.sh` writes links to the engine worker in `IDEiL-CAD.app`. Thus
`dist/ideil` runs the supervised engine with the worker of the app. A copy of the `dist` folder
keeps the links. When you move `dist/ideil` away from the app, it finds no worker. It then checks
files with the embedded engine, in its own process. When it starts, it tells you this on the
message line: `Supervised engine unavailable (ideil-engine (the engine worker) not found beside
this program): using the embedded engine.` The message then gives the differences:

* Lean checks one file at a time, so it checks a hidden tab again when the tab comes into view.
* The Scratchpad runs no `#eval` and no `#cad`.
* No restart stops a computation that does not end.
* A crash in the code of a file stops the editor.

The `ideil` in `.lake/build/bin` has the worker next to it and runs the supervised engine.

The two copies have the same commands, menus and panes as the app, with {kbd}[Ctrl] for
{kbd}[Cmd]. The `≡` button at the top left opens the menus. The mouse works in terminals that
report it. Web pages, such as a blueprint or this manual, open in a small viewer window when you
are at the Mac. Otherwise they open in your browser. `--engine supervised|embedded|external`
selects the engine.

{ref "tui"}[The Terminal Editor] lists the other options.

# Where to Go Next
%%%
tag := "next-steps"
%%%

The other chapters of this guide tell you about each part of IDEiL. To learn how IDEiL works
inside, or to use one of its parts in your own program, read the
{ref "architecture"}[Architecture] part.
