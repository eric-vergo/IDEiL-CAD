/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import VersoManual
import Manual.Meta

open Verso.Genre Manual
open IdeilManual

#doc (Manual) "The macOS App" =>
%%%
tag := "mac-app"
htmlSplit := .never
%%%

IDEiL-CAD.app is a native Mac application. It has these features:

* a real menu bar
* the file dialogs of the system
* Retina drawing
* full screen
* the Dock
* Open With of the Finder
* web views from WebKit.

This chapter covers what is specific to the app. {ref "install"}[Getting Started] explains how to
install it.

# What the App Needs
%%%
tag := "mac-install"
%%%

The app contains IDEiL itself, but it does not contain Lean. IDEiL itself is the editor, the engine
worker, its fonts and icons, the fonts of KaTeX for the math preview, and this manual. Like `lake`,
the app uses the toolchains that elan manages in `~/.elan`. You can edit, save and recover
files without Lean. For checks with the engines of IDEiL, install Lean 4.36.0. If the required
toolchain is missing, the editor gives the reason in the message line.

When the app starts, it puts these folders first on its `PATH`:

* the `bin` of IDEiL's own toolchain if installed
* `~/.elan/bin`
* the `bin` of Homebrew.

Thus the `lake` and `git` that the app runs are the ones that your shell finds. The app runs
nothing to find them.

The app is signed ad hoc and not notarized. The first time that you open a copy that you downloaded
or built on another Mac, you must give it permission. {ref "install"}[Install the App] describes
how. On recent macOS versions, use *System Settings ▸ Privacy & Security ▸ Open Anyway*. On older
versions, use a right click and {menu}[Open].

# Opening Files from the Finder and the Shell
%%%
tag := "mac-open"
%%%

IDEiL-CAD.app declares `.lean` files and folders as documents that it can open. Thus you have these
ways to open them:

* Drop a folder or a `.lean` file on the Dock icon of the app, or choose
  {menu}[Open With ▸ IDEiL] in the Finder.
* In a shell, run `open -a IDEiL MyProject/` to open a folder, or `open -a IDEiL Basic.lean` to
  open a file.

A document that you send to the running app opens in its window. A folder becomes the workspace. A
file opens in a tab, with its project if no folder is open yet.

To pass options or environment variables, start the executable of the app directly, or use the
flags of `open`:

```
open -a IDEiL-CAD --env IDEIL_ENGINE=external ~/src/my-project
/Applications/IDEiL-CAD.app/Contents/MacOS/IDEiL --engine external ~/src/my-project Main.lean
```

If you start the app from the Finder, it has no folder until you open one. If you start it from a
shell with a folder or files, it works as the terminal editor does with the same arguments.

# The Menu Bar
%%%
tag := "mac-menus"
%%%

The menu bar has the application menu. Then it has {menu}[File], {menu}[Edit], {menu}[View],
{menu}[Go], {menu}[Lean], {menu}[Git], {menu}[Blueprint], {menu}[Terminal], {menu}[Window] and
{menu}[Help]. Each command menu item shows the key of its command. If you choose the item, it does
exactly what the key does. The macOS items belong to the system:

: {menu}[IDEiL]

  * {menu}[About IDEiL] (the version and the credits)
  * {menu}[Hide IDEiL] ({kbd}[Cmd-H])
  * {menu}[Hide Others] ({kbd}[Cmd-Option-H])
  * {menu}[Show All]
  * {menu}[Quit IDEiL] ({kbd}[Cmd-Q]), which asks first about unsaved changes.

: {menu}[Window]

  * {menu}[Minimize] ({kbd}[Cmd-M])
  * {menu}[Zoom]
  * {menu}[Bring All to Front].

  macOS adds {menu}[Enter Full Screen] to the View menu.

{ref "menu-map"}[The Menus] lists every entry of every menu.

# The Help Menu
%%%
tag := "help-menu"
%%%

: {menu}[Help ▸ Documentation] — {cmd}[Help: Documentation]

  This command opens the documentation in a web tab beside your code. The tab shows a page that
  lists this manual and the Lean book that comes with the app. This book is *The Lean Language
  Reference* for Lean 4.36.0, with its authors, its license and its source.

  All of it is part of the app and is served from your machine. Thus it works offline. The search
  box at the top of every page of the manual or the Reference finds pages and declarations by name.
  The *Open in Scratchpad* link after each example of the Reference puts the code of the example
  into the Scratchpad. Links to other sites (the Lean tutorials, the source of a book) open in
  your browser.

  While the tab of the documentation is open, the command selects that tab and stays on the page
  that the tab shows. The *Documentation* button of the activity bar does the same. In the
  terminal editor, the documentation opens in the viewer window or your browser.

: {menu}[Help ▸ Proved Properties] — {cmd}[Help: Proved Properties]

  This command opens the first page of the Proved Properties chapter directly. In a released app,
  the release writes each page of this chapter from the verdict of the proofs check. Each page shows
  each theorem, its statement as Lean printed it, its docstring and its axioms. The statement is in
  a box with the caption "Statement, as Lean printed it". Lean can leave out implicit arguments,
  arguments that have their default value, and universe levels. The docstring is in a different
  box with the caption "Description by the authors. Not checked." The pages hold no script, and the
  app runs no script in them. Thus they always follow the light or dark appearance of the system,
  and not the theme that you select in the manual.

  The command opens the chapter as an ordinary page of the documentation. The app makes no claim
  of its own about these pages, and it shows no mark for them. The code of the app is not part of
  what the release checks. Thus the app cannot tell you that the pages are the pages of the
  release. When the release was built, its final verification compared each page of the chapter
  in the bundle and in the disk image with the pages that the verdict gives. To check the pages
  yourself, use the source of the release. The first page of the chapter names its source tree.
  The release notes name the commit and the digest of the trusted base. The app also keeps this
  digest as `trusted_base_sha256` in its file `Contents/Resources/BUILD-INPUTS.json`. In a
  checkout of that commit, first run `bash scripts/release-build.sh --trusted-digest` with the
  commit, before you run other scripts of the source. Make sure that it prints the same digest.
  Equal digests show that the scripts that check the release are the files of the list that was
  reviewed for the release. They do not show that these scripts are correct. This command is
  also a script of the source. If you do not trust the source, read the script before you run it,
  or calculate the digest with the program in {file}`docs/MAC-APP.md`. Then run
  `python3 -I -S scripts/proved-pages.py same` on the folder `Contents/Resources/docs/html-multi`
  of the app, with `manual/proved-chapter.json --origin release --tree` and the source tree. Then
  run `bash scripts/proofs-check.sh` to check that file against a new sealed build. This second
  check needs a Mac with `/usr/bin/cc`, git and python3 from the Xcode Command Line Tools or from
  Xcode. It needs a macOS 26 SDK that the linker of the Lean toolchain reads, in the SDK folder of
  the Command Line Tools or of Xcode in the Applications folder. Xcode 27 alone does not have such
  an SDK. It needs the Lean toolchain that
  {file}`lean-toolchain` names, installed with elan. It also needs full git clones of the
  packages in {file}`lake-manifest.json`. Run `bash scripts/fetch-packages.sh` to make them
  before the check. The check needs approximately 8 GB of free disk space, which includes the
  toolchain. The file {file}`docs/MAC-APP.md` in the source gives all the steps. Each page has a
  footer with the build identity. Except for this footer, the group pages match the published
  chapter for the same source tree. The first paragraph also differs on the first page.
  It tells you who wrote the chapter. In a bundle of a checkout or a test bundle, it says
  that the bundle is not a release.
  A page can show a check mark in its own content. That mark is part of the page, not a statement
  of the app. The other pages of the manual are documentation, not checked claims. Another page
  can show a link with the same name that goes to a different page. Thus use this command to open
  the chapter.

: {menu}[Help ▸ Library] — {cmd}[Help: Library]

  This command gives access to Lean books and games to read or download
  ({ref "library"}[The Library]).

: {menu}[Help ▸ Key Reference] — {cmd}[Help: Key Reference]

  This command shows every command that has a key, with its keys, as a list over the window.
  {kbd}[Up], {kbd}[Down] and the wheel scroll the list. {kbd}[Esc] or a click outside the list
  closes it. The {ref "key-reference"}[Key Reference] chapter has the same table for the app and
  the terminal.

: {menu}[Help ▸ Verify This Build] — {cmd}[Help: Verify This Build]

  This command checks the app against the records of what went into it and what came out, file by
  file. It says if the app matches the records ({ref "verify-this-build"}[Verify This Build]).

: {menu}[Help ▸ About IDEiL] — {cmd}[Help: About IDEiL]

  This command shows the version. In the menu of the app, it is the About panel of macOS, with the
  credits.

macOS adds a search field at the top of the Help menu that finds menu items by name.

# The Window
%%%
tag := "mac-window"
%%%

The title of the window is the name of the active file. The title is `Basic.lean • — IDEiL` while
the file has unsaved changes. The title bar and the title row of IDEiL are one band, as in VS Code.
`IDEIL_TITLEBAR=native` keeps the standard macOS title bar instead.

Drag any edge or corner to resize the window, also the top ones. Where the pointer turns into a
resize arrow, a press resizes the window, as in any app. Elsewhere on the title row, a press moves
the window. A double click zooms the window, or minimizes it, as set in System Settings.

The window redraws at every step while you resize it, at the refresh rate of the display. The panes
keep their proportions. The editor keeps its scroll, as the editor of VS Code does. The text stays
where it is, unless the window grows past the room that the lines on screen must have. Then the
lines move to fill the window. The cursor can end up outside the view until you move it.

Full screen works as in any app. Use the green button or {menu}[View ▸ Enter Full Screen].

The app draws with the GPU at the resolution of the display. The editor text is Menlo, or the font
that {env}`IDEIL_GUI_FONT` names. The rest of the window uses the UI font of the system, as in
VS Code.
