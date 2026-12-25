/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import Manual.Meta

open Verso.Genre Manual
open IdeilManual

#doc (Manual) "IDEiL at a Glance" =>
%%%
tag := "overview"
htmlSplit := .never
%%%

IDEiL is one program with two forms. *IDEiL-CAD.app* is a native macOS application. Its window has
these parts:

* tabs and a file tree
* the infoview
* a panel for problems, builds and a terminal
* web tabs for blueprints and documentation
* a menu bar.

*`ideil`* is the same editor in a terminal. It has the same commands, keys and panes, and it draws
them with characters. Thus it works over SSH and in all terminal emulators. The two forms run the
same Lean code for all tasks other than drawing and input.

# The Window
%%%
tag := "overview-window"
%%%

From left to right, an IDEiL window has these parts:

: The side bar

  The *Explorer* shows the files of the folder, and an *Outline* of the active file is below it.
  The activity bar at its edge changes the side bar to *Search*, *Source Control* or *Blueprint*.
  The activity bar also opens the *Documentation*.
  {kbd}[Cmd-B] shows or hides the side bar.

: The editor groups

  One or two groups of tabs, side by side. {kbd}[Cmd-\\] splits the editor. A tab holds a file, a
  diff, an image, a Markdown preview or the theme editor. It can also hold a web page, such as a
  blueprint or this manual.

: The infoview

  The goals and messages at the cursor. IDEiL updates them when you move the cursor and when you
  type. {kbd}[Cmd-Shift-Enter] shows or hides the infoview. You can pin it to one position.

: The panel

  The panel is below the editors. It has these views:

  * *Problems*: all diagnostics of the open files
  * *Build*: the output of `lake build` and of blueprint builds
  * *Terminal*: a shell
  * *Search*: find and replace in files
  * *References*, the Comparator *Audit*, the Lean *Scratchpad* and the *Sorries* of the project.

The command bar is at the top. It shows the path of the file and the command palette. The status
bar shows the cursor position, the language, the state of the engine and the number of
diagnostics. The status bar is hidden until {menu}[View ▸ Status Bar] shows it. When the status
bar is hidden, each Lean tab shows the check state of its file. You can use all parts of the
window with the mouse, from the menus and from the keyboard.

# Lean, Live
%%%
tag := "overview-engines"
%%%

IDEiL elaborates the file that you edit while you type. It shows the results where you look:

* errors and warnings, underlined in the text and listed in the margin
* the goal state in the infoview
* the type and the docstring of a name when you hover over it
* completion, go to definition, find references and rename
* the code actions of Lean ({kbd}[Cmd-.]).

An *engine* does this work. IDEiL has three engines:

: Supervised (the default)

  A worker process, `ideil-engine --serve`, that runs the elaborator of Lean. If the worker
  crashes or uses all of its memory, IDEiL starts a new worker. Your editor continues to run.

: Embedded

  The elaborator of Lean in the editor process itself. This engine starts fastest, but it
  shares the memory of the editor.

: External

  The `lean --server` of the toolchain, which IDEiL uses through the language server protocol, as
  other editors do. This engine uses the Lean version that a project asks for, if that toolchain
  is installed. The tests run it on Lean 4.3.0, 4.8.0, 4.34.1, 4.35.0 and 4.36. An older server
  does not answer some requests, and IDEiL then turns off those functions
  ({ref "toolchains"}[Which Engine a Project Gets]).

Each project uses its own toolchain (its {file}`lean-toolchain` file, through elan). IDEiL asks
Lake for the paths of the imports of a file. Thus the dependencies of a project, Mathlib
included, work as they do on the command line.

# Blueprints
%%%
tag := "overview-blueprints"
%%%

A *blueprint* is a mathematical document that follows a formalization. It has statements, proofs
and their dependency graph, with links to the Lean declarations that formalize them. IDEiL
builds Verso blueprints (`lake exe vbp build`). It serves the result from the editor itself and
shows it in a tab next to your code.

From a declaration, {menu}[Blueprint ▸ Reveal in Blueprint]
opens its node. From a node, its Lean link opens the declaration. IDEiL builds the blueprint again
when you tell it to, or each time that you save if you set that option to on.

# Solids
%%%
tag := "overview-cad"
%%%

A Lean file can also hold a part. `#cad` gives the volume, the area and the boundary of a solid,
with a word beside each number that tells you how far you can rely on it. The CAD view shows the
solid next to the file. In the CAD view you can also draw a sketch and change the kind of a loft.
{ref "cad"}[Computer-Aided Design] starts with a first part, and {ref "cad-limits"}[Known Limits of
the CAD Workspace] tells you what does not work yet.

# What Is Inside
%%%
tag := "overview-inside"
%%%

Almost all of IDEiL is Lean. These parts are written in Lean:

* the text buffer and the editor functions
* the lexers and the terminal renderer
* the file, process and network calls of the runtime
* the engine clients
* the project services (Lake, git, search, the blueprint server)
* the user interface and the drawing of the GUI.

A small set of C and Objective-C files connect IDEiL to the operating system. They give raw
terminal mode, some system calls, AppKit, WebKit and Metal for the drawing. Each of these
files has fewer than a hundred lines. The {ref "non-lean-surface"}[Non-Lean Surface] part lists
each file with its reason.

The user interface is a pure function. It takes the current state and
an event, and it returns the next state and a list of effects. Because of this, you can test all
of the editor without a screen. The {ref "architecture"}[Architecture] part gives the full
description.
