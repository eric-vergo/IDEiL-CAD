/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import Manual.Meta
import Manual.Guide.Overview
import Manual.Guide.GettingStarted
import Manual.Guide.Window
import Manual.Guide.Files
import Manual.Guide.HostileProjects
import Manual.Guide.Editing
import Manual.Guide.Search
import Manual.Guide.Lean
import Manual.Guide.Infoview
import Manual.Guide.Math
import Manual.Guide.Blueprint
import Manual.Guide.Cad
import Manual.Guide.CadLimits
import Manual.Guide.Marks
import Manual.Guide.Markdown
import Manual.Guide.Git
import Manual.Guide.TerminalPanel
import Manual.Guide.Themes
import Manual.Guide.Settings
import Manual.Guide.Tui
import Manual.Guide.MacApp
import Manual.Guide.OwnSource
import Manual.Guide.Troubleshooting
import Manual.Guide.KeyReference
import Manual.Guide.CommandReference
import Manual.Guide.Environment

open Verso.Genre Manual
open IdeilManual

#doc (Manual) "User Guide" =>
%%%
tag := "user-guide"
%%%

This part tells you how to use IDEiL. It has chapters about these topics:

* solids, sketches and lofts in the CAD view
* the window and its parts, files and tabs, and the editor functions
* Lean and the infoview, the math preview and blueprints
* themes and settings, the terminal editor and the Mac app
* complete references of the keys, the commands and the environment variables.

This part assumes that you know Lean 4 and that you used an editor for it before. It does not
assume that you know how IDEiL works inside.

:::cards
*{ref "overview"}[IDEiL at a Glance]* The two editors, the parts of the window, and the
engines that run Lean for you.

*{ref "getting-started"}[Getting Started]* Install the app or build it from source, open your
first project, and learn the most important keys for the first day.

*{ref "cad"}[Computer-Aided Design]* A first part from an empty file, the CAD view, sketches, lofts,
STEP files, and what the words beside a number mean.

*{ref "cad-limits"}[Known Limits of the CAD Workspace]* What leancad, the CAD view and the sketches
cannot do yet, and what to do in such a case.

*{ref "lean"}[Working with Lean]* Diagnostics, hovers, go to definition, completion, code
actions, building with Lake, the sorry tracker and the scratchpad.

*{ref "infoview"}[The Infoview]* The goals at the cursor, the expected type and the messages.
How to pin and pause the infoview.

*{ref "math"}[Math Preview]* TeX in comments, docstrings, Markdown and Verso, typeset in place
while you edit.

*{ref "blueprint"}[Blueprints and Web Tabs]* Build, open and navigate a Verso blueprint next to
your code. IDEiL keeps it fresh when you save.

*{ref "marks"}[What the Marks Mean]* What a check mark, a green node and the word *proved*
report, and the one thing no tool checks.

*{ref "key-reference"}[Key Reference]* Every key of the app and of the terminal editor,
generated from the code.

*{ref "troubleshooting"}[Troubleshooting]* What to do when Lean, a blueprint, a key or the
terminal does not work correctly.
:::

{include 1 Manual.Guide.Overview}

{include 1 Manual.Guide.GettingStarted}

{include 1 Manual.Guide.Cad}

{include 1 Manual.Guide.CadLimits}

{include 1 Manual.Guide.Window}

{include 1 Manual.Guide.Files}

{include 1 Manual.Guide.HostileProjects}

{include 1 Manual.Guide.Editing}

{include 1 Manual.Guide.Search}

{include 1 Manual.Guide.Lean}

{include 1 Manual.Guide.Infoview}

{include 1 Manual.Guide.Math}

{include 1 Manual.Guide.Blueprint}

{include 1 Manual.Guide.Marks}

{include 1 Manual.Guide.Markdown}

{include 1 Manual.Guide.Git}

{include 1 Manual.Guide.TerminalPanel}

{include 1 Manual.Guide.Themes}

{include 1 Manual.Guide.Settings}

{include 1 Manual.Guide.Tui}

{include 1 Manual.Guide.MacApp}

{include 1 Manual.Guide.OwnSource}

{include 1 Manual.Guide.Troubleshooting}

{include 1 Manual.Guide.KeyReference}

{include 1 Manual.Guide.CommandReference}

{include 1 Manual.Guide.Environment}
