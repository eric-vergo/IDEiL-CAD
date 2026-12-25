/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import Manual.Meta
import Manual.Guide
import Manual.Architecture
import Manual.Api
import Manual.ProvedProperties
import Manual.ProvedPictures
import Manual.Gallery
import Manual.WorkspaceIsR3
import Manual.NonLean
import Manual.ThisBuild
import Manual.Licences
import PILeanVersoManual

open Verso.Genre Manual
open IdeilManual
open PILeanVerso.Manual

#doc (Manual) "The IDEiL Manual" =>
%%%
shortTitle := "IDEiL"
tag := "ideil-manual"
%%%

:::hero
![The IDEiL logo shows a solid gold turnstile on a teal and navy tile](-verso-data/ideil-logo.png)

*IDEiL*

An IDE for Lean, written in Lean.

A desktop app and a terminal editor for Lean 4 projects, built from one Lean code base.
:::

*Lean books:* [The Lean Language Reference](https://lean-lang.org/doc/reference/latest/) ·
[more ways to learn Lean](https://lean-lang.org/learn/). When IDEiL shows this manual
({menu}[Help ▸ Documentation]), these links open the books that come with IDEiL. More Lean
books and games are in {menu}[Help ▸ Library].

IDEiL is an editor for Lean 4. Almost all of its code is written in Lean. This includes the text
buffer, the lexers, the terminal renderer, the Lean engines and the project services. It also
includes the user interface and the drawing of the app. A small set of C and Objective-C files
connect it to the operating system.
It edits Lean files with live elaboration, goals in the infoview, hovers, completion, go to
definition and code actions. It builds Verso blueprints and shows them next to the code. It runs
as a native app on macOS 26 or later on Apple silicon, and as a terminal editor.

The app of this repository is *IDEiL-CAD*. It is IDEiL with a workspace for solid modeling. You
write a part as Lean text, and the CAD view shows its solid beside the file. The app is a
prototype. {ref "cad"}[Computer-Aided Design] starts with a first part, and
{ref "cad-limits"}[Known Limits of the CAD Workspace] tells you what does not work yet. The other
chapters call the editor by the name IDEiL.

This manual describes IDEiL for the people who use it and for the people who want to build on it.
Many of its modules were written new, and they are designed for use alone in other programs.
Examples are a pure text buffer and editor core, and a terminal layer written in Lean. A client for
the language server of Lean and a static site server in the process are also examples. The reference
parts document them module by module.

:::cards
*{ref "cad"}[Computer-Aided Design]* Parts, sketches and lofts as Lean text, with the solid next
to the file. What the word beside each number means.

*{ref "user-guide"}[User Guide]* How to install IDEiL and open a project. How to edit Lean with the
infoview next to you, and work with blueprints, in the app or in the terminal.

*{ref "architecture"}[Architecture]* How IDEiL is assembled. The layers, the pure reducer at the
center of the UI, the engines that talk to Lean, and the shells around it.

*{ref "api-reference"}[API Reference]* The public declarations of each module with their
docstrings, generated from the source, for use in other programs.

*{ref "non-lean-surface"}[Non-Lean Surface]* The few files that are not Lean (the C and
Objective-C shims, the scripts): what each does and why it is not Lean.
:::

*How to read this manual.* The *User Guide* is for a reader who used an editor for Lean before and
wants to start with IDEiL. An example of such an editor is VS Code with the Lean 4 extension. Start
with {ref "overview"}[IDEiL at a Glance] and {ref "getting-started"}[Getting Started]. The
*Architecture* part is for readers who want to change IDEiL or use a part of it. It explains the
design, and the *API Reference* holds the details.

Keys are written as they are on a Mac, with the key caps that the app shows in its menus.
{kbd}[Cmd-Shift-P] opens the command palette, and {kbd}[Cmd-K Cmd-I] is a chord of two keys. In
the terminal editor, {kbd}[Ctrl] replaces {kbd}[Cmd]. A menu item is written
{menu}[Help ▸ Documentation], and a command is written as the command palette lists it,
{cmd}[Help: Documentation]. Each menu item is also a palette command.

*The language of this manual.* The prose of this manual uses ASD-STE100 Simplified Technical
English, a controlled form of English with short sentences and a limited vocabulary. It uses
American spelling. Technical names do not change: Lean names, file names, commands, keys, and the
labels and messages that IDEiL shows. A label or a message keeps the spelling that the product
shows.

:::callout "tip"
This manual is part of IDEiL itself. {menu}[Help ▸ Documentation] opens it in a tab next to your
code, without a network. Its search box (at the top of each page) finds pages and declarations by
name.
:::

{include 1 Manual.Guide}

{include 1 Manual.Architecture}

{include 1 Manual.Api}

{include 1 Manual.ProvedProperties}

{include 1 Manual.ProvedPictures}

{include 1 Manual.WorkspaceIsR3}

{include 1 Manual.Gallery}

{include 1 Manual.NonLean}

{figure_list}

{include 1 Manual.ThisBuild}

{include 1 Manual.Licences}
