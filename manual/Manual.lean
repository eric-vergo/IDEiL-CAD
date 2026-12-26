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

#doc (Manual) "The IDEiL-CAD Manual" =>
%%%
shortTitle := "IDEiL-CAD"
tag := "ideil-manual"
%%%

:::hero
![The IDEiL logo shows a solid gold turnstile on a teal and navy tile](-verso-data/ideil-logo.png)

*IDEiL-CAD*

Solid modeling in Lean: a part is Lean text, with its solid beside it.

Built on IDEiL, the editor for Lean that is written in Lean.
:::

IDEiL-CAD is an app for solid modeling in Lean 4. You write a part as Lean text, and the CAD view
shows its solid beside the file. {cmd}[View: CAD Layout] adds a ribbon of tools above the two. In
this layout the file is the feature tree: each definition, each `#cad` command and each theorem is a
row, in the order of the text. Choose an operation in the ribbon, for example a hole. A form then
asks for its values and writes the operation into the file as Lean text. The app is a prototype.

A solid and its numbers are the results of a calculation by the kernel *leancad*, and the picture is
an approximation. A word beside each number tells you how far you can rely on it. With the word
*guaranteed* beside a volume, Lean checked a proof about the calculation: the volume of the recipe
lies in each interval that the calculation gives. You still trust Lean, its compiler and the
computer. The word *exact, not proved* tells you that the number is computed and has no proof.
{ref "cad-numbers"}[The Words Beside a Number] tells you what each word means. You can also write
theorems about a part. {ref "cad"}[Computer-Aided Design] starts with a first part, and
{ref "cad-limits"}[Known Limits of the CAD Workspace] tells you what does not work yet.

The app is built on *IDEiL*, an editor for Lean 4, and has all the functions of that editor. This
manual calls the editor by the name IDEiL. Almost all of the code of IDEiL is written in Lean. This
includes the text buffer, the lexers, the terminal renderer, the Lean engines and the project
services. It also includes the user interface and the drawing of the app. A small set of C and
Objective-C files connect it to the operating system.

IDEiL edits Lean files with live elaboration, goals in the infoview, hovers, completion, go to
definition and code actions. It builds Verso blueprints and shows them next to the code. It runs
as a native app on macOS 26 or later on Apple silicon, and as a terminal editor.

This manual is for the people who use the app and for the people who want to build on it. Many of
the modules of IDEiL were written new, and they are designed for use alone in other programs.
Examples are a pure text buffer and editor core, and a terminal layer written in Lean. A client for
the language server of Lean and a static site server in the process are also examples. The reference
parts document them module by module.

*Lean books:* [The Lean Language Reference](https://lean-lang.org/doc/reference/latest/) ·
[more ways to learn Lean](https://lean-lang.org/learn/). When IDEiL shows this manual
({menu}[Help ▸ Documentation]), these links open the books that come with IDEiL. More Lean
books and games are in {menu}[Help ▸ Library].

:::cards
*{ref "cad"}[Computer-Aided Design]* Parts, sketches and lofts as Lean text, with the solid next
to the file. What the word beside each number means.

*{ref "gallery"}[Parts and Their Theorems]* Parts with a proof about their shape, their fit, their
motion or their volume. What each theorem says, and what it does not say.

*{ref "user-guide"}[User Guide]* How to install the app and open a project. How to edit Lean with
the infoview next to you, and work with blueprints, in the app or in the terminal.

*{ref "architecture"}[Architecture]* How IDEiL is assembled. The layers, the pure reducer at the
center of the UI, the engines that talk to Lean, and the shells around it.

*{ref "api-reference"}[API Reference]* The public declarations of each module with their
docstrings, generated from the source, for use in other programs.

*{ref "non-lean-surface"}[Non-Lean Surface]* The few files that are not Lean (the C and
Objective-C shims, the scripts): what each does and why it is not Lean.
:::

*How to read this manual.* The *User Guide* is for a reader who used an editor for Lean before. An
example of such an editor is VS Code with the Lean 4 extension. Start with
{ref "overview"}[IDEiL at a Glance] and {ref "getting-started"}[Getting Started]. The two chapters
about CAD come directly after them, and then the chapters about the editor. If you know CAD and not
Lean, install the app and go to {ref "cad"}[Computer-Aided Design].

After the User Guide, {ref "gallery"}[Parts and Their Theorems] and
{ref "workspace-is-real-space"}[the chapter about the space of the CAD view] tell you what is
proved about parts and solids. The *Architecture* part is for readers who want to change IDEiL or
use a part of it. It explains the design, and the *API Reference* holds the details.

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

{include 1 Manual.Gallery}

{include 1 Manual.WorkspaceIsR3}

{include 1 Manual.Architecture}

{include 1 Manual.Api}

{include 1 Manual.ProvedProperties}

{include 1 Manual.ProvedPictures}

{include 1 Manual.NonLean}

{figure_list}

{include 1 Manual.ThisBuild}

{include 1 Manual.Licences}
