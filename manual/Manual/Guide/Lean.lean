/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Manual.Figures.Legend
import VersoManual
import Manual.Meta

open Verso.Genre Manual
open IdeilManual

#doc (Manual) "Working with Lean" =>
%%%
tag := "lean"
htmlSplit := .never
%%%

When you open a `.lean` file, IDEiL starts to check it. Lean elaborates the file from the top, and
the errors and warnings come into view while it continues. After that, Lean checks each edit again
200 ms after you stop typing. This chapter tells you about these items:

* what IDEiL shows you while Lean works
* the tools that use the answers of Lean: hovers, go to definition, completion, rename, code
  actions and the outline
* builds of the project with Lake
* the tools for the whole project: the sorry tracker, the scratchpad and the Comparator audit.

The goal view has its own chapter, {ref "infoview"}[The Infoview].

# Elaboration and the Engine
%%%
tag := "engine-status"
%%%

The status bar shows the engine of the file and its state, for example `supervised idle`. The bar
is hidden until you show it ({menu}[View ▸ Status Bar]). While the bar is hidden, the tab of the
file shows the state as a mark after its name. When you put the pointer on the tab, it shows the
engine and check items in words ({ref "status-bar"}[The Status Bar]):

: `idle`

  The engine states that it finished the check of the version of the file that it holds.

: `⟳`

  Lean works on the file. On a long file, the status shows how far Lean got. The errors found up
  to that point come into view while Lean still checks the remaining part.

: `✗`

  The engine failed: it did not start, or its process ended. The notification gives the reason.

: `○`

  The engine does not answer. The status gives the reason: "worker not responding: it has used no
  CPU since it started, as when a macOS permission prompt is waiting for an answer", or "worker not
  responding yet: it is still starting (the machine is busy)".

The item always shows the tab in front. After a switch, it shows the state of that tab from the
first frame. It shows `⟳` while the worker of a file starts, and `engine: -` for a tab without an
engine. It
never shows the state of the tab that you left.

The first time that you open a file of a project, Lake finds how to check the file
(`lake setup-file`). During this lookup, the status shows `(waiting for Lake's lookup)`. After
10 s, the message line says "Engine: still starting: Lake's lookup of this file (lake setup-file)
has taken more than 10 s". The embedded engine does not give this message; its status shows `⟳`
until Lake answers. A lookup that continues past its limit of ten minutes tells you this
("Lake's lookup of this file (lake setup-file) took longer than its 600 s limit"). It also names
{cmd}[Lean: Restart Engine], which creates the engine again with a new lookup.

You do not have to wait for that limit. {cmd}[Lean: Restart Engine] ends a lookup that still runs
and starts a new one. When you show a different file, a lookup that took more than 10 s ends, and
the file that you show gets its engine. Lake looks up the first file again when you come back to it.

The goals come into view while Lean still checks the file, when the check is past the line of the
cursor. Until Lean gets to the line that you look at, the infoview says `Waiting for Lean…`. It
does not show goals of an older text. The goals come when the check passes the line. IDEiL asks
for them one more time when the check ends. Immediately after an edit, before Lean has the new
text, the last goals stay, with `(updating…)` in the title.

{kbd}[Cmd-R] starts the engine again and checks the file from the start. The same command is
{cmd}[Lean: Restart Engine], a click on the status item of the engine, or the {menu}[Restart File]
button of the infoview. Use it after you build a dependency again outside IDEiL, so that Lean
imports the new version.

After a build that IDEiL ran itself, the engine restarts automatically if the file needs it. A file
needs it if its imports failed: it has an error on its first line, or the import warning of the
project. This is also true for a file whose tab is not shown. That file restarts when its tab is
shown again.

When you change the `import` lines of a file, Lean must load the imports again. This takes a short
time, and a few seconds for Mathlib.

## A Worker per Open File
%%%
tag := "engine-workers"
%%%

Each open Lean file has its own engine process (a *worker*), as with the server of Lean in VS Code.
IDEiL starts it the first time that the tab is shown and keeps it until you close the tab. You can
go back to a file through a different tab or the other editor group. You can also use {menu}[Go ▸
Back] after Go to Definition into a different file of the project.

The file then shows as it was, checked, and Lean does not check it again. This includes the marks of
its declarations. A worker whose file is not shown runs at a lower priority. Thus it never makes the
file in which you work slower.

There is no limit on the number of workers or on their total memory. Each worker keeps the imports
of its file in memory (some gigabytes for a file that imports Mathlib). Thus memory increases with
the open tabs. When you close a tab, IDEiL releases the memory of its worker. With more than one
worker, the status item of the engine shows how many there are and their total memory, for example
`supervised idle (pid 4711, 3 workers) rss=9312M`.

When you put the pointer on that item, it shows `3 engine workers, 9312 MB resident in total`. It
then shows the file and the size of each worker. The Lean server of a project shows as `Lean server:
<folder>`.

With two or more workers, the hover also tells you this. The pages that the workers share, the
imported `.olean` files, count in the size of each worker. Thus the total is more than the memory
that they use together. {cmd}[Lean: Show Engine Workers] shows the same list on the message line (in
the window and in the terminal).

When IDEiL needs the geometry of the solids of a file, it starts a second worker for that file, its
*CAD worker*. The CAD worker calculates the solids for the geometry. Thus a slow solid does not
delay the errors and the goals of the file. IDEiL starts the CAD worker only when it needs geometry.
IDEiL ends it in these cases:

* The file changes while the CAD worker calculates a solid. The result would be old.
* A scene or a picture takes more than 30 seconds.
* A module that the file imports was built again, or the settings of the project changed.
* The geometry is not necessary any more, or IDEiL quits.

The next request starts a new CAD worker, in about one second. A CAD worker of a file that imports
only the CAD library uses about 620 MB of memory. The compiled modules of Lean and of the library
are not in this number, because the system shares them between the workers. A CAD worker of a file
that imports Mathlib uses some gigabytes more.

If you delete, move or rename a file outside IDEiL, its worker stays while its tab is open. When
IDEiL reloads the file of a tab that is not shown from the disk, the tab sends the new text to its
worker immediately. Thus Lean checks it when you go back to it. When the toolchain of a project
changes, the old workers of its tabs stop the next time that each tab is shown. A worker of the new
version then starts.

A worker can stop because it crashed or because something outside killed it. A new worker then
immediately replaces it for that file, with your unsaved changes. Until the new worker checks the
file again, these things are true:

* The errors and warnings shown are the ones from before.
* The status item says `stale` (`supervised ⟳ stale`).
* The message line says that the worker was restarted.

# Diagnostics
%%%
tag := "diagnostics"
%%%

IDEiL shows errors, warnings and information messages in four places:

* Underlined in the text, with a wavy line in the color of the message.
* As an icon in the gutter, to the left of the line. A click on the icon shows the message. When
  Lean has fixes for the line, it also shows the list of fixes.
* With the *error lens*: the first line of the message, dimmed, at the end of its line.
  If a `#cad` has a warning and a volume, the volume comes first.
  {cmd}[View: Toggle Error Lens] ({menu}[View ▸ Error Lens]) sets it to off and on.
* In the *Problems* tab of the panel ({kbd}[Cmd-Shift-M]). This tab has each message of each open
  file, and the errors of the last build for files that are not open. {kbd}[Enter] or a click goes
  to one.

{kbd}[F8] (in the terminal also {kbd}[Ctrl-E]) moves the cursor to the next problem after it.
{kbd}[Shift-F8] moves it to the previous problem. The two keys go around from the end of the file
to the start. The *Messages* section of the infoview shows the full text of the messages at the
cursor. See {ref "infoview"}[The Infoview].

The status bar counts the errors and warnings of the open files (`⊗ 1 ⚠ 2`). When the bar is
hidden, the tab of each file shows its own count, and {menu}[View ▸ Problems] lists them all.

# Hovers
%%%
tag := "hovers"
%%%

Put the mouse on a name and its hover comes into view. The hover shows the signature (with the
colors of Lean), a rule, and the docstring rendered as Markdown. A {menu}[Go to Definition] link is
at the bottom. {kbd}[Cmd-K Cmd-I] (in the terminal also {kbd}[F4]) shows the hover of the name at
the cursor. A long hover scrolls with the wheel. Each key, edit or click closes it.

:::annotated IdeilManual.Figures.Shots.hover
The hover of a definition: its signature, its docstring, and a link to its definition.
:::

# Navigating Code
%%%
tag := "navigation"
%%%

: Go to Definition

  {kbd}[F12] (or {kbd}[Cmd-\]], or a {kbd}[Cmd] click on the name) opens the place where the name
  under the cursor is defined. This place can be in the same file or in a different file of the
  project. It can also be in a library (Mathlib, Batteries, the sources of Lean itself). Library
  files open read-only. A file of the sources of Lean itself is in the `src/` folder of an installed
  toolchain, found by its real path. Such a file asks no workspace-trust question, and {cmd}[Go
  Back] goes back from it immediately.

: Back and Forward

  Each jump keeps the position where you were. Jumps are Go to Definition, Go to Line, a jump from
  the Problems or References tab, and the outline. {cmd}[Go Back] goes back to that position, and
  {cmd}[Go Forward] goes forward again. In the app, use {kbd}[Ctrl--] and {kbd}[Ctrl-Shift--] (as
  in VS Code on macOS) or the arrows in the title row. In the terminal, use {kbd}[Alt-Left] and
  {kbd}[Alt-Right], or {kbd}[Ctrl-O].

: Find All References

  {kbd}[Shift-F12] lists each use of the name at the cursor in the *References* tab of the panel, in
  groups by file. A click goes to one. The uses in the open file come first. Then come the uses in
  each other built module of the project and its packages.

  The server of Lean finds them in the `.ilean` files of the build. A file that changed after the
  last build has the mark *edited since its build*, because its lines can have moved. The message
  tells how many modules of the project are not built. Their uses are not known until you build. If
  you ask while Lean still checks the file, the request waits (*Finding references when the file is
  checked…*) and then lists them all.

# Rename
%%%
tag := "rename"
%%%

{kbd}[F2] ({cmd}[Rename Symbol]) asks for a new name for the name at the cursor. The box starts
with the current name. IDEiL renames the name with the rename of Lean itself: the declaration and
each reference that Lean knows of, as one undo step.

# Completion
%%%
tag := "completion"
%%%

The completion list opens automatically after a `.`, and after you type two characters of a name
(not in comments and strings). {kbd}[Ctrl-Space] also opens it. Lean ranks the candidates.

While you continue to type, IDEiL filters them. The names that start with what you typed come first,
and then the other near matches. Each row shows the kind of the name. The selected row shows its
type next to the list.

{kbd}[Up] and {kbd}[Down] select. {kbd}[Tab] or {kbd}[Enter] inserts the selected name. A click
inserts the name that you click. {kbd}[Esc] closes the list. {kbd}[Ctrl-Space] stays {kbd}[Ctrl] on
a Mac, as in VS Code, because {kbd}[Cmd-Space] belongs to Spotlight.

:::annotated IdeilManual.Figures.Shots.completion
Completion after `Nat.su`: Lean's candidates, the selected one's type at the right.
:::

# Code Actions
%%%
tag := "code-actions"
%%%

Lean gives *code actions* for some messages. Examples are the replacement that a `Try this:`
suggestion proposes (from `exact?`, `simp?`, `decide`, and other tactics), a missing case, and
others. When the line of the cursor has code actions, a light bulb comes into view in the gutter.
The status bar shows the number of fixes and the shortcut. If space is tight, IDEiL shortens the
path and drops the check time. On narrower bars the check result takes priority over the shortcut.

{kbd}[Cmd-.] opens {cmd}[Quick Fix…]. {kbd}[Option-Enter], a click on the light bulb or a click on
the status item also opens it. It shows the actions, with the preferred action first. Actions that
IDEiL cannot apply give the reason. {kbd}[Enter] applies the selected action as one undo step.

# The Outline and Breadcrumbs
%%%
tag := "outline"
%%%

The *Outline* section under the Explorer lists the namespaces, sections and declarations of the
active file. It indents them by nesting, and each has an icon for its kind. A click goes to a
declaration, and the wheel scrolls the list. The section does not follow the cursor.

This is the same as the Outline view of VS Code with *Follow Cursor* off, its default. The section
starts at the first symbol and stays where the wheel leaves it. The symbol that the cursor is in
stays highlighted. {kbd}[Cmd-Shift-O] ({cmd}[Go to Symbol in File…], or {kbd}[Ctrl-T] in the
terminal) shows the same list in a quick pick, filtered while you type.

In the GUI, the section has one row for each symbol until you drag its sash. It then has at most
half the side bar, measured in points. While you resize the window, its header moves with the window
by points. A row that does not fit is cut at the bottom. The section does not jump by a row.

The outline is there when the file opens. IDEiL reads the declarations from the text itself. After
Lean checks the file, IDEiL replaces that list with the list of Lean. Markdown files list their
headings, TOML files their tables, Python and shell files their functions, and YAML files their
keys.

# Go to Symbol in Workspace
%%%
tag := "workspace-symbols"
%%%

{kbd}[Cmd-T] ({cmd}[Go to Symbol in Workspace…], or `#` typed in {cmd}[Go to File…]) searches the
declarations of the whole workspace. These are the declarations of the project, of its packages
(Mathlib, Batteries and others) and of the Lean toolchain. VS Code does the same search with the
language server of Lean. Type part of a name. The search starts 200 ms after the last key (as in VS
Code), and only one search runs at a time.

The best matches come first, each with its file. A port of the fuzzy scorer of VS Code sets their
order. Enter opens the declaration at its name (a file of a package or of the toolchain opens
read-only). Esc closes the list, and the cursor stays where it was. {cmd}[Back] goes back.

The declarations come from the `.ilean` files that Lake writes next to each built module. IDEiL
reads them in the background when the list first opens. This takes a few seconds for a project on
Mathlib.

Each search after that answers immediately. A module that is not built has no `.ilean` file. A row
above the results tells how many modules of the project are missing, for example `104 modules not
built: their symbols are missing`. {cmd}[Build Project] adds them.

The outline of an open Lean file replaces the declarations of its built module. Thus the search
finds a declaration that you added after the last build. A file can be edited after its build
(saved after the build, or with unsaved changes in its tab). A row from such a file ends with
`(edited since its build)`, because its line can have moved. The list shows an open file that you
reach through a symbolic link only one time.

For a project on a different Lean version, the list comes from the language server of that
version (`workspace/symbol`). If a server is too old to answer, IDEiL tells you one time, and the
search stays off.

# Breadcrumbs
%%%
tag := "breadcrumbs"
%%%

The bar above the text shows where the cursor is. It shows the folders, the file, and then the
namespace and the declaration that the cursor is in. A click on a folder opens {cmd}[Go to File…] on
that folder. A click on the file opens a menu (Reveal in Sidebar, Copy Path, the files next to it).
A click on a declaration opens the outline.

# Declaration Marks
%%%
tag := "decl-status"
%%%

To the left of the first line of a declaration, the gutter shows the state of that declaration:

:::table +header
* * Mark
  * Meaning
* * `–` (a dim dash)
  * The elaborator of Lean finished the proof without errors or `sorry`. con-leche did not accept
    this version. It is not a tick. It tells you only that nothing bad was reported. IDEiL shows it
    after the engine of the file finished a check after the tab was shown. The first check of a file
    can still run, for example because of a slow `#eval` lower in the file. A theorem above it then
    has no mark yet.
* * `✓✓` (green, or a single tick where the gutter is narrow)
  * con-leche (below) accepted it, in this version: a theorem or a definition. It is the only
    tick. IDEiL shows it only while the engine says that it finished this text. IDEiL does not
    show it while Lean checks the file again (after a restart, or when an import was built again).
    IDEiL never shows it for a file checked without the settings of the project.
* * `?`
  * uses `sorry`
* * `!`
  * has warnings
* * `✗`
  * has errors, or con-leche rejected it
* * `⟳`
  * Lean still checks it
:::

A click on a mark shows the same information in a notification. For `✗`, `?` and `!`, the click
also opens the Problems tab on that declaration. An edit in a declaration removes its mark until
Lean checks it again.

The kernel of Lean itself checks each declaration during the elaboration of the file, as in the
language server. IDEiL shows no mark and no status item for this check. The *check* label of the
status bar tells what the second checker found. When the bar is hidden, the label is in the hover
of the tab of the file. The mark of the tab then shows the verdict.

After each save, a second checker, con-leche, checks again in the background the declarations of
the file itself and all that they use. It also checks saved text when elaboration finishes,
even with errors, after either of these events:

* the file opened
* its engine started again ({cmd}[Lean: Restart Engine], an import that was built again, a worker
  that IDEiL replaced).
 The *check* label gives its verdict:

* `check: pending`
* `check: running`, with what the check waits for. It first writes the declarations for the
  checker, with all that they use. Then con-leche checks them, and the label gives their size, for
  example `con-leche checks 216 MB`. A file that uses much of Mathlib has hundreds of megabytes,
  and its check then takes from some seconds to minutes. You can edit during the check. An edit
  ends it, and the next save starts it again.
* `check: too large` when they are more than 1 GiB. The checker did not run, and the file
  gets no double tick
* then `check: con-leche ✓` with the number of declarations that it accepted
* `check: skipped: the file uses sorry` for a hole, or `check: skipped: error recovery` when
  Lean inserted a placeholder to continue after an error
* `check: partial · 1 declaration accepted · file declined (error recovery and sorry)` when
  the file contains both kinds of placeholder and the checker accepted one independent
  declaration in a separate check. The declaration can have its own double tick. The file
  cannot. A short bar keeps `partial` and the reason.

See {ref "environment"}[Environment Variables] for the choices. See
{ref "marks"}[What IDEiL's Marks Mean and Do Not Mean] for what each mark establishes.

# Building the Project
%%%
tag := "lake-build"
%%%

{kbd}[Cmd-Shift-B] ({cmd}[Lean: Build Project (lake build)], or {kbd}[F7] in the terminal) runs
`lake build` in the folder of the project with the toolchain of the project itself. Only a project
over IDEiL's CAD library gets IDEiL's own Lake (below). The output goes
into the *Build* tab of the panel while the build runs. The header of the tab has a summary, for
example `exit 1 in 0.9 s, 1 error`.

A failure that names no file gives its last error line instead, for example `exit 1 in 0.4 s: error:
package 'p' has no target 'X'`. The errors also go to the Problems tab, and {kbd}[F8] goes through
them. A `file:line:col` in the output is a link. A click opens the place, and the pointer shows the
link under the mouse.

{menu}[Cancel] in the Build tab (or {cmd}[Build: Cancel], {menu}[Lean ▸ Cancel Build]) stops the
build and all that it started. The {menu}[⟳] button runs it again. If you quit IDEiL, or if IDEiL
ends in a different way (a crash, a kill), a running build ends immediately. This includes Lake and
the `lean` processes that it started. Nothing that they wrote is completed after that.

Lean cannot check a project file by file until its dependencies are built. The message of the file
names a module that is out of date or not built and tells you how to build it:

* `imports not built: A.B; run build (F7)`, when a plain `lake build` builds it
* `imports not built: A.C is outside the default target; run lake build A.C`, when it does not (a
  module that nothing in the default targets of the project imports)
* `imports not built: A.D; run lake build A.D`, when IDEiL cannot tell.

A module that imports `CadView`, directly or through other modules, needs the Lake of IDEiL, because
the Lake of Lean cannot build it. In the installed app, Build ({kbd}[F7]) uses IDEiL's Lake when a
module of the build needs it. The *Build* tab then says which module it is and shows the command.
The first such build after an installation or an update takes longer, because IDEiL puts a copy of
its Lake into its cache folder (some hundred MB). IDEiL then removes the copies that no installation
uses.

A file that measures with `CadView` can need more than a plain `lake build` gives. For a module that
is outside the default target, and for one whose compiled code Lean's Lake does not trace, the
message gives one command,
`imports not built: A.B; run in a terminal: cd … && …/cad-entry --lake …`. Copy the whole command
into a terminal. It builds what the file imports with IDEiL's Lake.

IDEiL reads the lakefile of the project to know what a plain `lake build` builds. It does not run
the lakefile. It reads the default libraries and executables (`defaultTargets` in a
`lakefile.toml`, `@[default_target]` in a {file}`lakefile.lean`) with their `roots`, `globs` and
`root`.
Text in comments and in string literals is not read as a declaration. IDEiL says "outside the
default target" only when it read all the default targets of the file. It cannot tell when the
lakefile is not in a form that it reads with confidence, or when the file can have default targets
that IDEiL cannot follow (for example a `target` declaration, a declaration in a `meta if`, a
library with a `srcDir`, or a default library with `needs`, which makes Lake build other targets
with it). The third message is also the one for a module of a dependency.

The same message comes when a built import was edited and not built again. In that state, Lake gives
no options for the file. Thus the engine works without the settings of the project (`autoImplicit`,
the linters, all options of the lakefile). The name of the engine is followed by `[no project
settings]`, and IDEiL shows errors.

The tab, a declaration and the check item do not show a dash or a tick, whatever con-leche said
({ref "marks-editor"}[What the Marks Mean]). When a build finishes and the open file had that
problem, IDEiL restarts its engine. Lean then uses the new build. {cmd}[Lean: Restart Engine] also
asks Lake again.

A file whose imports lead to the CAD library (`CadView`) gets no measurement in that state. IDEiL
asks Lake each time before it imports the library, also after an edit of the `import` lines. If an
import is not up to date, the file shows `CadView cannot measure over this file's imports` and the
reason. When you build the module that the message names, IDEiL checks the file again. It also asks
again after a save, and when you come back to the window.

The lookup of a file by Lake before its check starts has a limit of ten minutes. IDEiL asks Lake
again when the check is finished, before the file can get a mark. This question has a limit of
180 seconds, or of ten minutes for a file whose imports lead to the CAD library, and the tab shows
`⟳` until Lake answers. A lookup that took longer tells you this.
Without an answer in that time, the tab shows `L?`, and {cmd}[Lean: Restart Engine] asks again.
The trust of the folder can also be removed while a lookup runs. That lookup stops and tells you
the reason. The file is in the same state in the two cases.

At most two of these questions to Lake run at a time, and one for a file. The file in front comes
first. When you edit the `import` lines, close the tab or restart the engine, the question that
nobody needs now ends.

:::callout "tip"
For a project that depends on Mathlib, download the Mathlib build. Do not compile Mathlib. Before
the first build, run `lake exe cache get` one time in the project (for example, in the Terminal
panel).
:::

# Opening Documentation
%%%
tag := "open-docs"
%%%

{cmd}[Go: Open Documentation] opens the documentation of the name at the cursor on the Mathlib
documentation site, `leanprover-community.github.io/mathlib4_docs`. {menu}[Go ▸ Open Documentation]
and {menu}[Open Documentation] in the context menu of the text do the same. The site documents
Mathlib, the libraries that it uses and the `Init`, `Std`, `Lean` and `Lake` of Lean itself. The
page opens at the declaration, in a web tab in the app (in your browser in the terminal editor). A
name defined in your own project has no page there, and IDEiL tells you this. This command needs a
network connection.

# The Library
%%%
tag := "library"
%%%

{cmd}[Help: Library] ({menu}[Help ▸ Library]) opens the *Library* tab. This tab lists Lean books and
games from their authors ("Lean books (community)"), each with its authors. Some books IDEiL
downloads or bundles.

For such a book, the tab shows its license as its own files state it. It also shows where the book
comes from, its size and what IDEiL has of it. Each other item is a link, shown with its address.
IDEiL downloads nothing until you tell it to.

:::annotated IdeilManual.Figures.Shots.library
The Library page.
:::

- You can download *Mathematics in Lean*. *Get* shows its license, the source and the revision,
  the size and the folder that it goes into. IDEiL downloads it only after *Accept and Get*.
  *Cancel* is selected, so {kbd}[Enter] alone accepts nothing.
- The download is one pinned revision of the repository of the book (the newest). The book is on
  Lean v4.34.0. IDEiL gets it with `git` into its Library folder and checks it when it arrives.
  While the download runs, the row shows the progress of git and a *Cancel* button.
- The dialog and the row also tell what the book needs that *Get* does not download. This is Lean
  v4.34.0, Mathlib and its dependencies (about 8 GB on disk after the build). A build in the folder
  of the book ({cmd}[Lean: Build Project (lake build)], {kbd}[F7]) downloads them after you trust
  the folder. When you open the folder, IDEiL downloads nothing, and it tells you that the
  dependencies of the folder are not downloaded.
- Cancel ends git and each process that git started, also a process that starts during the cancel.
  A canceled or failed download leaves nothing.
- The downloaded folder is the code of a different person. When the download ends, the trust
  prompt ({ref "workspace-trust"}[Workspace Trust]) asks about it. *Trust* lets Lean, Lake and Git
  run there. *Stay restricted* keeps it in restricted mode until you trust it.
- A downloaded item has *Open Folder* (the folder becomes your workspace), *Update* and *Remove*.
  *Update* puts the tag for the Lean version of IDEiL into a fresh folder. The book does not
  publish this tag yet. The prompt then asks about the new folder. *Update* and *Remove* both ask
  first, with *Cancel* selected. They tell you what occurs to the copy that you have:

  - With a Trash (the default), Update says "The current copy goes to the Trash; you can restore
    it from there, with any changes you made in it." Remove asks, in the words of VS Code for a
    folder, "Are you sure you want to delete '<id>' and its contents?". It adds "You can restore
    this folder from the Trash, with any changes you made in it." and has the button
    *Move to Trash*.
  - Without a Trash (`IDEIL_TRASH=off`), Update says that the current copy "is then permanently
    deleted. This action is irreversible!". Remove asks "Are you sure you want to permanently
    delete '<id>' and its contents?" and has the button *Delete*.

  The two dialogs end with "IDEiL also forgets that you trusted it.". IDEiL removes the trust
  record only after the old copy is gone. When tabs of the book hold unsaved changes, Update names
  them ("Unsaved changes in a, b, c and 2 more: the tabs keep them, and Save asks before it writes
  over the new copy."). Remove also names them. The tabs stay open and keep their changes, but
  their files go with the folder.
- A download stopped by a quit or a crash leaves no hidden folder. A quit cancels a running
  download (git and each process that it started end). The next scan of the Library, or the next
  *Get*, removes a partial folder (`.<id>.partial-<digits>`) that no running download owns.
- If IDEiL cannot read the catalog, the tab tells you this ("Catalogue: The Library catalogue
  could not be read: <file>: <why>"). If IDEiL cannot read the record of a downloaded item, the tab
  lists the item with "Library folder: the record of <id> could not be read: <why>". IDEiL reads a
  record as untrusted text, when it writes the record and when it reads it. Its commit must be 40
  lowercase hexadecimal digits. IDEiL leaves empty a value that is longer than 256 characters or
  that has a control, bidirectional or invisible character.
- *The Lean Language Reference* comes with IDEiL. *Open* shows it in
  {menu}[Help ▸ Documentation], where you can read it offline.
- The other books and the games are links. The row shows the title, the authors and the address,
  and *Open in Browser* opens the page. IDEiL downloads and runs no game.

{kbd}[Up] and {kbd}[Down] select an item, and {kbd}[Left] and {kbd}[Right] select one of its
buttons. {kbd}[Enter] presses the button. {kbd}[Esc] closes the tab. In the app, the pointer is a
hand over the buttons, as on the Welcome page. The Library folder is
`~/Library/Caches/ideil-cad/library/` ({ref "caches"}[Caches]). {env}`IDEIL_LIBRARY` moves it, and
`off` sets downloads to off (the links still open).

# The Sorry Tracker
%%%
tag := "sorries"
%%%

{cmd}[Lean: Sorry Tracker] ({menu}[Blueprint ▸ Sorry Tracker]) lists each `sorry` of the project
in the *Sorries* tab of the panel. For each, it shows the declaration that it is in and its place.
It counts the word `sorry` in the `.lean` files of the project outside comments and strings. It
uses the text of the open tabs, with unsaved changes. {kbd}[Enter] or a click goes to one.

The list follows each save. {menu}[Refresh] (or {kbd}[F5] in the tab, in the terminal) scans again.
When the status bar is shown, it gives the count (`? 3 sorries`), and a click on the count opens
the tracker. Until the first scan answers, the tab says that it scans. It never says that there is
no `sorry` before that.

# The Scratchpad
%%%
tag := "scratchpad"
%%%

The *Scratchpad* tab of the panel ({cmd}[Lean: Scratchpad], {menu}[Lean ▸ Scratchpad]) runs
commands such as `#eval`, `#check` or `#reduce` in the context of the active Lean file. It runs
them as if they were written at the end of the file, but it does not change the file. Type a
command after `λ>` and press {kbd}[Enter] (or {menu}[Run]). The command and its answer then come
into view above, with `✓` before results and `✗` before errors.

: History

  {kbd}[Up] and {kbd}[Down] go through the commands that you ran. {menu}[History] lists them, with
  the newest first. A click on an earlier command runs it again. IDEiL keeps the last 200 commands
  between runs.

: Keys

  {kbd}[Ctrl-L] (or {menu}[Clear]) clears the output. {kbd}[Page Up] and {kbd}[Page Down] scroll
  it. {kbd}[Esc] gives the keys back to the editor.

Lean must check the file first. The scratchpad needs the supervised or the embedded engine. To
stop a command that does not end, press {kbd}[Cmd-R].

: From a book

  In the Lean books that come with IDEiL, each Lean code block has an *Open in Scratchpad* link
  under it. To open a book, use {menu}[Help ▸ Documentation] or *Open* in the Library. A click
  puts the code of the block into the Scratchpad, and nothing runs yet. The message line says "The
  code is in the Scratchpad: press its Run button to run it in the active Lean file". The focus
  stays where it was, and no window comes to the front. The Scratchpad shows "Code from a page:
  press Run to run it (Enter does not; once edited it is yours)" above the lines of the code.

  {kbd}[Enter] on this code gives the answer "This code came from a page: press Run in the
  Scratchpad to run it (or edit it first)". After you edit it, it is your own input, and
  {kbd}[Enter] runs it. {menu}[Run] next to a book runs the code after the last command of the Lean
  file in the other editor group. It also makes that file active. Code that a page puts there gets
  no recovery copy. Typed and pasted text stays on one line (a line break shows as `⏎`).

  Only the bundled books can do this. IDEiL ignores a link of the same kind on all other pages
  with "Only the books that come with IDEiL can put code into the Scratchpad: this page's link was
  ignored".

# The Comparator Audit
%%%
tag := "comparator"
%%%

Some projects use a challenge style: `Challenge.lean` states theorems with `sorry`, and
`Solution.lean` proves them. For such projects, {cmd}[Comparator: Audit Challenge vs Solution]
({menu}[Lean ▸ Comparator: Audit]) checks the solution against the challenge with these rules:

* Each declaration of the challenge must be in the solution, with the same name and the same
  printed type.
* No declaration of the solution can use `sorry`.
* No declaration of the solution can use an axiom other than `propext`, `Classical.choice` and
  `Quot.sound`.

The audit uses the pair next to the active file, or the first pair in the project.

The verdict and one row for each declaration come into view in the *Audit* tab of the panel. A diff
of the two files also opens. For each file, the
engine checks the saved text again from the start of the file, and takes no result of an earlier
check of the file. The audit then compares the declarations of that check. If a file has unsaved
changes, the audit stops and tells you to save it. The two files must have no errors. If a file
has errors, the verdict says "Audit incomplete" with the reason.
Each audit asks again for both files.
It also asks Lake again for the imports of each file, and the tab shows `⟳` until Lake has answered.
If Lake does not confirm them, for example because the source of an import changed and was not
built, the verdict says "Audit incomplete" with that reason.
If the text of a file changes during the audit, the answer for that text cannot give a pass.
The result goes away when you edit or close one of the two files, and when imports of one of them
are built again, in IDEiL or in a terminal.

The `✓` stays only while an engine watches the imports of both files. In every other state, each row
has `·` in place of `✓`, and the verdict says "Matched when the audit ran, not confirmed now" with
the reason. Examples are a stopped engine and a folder in restricted mode. The embedded engine
serves only the tab in front, so with it the verdict always reads like this. After a build, the
result goes away when you show the file whose imports were built.

A pass shows "✓ Printed statements match: …". The audit compares the types as Lean prints them,
and two different terms can print the same. Thus the audit is an aid while you write, not a
judgement. The judgement comes from `lake comparator`, which compares the terms and replays the
proofs in a kernel ({ref "marks"}[What IDEiL's Marks Mean and Do Not Mean]).

# Engines and Toolchains
%%%
tag := "engines"
%%%

IDEiL has three ways to run Lean, the *engines*:

: Supervised (the default)

  The elaborator of Lean in a worker process, `ideil-engine`. Lean never releases the memory of
  imported modules in a process. Thus IDEiL starts a fresh worker when the imports change, on
  {kbd}[Cmd-R], and when an idle worker becomes too large. IDEiL replaces a worker that crashes,
  and the editor continues to run.

: Embedded

  The elaborator of Lean in the editor itself. It starts the fastest, but it uses the memory of the
  editor. Thus, after a few import changes, IDEiL changes the file to the external engine. This
  engine checks one file at a time.

  A tab that is not shown says `?`, and Lean checks it again when it is shown. Its Scratchpad runs
  no `#eval` and no `#cad`, and a crash in the code of a file ends the editor. A restart does not
  stop an `#eval` or a solid that does not end. Only the end of the editor does. IDEiL uses this
  engine automatically when it cannot start a worker, and it then gives these differences on the
  message line. The terminal editor that `bundle-app.sh` writes next to the app has no worker next
  to it.

: External

  The Lean language server of the project toolchain itself (`lean --server`). On a toolchain of
  4.36 or newer that includes the plugin of lean-beam, the server runs with that plugin. IDEiL uses
  it through the language server protocol, as VS Code does. It gives these features:

  * diagnostics, goals and the outline
  * hovers and go to definition
  * references across the built files of the project
  * rename in the file and completion
  * the code actions of the server and semantic highlighting
  * with lean-beam, also `Try exact? here` and the scratchpad.

  When the server of the project does not answer one of these (an old Lean version), IDEiL tells
  you one time on the message line. It then keeps that feature off for the project. The
  declaration marks, the re-check, the Comparator audit and the hovers in the goals need IDEiL's
  own engines (a project on Lean 4.36.0).

What each engine supplies:

:::table +header
* * Feature
  * Supervised
  * Embedded
  * External
* * Diagnostics, goals, the outline
  * yes
  * yes
  * yes
* * Hovers, go to definition, references, rename, completion
  * yes
  * yes
  * yes
* * Code actions (`Try this:`, `Try exact? here`, unused variables, Lean's providers)
  * yes
  * yes
  * Lean's providers, and `Try exact? here` with lean-beam
* * Lean's fix for an unknown identifier (add the missing import)
  * no
  * no
  * no
* * Declaration marks, the re-check
  * yes
  * yes
  * no
* * The scratchpad
  * yes
  * yes, without `#eval` (an `#eval` runs in the editor)
  * with lean-beam (each command alone)
* * The Comparator audit
  * yes
  * yes
  * no
* * A crash or a large import leaves the editor running
  * yes
  * no
  * yes
:::

The fix of Lean for an unknown identifier needs the index of the modules of the project. The
language server of Lean keeps this index for its editors. The supervised and embedded engines run
the elaborator without that server. Thus they do not give this fix. The external engine passes on
the code actions that the server of the project gives.

To select the engine, set `IDEIL_ENGINE=supervised|embedded|external|off` in the environment, or
use `--engine` on the command line (see {ref "environment"}[Environment Variables]). `off` opens
files without Lean.

Each project uses its own Lean version through elan: the version that its {file}`lean-toolchain`
file names. Lake supplies the paths of the imports of the file. The supervised and embedded engines
run the Lean version that IDEiL is built with (4.36.0). IDEiL opens a project on a different
version with the external engine, which runs the `lean` of the project. IDEiL tells you this one
time ({ref "toolchains"}[Toolchains and Engines]).

Two more rules select the external engine for a file:

* a file longer than 10,000 lines
* a file with `#eval` or `#cad`, if you ask for this with `IDEIL_EVAL_GUARD=external`.

Some {file}`lean-toolchain` files do not name a toolchain. Such a file has more than one line,
unusual characters, or a name that starts with `.`, such as `..`. IDEiL reports such a file. Until
you correct it, IDEiL does not build and does not ask Lake anything in that project.

Lean checks a file outside all Lake projects with the library of Lean itself only.

## Which Engine a Project Gets
%%%
tag := "toolchains"
%%%

The engine that checks a project depends on the Lean version that the project uses:

: Lean 4.36.0, IDEiL's own version

  IDEiL's own engines (supervised by default): all of this guide applies.

  IDEiL finds the engines and builds by their full paths in the toolchain folder of elan. IDEiL
  never runs a `lean`, `lake` or `elan` that it finds on `PATH` for a project. Lake never runs
  under a toolchain other than that of the project. When the toolchain of IDEiL itself is not
  installed, the external engine does not start, and the message names what to install.

: Another toolchain of Lean 4.36 or newer that carries lean-beam's plugin (a release candidate such
  as 4.36.0-rc2, a later release, a nightly)

  The Lean language server of the project itself with the plugin of lean-beam, as VS Code runs the
  server of Lean.

: Any other installed toolchain (for example 4.35.0, 4.34.1, 4.8.0, 4.3.0)

  The Lean language server of the project itself, plain `lean --server`.

For the last two, IDEiL shows this information:

* The engine item of the status bar names the version and the server
  (`external idle [v4.34.1 · Lean server]`, `external idle [v4.36.0-rc2 · lean-beam]`). When the
  bar is hidden, the hover of the tab of the file shows this item.
* The check item names the version (`check: n/a (Lean v4.34.1)`).
* The first time that a project opens, IDEiL tells you one time what works and what does not.

What works where:

:::table +header
* * Feature
  * Lean 4.36.0
  * Another 4.36+ (lean-beam)
  * Other toolchain
* * Diagnostics, goals, the outline, the sorry tracker
  * yes
  * yes
  * yes
* * Hovers, go to definition, references across built files, completion, code actions, semantic
    highlighting
  * yes
  * yes
  * yes
* * Rename in the file
  * yes
  * yes
  * when the server has it (Lean 4.3 does not)
* * Goals with hypotheses and targets apart, marks of removed goals
  * yes
  * yes
  * plain goal text
* * `Try exact? here`, the scratchpad
  * yes
  * yes
  * no
* * Hovers inside the goals
  * yes
  * no
  * no
* * Declaration marks, the re-check, Verify
  * yes
  * no
  * no
* * The Comparator audit
  * yes
  * no
  * no
:::

If the server of a project does not answer a feature, IDEiL sets the feature to off for that
project. It shows one message that names the Lean version and the request, never an error. If you
ask again (a key, a menu entry), the same message comes immediately. A feature that needs IDEiL's
own engine or lean-beam tells you this and names the version of the project. For example:
`The scratchpad needs lean-beam (a project on Lean 4.36 or newer) or a project on Lean 4.36.0;
this project uses Lean v4.34.1`.

The server of the project runs a worker for each file. If a worker is killed or crashes, it starts
again automatically, one time for each text in one minute, and Lean checks the file again. Some
workers stay stopped. One is a worker that crashes again immediately after that. Another is a worker
that stopped because the build of the imports of the file failed. For such a worker, IDEiL shows
this:

* The engine item says `external ✗ stopped [v4.34.1 · Lean server]`.
* The infoview says "The worker for this file stopped: no goals until the file is edited or the
  engine restarts".
* One note gives the reason. For a file that stopped while its tab was hidden, the note comes when
  the tab is shown.

The note is one of these:

- "The Lean v4.34.1 worker for this file stopped with a fatal error (see the file's first error);
  a build or Restart Engine starts it again";
- "The Lean v4.34.1 worker for this file crashed again after it was started again (likely a stack
  overflow or a fault in the worker); an edit or Restart Engine starts it again".

IDEiL never shows a stopped file as checked, and the other parts of the editor continue to work. If
a request crashes the worker two times for the same text, IDEiL sets its feature to off for that
file only. The feature stays off until the file is edited or the engine restarts: "Hover is off for
this file until it is edited or the engine restarts: it crashed the Lean v4.34.1 worker for this
file". If a server reads nothing of what IDEiL sends it for 10 s, IDEiL stops the server and reports
it.

A {file}`lean-toolchain` can name a toolchain that is not installed. If Lean 4.36.0 is available,
IDEiL uses it to check the file *outside the project*. This check does not find imports from the
project. Otherwise IDEiL starts no engine for the tab. In both cases IDEiL builds nothing of the
project.

The warning tells you this and how to install the toolchain: "toolchain v4.20.0 is not installed
(install it with `elan toolchain install v4.20.0`; IDEiL does not install toolchains): IDEiL checks
this file with its own Lean 4.36.0 outside the project, so imports from the project are not found
and nothing of the project is built". An empty, malformed or unreadable {file}`lean-toolchain` gets
the same warning, with its reason first. In a project's own {file}`lean-toolchain`, the short
forms of elan (`v4.34.1`) work as in a terminal. Its channels (`stable`: the newest installed
release) also work.

A Lake project without a {file}`lean-toolchain` file uses the Lean version that elan selects for
its folder. `lake build` in a terminal and VS Code do the same. elan uses the first of these:

1. an override set with `elan override`
2. a {file}`lean-toolchain` in a folder above the project
3. the default toolchain of elan (the newest installed release for `stable`).

IDEiL only reads the settings of elan. It never changes them and never downloads a toolchain. When
that version is not 4.36.0, the project runs on its own Lean server as above.

The first message then says that the version came from elan. Builds use the same version. When elan
has no default, or names a version that is not installed, IDEiL starts no engine and no build for
the project. It tells you the reason (`engine: - (no toolchain)`).
