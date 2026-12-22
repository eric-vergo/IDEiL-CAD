/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Manual.Figures.Legend
import VersoManual
import Manual.Meta

open Verso.Genre Manual
open IdeilManual

#doc (Manual) "The Window" =>
%%%
tag := "window"
htmlSplit := .never
%%%

The window of IDEiL has the same layout as the window of VS Code. Thus most of it looks familiar.
It has these parts:

* a title row across the top
* a narrow activity bar and the side bar on the left
* the editor in the middle
* the infoview on the right
* the panel below.

The status bar along the bottom is hidden until you show it with {menu}[View ▸ Status Bar]. This
chapter names the parts and shows how to arrange them. It also describes the tools that work
everywhere: the command palette, the context menus, the dialogs and the notifications.

:::annotated IdeilManual.Figures.Shots.windowTour
The window on a small project. The cursor is inside a proof, so the infoview shows its goal. The
Problems tab lists the warning and the error of the file. The editor also shows them inline.
:::

Every part reacts to the mouse. You can do everything that the mouse does also from a menu, the
command palette or the keyboard. The terminal editor draws the same parts with characters.
{ref "tui"}[The Terminal Editor] lists the differences.

# The Title Row
%%%
tag := "command-bar"
%%%

The row at the top of the window is the macOS title bar. The three buttons of the window are at
its left. The row holds these items, from left to right:

: The {kbd}[≡] button

  This button opens the menus as a pop-up menu. They are the same menus as the menu bar. This is
  useful in full screen and in the terminal editor, which have no menu bar.

: The arrows ← and →

  These buttons are {cmd}[Go Back] and {cmd}[Go Forward]. They go through the places that you
  jumped from (see {ref "navigation"}[Navigating Code]). They are dimmed when there is nowhere to
  go.

: The command center

  The box in the middle shows the active file and the folder (`Basic.lean — my-project`). A click
  opens {cmd}[Go to File…]. To search commands instead, type `>` first (see
  {ref "palette"}[The Command Palette]).

: The layout buttons

  At the right, three buttons show or hide the side bar, the panel and the infoview. A button
  is bright while its part is shown.

# The Activity Bar and the Side Bar
%%%
tag := "activity-bar"
%%%

The activity bar is the column of icons at the far left. It has these buttons:

* *Explorer* shows or hides the side bar with the file tree ({kbd}[Cmd-B]).
* *Search* opens {cmd}[Search: Find in Files…] (see {ref "find-in-files"}[Searching Files]).
* *Source Control* opens the git menu. Its badge counts the changed files (see
  {ref "git"}[Source Control]).
* *Blueprint* runs {cmd}[Blueprint: Open] (see {ref "blueprint"}[Blueprints]).
* *Documentation* opens the documentation (this manual and the Lean Language Reference) in a web
  tab. If that tab is open, the button selects it and stays on the page that the tab shows
  ({cmd}[Help: Documentation], see {ref "help-menu"}[The Help Menu]).
* The gear at the bottom opens the *Manage* menu with {menu}[Command Palette…],
  {menu}[Keyboard Shortcuts], {menu}[Color Theme…] and {menu}[Color Theme Editor]. The palette
  command for the same menu is {cmd}[Manage…].

The side bar shows the files of the folder (the {ref "explorer"}[Explorer]) and, below them, the
*Outline* of the active file (see {ref "outline"}[The Outline and Breadcrumbs]). The line between
them is a sash. Drag the sash to give the Outline any height. Each part keeps at least its header
and one row.

Double-click the sash to give the Outline its automatic height again. IDEiL keeps the height while
the Outline is folded, and in the session of the folder. If you hover over an icon-only control, a
tooltip shows its name.

# Arranging the Window
%%%
tag := "window-layout"
%%%

: Show and hide

  {kbd}[Cmd-B] shows or hides the side bar. {kbd}[Cmd-J] shows or hides the panel.
  {kbd}[Cmd-Shift-Enter] shows or hides the infoview ({kbd}[F9] in the terminal). The same
  commands are in the {menu}[View] menu and on the layout buttons of the title row.

: Sizes

  Drag one of these borders to resize the parts:

  * the right edge of the side bar
  * the left edge of the infoview
  * the line between the editor and the panel
  * the line between two editor groups.

  In the app, the parts have the smallest sizes of VS Code:

  * the side bar and the infoview, 170 points wide
  * an editor group, 220 points wide and 70 points high
  * the panel, 77 points high.

  A border stops at these sizes, with one exception. If you drag the border well past the smallest
  width of the side bar (85 points further left), the border closes the side bar. If you drag back
  while you keep the button pressed, the border opens the side bar again.

  A border moves as far as the pointer does from where you pressed it, wherever on the border you
  pressed. Two editor groups keep their proportion when the window changes size. In the app, the
  panel opens at a third of the height of the window as it was when the window opened. The panel
  keeps that height when the window changes size, until you set its height with a drag.

  A double click on a border puts it back:

  * the side bar to 28 columns
  * the infoview to 40 columns
  * the panel to its automatic height
  * two groups to half and half.

  {cmd}[Sidebar: Wider] and {cmd}[Sidebar: Narrower] move the edge of the side bar by two columns.
  In the app, run them from the command palette. They have no key, as in VS Code, where
  {kbd}[Cmd-Shift-Left] selects to the start of the line. In the terminal, the keys are
  {kbd}[Ctrl-Shift-Right] and {kbd}[Ctrl-Shift-Left].

  {cmd}[Infoview: Wider] and {cmd}[Infoview: Narrower] move the edge of the infoview in the same
  way. They also have no key in the app. In the terminal, the keys are {kbd}[Ctrl-Alt-Left] and
  {kbd}[Ctrl-Alt-Right].

: The focus

  The *focus* is the part that receives the keys: the editor, the side bar, the infoview or the
  panel. Click a part to focus it. Press {kbd}[F6] to move the focus to the next part, and
  {kbd}[Shift-F6] to move it to the previous part. {kbd}[Esc] in the side bar, the infoview or a
  list of the panel returns the keys to the editor. In the Terminal tab, {kbd}[Esc] belongs to the
  shell. {kbd}[F6] leaves the Terminal tab.

: Small windows

  In the app, a window resize works as in VS Code. The editor takes the change. Thus the text stays
  where it is, and the side bar and the infoview keep their widths. When every editor group is at
  its smallest width, the side bar becomes narrower, down to its smallest width. Then the infoview
  becomes narrower.

  In a window that is smaller than that, IDEiL hides nothing. The parts keep their smallest sizes.
  The right-hand parts are cut at the edge of the window. A part that became narrower keeps its
  new width when the window grows again. Drag its border to widen it.

  In the terminal, the window can be too small for every part. Then IDEiL hides the parts in this
  order: the panel, then the side bar, then the infoview. Thus the text keeps enough room. The
  parts show again when the window grows.

IDEiL remembers the sizes and which parts are shown. It restores them the next time (see
{ref "settings"}[Settings and Files]).

# The Panel
%%%
tag := "panel"
%%%

The panel below the editor has a tab for each tool:

: Problems

  This tab shows every diagnostic of the open files and the errors of the last build.
  {kbd}[Cmd-Shift-M] ({kbd}[F10] in the terminal) opens it. See
  {ref "diagnostics"}[Diagnostics].

: Build

  This tab shows the output of `lake build` and of blueprint builds. It has a {menu}[Cancel]
  button while a build runs. See {ref "lake-build"}[Building the Project].

: Terminal

  This tab is a shell in the folder of the project. See
  {ref "terminal-panel"}[The Terminal Panel].

: Search

  This tab shows the results of {cmd}[Search: Find in Files…], with one group for each file.

: References

  This tab shows the answer of {cmd}[Find All References].

: Audit, Sorries, Scratchpad

  These tabs show the Comparator audit, the `sorry`s of the project and the Lean scratchpad. See
  {ref "lean"}[Working with Lean].

Click a tab to show it. In a list tab, {kbd}[Up] and {kbd}[Down] move the selection.
{kbd}[Enter], or a click on a row, goes to the place that the row names.

The buttons at the right of the header of the panel maximize the panel and close it. When the panel
is maximized, it takes the space of the editor. The tab's own buttons are there too, such as
the {menu}[+] of the Terminal and the {menu}[⟳] of the Build tab.

In a narrow window, the tabs that overlap those buttons move into an overflow menu, as in VS Code. A
`...` button after the last tab lists them. A row shows its tab. The active tab is always shown as a
tab itself.

{kbd}[Cmd-J] hides the panel, or shows it again on the tab that it showed last.

# The Status Bar
%%%
tag := "status-bar"
%%%

IDEiL hides the status bar until you show it. {menu}[View ▸ Status Bar], or
{cmd}[View: Toggle Status Bar Visibility] in the palette, shows it. The same command hides it
again. IDEiL keeps the choice in your settings (`statusBarVisible`, the
`workbench.statusBar.visible` of VS Code). A settings file without that line keeps the bar hidden,
for example a file that an earlier version wrote.

VS Code shows its status bar by default, but IDEiL keeps the window quieter. The terminal UI
follows the same setting and gives the freed row to the editor.

:::shot "tabs" "Two Lean tabs: Lemmas.lean not in front, with its dim dot; Basic.lean in front"
:::

While the bar is hidden, nothing that it showed is lost:

* The tab of each Lean file shows its check state after its name. The marks are listed below.
* Messages show as notifications at the lower right (on the message line in the terminal UI). A
  build says when it starts and when it ends. A search in files that ends while its results are not
  shown says so ("Search finished: 12 results").
* A blueprint site that is behind its sources puts a badge on the Blueprint button of the activity
  bar. This is true if the site is open, and also if it is not open. The badge shows the number of
  stale chapters, or `!` when every chapter is stale. The badge is in the error color after a failed
  rebuild. The hover of the button says the state of the site.
* The problems of every file are in {menu}[View ▸ Problems]. The branch is in the hover of the
  Source Control button and in the {menu}[Git] menu. The sorry count is in
  {menu}[Blueprint ▸ Sorry Tracker]. The language is in {cmd}[Change Language Mode]. The workers
  of the engine are in {cmd}[Lean: Show Engine Workers]. Restricted mode also shows its banner
  under the title row.
* The bar alone shows the cursor position, the indentation, the encoding and the line ending.

The tab of a Lean file can show these marks after the name of the file:

* a count in the error color, with the name in that color, when the file has errors
* a count in the warning color when the file has only warnings
* `✓✓` in the success color only when the file checked clean, is saved, and con-leche accepted
  that same text (the verified re-check)
* a dim dash (`–`, not a tick). It shows when the elaborator of Lean reported no errors or warnings,
  but con-leche did not accept this text. The cause is unsaved changes, a re-check that did not run
  yet, or a re-check that is set to off.
* `⟳` while the file is checked. On the tab that you look at, it also shows while IDEiL confirms
  what an ended check rests on. On another tab, it shows only while the engine itself says that it
  checks the file.
* a clock while the verified re-check still runs
* an error mark, with the name in the error color, when the re-check rejected the file
* an unverified mark in the warning color when the re-check gave no verdict. The re-check declined
  the file, gave no answer, or ended without one.
* a slashed circle when its engine stopped
* a shield in restricted mode
* a changed mark (`Δ` in the terminal UI). It shows when the text of the file changed after its last
  check while the tab was not shown. Replace in Files and a reload from disk are examples. IDEiL
  checks the file when you show the tab.
* a question mark (`?`) when no running engine stands behind what the tab showed (the causes are
  below)
* the same question mark (`L?` in the terminal UI). It shows when the file was checked without the
  settings of the project, because Lake gave no answer for it. Its hover says why
* a lock on a read-only file.

The question mark (`?`) has these causes:

* an import was built again
* the toolchain or the lakefile of the project changed
* its engine ended, does not answer, or started again by itself
* its second check did not end before you left the tab
* no engine is kept for the file
* the same file is open in another tab.

IDEiL checks the file again when you show the tab.

The double tick is the only tick. Only the tab that you work in shows it, or the dash. A tab that is
not in front shows a dim dot (`·`) after the name. It shows the dot if the tab had no errors or
warnings when it was last in front. The tab shown in the editor group without the focus does the
same. An unsaved tab has a larger dot at its right edge, where its close button goes.

A tab that is not in front keeps these marks:

* its error and warning counts
* the rejection of the re-check (`K✗`)
* `?`, `Δ`, `⊘` and `L?`.

A tick, a dash, the clock of the re-check and the unverified mark (`K-`) all become the dot. They
return when the tab is shown and the state is confirmed.

Each tab shows what the engine of its file said about the file and about its current text. IDEiL
reads the engines several times a second, and the tab shows the state of the last read
({ref "marks-editor"}[What the Marks Mean] has the bounds). The tab shows `✓✓` only for a check of
its current text, never for the check of another file or of an earlier version. It never shows `✓✓`
for something that the bar shows with a qualification.

The hover of the tab shows the state in words, with the engine and check items and the workers of
the engine and their memory. In the terminal UI, the tab bar shows the same marks. The marks are
`⊗2`, `K✗`, `⚠1`, `K⟳`, `K-`, `–`, `✓✓`, `⟳`, `Δ`, `?`, `L?`, `✗`, `⊘` and `RO`. With one file, the
message line shows the mark beside the {kbd}[F1] hint.

The bar shows the state of the file and of the tools that work on it. Every item is also a button:

: `⑂ main`

  This item shows the git branch. A click opens the git menu with {menu}[Commit…], {menu}[Stash],
  {menu}[Diff with HEAD] and {menu}[Refresh].

: `⊗ 1 ⚠ 2`

  This item shows the number of errors and warnings in the open files. A click opens the Problems
  tab.

: `▤ blueprint`

  This item is in a project with a blueprint. It shows the state of the blueprint (fresh, stale,
  building). A click opens the blueprint. While the blueprint is stale or building, a click opens a
  menu to rebuild it. See {ref "blueprint-freshness"}[Keeping the Blueprint Fresh].

: `? 3 sorries`

  This item shows the number of `sorry`s in the project, after the Sorry Tracker ran. A click opens
  the Sorry Tracker.

: The file name

  A click opens a menu with {menu}[Reveal in Sidebar] and {menu}[Copy Path]. For a file that you
  can edit, the menu also has {menu}[Revert].

: `Ln 12, Col 5`

  This item shows the position of the cursor. A click opens {cmd}[Go to Line…].

: The engine

  This item shows the Lean engine of the file and its state:

  * `idle` when the engine states that the file is checked
  * `⟳` when the engine checks the file
  * `✗` when the engine failed
  * `○` when the engine does not respond.

  A click restarts the engine. See {ref "engine-status"}[Elaboration and the Engine].

: The check label

  This item shows the verdict of the second checker after a save (`check: con-leche ✓ N`, pending,
  declined, no answer). A click opens a menu with {menu}[Restart Engine] and
  {menu}[Build Project].

: `2 fixes`

  This item shows the number of code actions that Lean offers on the line of the cursor. A click
  opens {cmd}[Quick Fix…].

: `Spaces: 2`, `UTF-8`, `LF`, `{} Lean 4`

  These items show the indentation, the encoding, the line ending and the language of the file. A
  click on the language opens {cmd}[Change Language Mode]. A click on the line ending (`LF` or
  `CRLF`) opens {cmd}[Change End of Line Sequence] ({ref "line-endings"}[Line Endings]). When the
  window is narrow, IDEiL drops the items at the right first.

On an image tab, the right side shows the zoom, the size of the picture and the size of the file
instead.

PILean is a Lean image library that writes the declaration behind each picture into its file. An
image that PILean made shows that declaration on the bottom rows of the tab, the source line. The
source line has these items, in this order:

* the verdict: if a `manifest.json` beside the file lists the image with the same contents and
  source record
* the start of the fingerprint of the image
* "Generated by `"Name"` — `"File.lean"`:12"

IDEiL shows each text that comes from the file between quotation marks, in printable ASCII
characters only. A quotation mark or a backslash in the text has a backslash before it, and each
other character is written as its code, for example `\u{b7}`. Thus a text of the file cannot look
like the words of IDEiL, and it cannot end its quotation marks. The declaration and each theorem
must have the form of a Lean name. A record with a different text there is no record, and the tab
shows no source line for it. When the pane is narrow, the source line continues on the next rows
(three rows at most). A text that is cut ends with `…`.

The verdict is one of these:

* matches its manifest
* stale
* source differs from its manifest
* not in manifest
* invalid manifest
* no manifest
* manifest not read, for a file that is reached through a link out of the open folder.

The picture, the size and the verdict all come from one read of the file. When the file changes on
disk, the tab shows "checking…" and reads the file again. A file that no longer reads as a picture
leaves the tab open with the reason. A click on the source line, or `g`, goes to the declaration in
the open workspace. IDEiL only shows the file, repository and commit that the image records.

The tab also gives the standing of the figure as the file records it, on its own rows above the
source line. The build of the figure wrote it, and the author of the figure controls that build.
Thus these rows start with "Recorded in the file; not checked by IDEiL." Then comes "Claimed by
the build:", which is the lead of PILean, and then the label of PILean:

* "Linked theorem, an unconditional equation of the figure: `"T"`". PILean found that the theorem
  `T` states the figure as an equation, figure = value, with no hypothesis.
* "Linked theorem with floating parts: an unconditional equation of the figure, and the renderer
  places some parts in floating point: `"T"`". This is the label above for a picture with parts that
  have no exact coordinates. `T` tells how these parts are constructed. It does not tell where the
  renderer draws them.
* "Partial statement about the figure, linked by the author: `"T"`". `T` has no hypothesis, and a
  part of it names the figure. PILean did not examine what `T` says about the figure.
* "Theorem under hypotheses, linked by the author: `"T"`". `T` names the figure, but behind a
  hypothesis or a form that PILean does not read. The hypotheses can be false.
* "Theorem linked by the author, unchecked under the present rules: `"T"`". The file has a
  record of an older format of PILean (the key `record` is not `pilean-record-6`). That format
  does not tell which of the labels above `T` has. Thus IDEiL never shows such a record as linked.
* "Illustration: it has no theorem", or "Illustration: PILean refused every theorem that the author
  linked to it".

With more than one theorem, the number of theorems follows the label, and the tab names four
theorems at most. When the author chose to trust libraries for the theorems, their number follows
the label too, and after the theorems the tab names them: "The author chose to trust these
libraries: `"L"`".

The rows of the standing are as wide as the pane. IDEiL breaks them between their parts and never
cuts the words that come before the theorems. If the pane is too small for these words, the tab
shows no part of the standing. It then starts the source line with "Unchecked claim in the file".

This is the claim of the file itself. The manifest must record the same standing and checker. A
manifest that records another standing makes the verdict "source differs from its manifest". IDEiL
checks no theorem. A standing that is not well formed, a label that IDEiL does not know, and a
record format that IDEiL does not know make the record no record at all, so the tab shows no
label. To establish a label, run the audit of PILean yourself (see
{ref "proved-pictures"}[Figures of Proved Statements]).

The built blueprint site of the workspace can have a page for the figure (`Figures/<name>/`). Then
the source line has " · p: figure page" after the fingerprint. The key `p` on the image tab then
opens that page through {cmd}[Blueprint: Open]. Without such a page, the key says why not.

An image tab opens at once and reads its file in the background. Until then, its bottom row says
`a.png checking…` and IDEiL draws no picture. If the file is not a picture that IDEiL can show,
the tab closes and the message line says why. These are the messages:

* "Not opened: x.png is not a readable image"
* "… is not a regular file (a pipe, a device or a socket)"
* "… is a directory"
* "… is a symbolic link that leads nowhere"
* "… is too large to open" (above 64 MiB).

IDEiL reads a text file in the same careful way. These items open as an empty tab that you cannot
save:

* a pipe
* a device
* a directory
* a link loop
* a file above 256 MiB.

The message line gives the reason. IDEiL never makes the window wait.

# Notifications and Dialogs
%%%
tag := "notifications"
%%%

Messages show as notifications at the bottom right of the window, with an icon for their kind. A
message can say that a file was saved, that a build finished, or that a command cannot run here.

A long message continues on as many lines as the window has room for above the status bar.
Sometimes the window is too short for the whole message. Then a message whose meaning rests on a
qualification shows a short form that says the qualification first. Any other message ends its
last line with `…`. The hover of the notification shows the whole message whenever the notification
does not.

{cmd}[Notifications: Show Recent Messages] lists the recent messages whole. The newest message is
first. A message that quotes a result of `#cad` begins with how long ago it was first shown, as
"Shown 3 min ago:", because its text or its imports can have changed since.

A notification stays until a newer one replaces it, until {kbd}[Esc] in the editor clears it, or
until you press its close button. Several notifications can stack. IDEiL does not repeat
the diagnostic at the cursor there. The error lens and the Problems tab show it.

A question that must have an answer opens a dialog in the middle of the window. These actions cause
a dialog:

* when you close a tab with unsaved changes
* when you quit with unsaved tabs
* when you save over a file that changed on disk
* when you replace in many files
* when you delete a file.

{kbd}[Left], {kbd}[Right] and {kbd}[Tab] move between the buttons. {kbd}[Enter] presses the
selected button. {kbd}[Esc] cancels. A click presses a button. While a dialog is open, the rest of
the window does not react.

In the app, a dialog wraps its text to its width. A word that is too long for a line is broken
between its characters. The dialog grows with the text, up to the height of the window less 20
points above and below. A longer text shows a slider. Use the wheel to scroll, or press
{kbd}[Page Up] or {kbd}[Page Down] to move one page at a time. The selected button or check box
stays selected. Tables in a dialog (the groups of Verify This Build) keep their columns.

# Overlays
%%%
tag := "overlays"
%%%

These overlays float over the editor:

* the quick pick (the command palette, Go to File, Go to Symbol, the theme and language lists, and
  the prompts that ask for a name)
* the context menus
* the hover
* the completion list.

They share these rules:

* A click on a row picks it.
* The wheel scrolls a long list.
* {kbd}[Esc] or a click outside closes the overlay and does nothing else.
* A click outside also acts on what you clicked. For example, a click in the text closes the
  palette and places the cursor.

While an overlay or a dialog is open, IDEiL hides web pages in tabs behind it. Thus they never
cover it.

# The Command Palette
%%%
tag := "palette"
%%%

{kbd}[Cmd-Shift-P] (or {kbd}[F1]) opens the command palette. It lists every command by name, with
its keys at the right.

Type to filter the list. The letters that you type must appear in the name of
the command in order. They do not have to be next to each other (`tgsb` finds
{cmd}[View: Toggle Sidebar]). Matches at the start of words count most. {kbd}[Up] and {kbd}[Down]
move the selection, and {kbd}[Enter] runs the command.

:::annotated IdeilManual.Figures.Shots.palette
The command palette. The input `toggle` keeps the commands whose names contain those letters, each
with its key.
:::

The commands that you ran from the palette or the menu bar come first, marked as recently used.
The newest command is at the top. A {kbd}[×] on such a row forgets the command. A right click in
the palette offers {menu}[Clear recently used] ({cmd}[Palette: Clear Recently Used]). On a
recently used row, it also offers {menu}[Forget]. IDEiL keeps the list between runs.

The same box serves other lists. In {cmd}[Go to File…] ({kbd}[Cmd-P]), the first character changes
what the box searches:

: `>`

  The box searches commands, as in the palette.

: `@`

  The box searches the declarations of the active file, as in {cmd}[Go to Symbol in File…].

: `:`

  The box takes a line number. `:120` goes to line 120.

# Going to a Line
%%%
tag := "go-to-line"
%%%

{kbd}[Ctrl-G] ({cmd}[Go to Line…]) asks for a line number, with an optional column (`120:4`). In
the app, this is the Control key, as in VS Code for Mac, where {kbd}[Cmd-G] finds the next match.
The editor shows the line while you type. {kbd}[Enter] goes there. {kbd}[Esc] returns to where you
were. IDEiL records the jump, so {cmd}[Go Back] returns.

# Context Menus
%%%
tag := "context-menus"
%%%

A right click opens a menu of the commands that make sense at that place. {kbd}[Shift-F10] opens
the menu of the text at the cursor. These are the most useful menus:

: In the text

  * {menu}[Cut], {menu}[Copy] and {menu}[Paste]
  * on a name: {menu}[Go to Definition], {menu}[Show Hover], {menu}[Find All References],
    {menu}[Rename Symbol] and {menu}[Open Documentation]
  * {menu}[Quick Fix…], when Lean offers fixes on the line
  * {menu}[Toggle Line Comment]
  * in a Markdown file, the preview
  * in a project with a blueprint, {menu}[Reveal in Blueprint]
  * {menu}[Select All].

  The cursor moves to the click first, unless the click is inside the selection. IDEiL keeps that
  selection.

: On a tab

  * {menu}[Close], {menu}[Close Others], {menu}[Close to the Right], {menu}[Close Saved] and
    {menu}[Close All]
  * {menu}[Save], {menu}[Open to the Side] and {menu}[Move to Other Group]
  * {menu}[Copy Path], {menu}[Reveal in Sidebar], {menu}[Revert], {menu}[Diff with HEAD] and
    {menu}[Compare With…]

  A web tab adds {menu}[Move to New Window].

: In the Explorer

  {menu}[New File…], {menu}[New Folder…], {menu}[Rename…], {menu}[Delete…],
  {menu}[Reveal in Sidebar], {menu}[Copy Path] and {menu}[Refresh]. On a folder, the menu also has
  {menu}[Open as Workspace].

: In the panel

  On a row, the menu has {menu}[Jump]. Anywhere, it has {menu}[Hide Panel]. In the Terminal, it
  also has {menu}[Copy], {menu}[Paste] and {menu}[Kill Shell].

: In the infoview

  {menu}[Pin / Unpin] and {menu}[Toggle Infoview].

: On the status bar and the title row

  The menu of the status bar has the tabs of the panel and {menu}[Key Reference]. The menu of the
  command center has {menu}[Command Palette…], {menu}[Go to File…], {menu}[Go to Symbol…] and
  {menu}[Go to Line…].

{kbd}[Up], {kbd}[Down] and {kbd}[Enter] work in a context menu as in any list. Any other key
closes the menu and does what it does in the editor.

# Zoom
%%%
tag := "zoom"
%%%

The font of the editor is Menlo at 12 points. {kbd}[Cmd-=] makes it one point larger.
{kbd}[Cmd--] makes it one point smaller (between 6 and 40 points). {menu}[View ▸ Reset Zoom]
returns to 12. VS Code uses {kbd}[Cmd-0] to focus its side bar.

The whole window follows the zoom, and the panes keep their sizes. Every pane that is scrolled to
part of a line still shows the same line. On an image tab, the same keys zoom the image instead.
Zoom is a feature of the app. A terminal has its own font size.

# Scrollbars
%%%
tag := "scrollbars"
%%%

The editor, the file tree, the infoview and the panel have overlay scrollbars at their right edge,
as in VS Code. A dragged slider follows the pointer exactly, point by point.

A press in the track above or below the slider scrolls so that the slider is centered on the press.
If you hold the button, the press then drags the slider. This is the default of VS Code
(`editor.scrollbar.scrollByPage` off). The slider does not move by a page.

This holds for every scroll bar of the app:

* the editor groups
* the Explorer
* the infoview
* the Problems, Search and References tabs
* the build output
* a Markdown preview
* the OUTLINE section
* the Key Reference
* a hover and the completion list.

In the terminal editor, the sliders move by rows.

The wheel scrolls everything. This includes the lists of the overlays. With a trackpad or a wheel
that tilts, the editor also scrolls sideways. As in VS Code, these rules apply to the wheel:

* A wheel notch scrolls 50 points.
* A trackpad scrolls 1.25 points for each point that your fingers move.
* Every notch counts, at any speed of the wheel.
* {kbd}[Option] with the wheel scrolls five times as far, in the terminal panel too.

A file in the editor scrolls point by point, not a line at a time. Thus the top and the bottom line
can show in part. A key shows the line with the cursor in whole. The same rules apply to these
parts, and their sliders move with them:

* the file tree
* the lists of the panel
* the quick pick
* a hover
* the infoview
* a diff
* a Markdown preview (its toolbar stays put)
* the Welcome page
* the OUTLINE section
* the Key Reference
* the scratchpad.

A click on a row that is shown in part acts on that row. The OUTLINE section shows its slider while
the pointer is over it. The keys of these parts still move by whole rows (the arrows and pages of
the Key Reference, and {kbd}[Page Up] and {kbd}[Page Down] of the scratchpad). The build output and
the Library page also scroll point by point. The terminal panel scrolls a line at a time.

The wheel scrolls the part of the window under the pointer, also the editor group without the focus.
It leaves the focus where it is. In a list, the wheel moves the view and leaves the selected row
where it is. These lists are the lists of the panel, the quick pick, the Welcome page, the theme
designer and the Library page. A press on a row selects it and does not move the list. A key that
selects a row out of view brings that row into view.

A press that arrives together with wheel turns acts on the row that was drawn under the pointer. If
you turn the wheel while you drag a selection in the editor, the selection extends to the text
under the pointer. {cmd}[View: Toggle Scrollbars] ({menu}[View ▸ Scrollbars]) hides or shows the
scrollbars.

The editor keeps its scroll position for everything that neither moves the cursor nor changes the
text:

* when you show or hide the side bar, the panel, the infoview or the Problems tab
* {kbd}[Esc]
* Copy without a selection
* a drag of a divider
* a resize of the window.

A typed character, a cursor move, a switch of tab or group, and a jump bring the cursor into view.
The find bar always shows the match that it goes to.

# Smooth Scrolling
%%%
tag := "smooth-scrolling"
%%%

If smooth scrolling is on, the app eases a scroll to where it goes, and does not jump there. VS
Code does the same with `editor.smoothScrolling`. These scrolls take an eighth of a second. They
are fast at first and slower at the end:

* a mouse-wheel notch
* in the editor, {kbd}[Page Up] and {kbd}[Page Down]
* in the editor, a jump (Go to Line, a search hit, the end of the file)
* in the editor, any key that moves the view.

A notch during such a scroll adds to it without a jump back. These are never eased: a scroll with a
trackpad, a click on a scroll bar and the terminal panel. Your fingers already move the view
smoothly. A click during such a scroll lands on what is drawn under the pointer.

Such a scroll ends with its pane or document. If you close a popup or switch tabs during a scroll,
no position is left that nobody chose.

Smooth scrolling is off unless you set it to on. {cmd}[View: Toggle Smooth Scrolling] in the
command palette changes it. IDEiL keeps the choice (`smoothScrolling` in
{ref "settings"}[the settings file]).
