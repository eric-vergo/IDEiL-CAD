/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Manual.Figures.Legend
import VersoManual
import Manual.Meta

open Verso.Genre Manual
open IdeilManual

#doc (Manual) "Files, Tabs and Editor Groups" =>
%%%
tag := "files"
file := "Files-Tabs-and-Editor-Groups"
htmlSplit := .never
%%%

IDEiL works on a *folder*, usually the root of a Lake project, and on the files that you open from
it. This chapter covers these topics:

* how to open folders and files
* the Explorer
* tabs and the two editor groups
* saving
* what happens when a file changes on disk
* the recovery of unsaved changes
* the sessions that IDEiL keeps for each project.

# The Welcome Tab
%%%
tag := "welcome"
%%%

When IDEiL starts without a file, and after {menu}[File ▸ Close Folder], it shows the *Welcome*
tab. The tab has the IDEiL logo above the title. Under *Start*, it has the actions
{menu}[Open Folder…], {menu}[Open File…] and {menu}[New File]. Then it lists your recent folders
and recent files. Click a row, or move to it with {kbd}[Up] and {kbd}[Down] and press
{kbd}[Enter]. The {kbd}[×] at the end of a recent row removes it from the list.

{menu}[View ▸ Welcome] shows the tab again at any time. {kbd}[Esc] closes it when another tab is
open.

:::shot "welcome" "The Welcome tab: Open Folder, Open File, New File, recent lists"
The Welcome tab.
:::

# Opening Folders and Files
%%%
tag := "opening"
%%%

: {menu}[File ▸ Open Folder…]

  Choose a folder in the macOS dialog. The folder becomes the *workspace*. The Explorer shows it,
  {cmd}[Go to File…] and the searches look in it, and Lake runs there. If you open another folder,
  it replaces the workspace (IDEiL has one for each window). The tabs that you have open stay
  open.

: {menu}[File ▸ Open File…]

  This command opens a single file. If no folder is open, IDEiL uses the Lake project of the file
  for Lean. The Lake project is the nearest folder above the file with a {file}`lakefile.lean` or
  `lakefile.toml`. The Explorer stays empty.

: {menu}[File ▸ Open Recent…]

  This command lists the recent folders first, then the recent files. Each has a {kbd}[×] to
  forget it.

: {menu}[File ▸ Close Folder]

  This command leaves the workspace. The Explorer empties, the Welcome tab shows again, and the
  open tabs stay.

A file that does not belong to the current folder opens read-only when you switch folders while
the file is open. Thus you do not change another project by accident. The file becomes writable
again when you open a folder that contains it. IDEiL never takes unsaved changes away. A modified
file stays writable until you save it.

A symbolic link in a project can lead to a folder outside it. Lean then uses these settings for the
files in that folder:

* When the folder is in no Lake project, or is a package of your project, the files have the
  settings of your project.
* When the folder is in a different Lake project, the files have the settings of that project. If an
  import then fails, a note beside it names the link and the two projects.

IDEiL asks you to trust the folder too ({ref "workspace-trust"}[Workspace Trust]).

In the terminal editor, the two Open commands ask for a path in a prompt instead. The app does the
same when it cannot show a dialog. The prompt has these functions:

* It lists the entries of the folder.
* {kbd}[Tab] or {kbd}[Right] completes a name.
* {kbd}[Enter] on a folder goes into the folder.
* The first row, {menu}[Open this folder], opens the folder that you are in.

You can also open a folder or files from the command line or the Finder. See
{ref "mac-open"}[Opening Files from the Finder and the Shell] and
{ref "tui-start"}[Starting the Terminal Editor].

# Workspace Trust
%%%
tag := "workspace-trust"
%%%

If you open a Lean project, the project can run its code. See
{ref "guide-hostile-projects"}[Opening Projects You Did Not Write] for what restricted mode stops
and what it does not stop. These things run code:

* Lake runs the {file}`lakefile.lean` of the project before it checks a file.
* The file's own `#eval` and `initialize` run when Lean checks the file.
* git reads the repository's own settings.
* A blueprint site built inside the folder runs the scripts of its pages.

Thus, when workspace trust is on, IDEiL asks before any of this happens.

The first time that you open an untrusted folder (or a Lean file outside any project), a dialog asks
*Trust this folder?*. The dialog names the folders whose code can run: the *Lake project* and the
*Git repository*, or the *Lean file* itself. The *Lake project* is the folder with the
{file}`lakefile.lean` or `lakefile.toml`, which can be above the folder that you opened. The *Git
repository* is the folder with `.git`. If a symbolic link in the project leads to the file that you
opened, the dialog also names the place where the file really is: a *Lake project behind a link*, or
a *Folder behind a link*. Lean checks the file only when you trust the project and that place. But a
build of a trusted project compiles each module that its lakefile names, also behind a link. For a
folder, the dialog adds "Trusting a folder also trusts every folder inside it." In the terminal
editor, the message line asks the same question.

A symbolic link in the path of an open file can get another target. If IDEiL has no trust for the
new place, Lean stops for the file and a banner names the place. No dialog opens while you type.
{menu}[Trust…] on the banner or {cmd}[Lean: Restart Engine] opens the dialog.

The tab can still show the text of the old place, for example when you have unsaved changes or when
the link is gone. IDEiL keeps the place where it read the text. Lean runs the text only when you
trust that place too. {cmd}[File: Revert File] reads the file again.

:::annotated IdeilManual.Figures.Shots.trustPrompt
The trust prompt when you open a Lean file of a folder that IDEiL has no trust for.
:::

: {menu}[Trust]

  IDEiL records those folders as trusted and starts Lean, Lake and git at once. A trusted folder
  covers every folder and file below it.

  If IDEiL cannot record the trust, nothing is trusted. The message line then says "Could not
  record the trust: …". IDEiL cannot record the trust if the trust file cannot be written. It also
  cannot record the trust if the name of the folder holds a line break, a control character or a
  blank at its end. If there is no settings folder, the folder is trusted until IDEiL quits
  ({ref "no-settings-folder"}[Without a Settings Folder]).

: {menu}[Stay restricted]

  IDEiL records no trust. You can read, search and edit. Lean, Lake, Git and the blueprint site of
  the folder do not run, and a banner under the title bar says so. The {menu}[Trust…] button of the
  banner asks again. Its {kbd}[×] hides it for this session.

  IDEiL remembers the choice for exactly those folders, not for the folders inside them. It does
  not show the prompt for them again, also after a restart. The banner still shows. {kbd}[Esc]
  instead closes the prompt for this session only. IDEiL then asks again the next time that you
  start it.

:::annotated IdeilManual.Figures.Shots.restrictedBanner
Restricted mode with the banner under the title bar.
:::

{cmd}[Workspace: Manage Trust…] on a restricted folder asks again. For a folder whose
{menu}[Stay restricted] IDEiL remembered, the dialog says so and adds {menu}[Forget Choice]. After
that, IDEiL asks about the folder again when it is opened. {menu}[Trust] also forgets the choice.

On a trusted folder, {cmd}[Workspace: Manage Trust…] opens the *Workspace Trust* dialog. The dialog
shows these items:

* what is on for the folder
* the trusted folders that cover it. The list includes the record of a parent folder. Each folder
  shows once, also when the folder and the active file are in the same Lake project
* {menu}[Stop Trusting] and {menu}[Close] (Close is selected).

{menu}[Stop Trusting] removes those records and says "Stopped trusting <name>: restricted mode".
This happens at once, whatever tab is shown:

* Every engine worker and Lean server of the folder stops, also those of hidden tabs.
* A running build is canceled.
* The blueprint site of the folder stops.
* The CAD worker of each file of the folder stops, also one that is starting.
* The banner shows, without the prompt.

The message line says "Could not remove the trust: no trust file is set, or it cannot be written".
This happens if IDEiL cannot remove the trust.

IDEiL checks the trust again whenever an engine starts, restarts, or gets a text to check. An
engine restarts through {cmd}[Lean: Restart Engine] or by itself. The check uses the real path of
the folder at that moment. Thus a trusted folder that is replaced by a link to an untrusted folder
is in restricted mode from then on. The prompt names the target of the link. This is also true for
the CAD worker of a file: a folder in restricted mode gets no CAD worker and no geometry.

In restricted mode, {menu}[Blueprint ▸ Build] on a project whose site is generated from its build
opens the trust prompt. The banner takes the banner colors of VS Code (the colors of the list
selection). They are readable in every theme.

In restricted mode, IDEiL does not serve or show a blueprint site that was built inside the
folder. {menu}[Blueprint ▸ Open], Reveal in Blueprint and the other ways to the site lead to the
trust dialog. The site opens when you trust the folder. IDEiL's own manual is not the manual
of the folder, and it opens in any mode. Deletes to the Trash, links that open in the browser, and
the terminal panel still work.

In a restricted folder, `lean` and `lake` typed in the terminal panel are the commands of IDEiL's
own toolchain. A shell opened in a trusted folder finds them through elan, as an ordinary
terminal does. Thus they follow the {file}`lean-toolchain` of the project. A shell keeps the
toolchain that it started with. Open a new shell ({menu}[Terminal ▸ New Shell]) after you trust
the folder or after {menu}[Stop Trusting].

IDEiL never trusts a folder automatically. A folder that is not in the `trust` file asks on its
next open. IDEiL lists the trusted folders, one for each line, in the `trust` file of the settings
folder. It lists the folders remembered as restricted in `trust.restricted` beside it.

In the test build, {env}`IDEIL_TRUST` names another file or sets trust to off
({ref "env-files"}[Files, State and Tools]). {cmd}[Workspace: Manage Trust…] then says "Workspace
trust is off (a test run): everything runs". The shipped app ignores the variable.

# The Explorer
%%%
tag := "explorer"
%%%

The Explorer, at the top of the side bar, is the file tree of the folder. It lists folders first,
then files, both in alphabetical order regardless of case. IDEiL never shows `.lake`, `.git`,
`node_modules` and `.DS_Store`. A file that git reports as changed has a colored letter at the
right (see {ref "git-marks"}[Change Marks]).

With the mouse, a click on a folder opens or closes it. A click on a file opens it. The wheel
scrolls. To use the keyboard, give the tree the focus with a click on it or with {kbd}[F6]. Then
these keys work:

* {kbd}[Up] and {kbd}[Down] move.
* {kbd}[Right] opens a folder.
* {kbd}[Left] closes a folder or goes to its parent.
* {kbd}[Enter] opens the file or toggles the folder.
* {kbd}[Home], {kbd}[End], {kbd}[Page Up] and {kbd}[Page Down] move further.
* A letter key jumps to the next entry that starts with that letter.

{cmd}[Reveal in Sidebar] selects the active file in the tree and opens the folders above it.
{cmd}[File: Copy Path] puts the full path of the active file on the clipboard.
{cmd}[Sidebar: Refresh] lists the tree again. It is the refresh button of the title of the
Explorer, and {kbd}[F5] in the terminal.

# File Icons
%%%
tag := "file-icons"
%%%

These places show a small icon for every file and folder:

* the {ref "explorer"}[Explorer]
* a tab
* the breadcrumbs
* the file lists of the panel.

The icon says what kind it is. The kinds include a Lean file, a Markdown file, an image, a
configuration file, and a folder of tests or sources.

IDEiL draws the icons itself when it is built, one for each of 35 kinds. IDEiL chooses the kind by
the name of the file, without regard to case. It uses the extension, or a well-known name such as
the Lake file. A name of no known kind keeps the generic file icon. The quick-open list shows no
icons. A light theme gets the light variants.

The drawn icons are bitmaps at 100 and 200 % display scale. IDEiL shows its Codicon glyphs in the
colors of Seti instead in these cases:

* at any other scale
* when the icons file is missing
* when you ask for them.

The setting is `fileIcons` in `~/.config/ideil-cad/config`:

```
fileIcons = glyph
```

`drawn` (the default) shows the drawn icons, and `glyph` shows the glyphs. IDEiL ignores any other
value. If you set the environment variable {env}`IDEIL_FILE_ICONS` to `off`, it has the same
effect for one run. If you set it to a path, IDEiL uses that icons file.

# Creating, Renaming and Deleting Files
%%%
tag := "explorer-files"
%%%

The context menu of the tree and the {menu}[File] menu have {menu}[Explorer: New File…],
{menu}[Explorer: New Folder…], {menu}[Explorer: Rename…] and {menu}[Explorer: Delete…]. While the
pointer is over the title of the side bar, it shows buttons for the first two and for
{menu}[Refresh]. The commands act on the selected row. A new file goes into the selected folder,
or into the folder of the selected file. If the tree has no selection, the commands act on the
active file.

New and Rename ask for the name (in the app, in a box in the tree itself), with a default name
selected. {kbd}[Enter] or the {menu}[Create] / {menu}[Rename] button accepts. {kbd}[Esc] cancels.
A new file opens in a tab at once.

If you rename a file, its open tab stays open and follows the new name. The tabs of every file in
a renamed folder do the same. In the Explorer, {kbd}[F2] renames the selected file.

Delete asks first, in a dialog that uses the words of VS Code. On macOS, a deleted file or folder
goes to the Trash, so you can put it back from there. Its tab closes.

If the move to the Trash fails, IDEiL asks, as VS Code does, if it must delete the item
permanently instead. IDEiL deletes nothing for good unless you choose
{menu}[Delete Permanently]. Where there is no Trash, the dialog asks "Are you sure you want to
permanently delete 'x'?" (with "and its contents" for a folder). It also says "This action is
irreversible!".

If a permanent delete fails, IDEiL shows the error with {menu}[Retry], as VS Code does. An example
is a folder that holds a file that cannot be removed. Retry deletes again after the cause is
corrected. A permanent delete refuses a folder that is nested more than 100 levels deep, and the
error names the folder.

In every one of these dialogs, {menu}[Cancel] is the selected button, so {kbd}[Enter] and
{kbd}[Esc] delete nothing. This is a deliberate difference from VS Code, which selects the delete
button.

If a tab with unsaved changes shows the file, or a file inside the folder, the dialog asks the
question of VS Code instead. For a file, the question is "You are deleting a.lean with unsaved
changes. Do you want to continue?". For a folder, it is "You are deleting a folder d with unsaved
changes in 2 files.

Do you want to continue?". The dialog also says "Your changes will be lost if you don't save them.".
It has {menu}[Move to Trash] (or {menu}[Delete]) and {menu}[Cancel], with Cancel selected. It is the
only question.

A delete never follows a symbolic link. If you delete a folder that holds a link, IDEiL removes the
link. It does not touch what the link names, even if that is a folder outside the project.

Go to File, Find in Files, Replace in Files and the Sorries list follow a link only if its target
is inside the folder. IDEiL finds the target with every link along the way resolved. A linked
folder inside the folder is searched, and a linked file inside the folder is listed, with each
real folder once.

These commands skip these links:

* a link to anything outside the folder
* a dangling link
* a link loop
* a link to a folder above.

Thus nothing outside the folder is listed, searched or changed, and a loop cannot block the
search. These commands never list, search or change a file in the `.git` of the repository, also
when a link leads there. They follow links into `.lake`. VS Code follows every link
(`search.followSymlinks`), also outside the folder.

# Going to a File by Name
%%%
tag := "quick-open"
%%%

{kbd}[Cmd-P] ({cmd}[Go to File…]) lists the files of the folder and filters them as you type. It
filters in the same way as the command palette filters commands (`basicl` finds
`Mathlib/Basic/Lemmas.lean`). The list omits files that the {file}`.gitignore` of the project (and
`.git/info/exclude`) ignores. It also omits build output folders such as `.lake`. {kbd}[Enter] opens
the selected file. If the file is already open in a tab, that tab is shown.

IDEiL reads the file list of the folder when the box opens. If you press {kbd}[Enter] before the
list is there, IDEiL opens the best match as soon as the list arrives. IDEiL takes the query as
you type it. Unicode abbreviations such as `\alpha` expand in the editor only.

The prefixes `>`, `@` and `:` turn the same box into the command palette, the symbols of the file
and Go to Line. See {ref "palette"}[The Command Palette].

# Tabs
%%%
tag := "tabs"
%%%

Each open file has a tab in the strip above the editor. The active tab is joined to the text. A
dot instead of the close button marks unsaved changes. It turns into the close button under the
pointer. Each tab shows the icon of its file type.

: Switch

  Click a tab, or press {kbd}[Cmd-Option-Right] and {kbd}[Cmd-Option-Left] ({cmd}[Next Tab] and
  {cmd}[Previous Tab]). In the terminal, the keys are {kbd}[Ctrl-PgDn] and {kbd}[Ctrl-PgUp].
  {kbd}[Ctrl-1] to {kbd}[Ctrl-9] in the app select the first nine tabs. This is the Control key,
  as in VS Code on macOS, where {kbd}[Option-1] types a character. {kbd}[Alt-1] to {kbd}[Alt-9] in
  the terminal editor select the first nine tabs. When the tabs do not fit, the wheel over the
  strip scrolls it.

: Close

  {kbd}[Cmd-W] closes the active tab. A click on its {kbd}[×] or a middle click on any tab also
  closes it. {cmd}[Close Other Tabs] keeps only the active tab. The context menu of the tab also
  has {menu}[Close to the Right], {menu}[Close Saved] and {menu}[Close All]. A tab with unsaved
  changes asks first: {menu}[Save], {menu}[Discard] or {menu}[Cancel]. {kbd}[Cmd-W] again
  discards.

: Move

  Drag a tab over the other editor group to move it there.

Besides text files, a tab can hold these items:

* the Welcome page
* an image
* a Markdown preview
* a diff
* the theme editor
* a web page such as a blueprint or this manual.

These tabs are read-only, and {kbd}[Esc] closes most of them.

# Two Editor Groups
%%%
tag := "split-editor"
%%%

{kbd}[Cmd-\\] ({cmd}[View: Split Editor Right]) splits the editor into two groups side by side.
Each group has its own tabs. The new group on the right starts with an empty tab. The next file
that you open there replaces the empty tab. Commands act on the group with the focus.

: Focus a group

  Click in the group, or press {kbd}[Cmd-1] or {kbd}[Cmd-2]. For the other group, use
  {cmd}[View: Focus Other Editor Group] ({kbd}[Ctrl-K O] in the terminal). The wheel over the
  other group scrolls it without a change of focus, as in VS Code. The focus, the caret and the
  selection stay where they are.

: Move a tab

  {cmd}[View: Move Tab to Other Group] moves the active tab to the other group.
  {menu}[Move to Other Group] in the menu of the tab, or a drag, does the same.
  {cmd}[View: Open to the Side] shows the tab in the other group. A group without tabs closes.

: Join

  {kbd}[Cmd-K J] ({cmd}[View: Join Editors]) puts the tabs of the other group after the tabs of
  the focused group.

A file is open in at most one group. If you open a file that the other group has, IDEiL switches to
it there. You can drag the border between the groups. A double click centers it. For the split, the
window must be wide enough for two editors. IDEiL has at most two groups.

# Saving
%%%
tag := "saving"
%%%

{kbd}[Cmd-S] saves the active file. {cmd}[File: Save All] saves every modified file.
{cmd}[File: New File] opens an empty tab, `untitled-1.lean`, `untitled-2.lean` and the next names
of the same form. The first save asks where to put the file. {menu}[Save] in the question about
the close of the tab does the same.

IDEiL keeps if the file ends with a newline. Lean files are indented with spaces, two at a time.

## Line Endings
%%%
tag := "line-endings"
%%%

IDEiL keeps the line ends of a file. A file can have LF (`\n`), CRLF (`\r\n`) or both, and a save
writes each line end that you did not edit as it was in the file. The status bar shows the
sequence of the active tab as `LF` or `CRLF`, when the bar shows its items. This is the sequence
that IDEiL writes for a new line.

* When IDEiL opens a file, it counts the line ends of the file. If more than half of the line ends
  are CRLF, the sequence is CRLF. If not, the sequence is LF. A file with no line end, and a new
  file, use LF.
* A lone `\r` (a CR with no LF after it) is a line end in the editor, as in VS Code. It counts
  with CRLF. Lean does not read a lone `\r` as a line end: see *A file with a lone CR* below.
* The editor shows each line end as one line break. The cursor columns and the search do not
  see a `\r`.
* {kbd}[Return], a paste, a completion and a code action write new line ends with the sequence of
  the tab.

VS Code writes all the line ends of a file with one sequence when it saves the file. IDEiL does not
do this, because your version control then shows changes in lines that you did not edit.

To write all the line ends of a tab with one sequence, click `LF` or `CRLF` in the status bar, or
use {cmd}[Change End of Line Sequence] in the Command Palette. Select `LF` or `CRLF` in the list.
IDEiL changes each line end of the tab, also when the tab already shows that sequence. The text of
the lines does not change. If a line end changed, the tab has a change to save. This change is one
undo step: {kbd}[Cmd-Z] gives the line ends of before.

*A file with a lone CR.* Lean reads `\r\n` as a line end, as the editor does. Lean does not read
a lone `\r` as a line end. In white space, Lean gives the error
`isolated carriage returns are not allowed`. In a comment, the comment continues after the `\r`.
Thus the text that the editor shows for such a file is not the text that Lean reads from the
disk: a proof can be correct in the editor and wrong in the file, or the other way around. The
message line tells you this each time you go to the tab:

`NAME: a carriage return without a line feed is shown as a line end, but Lean does not read it as
one. Saving preserves these line ends. Use Change End of Line Sequence, then save, to make the
displayed text agree with Lean.`

For a read-only tab, the message says instead that the checks of the displayed text do not cover the
saved file. The reason also stays in the list of {cmd}[Change End of Line Sequence], on the row of
the sequence of the tab, after `current`.

* The marks of the tab are the marks of the text that the editor shows. The tab cannot show the
  double tick `✓✓` while its file has a lone CR ({ref "marks"}[What the Marks Mean]).
* To get the double tick, use {cmd}[Change End of Line Sequence] and save. After this, Lean reads
  from the file the text that the editor shows.
* Replace in Files does not change such a file on disk. It lists the file with the reason
  `a carriage return without a line feed`. Open the file, change its line ends and save it first.
* {menu}[Revert hunk] does not change such a file. The message line gives the reason: git does not
  count a lone CR as a line end, so its line numbers are different.
* The same rule applies to a CR before a CRLF (`\r\r\n`), a CR at the end of the file and a CR
  after an LF.
* Go to Definition, the references, the workspace symbols, the messages of a build and the
  changed lines of git give positions in the file on disk. Lean and git count the lines of that
  file. In a tab with unsaved changes, and in a tab whose file has a lone CR, a position can be on
  a different line.

A line of the buffer itself can end in a CR character (a command can put one there). If the
sequence of the tab is CRLF, Lean reads the saved file differently from the text that the editor
has. IDEiL then saves the file, keeps the unsaved changes of the tab, and gives the reason in the
message line. Remove the character, or change the sequence to LF, and save again.

A save never writes over a file that IDEiL did not see. It writes only where the path of the tab
holds nothing, or holds the very file that the tab read or last saved. The very file has the same
modification time, size and place on the disk. These cases are possible:

* If the name of the first save of a new file is taken, IDEiL asks a question. VS Code and the
  macOS save panel ask the same question: "“made.lean” already exists. Do you want to replace
  it?". The dialog has {menu}[Replace] and {menu}[Cancel], with Cancel selected. Cancel writes
  nothing, and the tab stays untitled. Replace writes there, and the tab takes the name. IDEiL has
  no native save panel. This question is its own, in the window and in the terminal.
* If another file is at the path of a tab, the save asks {menu}[Overwrite], {menu}[Revert] or
  {menu}[Cancel], with Cancel selected. Another file is a file that changed since the tab read it.
  It is also a file that another program made where there was none. Examples are a tab opened on a
  path with no file, and a file that was deleted and made again. {menu}[Overwrite] replaces exactly
  the file that the question was about. If a file changed once more in the meantime, the save asks
  about it again. {menu}[Cancel] keeps both versions. To keep a copy of your edits, cancel,
  copy the text to a new tab and save it with a different name. {menu}[Revert] discards your
  local edits and reads the file from disk. Recovery can bring your edits back if you quit
  with the conflict unresolved. {cmd}[File: Save All] skips such a file and names it.
* IDEiL never writes to a path that has a folder, a broken symbolic link or a file that IDEiL
  cannot write (read-only). The save says why.

IDEiL writes the new text beside the file and flushes it to the disk. The new text then takes the
name of the file in one step. Thus a failed write leaves the old file whole. The file keeps its
permissions, and a symbolic link still points to it.

The first save of a new file also writes the text beside the path and flushes it to the disk. Then
the text takes the name of the path in one step, but only if the name is still free. Thus the path
never shows an empty file or a part of the text. If a different program makes a file at the path
during the save, IDEiL keeps that file and asks the question above.

Before the new text takes the name of a file, IDEiL looks at the file a last time. Some disks can
swap two names in one step (the disks of the Mac in their own format). On such a disk, IDEiL puts
back a file that another program writes after that last look. The save then asks. After each swap,
IDEiL examines what is at the two names, and the save reports what it finds there.

On other disks (for example FAT32 and exFAT), the new text takes the name of the file with a plain
rename after the last look. A different program that writes the file in the short time between that
look and the rename loses its text. If a save stops (a crash or a power failure) before the rename,
the new text stays beside the file in a hidden file `.<name>.<clock>-<n>.save`. IDEiL does not
remove such a file. You can remove it.

IDEiL takes a file that was replaced by another file with the same modification time, size and place
on the disk for the same file. A tab that is restored from a recovery copy compares the modification
time only. IDEiL writes a file in place in these cases:

* a file with more than one name (a hard link)
* a file in a folder where IDEiL cannot create a file.

IDEiL first checks that the file is still the file that the tab read.

IDEiL sees a change only between its read of the file and its write. A different program that has
the file open can write to it after that. Then a save and {ref "replace-in-files"}[Replace in Files]
have these results:

* When IDEiL replaces the file with a new file, the other program keeps the old file open. Its next
  output goes into the old file, which no longer has a name. The path keeps the text of IDEiL.
* When IDEiL writes a hard-linked file in place, the next write of the other program can go into
  the new text.

Stop the other program before you save a file that it writes.

# Quitting
%%%
tag := "quitting"
%%%

{kbd}[Cmd-Q] quits at once, as VS Code does. The close button of the window, and {kbd}[Ctrl-Q] in
the terminal, do the same. IDEiL does not save files with unsaved changes, and it does not ask you.
It keeps their changes as recovery copies. IDEiL restores the changes, still unsaved, the next time
that you open IDEiL ({ref "recovery"}[Recovery of Unsaved Changes]).

The same happens when macOS asks IDEiL to quit: {menu}[Quit] in the Dock, a log-out or a restart.
When a quit dialog opens, the IDEiL window comes to the front. If you close a single tab with
unsaved changes, IDEiL still asks if it must {menu}[Save] or {menu}[Discard] them.

An input method (Japanese, Chinese, a dead key) shows text that you compose before you commit it.
A quit request commits that text into the tab first, as macOS does when a text view loses the
focus. The close button, {menu}[Quit] in the menu, {kbd}[Cmd-Q], the Dock and a log-out each do
this. The committed text is then an unsaved change. A recovery copy keeps it, or the quit dialog
names its tab. {menu}[Save All] in the menu also commits the text first. If the commit does not
reach the tab before the quit, the dialog names the tab with the reason "the text that the input
method composes in it is not in the tab yet".

A quit skips the question only for the tabs whose current text is in a recovery copy. Before the
quit, IDEiL reads each copy again and compares it with the text of its tab. If another program
changed or removed a copy, IDEiL writes it again. For any other tab with unsaved changes, the quit
asks. The dialog says "No recovery copy could be written for a.lean." and gives the reason. It also
says "Your changes will be lost if you don't save them.". It has {menu}[Save All], {menu}[Discard]
and {menu}[Cancel].

A quit dialog names every unsaved item. For more than one item, it gives their number and shows
each item on a line of its own ("Unsaved changes in these 6 items:"). The Scratchpad's input is
always first. If the list is too long for the dialog, a line above the buttons says "Scroll with
Page Down or the wheel." In the terminal, it says "The list scrolls: Page Down." That line stays
in view when the list scrolls. If the terminal is too small to show the list, or too narrow to
show all the buttons, the dialog says "Too small to list the items: enlarge the window". It then
shows only {menu}[Cancel], and {kbd}[Enter] and {kbd}[Esc] cancel. Make the terminal larger, and
quit again.

The dialog gives each tab the name of its file. If two unsaved tabs have the same file name, the
dialog adds the folders that make the names different, as VS Code does in its tabs. Example:
"proj/a.lean" and "sub/a.lean". The message line uses the same names. The dialog shortens a name
that is wider than 60 columns in the middle with "…". A wide character, for example a Chinese
character, takes two columns. If two shortened names are the same, the dialog shows the part where
the two paths are different, after "…". Example: "…dddd1eeee/a.lean" and "…dddd2eeee/a.lean".

If the dialog is narrower than a name, the dialog shortens the name again to the width of the
dialog, in the same way. The dialog never shows two items on two lines that are the same. If the
dialog is too narrow to show where two names are different, each line starts with its number in
the list ("1. ", "2. "). If the terminal is too narrow for these numbers, the dialog shows no line
of the list, and says "Too small to list the items: enlarge the window". In the GUI, each item has
one line.

Some characters show as nothing, as a blank, or as a different character, or change the direction
or the spacing of the text: a zero-width space, a joiner, a soft hyphen, a bidirectional mark, a
variation selector, a space that is not a usual space, a control character, a braille blank
(U+2800), a character that has no glyph (a private-use or unassigned character), or an accent that
is a separate character. The terminal does not show an accent that is a separate character, and two
of the same accent on one letter look like one accent. Thus the dialog shows each of these
characters as its code. Example: "a⟨U+200B⟩b.lean" for a name with a zero-width space between "a"
and "b", and "e⟨U+0301⟩.lean" for an "e" with a separate accent. This is also true for a joiner or a
variation selector in an emoji or in a word, for example "👨⟨U+200D⟩👩.lean". A usual space at the
start or at the end of a name, next to a "/", or next to another space also shows as its code,
"⟨U+0020⟩". Thus, if two names are different in such a character, the dialog shows two different
labels. If the dialog shortens a name, it does not cut a code. Letters that look the same in two
scripts (the Latin "a" and the Cyrillic "а") show as they are. Thus two such names can look the
same. The message line and the list of recovery copies that IDEiL could not remove use the same
form.

Only the buttons of a quit dialog answer it. {kbd}[Enter] runs the selected button, and {kbd}[Tab]
selects the next button. {kbd}[Esc] cancels, and {kbd}[Cmd-S] does the same as {menu}[Save All].
{kbd}[Cmd-Q], {menu}[Quit] in the menu and the close button do nothing while the dialog is open.
Thus a second key press does not discard your changes. {menu}[Discard] keeps the copies of the
other tabs. If no copy can be written at all (the folder cannot be written, the disk is full), the
quit asks about every unsaved tab.

IDEiL keeps the input line of the Scratchpad in a recovery copy too. If no copy keeps the input, the
question names the input first ("Unsaved changes in the Scratchpad's input, a.lean."). This
happens when copies are off, or when IDEiL cannot write them. The quit then asks also when no tab is
unsaved. The quit does not ask in these cases:

* an empty input
* the code of a page in the input.

IDEiL cannot save the input to a file. When the input is the only unsaved text, the dialog says "The
Scratchpad's input has no recovery copy" and gives the reason. It also says "It cannot be saved to
a file. Quitting loses it.". It has {menu}[Quit] and {menu}[Cancel], and {menu}[Cancel] is selected.
{kbd}[Tab] and then {kbd}[Enter] select {menu}[Quit] and quit.

{menu}[Save All] in a quit dialog saves each unsaved tab. When all the saves succeed, IDEiL checks
again before it quits, as VS Code does. If a recovery copy keeps the input, IDEiL quits, and the
next start restores the input. Otherwise IDEiL asks about the input alone.

A dialog acts on the text that it names when it opens. Example: a copy write fails while the
dialog is open. Then {menu}[Discard] does not discard the input that the dialog did not name.
IDEiL asks about the input first.

If IDEiL cannot remove a recovery copy of text that you discarded or saved, IDEiL tells you before
it quits. The dialog names the copies. It says "The next start does not restore them.". IDEiL
records this in a file beside the folder of the copies. If IDEiL cannot write that file either, the
dialog says that the next start restores them. {kbd}[Enter] quits.

When a save fails, IDEiL stays open. The dialog closes, and the message names the
files that IDEiL did not save, with the reasons. Example: "Not saved, IDEiL stays open: b.lean
(is read-only)". The message names a maximum of three files. {menu}[Save] in the dialog of
{cmd}[Close Tab] saves the tab, and then closes it.

If you press {kbd}[Cmd-Q] while a different dialog is open, IDEiL closes that dialog unanswered and
quits, as VS Code does with its own dialogs. It quits at once when the recovery copies are current.
Otherwise it quits through the quit question.

If a command still runs in the terminal panel, {kbd}[Cmd-Q] asks first, because a quit ends the
command. Before a quit, IDEiL saves the layout of the window and the session of the project.

To be asked about every unsaved file on a quit, set `askToSaveOnQuit = on` in the settings file
({ref "settings"}[Settings]). {kbd}[Cmd-Q] then shows a dialog that names the files. The dialog
offers {menu}[Save All], {menu}[Discard] and {menu}[Cancel]. Discard also drops the recovery
copies of the files. When a recovery copy keeps the input of the Scratchpad, the dialog does not
name the input, and IDEiL keeps its recovery copy.

If IDEiL keeps no recovery copies (`IDEIL_RECOVERY=off`), a quit with unsaved files or an input in
the Scratchpad always asks.
Then the close button of the window closes a dialog that is open (the trust prompt, a delete
question) unanswered, and quits. It asks first only about unsaved files.

# When a File Changes on Disk
%%%
tag := "changed-on-disk"
%%%

IDEiL notices when another program changes an open file. Examples are another editor,
`git checkout` and a command in the terminal panel. IDEiL looks at every open tab every two
seconds. It also looks at once in these cases:

* when the window comes to the front
* when you switch tabs
* on {cmd}[Sidebar: Refresh]
* before a diff or an audit.

These cases apply:

* IDEiL reloads a tab without unsaved changes. The new text appears, the cursor stays where it
  can, and IDEiL drops the undo history of the old text. Lean checks the new text from the start
  of the file, as when you open it: no mark comes from a result of the old text. IDEiL also
  reloads a tab that is not shown. Its mark then says `Δ`, changed since its last check, and Lean
  checks the file from its start when you show the tab. Then the re-check runs, as after an open.
* A tab whose file was deleted keeps its text, now as unsaved changes. IDEiL says
  `file deleted on disk (Save writes it again)` once.
* A tab with unsaved changes keeps them. IDEiL says
  `file changed on disk (Revert File to reload)` once. {cmd}[File: Revert File] reloads the file
  and drops your changes. A save instead asks if you want to {menu}[Overwrite] the new version,
  {menu}[Revert] to it, or {menu}[Cancel].
* A file that appears where a tab had none is a change like any other. Examples are a tab opened
  on a path with no file, and a file deleted and made again. A tab without unsaved changes shows
  its text. IDEiL tells a tab with unsaved changes, and its save asks.
* If IDEiL cannot read the changed file, the tab keeps its text, which now counts as unsaved
  changes. The causes are: the file is no longer UTF-8 text, the file is too large, or a folder
  took its place. IDEiL says once
  `the file on disk can no longer be read (not valid UTF-8 text); the tab keeps its text`. The text
  of the tab is no longer the text of the file, so no mark says that it was checked as saved. A
  save asks {menu}[Overwrite], {menu}[Revert] or {menu}[Cancel] before it writes over the file.

IDEiL does not notice a file that another file replaced with the same modification time, size and
place on the disk.

# Recovery of Unsaved Changes
%%%
tag := "recovery"
%%%

IDEiL keeps every unsaved change, as the hot exit of VS Code does. About a second after your last
key, IDEiL writes a recovery copy of each tab with unsaved changes. If you type without a pause,
it writes a copy at least every three seconds. IDEiL writes copies of these:

* a file that you changed
* a new file that you never saved ({cmd}[File: New File])
* the input line of the scratchpad.

A tab can have unsaved changes although you did not change it: its file has a carriage return
that Lean does not read as a line end ({ref "line-endings"}[Line Endings]). Such a tab gets a copy
only after you change its text or its end-of-line sequence. Undo counts as a change if it takes
the text away from what you saved with Save or Save All. This applies in either editor group.
A start restores a copy of an earlier
session into such a tab as into a tab without unsaved changes.

If IDEiL quits or crashes, or the machine loses power or restarts, the next start of IDEiL on that
folder restores every one of them. Each tab reopens in its place with its unsaved text, marked as
modified. The tab shows {kbd}[↺] while the restored changes are unsaved. The message line, and the
tab when you switch to it, say when the copy was written (`Restored unsaved changes from 14:32`).
IDEiL restores the text as one change. Thus {kbd}[Cmd-Z] shows the file as it is on disk, and
{kbd}[Cmd-S] saves the restored text.

The restored text includes the line end at its end. If you typed a line break at the end of a file
that has no final newline, the restored tab shows that line break as an empty last line, and
{kbd}[Cmd-Z] removes it. A tab without unsaved changes always holds the text of its file: the
lines, the line end at the end and the end-of-line sequence. Thus its double tick is a verdict on
the file on disk: the re-check checks that text again from the start of the file. The other marks
of the tab come from the usual check of Lean, which can keep a result of an earlier text after an
edit ({ref "changed-on-disk"}[When a File Changes on Disk] tells what happens when another program
changes the file).

* If the file changed on disk after the copy was written (another editor, `git checkout`), the tab
  keeps your unsaved text. It says that the file changed on disk. A save then asks if you want to
  {menu}[Overwrite] the newer file, as for any file that changed on disk.
* If the copy has no line end at its end and the file on disk has one, the tab has no line end at
  its end. {kbd}[Cmd-Z] does not add the line end again. The tab keeps unsaved changes until you
  save it or use {cmd}[File: Revert File].
* If the file is gone, the tab returns with its old path and your text. A save writes the file
  again.
* IDEiL does not open a copy that it cannot read (it is damaged, or IDEiL did not write it). The
  message line says so once. IDEiL sets the copy aside with `.bad` added to its name (`.2.bad`,
  `.3.bad` when that name is taken). It never replaces a copy that it set aside. A copy that IDEiL
  cannot rename stays where it is. IDEiL never deletes it.
* If the file on disk can no longer be read as text, the tab returns with your text. It also shows
  the notice "the file on disk can no longer be read as text (a save asks before overwriting it)". A
  save asks {menu}[Overwrite], {menu}[Revert] or {menu}[Cancel]. If you open such a file by hand
  later, IDEiL keeps and names its copy, but does not restore it.
  {cmd}[File: Restore from Recovery Copy] refuses that tab.

If IDEiL cannot write the copies, the message line says once "Recovery copies cannot be written (…);
a quit asks before discarding unsaved changes". The cause is a folder that is not writable, or a
full disk. If one tab cannot have a copy, it says "No recovery copy of a.lean: …; a quit asks before
discarding its changes". A tab cannot have a copy in these cases:

* its name or path cannot name one
* its text is over 128 MiB
* IDEiL was not able to read its file.

IDEiL removes a copy when you save the tab, revert it, undo to the saved text, or close the tab
without a save. IDEiL keeps what you typed up to the last copy. A crash loses only the text after
the last copy.

This is at most about a second of text after you stop, and three seconds if you type without a
pause. IDEiL writes each copy to the disk itself before it counts the copy as written. It writes a
temporary file, flushes it with the drive's own cache, then renames it into place. Thus a power
cut never leaves a half-written copy.

*Where the copies are kept.* IDEiL keeps the copies in your settings folder, in
`~/.config/ideil-cad/recover/`. Only you can read them. IDEiL never keeps them in the folder of the
file, so they cannot end up in a repository or a synced folder. They stay until the tab is saved,
reverted or closed.

Each running IDEiL keeps its copies in a folder of its own in `recover/`. Thus two IDEiL windows
can edit the same file, and one window never replaces the copies of the other. A start restores
the copies of an IDEiL that stopped, never those of an IDEiL that still runs. If two IDEiL that
stopped both kept a copy of the same file, the start restores both. The newer copy goes into the
tab of the file. The older copy opens in a new tab, for example "a.lean (recovered 14:32)". The
same applies to two new files of the same name and to two inputs of the Scratchpad. If the older
copy has the same text as the newer one, IDEiL opens it only once.

*Two computers.* Your settings folder can be on a network volume, or synchronized between two
computers. The name of each folder in `recover/` contains an id of the computer. IDEiL makes this
id from a hash of the hardware id of the Mac. The name does not contain the name of the computer.
If IDEiL cannot read the hardware id, it makes a random id one time. It keeps this id in
`~/Library/Caches/ideil-cad/host/id`, outside the settings folder, because the settings folder can
be synchronized. The log then says "this computer's hardware id cannot be read" one time. If IDEiL
starts more than one time at the same moment, all the starts use the id that is in this file. IDEiL
does not replace or remove a correct id in this file. If IDEiL cannot read this file, it does not
change it. If IDEiL cannot keep an id, that IDEiL uses a random id of its own, and the log says
why. IDEiL cannot see if IDEiL on the other computer still runs. Thus a start restores the copies
of the other computer, but it never removes them. The message line says "1 of them is another
computer's copy, which stays in the recovery folder until IDEiL on that computer removes it". IDEiL
on the other computer removes its copies when it restores them, or when you save or discard their
text there. Until then, each start on this computer restores them again. A folder without a
computer id (from an older IDEiL) counts as a folder of this computer. Thus, on a shared settings
folder, each computer can restore and remove the copies in such a folder. Do not use an older IDEiL
on the other computer at the same time.

IDEiL opens the folder of its copies one time and writes each copy through that open folder. If
another program replaces the folder with a link, IDEiL writes nothing through the link. The
message line then says "Recovery copies cannot be written", and a quit asks. If another program
removes the folder, IDEiL makes it again at the next write and writes all the copies again. IDEiL
counts a copy as written only when the disk has the file and the folder entry. If the flush of the
folder fails two times, IDEiL counts the copy as not written, and a quit asks.

A folder in `recover/` with a name that IDEiL does not use is not the folder of an IDEiL. IDEiL
writes its name one time in the log. If it holds copies, a start restores them as copies of no
IDEiL.

If IDEiL runs without a settings folder (`IDEIL_HOME=off`, or with no home directory), the copies
go to your own temporary folder instead. This is `ideil-cad-recover/` in `$TMPDIR`, or in the
per-user temporary folder that macOS gives you. It is never the shared `/tmp`. The copies survive a
crash of IDEiL. But macOS empties that folder at a restart, so they do not survive a restart or a
power cut.

*Open a copy by hand.* IDEiL restores a copy that was written while another folder was open when
that folder is opened. If that folder no longer exists, IDEiL restores the copies of its files with
the usual notice. This happens when IDEiL starts without a folder (from the Dock or the Finder). If
you open its file from elsewhere, IDEiL says that a recovery copy is there and where it is kept.
{cmd}[File: Restore from Recovery Copy] then puts its text into the tab, as one unsaved change.
IDEiL does not do this if you would lose unsaved changes of the tab that Undo cannot bring back.
Save the file or close it without saving, and then use the command again.
When a copy of an earlier session and the copy of your changes in this session are there for one
file, the command reads the copy of the earlier session.

*Recovery set to off.* `IDEIL_RECOVERY=off` keeps no copies and restores none. A quit with unsaved
files then asks. IDEiL restores a file in a folder that you did not trust like any other file, in
restricted mode ({ref "workspace-trust"}[Workspace Trust]). Nothing of the folder runs. The
terminal editor also writes the copies when a signal stops it.

# Sessions
%%%
tag := "sessions"
%%%

For each folder, IDEiL remembers these items:

* the open tabs with their cursor and scroll positions
* the active tab
* the layout (which panes are shown and their sizes).

If you open the folder again, IDEiL restores them. IDEiL keeps the sizes in points, as the app lays
out its panes. Thus a side bar returns at the same width on screen, whatever the font size of the
editor. Two editor groups return in the proportion that they had, in a window of any width.

The terminal editor reads the same file. It shows the panes at the columns that those points give
at the default font. A session saved by an older IDEiL still opens. IDEiL reopens a tab with
unsaved changes from the file on disk. The tab then gets its unsaved text back from its recovery
copy ({ref "recovery"}[Recovery of Unsaved Changes]). Diffs, previews, images, web pages and the
theme editor are not part of a session.

If you closed tabs and you want the session again, {cmd}[View: Reopen Session Tabs] opens the tabs
of the session again. This is the session that IDEiL restored, or the last session that it saved.

# Images
%%%
tag := "images"
%%%

PNG, GIF, BMP and JPEG files open as images in the app. The terminal editor shows a box with the
size and format of the image. The row above the picture has these buttons:

* fit the image to the tab
* show it at its actual size
* zoom in
* zoom out.

These keys and actions do the same:

* {kbd}[+] or {kbd}[=], {kbd}[-], {kbd}[1] (actual size) and {kbd}[f] (fit)
* the wheel over the image
* {kbd}[Cmd-=] / {kbd}[Cmd--] / {menu}[View ▸ Reset Zoom].

{cmd}[Image: Fit to Window] and {cmd}[Image: Actual Size] are in the {menu}[View] menu. The
notification when the tab opens gives the size of the picture in pixels and the size of the file.
The status bar, when it is shown, gives the zoom and the same sizes. {kbd}[Esc] closes the tab.

# CAD View
%%%
tag := "cad-view"
%%%

A Lean file with `#cad` commands makes solids. {cmd}[CAD: Open CAD View to the Side] shows one of
them beside the file, as a Markdown preview opens beside its file. The command is in the palette, in
the {menu}[View] menu, and in the editor's context menu of a Lean file with a `#cad` command. With
the cursor on the line of a `#cad` command, the view shows that command's solid first. When that
command gave no solid, because its term has an error for example, the view says so and shows none;
use the key `]`, or press the name of another solid, to see that one. The terminal
editor draws no picture, so the commands are in the app only.

The file beside the view stays live. Its check goes on while you work in the view, and its results
and its tick come without a click into the file. If you open another Lean file in the place of the
view, that file is live, and the results of the first file say that they are from the last check.

The message of a `#cad` command counts the faces, edges and vertices of the boundary. Where a solid
touches itself, what two of its pieces share is counted once for each: two blocks that share only an
edge have 24 edges and 16 vertices.

`#cad` also takes a loft, a call of `Loft.through` with outlines at rising heights. The message
gives bounds on its volume: the volume is the number, give or take what stands after `±`. leancad
gives no exact volume and no area of a loft. {cmd}[CAD: Change the Loft's Kind…] lists the kinds of
the loft at the cursor: a smooth or a straight skin, which corners belong together, and how the skin
leaves the lowest and the highest outline. A choice changes the one argument in your text, as one
undo step, and `#cad` measures the new loft. The choice now in force and those that cannot be made
are grey and say why. {cmd}[Quick Fix…] shows the same choices. An angle, a height to hold it or the
number of a corner gets a first value, which you change in the text. A loft that leancad refuses has
the reason at the call.

In the CAD view, point at the loft or select a part of it and hold the right button. The ring has
the other choice for the upper end above and for the lower end below, the other skin on the left,
and how the corners are matched on the right. Move towards one and let go: the text and the picture
change, and one undo takes both back. What is in force has a coloured rim. A choice that leancad
does not accept for this loft is grey, and the status says why. The short right click has the same
choices in a menu, and {cmd}[CAD: Change the Loft's Kind…] all of them in a list. Each choice is a
command too, such as {cmd}[Loft: Straight Skin], so you can put it on a ring of your own or give it
a key. A loft that leancad refuses has no picture, but its ring opens anywhere in the view.

The row under the picture says how the view draws the solid. If the scene has triangles,
the graphics processor (GPU) draws the faces and the visible edges. A note from the CAD worker
can name faces that have no triangles. If there are no triangles, or if the GPU cannot draw the
scene, the view asks the worker for a picture and draws the edges over it. The worker casts
rays through the solid to make that picture. Both pictures are approximate.

The second row lists the solids of the file by the line of their command. Press a solid to
show it, or use the keys `[` and `]` to step through the solids.

The buttons above the picture, and their commands, turn the view:

* {cmd}[CAD: Front View], {cmd}[CAD: Top View], {cmd}[CAD: Right View] and
  {cmd}[CAD: Isometric View] turn the view to a standard view, with `z` up. The commands
  {cmd}[CAD: Back View], {cmd}[CAD: Left View] and {cmd}[CAD: Bottom View] show the opposite sides;
  they have no button
* {cmd}[CAD: Fit View] (also {kbd}[f]) frames the whole solid
* {cmd}[CAD: Refresh View] asks again for what failed.

A ring is a round menu of up to eight commands over the picture:

* Hold Ctrl+Shift (the Ctrl key, not Cmd) and press the left, middle or right mouse button for the
  first, second or third ring. {cmd}[CAD: Open Ring 1], {cmd}[CAD: Open Ring 2] and
  {cmd}[CAD: Open Ring 3] open them without a button held: the arrow keys mark a command,
  {kbd}[Enter] runs it, and so does a press on its button.
* Hold the right button alone for a ring that fits what is under the pointer. A short right click
  opens the ordinary menu.
* Move towards a command and let go to run it. The middle of the ring names the command. A quick
  stroke works before the ring shows; the status then says which command ran.
* Move back to the middle and let go, or press {kbd}[Esc], to run nothing.

Near an edge of the view the ring is drawn moved inward. The commands and the look of the rings are
in the settings file ({ref "config-file"}[the settings]: `ring1`, `ringRadius` and the others).

The GPU can draw every standard view. The worker makes pictures only with `z` up, so in the top view
without the GPU you see only the edges. The view follows its file: after an edit it keeps the last
picture, says that it is out of date, and replaces it when the new one comes. It does the same after
a build of a module that the file imports. If you close the
tab of the file, the view keeps the last text and says so. A separate Lean
process, the file's CAD worker, computes the geometry; it runs only while the view is open, also
when the view's tab is not in front, and it ends when you close the view. It uses about as much
memory as the file's own Lean process. In a folder that you do not trust, the view shows nothing
and says so ({ref "workspace-trust"}[Workspace Trust]). Text that the worker gives (why it failed,
or a note on the scene) is shown after `CAD worker:`, never in the place of the view's own words.
{kbd}[Esc] closes the tab.

IDEiL itself holds part of the CAD view library. In a project with its own copy of that library,
the embedded engine ({env}`IDEIL_ENGINE`=`embedded`) does not check a file whose imports reach the
project's copy, and says so: the supervised engine, the default, checks it. This is also true when
you add such an import to an open file, or when you go to such a file in a different tab.

# Sketches

%%%
tag := "cad-sketch"
%%%

A sketch is a drawing in a plane: points, lines, segments, circles and arcs, with constraints
between them. A file that has `import SketchView` can write one in a `sketch do` block. The
command `#sketch` says in words whether the constraints fix the sketch, how much is still free,
and which constraints repeat the others or conflict with them. A `place` line says where a free
point is drawn.

{cmd}[CAD: Sketch Mode] shows the sketch in the CAD view, from above. Green parts are fixed by the
constraints, blue parts are free, and red parts are in a conflict. The row under the picture says
the same in words for the part under the pointer. The constraints are in a list at the left. Point
at one to see its parts, or press it to go to its statement.

The row of buttons at the top of the picture has the tools, *Change Number*, *Delete*, and the
constraints that fit what is selected. Point at a button to read its name. The ring of the right
mouse button has the same commands.

* *Drag* a free point: the numbers of its `place` line change in the file while you move. The
  whole drag is one step of Undo. {kbd}[Esc] puts the text back as it was. While you drag, the
  picture is approximate. When you let go, the exact solver reads the new text.
* *Draw* with {cmd}[Sketch: Draw Point], {cmd}[Sketch: Draw Line], {cmd}[Sketch: Draw Segment],
  {cmd}[Sketch: Draw Run of Segments], {cmd}[Sketch: Draw Circle] and {cmd}[Sketch: Draw Arc], then
  click the places. A click on a point uses that point. A run of segments ends at a point of the
  sketch, at its own first point, with {kbd}[Enter], or with a double click.
* *Constrain* what you select. A click selects a part, and {kbd}[Shift] with a click adds one. The
  row under the picture names the constraints that fit, and the palette has a command for each. A
  length, a radius or an angle asks for its number: `5`, `1/3` and `√2 + 1` are numbers it takes.
  {cmd}[Sketch: Change Number] changes the number of a constraint.
* *Delete* with {kbd}[Delete] or {cmd}[Sketch: Delete Selection]. The statements that need a
  deleted part go with it, and the view says how many.

Each change is an edit of the file. {kbd}[Esc] gives up the drag, then the points that you placed,
then the tool, then the selection. After that it does nothing: it does not close the view. A sketch
that is not a `sketch do` block of the file, one that a function makes for example, can be seen and
not changed, and the view says why.
