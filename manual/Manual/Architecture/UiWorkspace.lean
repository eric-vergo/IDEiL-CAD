/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import VersoManual
import Manual.Meta
import Ideil.UI.App

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open IdeilManual

#doc (Manual) "Around the Editor" =>
%%%
tag := "arch-ui-workspace"
htmlSplit := .never
%%%

This chapter is about the features around the editor:

* the bottom panel and its tabs
* the file tree and git
* the search of the project and the sorry tracker
* the terminal panel
* the special tabs: diffs and the audit, images, Markdown previews, the Welcome page, web pages
* the workspace switch and the blueprint.

Almost each of them uses the file system or a process. Thus the pattern of this chapter is the
job. The reducer asks with a {name}`Ideil.UI.Cmd`, and the shell does the work
({ref "arch-ui-shell-jobs"}[Jobs]). The answer comes back as an {name}`Ideil.UI.AppMsg` that holds
sufficient data to recognize a stale answer.

# The Panel
%%%
tag := "arch-ui-workspace-panel"
%%%

The pane under the editor has tabs ({name}`Ideil.UI.PanelTab`): Build, Problems, References,
Terminal, and, after their first use, Search, Audit, Sorries and Scratchpad.
{name}`Ideil.UI.PanelState` keeps the active tab, and the selection and scroll of each list tab.
The header names the tabs, with the active one in brackets. A tab can show a row of buttons.

The engine bridge owns the data of the Build tab ({name}`Ideil.UI.BuildPanel`). It runs `lake build`
and parses its output. Only the visibility and the selection of the tab are part of the reducer. The
pane takes a third of the rows, at most ten.

In the terminal, it is not drawn below twelve rows. Thus the editor always keeps most of a small
terminal. IDEiL calculates the Problems rows from the state on request, and never stores them, so
they cannot become stale. They are the diagnostics of each open document, then the entries of the
build for files that are not open.

# The File Tree
%%%
tag := "arch-ui-workspace-tree"
%%%

{name}`Ideil.UI.FileTree` is the tree of the side bar, and it is lazy. The children of a folder are
not known until the shell lists it. An expansion of a folder gives
{name Ideil.UI.AppJob.listDir}`AppJob.listDir`. {name}`Ideil.UI.FileTree.setChildren` applies the
answer, {name Ideil.UI.AppMsg.dirLoaded}`AppMsg.dirLoaded`. It keeps the expansion of the folders
that are still there. The rows are a pre-order flattening of the expanded nodes.

Folders sort before files, case-insensitively. The tree never shows `.lake`, `.git`,
`node_modules` and `.DS_Store`, and also never shows recovery copies and build outputs. Quick open
takes its candidates from a separate scan of the workspace
({name Ideil.UI.AppJob.scanWorkspace}`AppJob.scanWorkspace`). The scan has a cap, so that a very
large folder cannot stop it.

New File, New Folder, Rename and Delete ask for a name in an input prompt (or a confirmation
dialog). Then they send the shell a job. The answer of the job does these steps:

* It lists the folder again and reveals the new entry.
* It opens a created file.
* It changes the tabs of a renamed file, or of the files under a renamed folder, to the new path.
* It closes the tabs of a deleted file.

# Git
%%%
tag := "arch-ui-workspace-git"
%%%

{name}`Ideil.UI.GitState` is the view of the repository that the reducer has. It holds the branch, a
mark for each changed path, and the hunks of the active file. An update hook (`gitKick`) asks for
`git status` when IDEiL wants one and none is running. It wants one at the first frame, a save, when
the window gets the focus again, at Refresh, and at a commit. If IDEiL wants a status while one
runs, the hook asks one more time when it answers. Thus bursts become one request, and typing never
asks.

When the status is known, the hook asks for the `git diff -U0` of the active file. It asks only if
the file is changed and its hunks are not in the cache. The parse is pure:

* {name}`Ideil.UI.Git.parseStatus` reads `git status --porcelain=v1 -z -b`.
* {name}`Ideil.UI.Git.parseHunks` reads the `@@ -a,b +c,d @@` headers.
* {name}`Ideil.UI.Git.gutterMark` tells what the gutter shows on a line.

```lean (name := uiGitEx)
open Ideil.UI in
#eval do
  let (branch, marks) := Git.parseStatus
    "## main...origin/main\x00 M A.lean\x00?? new.txt\x00"
  IO.println s!"branch {branch.getD "?"}"
  for (p, m) in marks do IO.println s!"{p}: {reprStr m}"
  let hs := Git.parseHunks
    "@@ -2,0 +3,2 @@\n+x\n+y\n@@ -7 +9,0 @@\n"
  let mark (l : Nat) := match Git.gutterMark hs l with
    | some .deleted => "▔" | some _ => "▎" | none => "·"
  IO.println (String.join ((List.range 11).map mark))
```

```leanOutput uiGitEx
branch main
A.lean: Ideil.UI.GitMark.modified
new.txt: Ideil.UI.GitMark.untracked
··▎▎·····▔·
```

A press on a gutter mark opens the menu of the hunk. Its entries show the diff, revert the hunk, or
diff the full file with `HEAD`. A revert applies after the text of the file at `HEAD` has arrived.
Commit commits only the active file.

# Search and the Sorry Tracker
%%%
tag := "arch-ui-workspace-search"
%%%

Find in Files asks for the query in an input prompt, and searches while you type. The reducer runs
{name}`Ideil.UI.State.searchTypeTick` on each tick and after each key. It keeps the text of the box
and the time of its last change in {name Ideil.UI.State.searchTyped?}`State.searchTyped?`. It uses
the rule of {name}`Ideil.UI.Debounce.decide` and the clock of the reducer,
{name Ideil.UI.State.nowMs}`State.nowMs`:

* {name Ideil.UI.Search.typeDelayMs}`Search.typeDelayMs` (300 ms) after the last key, it starts the
  search.
* A newer search stops the older one ({name Ideil.Project.Search.latest}`Search.latest`).
* An empty box stops the search ({name Ideil.UI.AppJob.searchCancel}`AppJob.searchCancel`) and
  clears the list.
* Enter searches immediately.

Go to Symbol in Workspace asks its request in the same way, after
{name Ideil.UI.QuickPick.wsDelayMs}`QuickPick.wsDelayMs` (200 ms) without a key
({name Ideil.UI.QuickPickState.wsPending}`QuickPickState.wsPending`).

The search gives {name Ideil.UI.AppJob.searchFiles}`AppJob.searchFiles` with a new id, and shows the
Search tab. {ref "arch-ui-state-cmds"}[Commands and Jobs] runs the full exchange as an example. The
job searches one list of files and editor versions in path order. It compares the text of open
copies before it searches. It counts equal copies once. A different version can have no matches.
The job checks file identities before it excludes tabs outside the workspace. If two names on
disk refer to one file, the list shows both names. The replacement plan excludes both paths.

The reducer checks the job id, workspace, tab identities, generations and permissions. It accepts
preview rows while the job runs. The final report gives the count, gaps and conflicting versions.
Opening a result in a new tab or an empty split keeps the selection during a fresh search.
Each replacement question has its own token. The reducer accepts it once, only for the search
generation, inputs and results that produced the dialog. A refresh closes the question.
Replace in Files requires complete coverage and all matches in the preview. It excludes conflicts
and read-only copies. It changes writable buffers through the editor and sends disk hits to the
shell. After that, the search runs again.

The sorry tracker works in the same way, with its own scanner ({name}`Ideil.UI.Sorries.scanLines`).
A hit is the full word `sorry` outside comments and string literals. Thus `sorry_lemma` and
`sorryAx` are not hits, but `(sorry)` is. The disk half runs on a job. IDEiL merges the open buffers
immediately, and the list follows each save while the tab is open.

```lean (name := uiSorryEx)
open Ideil.UI in
#eval
  Sorries.scanLines
    #["theorem t : P := sorry -- sorry", "x := sorryAx",
      "/- sorry -/ (sorry)", "s := \"sorry\""]
```

```leanOutput uiSorryEx
#[(0, 17), (2, 13)]
```

# The Terminal Panel
%%%
tag := "arch-ui-workspace-terminal"
%%%

The terminal tab shows a shell that runs on a pseudo-terminal. Its state
({name}`Ideil.UI.TerminalState`) is the pure emulator of {ref "arch-term-vt"}[The Terminal
Emulator]. {name Ideil.UI.AppMsg.ptyOutput}`AppMsg.ptyOutput` gives it bytes. The state also holds
the scrollback offset and the life cycle of the shell. The pty itself is in the shell, so the
reducer only sends `ptyInput`, `ptyResize` and `ptyKill` jobs.

While the tab has the focus, the keys go to the shell, encoded as an xterm sends them. The
exception is a pass-through set: Cmd chords in the GUI, F6, Ctrl-Q, the toggle, and zoom. The
replies of the emulator to the program go directly back as input. An update hook resizes the pty
each time that the size of the body changes: a window resize, a header drag, zoom, the side bar.
Each job and answer holds the id of the terminal. Thus a second terminal can use the same messages.

# Special Tabs
%%%
tag := "arch-ui-workspace-tabs"
%%%

The {name}`Ideil.UI.DocKind` of a tab decides how IDEiL draws it, and which keys and presses it
takes before the editor does. Its buffer holds one line for each row that you can select, so the
usual movement works.

: Diffs and the audit

  A side-by-side diff ({name}`Ideil.UI.DiffData`) holds the rows of the two columns and their
  kinds. Its buffer is the right side. Thus the caret, `Ln N` and scrolling work as in a text tab.
  *Diff with HEAD* asks the shell for the file at `HEAD`. *Compare Active File with…* takes a second
  file from quick open.

  The Comparator audit opens a challenge and a solution, and asks the engine for the declarations
  of each file. Each answer includes the error count from the same elaboration. Both answers
  must be for this audit. The tab, text generation, final newline and line endings must still
  agree with the request. The audit checks these items ({name}`Ideil.UI.Comparator.compare`):

  * Each challenge declaration is in the solution, under the same name and with the same type.
  * No solution declaration uses `sorry`.
  * No solution declaration uses an axiom other than `propext`, `Classical.choice` and
    `Quot.sound`.

: Images

  {name}`Ideil.UI.Image.probe?` reads the width, height and format from the first bytes of a PNG,
  GIF, BMP or JPEG file, without a decode. An unknown header opens nothing. The tab has a toolbar
  row, fit and fixed zoom steps from 25 % to 400 %, and an information row. The GUI draws the
  picture as a texture in the image rectangle. The terminal draws a box that names it.

: Markdown previews

  {name}`Ideil.UI.Markdown.parse` changes the source into blocks: headings, paragraphs, fenced and
  indented code, nested lists, quotes, rules, tables, images. {name}`Ideil.UI.Markdown.render` lays
  them out in the line model of the infoview. Thus wrapping, folding headings and link spans come
  at no cost. The preview follows its source 300 ms after an edit, and when the width changes. The
  Lean lexer highlights Lean code blocks. Formulas are rendered as in the editor
  ({ref "arch-ui-math"}[Math Preview]).

: The Welcome page

  Shown at start without a file, after Close Folder, and on request. It shows the actions, the
  recent projects and the recent files. Each recent row has a cell that forgets it.

: Web pages

  A {name}`Ideil.UI.WebTab` is a page as data. It holds these items:

  * an id that IDEiL never uses again
  * its URL and title
  * if it is docked in an editor group, or detached into its own window
  * a load sequence number, which the reducer increases to ask for a load
  * if it failed, and its history flags.

  The reducer keeps only this data. For each frame, it tells which rectangle each visible page
  covers ({name Ideil.Term.Screen.webs}`Screen.webs`). While an overlay is open, it gives no
  rectangle. Thus a native view never covers a menu. The GUI shell makes the native views follow
  ({ref "arch-gui-web"}[Web Tabs]). The terminal opens pages in the browser.

```lean (name := uiMarkdownEx)
open Ideil.UI in
#eval
  Markdown.renderPlain
    "# Title\n\nSome *text* with `code`.\n\n- one\n- two" 30
```

```leanOutput uiMarkdownEx
#["▾ Title", "", "Some text with code.", "", "  • one", "  • two"]
```

# The Workspace
%%%
tag := "arch-ui-workspace-root"
%%%

Open Folder, a project row of the Welcome page or Open Recent, and *Open as Workspace* of the tree
all end in one function, {name}`Ideil.UI.State.setWorkspace`. It does these steps:

* It sets the new root of the tree, and resets the quick-open scan.
* It marks clean text tabs outside the new root as read-only. They become writable again when a
  later root contains them. A modified tab stays writable until it is saved.
* It resets the git state, and records the project in the recent list.
* It saves the session of the old root, and asks for the session of the new root
  ({ref "arch-ui-state-files"}[Settings and Sessions]).

The folder or file comes from a native dialog when the shell has one. The reducer asks with
{name Ideil.UI.AppJob.pickPath}`AppJob.pickPath`. A shell without dialogs, the terminal, answers
`unsupported`. The reducer then opens a *path prompt*. This is a quick-pick input that lists the
entries of a directory and goes down into them. Thus the same command works in the two front ends.

# The Blueprint
%%%
tag := "arch-ui-workspace-blueprint"
%%%

The project services build and serve a Verso blueprint, and take the fingerprint of its sources
({ref "arch-sites"}[Blueprints and Sites]). The user interface decides when. The build and the
`vbp` server run in the engine bridge ({name Ideil.UI.Cmd.blueprint}`Cmd.blueprint`). The bridge
reports through {name}`Ideil.UI.BlueprintState`, a mirror of the build and the server. The site is
shown in a web tab that the in-process server serves
({name Ideil.UI.AppJob.serveSite}`AppJob.serveSite`).

*Blueprint: Open* shows the existing site immediately, and asks for a freshness check:

* `fresh` does nothing else.
* `stale` marks the status item, shows a banner on the page and starts a background rebuild.
* `missing` builds first, and opens when the build ends.

When a build ends, each blueprint tab whose page changed reloads and keeps its scroll position.
IDEiL does not touch unchanged pages. A save of a Lean or Lake file while the site is served
schedules a check two seconds later.

The delay starts again with each save. Saves during a build put one check in a queue for its end.
Thus builds never overlap. The rules are pure ({name}`Ideil.UI.BpAuto`, with time injected), and the
tests control them with ticks.

Links in the pages lead back into the editor:

* A `lean:decl/<name>` link asks the shell to find the file of the declaration.
* A `lean:source/<path>:<line>:<col>` link resolves a module-relative path. The rules of
  {ref "arch-sites-links"}[Between the Code and the Site] decide what IDEiL can open.
* The *Lean* button of the toolbar lists the declarations that the page documents.

*Reveal in Blueprint* goes in the other direction, from the declaration at the caret to the page of
its node.

# Testing
%%%
tag := "arch-ui-workspace-tests"
%%%

Each pure part has unit checks:

* the order, hiding and expansion of the tree across lists
* the git parsers on recorded output
* search coverage, tab identity, replacement counts and the sorry scanner
* the image header probe on real files
* the Markdown blocks and their layout
* the verdicts of the audit
* the debounce and queue of the blueprint.

The tests run the reducer side through `update` with hand-made answers, also with stale ids and
with answers for paths that are gone. The pty scenarios and the GUI scripts run the same features
against real files, git and shells.

# Modules
%%%
tag := "arch-ui-workspace-modules"
%%%

: {api}`Ideil.UI.Panel`, {api}`Ideil.UI.BuildPanel`

  The tabs of the panel and their lists. The data of the Build tab, and the height rule.

: {api}`Ideil.UI.FileTree`, {api}`Ideil.UI.RunTree`, {api}`Ideil.UI.RunTreeOps`

  The lazy tree. Its keys, mouse, and the candidates of quick open. New File, Rename, Delete.

: {api}`Ideil.UI.Git`, {api}`Ideil.UI.RunGit`

  The parse of status and hunks, and gutter marks. The requests and commands.

: {api}`Ideil.UI.Search`, {api}`Ideil.UI.RunSearch`, {api}`Ideil.UI.Sorries`,
  {api}`Ideil.UI.RunSorries`

  The merge of the project search, and the declaration finder. Find and Replace in Files. The sorry
  scanner. The tracker.

: {api}`Ideil.UI.Terminal`, {api}`Ideil.UI.RunTerminal`, {api}`Ideil.UI.PasteWarning`

  The state and drawing of the terminal panel. Its keys, output and resizing. The rule of the
  question before a paste of more than one line, as VS Code asks it, or of a control character.

: {api}`Ideil.UI.Diff`, {api}`Ideil.UI.RunDiff`

  Tab kinds, diff data and the check of the audit. The diff tabs and the audit.

: {api}`Ideil.UI.Image`, {api}`Ideil.UI.RunImage`

  The header probe and zoom. Image tabs.

: {api}`Ideil.UI.Markdown`, {api}`Ideil.UI.MarkdownState`, {api}`Ideil.UI.RunMarkdown`

  Markdown parse and layout. The state of a preview. The preview tabs.

: {api}`Ideil.UI.CadCamera`, {api}`Ideil.UI.CadPane`, {api}`Ideil.UI.RunCad`

  The orthographic camera of a CAD view, its standard views and its fit. The state of a CAD view:
  its versions, its solids, the preview and the refined picture. The view projects edges once
  per scene and basis and skips segments with a hidden endpoint. The CAD view tabs.
  The design is in {file}`docs/design/cad-view.md`.

: {api}`Ideil.UI.CadPart`, {api}`Ideil.UI.CadPick`, {api}`Ideil.UI.CadSelect`,
  {api}`Ideil.UI.CadLinks`, {api}`Ideil.UI.CadColor`, {api}`Ideil.UI.CadLoad`,
  {api}`Ideil.UI.CadFill`, {api}`Ideil.UI.CadWords`

  The faces and edges of a scene with their names. The part under the pointer. The selection. The
  source text that made each face. The colors of the parts. The order of coarse and settled scenes.
  The marked faces over a picture of the CPU. The names of the parts in words.

: {api}`Ideil.UI.CadLayer`, {api}`Ideil.UI.CadInput`, {api}`Ideil.UI.RunCadCamera`,
  {api}`Ideil.UI.RunCadSelect`, {api}`Ideil.UI.Ring`, {api}`Ideil.UI.RingSets`,
  {api}`Ideil.UI.RingIcons`, {api}`Ideil.UI.RunRing`

  The place of the pointer in a CAD view. The order of the layers that get it: a ring, a sketch, the
  camera, the selection. The layer that takes a press gets each event until the release. The camera,
  the selection and the rings as layers. The commands on each ring and their icons.

: {api}`Ideil.UI.CadSketch`, {api}`Ideil.UI.CadSketchKind`, {api}`Ideil.UI.RunSketch`,
  {api}`Ideil.UI.SketchEdit`, {api}`Ideil.UI.SketchShape`, {api}`Ideil.UI.SketchBar`,
  {api}`Ideil.UI.CadReady`, {api}`Ideil.UI.CadLoftKind`, {api}`Ideil.UI.RunLoft`

  The sketch that a CAD view shows, its kinds of parts, and its layer. The changes of the source
  text that a gesture makes. The place of a sketch on the screen, and its state in words. The row
  of tool buttons over a sketch. The list of the parts of the view that are complete: the palette
  does not show a command of the others. The kinds of a loft, and the change of its call in the
  source text when one is chosen.

: {api}`Ideil.UI.Welcome`, {api}`Ideil.UI.RunWorkspace`, {api}`Ideil.UI.RunHelp`

  The Welcome tab. Open Folder, Open File, Open Recent and the workspace switch. The commands of the
  Help menu.

: {api}`Ideil.UI.RunWeb`, {api}`Ideil.UI.RunWebTab`, {api}`Ideil.UI.RunWebJump`

  Open URL. Web tabs as data. Links into the editor, the tab of the blueprint, Reveal in Blueprint.

: {api}`Ideil.UI.BlueprintFresh`, {api}`Ideil.UI.RunBlueprint`, {api}`Ideil.UI.RunBlueprintFresh`

  The freshness rules. Build, serve and cancel. Freshness in the reducer.
