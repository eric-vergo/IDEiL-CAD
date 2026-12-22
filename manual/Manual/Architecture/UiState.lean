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

#doc (Manual) "State and Events" =>
%%%
tag := "arch-ui-state"
htmlSplit := .never
%%%

The world of the reducer is three types: the {name}`Ideil.UI.State` that it changes, the
{name}`Ideil.Term.Event`s that it gets, and the {name}`Ideil.UI.Cmd`s that it returns. This chapter
describes them. It also describes the documents that the state holds and the updates of the engine.
Last, it describes the two files that the editor keeps between runs: the settings and the session of
each project.

# The State Record
%%%
tag := "arch-ui-state-record"
%%%

{name}`Ideil.UI.State` is one flat record of about two hundred fields. The fields of each subsystem
are together, under a comment that names the subsystem and the module of its reducer. Examples are
these:

* the open documents and the active one
* the window size, the mode and the overlay
* the layout preferences, the focus and the labels of the engine
* the build panel, the find bar and the tabs of the panel
* the file tree and the navigation requests
* the theme, git, the split editor and the session
* the web tabs, and the formulas laid out for the math preview.

The flat record is deliberate. A reducer step is a function `State → State`, and a record update
touches only the fields that it names. Thus features do not have to agree on a nesting. Also, the
step of one feature cannot break the invariants of a different feature through a change to the
structure of a shared sub-record.

Three kinds of field have special rules:

* *Time.* The state never reads a clock. `nowMs` is the monotonic time of the shell, and each
  {name}`Ideil.Term.Event.tick` sets it. Debounces, double clicks, toasts and tooltips are
  calculated from it. A test moves time forward with a tick.
* *Measurements.* The GUI shell sets a few fields before a frame, and the reducer never sets them.
  These are the pixel geometry (`pxGeom`: the window and cell sizes in points), the advances of the
  UI font (`uiMetrics`) and the pointer (`hoverPt`). In the terminal, they keep their defaults
  (`pxGeom = none` means "no pixel chrome"). Thus one field sets all pixel rules to off.
* *Engine results.* The engine bridge owns the labels, diagnostics and goals of the engine. It
  writes them only through {name}`Ideil.UI.State.applyEngineUpdate` (below).

The record and its small types are {api}`Ideil.UI.State.Record`. The accessors and updates of each
subsystem are in the modules that import it, and {api}`Ideil.UI.State` imports them all.

: The modes ({name}`Ideil.UI.Mode`)

  `normal`, `help` (the key reference is shown), `confirmQuit` and `confirmClose`. A mode captures
  each key before any other part sees it.

: The overlay ({name}`Ideil.UI.Overlay`)

  At most one of a dialog (`prompt`), a quick pick or a context menu. Overlays take keys and the
  mouse before the panes do.

: The focus ({name}`Ideil.UI.Focus`)

  The editor, the side bar, the infoview or the panel. This is where a key goes that is not bound
  in all places. The key map knows the focus ({ref "arch-ui-keymap"}[The Key Map]).

: Drags ({name}`Ideil.UI.Drag`)

  A border, the panel header, a text selection, a tab, a scrollbar thumb. This is what a mouse
  motion with a button held continues.

# Documents and Editor Groups
%%%
tag := "arch-ui-state-docs"
%%%

Each tab is an {name}`Ideil.UI.EditorDoc`. It holds these items:

* the {name}`Ideil.Core.Buffer` and its {name}`Ideil.Core.Undo` history
* the {name}`Ideil.Core.Document` on disk
* the scroll position and the selection anchor
* all that IDEiL calculates for the tab. This is its diagnostics and goals, the state of the
  infoview, the syntax-highlight cache and the semantic tokens. It is also the declaration statuses,
  the git hunks, the symbols of the outline and the math spans.

A tab also has a kind ({name}`Ideil.UI.DocKind`). The kind is text, a side-by-side diff, the theme
editor, the Welcome page, an image, a Markdown preview or a web page. Each kind other than text is
read-only. Each special kind keeps one line in its buffer for each row that you can select. Thus the
movement keys, `Ln N` and scrolling work on it without code of their own.

The reducer is written against *the active document*. `State.docs` and
{name Ideil.UI.State.active}`State.active` are the tabs of the focused editor group. The accessors
{name}`Ideil.UI.State.cur`, {name}`Ideil.UI.State.buf` and {name}`Ideil.UI.State.doc` read
`docs[active]`, and each setter replaces it through {name}`Ideil.UI.State.modifyDoc`. No handler
indexes `docs` itself.

The split editor keeps the other group in {name Ideil.UI.State.other?}`State.other?` (an
{name}`Ideil.UI.EditorGroup`). When you focus the other group, the two groups swap
({name}`Ideil.UI.State.focusGroup`). Thus each handler that works on "the tabs" works on the
focused group, and does not know that a split exists.

# Events
%%%
tag := "arch-ui-state-events"
%%%

{name}`Ideil.Term.Event` is what the reducer gets:

```
  key k mods     a key and its modifiers (terminal or GUI)
  mouse m        a press, release, drag, motion or wheel at a cell
  resize c r     the screen is now c × r cells
  focus gained   the terminal's focus report
  closeRequest   the window's close button (treated like Ctrl-Q)
  tick now       the shell's clock, once per iteration, first
  app m          the answer of a job or a platform request
```

The first three are what a terminal can send. {api}`Ideil.Term.Input` or the input decoder of the
GUI decodes them, and {name}`Ideil.Term.Event.ofInput` puts a decoded event in the type. The last
case holds an {name}`Ideil.UI.AppMsg`, and there are about forty. Examples are these:

* a directory list, the workspace scan and the hits of a search
* the status and diffs of git
* the output of the terminal panel, and a file read
* the answer of a native dialog, a loaded session and a served site
* an event of a web view, and a choice in the menu bar (`command`)
* the font size to which the GUI changed.

Each answer names what it answers: the id of a search or of a terminal, or the path that it was
about. Thus the reducer can drop an answer that is no longer important. Examples are a search that
the user replaced, a directory that was collapsed, and a tab that was closed.

The type is defined in {api}`Ideil.UI.Event`, in the layer of the user interface, because of that
last case. The name keeps the `Ideil.Term` namespace, where the shells and the tests refer to it
({ref "arch-term-input"}[Input Decoding]).

# Commands and Jobs
%%%
tag := "arch-ui-state-cmds"
%%%

The reducer asks for an array of {name}`Ideil.UI.Cmd`s, which the shell runs in order. Examples are
these:

* save, save all, quit and redraw. The Save All of a quit dialog asks for save all and then
  `quitIfSaved`: the shell quits only when no tab with unsaved changes is left, and then checks the
  quit again with nothing named. A quit removes only the recovery copies of what it saved or what a
  quit dialog named (`Files.quitChecked`,
  {name Ideil.UI.QuitRule.removes}`QuitRule.removes`).
* a message to the engine that the text changed (`docChanged`) or that the tab switched
  (`docSwitched`)
* restart the engine, and build
* put text on the clipboard, and ask for the clipboard
* set the title, and open a file
* compare the open tabs with the disk
* open a URL
* a blueprint operation.

The command `io` holds one of about fifty {name}`Ideil.UI.AppJob`s. Examples are these:

* a directory list, a workspace scan, a search and a replace on disk
* a git call
* a spawn of the shell of the terminal, or input to it
* a file read, and a native dialog
* a load or save of a session
* a create, rename or delete of a path
* a site to serve
* the search for the source of a declaration
* a script to run in a web page.

A job answers with exactly one {name}`Ideil.UI.AppMsg`, which its docstring names. A search of the
project also gives its hits in batches while it runs ({name}`Ideil.UI.AppMsg.searchBatch`, through
{name}`Ideil.UI.streamed`). {name}`Ideil.UI.drainJobs` delivers these before the answer of the job
itself. Thus the Search tab fills while the search continues.

Most jobs run in a task, and their answers get to the reducer on a later iteration. A few jobs are
*synchronous*: the shell finishes them before it runs the next command. Some are small writes that
must be on disk before a quit: the settings, the session and the history of the scratchpad. Others
are jobs that block on the user in all cases (a native dialog).

Commands as data make the editor testable from end to end. Here, the reducer asks for a search of
the project, and the example gives its answer back by hand, as the shell does:

```lean (name := uiStateJobEx)
open Ideil.Core Ideil.Term Ideil.UI in
#eval do
  let s := { (State.ofDoc { buf := .ofString "a" }) with
    tree := { root := "/p" } }
  let (s, _) := Command.findInFiles.run s
  let type (s : State) c := (s.update (.key (.char c))).1
  let s := "sorry".toList.foldl type s
  let (s, cmds) := s.update (.key .enter)
  for c in cmds do
    if let Cmd.io (.searchFiles id root q) := c then
      IO.println s!"search {id} in {root} for {q.text}"
  let hit : SearchHit :=
    { path := "/p/A.lean", pos := ⟨3, 2⟩, len := 5,
      text := "  sorry" }
  let batch :=
    AppMsg.searchBatch 1 #[hit] "/p/A.lean" 1 4
  let (s, _) := s.update (.app batch)
  IO.println s!"{s.search.hits.size} hit while \
    running: {s.search.running.isSome}"
  let done := AppMsg.searchDone 1 #[] { count := 1 }
  let (s, _) := s.update (.app done)
  IO.println s!"{s.search.hits.size} hit, Search tab: \
    {s.panel.tab == PanelTab.search}"
```

```leanOutput uiStateJobEx
search 1 in /p for sorry
1 hit while running: true
1 hit, Search tab: true
```

# Engine Updates
%%%
tag := "arch-ui-state-engine"
%%%

The results of the engine do not arrive as events. One time each tick, the engine bridge returns an
array of {name}`Ideil.UI.EngineUpdate`s. These are partial updates, and each field is optional:

* the engine, kernel and check labels, and a message
* the data of the build panel, and the blueprint mirror
* for the document that the bridge follows: its diagnostics, goals, semantic tokens and
  declaration statuses
* the answers of navigation requests.

The shell merges each update with {name}`Ideil.UI.State.applyEngineUpdate`.

The document fields have a *tag with the path* for which they were calculated. IDEiL applies them
only when that is still the path of the active tab. If not, it drops them. Other threads calculate
answers, and an answer can arrive after a tab switch. A late answer for the tab that the user left
must not go to the tab that the user looks at.

Navigation answers (a definition, a hover, completions) can have to give commands, for example to
open a file. A `State → State` merge cannot do that. Thus IDEiL puts them in a queue as
{name}`Ideil.UI.NavAnswer`s in {name Ideil.UI.State.navInbox}`State.navInbox`. The next tick
handles them. It goes through the reducer, and can give commands.

```lean (name := uiStateEngineEx)
open Ideil.Core Ideil.Term Ideil.UI in
#eval
  let a : EditorDoc :=
    { buf := .ofString "theorem t : 1 = 1 := rfl",
      doc := { path := "A.lean" } }
  let b : EditorDoc :=
    { buf := .ofString "x", doc := { path := "B.lean" } }
  let st : State := { docs := #[a, b] }
  let d : Diag := { start := ⟨0, 0⟩, stop := ⟨0, 7⟩,
                    severity := .error, message := "boom" }
  let late := st.applyEngineUpdate
    { path := some "B.lean", diagnostics := some #[d] }
  let ok := st.applyEngineUpdate
    { path := some "A.lean", diagnostics := some #[d] }
  let (s2, cmds) := Command.nextTab.run st
  (late.cur.diagnostics.size, ok.cur.diagnostics.size,
   s2.title, cmds.map reprStr)
```

```leanOutput uiStateEngineEx
(0, 1, "IDEiL - B.lean", #["Ideil.UI.Cmd.docSwitched"])
```

The update for `B.lean` arrived while `A.lean` was active, and IDEiL dropped it. A tab switch asks
the shell for `docSwitched`, which tells the bridge to follow the new tab.

# Settings and Sessions
%%%
tag := "arch-ui-state-files"
%%%

Two files are formats of the user interface itself. The project services read and write them
({ref "arch-project-config"}[Settings Files]), and this layer parses them, so that the reducer can
hold them:

: The settings, {name}`Ideil.UI.UIConfig`

  `~/.config/ideil-cad/config`: the pane widths and the panel height, which panes are shown, the
  geometry of the split and the web window, and a few switches. There is one `key = value` on each
  line. IDEiL skips unknown keys and bad values, and clamps the values
  ({name}`Ideil.UI.UIConfig.clamp`). Thus an old or hand-edited file never stops the start of the
  editor, and never causes an absurd window layout. The GUI also writes the pane sizes in points.
  Thus a zoom keeps the panes at the same size on the screen.

: The session, {name}`Ideil.UI.Session`

  One file for each project root. It holds the open tabs with their cursors, scroll and group, the
  active tab, the layout and the window size. {name}`Ideil.UI.Session.ofState` calculates what to
  save: text tabs with a path in the root, and never diff, theme, image, preview and web tabs.
  {name}`Ideil.UI.State.applySession` restores it as one
  {name Ideil.UI.Cmd.openFile}`Cmd.openFile` for each tab, with the active tab last.

  A file of a different version, or without a root, reads as nothing. Thus the editor opens empty,
  and not with the tabs of a different project. `applySessionPrefs` notes the cell size from which
  it calculated the cells of the panes, also before the size of the window is known. Thus the first
  frame does not lay them out again.

IDEiL does not write the two files on each change. After each event, the reducer compares the
current value with the saved one ({name}`Ideil.UI.State.configKick`,
{name}`Ideil.UI.State.sessionKick`). One rule, {name}`Ideil.UI.Debounce.decide`, tells when to
write:

* IDEiL remembers a value that is different, with the time when it first saw it in that shape.
* It saves the value after it stayed the same for two seconds.
* It saves the value immediately when the same events hold a quit. In that case, the save comes
  before the quit.

Thus a drag of a border writes the settings one time, two seconds after the drag ends.

```lean (name := uiStateSessionEx)
open Ideil.Core Ideil.Term Ideil.UI in
#eval do
  let d : EditorDoc := { buf := .ofString "a\nb",
                         doc := { path := "/p/A.lean" } }
  let s : State := { docs := #[d], tree := { root := "/p" },
                     sessionOn := true }
  let some sess := Session.ofState s | return
  for (l : String) in Session.toLines sess do
    if l.startsWith "tab" then
      IO.println (l.replace "\t" " → ")
  let at_ (s : State) t := { s with nowMs := t }.sessionKick
  let (s, c1) := at_ s 1000
  let (s, c2) := at_ s 2500
  let (_, c3) := at_ s 3000
  IO.println s!"at 1.0 s: {c1.size}, 2.5 s: {c2.size}, \
    3.0 s: {c3.size} commands"
```

```leanOutput uiStateSessionEx
tab = /p/A.lean → 0 → 0 → 0
at 1.0 s: 0, 2.5 s: 0, 3.0 s: 1 commands
```

The command at three seconds is the save of the session, a synchronous job.

# Testing
%%%
tag := "arch-ui-state-tests"
%%%

The state is plain data. Thus the unit suite builds states directly, as the examples do. It checks
these items:

* the accessors and the group swap
* the merge of engine updates: late answers dropped, navigation answers in the queue
* the settings and session formats: round trips, unknown keys, clamps, and a session of a
  different version read as nothing
* the debounce rule with injected times.

# Modules
%%%
tag := "arch-ui-state-modules"
%%%

: {api}`Ideil.UI.State`, {api}`Ideil.UI.State.Record`

  The record and its small types. The umbrella that imports each part.

: {api}`Ideil.UI.State.Doc`, {api}`Ideil.UI.State.Access`, {api}`Ideil.UI.State.Groups`

  `EngineUpdate`, `EditorDoc`, `EditorGroup`. The accessors and setters of the active document,
  and the message line. The editor groups, tab names and the window title.

: {api}`Ideil.UI.State.Cmd`, {api}`Ideil.UI.State.Nav`, {api}`Ideil.UI.State.Engine`

  `Cmd`, `AppJob` and the blueprint operations. The navigation requests and answers. The merge of
  engine updates, and stale diagnostics kept aligned while the engine catches up.

: {api}`Ideil.UI.State.Problems`, {api}`Ideil.UI.State.Blueprint`

  The rows of the Problems tab. The blueprint mirror that the bridge updates.

: {api}`Ideil.UI.Event`, {api}`Ideil.UI.AppMsg`, {api}`Ideil.UI.PickKind`, {api}`Ideil.UI.SearchHit`

  The event type of the reducer. The answers of jobs. What a path pick asks for. A search hit and a
  `sorry` found on disk. These are small modules, so that the message type can hold them without a
  cycle.

: {api}`Ideil.UI.Config`, {api}`Ideil.UI.Session`, {api}`Ideil.UI.SessionText`,
  {api}`Ideil.UI.Debounce`

  The settings. The reducer side of the session and its file format. The rule for debounced saves.

: {api}`Ideil.UI.BackupText`, {api}`Ideil.UI.RunBackup`

  The text of a recovery copy (the header, the checks of `decode`), and the reducer side of hot
  exit. This is the restore of the unsaved buffers at the start
  ({name Ideil.UI.State.applyBackups}`State.applyBackups`), and the close request that never waits
  on a dialog.
