/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import Manual.Meta
import Ideil.UI.App

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open IdeilManual

#doc (Manual) "The Reducer and Commands" =>
%%%
tag := "arch-ui-reducer"
htmlSplit := .never
%%%

{name}`Ideil.UI.State.update` is a long chain of small decisions. Each decision selects the part of
the editor that gets this key, this press or this answer. This chapter follows an event through
the chain. It then describes the vocabulary to which the chain dispatches: the closed list of
commands, their handlers and the key map. Last, it describes the shared widgets that select a
command: the menus, the context menus and the quick pick.

# One Event, Start to Finish
%%%
tag := "arch-ui-reducer-update"
%%%

`update` is {name}`Ideil.UI.State.updateCore`, which routes the event, followed by a fixed list of
*update hooks*. A hook is a function of the new state, and of the event and the commands up to
that point. The hooks keep derived state in step after *any* event, so that no handler must
remember them.

```
  updateCore e                      route the event (below)
  treeKick, gitKick                 list the tree; ask git
  comparatorKick, sorriesKick            the audit; sorries on save
  codeActionsKick, RunChrome.kick   fixes, symbols (debounced)
  refreshPreviews, termSync         previews; the pty's size
  pruneWebTabs, siteKick, bpKick    web tabs; the blueprint
  configKick, sessionKick           debounced saves
  the title changed?                then Cmd.setTitle
```

A hook that must use the shell asks with a command. On most events, most hooks return nothing. The
order is important only at the end. The two saves come *before* the commands of the event, so that
a quit writes the settings and the session first.

`updateCore` routes by the kind of the event:

: Keys

  {name}`Ideil.UI.State.keyEvent`. An open dialog takes each key. If no dialog is open, the mode
  decides: the key reference and the two confirmations capture keys. In `normal` mode, the message
  line is cleared and {name}`Ideil.UI.State.dispatchKey` runs.

  After the key, the hooks of a key event run. The completion and hover pop-ups follow the edit,
  the focus is normalized (a hidden pane cannot keep it), and the find matches follow the text.

  Each key, menu command and dialog answer ends with {name}`Ideil.UI.State.revealAfterKey` (with
  {name}`Ideil.UI.State.revealWanted`). The editor scrolls to its caret only in these cases:

  * The caret, the text ({name Ideil.UI.Cmd.docChanged}`Cmd.docChanged`), the tab or the group
    changed.
  * A jump asked for it.

  If not, the editor only clamps its scroll (`clampScroll`). Thus a toggle of a pane, Esc or a copy
  leaves the scroll where it was, as a change of a pane size does.

: Mouse events

  A chain of handlers. Each handler returns `none` for an event that it does not take. The order
  is this:

  1. the dialog, the key reference and the pop-ups
  2. an open context menu
  3. the inline name field of the file tree
  4. an open quick pick. A press outside it closes it and continues, so that a click in the text
     puts the caret there.
  5. the scrollbars, gutter marks and tab strip, and the split editor
  6. a right press, which opens the context menu of the region under it
  7. the command bar, the items of the chrome and the pane borders
  8. the toolbars of the special tabs, and the Welcome page
  9. Ctrl-click and the resting pointer
  10. the terminal panel, the scratchpad, the lists of the panel, the file tree and the infoview
  11. last, {name}`Ideil.UI.State.mouseEvent`: the presses, drags and wheel of the editor text
      itself.

  A wheel turn during a drag selection extends the selection to the text under the pointer
  ({name Ideil.UI.State.dragAfterWheel}`State.dragAfterWheel`, from the drag kept in
  {name Ideil.UI.State.dragMouse?}`State.dragMouse?`).

: `resize`, `tick`, `closeRequest`, `focus`

  * A resize closes an open menu and lays out the state for the new size.
  * A tick records the clock, and handles the engine answers in the queue and the resting pointer.
    It also starts a blueprint open that waited for its build.
  * The close button is Ctrl-Q.
  * The update hooks use a focus report: git and the disk check look again when the window comes
    back.

: Answers (`app`)

  The frequent answers have one line each. The others go down a chain of handlers, one for each
  feature (search, diff, git, the terminal, the scratchpad, the workspace). Each handler ignores
  what is not its own. A choice in the menu bar arrives as
  {name Ideil.UI.AppMsg.command}`AppMsg.command`, and {name}`Ideil.UI.State.menuCommand` runs it.
  This function first closes any open modal state, as a click on a menu does.

# Key Dispatch
%%%
tag := "arch-ui-reducer-keys"
%%%

In `normal` mode, a key goes through these stages, in this order:

```
  dispatchKey: an open overlay (quick pick, dialog, context
               menu, popup) · the focused terminal panel · the
               focused scratchpad · the completion and hover
               pop-ups · the focused find bar
  commandKey:  a pending Ctrl-K chord · the special tabs
               (theme editor, image, Markdown preview, Welcome)
               · the macOS text keys · KeyMap.lookup → run
               · Shift-selection and Alt-1..9 · the pane's own
               keys: text editing, or the focused pane's list
```

Each stage either takes the key and returns, or gives it to the next stage. Thus the order *is* the
priority:

* The terminal panel sees a key before the key map, so that Ctrl-C gets to the shell. The panel has
  a pass-through set that it never takes: Cmd chords, F6, Ctrl-Q, the panel toggle.
* Esc closes the innermost thing first, because the pop-ups come before the find bar, which comes
  before the editor.

A key that the map does not bind goes to the pane. In the editor,
{name}`Ideil.UI.State.normalKey` inserts a character or moves the caret. In the file tree, the
arrows move the selection. IDEiL replays an Alt-character that is not bound as Esc followed by the
character. This is what a terminal sends for it, so the two shells agree.

{name}`Ideil.UI.State.macTextKey` is the one stage that only the macOS app has. It holds the macOS
text keys of VS Code that are not commands. Examples are Cmd-Left to the start of the line,
Cmd-Backspace to delete to it, and Option-Shift-arrows to select by word.

# Commands and Their Handlers
%%%
tag := "arch-ui-reducer-commands"
%%%

{name}`Ideil.UI.Command` is the closed list of all that the editor can do on request. It has about
170 commands without arguments, and a few that hold one (`setLanguage`, `focusGroup`). Each key
binding, menu entry, palette row and context-menu item names a command, never a function. Thus one
table can list them all:

* {name}`Ideil.UI.Command.title` is the title in the palette.
* {name}`Ideil.UI.Command.all` is the list that the palette and the feature registry read.
* Some predicates (`guiOnly`, `hidden`, `noMru`) tell where IDEiL offers a command.

The type has no dependencies, so the state can mention commands. For example, the accept action of
a quick pick is a command.

{name}`Ideil.UI.Command.run` does a command. It asks each handler of
{name}`Ideil.UI.Command.handlers` in turn. A handler is a {name}`Ideil.UI.CommandHandler`
(`Command → State → Option (State × Array Cmd)`). It matches the constructors of its own family and
returns `none` for the others. The first `some` wins. A command that no handler implements says
"Not available yet".

The families are the `Run` modules, one for each feature. Examples are `RunPanel` for the find bar
and the panel, `RunNav` for navigation, and `RunSplit` for the split editor. There are about thirty
more.

{name}`Ideil.UI.RunCore.handle`, the basic commands, is last. The order is the precedence. A family
that overrides a basic behavior comes before `RunCore`. For example, the next and previous
diagnostic of `RunPanel` replace the "next build error" of the core. The zoom of the image tab
replaces the font zoom while an image tab is active.

This design keeps a feature in one place. To add a command, change these items:

* the command list: a constructor, its title, its place in `all`
* the handler of its family
* the key map or menu that offers it.

No central `match` over all commands exists. {name Ideil.UI.Command.run}`Command.run` adds two
follow-ups that all commands share:

* Commands that depend on the disk (Refresh, a diff, an audit) first ask the shell to compare the
  open tabs with their files.
* An undo or redo while the Search tab shows hits searches again. Thus the list never shows lines
  that are gone.

The building blocks that the handlers share are in {api}`Ideil.UI.Reduce`, below each handler.
These are edits, movements, tabs, focus and scrolling, the text keys and mouse selection.
{api}`Ideil.UI.RunEdit` wraps the editing operations of {ref "arch-edit"}[Editing Operations] as
commands.

# The Key Map
%%%
tag := "arch-ui-keymap"
%%%

The key map is data. {name}`Ideil.UI.KeyMap.table` holds the single keys, and
{name}`Ideil.UI.KeyMap.chords` holds the second keys after the `Ctrl-K` prefix. Each is a
{name}`Ideil.UI.Binding`, which holds these items:

* a key and its modifiers
* the command
* the label shown for it
* a scope: any pane, the editor, or the side bar
* three flags that tell which shells have it. `gui` means that only the GUI can make the key.
  `mac` means only the macOS app, or each shell other than the macOS app. `control` means the
  physical Control key in the macOS app, which otherwise reads Ctrl bindings as Cmd.

{name}`Ideil.UI.KeyMap.lookup` knows the focus. Editing commands bind only in the editor, and F2
renames a symbol in the editor and a file in the side bar.

It also knows the shell. The terminal sends a bare control byte for Ctrl-letter, but the GUI also
sets the Ctrl modifier. Thus, for control characters, the lookup compares only Shift and Alt. The
macOS app follows the macOS keys of VS Code where they are different from the keys of the terminal.
Thus the same physical key can mean two commands:

```lean (name := uiKeymapEx)
open Ideil.Core Ideil.Term Ideil.UI in
#eval
  let optLeft : Event := .key .left { alt := true }
  (KeyMap.lookup .editor optLeft (mac := false),
   KeyMap.lookup .editor optLeft (mac := true),
   KeyMap.tuiKeysFor .back, KeyMap.guiKeysFor .back,
   KeyMap.lookup .sidebar (.key (.fn 2)),
   KeyMap.lookup .editor (.key (.fn 2)))
```

```leanOutput uiKeymapEx
(some (Ideil.UI.Command.back),
 some (Ideil.UI.Command.wordLeft),
 #["Alt-Left", "Ctrl-O"],
 #["Ctrl--"],
 some (Ideil.UI.Command.treeRename),
 some (Ideil.UI.Command.rename))
```

The labels come from the same table that dispatches ({name}`Ideil.UI.KeyMap.keysFor` and its two
variants). All that shows a key also comes from it. This includes the key hints of the palette, the
key equivalents of the macOS menus and the key reference ({menu}[Help ▸ Key Reference]). It also
includes the generated {ref "key-reference"}[Key Reference] of the User Guide. Thus the
documentation of a binding cannot be different from how it works.

# Menus, Context Menus and the Quick Pick
%%%
tag := "arch-ui-reducer-menus"
%%%

: The menu tree

  {name}`Ideil.UI.MenuTree.menus` is one table of the command menus: File, Edit, View, Go, Lean,
  Git, Blueprint, Terminal, Help. Each is a list of titled commands and separators
  ({name}`Ideil.UI.MenuDef`). IDEiL builds the macOS menu bar from it, with the native application
  and Window menus around it ({ref "arch-gui-native-menus"}[Native Menus]).

  It also builds the `≡` menu of the terminal on the command bar from it. This menu shows the tree
  as a two-level context menu. The macOS bar leaves out entries marked `tuiOnly` (Quit, Redraw
  Screen). The menu of the terminal leaves out commands for the GUI only.

: Context menus

  A right press (or Shift-F10) opens the menu of the region under the cell
  ({name}`Ideil.UI.State.openContextMenu`). The regions are the text, the gutter, a row of the file
  tree, a tab, a row of the panel, and the infoview. On the text, the menu has the navigation
  commands when an identifier is under the pointer. The menu is data ({name}`Ideil.UI.ContextMenu`)
  held as the overlay. Its items name commands or small actions. A menu taller than its box
  scrolls, with indicator rows at its ends.

: The quick pick

  One widget ({name}`Ideil.UI.QuickPickState`) serves these inputs:

  * the command palette
  * quick open, with the prefixes `>` for commands, `@` for symbols and `:` for lines
  * the outline, and go to line
  * the path prompt of Open Folder
  * each one-line input prompt: rename, Find in Files, the commit message.

  Its mode ({name}`Ideil.UI.QuickPick.Mode`) tells what the rows are and what Enter does. An input
  prompt holds the command that its Enter runs. Thus a multi-step command runs again with the
  typed text and goes to the next step. For example, Replace in Files asks for the query, then the
  replacement, then a confirmation.

  The palette lists the recently used commands first
  ({name Ideil.UI.State.commandMru}`State.commandMru`, saved between runs). Only the palette and
  the menu bar record them, because a key is a shortcut, not a choice.

The palette, quick open and the outline share one matcher, {name}`Ideil.UI.Fuzzy.score`:

* Each query character must occur in order, and case is ignored.
* A character scores more when it continues a run or starts a word. A word starts after a
  non-alphanumeric character, or at a change from lower to upper case.
* The matcher tries each start position of the first character.

{name}`Ideil.UI.Fuzzy.rank` sorts by score, with the shorter candidate first when the scores are
equal:

```lean (name := uiFuzzyEx)
open Ideil.UI in
#eval
  Fuzzy.rank "tl"
    #["Toggle Line Comment", "Go to Line…", "Theme: Light+"]
```

```leanOutput uiFuzzyEx
#[(1, 8), (2, 8), (0, 5)]
```

"Go to Line…" and "Theme: Light+" match the two letters at word starts. In "Toggle Line Comment",
the `t` also starts a word. But the greedy match takes the first `l` after it, in "Toggle", which
gets no bonus. Thus this candidate comes last.

# Dialogs
%%%
tag := "arch-ui-reducer-dialogs"
%%%

A confirmation is a {name}`Ideil.UI.Dialog` held as the overlay. Examples are a quit with unsaved
tabs, a close of a modified tab, and an overwrite of a file changed on disk. Others are Replace in
Files and the delete of a file. The dialog has a title, body lines, and a row of buttons. Each
button has an action and the keys that press it.

The dialog is modal: it takes each key and each mouse event while it is shown
({api}`Ideil.UI.RunDialog`):

* Left, Right and Tab move the selection.
* Enter presses the selected button.
* Esc presses the cancel button.
* Ctrl-S saves all in a quit question.

A key or a click that asks again does not answer a question about unsaved work. Examples are Ctrl-W,
Ctrl-Q and the `×` of the tab. Thus a double press or a key that repeats loses nothing.

The message line repeats the prompt, and the terminal tests read it.

# Testing
%%%
tag := "arch-ui-reducer-tests"
%%%

The tests give events to `update` and check the state and the commands. The unit suite
(`ideil-test`) and the GUI stub suite (`ideil-gui-test`) do this. The pty scenarios test the reducer
from end to end ({ref "arch-testing-scenarios"}[Scenarios]). The key map has round-trip tests. Each
binding that a shell shows must get to its command in that shell, typed as that shell sends it. The
feature registry checks that each command, key and menu entry has a test and a section of the User
Guide ({ref "arch-testing-features"}[The Feature Registry]).

# Modules
%%%
tag := "arch-ui-reducer-modules"
%%%

: {api}`Ideil.UI.Update`, {api}`Ideil.UI.Reduce`

  The reducer: `update`, the key dispatch and the mouse chain. Its building blocks.

: {api}`Ideil.UI.Commands`, {api}`Ideil.UI.Run`, {api}`Ideil.UI.RunCore`, {api}`Ideil.UI.RunEdit`

  The command list and titles. {name Ideil.UI.Command.run}`Command.run` and the handler list. The
  basic commands. The editing operations as commands.

: {api}`Ideil.UI.KeyMap`

  The bindings, the lookup, the labels.

: {api}`Ideil.UI.MenuTree`, {api}`Ideil.UI.ContextMenu`, {api}`Ideil.UI.RunMenu`

  The menu tree. The context menus as data. How IDEiL opens and runs them.

: {api}`Ideil.UI.QuickPick`, {api}`Ideil.UI.RunPick`, {api}`Ideil.UI.Fuzzy`, {api}`Ideil.UI.RunMru`

  The state, filter and drawing of the quick pick. Its mouse. The matcher. Recently used commands.

: {api}`Ideil.UI.Dialog`, {api}`Ideil.UI.RunDialog`

  The geometry and drawing of the dialog. Its keys and mouse, and the mouse of the key reference.

: {api}`Ideil.UI.RunMouse`, {api}`Ideil.UI.RunBounds`

  The mouse on scrollbars, gutter marks, the tab strip, breadcrumbs, the panel header and the
  outline. Pane borders, the command bar, and the debounced save of the settings.
