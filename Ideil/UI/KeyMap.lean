/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.Commands
import Ideil.UI.Layout.Cells
import Ideil.Term.Input
import Ideil.UI.Event

/-!
# Key map

The key map as data: `KeyMap.table` (single keys) and `KeyMap.chords` (the second key after the
`Ctrl-K` prefix). `lookup` knows the focus. Edit commands bind only in the editor. `F2` is Rename
Symbol in the editor, and renames the selected file in the sidebar. All other keys work from each
pane. The GUI sends the same `Event`s with its modifiers set (Ctrl-Shift-P is
`.key (.ctrl 'p') {ctrl, shift}`). Thus the GUI extras are in the same table, marked `gui` (shown
with "(GUI)" in `keysFor`).

The match rule: for `.ctrl c` keys, only Shift and Alt are compared. The terminal sends a bare
control byte, and the GUI also sets `mods.ctrl`. All other keys compare all three modifiers.
`KeyMap.keysFor` gives the display strings for the palette and the key reference. Thus the
documentation comes from the same table that dispatches.

## References

* `docs/design/keys-and-menus.md`: the macOS keys (`Binding.mac`, `Binding.control`).
* `docs/design/keys-and-menus.md`: the keys of the macOS app, aligned with the defaults of VS Code
  for Mac (the full before and after table and each difference).
-/

namespace Ideil.UI

open Ideil.Term

/-- Where a binding applies. -/
inductive Scope
  /-- Each pane. -/
  | any
  /-- Only while the editor has the focus. -/
  | editor
  /-- Only while the sidebar has the focus. -/
  | sidebar
  /-- Only while the keyboard is with the header of a row of the CAD layout, or with a selected face
  of its picture (`KeyMap.lookupRow`). -/
  | row
deriving Repr, BEq, Inhabited

/-- One key binding: a key with its modifiers, the command that it runs, and where. -/
structure Binding where
  /-- The key. -/
  key : Key
  /-- Its modifiers (all three are compared, except for the `ctrl` of a control character). -/
  mods : Mods := {}
  /-- The command it runs. -/
  cmd : Command
  /-- The display name (`Ctrl-S`, `F8`, `Alt-Up`). -/
  label : String
  /-- Where it applies. -/
  scope : Scope := .any
  /-- True if only the GUI can make the key (the terminal has no distinct byte sequence). -/
  gui : Bool := false
  /-- `some true` means only in the macOS GUI. `some false` means everywhere except the macOS GUI
  (the terminal and the GUI of a different platform keep it). It applies where the macOS keys of VS
  Code are different. It also applies where the macOS text keys (`Update.macTextKey`) or the
  composed characters of Option take the key there. -/
  mac : Option Bool := none
  /-- True if the binding uses the Control key itself in the macOS GUI (the `Ctrl--` Go Back of VS
  Code). Its label keeps `Ctrl-` there (not `Cmd-`), and it matches only without Cmd. -/
  control : Bool := false
deriving Repr, Inhabited

namespace KeyMap

private def sh : Mods := { shift := true }
private def al : Mods := { alt := true }
private def ct : Mods := { ctrl := true }
private def cs : Mods := { ctrl := true, shift := true }
private def ca : Mods := { ctrl := true, alt := true }
private def sa : Mods := { shift := true, alt := true }

/-- The `Ctrl-K` chord prefix key. -/
def chordPrefix : Key := .ctrl 'k'

/-- The single-key bindings. -/
def table : Array Binding := #[
  { key := .ctrl 's', cmd := .save, label := "Ctrl-S" },
  { key := .ctrl 'q', cmd := .quit, label := "Ctrl-Q" },
  { key := .ctrl 'z', cmd := .undo, label := "Ctrl-Z" },
  { key := .ctrl 'y', cmd := .redo, label := "Ctrl-Y" },
  { key := .ctrl 'z', mods := sh, cmd := .redo, label := "Ctrl-Shift-Z", gui := true },
  { key := .ctrl 'x', cmd := .cut, label := "Ctrl-X" },
  { key := .ctrl 'c', cmd := .copy, label := "Ctrl-C" },
  { key := .ctrl 'v', cmd := .paste, label := "Ctrl-V" },
  { key := .ctrl 'a', cmd := .selectAll, label := "Ctrl-A" },
  { key := .ctrl 'f', cmd := .find, label := "Ctrl-F" },
  -- Cmd-H hides the app on macOS, so the GUI's replace key is Ctrl-Alt-F
  -- (shown Cmd-Alt-F on macOS, VS Code's key); Ctrl-H in the other GUIs (VS Code for Mac's
  -- Control-H deletes left)
  { key := .ctrl 'f', mods := ca, cmd := .findReplace, label := "Ctrl-Alt-F", gui := true },
  { key := .ctrl 'h', cmd := .findReplace, label := "Ctrl-H", gui := true, mac := some false },
  { key := .fn 3, cmd := .findNext, label := "F3" },
  { key := .fn 3, mods := sh, cmd := .findPrev, label := "Shift-F3" },
  -- Alt-Enter is Quick Fix; with the replace row open it still replaces all
  -- (`CodeActions.handle`; the focused find bar handles Alt-Enter itself)
  { key := .enter, mods := al, cmd := .quickFix, label := "Alt-Enter" },
  { key := .enter, mods := ca, cmd := .replaceAll, label := "Ctrl-Alt-Enter", gui := true },
  -- VS Code for Mac: Control-G goes to a line, Cmd-G / Cmd-Shift-G find the next / previous
  -- match (the Control row first: a `.ctrl` row without `control` matches Control-G too)
  { key := .ctrl 'g', cmd := .gotoLine, label := "Ctrl-G", gui := true, mac := some true,
    control := true },
  { key := .ctrl 'g', cmd := .findNext, label := "Ctrl-G", gui := true, mac := some true },
  { key := .ctrl 'g', mods := sh, cmd := .findPrev, label := "Ctrl-Shift-G", gui := true,
    mac := some true },
  { key := .ctrl 'g', cmd := .gotoLine, label := "Ctrl-G", mac := some false },
  { key := .fn 1, cmd := .palette, label := "F1" },
  { key := .ctrl 'p', mods := sh, cmd := .palette, label := "Ctrl-Shift-P", gui := true },
  { key := .ctrl 'p', cmd := .quickOpen, label := "Ctrl-P" },
  -- VS Code for Mac's Cmd-T is Go to Symbol in Workspace; the terminal keeps Ctrl-T for Go to
  -- Symbol in File (it has no distinct Ctrl-Shift-O)
  { key := .ctrl 't', cmd := .workspaceSymbols, label := "Ctrl-T", gui := true, mac := some true },
  { key := .ctrl 't', cmd := .outline, label := "Ctrl-T", mac := some false },
  { key := .ctrl 'o', mods := sh, cmd := .outline, label := "Ctrl-Shift-O", gui := true },
  { key := .ctrl '/', cmd := .toggleComment, label := "Ctrl-/", scope := .editor },
  { key := .char '[', mods := ca, cmd := .fold, label := "Ctrl-Alt-[", scope := .editor,
    gui := true, mac := some true },
  { key := .ctrl ']', mods := ca, cmd := .unfold, label := "Ctrl-Alt-]", scope := .editor,
    gui := true, mac := some true },
  { key := .char '[', mods := cs, cmd := .fold, label := "Ctrl-Shift-[", scope := .editor,
    gui := true, mac := some false },
  { key := .ctrl ']', mods := cs, cmd := .unfold, label := "Ctrl-Shift-]", scope := .editor,
    gui := true, mac := some false },
  -- VS Code for Mac: Cmd-D adds the next match to the selection (IDEiL has no multiple
  -- cursors: no key there); Option-Shift-Down / Up copy the lines down / up
  { key := .ctrl 'd', cmd := .duplicateLine, label := "Ctrl-D", scope := .editor, mac :=
    some false },
  { key := .down, mods := sa, cmd := .duplicateLine, label := "Alt-Shift-Down", scope := .editor,
    gui := true, mac := some true },
  { key := .up, mods := sa, cmd := .copyLineUp, label := "Alt-Shift-Up", scope := .editor,
    gui := true, mac := some true },
  { key := .up, mods := al, cmd := .moveLineUp, label := "Alt-Up", scope := .editor },
  { key := .down, mods := al, cmd := .moveLineDown, label := "Alt-Down", scope := .editor },
  -- in the macOS GUI Cmd-Shift-Up / Down select to the file's top / bottom (`macTextKey`)
  { key := .up, mods := cs, cmd := .moveLineUp, label := "Ctrl-Shift-Up", scope := .editor, mac :=
    some false },
  { key := .down, mods := cs, cmd := .moveLineDown, label := "Ctrl-Shift-Down", scope := .editor,
    mac := some false },
  -- VS Code on macOS moves by word with Option-Left / Right (Cmd-Left / Right: line start / end)
  { key := .left, mods := al, cmd := .wordLeft, label := "Alt-Left", scope := .editor, gui := true,
    mac := some true },
  { key := .right, mods := al, cmd := .wordRight, label := "Alt-Right", scope := .editor, gui :=
    true, mac := some true },
  { key := .left, mods := ct, cmd := .wordLeft, label := "Ctrl-Left", scope := .editor, mac :=
    some false },
  { key := .right, mods := ct, cmd := .wordRight, label := "Ctrl-Right", scope := .editor, mac :=
    some false },
  -- the terminal's Alt-<letter> is ESC + letter; in the macOS GUI Option-<letter> types a character
  { key := .char 'b', mods := al, cmd := .wordLeft, label := "Esc b", scope := .editor, mac :=
    some false },
  { key := .char 'f', mods := al, cmd := .wordRight, label := "Esc f", scope := .editor, mac :=
    some false },
  { key := .backspace, mods := al, cmd := .deleteWordLeft, label := "Alt-Backspace", scope :=
    .editor },
  { key := .char 'd', mods := al, cmd := .deleteWordRight, label := "Alt-D", scope := .editor,
    mac := some false },
  { key := .delete, mods := al, cmd := .deleteWordRight, label := "Alt-Delete", scope := .editor },
  -- Cmd-Backspace / Cmd-Delete delete to the line's start / end in the macOS GUI
  { key := .backspace, mods := ct, cmd := .deleteWordLeft, label := "Ctrl-Backspace", scope :=
    .editor,
    gui := true, mac := some false },
  { key := .delete, mods := ct, cmd := .deleteWordRight, label := "Ctrl-Delete", scope := .editor,
    gui := true, mac := some false },
  { key := .fn 8, cmd := .nextDiag, label := "F8" },
  -- VS Code for Mac's Cmd-E puts the selection into the find field (not in IDEiL)
  { key := .ctrl 'e', cmd := .nextDiag, label := "Ctrl-E", mac := some false },
  { key := .fn 8, mods := sh, cmd := .prevDiag, label := "Shift-F8" },
  -- F4, F5, F7, F9 and F10 are VS Code's (references, debugging, diff): the terminal's only
  { key := .fn 10, cmd := .problems, label := "F10", mac := some false },
  { key := .fn 10, mods := sh, cmd := .contextMenu, label := "Shift-F10" },
  { key := .ctrl 'm', mods := sh, cmd := .problems, label := "Ctrl-Shift-M", gui := true },
  { key := .fn 7, cmd := .build, label := "F7", mac := some false },
  { key := .ctrl 'b', mods := sh, cmd := .build, label := "Ctrl-Shift-B", gui := true },
  { key := .ctrl 'b', cmd := .toggleSidebar, label := "Ctrl-B" },
  { key := .fn 6, cmd := .focusNext, label := "F6" },
  { key := .fn 6, mods := sh, cmd := .focusPrev, label := "Shift-F6" },
  { key := .fn 9, cmd := .toggleInfoview, label := "F9", mac := some false },
  -- VS Code's Toggle Panel (Cmd-J in the GUI; Ctrl-J is Enter in a terminal)
  { key := .ctrl 'j', cmd := .togglePanel, label := "Ctrl-J", gui := true },
  { key := .enter, mods := cs, cmd := .toggleInfoview, label := "Ctrl-Shift-Enter", gui := true },
  { key := .fn 12, cmd := .gotoDefinition, label := "F12" },
  -- VS Code for Mac: Cmd-] / Cmd-[ indent / outdent the lines (F12 goes to the definition)
  { key := .ctrl ']', cmd := .gotoDefinition, label := "Ctrl-]", mac := some false },
  { key := .ctrl ']', cmd := .indentLines, label := "Ctrl-]", scope := .editor, gui := true,
    mac := some true },
  { key := .char '[', mods := ct, cmd := .outdentLines, label := "Ctrl-[", scope := .editor,
    gui := true, mac := some true },
  -- VS Code's macOS Go Back / Go Forward are Control-minus / Control-Shift-minus (any pane);
  -- Option-Left / Right move by word there, so Alt-Left / Right are the terminal's (and other
  -- GUIs')
  { key := .char '-', mods := ct, cmd := .back, label := "Ctrl--", gui := true, mac := some true,
    control := true },
  { key := .char '-', mods := cs, cmd := .forward, label := "Ctrl-Shift--", gui := true, mac :=
    some true,
    control := true },
  { key := .left, mods := al, cmd := .back, label := "Alt-Left", mac := some false },
  { key := .right, mods := al, cmd := .forward, label := "Alt-Right", mac := some false },
  -- VS Code for Mac's Cmd-O opens a file (Go Back is Control-minus there)
  { key := .ctrl 'o', cmd := .back, label := "Ctrl-O", mac := some false },
  { key := .ctrl 'o', cmd := .openFileDialog, label := "Ctrl-O", gui := true, mac := some true },
  { key := .fn 4, cmd := .hover, label := "F4", mac := some false },
  { key := .fn 12, mods := sh, cmd := .references, label := "Shift-F12" },
  { key := .fn 2, cmd := .rename, label := "F2", scope := .editor },
  -- F2 in the Explorer renames its selected file (VS Code's `renameFile`)
  { key := .fn 2, cmd := .treeRename, label := "F2", scope := .sidebar },
  -- at the header of a row no key is for the text, so these act on its feature
  { key := .fn 2, cmd := .cadFeatureRename, label := "F2", scope := .row, gui := true },
  { key := .enter, mods := sh, cmd := .cadFeatureEdit, label := "Shift-Enter", scope := .row,
    gui := true },
  { key := .backspace, cmd := .cadFeatureDelete, label := "Backspace", scope := .row,
    gui := true },
  { key := .delete, cmd := .cadFeatureDelete, label := "Delete", scope := .row, gui := true },
  { key := .ctrl '/', cmd := .cadFeatureSuppress, label := "Ctrl-/", scope := .row, gui := true },
  { key := .up, mods := al, cmd := .cadFeatureUp, label := "Alt-Up", scope := .row, gui := true },
  { key := .down, mods := al, cmd := .cadFeatureDown, label := "Alt-Down", scope := .row,
    gui := true },
  { key := .enter, mods := ct, cmd := .cadShowUpTo, label := "Ctrl-Enter", scope := .row,
    gui := true },
  { key := .ctrl ' ', cmd := .completion, label := "Ctrl-Space", scope := .editor },
  { key := .ctrl 'w', cmd := .closeTab, label := "Ctrl-W" },
  -- VS Code for Mac: the next / previous editor are Cmd-Option-Right / Left
  { key := .pageDown, mods := ct, cmd := .nextTab, label := "Ctrl-PgDn", mac := some false },
  { key := .pageUp, mods := ct, cmd := .prevTab, label := "Ctrl-PgUp", mac := some false },
  { key := .right, mods := ca, cmd := .nextTab, label := "Ctrl-Alt-Right", gui := true,
    mac := some true },
  { key := .left, mods := ca, cmd := .prevTab, label := "Ctrl-Alt-Left", gui := true,
    mac := some true },
  -- VS Code for Mac: Cmd-N a new file, Option-Cmd-S save all, Option-Cmd-T close the others
  { key := .ctrl 'n', cmd := .newFile, label := "Ctrl-N", gui := true, mac := some true },
  { key := .ctrl 's', mods := ca, cmd := .saveAll, label := "Ctrl-Alt-S", gui := true,
    mac := some true },
  { key := .ctrl 't', mods := ca, cmd := .closeOtherTabs, label := "Ctrl-Alt-T", gui := true,
    mac := some true },
  -- no key in the macOS GUI (Cmd-Shift-Left / Right select to the line's start / end there;
  -- VS Code has no default key): the View menu, the palette, the sash
  { key := .left, mods := cs, cmd := .sidebarNarrower, label := "Ctrl-Shift-Left", mac :=
    some false },
  { key := .right, mods := cs, cmd := .sidebarWider, label := "Ctrl-Shift-Right", mac :=
    some false },
  -- the infoview border moves left (wider) / right (narrower); in the macOS app these are the
  -- editor keys above (the View menu and the palette there)
  { key := .left, mods := ca, cmd := .infoviewWider, label := "Ctrl-Alt-Left", mac := some false },
  { key := .right, mods := ca, cmd := .infoviewNarrower, label := "Ctrl-Alt-Right", mac :=
    some false },
  -- from any pane (F5 in the editor refreshes the tree too)
  { key := .fn 5, cmd := .refreshTree, label := "F5", mac := some false },
  { key := .char '=', mods := ct, cmd := .zoomIn, label := "Ctrl-=", gui := true },
  { key := .char '-', mods := ct, cmd := .zoomOut, label := "Ctrl--", gui := true },
  -- VS Code for Mac's Cmd-0 focuses the side bar, and Cmd-L selects the line (neither in IDEiL)
  { key := .char '0', mods := ct, cmd := .zoomReset, label := "Ctrl-0", gui := true, mac :=
    some false },
  { key := .ctrl 'l', cmd := .redraw, label := "Ctrl-L", mac := some false },
  -- VS Code for Mac: Control-R opens a recent folder
  { key := .ctrl 'r', cmd := .openRecent, label := "Ctrl-R", gui := true, mac := some true,
    control := true },
  { key := .ctrl 'r', cmd := .restartEngine, label := "Ctrl-R" },
  -- the terminal panel (Alt-backtick is ESC + backtick in a terminal, Ctrl-backtick is 0x00)
  { key := .char '`', mods := al, cmd := .toggleTerminal, label := "Alt-`" },
  { key := .char '`', mods := ct, cmd := .toggleTerminal, label := "Ctrl-`", gui := true },
  -- VS Code for Mac: Control-Shift-` a new terminal
  { key := .char '`', mods := cs, cmd := .newTerminal, label := "Ctrl-Shift-`", gui := true,
    mac := some true, control := true },
  -- find / replace in files (Alt-Shift-F is ESC F in a terminal)
  { key := .char 'F', mods := al, cmd := .findInFiles, label := "Alt-Shift-F", mac := some false },
  { key := .ctrl 'f', mods := cs, cmd := .findInFiles, label := "Ctrl-Shift-F", gui := true },
  { key := .ctrl 'h', mods := cs, cmd := .replaceInFiles, label := "Ctrl-Shift-H", gui := true },
  -- code actions (Alt-Enter above; Cmd-. arrives as Ctrl-.)
  { key := .char '.', mods := ct, cmd := .quickFix, label := "Ctrl-.", gui := true },
  { key := .ctrl 'v', mods := sh, cmd := .mdPreview, label := "Ctrl-Shift-V", gui := true },
  { key := .ctrl '\\', cmd := .splitEditor, label := "Ctrl-\\" },
  { key := .char '1', mods := ct, cmd := .focusGroup1, label := "Ctrl-1", gui := true },
  { key := .char '2', mods := ct, cmd := .focusGroup2, label := "Ctrl-2", gui := true },
  -- VS Code for Mac's Cmd-Shift-D shows Run and Debug
  { key := .ctrl 'd', mods := sh, cmd := .openDocs, label := "Ctrl-Shift-D", gui := true, mac :=
    some false },
  -- VS Code's find toggles (Cmd-Option-C / W / R; Alt-C / W / R in the TUI find bar)
  { key := .ctrl 'c', mods := ca, cmd := .findToggleCase, label := "Ctrl-Alt-C", gui := true },
  { key := .ctrl 'w', mods := ca, cmd := .findToggleWord, label := "Ctrl-Alt-W", gui := true },
  { key := .ctrl 'r', mods := ca, cmd := .findToggleRegex, label := "Ctrl-Alt-R", gui := true }]

/-- The second keys after `Ctrl-K` (`Ctrl-I` is the Tab byte in a terminal). -/
def chords : Array Binding := #[
  -- VS Code for Mac's Cmd-K Cmd-P / Cmd-C / Cmd-U / Cmd-F and Cmd-K O are other commands there
  -- (last edit location, add / remove line comment, format selection, editor type)
  { key := .ctrl 'p', cmd := .pinInfoview, label := "Ctrl-K Ctrl-P", mac := some false },
  { key := .tab, cmd := .hover, label := "Ctrl-K Ctrl-I" },
  { key := .ctrl 'i', cmd := .hover, label := "Ctrl-K Ctrl-I", gui := true },
  { key := .ctrl 'c', cmd := .toggleComment, label := "Ctrl-K Ctrl-C", scope := .editor, mac :=
    some false },
  { key := .ctrl 'u', cmd := .toggleComment, label := "Ctrl-K Ctrl-U", scope := .editor, mac :=
    some false },
  { key := .ctrl 'f', cmd := .findInFiles, label := "Ctrl-K Ctrl-F", mac := some false },
  { key := .ctrl 'l', cmd := .toggleFold, label := "Ctrl-K Ctrl-L", scope := .editor },
  { key := .char '0', mods := ct, cmd := .foldAll, label := "Ctrl-K Ctrl-0", scope := .editor,
    gui := true },
  { key := .ctrl 'j', cmd := .unfoldAll, label := "Ctrl-K Ctrl-J", scope := .editor, gui := true },
  { key := .char 'v', cmd := .mdPreviewSide, label := "Ctrl-K V" },
  { key := .char '1', cmd := .focusGroup1, label := "Ctrl-K 1" },
  { key := .char '2', cmd := .focusGroup2, label := "Ctrl-K 2" },
  { key := .char 'j', cmd := .joinEditors, label := "Ctrl-K J" },
  { key := .char 'o', cmd := .focusOtherGroup, label := "Ctrl-K O", mac := some false },
  -- VS Code for Mac: Cmd-K M language mode, Cmd-K Cmd-T color theme, Cmd-K Cmd-S keyboard
  -- shortcuts (IDEiL's key reference), Cmd-K P copy path, Cmd-K F close folder
  { key := .char 'm', cmd := .changeLanguage, label := "Ctrl-K M", gui := true, mac := some true },
  { key := .ctrl 't', cmd := .colorTheme, label := "Ctrl-K Ctrl-T", gui := true, mac := some true },
  { key := .ctrl 's', cmd := .help, label := "Ctrl-K Ctrl-S", gui := true, mac := some true },
  { key := .char 'p', cmd := .copyPath, label := "Ctrl-K P", gui := true, mac := some true },
  { key := .char 'f', cmd := .closeWorkspace, label := "Ctrl-K F", gui := true, mac := some true }]

/-- True if a binding of scope `sc` applies while pane `f` has the focus. -/
def _root_.Ideil.UI.Scope.allows : Scope → Focus → Bool
  | .any, _ => true
  | .editor, f => f == .editor
  | .sidebar, f => f == .sidebar
  | .row, _ => false

/-- True if binding `b` matches key `k` with modifiers `m` (a `control` binding only without Cmd).
-/
def _root_.Ideil.UI.Binding.matches (b : Binding) (k : Key) (m : Mods) : Bool :=
  b.key == k && b.mods.shift == m.shift && b.mods.alt == m.alt && !(b.control && m.cmd) &&
    (match k with | .ctrl _ => true | _ => b.mods.ctrl == m.ctrl)

/-- True if a shell is the macOS GUI (the GUI on macOS, and never the terminal). -/
def macGui (gui : Bool) : Bool := gui && System.Platform.isOSX

/-- True if binding `b` exists in a shell that is (`mac`) or is not the macOS GUI. -/
def _root_.Ideil.UI.Binding.inShell (b : Binding) (mac : Bool) : Bool :=
  match b.mac with
  | some m => m == mac
  | none => true

/-- Normalizes the legacy keys: `ctrlHome` and `ctrlEnd` are Home and End with Ctrl. -/
def normalize (k : Key) (m : Mods) : Key × Mods :=
  match k with
  | .ctrlHome => (.home, { m with ctrl := true })
  | .ctrlEnd => (.endKey, { m with ctrl := true })
  | _ => (k, m)

private def find? (bs : Array Binding) (f : Focus) (k : Key) (m : Mods) (mac : Bool) : Option
    Command :=
  let (k, m) := normalize k m
  (bs.find? fun b => b.inShell mac && b.scope.allows f && b.matches k m).map (·.cmd)

/-- The command bound to event `e` in focus `f`, if there is one (not the chord prefix itself).
`mac` selects the keys of the macOS GUI (`macGui`), else those of the terminal and other GUIs. -/
def lookup (f : Focus) (e : Event) (mac : Bool := false) : Option Command :=
  match e with
  | .key k m => find? table f k m mac
  | _ => none

/-- The command bound to event `e` for the feature of the row whose header has the keyboard. -/
def lookupRow (e : Event) (mac : Bool := false) : Option Command :=
  match e with
  | .key k m =>
    let (k, m) := normalize k m
    (table.find? fun b => b.scope == .row && b.inShell mac && b.matches k m).map (·.cmd)
  | _ => none

/-- The command bound to the second key of a `Ctrl-K` chord. -/
def lookupChord (f : Focus) (e : Event) (mac : Bool := false) : Option Command :=
  match e with
  | .key k m => find? chords f k m mac
  | _ => none

/-- True if `e` is the `Ctrl-K` chord prefix. -/
def isChordPrefix (e : Event) : Bool :=
  match e with
  | .key k m => k == chordPrefix && !m.shift && !m.alt
  | _ => false

/-- The display strings of the keys bound to `c` (GUI-only keys marked), in table order. -/
def keysFor (c : Command) : Array String :=
  let one (b : Binding) := if b.gui then b.label ++ " (GUI)" else b.label
  let labels := ((table ++ chords).filter (·.cmd == c)).map one
  labels.foldl (fun acc l => if acc.contains l then acc else acc.push l) #[]

/-- The terminal keys only (the key reference in the TUI and the palette). -/
def tuiKeysFor (c : Command) : Array String :=
  let labels :=
    ((table ++ chords).filter fun b => b.cmd == c && !b.gui && b.inShell false).map (·.label)
  labels.foldl (fun acc l => if acc.contains l then acc else acc.push l) #[]

/-- True if `label` is one of the keys whose `Cmd-` form macOS keeps for itself (Hide, Spotlight,
the app switcher). The GUI never gets them, so they are shown with `Ctrl-`. -/
def macOwned (label : String) : Bool :=
  label == "Ctrl-H" || label == "Ctrl-Space" || label == "Ctrl-Tab" || label == "Ctrl-`"

/-- The GUI label of a key on macOS: `Ctrl-` written `Cmd-` (the GUI reads Cmd as Ctrl), except for
the keys that macOS owns (`macOwned`). -/
def macLabel (l : String) : String := if macOwned l then l else l.replace "Ctrl-" "Cmd-"

/-- The label of binding `b` in the macOS app, or `none` when the app does not have it
(`Binding.mac`). `Ctrl-` is written `Cmd-` (`macLabel`), except for a `control` binding. It does
not depend on the platform, so the tables of the manual are the same wherever they are generated.
-/
def appLabel (b : Binding) : Option String :=
  if !b.inShell true then none else some (if b.control then b.label else macLabel b.label)

/-- The keys that the GUI shows: its own bindings first, then the shared ones. On macOS, `Ctrl-` is
written `Cmd-` (`appLabel`: only the bindings that the macOS GUI has). -/
def guiKeysFor (c : Command) : Array String :=
  let mac := macGui true
  let bs := (table ++ chords).filter fun b => b.cmd == c && b.inShell mac
  let label (b : Binding) : String := if mac then (appLabel b).getD b.label else b.label
  let labels := (bs.filter (·.gui) ++ bs.filter (!·.gui)).map label
  labels.foldl (fun acc l => if acc.contains l then acc else acc.push l) #[]

/-- The binding whose key a GUI menu item shows as its key equivalent (the first label of
`guiKeysFor`, GUI bindings first). It is `none` for chords, and for the keys of a closed row, which
do something else in a text. When the menu bar takes that key
equivalent, the GUI turns the menu choice back into this key (`IdeilGui.Menu.eventOf`). Thus a
pending chord, or a quit or close prompt, sees the key. -/
def guiBindingFor (c : Command) : Option Binding :=
  let bs := (table ++ chords).filter fun b =>
    b.cmd == c && b.inShell (macGui true) && b.scope != .row
  match (bs.filter (·.gui) ++ bs.filter (!·.gui))[0]? with
  | some b => if b.label.contains ' ' then none else some b
  | none => none

/-- The keys of `c` for the shell: `guiKeysFor` in the GUI, `tuiKeysFor` in the terminal. -/
def shellKeysFor (gui : Bool) (c : Command) : Array String :=
  if gui then guiKeysFor c else tuiKeysFor c

/-- The key that a message names for command `c` in this shell (`gui`). It is the first of
`shellKeysFor`, so the text follows the key map (with the macOS app's own keys). It is the
palette title of the command when `c` has no key there. -/
def keyName (gui : Bool) (c : Command) : String :=
  ((shellKeysFor gui c)[0]?).getD c.title

/-- A literal key that a mode handles itself, as this shell names it. It is not a command of the
key map (for example the `Ctrl-L` of a dialog or of the scratchpad). In the macOS app, `Ctrl-` is
written `Cmd-` (the app reads Cmd as Ctrl), except for the keys that macOS owns (`macLabel`). -/
def shellLiteral (gui : Bool) (l : String) : String :=
  if macGui gui then macLabel l else l

/-- Each key of `c` in this shell, joined by ` or ` (`keyName` when there is none). -/
def keyNames (gui : Bool) (c : Command) : String :=
  let ks := shellKeysFor gui c
  if ks.isEmpty then keyName gui c else " or ".intercalate ks.toList

/-- One key-reference line for each command that has terminal keys: `keys  title`. -/

def referenceLines (gui : Bool := false) : Array String :=
  Command.all.filterMap fun c =>
    -- the GUI lists its own keys (`Cmd-S`), as its menus and palette do
    let ks := ", ".intercalate (shellKeysFor gui c).toList
    if ks.isEmpty then none else
    some (ks ++ String.ofList (List.replicate (22 - min 22 ks.length) ' ') ++ " " ++ c.title)

/-- The key reference (palette entry "Help: Key Reference"). It has the title row, then one line for
each bound command, then the legend of the status bar. Because each line comes from a bound command,
the reference cannot become different from the dispatch. -/
def helpLines (gui : Bool := false) : Array String :=
  #["IDEiL keys (Esc closes, Up/Down scroll)"] ++ referenceLines gui ++ #[
  "",
  "Arrows, Home/End, PgUp/PgDn  move (Shift selects)",
  "Enter / Tab                  new line / two spaces",
  -- Option-<digit> types a character in the macOS GUI; VS Code's key there is Control-<digit>
  if macGui gui then "Ctrl-1..9                    switch tab" else
    "Alt-1..9                     switch tab",
  "",
  "E / W / I            error / warning / info on the line",
  "engine ✓ / ⟳ / ✗     idle / checking / failed",
  "check                second checker; re-check on save"]

/-- The largest useful scroll of a key reference of `n` lines (with the title) in a window of
`rows` rows (see `CellHelp.cells`). -/
def helpMaxScrollOf (n rows : Nat) : Nat :=
  let h := min (n + 2) (rows - 1)
  let body := n - 1
  body - min body (h - 3)

/-- The largest useful key-reference scroll in a window of `rows` rows. -/
def helpMaxScroll (rows : Nat) (gui : Bool := false) : Nat :=
  helpMaxScrollOf (helpLines gui).size rows

end KeyMap

end Ideil.UI
