/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.Commands
import Ideil.UI.Layout.Cells
import Ideil.UI.KeyMap
import Ideil.UI.Panel  -- `MenuAction.panelTab`
import Ideil.UI.Panel

/-!
# Context menus

What a right-click (or Shift-F10) offers, as data. This file holds the menu items for each region
(text, file tree row, tab, panel row, infoview) and the menu itself (`ContextMenu`). `State` keeps
the menu as `Overlay.contextMenu`. The reducer (`Ideil/UI/RunMenu.lean`) opens it, moves its
selection and runs the chosen `MenuAction`. `View.drawContextMenu` draws it in the style of the
completion popup. This file depends only on the command list and the key map, so `State` can hold
a menu.

A menu that is taller than its box scrolls (the View menu on a 24-row terminal). The box then uses
its first and last row for the `▲` and `▼` indicator rows. The levels of the `≡` menu are a parent
menu that stays drawn next to its submenu (`MenuParent`).
-/

namespace Ideil.UI

/-- What a menu row does when the user selects it. -/
inductive MenuAction where
  /-- Runs a command, as its key does (after the menu closed). -/
  | command (c : Command)
  /-- File tree: opens a file (a directory expands or collapses). -/
  | openPath (p : System.FilePath)
  /-- File tree: expands the tree down to `p` and selects its row. -/
  | revealPath (p : System.FilePath)
  /-- Puts `p` on the clipboard. -/
  | copyPath (p : System.FilePath)
  /-- Tab bar: closes tab `i`. -/
  | closeTab (i : Nat)
  /-- Tab bar: closes each tab except `i`. -/
  | closeOthers (i : Nat)
  /-- Tab bar: saves tab `i`. -/
  | saveTab (i : Nat)
  /-- Tab bar: the Close to the Right of VS Code (of tab `i`). Unsaved tabs stay. -/
  | closeRight (i : Nat)
  /-- Tab bar: the Close Saved of VS Code. -/
  | closeSaved
  /-- Tab bar: the Close All of VS Code (unsaved tabs stay). -/
  | closeAll
  /-- Panel: jumps to row `i` of the list tab. -/
  | panelJump (i : Nat)
  /-- Panel: hides the panel. -/
  | panelClear
  /-- Closes the menu and does nothing else (the `Close` of the quick pick, the label rows of the
  status items). -/
  | dismiss
  /-- Makes folder `p` the workspace (the `Open as Workspace` of the tree). -/
  | openFolder (p : System.FilePath)
  /-- The `Forget "<title>"` of the palette: removes `key` from the recently used commands. -/
  | forgetMru (key : String)
  /-- The Markdown preview of tab `i` (`side`: to the side). -/
  | previewTab (i : Nat) (side : Bool)
  /-- `Open to the Side` for tab `i`: its document opens in the other editor group. -/
  | openToSide (i : Nat)
  /-- Moves tab `i` to the other editor group (`Move to Other Group`). -/
  | moveTabToOther (i : Nat)
  /-- Switches to tab `i`, then runs `c` (the Revert, Diff with HEAD and Compare With… of the tab
  menu). The file menu of the status bar uses the active tab. -/
  | tabThen (i : Nat) (c : Command)
  /-- The New File… or New Folder… (`isDir`) of the tree in directory `dir` (a name prompt). -/
  | treeNew (dir : System.FilePath) (isDir : Bool)
  /-- The Rename… of the tree for `p` (a name prompt). -/
  | treeRename (p : System.FilePath)
  /-- The Delete… of the tree for `p` (a dialog). -/
  | treeDelete (p : System.FilePath)
  /-- The menu of the git bar of the gutter on 0-based buffer `line`: the summary of the hunk. -/
  | hunkShow (line : Nat)
  /-- The menu of the git bar of the gutter on 0-based buffer `line`: reverts the hunk. IDEiL first
  gets the HEAD text. -/
  | hunkRevert (line : Nat)
  /-- Opens menu `name` of the menu tree (`MenuTree.items`) as a submenu next to this row (the top
  level of the `≡` menu). -/
  | submenu (name : String)
  /-- Shows panel tab `t` (the panel menu of the status bar). The terminal and the scratchpad open
  through their commands, so that IDEiL starts a shell or loads the history. -/
  | panelTab (t : PanelTab)
  /-- Opens the menu tree (`RunMenu.openMenuBar`) from screen cell (col, row). This is the `Menu ▸`
  row of the panel menu of the status bar when the command bar (and its `≡`) is not shown. Thus
  the mouse can get to the tree at each width. -/
  | menuTree (col row : Nat)
deriving Repr, BEq, Inhabited

/-- One row of a menu. -/
structure MenuItem where
  /-- The text of the row. -/
  title : String
  /-- The first key of the command in this shell (`""`: none). -/
  keys : String := ""
  /-- What a selection of the row does. -/
  action : MenuAction
  /-- True if the row starts a group of the menu. Then the GUI draws a separator line above it (the
  menu groups of VS Code). -/
  groupStart : Bool := false
  /-- True for a row that can do nothing now: the GUI draws it dim, and choosing it says why. -/
  dim : Bool := false
  /-- True for a row whose choice is in force: the GUI draws a check mark before it. -/
  checked : Bool := false
deriving Repr, BEq, Inhabited

/-- `items` appended to `out` as a separate group. The first item starts a group unless `out` is
empty. -/
def MenuItem.group (out items : Array MenuItem) : Array MenuItem :=
  match items[0]? with
  | some first => out ++ (items.set! 0 { first with groupStart := !out.isEmpty })
  | none => out

/-- The level that a submenu comes from (the top level of the `≡` menu). It stays drawn next to the
submenu, with its row selected. Left (or a press on a different row of it) goes back to it. -/
structure MenuParent where
  /-- The rows of the parent level. -/
  items : Array MenuItem
  /-- Its box, in screen cells. -/
  rect : Rect := {}
  /-- Its selected row (the row that the submenu opened from). -/
  sel : Nat := 0
deriving Repr, BEq, Inhabited

/-- An open context menu. -/
structure ContextMenu where
  /-- The rows. -/
  items : Array MenuItem
  /-- The selected row, an index into `items`. -/
  sel : Nat := 0
  /-- The screen cells of the menu box (one row for each item). -/
  rect : Rect := {}
  /-- The region that the menu was opened on. -/
  «from» : Region
  /-- The parent level of a submenu (`none`: a one-level menu). -/
  parent? : Option MenuParent := none
  /-- The first item shown when there are more items than rows in the box. The box then uses its
  first and last row for the `▲` and `▼` indicator rows, with `bodyRows` items between them. -/
  scroll : Nat := 0
deriving Repr, BEq, Inhabited

namespace ContextMenu

/-- The first key of `c` as the shell shows it (`KeyMap.shellKeysFor`). In the macOS GUI, `Ctrl-`
is written `Cmd-`, except for the keys that macOS owns (`KeyMap.macLabel`). -/
def keyOf (isGui : Bool) (c : Command) : String :=
  ((KeyMap.shellKeysFor isGui c)[0]?).getD ""

/-- A row that runs `c`. -/
def cmdItem (isGui : Bool) (c : Command) (title : String := c.title) : MenuItem :=
  { title, keys := keyOf isGui c, action := .command c }

/-- The text area. It has these rows:

* Cut and Copy (with a selection, and Cut only when writable);
* Paste (writable);
* the identifier commands (an identifier under the click, outside comments and strings);
* Toggle Line Comment (writable);
* Select All.

`quickFix` adds Quick Fix… (the cursor line has code actions). `markdown` adds the preview rows.
`cad` adds Open CAD View to the Side (a Lean file with a `#cad` command). `reveal` adds Reveal
in Blueprint (a Lean file in a workspace with a blueprint). -/
def forText (hasSel identUnder isGui writable : Bool) (quickFix : Bool := false)
    (markdown : Bool := false) (reveal : Bool := false) (cad : Bool := false) :
    Array MenuItem := Id.run do
  let c := cmdItem isGui
  let mut out : Array MenuItem := #[]
  if hasSel && writable then out := out.push (c .cut)
  if hasSel then out := out.push (c .copy)
  if writable then out := out.push (c .paste)
  -- the groups after the clipboard's, each set off by a separator in the GUI
  if identUnder then
    out := MenuItem.group out (#[c .gotoDefinition, c .hover, c .references] ++
      (if writable then #[c .rename] else #[]) ++ #[cmdItem isGui .openDocs "Open Documentation"])
  -- the cursor line has code actions
  out := MenuItem.group out ((if quickFix && writable then #[c .quickFix] else #[]) ++
    (if writable then #[c .toggleComment] else #[]))
  -- a Markdown tab's preview
  if markdown then
    out := MenuItem.group out #[cmdItem isGui .mdPreview "Open Preview",
      cmdItem isGui .mdPreviewSide "Open Preview to the Side"]
  -- a Lean file with a `#cad` command
  if cad then out := MenuItem.group out #[cmdItem isGui .cadViewSide "Open CAD View to the Side",
    cmdItem isGui .cadShowUpTo "Show the Part up to This Feature"]
  -- a Lean file in a workspace with a blueprint
  if reveal then out := MenuItem.group out #[cmdItem isGui .blueprintReveal "Reveal in Blueprint"]
  return MenuItem.group out #[c .selectAll]

/-- The header of a row of the CAD layout: what acts on its feature (`feature?`: whether that is
switched off, and whether the picture shows the part up to it), its code, then all rows. -/
def forRow (isOpen : Bool) (isGui : Bool := true) (feature? : Option (Bool × Bool) := none) :
    Array MenuItem :=
  let own := match feature? with
    | none => #[]
    | some (off, isEnd) =>
      #[cmdItem isGui .cadFeatureEdit "Edit…", cmdItem isGui .cadFeatureRename "Rename…",
        cmdItem isGui .cadFeatureSuppress (if off then "Unsuppress" else "Suppress"),
        cmdItem isGui .cadInsertAfter "Insert After This Step…",
        cmdItem isGui .cadFeatureUp "Move Up", cmdItem isGui .cadFeatureDown "Move Down",
        cmdItem isGui .cadFeatureDelete "Delete",
        if isEnd then cmdItem isGui .cadShowWhole "Show the Whole Part"
          else cmdItem isGui .cadShowUpTo "Show the Part up to Here"]
  MenuItem.group own <|
  #[if isOpen then cmdItem isGui .fold "Close Code" else cmdItem isGui .unfold "Show Code",
    cmdItem isGui .unfoldAll "Open All Rows", cmdItem isGui .foldAll "Close All Rows",
    cmdItem isGui .toggleRows "Lean Text"]

/-- The picture of a CAD view: what works on the part under the pointer or the selection (`part`:
there is one), the bodies of a part of several (`bodies`), the kinds of the loft shown (`loft?`),
the standard views, then the rest. A command that the palette hides is left out. -/
def forCad (part : Bool) (isGui : Bool := true) (loft? : Option Cad.LoftData := none)
    (bodies : Bool := false) : Array MenuItem :=
  let rows (cs : Array (Command × String)) : Array MenuItem :=
    (cs.filter fun (c, _) => !c.hidden).map fun (c, title) => cmdItem isGui c title
  let onPart := if part then
      rows #[(.cadRevealSource, "Reveal Source"), (.cadFitSelection, "Fit Selection"),
        (.cadSelectNext, "Select Next Part"), (.cadClearSelection, "Clear Selection"),
        (.cadShowUpTo, "Show the Part up to This Feature")]
    else #[]
  let onPart := if !bodies then onPart else
    MenuItem.group onPart <|
      (if part then rows #[(.cadHideBody, "Hide Body"), (.cadOnlyBody, "Show Only This Body"),
        (.cadBodyColor, "Change Body Color…")] else #[]) ++
      rows #[(.cadAllBodies, "Show All Bodies"), (.cadBodies, "Show or Hide a Body…")]
  let onPart := match loft? with
    | none => onPart
    | some d =>
      let row (k : Cad.LoftKind) : MenuItem :=
        let c? := d.choice? k
        { cmdItem isGui (.cadLoft k) k.word with
          dim := c?.all fun c => c.why?.isSome && !c.now, checked := c?.any (·.now) }
      let groups : List (List Cad.LoftKind) :=
        [[.smooth, .straight], [.leastTwist, .byDirection, .byHand, .inOrder, .starting],
          [.lowerFree, .lowerSquare], [.upperFree, .upperSquare]]
      MenuItem.group (groups.foldl (fun out g => MenuItem.group out (g.toArray.map row)) onPart)
        #[cmdItem isGui .cadLoftKind "All Kinds of Loft…"]
  MenuItem.group (MenuItem.group onPart
      (rows #[(.cadIso, "Isometric View"), (.cadTop, "Top View"), (.cadBottom, "Bottom View"),
        (.cadFront, "Front View"), (.cadBack, "Back View"), (.cadLeft, "Left View"),
        (.cadRight, "Right View"), (.cadFit, "Fit View")]))
    (rows #[(.cadSketchMode, "Sketch Mode"), (.cadShowWhole, "Show the Whole Part"),
      (.cadRefresh, "Refresh View"), (.cadStop, "Stop Drawing"),
      (.palette, "Command Palette…")])

/-- The New File…, New Folder…, Rename… and Delete… rows of the tree for `p`. `dir` is the
directory that a new entry goes into: `p` itself for a directory row, its parent for a file. -/
def treeOps (p : System.FilePath) (isDir : Bool) : Array MenuItem :=
  let dir := if isDir then p else p.parent.getD p
  #[{ title := "New File…", action := .treeNew dir false },
    { title := "New Folder…", action := .treeNew dir true },
    { title := "Rename…", action := .treeRename p },
    { title := "Delete…", action := .treeDelete p }]

/-- A file tree row: Open, Open as Workspace (a directory), New File…, New Folder…, Rename…,
Delete…, Reveal in Sidebar, Copy Path, Refresh. -/
def forTree (p : System.FilePath) (isDir : Bool) (isGui : Bool := false) : Array MenuItem :=
  #[{ title := if isDir then "Open / Close Folder" else "Open", action := .openPath p }] ++
  (if isDir then #[{ title := "Open as Workspace", action := .openFolder p }] else #[]) ++
  treeOps p isDir ++
  #[{ title := "Reveal in Sidebar", action := .revealPath p },
    { title := "Copy Path", action := .copyPath p },
    cmdItem isGui .refreshTree "Refresh"]

/-- The sidebar below its last row: New File… and New Folder… in `root` when there is one, then
Refresh. -/
def forTreeEmpty (isGui : Bool := false) (root : System.FilePath := "") : Array MenuItem :=
  (if root.toString.isEmpty then #[] else
    #[{ title := "New File…", action := .treeNew root false },
      { title := "New Folder…", action := .treeNew root true }]) ++
  #[cmdItem isGui .refreshTree "Refresh"]

/-- Tab `i`. `active` means that it is the active tab, so the Ctrl-W and Ctrl-S keys apply to it.
`writable` adds Save and Revert. `markdown` adds the preview rows. `path` adds the file rows, and
is `none` for a tab without a file on disk. -/
def forTab (i : Nat) (active : Bool) (isGui : Bool := false) (writable : Bool := true)
    (markdown : Bool := false) (path : Option System.FilePath := none) : Array MenuItem :=
  #[{ title := "Close", keys := if active then keyOf isGui .closeTab else "",
      action := .closeTab i },
    { title := "Close Others", action := .closeOthers i }] ++
  -- no Save on a read-only tab
  (if writable then
    #[{ title := "Save", keys := if active then keyOf isGui .save else "", action := .saveTab i }]
   else #[]) ++
  -- a Markdown tab's preview
  (if markdown then
    #[{ title := "Open Preview", keys := if active then keyOf isGui .mdPreview else "",
        action := .previewTab i false },
      { title := "Open Preview to the Side",
        keys := if active then keyOf isGui .mdPreviewSide else "", action := .previewTab i true }]
   else #[]) ++
  -- the split editor
  #[{ title := "Open to the Side", action := .openToSide i },
    { title := "Move to Other Group", action := .moveTabToOther i }] ++
  -- the file commands (a tab without a file on disk: `path = none`)
  (match path with
   | some p =>
     #[{ title := "Copy Path", action := .copyPath p },
       { title := "Reveal in Sidebar", action := .revealPath p }]
   | none => #[]) ++
  (if writable then #[{ title := "Revert", action := .tabThen i .revertFile }] else #[]) ++
  #[{ title := "Diff with HEAD", action := .tabThen i .gitDiffHead },
    { title := "Compare With…", action := .tabThen i .compareWith },
    -- VS Code's other close rows (last, so the rows above keep their places)
    { title := "Close to the Right", action := .closeRight i },
    { title := "Close Saved", action := .closeSaved },
    { title := "Close All", action := .closeAll }]

/-- The Manage menu of the activity bar gear. VS Code has Command Palette, Settings, Keyboard
Shortcuts and Themes, and this menu has the IDEiL items that agree with them. -/
def forManage (isGui : Bool) : Array MenuItem :=
  #[{ title := "Command Palette…", keys := keyOf isGui .palette, action := .command .palette },
    { title := "Keyboard Shortcuts", keys := keyOf isGui .help, action := .command .help },
    { title := "Color Theme…", keys := keyOf isGui .colorTheme, action := .command .colorTheme },
    { title := "Color Theme Editor", action := .command .openThemeEditor }]

/-- The menu of a web tab: the tab rows, Open in Browser and Move to New Window. The slim row of
IDEiL's own sites has neither of the last two. It has none of the file rows (Save, Revert,
Diff with HEAD, Compare With…), because a page has no file. -/
def forWebTab (i : Nat) (active : Bool) (isGui : Bool := false) : Array MenuItem :=
  #[{ title := "Close", keys := if active then keyOf isGui .closeTab else "",
      action := .closeTab i },
    { title := "Close Others", action := .closeOthers i },
    { title := "Open to the Side", action := .openToSide i },
    { title := "Move to Other Group", action := .moveTabToOther i },
    { title := "Open in Browser", action := .tabThen i .webOpenBrowser },
    { title := "Move to New Window", action := .tabThen i .webDetach }]

/-- A panel row `i` (`none`: the header, the Build tab or below the last row). -/
def forPanel (i : Option Nat) : Array MenuItem :=
  (match i with
   | some i => #[{ title := "Jump", keys := "Enter", action := .panelJump i }]
   | none => #[]) ++
  #[{ title := "Hide Panel", action := .panelClear }]

/-- The terminal tab of the panel: Copy (with a selection), Paste, Kill Shell, Hide Panel. -/
def forTerminal (isGui : Bool := false) (hasSel : Bool := false) : Array MenuItem :=
  (if hasSel then #[cmdItem isGui .copy] else #[]) ++ #[cmdItem isGui .paste,
  cmdItem isGui .killTerminal "Kill Shell", { title := "Hide Panel", action := .panelClear }]

/-- The infoview. -/
def forInfoview (isGui : Bool := false) : Array MenuItem :=
  #[cmdItem isGui .pinInfoview "Pin / Unpin", cmdItem isGui .toggleInfoview "Toggle Infoview"]

/-- A right press on the center box of the command bar: the quick-pick entry points. This is a
mouse path to the palette in the TUI, which has no menu bar. -/
def forBar (isGui : Bool := false) : Array MenuItem :=
  #[cmdItem isGui .palette "Command Palette…", cmdItem isGui .quickOpen "Go to File…",
    cmdItem isGui .outline "Go to Symbol…", cmdItem isGui .gotoLine "Go to Line…"]

/-- A right press in the command palette: `Clear recently used`, and `Forget "<title>"` when the
press was on a recently used row (`forget? = some (title, key)`). Both open the palette again. -/
def forPalette (forget? : Option (String × String) := none) : Array MenuItem :=
  #[{ title := "Clear recently used", action := .command .clearCommandMru }] ++
  (match forget? with
   | some (t, k) => #[{ title := s!"Forget \"{t}\"", action := .forgetMru k }]
   | none => #[]) ++
  #[{ title := "Close", keys := "Esc", action := .dismiss }]

/-! ### The menus of the status bar, the gutter and the breadcrumbs -/

/-- The file name of the status bar: Reveal in Sidebar, Copy Path, Revert (the active tab). -/
def forStatusFile (i : Nat) (p : System.FilePath) (isGui writable : Bool) : Array MenuItem :=
  #[{ title := "Reveal in Sidebar", keys := keyOf isGui .revealInSidebar, action := .revealPath p },
    { title := "Copy Path", keys := keyOf isGui .copyPath, action := .copyPath p }] ++
  (if writable then #[{ title := "Revert", action := .tabThen i .revertFile }] else #[])

/-- The `⑂ branch` of the status bar: Commit…, Stash, Diff with HEAD, Refresh. -/
def forStatusBranch (isGui : Bool := false) : Array MenuItem :=
  #[cmdItem isGui .gitCommit "Commit…", cmdItem isGui .gitStash "Stash",
    cmdItem isGui .gitDiffHead "Diff with HEAD", cmdItem isGui .gitRefresh "Refresh"]

/-- The check item of the status bar: the full label, Restart Engine, Build. -/
def forStatusCheck (check : String) (isGui : Bool := false) : Array MenuItem :=
  #[{ title := check, action := .dismiss },
    cmdItem isGui .restartEngine "Restart Engine", cmdItem isGui .build "Build Project"]

/-- The git bar of the gutter on 0-based `line`: Show diff, Revert hunk, Diff with HEAD. -/
def forGitHunk (line : Nat) (isGui : Bool := false) : Array MenuItem :=
  #[{ title := "Show diff", action := .hunkShow line },
    { title := "Revert hunk", action := .hunkRevert line },
    cmdItem isGui .gitDiffHead "Diff with HEAD"]

/-- The file segment of the breadcrumbs: Reveal in Sidebar and Copy Path. Then come the files next
to it in its directory (`siblings`, without the file itself, at most 12). -/
def forCrumbFile (p : System.FilePath) (siblings : Array System.FilePath) (isGui : Bool := false) :
    Array MenuItem :=
  #[{ title := "Reveal in Sidebar", keys := keyOf isGui .revealInSidebar, action := .revealPath p },
    { title := "Copy Path", keys := keyOf isGui .copyPath, action := .copyPath p }] ++
  ((siblings.filter (· != p)).extract 0 12).map fun q =>
    { title := q.fileName.getD q.toString, action := .openPath q }

/-! ### The panel menu of the status bar -/

/-- A right press on the status bar. It shows the tabs of the panel (Problems, Build, Terminal,
Search, Audit, Sorries, Scratchpad) and the key reference. This is in both shells, and is the mouse
path of the terminal to the panel without the command bar. A right press on the header of the panel
lists the same items after its own rows (`RunMenu`), for when the status bar is hidden. -/
def forStatusPanel (isGui : Bool := false) (menuAt? : Option (Nat × Nat) := none) :
    Array MenuItem :=
  -- without the command bar (and its `≡`) a first row opens the menu tree
  (match menuAt? with
   | some (c, r) => #[{ title := "Menu", keys := "▸", action := .menuTree c r }]
   | none => #[]) ++
  #[{ title := "Problems", keys := keyOf isGui .problems, action := .panelTab .problems },
    { title := "Build", action := .panelTab .build },
    { title := "Terminal", keys := keyOf isGui .toggleTerminal, action := .panelTab .terminal },
    { title := "Search", keys := keyOf isGui .findInFiles, action := .panelTab .search },
    { title := "Audit", action := .panelTab .audit },
    { title := "Sorries", action := .panelTab .sorries },
    { title := "Scratchpad", action := .panelTab .scratch },
    cmdItem isGui .help "Key Reference"]

/-- The width of the box: a blank, the longest title, two blanks, the longest key, a blank. -/
def width (items : Array MenuItem) : Nat :=
  let w (t : String) := Ideil.Term.listWidth t.toList
  let tw := items.foldl (fun m it => max m (w it.title)) 0
  let kw := items.foldl (fun m it => max m (w it.keys)) 0
  1 + tw + (if kw > 0 then 2 + kw else 0) + 1

/-- The selected item. -/
def selected? (m : ContextMenu) : Option MenuItem := m.items[m.sel]?

/-! ### Scroll of a menu that is taller than its box -/

/-- True if there are more items than rows in the box, so that the box scrolls. -/
def overflow (m : ContextMenu) : Bool := m.items.size > m.rect.h

/-- The item rows of the box: all rows, or (on overflow) all rows except the two indicator rows. -/
def bodyRows (m : ContextMenu) : Nat :=
  if m.overflow then m.rect.h - min m.rect.h 2 else m.rect.h

/-- The screen row of the first item shown. -/
def bodyY (m : ContextMenu) : Nat := if m.overflow then m.rect.y + 1 else m.rect.y

/-- The scroll clamped so that the window is full, with the selection kept in it. -/
def normScroll (m : ContextMenu) : ContextMenu :=
  let rows := max 1 m.bodyRows
  let maxScroll := m.items.size - min m.items.size rows
  let scroll := min m.scroll maxScroll
  let scroll :=
    if m.sel < scroll then m.sel else if m.sel ≥ scroll + rows then m.sel + 1 - rows else scroll
  { m with scroll := min scroll maxScroll }

/-- Selects item `i` (clamped), and scrolls it into the window. -/
def select (m : ContextMenu) (i : Nat) : ContextMenu :=
  { m with sel := min (m.items.size - 1) i }.normScroll

/-- Scrolls by `d` rows (the wheel, the indicator rows). The selection stays where it is, as in
`QuickPickState.scrollBy` (the motion of the pointer selects the row under it). -/
def scrollBy (m : ContextMenu) (d : Int) : ContextMenu :=
  if !m.overflow then m else
  let rows := max 1 m.bodyRows
  let maxScroll := m.items.size - min m.items.size rows
  { m with scroll := min maxScroll (Int.toNat (max 0 (Int.ofNat m.scroll + d))) }

/-- The indicator row under screen cell (col, row): `some false` for the `▲` row, `some true` for
the `▼` row. It is `none` elsewhere, or for a menu that does not scroll. -/
def indicatorAt (m : ContextMenu) (col row : Nat) : Option Bool :=
  if !m.overflow || !m.rect.contains col row then none
  else if row == m.rect.y then some false
  else if row + 1 == m.rect.y + m.rect.h then some true
  else none

/-- True if there are more items above the window (if false, the `▲` row is dim). -/
def canScrollUp (m : ContextMenu) : Bool := m.overflow && m.scroll > 0
/-- True if there are more items below the window (if false, the `▼` row is dim). -/
def canScrollDown (m : ContextMenu) : Bool := m.overflow && m.scroll + m.bodyRows < m.items.size

/-- Moves the selection by `d`, clamped to the items (the window follows). -/
def move (m : ContextMenu) (d : Int) : ContextMenu :=
  m.select (Int.toNat (max 0 (Int.ofNat m.sel + d)))

/-- The item (index into `items`) under screen cell (col, row), if there is one (through the
scroll). The indicator rows are not items. -/
def rowAt (m : ContextMenu) (col row : Nat) : Option Nat :=
  if !m.rect.contains col row then none else
  let y := m.bodyY
  if row < y || row - y ≥ m.bodyRows then none else
  let i := m.scroll + (row - y)
  if i < m.items.size then some i else none

/-- The row of the parent level under screen cell (col, row), if there is one. -/
def parentRowAt (m : ContextMenu) (col row : Nat) : Option Nat :=
  match m.parent? with
  | some p =>
    if p.rect.contains col row && row - p.rect.y < p.items.size then some (row - p.rect.y)
    else none
  | none => none

/-- The box of the parent level (empty for a one-level menu). -/
def parentRect (m : ContextMenu) : Rect := (m.parent?.map (·.rect)).getD {}

/-- The parent level as a separate menu (Left or Esc in a submenu goes back to it). -/
def toParent? (m : ContextMenu) : Option ContextMenu :=
  m.parent?.map fun p => { items := p.items, sel := p.sel, rect := p.rect, «from» := m.«from» }

end ContextMenu

end Ideil.UI
