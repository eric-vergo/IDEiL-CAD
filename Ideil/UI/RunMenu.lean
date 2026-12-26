/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.RunCadFeatures
import Ideil.UI.RunCore
import Ideil.UI.RunMru
import Ideil.UI.RunTree
import Ideil.UI.RunNav
import Ideil.UI.RunPanel
import Ideil.UI.RunWorkspace
import Ideil.UI.RunTreeOps
import Ideil.UI.RunFold
import Ideil.UI.RunGit  -- the gutter's Revert hunk
import Ideil.UI.MenuTree  -- the `≡` menu
import Ideil.UI.MenuTree
import Ideil.UI.Panel
import Ideil.UI.RunGit

/-!
# Context menus: the reducer side

`openContextMenu s col row` builds the menu for the region under a screen cell (`Layout.hit`), and
opens it as `Overlay.contextMenu`.

* In the text and the gutter, the cursor first moves to the cell (`pressText`), unless the cell is
  inside the selection, which stays.
* An identifier under the cell (`Buffer.wordAt`, not in a comment or string) adds the navigation
  commands.
* A file tree row, a tab, a panel row and the infoview get their own items
  (`Ideil/UI/ContextMenu.lean`). So does the header of a row of the CAD layout.
* `Command.contextMenu` (Shift-F10) opens the menu at the cursor cell.

When the menu is open, `menuKey` takes Up, Down, Home, End, Enter (runs the row) and Esc (closes).
Any other key closes the menu, and is dispatched as usual (`Update.dispatchKey`). `menuMouse` takes
each mouse event except a press outside the box, which closes the menu and then acts as usual. A
left press on a row runs it, and motion over the box (GUI) moves the selection.

The functions that run a `MenuAction` take the command runner (`Command.run`) as an argument.
`Run.lean` imports this file for `RunMenu.handle`, so this file cannot import `Run.lean`.
-/

namespace Ideil.UI

open Ideil.Core Ideil.Term

namespace State

-- `identAt` lives in `RunNav.lean` (`renameCmd` uses it too)

/-- View: Toggle Status Bar Visibility. This shows or hides the status bar
(`LayoutPrefs.statusBar`). The UI config saves the choice as `statusBarVisible`. The scroll stays
where it was (clamped to the rows that the editor now has). A layout change of VS Code also leaves
the scroll of the editor. When the status bar is hidden, each Lean tab shows its check state
(`TabCheck`). -/
def toggleStatusBar (s : State) : State :=
  let on := !s.prefs.statusBar
  let s := { s with prefs := { s.prefs with statusBar := on } }.clampScroll
  s.withMessage (if on then "Status bar shown" else
    "Status bar hidden: each Lean tab shows its check state (View > Status Bar shows the bar)")

/-- Opens `items` as a menu that hangs from screen cell (col, row). The hover and completion popups
close.

* The menu goes below the row when there is room, and otherwise above.
* It moves left to stay on the screen.
* Rows that do not fit are removed. -/
def showMenu (s : State) (items : Array MenuItem) (col row : Nat) (from_ : Region) : State :=
  if items.isEmpty then s else
  let rc := Hover.place ⟨0, 0, s.cols, s.rows⟩ col row (ContextMenu.width items) items.size
  if rc.isEmpty then s else
  -- every item is kept; a box shorter than the items scrolls (`ContextMenu.scroll`)
  { s with overlay := some (.contextMenu { items, rect := rc, «from» := from_ }),
           hover? := none, completion? := none, mouseRest? := none, chord? := none, drag := none }

/-- Opens `items` as a context menu at screen cell (col, row), opened on region `from_`, with the
placement of `showMenu`. This is the entry point for menus that do not belong to a region: the
command bar box and the quick pick. -/
def openMenuWith (s : State) (items : Array MenuItem) (col row : Nat) (from_ : Region) : State :=
  s.showMenu items col row from_

/-- The text menu at buffer position `p`, shown as it hangs from screen cell (col, row). -/
def textMenu (s : State) (p : Option Pos) (col row : Nat) (r : Region) : State :=
  let ident := match p with | some p => s.identAt p | none => false
  -- a read-only tab has no engine, so no identifier commands
  s.showMenu (ContextMenu.forText s.selection?.isSome (ident && !s.readOnly) s.isGui (!s.readOnly)
    (quickFix := s.hasCodeActions) (markdown := s.cur.lang == .markdown && !s.cur.kind.isMarkdown)
    (reveal := s.cur.lang == .lean && s.cur.kind == .text && s.blueprint.detected)
    (cad := s.isGui && s.cur.lang == .lean && s.cur.kind == .text &&
      s.cur.buf.lines.any Cad.lineHasCad)) col row r

/-- What the menu of row `i` says of its feature: whether it is switched off, and whether the
picture shows the part up to it. `none` for a row that is no feature. -/
def rowFeature? (s : State) (i : Nat) : Option (Bool × Bool) := do
  let r ← s.cur.fold.rows[i]?
  let p ← s.cadPane? s.cur.doc.path
  let f ← (← p.parts.list?).features.find? (·.name == r.key)
  return (f.suppressed, p.parts.upTo? == some f.decl)

/-- The menu of the header under the cell (`col`, `row`) (`textRow`: the screen row drawn under the
pointer), or `none` when there is none. The row is selected first, and it does not open. -/
def rowMenu? (s : State) (col row textRow : Nat) : Option State := do
  let r := textRow - min textRow (layout s).text.y
  let (i, .header _) ← s.rowPartAt? r | none
  let s := { s.selectRow i with focus := .editor }
  let isOpen := (s.cur.fold.rows[i]?.map (·.isOpen)).getD false
  return s.showMenu (ContextMenu.forRow isOpen s.isGui (s.rowFeature? i)) col row .text

/-- A right press (or Shift-F10) at screen cell (col, row): the menu for the region there. Nothing
opens where there is nothing to offer (the status bar, the message line, borders). In the text,
`textRow` is the row drawn under the pointer (`State.textRowOf`, by default the cell's own
row). -/
def openContextMenu (s : State) (col row : Nat) (textRow : Option Nat := none) : State :=
  let l := layout s
  match l.hit col row with
  | some .text | some .gutter =>
    if s.cur.kind.isCad then
      { s with focus := .editor }.showMenu
        (ContextMenu.forCad (s.cur.cad.sel.pointed.isSome || !s.cur.cad.sel.picked.isEmpty) s.isGui
          s.cur.cad.shownLoft? (s.cur.cad.shownScene?.any fun (sc : Cad.SceneData) =>
            !sc.scene.bodies.isEmpty))
        col row .text
    else
    -- (the scroll bar beside the rows is part of none)
    if s.asRows && (s.scrollbarAt col row).isSome then s else
    if let some s := s.rowMenu? col row (textRow.getD row) then s else
    let r := (l.hit col row).getD .text
    let tcol := if r == .gutter then l.text.x else col
    let trow := textRow.getD row
    let p? := s.bufPosAt tcol trow
    let inside := match p?, s.selection? with
      | some p, some (a, b) => a ≤ p && p < b
      | _, _ => false
    if inside then { s with focus := .editor }.textMenu p? col row r else
    let s := s.pressText { kind := .press, button := .left, col := tcol, row := trow } tcol
    let s := { s with drag := none }
    s.textMenu (if p?.isSome then some s.buf.cur else none) col row r
  | some .sidebar =>
    let i := s.tree.scroll + (row - l.sidebar.y)
    let s := { s with focus := .sidebar }
    match s.tree.rows[i]? with
    | some tr => { s with tree := { s.tree with sel := i } }.showMenu
        (ContextMenu.forTree tr.path tr.node.isDir s.isGui) col row .sidebar
    -- New File… / New Folder…
    | none => s.showMenu (ContextMenu.forTreeEmpty s.isGui s.tree.root) col row .sidebar
  | some .tabBar =>
    match s.tabAt l.tabBar.x col with
    | some (i, _) =>
      let items :=
        ContextMenu.forTab i (i == s.active) s.isGui (!((s.docs[i]?.map (·.readOnly)).getD false))
        (markdown := (s.docs[i]?.map fun d => d.lang == .markdown && !d.kind.isMarkdown).getD false)
        -- the file rows for a tab with a file
        (path := s.docs[i]?.bind fun d => if d.kind == .text && !d.untitled &&
          !d.doc.path.toString.isEmpty then some (s.absPath d.doc.path) else none)
      -- a diff tab's menu is Close only
      let items := if (s.docs[i]?.map fun d => d.kind.isDiff).getD false then
        items.extract 0 1 else items
      let items := if (s.docs[i]?.map (·.kind.isWeb)).getD false then
        ContextMenu.forWebTab i (i == s.active) s.isGui else items
      s.showMenu items col row .tabBar
    | none => s
  | some .panel =>
    let row? := match s.panel.listPos with
      | some (_, sc) =>
        let k := sc + (row - l.panel.y - 1)
        if k < s.panelListSize then some k else none
      | none => none
    let s := match row? with
      | some k => { s with panel := s.panelSelect k s.panelListSize s.panelBody, focus := .panel }
      | none => { s with focus := .panel }
    s.showMenu
      (if s.panel.tab ==
        .terminal then
        ContextMenu.forTerminal s.isGui (Terminal.selRange s.term).isSome else
          ContextMenu.forPanel row?)
      col row .panel  -- Kill Shell on the terminal tab
  -- the panel header: its own rows, then the panel's tabs as the status bar's menu lists them (the
  -- mouse path to the other tabs while the status bar is hidden)
  | some .panelHeader =>
    let own := if s.panel.tab == .terminal then
        ContextMenu.forTerminal s.isGui (Terminal.selRange s.term).isSome
      else ContextMenu.forPanel none
    s.showMenu (MenuItem.group own (ContextMenu.forStatusPanel s.isGui))
      col row .panelHeader
  | some .infoview => s.showMenu (ContextMenu.forInfoview s.isGui) col row .infoview
  -- the command bar's centre box: Command Palette… / Go to File… / Symbol… / Line…
  | some .commandBar =>
    if l.barHit? col row == some .centre then
      s.openMenuWith (ContextMenu.forBar s.isGui) col row .commandBar else s
  -- the status bar: the panel's tabs and the key reference
  -- with the bar (and its `≡`) hidden, the menu's first row opens the menu tree
  | some .status =>
    s.showMenu
      (ContextMenu.forStatusPanel s.isGui
        (if l.commandBar.isEmpty then some (col, row) else none)) col row .status
  | _ => s

/-- Shift-F10: the menu of the focused pane. It opens at the cursor (editor), the selected row
(tree, panel), or the first row of the pane (infoview). -/
def openContextMenuAtCursor (s : State) : State :=
  let l := layout s
  match s.focus with
  | .sidebar =>
    if l.sidebar.isEmpty then s else
    let row := l.sidebar.y + (s.tree.sel - min s.tree.sel s.tree.scroll)
    s.openContextMenu (l.sidebar.x + 2) (min row (l.sidebar.y + l.sidebar.h - 1))
  | .panel =>
    if l.panel.isEmpty then s else
    match s.panel.listPos with
    | some (sel, sc) =>
      if s.panelListSize == 0 || sel < sc then s.openContextMenu (l.panel.x + 2) l.panel.y else
      s.openContextMenu (l.panel.x + 2) (min (l.panel.y + 1 + sel - sc) (l.panel.y + l.panel.h - 1))
    | none => s.openContextMenu (l.panel.x + 2) l.panel.y
  | .infoview =>
    if l.infoview.isEmpty then s else s.openContextMenu (l.infoview.x + 2) l.infoview.y
  | .editor =>
    let p := s.buf.cur
    let t := l.text
    match s.editorCellOff? t.h p with
    | none => s.textMenu (some p) t.x t.y .text
    | some (cx, ry) => s.textMenu (some p) (t.x + min cx (t.w - min t.w 1)) (t.y + ry) .text

/-- Puts `p` on the clipboard (the internal clipboard and the platform clipboard). -/
def copyPathText (s : State) (p : System.FilePath) : State × Array Cmd :=
  let t := (s.absPath p).toString
  ({ s with clipboard := t, message := s!"Copied {t}" }, #[.setClipboard t])

/-- Closes each tab except `i` (which becomes active). Tabs with unsaved changes stay open. -/
def closeOthers (s : State) (i : Nat) : State × Array Cmd :=
  if i ≥ s.docs.size then (s, #[]) else
  let keep := s.docs.zipIdx.filter fun (d, j) => j == i || (d.doc.dirty && !d.readOnly)
  let active := (keep.findIdx? (·.2 == i)).getD 0
  let kept := keep.size - 1
  let message := if kept == 0 then "" else
    s!"{kept} tab{if kept == 1 then "" else "s"} with unsaved changes kept open"
  let s' := { s with docs := keep.map (·.1), active, mode := .normal, message, focus := .editor }
  (s', if i != s.active then #[.docSwitched] else #[])

/-- Closes the tabs that `drop` selects, except the unsaved tabs. Those stay, with a message, as in
`closeOthers`. The active tab stays active when it is kept. Otherwise, the nearest kept tab becomes
active. -/
def closeWhere (s : State) (drop : Nat → EditorDoc → Bool) : State × Array Cmd :=
  let keep := s.docs.zipIdx.filter fun (d, j) => !drop j d || (d.doc.dirty && !d.readOnly)
  if keep.size == s.docs.size then (s, #[]) else
  -- everything closed: as closing the last tab (`closeTabNow`)
  if keep.isEmpty then { s with docs := #[s.cur], active := 0, mode := .normal }.closeTabNow 0 else
  let active :=
    (keep.findIdx? (·.2 == s.active)).getD ((keep.findIdx? (·.2 > s.active)).getD (keep.size - 1))
  let kept := (keep.filter fun (d, j) => drop j d).size
  let message := if kept == 0 then "" else
    s!"{kept} tab{if kept == 1 then "" else "s"} with unsaved changes kept open"
  let switched := keep[active]?.map (·.2) != some s.active
  ({ s with docs := keep.map (·.1), active, mode := .normal, message },
    if switched then #[.docSwitched] else #[])

/-- Hides the bottom panel. -/
def hidePanel (s : State) : State × Array Cmd :=
  ({ s with build := { s.build with visible := false } }.normalizeFocus, #[])

/-! ### The hunk menu of the gutter (the apply step is `RunMouse.hunkTreeMsg`) -/

/-- `Show diff` on buffer `line`: the summary of the hunk. -/
def hunkShowMsg (s : State) (line : Nat) : State :=
  match s.cur.gitHunks with
  | some hs =>
    match Git.hunkAt hs line s.buf.lineCount with
    | some i => s.withMessage (Git.hunkSummary hs i)
    | none => s.withMessage "No git hunk on this line"
  | none => s.withMessage "No git information for this file yet"

/-- `Revert hunk` on buffer `line`: asks for the HEAD text. The marks are for the saved text, so
IDEiL refuses this on a dirty tab. -/
def hunkRevertAsk (s : State) (line : Nat) : State × Array Cmd :=
  if s.dirty then s.say "Revert hunk: save the file first (the marks are for the saved text)" else
  match s.gitRoot? with
  | .error e => s.say e
  | .ok root =>
    let p := s.absPath s.doc.path
    ({ s with revertHunk? := some (p, line), message := "Reading HEAD…" }, #[.io (.gitShow root p)])

/-!
### The `≡` menu (the menu tree as a context menu with two levels), and the tabs of the panel menu
-/

/-- The `≡` button: the menu names, which hang from the bar cell. A row opens its menu next to it
(`openSubmenu`). -/
def openMenuBar (s : State) (col row : Nat) : State :=
  s.showMenu (MenuTree.topItems s.isGui) col row .commandBar

/-- The box of the rows of menu `name`, next to row `i` of the parent. It goes to the right of the
parent, or to its left when the right side goes off the screen. Its first row is on the row of the
parent when the rows fit below. Otherwise, it moves up (or is clipped) so that the rows fit the
screen. -/
def submenuRect (s : State) (parent : Rect) (i : Nat) (items : Array MenuItem) : Rect :=
  let w := min (ContextMenu.width items) (s.cols - min s.cols 1)
  let h := min items.size s.rows
  let x := if parent.x + parent.w + w ≤ s.cols then
    parent.x + parent.w else parent.x - min parent.x w
  let y := min (parent.y + i) (s.rows - h)
  ⟨x, y, w, h⟩

/-- Opens menu `name` (`MenuTree.items`) as the submenu of row `i` of the open menu `m`. That menu
becomes the parent level, which stays drawn with its row selected. -/
def openSubmenu (s : State) (m : ContextMenu) (i : Nat) (name : String) : State :=
  let parentM := (m.toParent?.getD m)  -- from a sibling submenu: the same parent, another row
  let items := MenuTree.items s.isGui name
  if items.isEmpty then s else
  let rc := s.submenuRect parentM.rect i items
  if rc.isEmpty then s else
  let parent : MenuParent := { items := parentM.items, rect := parentM.rect, sel := i }
  -- every item is kept; a box shorter than the items scrolls
  let sub : ContextMenu := { items, rect := rc, «from» := m.«from», parent? := some parent }
  { s with overlay := some (.contextMenu sub) }

/-- Goes back from a submenu to its parent level (`none` for a menu with one level). -/
def menuBack? (s : State) (m : ContextMenu) : Option State :=
  m.toParent?.map fun p => { s with overlay := some (.contextMenu p) }

/-- The submenu of row `j` of the parent (clamped). A row that is not a submenu stays selected on
the parent level. -/
def menuSibling (s : State) (m : ContextMenu) (j : Int) : State :=
  match m.toParent? with
  | none => s
  | some p =>
    let j := Int.toNat (max 0 (min j (Int.ofNat (p.items.size - 1))))
    let a? : Option MenuAction := (p.items[j]?).map (·.action)
    match a? with
    | some (.submenu n) => s.openSubmenu m j n
    | _ => { s with overlay := some (.contextMenu { p with sel := j }) }

/-- Shows panel tab `t` from the menu of the status bar (`run` is `Command.run`). The terminal, the
scratchpad and the problems open through their commands (if they are not already shown). The other
tabs open by a switch of the tab. -/
def showPanelTab (run : Command → State → State × Array Cmd) (s : State) (t : PanelTab) :
    State × Array Cmd :=
  if s.build.visible && s.panel.tab == t && !(layout s).panel.isEmpty then
    ({ s with focus := .panel }, #[]) else
  match t with
  | .terminal => run .toggleTerminal s
  | .scratch => run .scratchpad s
  | .problems => run .problems s
  | _ =>
    let s :=
      { s with build := { s.build with visible := true }, panel := { s.panel with tab := t } }
    if (layout s).panel.h ≤ 1 then s.say s.panelTooSmallMsg
    else ({ s with focus := .panel }, #[])

/-- Runs the action of a menu row (`run` is `Command.run`). -/
def runMenuAction (run : Command → State → State × Array Cmd) (s : State) (a : MenuAction) :
    State × Array Cmd :=
  match a with
  | .command c => run c s
  | .openPath p =>
    match s.tree.rowOf? p with
    | some i => (s.setTreeSel i).treeActivate
    | none => s.openPath p
  | .revealPath p =>
    let (s', cs) := { s with focus := .sidebar }.withTree (s.tree.expandPath p s.treeHeight)
    (s', cs)
  | .copyPath p => s.copyPathText p
  | .closeTab i => s.closeTab i
  | .closeOthers i => s.closeOthers i
  | .closeRight i => s.closeWhere fun j _ => j > i
  | .closeSaved => s.closeWhere fun _ d => !d.doc.dirty
  | .closeAll => s.closeWhere fun _ _ => true
  | .saveTab i =>
    let (s1, c1) := s.switchTab i
    let (s2, c2) := run .save s1
    (s2, c1 ++ c2)
  | .panelJump i =>
    let (s', cs) := match s.panel.tab with
      | .problems => s.problemJump i
      | .references => s.referenceJump i
      | .search => s.searchJump i
      | .audit => s.auditJump i
      | .sorries => s.sorryJump i
      | .build | .terminal | .scratch => (s, #[])
    ({ s' with focus := .editor }, cs)
  | .panelClear => s.hidePanel
  | .previewTab i side =>
    let (s1, c1) := s.switchTab i
    let (s2, c2) := run (if side then .mdPreviewSide else .mdPreview) s1
    (s2, c1 ++ c2)
  | .dismiss => (s, #[])
  | .openFolder p => s.setWorkspace p  -- the tree's Open as Workspace
  | .forgetMru k => s.forgetMruReopen k
  | .openToSide i | .moveTabToOther i =>  -- the tab first, then the command
    let (s1, c1) := s.switchTab i
    let (s2, c2) := run (if a == .openToSide i then .openToSide else .moveTabToOther) s1
    (s2, c1 ++ c2)
  | .tabThen i c =>
    let (s1, c1) := s.switchTab i
    let (s2, c2) := run c s1
    (s2, c1 ++ c2)
  | .treeNew dir isDir => (s.treeNewPrompt dir isDir, #[])
  | .treeRename p => (s.treeRenamePrompt p, #[])
  | .treeDelete p => (s.treeDeleteDialog p ((s.tree.node? p).map (·.isDir) |>.getD false), #[])
  | .hunkShow line => (s.hunkShowMsg line, #[])
  | .hunkRevert line => s.hunkRevertAsk line
  | .submenu _ => (s, #[])  -- opened by `menuKey` / `menuMouse` while the menu is still up
  | .panelTab t => s.showPanelTab run t
  -- the status menu's `Menu ▸`: the `≡` menu tree hanging from the pressed cell
  | .menuTree c r => (s.openMenuBar c r, #[])

/-- Closes the context menu (nothing else changes). -/
def closeMenu (s : State) : State :=
  match s.overlay with
  | some (.contextMenu _) => { s with overlay := none }
  | _ => s

/-- Runs the action of a row of the open menu `m`. A command picked in the `≡` menu tree is recorded
in the recently used list of the palette. The `menuCommand` of the macOS menu bar does the same.
Such a row is in a submenu, because only `MenuTree` menus have a parent level. Context-menu rows are
not recorded. `recordCommand` itself skips `Command.noMru` (palette, quit). -/
def runMenuItem (run : Command → State → State × Array Cmd) (s : State) (m : ContextMenu)
    (a : MenuAction) : State × Array Cmd :=
  match a with
  | .command c => if m.parent?.isSome then s.recordThen c true (run c) else run c s
  | a => s.runMenuAction run a

/-- The keys when the menu `m` is open. `none` means that the key closes the menu and acts as usual.
-/
def menuKey (run : Command → State → State × Array Cmd) (s : State) (m : ContextMenu) (k : Key)
    (mods : Mods) : Option (State × Array Cmd) :=
  let put (m : ContextMenu) := some ({ s with overlay := some (.contextMenu m) }, #[])
  if mods.ctrl || mods.alt then none else
  -- the selected row's submenu, if it is one
  let a? : Option MenuAction := m.selected?.map (·.action)
  let sub? : Option String := match a? with | some (.submenu n) => some n | _ => none
  match k with
  | .up => put (m.move (-1))
  | .down => put (m.move 1)
  | .home | .pageUp => put (m.select 0)
  | .endKey | .pageDown => put (m.select (m.items.size - 1))  -- the window follows
  | .esc => some ({ s with overlay := none }, #[])
  | .enter =>
    match sub? with
    | some n => some (s.openSubmenu m m.sel n, #[])
    | none =>
    let s := { s with overlay := none }
    match m.selected? with
    | some it => some (s.runMenuItem run m it.action)
    | none => some (s, #[])
  -- Right opens the row's submenu, or the next menu of the bar; Left goes back to the
  -- parent level (the previous menu from a submenu's parent row); both are swallowed on the `≡`
  -- menu
  | .right =>
    match sub?, m.parent? with
    | some n, _ => some (s.openSubmenu m m.sel n, #[])
    | none, some p => some (s.menuSibling m (Int.ofNat p.sel + 1), #[])
    | none, none => if m.«from» == .commandBar then some (s, #[]) else none
  | .left =>
    match m.parent? with
    | some _ => (s.menuBack? m).map (·, #[])
    | none => if m.«from» == .commandBar then some (s, #[]) else none
  | _ => none

/-- Mouse events when a menu is open. The value is `none` only for a press outside the box: the
caller closes the menu and handles the press as usual.

* A left press on a row runs it.
* Motion (GUI) and any other press over a row select it.
* The menu takes all other events. -/
def menuMouse (run : Command → State → State × Array Cmd) (s : State) (ms : Mouse) :
    Option (State × Array Cmd) :=
  match s.overlay with
  | some (.contextMenu m) =>
    let row? := m.rowAt ms.col ms.row
    let inside := m.rect.contains ms.col ms.row
    -- the parent level of a submenu: a press (or the GUI's motion) on another of its
    -- rows opens that row's submenu; the `≡` button closes its own menu
    let prow? := m.parentRowAt ms.col ms.row
    let onBar := m.«from» == .commandBar && (layout s).barHit? ms.col ms.row == some .menu
    let put (m : ContextMenu) : Option (State × Array Cmd) :=
      some ({ s with overlay := some (.contextMenu m) }, #[])
    match ms.kind with
    | .press =>
      if onBar then some ({ s with overlay := none }, #[]) else
      if let some j := prow? then some (s.menuSibling m (Int.ofNat j), #[]) else
      if !inside then none else
      -- a press on the `▲` / `▼` row of a scrolling menu scrolls it by one
      if let some down := m.indicatorAt ms.col ms.row then
        put (m.scrollBy (if down then 1 else -1)) else
      match row? with
      | some i =>
        if ms.button == .left then
          match m.items[i]? with
          | some it =>
            match it.action with
            | .submenu n => some (s.openSubmenu m i n, #[])
            | a => some ({ s with overlay := none }.runMenuItem run m a)
          | none => some (s, #[])
        else some ({ s with overlay := some (.contextMenu { m with sel := i }) }, #[])
      | none => some (s, #[])
    | .drag =>
      match row?, prow? with
      | some i, _ => some ({ s with overlay := some (.contextMenu { m with sel := i }) }, #[])
      | none, some j =>
        if (m.parent?.map (·.sel)) == some j then
          some (s, #[]) else some (s.menuSibling m (Int.ofNat j), #[])
      | none, none => some (s, #[])
    -- the wheel scrolls a menu taller than its box
    | .wheelUp | .wheelDown =>
      if !inside then some (s, #[]) else
      -- rows of the pixel menu (a terminal: one row a notch, as before)
      let (d, s) := s.wheelRows .menu ms (s.wheelUnit (some Wheel.menuRowPt) Wheel.notchU)
      some ({ s with overlay := some (.contextMenu (m.scrollBy d)) }, #[])
    | _ => some (s, #[])
  | _ => none

end State

namespace RunMenu

/-- The commands of the menus (the context menu, Close Other Tabs, the Manage menu and similar
commands), or `none` for the other commands. -/
def handle (c : Command) (s : State) : Option (State × Array Cmd) :=
  match c with
  | .contextMenu =>
    let s' := s.openContextMenuAtCursor
    some (if s'.overlay.isSome then s' else s'.withMessage "No context menu here", #[])
  | .closeOtherTabs => some (s.closeOthers s.active)
  -- beside the gear (the activity bar's bottom-left), opening upwards
  | .manageMenu =>
    let l := layout s
    some
      (s.openMenuWith (ContextMenu.forManage s.isGui) 0 (l.message.y - min l.message.y 1) .sidebar,
        #[])
  | .copyPath =>
    some (if s.doc.path.toString.isEmpty then s.say "No file path"
      else s.copyPathText s.doc.path)
  -- View: Toggle Scrollbars (the GUI's chrome part; the terminal draws none)
  | .toggleScrollbars =>
    if !s.isGui then
      some (s.say "Scrollbars are drawn in the GUI only (the terminal scrolls with the wheel)") else
    let on := !s.prefs.chrome.scrollbars
    some ({ s with prefs := { s.prefs with chrome := { s.prefs.chrome with scrollbars := on } },
                   message := if on then "Scrollbars on" else "Scrollbars off" }, #[.redraw])
  -- View: Toggle Status Bar Visibility (both front ends; the setting is saved)
  | .toggleStatusBar => some (s.toggleStatusBar, #[.redraw])
  | _ => none

end RunMenu

end Ideil.UI
