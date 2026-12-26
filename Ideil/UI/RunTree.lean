/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.RunCore
import Ideil.UI.RunEol  -- a restored recovery copy gives the tab its end-of-line sequence
import Ideil.UI.Chrome  -- the OUTLINE section under the tree (the wheel's deepest position)
import Ideil.UI.Chrome
import Ideil.UI.FileTree

/-!
# Sidebar file tree and quick open: the reducer side

This module has these parts:

* the keys and the mouse in the focused sidebar;
* the `.app` answers of the jobs of the shell (`dirLoaded`, `treeScanned`);
* the file candidates of quick open;
* the sidebar commands (`revealInSidebar`, `refreshTree`, F6 reveal, width).

`RunTree.handle` goes before `RunCore.handle` in `Command.handlers`.
-/

namespace Ideil.UI

open Ideil.Core Ideil.Term

namespace State

/-- A document path as the tree sees it (absolute, normalized). -/
def absPath (s : State) (p : System.FilePath) : System.FilePath := Path.absOf p s.tree.cwd

/-- The rows that the sidebar shows (a large window when the sidebar is hidden). -/
def treeHeight (s : State) : Nat :=
  let h := (layout s).sidebar.h
  if h == 0 then 1000 else h

/-- The jobs that list the directories `ps`. -/
def listCmds (ps : Array System.FilePath) : Array Cmd := ps.map fun p => .io (.listDir p)

/-- `s` with the tree of `r`, and the jobs that list the directories that it still must have. -/
def withTree (s : State) (r : FileTree × Array System.FilePath) : State × Array Cmd :=
  ({ s with tree := r.1 }, listCmds r.2)

/-- A visible sidebar whose root was never listed asks for it (this runs after each event). It
reveals the active file after the listings arrive. -/
def treeKick (s : State) : State × Array Cmd :=
  if s.tree.root.toString.isEmpty || s.tree.rootNode.children.isSome ||
    s.tree.pending.contains s.tree.root || (layout s).sidebar.w == 0 then (s, #[])
  else
    let (t, ls) := s.tree.request s.tree.root
    s.withTree ({ t with revealing := some (s.absPath s.doc.path) }, ls)

/-- Opens `p` in a tab, or focuses the tab that already shows it. The focus goes to the editor. -/
def openPath (s : State) (p : System.FilePath) : State × Array Cmd :=
  let p := s.absPath p
  -- a file open in the other group focuses that group
  let (s, c0) := s.toGroupWith fun d => s.absPath d.doc.path == p
  match s.docs.findIdx? (fun d => s.absPath d.doc.path == p) with
  | some i =>
    if i == s.active then
      ({ s with focus := .editor }, c0) else let (a, b) := s.switchTab i; (a, c0 ++ b)
  | none => (s, #[.openFile p])

/-- Selects the row of the active document, and expands (and lists) its ancestors. -/
def revealActive (s : State) : State × Array Cmd :=
  if s.tree.root.toString.isEmpty then (s, #[]) else
  let (s, c0) := s.treeKick
  let (s, c1) := s.withTree (s.tree.expandPath (s.absPath s.doc.path) s.treeHeight)
  (s, c0 ++ c1)

/-- `s` with tree row `i` selected and scrolled into view. -/
def setTreeSel (s : State) (i : Nat) : State :=
  { s with tree := { s.tree with sel := i }.fixScroll s.treeHeight }

/-- Enter (`right = false`) or Right on the selected row. A directory expands (Enter toggles), and a
file opens. -/
def treeActivate (s : State) (right : Bool := false) : State × Array Cmd :=
  match s.tree.rows[s.tree.sel]? with
  | none => (s, #[])
  | some r =>
    if r.node.isDir then
      if right && r.node.expanded then
        -- already open: Right moves to the first child
        if (r.node.children.getD #[]).isEmpty then
          (s, #[]) else (s.setTreeSel (s.tree.sel + 1), #[])
      else s.withTree (s.tree.toggle s.tree.sel)
    else s.openPath r.path

/-- Left: collapses an expanded directory, or otherwise goes to the parent row. -/
def treeLeft (s : State) : State × Array Cmd :=
  match s.tree.rows[s.tree.sel]? with
  | none => (s, #[])
  | some r =>
    if r.node.isDir && r.node.expanded && r.depth > 0 then
      ({ s with tree := (s.tree.collapse r.path).fixScroll s.treeHeight }, #[])
    else match s.tree.parentOf s.tree.sel with
      | some j => (s.setTreeSel j, #[])
      | none => (s, #[])

/-- The keys when the sidebar has the focus. `none` means that the key goes on to `paneKey` (Esc
goes back to the editor, and Ctrl-* and F-keys keep their meaning). -/
def treeKey (s : State) (k : Key) : Option (State × Array Cmd) :=
  if s.focus != .sidebar then none else
  let n := s.tree.rows.size
  let pg := max 1 (s.treeHeight - 1)
  let to (i : Int) : Option (State × Array Cmd) := some (s.setTreeSel (Int.toNat (max 0 i)), #[])
  let sel : Int := Int.ofNat s.tree.sel
  match k with
  | .enter => some s.treeActivate
  | .right => some (s.treeActivate true)
  | .left => some s.treeLeft
  | .up => to (sel - 1)
  | .down => to (sel + 1)
  | .pageUp => to (sel - Int.ofNat pg)
  | .pageDown => to (sel + Int.ofNat pg)
  | .home | .ctrlHome => to 0
  | .endKey | .ctrlEnd => to (Int.ofNat n)
  | .char c =>
    match s.tree.nextStartingWith c with
    | some i => some (s.setTreeSel i, #[])
    | none => some (s, #[])
  | _ => none

/-- The view of the tree in points with pixel chrome, `(top, bottom)`. It goes from under the title
of the side bar to the bottom of the side bar card, less the OUTLINE section. The value is `none`
without pixel geometry. -/
def treeView (s : State) (l : Layout := layout s) : Option (Nat × Nat) := do
  let p ← l.px
  let orc := Chrome.outlineRect s l
  let outl := if orc.isEmpty then 0 else FileTree.headerPt + (orc.h - 1) * VsM.rowH
  let top := p.sidebar.y + 1 + VsM.paneTitleH
  let bottom := p.sidebar.y + p.sidebar.h - min (p.sidebar.y + p.sidebar.h) 1
  -- the OUTLINE section's height in points, when its sash set one
  if let some t := s.outlineTopPt? l then return (top, max top t)
  return (top, max top (bottom - min bottom outl))

/-- The deepest position of the tree with pixel chrome, as `(row, points into it)`. At that
position, the last row is at the bottom of the view of the tree (`treeView`), as the tree of VS Code
ends. The value is `none` without pixel geometry. -/
def treeDeepest (s : State) (l : Layout := layout s) : Option (Nat × Nat) := do
  let (top, bottom) ← s.treeView l
  let rs := s.tree.rows
  return RowScroll.maxOf (FileTree.rowPt rs) rs.size (bottom - top)

/-- The mouse over the sidebar. A left press on a row selects it and acts as Enter does (directories
toggle, files open). The wheel scrolls the rows. `none` means that the event is not for the tree
(the border drag and the other panes stay with `mouseEvent`). -/
def treeMouse (s : State) (m : Mouse) : Option (State × Array Cmd) :=
  if s.mode != .normal || s.overlay.isSome then none else
  let l := layout s
  match l.hit m.col m.row with
  | some .sidebar =>
    match m.kind with
    | .press =>
      if m.button != .left then none else
      -- the drawn row (the row shown in part under the last whole one: `Mouse.nextRow`)
      let i := s.tree.scroll + (m.row - l.sidebar.y) + m.nextRow
      let s := { s with focus := .sidebar }
      -- no folder open: the first row's `[Open Folder…]`
      if s.tree.root.toString.isEmpty && m.row == l.sidebar.y &&
          m.col < l.sidebar.x + 1 + FileTree.openFolderButton.length then
        -- (as `openFolderPick`, starting in the folder IDEiL was started in)
        some
          (s,
            #[.io
              (.pickPath .folder (if s.tree.cwd.toString.isEmpty then "/" else s.tree.cwd))]) else
      if i < s.tree.rows.size then
        let (s', cs) := { s with tree := { s.tree with sel := i } }.treeActivate
        -- a single press on a file opens it with the focus kept in the tree (VS
        -- Code); a double press (its second press) moves the focus to the editor
        match s.tree.rows[i]? with
        | some r =>
          if r.node.isDir || m.clicks != 1 then some ({ s' with treeFocusFor := none }, cs) else
          some
            ({ s' with focus := .sidebar,
                       treeFocusFor := if cs.isEmpty then none else some (s.absPath r.path) }, cs)
        | none => some (s', cs)
      else some (s, #[])
    | .wheelUp | .wheelDown =>
      let rs := s.tree.rows
      let n := rs.size
      let mx := n - min n l.sidebar.h
      -- with pixel chrome by points over the rows' heights (VS Code's tree scrolls by pixels),
      -- in the terminal by rows
      if s.pxGeom.isSome then
        let (d, s) := s.wheelRows .tree m Wheel.unitsPerPt
        let (mx, mxSub) := (s.treeDeepest l).getD (mx, 0)
        let (scroll, scrollSub) :=
          RowScroll.move (FileTree.rowPt rs) mx s.tree.scroll s.tree.scrollSub d mxSub
        some ({ s with tree := { s.tree with scroll, scrollSub } }, #[]) else
      let (d, s) := s.wheelRows .tree m (s.wheelUnit (some VsM.rowH))
      some ({ s with tree := { s.tree with scroll := wheelTo s.tree.scroll d mx } }, #[])
    | _ => none
  | _ => none

/-! ### Quick open -/

/-- The label of a file in quick open: relative to the tree root when it is inside it. -/
def quickLabel (s : State) (p : System.FilePath) : String := Path.relToOr p s.tree.root

/-- The quick open candidates: the open tabs, then the workspace scan without them. -/
def fileItems (s : State) : Array PickItem := Id.run do
  let tabs := s.docs.zipIdx.map fun (d, i) =>
    let a := s.absPath d.doc.path
    (a, ({ label := s.quickLabel a ++ (if d.doc.dirty then "*" else ""), detail := "open",
           action := .tab i } : PickItem))
  let mut out := tabs.map (·.2)
  for rel in s.scan.getD #[] do
    let p := s.tree.root / rel
    unless tabs.any (·.1 == p) do out := out.push { label := rel, action := .openPath p }
  if s.scanTruncated then
    out := out.push { label := "(workspace scan truncated at 20000 files)" }
  return out

/-- The recent files, newest first (the list of quick open for the empty query). -/
def recentItems (s : State) : Array PickItem :=
  s.recent.map fun p => { label := s.quickLabel p, detail := "recent", action := .openPath p }

/-- Refreshes the file lists of an open quick open (scan answer, F5). -/
def updateQuickFiles (s : State) : State :=
  match s.overlay with
  | some (.quickPick q) =>
    if !q.quickOpen then s else
    let q' :=
      { q with files := s.fileItems, recent := s.recentItems, scanning := s.scanPending }.refresh
    { s with overlay := some (.quickPick q') }
  | _ => s

/-- Starts a workspace scan (with `force`, also when a scan finished already). -/
def requestScan (s : State) (force : Bool := false) : State × Array Cmd :=
  if s.tree.root.toString.isEmpty || s.scanPending || (s.scan.isSome && !force) then (s, #[])
  else ({ s with scanPending := true }, #[.io (.scanWorkspace s.tree.root)])

/-- Ctrl-P: quick open with recent files, the open tabs and the workspace scan. -/
def openQuickOpen (s : State) (query : String := "") : State × Array Cmd :=
  let (s, cs) := s.requestScan
  ((s.openQuickPick .files true query).updateQuickFiles, cs)

/-- F5 in quick open (files mode): scans the workspace again. -/
def quickOpenRescan (s : State) (q : QuickPickState) : State × Array Cmd :=
  if q.effMode != .files then (s, #[]) else
  let (s, cs) := s.requestScan (force := true)
  ((s.withMessage "Rescanning the workspace").updateQuickFiles, cs)

/-! ### Shell answers -/

/-- True if a restore of a text that was read at `readAt?` would lose unsaved changes of the active
tab: the tab holds a change (`EditorDoc.holdsChange`), and its text was read at another place, so no
undo step leads back to it (`restoreRecovery`). -/
def restoreLoses (s : State) (readAt? : Option Ideil.Core.TextOrigin) : Bool :=
  s.doc.readAt.map (·.place) != readAt?.map (·.place) && s.cur.holdsChange

/-- The text of a recovery copy as lines and line ends for the active tab (`view`: its final newline
and its sequence, when the copy has them). -/
def recoveryLayout (s : State) (text : String) (view : Option (Bool × Bool)) : Document.Layout :=
  let x := Document.decodeLayout text ((view.map (·.1)).getD s.doc.finalNewline)
  { x with crlf := (view.map (·.2)).getD (Document.copyCrlf text s.doc.crlf) }

/-- True if the active tab is that of `p` and its text is that of the copy `b`. Only then is the
copy taken: a save of the file can remove it. -/
def holdsCopy (s : State) (p : System.FilePath) (b : Backup) : Bool :=
  let x := s.recoveryLayout b.text b.view
  s.doc.path == p && s.doc.loadError.isNone && x.agrees s.cur.layout && x.crlf == s.doc.crlf

/-- Restore the copy in one edit, including physical separators. When the copy has no view
metadata, retain the tab's EOF convention where possible and infer the insertion preference
from the copy. Never replace a failed read or a read-only buffer. The tab records the place
`readAt?` of the text of the copy, which workspace trust asks about (`Document.readAt`). When that
is another place, the undo history is removed: an undo would bring the text before back with the
place of the copy. When the copy has the same place and the digest of another text, the tab gets no
digest (`TextOrigin.taken`). When the places differ, a tab with
unsaved changes keeps its text (`restoreLoses`), and the message says what to do first. -/
def restoreRecovery (s : State) (p : System.FilePath) (t : Option String)
    (view : Option (Bool × Bool) := none) (readAt? : Option Ideil.Core.TextOrigin := s.doc.readAt) :
    State × Array Cmd :=
  let name := p.fileName.getD p.toString
  if s.doc.path != p then (s, #[]) else
  match t, s.doc.loadError with
  | none, _ => s.say s!"No recovery copy for {name}"
  | some _, some e =>
    s.say s!"{name} could not be read ({e}), so its tab cannot be saved; its recovery copy \
      is kept"
  | some text, none =>
    let x := s.recoveryLayout text view
    if x.agrees s.cur.layout && x.crlf == s.doc.crlf then
      s.say s!"The recovery copy of {name} matches the buffer"
    else if s.readOnly then s.say State.readOnlyMessage
    else if s.restoreLoses readAt? then
      (s.withMessageShort s!"Not restored: {name} has unsaved changes that Undo could not bring \
        back. Save it or close it without saving, then restore"
        s!"Not restored: save {name} or close it without saving first", #[])
    else
      let nb := Buffer.ofLines x.lines
      match s.tryEdit (fun _ => nb.setCursor (nb.clamp s.buf.cur)) .other
        (some [replaceEnds s.cur x]) with
      | .error why =>
        (s.withMessageShort s!"Not restored: {why}. The recovery copy of {name} is kept"
          s!"Not restored: the copy of {name} is kept", #[])
      | .ok (s', cs) =>
      let here := s.doc.readAt.map (·.place) == readAt?.map (·.place)
      let s' := s'.modifyDoc fun d =>
        { d with undo := if here then d.undo else {},
                 doc := { d.doc with
                   readAt := if here then TextOrigin.taken d.doc.readAt readAt? else readAt? } }
      let undoes := if here then s!", {s'.keyOf .undo} undoes" else ""
      (s'.withMessage s!"Restored {name} from its recovery copy ({s'.keyOf .save} saves{undoes})",
        cs)

/-- `Event.app`: a directory listing for the tree, or the workspace scan for quick open. -/
def appMsg (s : State) (m : AppMsg) : State × Array Cmd :=
  match m with
  | .dirLoaded p es => s.withTree (s.tree.setChildren p es s.treeHeight)
  | .treeScanned ps =>
    ({ s with scan := some ps, scanPending := false,
              scanTruncated := ps.size ≥ 20000 }.updateQuickFiles, #[])
  | .recoveryLoaded p t => s.restoreRecovery p t (readAt? := some { place := Document.nowhere })
  | .recoveryImage p b =>
    s.restoreRecovery p (some b.text) b.view (b.readAt? s.doc.mtime s.doc.readAt)
  | _ => (s, #[])

/-- F5 in the sidebar: lists each expanded directory again. -/
def refreshTree (s : State) : State × Array Cmd := Id.run do
  if s.tree.root.toString.isEmpty then return (s, #[])
  let mut t := s.tree
  let mut ls : Array System.FilePath := #[]
  for d in FileTree.expandedDirs t.rootNode #[] do
    let (t', l) := t.request d
    t := t'
    ls := ls ++ l
  let (s, c) := { s with tree := t, message := "Sidebar refreshed" }.withTree (t, ls)
  let (s, c2) := s.treeKick
  -- quick open's workspace list is scanned again too (files created outside)
  let (s, c3) := if s.scan.isSome then s.requestScan (force := true) else (s, #[])
  return (s, c ++ c2 ++ c3)

/-- Ctrl-Shift-Left or Ctrl-Shift-Right with the sidebar shown: 2 columns, clamped to
`[16, cols / 2]`. -/
def treeWidthBy (s : State) (d : Int) (word : Buffer → Buffer) : State × Array Cmd :=
  if (layout s).sidebar.w == 0 then s.sidebarWidthBy d word else
  let cur := Layout.sidebarWidthFor s.prefs s.cols
  let w := max Layout.minSidebarWidth (min (s.cols / 2) (Int.toNat (Int.ofNat cur + d)))
  ({ s with prefs := { s.prefs with sidebarWidth := w } }.clampScroll, #[.redraw])

end State

namespace RunTree

/-- The sidebar and quick-open commands, or `none` if the command is not of this family. -/
def handle (c : Command) (s : State) : Option (State × Array Cmd) :=
  match c with
  | .quickOpen => some s.openQuickOpen
  | .refreshTree => some s.refreshTree
  | .revealInSidebar =>
    let s' := { s with prefs := { s.prefs with sidebar := true } }
    if (layout s').sidebar.w == 0 then
      some (s.say s!"Sidebar needs at least {Layout.sidebarMinCols} columns (now {s.cols})")
    else
      let (s', cs) := { s' with focus := .sidebar }.revealActive
      some (s', cs.push .redraw)
  | .focusNext | .focusPrev =>
    let s' := s.cycleFocus (c == .focusNext)
    let c0 : Array Cmd := if s'.activeGroup != s.activeGroup then #[.docSwitched] else #[]
    some
      (if s'.focus == .sidebar && s.focus !=
        .sidebar then let (a, b) := s'.revealActive; (a, c0 ++ b) else (s', c0))
  | .sidebarNarrower => some (s.treeWidthBy (-2) (·.wordLeft))
  | .sidebarWider => some (s.treeWidthBy 2 (·.wordRight))
  | _ => none

end RunTree

end Ideil.UI
