/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.RunTree
import Ideil.UI.RunSplit
import Ideil.UI.State.CadLayout
import Ideil.Core.Num
import Ideil.UI.Debounce
import Ideil.UI.FileTree
import Ideil.UI.Panel

/-!
# Session restore for each project, the reducer side

* `Session.ofState s`: what IDEiL will save for the workspace root (`none` without a root). This is
  the text tabs with a path (not untitled, no load error, not outside the root: `roByWorkspace`),
  with their cursors, scroll and editor group. It also has the active tab, the layout and the size
  of the GUI window. IDEiL saves a modified tab by path, and its content comes from disk at the
  restore (the recovery copy keeps the edits). IDEiL never saves diff, theme, Welcome, image and
  preview tabs.
* `State.applySession sess keepActive`: first the layout (the session over the UI config, see
  `applySessionPrefs`). The pane sizes are points, and the cells are derived. Then one `Cmd.openFile
  p (goto := some ⟨line, col⟩)` for each tab that is not already open, with the active tab last.
  `goto` is always set, so the opens are not places in the Back history. A tab that is already open
  keeps its cursor. With `keepActive`, the active tab stays active (it is selected again last).
* `State.sessionKick quitting`: after each event (`State.update`, after `configKick`). A changed
  session is saved 2 s after its last change, or at once when the events carry `.quit` (the save
  goes before the quit). The shell writes synchronously (`App.runCmd`).
* The causes of a save or restore (in the shells): `initialState` restores the session of the root
  itself. `setWorkspace` saves the session of the old root, and asks `.io (.loadSession root)`.
  `AppMsg.sessionLoaded` → `sessionLoadedMsg`. `closeWorkspace` saves first.
  `View: Reopen Session Tabs` applies the restored session again (`sessionRestored?`, otherwise the
  last saved session) for the current root.
* Two editor groups: the session records the group of each tab. At start-up, `splitRestored` builds
  the split again. On a later restore, the first tab of the right group to arrive splits the editor
  (`takeSessionGroup`).

The file format is in `Ideil/UI/SessionText.lean`.
-/

namespace Ideil.UI

open Ideil.Core

/-- The names of `PanelTab` in the session file. -/
def panelTabName : PanelTab → String
  | .build => "build" | .problems => "problems" | .references => "references"
  | .terminal => "terminal" | .search => "search" | .audit => "audit"
  | .scratch => "scratch"
  | .sorries => "sorries"

/-- The `PanelTab` that a session file names (the inverse of `panelTabName`), or `none` for an
unknown name. -/
def panelTabOf? : String → Option PanelTab
  | "build" => some .build | "problems" => some .problems | "references" => some .references
  | "terminal" => some .terminal | "search" => some .search | "audit" => some .audit
  | "scratch" => some .scratch
  | "sorries" => some .sorries
  | _ => none

namespace State

/-- True if the session keeps the tab. -/
def sessionKeeps (d : EditorDoc) : Bool :=
  d.kind == .text && !d.untitled && d.doc.loadError.isNone && !d.doc.path.toString.isEmpty &&
  !d.roByWorkspace

end State

namespace State

/-- The pane sizes that the session saves, in points (the fields of `Session`):

* With pixel chrome, these are the panes' own points. When a size is not known yet, IDEiL uses
  its cells at the cell of the window.
* In the terminal, these are its cells at the cell of the default editor font (`Session.cellW`).
* The height of the panel is saved only when the user chose one. Otherwise, the panel's own rule
  applies.
* The split is saved as the proportions of the groups when they are known, or otherwise as the width
  of its right group. Neither is saved when the split is at half. -/
def sessionPanes (s : State) : Session → Session := fun sess =>
  let p := s.prefs
  match s.pxGeom with
  | some g =>
    let cw := max g.cellW 1
    let ch := max g.cellH 1
    let pos (n : Nat) : Option Nat := (some n).filter (· > 0)
    { sess with
      sidebarPt := (pos p.sidebarPt).getD (p.sidebarWidth * cw / 100)
      infoPt := (pos p.infoPt).getD ((p.infoWidth * cw + 99) / 100)
      panelPt := p.panelRows.map fun r =>
        (pos p.panelPt).getD (Session.panelHead + (r - min r 1) * ch / 100)
      splitRatio := if p.splitWidth == 0 then none else p.splitProp
      outlinePt := (some p.outlinePt).filter (· > 0)
      splitPt := if p.splitWidth == 0 || p.splitProp.isSome then none
        else some ((pos p.splitPt).getD (Layout.splitPtOf p.splitWidth cw)) }
  | none =>
    let l := layout s
    -- the terminal's split as drawn: the left group's cells and the right group's (its border)
    let ratio := if l.splitBorder.isEmpty || p.splitWidth == 0 then none else
      let ew := s.cols - min s.cols (l.sidebar.w + l.infoview.w)
      let left := l.splitBorder.x - min l.splitBorder.x l.sidebar.w
      some (Session.sidebarPtOfCols left, Session.splitPtOfCols (ew - min ew left))
    { sess with
      sidebarPt := some (Session.sidebarPtOfCols p.sidebarWidth)
      infoPt := some (Session.infoPtOfCols p.infoWidth)
      panelPt := p.panelRows.map Session.panelPtOfRows
      splitRatio := ratio
      outlinePt := (some p.outlinePt).filter (· > 0)
      splitPt := if p.splitWidth == 0 || ratio.isSome then none
        else some (Session.splitPtOfCols p.splitWidth) }

end State

/-- The session of `s` (see the module doc), or `none` without a workspace root. While the CAD layout
is on, the panes and the groups are those of the ordinary window, and the session says that the
layout is on. A session that asks for the layout in the terminal, which has none, keeps asking. -/
def Session.ofState (s : State) : Option Session :=
  let c := s.cadLayout
  let s := s.ordinary
  let root := s.tree.root.toString
  if root.isEmpty then none else Id.run do
  let mut tabs : Array SessionTab := #[]
  let mut active := 0
  -- both editor groups' tabs, the focused group's first, each with its group (the focused group
  -- is `activeGroup`'s side)
  for i in [0:s.allDocs.size] do
    let d := s.allDocs[i]!
    unless State.sessionKeeps d do continue
    if i == s.active then active := tabs.size
    let c := d.buf.cursor
    let group :=
      if !s.isSplit then 0 else if i < s.docs.size then s.activeGroup else 1 - s.activeGroup
    tabs := tabs.push { path := (s.absPath d.doc.path).toString, line := c.line, col := c.col,
                        scrollLine := d.scrollLine, group }
  -- an infoview that opened by itself (`infoAuto`) is no choice of the user's: the saved one stays
  let infoview := if s.infoAuto && s.prefs.infoview then
      (s.sessionSaved.bind (·.infoview)).orElse fun _ => s.configSaved.infoview
    else some s.prefs.infoview
  return some <| s.sessionPanes
    { root, tabs, active, sidebar := some s.prefs.sidebar, infoview,
      panelVisible := s.build.visible, panelTab := panelTabName s.panel.tab,
      window := s.pxGeom.map fun g => (g.winW, g.winH)
      cadLayout := c.on || c.want
      cadTextPt := (some c.treePt).filter (· != CadLayout.defaultTreePt) }

namespace State

/-- The layout of the session over the current one. Fields that are not set keep their values.

* The points become the sizes of the panes, and the cells are derived from them. With pixel chrome,
  this uses the cell of the window. In the terminal, it uses the cell of the default editor font. It
  does so also in a GUI whose window is not known yet (read at start, before the first frame).
* IDEiL notes the cell from which they were derived. Thus the first layout at another cell size
  keeps the points, and derives the cells again (`syncPanePts`).
* The cells are clamped as for the UI config.
* A split with proportions comes back with them (the GUI). The terminal, whose split is the width of
  its right group, takes the width of the right group. -/
def applySessionPrefs (s : State) (sess : Session) : State :=
  let s := s.leaveCadLayout
  let p := s.prefs
  let (cw, ch) := match s.pxGeom with
    | some g => (max g.cellW 1, max g.cellH 1)
    | none => (Session.cellW, Session.cellH)
  let cols (pt : Nat) : Nat := (pt * 100 + cw / 2) / cw
  let side (pt : Nat) : Nat := max Layout.minSidebarWidth (clampTo UIConfig.sidebarRange (cols pt))
  let info (pt : Nat) : Nat := max Layout.minInfoWidth (clampTo UIConfig.infoRange (cols pt))
  let rows (pt : Nat) : Nat :=
    clampTo UIConfig.panelRange (1 + (pt - min pt Session.panelHead) * 100 / ch)
  let p := match sess.sidebarPt with
    | some pt => { p with sidebarPt := pt, sidebarWidth := side pt }
    | none => p
  let p := match sess.infoPt with
    | some pt => { p with infoPt := pt, infoWidth := info pt }
    | none => p
  let p := match sess.panelPt with
    | some pt => { p with panelPt := pt, panelRows := some (rows pt) }
    | none => { p with panelPt := 0, panelRows := none }
  -- the right group's points: the saved right group's, or the split width's
  let right := (sess.splitRatio.map (·.2)).orElse fun _ => sess.splitPt
  let prop := if s.pxGeom.isSome then sess.splitRatio else none
  let p := match right with
    | some pt =>
      { p with splitPt := pt, splitWidth := Layout.splitCellsOf pt cw, splitProp := prop }
    | none => { p with splitPt := 0, splitWidth := 0, splitProp := none }
  let s := { s with prefs := { p with sidebar := sess.sidebar.getD p.sidebar,
                                      infoview := sess.infoview.getD p.infoview,
                                      outlinePt := sess.outlinePt.getD 0 },
                    paneCell := (cw, ch),
                    build := { s.build with visible := sess.panelVisible },
                    panel := { s.panel with tab := (panelTabOf? sess.panelTab).getD s.panel.tab } }
  let s := { s with windowWant := sess.window }  -- the GUI shell sizes the window
  let s := { s with cadLayout := { want := sess.cadLayout,
                                   treePt := sess.cadTextPt.getD CadLayout.defaultTreePt } }
  if sess.infoview.isSome then { s with infoAuto := false } else s

/-- The index of the open tab that shows `p` (absolute). -/
def tabOfPath? (s : State) (p : String) : Option Nat :=
  s.docs.findIdx? fun d => d.kind == .text && (s.absPath d.doc.path).toString == p

/-- The layout, then the tabs (see the module doc). With `prefs := false`, the layout does not
change. -/
def applySession (s : State) (sess : Session) (keepActive : Bool) (prefs : Bool := true) :
    State × Array Cmd :=
  let s := if prefs then s.applySessionPrefs sess else s
  let s := { s with sessionScrolls := #[] }
  let goto (t : SessionTab) : Option Pos := some ⟨t.line, t.col⟩
  -- one open per tab not open yet, in order; the active one last
  let act := sess.tabs[sess.active]?
  -- (`keepActive`: the session's active tab opens in its place; the current tab is re-selected)
  let rest :=
    (sess.tabs.toList.zipIdx.filter fun (_, i) => keepActive || i != sess.active).map (·.1)
  let fresh := (rest.filter fun t => (s.tabOfPath? t.path).isNone).toArray
  -- the left group's tabs first, then the right group's (the first of them to
  -- arrive splits the editor, the rest open in that focused group)
  let fresh := fresh.filter (·.group == 0) ++ fresh.filter (·.group == 1)
  let right := (fresh.filter (·.group == 1)).map (·.path) ++
    ((act.filter fun t =>
      t.group == 1 && (s.tabOfPath? t.path).isNone && !keepActive).map (·.path)).toArray
  let scrolls :=
    (fresh ++ (act.filter fun t => (s.tabOfPath? t.path).isNone).toArray).filterMap fun t =>
      if t.scrollLine == 0 then none else some (t.path, t.scrollLine)
  let s := { s with sessionScrolls := scrolls, sessionRight := if s.isSplit then #[] else right }
  let opens : Array Cmd := fresh.map fun t => .openFile ⟨t.path⟩ (goto := goto t)
  -- the Welcome tab gives way to the session's tabs (an inactive one is closed here; the active
  -- one is replaced by the first open, `openDoc`)
  let s := if sess.tabs.isEmpty then s else
    match s.docs.findIdx? (·.kind == .welcome) with
    | some i => if i == s.active then s else (s.closeTabNow i).1
    | none => s
  let last : Array Cmd :=
    if keepActive then
      let d := s.cur
      if State.sessionKeeps d then #[.openFile (s.absPath d.doc.path) (goto := some d.buf.cursor)]
      else #[]
    else match act with
      | some t =>
        match s.tabOfPath? t.path with
        -- already open: switched to with its own cursor
        | some i => #[.openFile ⟨t.path⟩ (goto := some (s.docs[i]!).buf.cursor)]
        | none => #[.openFile ⟨t.path⟩ (goto := goto t)]
      | none => #[]
  -- `keepActive` with nothing to re-select (a Welcome tab): no extra open
  let last := if keepActive && opens.isEmpty then #[] else last
  (s, opens ++ last)

/-- At start-up, the restored tabs in `right` (their paths) make the right editor group, when both
groups are not empty. Otherwise, one group stays. The group of the active tab is focused. -/
def splitRestored (s : State) (right : Array System.FilePath) : State :=
  if right.isEmpty || s.isSplit then s else
  let isR (d : EditorDoc) := right.contains d.doc.path
  let l := s.docs.filter (!isR ·)
  let r := s.docs.filter isR
  if l.isEmpty || r.isEmpty then s else
  let cur := s.cur
  let idx (ds : Array EditorDoc) := (ds.findIdx? (·.doc.path == cur.doc.path)).getD 0
  if isR cur then
    { s with docs := r, active := idx r, other? := some { docs := l, active := 0 },
             activeGroup := 1 }
  else
    { s with docs := l, active := idx l, other? := some { docs := r, active := 0 },
             activeGroup := 0 }

/-- The shell opened `p` (absolute, now the active tab). The first restored tab of the right group
to arrive moves to a new right group, which is focused, so the other tabs open there. -/
def takeSessionGroup (s : State) (p : String) : State :=
  if s.sessionRight.isEmpty || !s.sessionRight.contains p then s else
  let s := { s with sessionRight := s.sessionRight.erase p }
  if s.isSplit then s else (s.moveTabToOther s.active).1

/-- The `openFile` of the shell for `p` (absolute) uses the scroll line of a restored tab. -/
def takeSessionScroll (s : State) (p : String) : State :=
  match s.sessionScrolls.findIdx? (·.1 == p) with
  | none => s
  | some i =>
    let n := s.sessionScrolls[i]!.2
    let s := { s with sessionScrolls := s.sessionScrolls.eraseIdx! i }
    s.modifyDoc fun d => { d with scrollLine := min n (d.buf.lines.size - 1), scrollSub := 0 }

/-- Milliseconds between the last change of the session and its save. -/
def sessionDebounceMs : Nat := 2000

/-- The debounced save of the session (the rule of `configKick` over `sessionPending?`). -/
def sessionKick (s : State) (quitting : Bool := false) : State × Array Cmd :=
  if !s.sessionOn then (s, #[]) else
  match Session.ofState s with
  | none => (if s.sessionPending?.isSome then { s with sessionPending? := none } else s, #[])
  | some sess =>
    match Debounce.decide (some sess == s.sessionSaved) s.sessionPending? sess s.nowMs
        sessionDebounceMs quitting with
    | .idle => (s, #[])
    | .clearPending => ({ s with sessionPending? := none }, #[])
    | .wait p => ({ s with sessionPending? := some p }, #[])
    | .save =>
      ({ s with sessionSaved := some sess, sessionPending? := none }, #[.io (.saveSession sess)])

/-- `Session: N file(s) no longer exist, skipped` (`""` for none). -/
def missingMessage (n : Nat) : String :=
  if n == 0 then "" else
  s!"Session: {n} file{if n == 1 then "" else "s"} \
    no longer exist{if n == 1 then "s" else ""}, skipped"

/-- `AppMsg.sessionLoaded`: IDEiL applies a session for the current root. The active tab stays when
it is a file inside the root (an Open File that set the root, `Open as Workspace` on its folder).
Otherwise, IDEiL selects the active tab of the session. -/
def sessionLoadedMsg (s : State) (root : System.FilePath) (sess? : Option Session)
    (missing : Nat) : State × Array Cmd :=
  if Path.normPath root != Path.normPath s.tree.root then (s, #[]) else
  match sess? with
  | none => (s.addMessage (missingMessage missing), #[])
  | some sess =>
    let keep := State.sessionKeeps s.cur
    let (s, c) := s.applySession sess keep
    let s :=
      { s with sessionSaved := some sess, sessionRestored? := some sess, sessionPending? := none }
    (s.addMessage (missingMessage missing), c.push .redraw)

/-- `AppMsg.sessionSaved`: no message when the save worked. -/
def sessionSavedMsg (s : State) (ok : Bool) (path : String) : State × Array Cmd :=
  if ok || path.isEmpty then (s, #[]) else s.say s!"Could not write the session ({path})"

/-- `View: Reopen Session Tabs`: the tabs of the session restored for this root (otherwise the last
saved session) that are not open come back. The active tab and the layout stay. -/
def restoreSession (s : State) : State × Array Cmd :=
  if s.tree.root.toString.isEmpty then s.say "No folder is open" else
  match s.sessionRestored?.orElse fun _ => s.sessionSaved with
  | none => s.say "No saved session for this folder"
  | some sess =>
    let n := (sess.tabs.filter fun t => (s.tabOfPath? t.path).isNone).size
    if n == 0 then s.say "Every session tab is open" else
    let (s, c) := s.applySession sess (keepActive := true) (prefs := false)
    (s.withMessage s!"Reopened {n} session tab{if n == 1 then "" else "s"}", c)

end State

end Ideil.UI
