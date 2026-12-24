/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.Welcome
import Ideil.UI.PxWelcome  -- the page's heights in points (the wheel's range)
import Ideil.UI.Session
import Ideil.Core.Path
import Ideil.UI.FileTree
import Ideil.UI.PxWelcome

/-!
# Open Folder, Open File, Open Recent and the workspace switch

* `State.setWorkspace root`: the workspace switch at run time (the rule below). Each path that opens
  a folder uses it. These are the answer of the native dialog (`pathPicked`) and the
  `[Open this folder]` of the path prompt. Also a project row of Welcome or Open Recent, and the
  `Open as Workspace` of the tree.
* `openFolderPick` and `openFilePick` ask the shell for a native dialog (`AppJob.pickPath`). The
  answer comes back as `AppMsg.pathPicked`.
* A shell without dialogs (the terminal, `IDEIL_GUI_NO_DIALOGS=1`) answers `.unsupported`, and
  `pathPrompt` takes over. This is a quick-pick input whose rows are `[Open this folder]` (folder
  kind), `..` and the entries of the directory (`QuickPickState.pathDir?`).
* In the path prompt, a press or Enter on a directory row goes into it (a new `.io (.listDir d)`).
  The answer fills the rows in `workspaceMsg`. On `[Open this folder]` or a file row, it accepts.
  Tab and Right complete from the keyboard. Typed text filters by the name after the last `/`, and a
  typed directory part is listed.
* `openRecentPick`: the recent projects (detail `project`), then the recent files (`recent`), each
  with a `×` that forgets it (`PickAction.forgetRecent`).
* `closeWorkspace`: no root (`""`). The tabs keep their state, and the Welcome tab comes back.

The rule of the workspace switch:

* The tree gets the new root, and the quick-open scan is reset (it scans again when necessary).
* Clean text tabs outside the new root become read-only (`EditorDoc.roByWorkspace`). They become
  writable again when a later root contains them. Read-only definition targets never change.
* Modified tabs stay writable until they are saved (`markSaved` applies the rule again).
* The git state is reset.
* `recentProjects` gets the root, and `.io (.recordProject root)` writes it. Then `.docSwitched`
  follows.
* The session of the old root is first saved, and the session of the new root is loaded
  (`.io (.loadSession root)`).
-/

namespace Ideil.UI

open Ideil.Core Ideil.Term

/-- The path that the query of the prompt names. An absolute path typed after the prefilled
directory (`/private/tmp//tmp/rok`, a `/` immediately after a `/`) starts again at `/` (`/tmp/rok`).
-/
def typedPath (q : String) : String :=
  let parts := q.splitOn "//"
  if parts.length > 1 then "/" ++ parts.getLast! else q

namespace State

/-- Where a pick starts: the workspace root, otherwise the folder of the active file, otherwise the
directory in which IDEiL started (`/` from Finder). -/
def pickStartDir (s : State) : System.FilePath :=
  if !s.tree.root.toString.isEmpty then s.tree.root else
  let p := s.doc.path
  if s.cur.kind == .text && !s.cur.isUntitled && p.isAbsolute then (p.parent.getD "/") else
  if s.tree.cwd.toString.isEmpty then "/" else s.tree.cwd

/-- The workspace rule for one tab and root `root` (`""` means no root, and then nothing changes).
-/
def _root_.Ideil.UI.EditorDoc.underRoot (d : EditorDoc) (root abs : System.FilePath) : EditorDoc :=
  -- the Close Tab placeholder (`untitled.lean`, never on disk) is no tab "outside"
  if root.toString.isEmpty || d.kind != .text || d.isUntitled || d.doc.path.toString.isEmpty then
    d else
  if FileTree.readOnlyUnder root abs then
    if d.readOnly && !d.roByWorkspace then d  -- a definition target stays as it was
    else if d.doc.dirty then { d with roByWorkspace := true }  -- edits are never lost
    else { d with readOnly := true, roByWorkspace := true }
  else if d.roByWorkspace then { d with readOnly := false, roByWorkspace := false } else d

/-- `p` first, without duplicates, at most 20 (`Tree.pushRecent`). -/
def pushPath (xs : Array System.FilePath) (p : System.FilePath) : Array System.FilePath :=
  (#[p] ++ xs.filter (· != p)).extract 0 20

/-- Removes the git marks of the old root, and asks for a status of the new root. -/
def gitReset (s : State) : State :=
  let g : GitState :=
    { s.git with root? := none, branch := "", marks := #[], dirs := #[], want := true,
                                   pending := none, again := false, diffPending := none }
  { s with git := g }

/-- The workspace switch at run time (see the module doc). -/
def setWorkspace (root : System.FilePath) (s : State) : State × Array Cmd := Id.run do
  let root := Path.normPath root
  -- the whole disk is not a workspace (nor a recent project)
  if root.toString == "/" then
    return s.say "Not opening / as a workspace (the whole disk): choose a project folder"
  -- the old root's session is saved before the switch
  let (s, saveOld) := s.sessionKick (quitting := true)
  -- the CAD layout is remembered for each folder, so the new one starts with its own choice
  let s := { s.leaveCadLayout with cadLayout := {} }
  let s :=
    { s with sessionSaved := none, sessionPending? := none, sessionRestored? := none,
             sessionScrolls := #[] }
  -- the other editor group's tabs follow the rule too
  let s :=
    { s with other? := s.other?.map fun (g : EditorGroup) =>
               { g with docs := g.docs.map fun (d : EditorDoc) => d.underRoot root
                          (s.absPath d.doc.path) } }
  let mut docs := #[]
  let mut ro := 0
  let mut kept := 0
  for d in s.docs do
    let d' := d.underRoot root (s.absPath d.doc.path)
    if d'.roByWorkspace && d'.readOnly then ro := ro + 1
    if d'.roByWorkspace && !d'.readOnly then kept := kept + 1
    docs := docs.push d'
  let name := root.fileName.getD root.toString
  let extra := if ro == 0 && kept == 0 then "" else
    s!"  ({ro} tab{if ro == 1 then "" else "s"} outside it \
      {if ro == 1 then "is" else "are"} read-only; " ++
    s!"{kept} modified one{if kept == 1 then "" else "s"} \
      {if kept == 1 then "stays" else "stay"} editable until saved)"
  let s :=
    { s with docs, tree := FileTree.ofRoot root s.tree.cwd, scan := none, scanPending := false,
                    scanTruncated := false, recentProjects := pushPath s.recentProjects root,
                    prefs := { s.prefs with sidebar := true },
                    message := s!"Workspace: {name}{extra}" }
  let s := s.gitReset.refreshWelcome
  -- the new root's session (`AppMsg.sessionLoaded` → `sessionLoadedMsg`)
  let load : Array Cmd := if s.sessionOn then #[.io (.loadSession root)] else #[]
  -- and its unsaved buffers kept as recovery copies (`AppMsg.backupsLoaded` → `applyBackups`)
  let load := if s.recoveryOn then load.push (.io (.loadBackups root)) else load
  return (s.ensureVisible, saveOld ++ #[.io (.recordProject root), .docSwitched, .redraw] ++ load)

/-- `File: Close Folder`: no workspace root. The tabs keep their state, and the Welcome tab opens.
-/
def closeWorkspace (s : State) : State × Array Cmd :=
  if s.tree.root.toString.isEmpty then
    let (s, c) := s.openWelcome
    (s.withMessage "No folder is open", c)
  else
  let name := s.tree.root.fileName.getD s.tree.root.toString
  -- Close Folder saves the session first
  let (s, saveFirst) := s.sessionKick (quitting := true)
  let s := { s.leaveCadLayout with cadLayout := {} }
  let s :=
    { s with sessionSaved := none, sessionPending? := none, sessionRestored? := none,
             sessionScrolls := #[] }
  let s :=
    { s with tree := { cwd := s.tree.cwd }, scan := none, scanPending := false,
             scanTruncated := false }
  let (s, c) := s.gitReset.openWelcome
  (s.withMessage s!"Closed folder {name}", saveFirst ++ c.push .redraw)

/-- Asks the shell for the native Open Folder dialog. -/
def openFolderPick (s : State) : State × Array Cmd := (s, #[.io (.pickPath .folder s.pickStartDir)])

/-- Asks the shell for the native Open File dialog. -/
def openFilePick (s : State) : State × Array Cmd := (s, #[.io (.pickPath .file s.pickStartDir)])

/-- A directory as the query of the prompt, with its `/` at the end. -/
def dirText (d : System.FilePath) : String :=
  Path.withSlash d.toString

/-- The title of the path prompt. -/
def pathTitle : PickKind → String
  | .folder => "Open folder (a click or Tab descends, Enter opens, Esc cancels)"
  | .file => "Open file (a click or Tab descends, Enter opens, Esc cancels)"
  | .themeImport =>
    "Import VS Code Color Theme (a click or Tab descends, Enter imports, Esc cancels)"
  | .themeExport =>
    "Export Color Theme for VS Code: the .json file to write (Enter writes, Esc cancels)"

/-- Shows the path prompt `q` on directory `d`. The rows fill when the listing arrives. -/
def pathShow (s : State) (q : QuickPickState) (d : System.FilePath) (query : String) :
    State × Array Cmd :=
  let q := { q with pathDir? := some d, pathEntries := #[], query, selectAll := false }.refresh
  ({ s with overlay := some (.quickPick q) }, #[.io (.listDir d)])

/-- The path prompt (terminal, or no native dialog) of kind `k`, on `dir?` (default
`pickStartDir`). -/
def pathPrompt (k : PickKind) (s : State) (dir? : Option System.FilePath := none) :
    State × Array Cmd :=
  let d := Path.normPath (dir?.getD s.pickStartDir)
  let s :=
    { s.openQuickPick (.input (pathTitle k) fun _ => some .acceptPathPick) (query := dirText d) with
             pathPickKind := k }
  match s.overlay with
  | some (.quickPick q) =>
    let q := { q with pathDir? := some d, pathKind := k }.refresh
    ({ s with overlay := some (.quickPick q) }, #[.io (.listDir d)])
  | _ => (s, #[])

/-- The path prompt lists directory `d` (a directory row, `..`). -/
def pathDescend (s : State) (q : QuickPickState) (d : System.FilePath) : State × Array Cmd :=
  let d := Path.normPath d
  s.pathShow q d (dirText d)

/-- The typed directory part `dp` of the path prompt that lists `d`, as an absolute directory. `~`
and `~/…` go under `home`, and a relative part (`../sB/`, `sub/`) goes under `d`. The value is
`none` when there is no directory part (or `~` with no home). -/
def resolveTypedDir (d home : System.FilePath) (dp : String) : Option System.FilePath :=
  if dp.isEmpty then none else
  if dp.startsWith "/" then some (Path.normPath dp) else
  if dp == "~/" || dp.startsWith "~/" then
    if home.toString.isEmpty then
      none else some (Path.normPath (home.toString ++ "/" ++ (dp.drop 2).toString))
  else some (Path.normPath (d / dp))

/-- After a key in the path prompt, IDEiL lists a typed directory part that is not the listed
directory. IDEiL resolves a relative or `~` directory part (`resolveTypedDir`), and writes the query
again as the absolute directory, with the typed name kept. Thus the rows, Tab and Enter follow it,
and the next key resolves against nothing stale. -/
def pathKick (s : State) : State × Array Cmd :=
  match s.overlay with
  | some (.quickPick q) =>
    match q.pathDir? with
    | some d =>
      let (dp, name) := QuickPickState.pathSplit (typedPath q.query)
      match resolveTypedDir d s.homeDir dp with
      | none => (s, #[])
      | some nd =>
      let q := if dp.startsWith "/" then
        q else { q with query := dirText nd ++ name, selectAll := false }
      if nd == d then
        if dp.startsWith "/" then
          (s, #[]) else ({ s with overlay := some (.quickPick q.refresh) }, #[])
      else
      ({ s with overlay := some
                  (.quickPick { q with pathDir? := some nd, pathEntries := #[] }.refresh) },
       #[.io (.listDir nd)])
    | none => (s, #[])
  | _ => (s, #[])

/-- The answer of a pick (dialog or prompt). A folder becomes the workspace, and a file opens.
`.unsupported` opens the path prompt. -/
def pathPicked (k : PickKind) (r : PickResult) (s : State) : State × Array Cmd :=
  match r, k with
  | .picked p, .folder => s.setWorkspace (s.absPath p)
  -- with no folder open, the file's project (or folder) first, as the native panel
  | .picked p, .file =>
    if s.tree.root.toString.isEmpty then
      (s, #[.io (.checkPath .file (s.absPath p))]) else s.openPath (s.absPath p)
  -- a VS Code colour theme: read off the main thread, shown in the designer's preview
  | .picked p, .themeImport => (s, #[.io (.importTheme (s.absPath p))])
  | .picked p, .themeExport => (s.withMessage "Exporting theme…",
      #[.io (.exportTheme s.themeSpec (s.absPath p))])
  | .cancelled, _ => (s, #[])
  -- the export's prompt starts with a file name made from the theme's name
  | .unsupported, .themeExport =>
    let (s, c) := s.pathPrompt .themeExport
    match s.overlay with
    | some (.quickPick q) =>
      -- the file name selected, so that typing replaces it (a save panel's habit); an absolute
      -- path typed or pasted after the unchanged prefill replaces the whole text (`prefill`)
      let query := q.query ++ themeExportFileName s.themeSpec.name
      let q := { q with query, selectAll := true, selFrom := q.query.length,
                        prefill := query }.refresh
      ({ s with overlay := some (.quickPick q) }, c)
    | _ => (s, c)
  | .unsupported, k => s.pathPrompt k

/-- `AppMsg.openPaths`, in order: a folder becomes the workspace, a file opens. -/
def openPaths (ps : Array (System.FilePath × Bool)) (s : State) : State × Array Cmd :=
  ps.foldl (init := (s, #[])) fun (s, cs) (p, dir) =>
    let (s, c) := if dir then s.setWorkspace (s.absPath p) else s.openPath (s.absPath p)
    (s, cs ++ c)

/-- The folder typed in the path prompt does not exist. The prompt opens again on its parent, with
the typed path kept. -/
def pathMissing (p : System.FilePath) (s : State) : State × Array Cmd :=
  let (s, c) := s.pathPrompt .folder (some (p.parent.getD "/"))
  let s := s.withMessage s!"No such folder: {p}"
  match s.overlay with
  | some (.quickPick q) =>
    ({ s with overlay := some
                (.quickPick { q with query := p.toString, selectAll := false }.refresh) }, c)
  | _ => (s, c)

/-- Open Recent: the projects, then the files. The `×` of each row forgets it. -/
def openRecentPick (s : State) (sel : Nat := 0) : State × Array Cmd :=
  let ps : Array PickItem := s.recentProjects.map fun p =>
    { label := p.toString, detail := "project", action := .openFolder p,
      closeAction := some (.forgetRecent p true) }
  let fs : Array PickItem := s.recent.map fun p =>
    { label := p.toString, detail := "recent", action := .openPath p,
      closeAction := some (.forgetRecent p false) }
  if ps.isEmpty && fs.isEmpty then s.say "No recent projects or files yet" else
  let s := s.openQuickPick .files
  match s.overlay with
  | some (.quickPick q) =>
    let q := { q with files := ps ++ fs, recent := #[],
                      titleOverride? := some "Open Recent (× forgets an entry)" }.refresh
    let q := if sel == 0 then
      q else q.moveSel (Int.ofNat (min sel (q.filtered.size - 1))) (q.itemRows s.rows)
    ({ s with overlay := some (.quickPick q) }, #[])
  | _ => (s, #[])

/-- The workspace rows in `quickPickAccept` (before the generic actions): the rows of the path
prompt, a recent project, or a forgotten recent entry. `none` means that the row is not for this
module (a typed path goes on to `acceptPathPick` of the input). In `s`, the pick is already closed.
-/
def workspacePickAccept? (s : State) (q : QuickPickState) : Option (State × Array Cmd) :=
  match (q.selected?.map (·.action) : Option PickAction) with
  | some (.openFolder p) => some (s.pathPicked .folder (.picked p))
  | some (.descend d) => some (s.pathDescend q d)
  | some (.openPath p) =>
    if q.pathDir?.isSome then some (s.pathPicked s.pathPickKind (.picked p)) else none
  | some (.forgetRecent p project) =>
    let (s, c) := if project then s.forgetProject p else s.forgetRecent p
    let (s', c2) := s.openRecentPick q.sel
    some ((if s'.overlay.isSome then s' else s), c ++ c2)
  | _ => none

/-- Tab or Right in the path prompt. A directory row opens, and a file row completes the query.
`none` means that this is not the path prompt, or that there is nothing to complete. -/
def pathPickKey? (s : State) (q : QuickPickState) (k : Key) : Option (State × Array Cmd) :=
  if q.pathDir?.isNone || !(k == .tab || k == .right) then none else
  match (q.selected?.map (·.action) : Option PickAction) with
  | some (.descend d) => some (s.pathDescend q d)
  | some (.openPath p) =>
    some
      ({ s with overlay := some
                  (.quickPick { q with query := p.toString, selectAll := false }.refresh) }, #[])
  | _ => none

/-- `acceptPathPick` (Enter in the path prompt with no row selected): the typed path. -/
def acceptTypedPath (s : State) : State × Array Cmd :=
  match s.pickAccepted? with
  | none => (s, #[])
  | some t =>
    let s := { s with pickAccepted? := none }
    let t := typedPath t.trimAscii.toString
    if t.isEmpty then (s, #[]) else
    let p := Path.normPath (s.absPath t)
    -- a typed folder must exist (`AppJob.checkPath`; `pathMissing` otherwise)
    if s.pathPickKind == .folder then
      (s, #[.io (.checkPath .folder p)]) else s.pathPicked s.pathPickKind (.picked p)

/-- The workspace answers of the shell: the answer of the dialog, the projects file written, and a
listing for the path prompt. The tree also gets each listing. -/
def workspaceMsg (s : State) (m : AppMsg) : Option (State × Array Cmd) :=
  match m with
  | .pathPicked k r => some (s.pathPicked k r)
  | .openPaths ps => some (s.openPaths ps)
  | .pathMissing p => some (s.pathMissing p)
  | .projectRecorded _ => some (s, #[])
  | .dirLoaded p es =>
    match s.overlay with
    | some (.quickPick q) =>
      if q.pathDir? != some (Path.normPath p) then none else
      let (s', c) := s.appMsg m
      let q := { q with pathEntries := es }.refresh
      some ({ s' with overlay := some (.quickPick q) }, c)
    | _ => none
  | _ => none

/-! ### The input of the Welcome tab -/

/-- Activates item `i` of the Welcome tab. An action runs (`run` is `Command.run`), a project
becomes the workspace, or a file opens. The file replaces the Welcome tab when that tab is active
(`openDoc`). -/
def welcomeActivate (run : Command → State → State × Array Cmd) (i : Nat) (s : State) :
    State × Array Cmd :=
  let s := (s.setBuf (s.buf.setCursor ⟨i, 0⟩)).setAnchor none
  match (Welcome.items s)[i]? with
  | some (.action c) => run c s
  | some (.project p) => s.setWorkspace p
  | some (.file p) => s.openPath p
  | _ => (s, #[])

/-- The keys of the Welcome tab. Enter activates the selected row. Esc closes the tab when another
tab exists. `none` means the usual handler (movement keys move the selection). -/
def welcomeKey (run : Command → State → State × Array Cmd) (s : State) (k : Key) (m : Mods) :
    Option (State × Array Cmd) :=
  if s.focus != .editor || s.cur.kind != .welcome || s.overlay.isSome || s.mode != .normal then
    none else
  if m.ctrl || m.alt then none else
  match k with
  | .enter => some (s.welcomeActivate run (Welcome.selected s))
  | .esc => if s.docs.size > 1 then some (s.closeTabNow s.active) else some (s, #[])
  | _ => none

/-- The mouse on the Welcome tab. A left press on a row selects and activates it. A left press on
the `×` of a recent row forgets the entry. The wheel scrolls the page, and does not change the
selection. The value is `none` in other places. -/
def welcomeMouse (run : Command → State → State × Array Cmd) (s : State) (m : Mouse) :
    Option (State × Array Cmd) :=
  if s.cur.kind != .welcome || s.overlay.isSome || s.mode != .normal then none else
  let l := layout s
  -- the wheel anywhere on the pixel page (a point between its rows has no cell)
  let onPage := match m.kind, m.pt with
    | .wheelUp, some (x, y) | .wheelDown, some (x, y) =>
      (PxWelcome.area? s l).any (·.contains x y)
    | _, _ => false
  if !onPage && !(Welcome.area l).contains m.col m.row then none else
  let s := { s.refreshWelcome with focus := .editor }
  match m.kind with
  | .press =>
    if m.button != .left then none else
    if !Welcome.onRow l m.col then some (s, #[]) else
    match Welcome.rowAt s l m.row with
    | none => some (s, #[])
    | some i =>
      if Welcome.onClose s l m.col m.row then
        match (Welcome.items s)[i]? with
        | some (.project p) => some (s.forgetProject p)
        | some (.file p) => some (s.forgetRecent p)
        | _ => some (s, #[])
      else some (s.welcomeActivate run i)
  | .wheelUp | .wheelDown =>
    -- the page moves, the selection stays (VS Code's Welcome is a scrolled page)
    let h := (Welcome.area l).h
    let mx := Welcome.maxTop s h
    -- with pixel chrome by points over the rows' heights (`Welcome.advancePt`), in the terminal
    -- by rows
    if s.pxGeom.isSome then
      let rs := Welcome.rows s
      let (d, s) := s.wheelRows .welcome m Wheel.unitsPerPt
      -- the page scrolls as one, its top margin with it, down to its last row at the bottom
      let drop := match PxWelcome.area? s l with
        | some r => if PxWelcome.showsLogo s r l then PxWelcome.logoShift else 0
        | none => 0
      let hs := PxWelcome.scrollH rs drop
      let (mx, mxSub) := match PxWelcome.area? s l with
        | some r => RowScroll.maxOf hs rs.size r.h
        | none => (mx, 0)
      let (t, sub) := RowScroll.move hs mx (Welcome.top s h) (Welcome.subShown s h) d mxSub
      some ({ s with welcomeTop? := some (t, Welcome.selected s), welcomeSub := sub }, #[]) else
    let (d, s) := s.wheelRows .welcome m (s.wheelUnit (some Wheel.welcomeRowPt))
    some ({ s with welcomeTop? := some (wheelTo (Welcome.top s h) d mx, Welcome.selected s) }, #[])
  | _ => some (s, #[])

end State

namespace RunWorkspace

/-- The workspace commands, or `none` if the command is not of this family. -/
def handle (c : Command) (s : State) : Option (State × Array Cmd) :=
  match c with
  | .openFolder => some s.openFolderPick
  | .openFileDialog => some s.openFilePick
  | .openRecent => some s.openRecentPick
  | .showWelcome => some s.openWelcome
  | .closeWorkspace => some s.closeWorkspace
  | .acceptPathPick => some s.acceptTypedPath
  | .restoreSession => some s.restoreSession
  | _ => none

end RunWorkspace

end Ideil.UI
