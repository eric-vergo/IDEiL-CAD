/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import IdeilGui.Stub
import IdeilGui.Loop
import IdeilGui.Menu
import Ideil.Project.Session
import LeanTests.Support.Check
import LeanTests.Support.TempDir
import LeanTests.Support.Events
import LeanTests.Support.Mouse

/-!
# Session restore per project

Checks of session restore per project, run from `LeanTests/Gui.lean`'s `main`:
the session text, `Session.ofState`, `State.applySession`, `State.sessionKick` (debounce, the
save before `.quit`), the workspace hooks, `View: Reopen Session Tabs`, the session files (save /
load / `fileFor` / `prune`), `initialState` and `IdeilGui.run` on a folder with a session, and
the cells `tests/gui/session_mouse_1.txt` / `session_mouse_2.txt` press
(`docs/design/recovery-and-hot-exit.md`).
-/

namespace SessionRestore

open Ideil.Core Ideil.Term Ideil.UI IdeilGui
open LeanTests.Support (Check evs hasJob withTempDir)
open LeanTests.Support.Mouse (click mouse press release)

private def opens (cs : Array Cmd) : Array (String × Option Pos) :=
  cs.filterMap fun | .openFile p _ g => some (p.toString, g) | _ => none

private def idOf (c : Command) : Nat := (Menu.flat.findIdx? (·.cmd == some c)).getD 0

private def tdoc (p : String) (text : String := "a\nb\nc\nd") : EditorDoc :=
  { doc := { path := p }, buf := Buffer.ofString text }

/-- The GUI state of the scripts (140×40, sidebar, command bar and chrome on) on root `root`. -/
def gui (root : System.FilePath) (docs : Array EditorDoc) : State :=
  let s : State := { State.ofDoc {} 140 40 with isGui := true, tree := FileTree.ofRoot root root }
  let s := { s with docs := if docs.isEmpty then #[Welcome.doc s] else docs, active :=
                      docs.size - min docs.size 1,
                    prefs := { s.prefs with sidebar := true } }.initTheme {}
  ((s.withBar none).withChrome (some "on")).ensureVisible

/-- The cells the two mouse-only scripts press (140×40, chrome on), replayed below. -/
structure ScriptCells where
  /-- Run 1, the tree (root row 1): `A.lean` row 2, `B.lean` row 3. -/
  treeA : Nat × Nat := (5, 2)
  /-- The tree's `B.lean` row. -/
  treeB : Nat × Nat := (5, 3)
  /-- The command bar's infoview glyph (`cols - 2`). -/
  infoGlyph : Nat × Nat := (138, 0)
  /-- The sidebar's border (width 28: column 27), dragged to column 35 (width 36). -/
  border : Nat × Nat := (27, 12)
  /-- The column the sidebar border is dragged to. -/
  borderTo : Nat × Nat := (35, 12)
  /-- Run 2: the `×` of B's tab (the tab bar on row 1, after the 36-column sidebar). -/
  closeB : Nat × Nat := (54, 1)

/-- Runs the checks of this module, reporting each through `check`. -/
def run (check : Check) : IO Unit := do
  -- 1. the text: round trip, unknown keys, other versions
  let s1 : Session :=
    { root := "/w/p=q", active := 1, sidebar := some true, infoview := some false,
      sidebarPt := some 224, infoPt := some 318, panelPt := some 145, panelVisible := true,
      panelTab := "problems", splitRatio := some (640, 512),
      tabs := #[{ path := "/w/p=q/A.lean" },
        { path := "/w/p=q/sub dir/B.lean", line := 2, col := 4, scrollLine := 1 }] }
  check "Session.ofText (toText s) == s" (Session.ofText s1.toText == some s1) s1.toText
  check "Session.ofText: unknown keys and comments skipped, auto panel rows"
    (Session.ofText "# x\nversion = 1\nroot = /r\nfoo = bar\npanelRows = auto\ntab = /r/A.lean\n" ==
      some { root := "/r", tabs := #[{ path := "/r/A.lean" }] }) ""
  check "Session.ofText: another version or no root is none"
    ((Session.ofText "version = 2\nroot = /r\n").isNone && (Session.ofText "version = 1\n").isNone)
        ""
  -- 2. ofState: text tabs with a path only; a dirty one by path;
  -- untitled/diff/theme/welcome/image/markdown preview out
  let base := gui "/w/proj" #[]
  let dirtyB := { tdoc "/w/proj/B.lean" with doc := { path := "/w/proj/B.lean", dirty := true } }
  let docs : Array EditorDoc :=
      #[tdoc "/w/proj/A.lean", { tdoc "untitled-1.lean" with untitled := true },
    { tdoc "/w/proj/A.lean ↔ HEAD" with kind := .diff default },
    { tdoc "Color Theme" with kind := .themeEditor },
    Welcome.doc base, { tdoc "/w/proj/i.png" with kind := .image default },
    { tdoc "/w/proj/R.md" with kind := .markdown "/w/proj/R.md" },
    { tdoc "/w/proj/gone.lean" with doc := { path := "/w/proj/gone.lean", loadError := some "x" } },
    { dirtyB with buf := dirtyB.buf.setCursor ⟨2, 1⟩ }]
  let st := { base with docs, active := 8 }
  let o := Session.ofState st
  check "ofState: the A and the dirty B tab only (active B, its cursor)"
    ((o.map (·.tabs.map (·.path))) == some #["/w/proj/A.lean", "/w/proj/B.lean"] &&
     (o.map (·.active)) == some 1 && ((o.bind (·.tabs[1]?)).map (·.line)) == some 2) s!"{repr o}"
  check "ofState: none without a root" (Session.ofState { st with tree := {} }).isNone ""
  check "ofState: the layout (sidebar on, widths)"
    ((o.map (·.sidebar)) == some (some true) && (o.bind (·.sidebarPt)) ==
        some (Session.sidebarPtOfCols st.prefs.sidebarWidth)) ""
  -- 3. applySession: the layout, one open per tab with goto, the active one last
  let sess : Session :=
    { root := "/w/proj", active := 1, sidebarPt := some (Session.sidebarPtOfCols 33),
      infoview := some false,
      tabs := #[{ path := "/w/proj/A.lean" },
        { path := "/w/proj/B.lean", line := 2, col := 1, scrollLine := 1 },
                { path := "/w/proj/C.lean", line := 3 }] }
  let (a1, ac1) := base.applySession sess (keepActive := false)
  check "applySession: one .openFile per tab with goto, the active tab (B) last"
    (opens ac1 == #[("/w/proj/A.lean", some ⟨0, 0⟩), ("/w/proj/C.lean", some ⟨3, 0⟩),
          ("/w/proj/B.lean", some ⟨2, 1⟩)])
    s!"{repr (opens ac1)}"
  check "applySession: the session's layout (sidebar width 33, infoview off)"
    (a1.prefs.sidebarWidth == 33 && !a1.prefs.infoview) ""
  check "applySession: B's scroll line waits for its open"
      (a1.sessionScrolls == #[("/w/proj/B.lean", 1)]) ""
  let a2 := (a1.openDoc (tdoc "/w/proj/B.lean")).takeSessionScroll "/w/proj/B.lean"
  check "takeSessionScroll: the opened tab gets it"
      (a2.cur.scrollLine == 1 && a2.sessionScrolls.isEmpty) ""
  -- an open tab keeps its cursor; keepActive re-selects the current tab last
  let cur := gui "/w/proj"
      #[{ tdoc "/w/proj/A.lean" with buf := (Buffer.ofString "a\nb\nc\nd").setCursor ⟨1, 1⟩ }]
  let (_, kc) := cur.applySession sess (keepActive := true)
  check "applySession keepActive: B and C open in order, then A again with its own cursor"
    (opens kc == #[("/w/proj/B.lean", some ⟨2, 1⟩), ("/w/proj/C.lean", some ⟨3, 0⟩),
          ("/w/proj/A.lean", some ⟨1, 1⟩)])
    s!"{repr (opens kc)}"
  -- 4. sessionKick: debounce, and the save before .quit
  let on := { (gui "/w/proj" #[tdoc "/w/proj/A.lean"]) with sessionOn := true, nowMs := 1000 }
  let (k1, c1) := on.sessionKick
  let (k2, c2) := { k1 with nowMs := 2500 }.sessionKick
  let (k3, c3) := { k2 with nowMs := 3100 }.sessionKick
  let (_, c4) := k3.sessionKick
  let saves (cs : Array Cmd) := (cs.filter fun | .io (.saveSession _) => true | _ => false).size
  check "sessionKick: changed → pending; one save 2000 ms later; then quiet"
    (saves c1 == 0 && k1.sessionPending?.isSome && saves c2 == 0 && saves c3 == 1 && saves c4 ==
        0 &&
     k3.sessionSaved == Session.ofState on) s!"{saves c1} {saves c2} {saves c3} {saves c4}"
  let (_, qc) := update on (.app (.command .quit))
  let qi := qc.findIdx? (· == .quit)
  let si := qc.findIdx? fun | .io (.saveSession _) => true | _ => false
  check "sessionKick: quit saves at once, before .quit"
    (qi.isSome && si.isSome && si.getD 99 < qi.getD 0) s!"{repr qc}"
  let (_, oc) := (gui "/w/proj" #[tdoc "/w/proj/A.lean"]).sessionKick true
  check "sessionKick: nothing while sessions are off" oc.isEmpty ""
  -- 5. the workspace hooks: setWorkspace saves the old root and loads the new; Close Folder saves
  -- first
  let (w1, wc1) := on.setWorkspace "/w/other"
  check "setWorkspace: the old root's session saved, then .io (.loadSession root)"
    (hasJob wc1 (fun | .saveSession x => x.root == "/w/proj" | _ => false) &&
        hasJob wc1 (· == .loadSession "/w/other") &&
     w1.sessionSaved.isNone) s!"{repr wc1}"
  let (_, wc2) := (gui "/w/proj" #[]).setWorkspace "/w/other"
  check "setWorkspace: no session job while sessions are off"
      (!hasJob wc2 fun | .loadSession _ | .saveSession _ => true | _ => false) ""
  let (cw, cwc) := on.closeWorkspace
  check "closeWorkspace saves the session first"
      ((cwc[0]?.any fun | .io (.saveSession _) => true | _ => false) &&
        cw.tree.root.toString.isEmpty) s!"{repr cwc}"
  -- 6. sessionLoaded: from the Welcome tab, the session's active tab; a file in the root stays
  let wel := { (gui "/w/proj" #[]) with sessionOn := true }
  let (l1, lc1) := update wel (.app (.sessionLoaded "/w/proj" (some sess) 2))
  check "sessionLoaded: opens, the message, restored kept"
    ((opens lc1).map (·.1) == #["/w/proj/A.lean", "/w/proj/C.lean", "/w/proj/B.lean"] &&
     (l1.message.splitOn "Session: 2 files no longer exist, skipped").length == 2 &&
     l1.sessionRestored? == some sess) l1.message
  let (_, lc2) := update wel (.app (.sessionLoaded "/w/elsewhere" (some sess) 0))
  check "sessionLoaded: another root is ignored" (opens lc2).isEmpty ""
  let (_, lc3) :=
      update { cur with sessionOn := true } (.app (.sessionLoaded "/w/proj" (some sess) 0))
  check "sessionLoaded: a file of the root stays active (re-selected last)"
    (((opens lc3).back?.map (·.1)) == some "/w/proj/A.lean") s!"{repr (opens lc3)}"
  -- 7. View: Reopen Session Tabs
  let rs := { cur with sessionRestored? := some sess }
  let (r1, rc1) := update rs (.app (.command .restoreSession))
  check "Reopen Session Tabs: the closed tabs come back, the active stays"
    ((opens rc1).map (·.1) == #["/w/proj/B.lean", "/w/proj/C.lean", "/w/proj/A.lean"] &&
     r1.message == "Reopened 2 session tabs") r1.message
  let (r2, _) := update cur (.app (.command .restoreSession))
  check "Reopen Session Tabs: none saved says so"
      (r2.message == "No saved session for this folder") r2.message
  check "command: palette title and View menu"
    (Command.restoreSession.title == "View: Reopen Session Tabs" &&
        Command.all.contains .restoreSession &&
     ((Menu.menus.find? (·.1 == "View")).map (·.2.any (·.title == "Reopen Session Tabs"))) ==
     some true) ""
  -- 8. the files: save / load round trip, fileFor stable, prune
  check "dirFor: off, default, a path"
    (Ideil.Project.Session.dirFor (some "off") (some "/h") == none &&
     Ideil.Project.Session.dirFor none (some "/h") == some "/h/.config/ideil-cad/sessions" &&
     Ideil.Project.Session.dirFor (some "/x/s") (some "/h") == some "/x/s") ""
  withTempDir fun tmp => do
    let sdir := tmp / "sessions"
    let proj := tmp / "proj"
    IO.FS.createDirAll proj
    IO.FS.writeFile (proj / "A.lean") "def a := 1\n"
    IO.FS.writeFile (proj / "B.lean") "def b1 := 1\ndef b2 := 2\ndef b3 := 3\n"
    let root ← Ideil.Project.Tree.rootOfDir proj
    let rs := root.toString
    let fsess : Session :=
      { root := rs, active := 1, sidebarPt := some (Session.sidebarPtOfCols 36),
        infoview := some true,
        tabs := #[{ path := (root / "A.lean").toString },
          { path := (root / "B.lean").toString, line := 2 }] }
    -- The app keys the file on the real path (`/var/folders` → `/private/var/folders`)
    let f := Ideil.Project.Session.fileIn sdir (← Ideil.Project.Session.canonical rs)
    let ok ← Ideil.Project.Session.saveTo f fsess
    let back ← Ideil.Project.Session.loadFrom f rs
    check "saveTo / loadFrom round trip" (ok && back == some fsess) s!"{ok} {repr back}"
    check "fileIn: stable for a root, another for another root"
      (Ideil.Project.Session.fileIn sdir (← Ideil.Project.Session.canonical rs) == f &&
          Ideil.Project.Session.fileIn sdir (rs ++ "x") != f) f.toString
    check "loadFrom: another root's file is not ours"
        ((← Ideil.Project.Session.loadFrom f "/elsewhere").isNone) ""
    IO.FS.writeFile (proj / "C.lean") "def c := 1\n"
    let three := { fsess with tabs :=
                                fsess.tabs.push { path := (root / "C.lean").toString }, active :=
                                2 }
    IO.FS.removeFile (proj / "C.lean")
    let (pr, n) ← Ideil.Project.Session.prune three
    check "prune: the deleted file is dropped and counted, the active one follows"
      (n == 1 && pr.tabs.size == 2 && pr.active == 1) s!"{n} {repr pr}"
    -- 9. initialState on the folder with the session (sessions in the temp dir)
    Ideil.Project.Session.testDir.set (some sdir)
    try
      let st ← initialState #[] "" 140 40 (root? := some proj)
      check "initialState: the session's tabs, its active tab, its layout"
        (st.docs.size == 2 && st.cur.doc.path.toString == (root / "B.lean").toString &&
            st.buf.cursor.line == 2 &&
         st.prefs.sidebarWidth == 36 && st.prefs.infoview && st.sessionOn && st.sessionRestored? ==
         some fsess)
        s!"{st.docs.map (·.doc.path)} {st.prefs.sidebarWidth}"
      let st2 ← initialState #[proj / "A.lean"] "" 140 40
      check "initialState: a given file inside the project is active, B restored too"
        (st2.docs.size == 2 && st2.active == 0) s!"{st2.docs.map (·.doc.path)} {st2.active}"
      -- run 2's cells: B's × on the tab bar, then Reopen Session Tabs
      let sc : ScriptCells := {}
      let g2 := { st with prefs := { st.prefs with sidebar := true } }
      let g2 := ((({ g2 with isGui := true }.withBar none).withChrome
            (some "on")).initTheme {}).ensureVisible
      let l2 := layout g2
      check "script 2: the tab bar row, B's × under its cell"
        (l2.tabBar.y == sc.closeB.2 && g2.tabAt l2.tabBar.x sc.closeB.1 == some (1, true))
        s!"{l2.tabBar.y} \
              {(List.range 140).filter fun c => g2.tabAt l2.tabBar.x c == some (1, true)}"
      let (g3, _) := evs g2 (click sc.closeB.1 sc.closeB.2)
      let (_, gc4) := update g3 (.app (.command .restoreSession))
      check "script 2: × closes B, Reopen Session Tabs opens it again"
        (g3.docs.size == 1 && (opens gc4).any (·.1 == (root / "B.lean").toString))
            s!"{g3.docs.size} {repr (opens gc4)}"
      -- 10. IdeilGui.run on the folder: the window title is the restored active tab; quitting saves
      let r ← Stub.new 140 40
      r.closeRef.set true
      discard <| IdeilGui.run (Stub.backend r) #[] (root? := some proj)
      let log ← Stub.take r
      check "IdeilGui.run on a folder with a session: the title shows the restored B.lean"
        (log.any fun l => (l.splitOn "B.lean — IDEiL").length > 1)
            s!"{log.filter (·.startsWith "init")}"
      check "IdeilGui.run: the session file still lists both tabs after the quit"
        (((← Ideil.Project.Session.loadFrom f rs).map (·.tabs.size)) == some 2) ""
      -- the menu: Reopen Session Tabs through pollMenu reopens a closed session tab
      let r2 ← Stub.new 140 40
      let b2 := Stub.backend r2
      let st3 := (st.closeTabNow 1).1
      r2.menuRef.set #[idOf .restoreSession]
      let some sh ← step b2 {} { st := st3 } | check "menu step" false ""; return
      check "menu View > Reopen Session Tabs: the closed tab is back"
        (sh.st.docs.size == 2 && sh.st.docs.any (·.doc.path.toString == (root / "B.lean").toString))
        s!"{sh.st.docs.map (·.doc.path)}"
    finally
      Ideil.Project.Session.testDir.set none
    -- 11. run 1's cells on the pure state: two tree rows, the infoview glyph, the border drag
    let sc : ScriptCells := {}
    let p1 := { (gui "/w/proj" #[]) with sessionOn := true }
    let (p1, _) := update p1 (.app (.dirLoaded "/w/proj" #[("A.lean", false), ("B.lean", false)]))
    let (p2, pc2) := evs p1 (click sc.treeA.1 sc.treeA.2)
    check "script 1: the tree's A.lean row opens it" ((opens pc2).any (·.1 == "/w/proj/A.lean"))
        s!"{repr (opens pc2)}"
    let p2 := (p2.openDoc (tdoc "/w/proj/A.lean")).ensureVisible
    let (p3, pc3) := evs p2 (click sc.treeB.1 sc.treeB.2)
    check "script 1: the tree's B.lean row opens it" ((opens pc3).any (·.1 == "/w/proj/B.lean"))
        s!"{repr (opens pc3)}"
    let p3 := (p3.openDoc (tdoc "/w/proj/B.lean")).ensureVisible
    let (p4, _) := evs p3 (click sc.infoGlyph.1 sc.infoGlyph.2)
    check "script 1: the bar's infoview glyph shows the infoview"
        (p4.prefs.infoview && !p3.prefs.infoview) ""
    let (p5, _) := evs p4 [press sc.border.1 sc.border.2, mouse .drag sc.borderTo.1 sc.borderTo.2,
                           release sc.borderTo.1 sc.borderTo.2]
    check "script 1: the border drag gives the sidebar 36 columns" (p5.prefs.sidebarWidth == 36)
        s!"{p5.prefs.sidebarWidth}"
    let o5 := Session.ofState p5
    check "script 1: the session to save: A, B (active), infoview on, width 36"
      ((o5.map (·.tabs.size)) == some 2 && (o5.map (·.active)) == some 1 &&
       (o5.map (·.infoview)) == some (some true) &&
       (o5.bind (·.sidebarPt)) == some (Session.sidebarPtOfCols 36))
       s!"{repr o5}"

end SessionRestore
