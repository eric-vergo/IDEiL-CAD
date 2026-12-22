/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import IdeilGui.Stub
import IdeilGui.Loop
import IdeilGui.Menu
import IdeilGui.Script
import Ideil.UI.EngineBridge
import Ideil.Project.Setup
import LeanTests.PixelChrome
import Ideil.Project.Tree
import LeanTests.Support.TempDir
import LeanTests.Support.Check
import LeanTests.Support.Events
import Ideil.UI.Panel

/-!
# Regression checks: Lake package names, caret placement, Cmd keys, sessions

Regression checks for Lake package directory names and missing dependencies, the caret's column
under a press, the Explorer's inline rename, the macOS Cmd and Option editing keys, the tab menu,
the session's groups and window size, gitignore rules in quick open's scan, menu hover and the
Delete dialog's Trash, run from `LeanTests/Gui.lean`'s `main`.
-/

namespace TabStripRegressions

open Ideil.Core Ideil.Term Ideil.UI IdeilGui
open LeanTests.Support (Check withTempDir)

/-- manifest names → Lake's package directories, on Rokicki's and Noperthedron's
manifests (`tests/fixtures/manifests`, copies of `/tmp/rok6` / `/tmp/noper5`). -/
def packageDirs (check : Check) : IO Unit := do
  check "lakePackageDirName: guillemets dropped, plain names kept"
    (Ideil.Project.lakePackageDirName "«verso-slides»" == "verso-slides" &&
     Ideil.Project.lakePackageDirName "VersoBlueprint" == "VersoBlueprint" &&
     Ideil.Project.lakePackageDirName "MD4Lean" == "MD4Lean" &&
     Ideil.Project.lakePackageDirName "proofwidgets" == "proofwidgets" &&
     Ideil.Project.lakePackageDirName "«a.b»" == "a.b" &&
     Ideil.Project.lakePackageDirName "" == "") ""
  let rok ← IO.FS.readFile "tests/fixtures/manifests/rokicki.json"
  let noper ← IO.FS.readFile "tests/fixtures/manifests/noperthedron.json"
  let names (m : String) := (Ideil.Project.manifestPackageDirs "/r" m).map fun d =>
    (d.toString.drop "/r/.lake/packages/".length).toString
  let rn := names rok
  check
    "Rokicki: every package under .lake/packages by Lake's name (verso-slides, \
    VersoBlueprint, MD4Lean, proofwidgets)"
    (rn.contains "verso-slides" && rn.contains "VersoBlueprint" && rn.contains "MD4Lean" &&
     rn.contains "proofwidgets" && rn.contains "mathlib" && !rn.any (·.contains '«') && rn.size ==
       16) s!"{rn}"
  let nd := Ideil.Project.manifestPackageDirs "/r" noper
  check "Noperthedron: the path package's `dir`, the rest by Lake's name"
    (nd.contains ("/r/./Noperthedron" : System.FilePath) && nd.contains
      ("/r/.lake/packages/verso-slides" : System.FilePath) &&
     !nd.any (·.toString.contains '«') && nd.size == 19) s!"{nd}"
  let m :=
    "{\"packagesDir\": \"deps\", \"packages\": [{\"type\": \"git\", \"name\": \"«x-y»\", \
    \"subDir\": \"lib\"}," ++
    "{\"type\": \"git\", \"name\": \"z\", \"dir\": \"vendor/z\"}, " ++
    "{\"type\": \"path\", \"name\": \"p\", \"dir\": \"vendor/p\"}, {\"type\": \"git\"}]}"
  let md := Ideil.Project.manifestPackageDirs "/r" m
  check
    "packagesDir override, subDir, a path entry's own `dir` and not a git entry's, an entry \
    without a name skipped"
    (md == #[("/r/deps/x-y/lib" : System.FilePath), "/r/deps/z", "/r/vendor/p"]) s!"{md}"
  -- a workspace with Lake's directories present: nothing missing; one absent: reported by name
  withTempDir fun tmp => do
    IO.FS.writeFile (tmp / "lakefile.toml") "name = \"r\"\n"
    IO.FS.writeFile (tmp / "lake-manifest.json") rok
    for d in Ideil.Project.manifestPackageDirs tmp rok do IO.FS.createDirAll d
    let ws : Ideil.Project.Workspace :=
      { root := tmp, lakefile := tmp / "lakefile.toml", name := "r", toolchain? := none }
    let m0 ← Ideil.Project.missingDeps ws
    check "missingDeps: Rokicki's manifest with Lake's directories → none missing"
      m0.isEmpty s!"{m0}"
    Ideil.Rt.IO.removeAll (tmp / ".lake" / "packages" / "verso-slides")
    let m1 ← Ideil.Project.missingDeps ws
    check "missingDeps: verso-slides really absent → reported" (m1 == #["verso-slides"])
      s!"{m1}"
    -- a directory named as the manifest writes it (not Lake's) also counts: unsure → not blocking
    IO.FS.createDirAll (tmp / ".lake" / "packages" / "«verso-slides»")
    let m2 ← Ideil.Project.missingDeps ws
    check "missingDeps: a directory under the escaped name counts as present" m2.isEmpty
      s!"{m2}"
    IO.FS.writeFile (tmp / "lake-manifest.json") "{not json"
    let m3 ← Ideil.Project.missingDeps ws
    check "missingDeps: an unreadable manifest never blocks the engine" m3.isEmpty s!"{m3}"

/-- a press and its release in ONE frame (a trackpad tap) act, on every kind of target:
tabs, a tab's ×, a tree row, a status item, a panel pill, the activity bar, a title button and the
editor text (the stub shell's frame = one `pollInput` batch, as the native view's event queue). -/
def tapTargets (check : Check) : IO Unit := do
  let base := PixelChrome.guiDocs 1440 900 #["/w/a.lean", "/w/b.lean", "/w/c.lean"]
  let base :=
    { base with tree :=
      (base.tree.setChildren "/w" #[("src", true), ("a.lean", false), ("b.lean", false)]).1 }
  -- a tap the shell cannot deliver (a target it does not resolve throws) is a failed check of
  -- its own, never an error that ends the run
  let tap (st : State) (t : String) : IO (Except String State) := do
    try
      let (r, b) ← PixelChrome.pxShell 1440 900
      let some sh ← IdeilGui.step b {} { st := { st with pxGeom := none } }
        | return .error "the shell ended at its first frame"
      r.events.set #[.mouse { kind := .press, button := .left, col := 0, row := 0, target := t },
        .mouse { kind := .release, button := .left, col := 0, row := 0, target := t }]
      let some sh ← IdeilGui.step b {} sh | return .error "the shell ended at the tap"
      return .ok sh.st
    catch e => return .error (toString e)
  let tapCheck (st : State) (t name : String) (ok : State → Bool) (detail : State → String) :
      IO Unit := do
    match ← tap st t with
    | .ok s => check name (ok s) (detail s)
    | .error e => check name false s!"tap on {t}: {e}"
  tapCheck base "tab:b.lean" "tap on a tab: it becomes active"
    (·.cur.doc.path.toString == "/w/b.lean") (·.cur.doc.path.toString)
  tapCheck base "tab.close:c.lean" "tap on a tab's ×: it closes"
    (fun s => s.docs.size == 2 && !s.docs.any (·.doc.path.toString == "/w/c.lean"))
    (s!"{·.docs.size}")
  tapCheck base "tree:src" "tap on a tree row: selected"
    (fun s => ((s.tree.rows[s.tree.sel]?).map (·.node.name)) == some "src") (s!"{·.tree.sel}")
  tapCheck base "status:gotoLine" "tap on a status item: Go to Line opens"
    (·.overlay.isSome) fun _ => ""
  tapCheck base "activity:explorer" "tap on the activity bar: Explorer hides the side bar"
    (!·.prefs.sidebar) fun _ => ""
  tapCheck base "title.panel" "tap on a title button: the panel opens"
    (·.build.visible != base.build.visible) fun _ => ""
  let sp := { base with build := { base.build with visible := true } }
  let pills := (PxPanel.pills sp ((layout sp).px.get!)).filter (·.tab != sp.panel.tab)
  match pills[0]? with
  | some pl =>
    let n := s!"panel.tab:{(pl.label.splitOn ":").head!.map fun c => if c == ' ' then '_' else c}"
    tapCheck sp n s!"tap on a panel pill ({n}): its view" (·.panel.tab == pl.tab)
      fun _ => ""
  | none => check "panel pills present" false s!"{(PxTargets.targets sp).map (·.1)}"
  tapCheck base "text:def_b" "tap on the editor text: the caret on that line"
    (·.buf.cursor.line == 1) (s!"{·.buf.cursor.line}")

/-- the side bar keeps its rows beside a tall (maximised) panel: the panel spans under the
editor area only (VS Code's `workbench.panel.alignment` = center), the Explorer's tree and the
Outline section keep the side bar's full height. -/
def sidebarBesidePanel (check : Check) : IO Unit := do
  let base := PixelChrome.guiDocs 1440 900 #["/w/a.lean"]
  let h0 := (layout base).sidebar.h
  for n in [6, 20, 40, 200] do
    let s :=
      { base with build := { base.build with visible := true },
                  prefs := { base.prefs with panelRows := some n } }
    let (cols, rows) := PxFrame.gridFor s s.pxGeom.get!
    let s := { s with cols, rows }
    let l := layout s
    check
      s!"panel {n} rows: the side bar keeps its {h0} rows (panel {l.panel.h} rows, beside \
      it)"
      (l.panel.h > 0 && l.sidebar.h == h0 && l.panel.x ≥ l.sidebar.x + l.sidebar.w)
        s!"side {l.sidebar.h} panel {l.panel.h}"
    let p := l.px.get!
    check
      s!"panel {n} rows: the Outline section still shown; the panel card right of the side \
      bar card"
      ((PxSide.rows s l).any (·.label == "Outline") && p.panel.x ≥ p.sidebar.x + p.sidebar.w &&
        p.sidebar.y + p.sidebar.h ≥ p.panel.y + p.panel.h) ""

/-- a press on the right half of a glyph puts the caret after it (nearest boundary), for
wide glyphs and combining marks too. -/
def caretRounding (check : Check) : IO Unit := do
  let n := Ideil.Term.listColNearest
  check "listColNearest: halves of a narrow glyph"
    (n "def".toList 125 == 1 && n "def".toList 175 == 2 && n "def".toList 0 == 0 && n "def".toList
      350 == 3 && n "def".toList 520 == 5) ""
  check "listColNearest: a wide glyph (two cells) rounds at its middle"
    (n "中x".toList 60 == 0 && n "中x".toList 99 == 0 && n "中x".toList 110 == 1 && n "中x".toList
      160 == 1 && n "中x".toList 260 == 2) ""
  check "listColNearest: a combining mark stays with its base"
    (n "e\u0301x".toList 75 == 2 && n "e\u0301x".toList 25 == 0) ""
  -- end to end: a press at 75 % of the `e` of `def a := 1` (the editor's tile, its point) → after
  -- it
  let s := PixelChrome.guiDocs 1440 900 #["/w/a.lean"]
  let l := layout s
  let p := l.px.get!
  let some t := PxLayout.tileOf? (PxFrame.tiles s) (l.text.x + 1)
    l.text.y | check "tile" false ""; return
  let cw := p.geom.cellW
  let at_ (pct : Nat) : Nat × Nat :=
    ((t.x * 100 + (l.text.x + 1 - t.src.x) * cw + pct * cw / 100 + 50) / 100, p.textTop + 4)
  let press (xy : Nat × Nat) : State :=
    let m := IdeilGui.remapMouse (VM.Hit.Map.of s)
      { kind := .press, button := .left, col := 0, row := 0, pt := some xy }
    (update (update s (.mouse m)).1 (.mouse { m with kind := .release })).1
  let s75 := press (at_ 80)
  let s25 := press (at_ 20)
  check "a press at 80 % of `e` → caret after it (Col 3); at 20 % → before it (Col 2)"
    (s75.buf.cursor.col == 2 && s25.buf.cursor.col == 1)
      s!"{s75.buf.cursor.col} {s25.buf.cursor.col}"

/-- a single press on a file in the Explorer opens it and keeps the keyboard focus in the
tree (F2 then renames the file); a double press moves the focus to the editor. -/
def treeFocus (check : Check) : IO Unit := do
  withTempDir fun tmp => do
    IO.FS.writeFile (tmp / "a.lean") "def a := 1\n"
    IO.FS.writeFile (tmp / "b.lean") "def b := 2\n"
    let s0 := PixelChrome.guiDocs 1440 900 #[(tmp / "a.lean").toString]
    let s0 :=
      { s0 with tree :=
        ((FileTree.ofRoot tmp tmp).setChildren tmp #[("a.lean", false), ("b.lean", false)]).1 }
    let (r, b) ← PixelChrome.pxShell 1440 900
    let some sh ← IdeilGui.step b {}
      { st := { s0 with pxGeom := none } } | check "shell" false ""; return
    r.events.set
      #[.mouse { kind := .press, button := .left, col := 0, row := 0, target := "tree:b.lean" },
      .mouse { kind := .release, button := .left, col := 0, row := 0, target := "tree:b.lean" }]
    let some sh ← IdeilGui.step b {} sh | check "shell 2" false ""; return
    let some sh ← IdeilGui.step b {} sh | check "shell 3" false ""; return
    check "a single press on b.lean: it opens, the focus stays in the tree"
      (sh.st.cur.doc.path.toString.endsWith "b.lean" && sh.st.focus == .sidebar)
        s!"{sh.st.cur.doc.path} {repr sh.st.focus}"
    r.events.set #[.key (.fn 2) {}]
    let some sh2 ← IdeilGui.step b {} sh | check "shell 4" false ""; return
    check "in the tree: Explorer rename of b.lean (not Rename Symbol)"
      ((sh2.st.treeOp?.map (·.path.fileName)) == some (some "b.lean") && sh2.st.buf.lines ==
        sh.st.buf.lines) sh2.st.message
    check "in the tree: the inline rename input on the row"
      ((PxTargets.find? sh2.st "tree.input").isSome) ""

/-- the terminal's Ctrl-T on a Lean file whose header fails (the engine answers no
symbols): the syntactic outline, never `No symbols`. -/
def terminalOutline (check : Check) : IO Unit := do
  let txt := "import Mathlib\n\ntheorem a : True := trivial\n\ntheorem b : True := trivial\n"
  let base : State := State.ofDoc { doc := { path := "/w/P.lean" }, buf := Buffer.ofString txt } 120
    30
  let s1 := (Command.run .outline base).1
  let n (s : State) : Nat := match s.overlay with | some (.quickPick q) => q.symbols.size | _ => 0
  let id := (s1.navReq?.map (·.id)).getD 0
  let (s2, _) := update (s1.applyEngineUpdate { symbols := some (id, #[]) }) (.tick 2)
  check
    "terminal Ctrl-T: the scanner's two theorems at once and after an empty engine answer"
    (!base.isGui && n s1 == 2 && n s2 == 2) s!"{n s1} {n s2}"

/-- the macOS text-navigation keys in the GUI editor (VS Code's defaults on macOS); the
terminal keeps its keys. -/
def macKeys (check : Check) : IO Unit := do
  let txt := "def a := 1\n  def bb := 22\ndef c := 3\n"
  let g : State :=
    { State.ofDoc { doc := { path := "/w/a.lean" },
                    buf := Buffer.ofString txt } 120 30 with isGui := true }
  let at_ (s : State) (l c : Nat) : State := s.setBuf (s.buf.setCursor ⟨l, c⟩)
  let k (s : State) (key : Key) (m : Mods) : State := (update s (.key key m)).1
  let cmd : Mods := { ctrl := true, cmd := true }
  let s0 := at_ g 1 8
  let p (s : State) := (s.buf.cursor.line, s.buf.cursor.col)
  check "Cmd-Up / Cmd-Down: the file's top / bottom"
    (p (k s0 .up cmd) == (0, 0) && p (k s0 .down cmd) == (3, 0))
      s!"{p (k s0 .up cmd)} {p (k s0 .down cmd)}"
  check "Cmd-Left: the first non-blank, again: column 0; Cmd-Right: the line's end"
    (p (k s0 .left cmd) == (1, 2) && p (k (k s0 .left cmd) .left cmd) == (1, 0) &&
      p (k s0 .right cmd) == (1, 14)) s!"{p (k s0 .left cmd)}"
  check "Option-Left / Option-Right: by word"
    (p (k s0 .left { alt := true }) == (1, 6) && p (k s0 .right { alt := true }) == (1, 11))
      s!"{p (k s0 .left { alt := true })} {p (k s0 .right { alt := true })}"
  let sel := k s0 .up { cmd with shift := true }
  check "Shift variants select (Cmd-Shift-Up: to the top, the anchor kept)"
    (p sel == (0, 0) && sel.anchor == some ⟨1, 8⟩) ""
  let del := k s0 .backspace cmd
  check "tab strip: Cmd-Backspace deletes to the line's start after tab changes"
      (del.buf.getLine 1 == " := 22")
    (del.buf.getLine 1)
  let t : State := at_ (State.ofDoc { doc := { path := "/w/a.lean" }, buf := Buffer.ofString txt }
    120 30) 1 8
  check "the terminal keeps Alt-Left (Go Back, not word left)"
    (p (k t .left { alt := true }) == (1, 8)) s!"{p (k t .left { alt := true })}"

/-- Cmd-J toggles the panel (its tab kept); the tab menu's Close to the Right / Close
Saved / Close All (unsaved tabs stay). -/
def parity (check : Check) : IO Unit := do
  let g := PixelChrome.guiDocs 1440 900 #["/w/a.lean", "/w/b.lean", "/w/c.lean", "/w/d.lean"]
  let k (s : State) : State := (update s (.key (.ctrl 'j') { ctrl := true, cmd := true })).1
  let g1 := { g with panel := { g.panel with tab := .problems } }
  let s1 := k g1
  let s2 := k s1
  check "Cmd-J shows the panel on its tab, again hides it"
    (s1.build.visible && s1.panel.tab == .problems && !s2.build.visible) ""
  let items := ContextMenu.forTab 1 true true
  check "the tab menu: Close to the Right, Close Saved, Close All"
    (["Close to the Right", "Close Saved", "Close All"].all fun t => items.any (·.title == t)) ""
  let dirty := g.docs.modify 3 fun d => { d with doc := { d.doc with dirty := true } }
  let gd := { g with docs := dirty, active := 1 }
  let r := (gd.runMenuAction Command.run (.closeRight 1)).1
  check "Close to the Right of b.lean: c.lean closes, the unsaved d.lean stays"
    (r.docs.map (·.doc.path.toString) == #["/w/a.lean", "/w/b.lean", "/w/d.lean"] &&
      r.cur.doc.path.toString == "/w/b.lean") s!"{r.docs.map (·.doc.path)}"
  -- the split button with two groups: no join, IDEiL's maximum said
  let sp := (Command.run .splitEditor g).1
  let some st2 := (PxTabs.strips sp)[1]? | check "second strip" false ""; return
  let some (_, b2) := (PxTabs.actionBoxes st2).find?
    (·.1 == PxTabs.cpSplit) | check "split box" false ""; return
  check
    "the second group's split button splits (no join): Split Editor, which says two groups \
    is the maximum"
    (PxTabs.actionAt? sp (b2.x + 2) (b2.y + 2) == some (.inl .splitEditor) &&
     ((Command.run .splitEditor sp).1.message.startsWith "The editor is already split") &&
       (Command.run .splitEditor sp).1.isSplit) ""
  let a := (gd.runMenuAction Command.run .closeAll).1
  check "Close All keeps only the unsaved tab"
    (a.docs.map (·.doc.path.toString) == #["/w/d.lean"]) s!"{a.docs.map (·.doc.path)}"

/-- the session keeps each tab's editor group and the window size; a restore splits the
editor again (the first right-group tab to arrive) and asks for the window size. -/
def sessionGroups (check : Check) : IO Unit := do
  let g := PixelChrome.guiDocs 1300 850 #["/w/a.lean", "/w/b.lean", "/w/c.lean"]
  let g := { g with tree := FileTree.ofRoot "/w" "/w" }
  let sp := (g.moveTabToOther 2).1  -- c.lean to a right group (focused)
  let some sess := Session.ofState sp | check "session" false ""; return
  let grp := sess.tabs.map fun t => (t.path, t.group)
  check "the session: each tab's group, the window size"
    (grp.contains ("/w/c.lean", 1) && grp.contains ("/w/a.lean", 0) && grp.contains ("/w/b.lean", 0)
      && sess.window == some (1300, 850)) s!"{grp} {sess.window}"
  let txt := sess.toText
  check "the session file round-trips the groups and the window"
    ((Session.ofText txt).map (fun x => (x.tabs.map (·.group), x.window)) ==
      some (sess.tabs.map (·.group), sess.window)) txt
  -- restore into a fresh state: the opens come left first; the right one splits on arrival
  let fresh := { (PixelChrome.guiDocs 900 600 #["/w/x.lean"]) with
    tree := FileTree.ofRoot "/w" "/w" }
  let (r, cmds) := fresh.applySession sess false
  let opened := cmds.filterMap fun c => match c with | .openFile p .. => some p.toString | _ => none
  check "restore: the window size asked for, the right group's tab after the left ones"
    (r.windowWant == some (1300, 850) && r.sessionRight.contains "/w/c.lean" &&
     (opened.idxOf? "/w/c.lean").any (fun i => (opened.idxOf? "/w/a.lean").any (· < i)))
       s!"{opened} {r.sessionRight}"
  let st0 :=
    { (PixelChrome.guiDocs 900 600 #["/w/a.lean", "/w/b.lean", "/w/c.lean"]) with active := 2 }
  let st1 := st0.splitRestored #["/w/c.lean"]
  check "startup restore: c.lean's right group again, focused (it was the active tab)"
    (st1.isSplit && st1.activeGroup == 1 && st1.docs.size == 1 && st1.cur.doc.path.toString ==
      "/w/c.lean" &&
     ((st1.other?.map (·.docs.size)).getD 0) == 2) ""
  let arrive (s : State) (p : String) : State :=
    (s.openDoc
      { doc := { path := (System.FilePath.mk p) }, buf := Buffer.ofString "x\n" }).takeSessionGroup
      p
  let r1 := arrive (arrive (arrive r "/w/a.lean") "/w/b.lean") "/w/c.lean"
  check "restore: c.lean arrives in a right group, a.lean and b.lean stay left"
    (r1.isSplit && r1.cur.doc.path.toString == "/w/c.lean" &&
      ((r1.other?.map (·.docs.map (·.doc.path.toString))).getD #[]).contains "/w/a.lean") ""

/-- quick open leaves out what the root's `.gitignore` ignores, and `_out` / `.lake`. -/
def quickOpenIgnore (check : Check) : IO Unit := do
  let gi := ".lake/\n/build/\n*.olean\n/_out/\n.vscode/*\n!.vscode/extensions.json\ndocs/**/tmp\n"
  let rs := Ideil.Project.Ignore.parse gi
  let ig := Ideil.Project.Ignore.ignored rs
  check "gitignore rules: anchored dirs, names at any depth, globs, negation"
    (ig "_out" true && !ig "src/_out" true && ig "build" true && !ig "a/build" true &&
      ig "A/B.olean" false &&
     ig ".vscode/settings.json" false && !ig ".vscode/extensions.json" false && !ig "_out" false &&
       !ig "A/B.lean" false) ""
  withTempDir fun tmp => do
    IO.FS.writeFile (tmp / ".gitignore") "/_out/\n*.log\n"
    for d in ["_out/html", "R", "blue/_out"] do IO.FS.createDirAll (tmp / d)
    for f in ["_out/html/PartialSums.html", "R/PartialSums.lean", "R/x.log", "blue/_out/k.lean",
      "top.lean"] do IO.FS.writeFile (tmp / f) ""
    let all ← Ideil.Project.Tree.walk tmp
    let qo ← Ideil.Project.Tree.walk tmp (rules := ← Ideil.Project.Tree.quickOpenRules tmp)
    check "quick open's scan: the sources, no _out (gitignored, and a default) nor *.log"
      (all.contains "_out/html/PartialSums.html" && qo.contains "R/PartialSums.lean" && qo.contains
        "top.lean" &&
       !qo.any (·.endsWith ".html") && !qo.contains "R/x.log" && !qo.contains "blue/_out/k.lean")
         s!"{qo}"

/-- the gear opens a Manage menu beside it (bottom-left), not the ≡ menu at the top. -/
def gearMenu (check : Check) : IO Unit := do
  let s := PixelChrome.guiDocs 1440 900 #["/w/a.lean"]
  let s1 := (Command.run .manageMenu s).1
  let boxes := PxMenu.boxes s1
  -- the pointer on the second row: only that row highlighted
  if let some b := boxes[0]? then
    let r2 := PxMenu.rowRect b 1
    let ops := PxMenu.ops { s1 with hoverPt := some (r2.x + 5, r2.y + 5) }
    let selBg := s1.theme.bgOr .menuSel s1.theme.accent.fg
    let hl := ops.filter fun | .rect _ _ _ _ c 6 => c == selBg | _ => false
    check "note: a menu under the pointer highlights the hovered row only"
      (hl.size == 1) s!"{hl.size}"
  check "the gear's Manage menu: Command Palette… first, its box in the window's lower-left"
    ((match s1.overlay
      with | some (.contextMenu m) => (m.items[0]?.map (·.title)) == some "Command Palette…"
           | _ => false) &&
     (boxes[0]?.any fun b => b.box.x < 400 && b.box.y > 900 / 2))
       s!"{boxes.map fun b => (b.box.x, b.box.y)}"

/-- a scrolled tab's target is cut to the strip (it never reaches under the side bar). -/
def tabClip (check : Check) : IO Unit := do
  let names := (List.range 30).toArray.map fun i => s!"/w/File_{i}.lean"
  let s := PixelChrome.guiDocs 1000 700 names
  let s := { s with active := 29 }
  let s := s.syncTabScroll
  let some st := (PxTabs.strips s)[0]? | check "strip" false ""; return
  let ts := (PxTabs.targets s).filter (·.1.startsWith "tab:")
  check "every tab: target inside the strip's horizontal extent (or wholly scrolled out)"
    (ts.all fun (_, r) => r.x ≥ st.rect.x || r.x + r.w ≤ st.rect.x)
      s!"{ts.map fun (n, r) => (n, r.x, r.w)} strip {st.rect.x}"

/-- Explorer delete moves to the Trash (`IDEIL_TRASH=<dir>` here), with VS Code's wording.
-/
def trash (check : Check) : IO Unit := do
  let s := { (PixelChrome.guiDocs 1440 900 #["/w/a.lean"]) with trashOn := true }
  let d := s.treeDeleteDialog "/w/a.lean" false
  check "the Delete dialog with a Trash: VS Code's wording, Move to Trash"
    ((d.dialog?.map (·.body)) == some #["Are you sure you want to delete 'a.lean'?",
      "You can restore this file from the Trash."] &&
     ((d.dialog?.map (·.buttons.map (·.1))) == some #["Move to Trash", "Cancel"])) ""
  withTempDir fun tmp => do
    IO.FS.createDirAll (tmp / "trash")
    IO.FS.writeFile (tmp / "x.lean") "x"
    IO.FS.writeFile (tmp / "y.lean") "y"
    let t1 ← Ideil.Project.Tree.moveToTrashWith (some (tmp / "trash").toString) (tmp / "x.lean")
    let t2 ← Ideil.Project.Tree.moveToTrashWith (some "off") (tmp / "y.lean")
    check "moveToTrash: into the Trash (restorable); IDEIL_TRASH=off deletes as before"
      (t1 && (← (tmp / "trash" / "x.lean").pathExists) && !(← (tmp / "x.lean").pathExists) &&
       !t2 && !(← (tmp / "y.lean").pathExists)) ""
    -- a second item of the same name: a free name beside the first, which is kept
    IO.FS.writeFile (tmp / "x.lean") "x2"
    IO.FS.createDirAll (tmp / "book" / "sub")
    let t3 ← Ideil.Project.Tree.moveToTrashWith (some (tmp / "trash").toString) (tmp / "x.lean")
    let t4 ← Ideil.Project.Tree.moveToTrashWith (some (tmp / "trash").toString) (tmp / "book")
    IO.FS.createDirAll (tmp / "book")
    let t5 ← Ideil.Project.Tree.moveToTrashWith (some (tmp / "trash").toString) (tmp / "book")
    check "moveToTrash: a second item of one name gets a free name; the first is kept"
      (t3 && t4 && t5 && (← IO.FS.readFile (tmp / "trash" / "x.lean")) == "x" &&
       (← IO.FS.readFile (tmp / "trash" / "x 2.lean")) == "x2" &&
       (← (tmp / "trash" / "book" / "sub").pathExists) && (← (tmp / "trash" / "book 2").pathExists))
      ""
  check "trashName: the name, then a number before the extension"
    ([1, 2, 3].map (Ideil.Project.Tree.trashName "a.lean") == ["a.lean", "a 2.lean", "a 3.lean"] &&
     Ideil.Project.Tree.trashName "book" 2 == "book 2" &&
     Ideil.Project.Tree.trashName ".hidden" 2 == ".hidden 2" &&
     Ideil.Project.Tree.trashName "a.tar.gz" 2 == "a.tar 2.gz") ""

/-- The side bar's minimum is 170 points (a drag left stops there, and snaps
the side bar shut more than half the minimum below it, as VS Code's split view); Go
Forward is dimmed and takes no hover pill without a place to go. -/
def visualS3 (check : Check) : IO Unit := do
  let s := PixelChrome.guiDocs 1440 900 #["/w/a.lean"]
  let l := layout s
  let d := { s with drag := some .sidebarBorder }
  let dragTo (x : Nat) : State :=
    (update d (.mouse { kind := .drag, button := .left, col := l.sidebar.x + 1, row := 5,
                        pt := some (x, 300) })).1
  -- up to half its minimum below it (85 points) the sash stops at 170; further it snaps shut
  -- (VS Code's split view)
  let d1 := dragTo 140
  check "the side bar's minimum: 170 points" (d1.prefs.sidebarPt == 170 && d1.prefs.sidebar)
    s!"{d1.prefs.sidebarPt}"
  let d2 := dragTo 60
  check "a drag far below the minimum snaps the side bar shut, its width kept"
    (!d2.prefs.sidebar && l.sidePt > 170 && d2.prefs.sidebarPt == l.sidePt)
    s!"{d2.prefs.sidebar} {d2.prefs.sidebarPt} {l.sidePt}"
  let some (_, _, b, _) := (PxTitle.items s).find?
    (·.1 == PxTitle.Target.forward) | check "forward" false ""; return
  let ops := PxTitle.ops { s with hoverPt := some (b.x + 3, b.y + 3) }
  check "Go Forward without forward history: no hover pill under the pointer"
    (!ops.any fun | .rect x y w h _ _ => x == b.x && y == b.y && w == b.w && h == b.h | _ => false)
      ""

/-- Quick open's file rows show the file name first, its folder dimmed after it. -/
def quickOpenRows (check : Check) : IO Unit := do
  let s := PixelChrome.guiDocs 1440 900 #["/w/a.lean"]
  let s := { s with tree := FileTree.ofRoot "/w" "/w", scan := some #["Review/Basic.lean"] }
  let s := (Command.run .quickOpen s).1
  let ops := PxPick.ops s
  let texts := ops.filterMap fun | .text _ _ t _ _ _ _ => some t | _ => none
  check "quick open: `Basic.lean` then a dim `Review`, not `Review/Basic.lean`"
    (texts.contains "Basic.lean" && texts.contains "Review" && !texts.contains "Review/Basic.lean")
      s!"{texts}"

/-- The stale hover pill: the window moved / resized under a still
pointer now outside it (`c/ideil_gui_ninput.m` marks it, `Mouse.takeLeft` reads it) → the hover
goes. -/
def hoverAfterMove (check : Check) : IO Unit := do
  let mv : UInt32 := 0x1D  -- kind 5 (moved), button 3 (none)
  let words : Array UInt32 := #[mv ||| Mouse.leftBit, 0, 0, mv, 40, 60]
  let (rest, left) := Mouse.takeLeft words
  let (rest0, left0) := Mouse.takeLeft #[mv, 40, 60]
  check "takeLeft: the marker is taken out, the motion after it kept"
    (left && rest == #[mv, 40, 60] && !left0 && rest0 == #[mv, 40, 60] &&
     (Mouse.decodePt 10 20 200 none rest).size == 1) s!"{rest}"
  let (_, b) ← PixelChrome.pxShell 1440 900
  let st := { (PixelChrome.guiDocs 1440 900 #["/w/a.lean"]) with pxGeom := none }
  let some sh ← IdeilGui.step b {} { st } | check "shell" false ""; return
  let sh := { sh with st := { sh.st with hoverPt := some (300, 20) } }
  let some kept ← IdeilGui.step b {} sh | check "shell 2" false ""; return
  check "no marker and no pointer reading: the hover point stays"
    (kept.st.hoverPt == some (300, 20)) s!"{kept.st.hoverPt}"
  let some gone ← IdeilGui.step { b with pointerLeft := pure true } {}
    sh | check "shell 3" false ""; return
  check "the window moved away from under the pointer: no hover point (no stale pill)"
    gone.st.hoverPt.isNone s!"{gone.st.hoverPt}"

/-- The regression checks of the module. -/
def run (check : Check) : IO Unit := do
  hoverAfterMove check
  quickOpenRows check
  visualS3 check
  trash check
  tabClip check
  gearMenu check
  quickOpenIgnore check
  sessionGroups check
  parity check
  macKeys check
  terminalOutline check
  treeFocus check
  caretRounding check
  packageDirs check
  tapTargets check
  sidebarBesidePanel check

end TabStripRegressions
