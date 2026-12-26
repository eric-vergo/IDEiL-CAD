/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.App
import Ideil.UI.PxTrust
import LeanTests.TrustPrompt
import LeanTests.PixelHitPath
import LeanTests.SymlinkScanDeleteDialogs
import LeanTests.ProductBuild
import Ideil.Kernel.Verify
import Ideil.Project.Recovery
import LeanTests.Support.TempDir
import LeanTests.Support.Check
import LeanTests.Support.Events
import LeanTests.Support.Mouse
import Ideil.UI.Panel

/-!
# Workspace trust as a user meets it: the banner, the close request, the prompt after a menu

Run from `LeanTests/Gui.lean`'s `main` (`ideil-gui-test`; `IDEIL_TRUST_FIXES_ONLY=1` runs this
module
with the other modules of the same fixes).

1. **The banner is readable in every shipped theme** (`PxTrust.colors`): its text on its
   background reaches 4.5:1 (WCAG's figure for text) in each of `ThemeSpec.presets`, IDEiL Light
   included, and the colours the painter draws are those; a theme whose list selection pairs
   badly still gets a readable foreground.
2. **The close request is never swallowed** (`State.dialogLeave`): with recovery copies
   off and the trust prompt up, the window's close button quits (the prompt closes unanswered,
   nothing is recorded); with an unsaved buffer it asks the quit question instead; the quit
   question itself still quits on a second close request.
3. **The prompt after a menu command**: a menu command closes the trust prompt without an
   answer; the banner's **Trust…** then opens it again, and its **Trust** records the folder.
4. **Names read as themselves** (`Ideil.Core.Invisible`, `Screen.safeChar`): a file name holding a
   line separator, a soft hyphen or another character that shows as nothing, or a C0 control,
   shows a marker or the control's picture (`␇`, `␛`) in the tab, the Explorer, Problems, the
   breadcrumbs and the terminal UI's cells, never the character itself and never a plain blank (a
   tab stays a blank, as in VS Code); the editor's text marks the same set; the Problems scan
   finds the new characters through its byte check.
5. **The product ignores the remaining test variables** (`Ideil.Rt.TestHooks`): the kernel checker
   folder (`IDEIL_TOOLCHAIN`), the native dialogs' switch, the web tab's test page, its handling of
   other sites and the documentation site are hooks: a test build's table gives them, the
   product's absence of one leaves IDEiL's own checker (its toolchain's `bin`), and the names are
   among those `scripts/product-check.sh static` looks for in the shipped binaries.
6. **The panel's toolbar never covers a tab** (`PxPanel.pills`): in a 700 × 450 point window, on
   every panel tab, each drawn tab ends left of the header's buttons and the active tab is drawn;
   in a wide window every tab is drawn where it was.
7. **A recovery copy of a folder that is gone is shown, not kept for good**
   (`Recovery.loadFor`): a start without a folder restores the unsaved copy of a file whose
   workspace root no longer exists, with its notice, as VS Code restores the backups of a missing
   folder in an empty window; a start in another folder leaves it alone, and a copy of a root that
   still exists is never taken.
8. **Stop Trusting** (`Workspace: Manage Trust…` on a trusted folder): the dialog shows the
   folder's state and the trusted folders that cover it, with **Stop Trusting** and **Close**
   (Close selected); Stop Trusting removes exactly those records; its answer puts the folder in
   restricted mode at once with its banner, without the prompt, stops the site and a build,
   restarts the engine (whose start path then refuses) and checks again. With the real store a
   parent folder's record is listed and removed too.
-/

namespace LeanTests.TrustFixes

open LeanTests.Support (Check evs hasJob cmd)
open LeanTests.Support.Mouse (press)
open LeanTests.TrustPrompt (base answered pressButton)
open Ideil.Core Ideil.Term Ideil.UI

/-- An explicit colour's 8-bit value. -/
def rgb? : Color → Option Ideil.Core.Color.Rgb
  | .rgb r g b => some ⟨r, g, b⟩
  | _ => none

/-- The contrast of two explicit colours (`0` when either is not one). -/
def ratio (a b : Color) : Float :=
  match rgb? a, rgb? b with
  | some x, some y => Ideil.Core.Color.contrast x y
  | _, _ => 0

/-! ## 1. The banner's colours -/

/-- The banner's pair in every shipped preset, and in a theme whose selection pairs badly. -/
def banner (check : Check) : IO Unit := do
  for sp in ThemeSpec.presets do
    let th := Theme.ofSpec sp {}
    let (bg, fg) := PxTrust.colors th
    let r := ratio fg bg
    check s!"banner: text on background at least 4.5:1 in {sp.name}"
      (r ≥ 4.5) s!"{repr fg} on {repr bg}: {r}"
  -- the painter draws exactly that pair (the band and the notice), in IDEiL Light
  let s0 := PixelHitPath.scene 1280 800 #["/w/proj/A.lean"]
  let s0 := { s0 with tree := FileTree.ofRoot "/w/proj" "/", trust := { enabled := true } }
  let (s, _) := answered (PixelHitPath.settle (evs s0 [.focus false]).1)
  let (s, _) := pressButton s "Stay restricted"
  let s := PixelHitPath.settle (s.setTheme ThemeSpec.ideilLight)
  let (bg, fg) := PxTrust.colors s.theme
  let ops := PxTrust.ops s
  let band := ops.any fun | .rect _ _ _ _ c .. => c == bg | _ => false
  let text := ops.any fun | .text _ _ t _ c .. => c == fg && t.startsWith "Restricted" | _ => false
  check "banner: the painter draws its band and notice in that pair (IDEiL Light)"
    (!ops.isEmpty && band && text) s!"{ops.size} ops"
  -- a selection whose own foreground is unreadable on it: white or black instead
  let bad := ThemeSpec.ideilLight.set .listActiveSel
    { fg := .rgb 0x40 0x40 0x40, bg := .rgb 0x00 0x69 0x90 }
  let (bg, fg) := PxTrust.colors (Theme.ofSpec bad {})
  check "banner: a theme whose selection pairs badly still gets a readable foreground"
    (ratio fg bg ≥ 4.5) s!"{repr fg} on {repr bg}"

/-! ## 2. The close request -/

/-- The window's close button with recovery copies off. -/
def closeRequest (check : Check) : IO Unit := do
  let (s, _) := answered (base)
  let s := { s with backupsOn := false }
  check "close request: the trust prompt is up (the case under test)"
    ((s.dialog?.map (·.title)) == some TrustPrompt.title) ""
  let (s1, c1) := update s .closeRequest
  check "close request, recovery off, trust prompt up: the app quits, nothing is recorded"
    (c1.contains .quit && s1.dialog?.isNone && !hasJob c1 (· matches .grantTrust ..)) s!"{repr c1}"
  -- an unsaved buffer: the quit question, not a silent quit
  let (d, _) := evs (base) [.key (.char 'x') {}]
  let (d, _) := answered d
  let d := { d with backupsOn := false }
  let (d1, c2) := update d .closeRequest
  check "close request, recovery off, unsaved buffer: the quit question replaces the prompt"
    (!c2.contains .quit && d1.mode == .confirmQuit &&
      (d1.dialog?.map (·.title)) != some TrustPrompt.title) s!"{repr d1.mode}"
  let (d3, c3) := update d1 .closeRequest
  check "close request on the quit question: ignored, the question stays (no quit request \
      answers it)"
    (!c3.contains .quit && d3.mode == .confirmQuit && d3.dialog?.isSome) ""

/-! ## 3. The prompt after a menu command -/

/-- A menu command closes the prompt; the banner's Trust… opens it again. -/
def afterMenu (check : Check) : IO Unit := do
  let (s, _) := answered (base)
  let (s1, c1) := cmd s .toggleTerminal
  check "menu command: the trust prompt closes without an answer"
    (s1.dialog?.isNone && !hasJob c1 (· matches .grantTrust ..)) ""
  let (s1, _) := evs s1 [.focus false, .focus false]
  check "menu command: the prompt is not shown again by itself in this session"
    (s1.dialog?.isNone) ""
  let lb := (layout s1).banner
  let (tx, _, _) := Banner.cols lb
  let (s2, _) := evs s1 [press (tx + 1) lb.y]
  check "menu command: the banner's Trust… still opens the prompt"
    ((s2.dialog?.map (·.title)) == some TrustPrompt.title) ""
  let (_, c3) := pressButton s2 "Trust"
  check "menu command: Trust in the reopened prompt records the folder"
    (hasJob c3 (· == .grantTrust #["/w/proj"])) s!"{repr c3}"

/-! ## 4. Names -/

/-- The names that read as other names before, and how each is shown. -/
def oddNames : Array (String × String) :=
  #[("ls\u2028sep.lean", "ls▯sep.lean"), ("shy\u00ADx.lean", "shy▯x.lean"),
    ("bell\x07.lean", "bell␇.lean"), ("esc\x1b[31mred.lean", "esc␛[31mred.lean"),
    ("cgj\u034Fx.lean", "cgj▯x.lean"), (s!"tag{Char.ofNat 0xE0041}x.lean", "tag▯x.lean"),
    ("hf\u3164x.lean", "hf▯x.lean"), ("del\x7Fx.lean", "del␡x.lean")]

/-- Shown names in the pixel chrome and the cells, the shared function, the editor's set. -/
def names (check : Check) : IO Unit := do
  for (raw, shown) in oddNames do
    check s!"names: safeText shows {shown.quote} for its name"
      (Ideil.Term.Screen.safeText raw == shown) (Ideil.Term.Screen.safeText raw).quote
    let (texts, _) ← LeanTests.SymlinkScanDeleteDialogs.drawn
      (LeanTests.SymlinkScanDeleteDialogs.bidiState raw)
    let withName := texts.filter fun l => (l.splitOn shown).length > 1
    check s!"names: the tab, the Explorer, Problems and the breadcrumbs show {shown.quote}"
      (withName.size ≥ 4) s!"{withName.size}: {texts.extract 0 8}"
  check "names: a tab in a name stays a blank (as in VS Code)"
    (Ideil.Term.Screen.safeText "tab\tname.lean" == "tab name.lean") ""
  -- the terminal UI's cells: the Explorer lists the name with its marker
  let d : EditorDoc := { doc := { path := "/w/A.lean" }, buf := Buffer.ofString "def a\n" }
  let s : State := { docs := #[d], cols := 100, rows := 30 }
  let s := { s with tree := FileTree.ofRoot "/w" "/", prefs := { s.prefs with sidebar := true } }
  let s := { s with tree := (s.tree.setChildren "/w"
    #[("ls\u2028sep.lean", false), ("bell\x07.lean", false)] 20).1 }.initTheme {}
  let rows := (LeanTests.Support.frame s.prepareFrame).cells.map fun r =>
    String.ofList (r.map (·.ch)).toList
  check "names: the terminal UI's Explorer shows the markers, not the characters"
    (rows.any (·.contains "ls▯sep.lean") && rows.any (·.contains "bell␇.lean") &&
      !rows.any (fun r => r.contains '\u2028' || r.contains '\x07')) ""
  -- the editor's set and the Problems scan are the same set
  for (c, _) in #[('\u00AD', 0), ('\u2028', 0), ('\u034F', 0), (Char.ofNat 0xE0041, 0)] do
    let line := s!"def a := 1 -- x{c}y"
    check s!"names: the Problems scan finds {Ideil.Core.Invisible.describe c} (byte check too)"
      (Ideil.Core.Invisible.mayHold line && Ideil.Core.Invisible.lineCount line == 1 &&
        Ideil.Term.charWidth c == 1) ""
  check "names: Latin-1, other scripts and notation are not flagged (the byte check passes them)"
    (!Ideil.Core.Invisible.mayHold "é ü ñ ∀ ⊢ ℕ 한국어 ᠠ ក ↦ ⟨⟩ αβ" &&
      Ideil.Core.Invisible.lineCount "é ü ñ ∀ ⊢ ℕ 한국어" == 0) ""
  -- the byte check agrees with the character test over every code point up to U+FFFF and the tags
  let mut bad : Array Nat := #[]
  let points := ((List.range 0x10000).filter fun n => n ≥ 0xA0 && (n < 0xD800 || n ≥ 0xE000)) ++
    (List.range 0x80).map (0xE0000 + ·)
  for n in points do
    let c := Char.ofNat n
    let line := s!"a{c}b"
    if Ideil.Core.Invisible.mayHold line != Ideil.Core.Invisible.isFlagged c then bad := bad.push n
  check "names: the byte check and the character test agree on every code point"
    bad.isEmpty s!"{bad.extract 0 8}"

/-! ## 5. The remaining test variables are hooks -/

/-- A test build's table naming a checker folder and the GUI's test switches. -/
def hookTable : Ideil.Rt.TestHooks.Table where
  read
    | .toolchain => pure (some "/fx/tc")
    | .guiNoDialogs => pure (some "1")
    | .webTestUrl => pure (some "file:///fx/page.html")
    | .webExternal => pure (some "tab")
    | .docsBase => pure (some "file:///fx/docs/")
    | _ => pure none
  names := #[]

/-- The checker folder and the GUI's test switches follow the table, and only it. -/
def hooks (check : Check) : IO Unit := do
  let fake : System.FilePath := "/fx/tc/bin/con-leche"
  let hs := #[Ideil.Rt.TestHooks.Hook.toolchain, .guiNoDialogs, .webTestUrl, .webExternal,
    .docsBase]
  LeanTests.ProductBuild.withTable none do
    let vals ← hs.mapM Ideil.Rt.TestHooks.get
    check "hooks, product: the checker folder and the GUI's test switches read nothing"
      (vals.all (·.isNone)) ""
    let p ← try Ideil.Kernel.Verify.checkerPath "con-leche" catch _ => pure "(no toolchain)"
    check "hooks, product: the kernel checker is IDEiL's own toolchain's, never a named folder's"
      (p != fake) p.toString
  LeanTests.ProductBuild.withTable (some hookTable) do
    let p ← Ideil.Kernel.Verify.checkerPath "con-leche"
    check "hooks, test build: the toolchain hook names the checker folder" (p == fake) p.toString
    check "hooks, test build: the GUI's test switches read through the table"
      ((← Ideil.Rt.TestHooks.flag .guiNoDialogs) &&
        (← Ideil.Rt.TestHooks.get .webExternal) == some "tab") ""
  let ns := Ideil.Rt.TestHooks.Hook.all.map Ideil.Rt.TestBuild.envName
  check "hooks: their variables are among the names the product check looks for"
    (["IDEIL_TOOLCHAIN", "IDEIL_GUI_NO_DIALOGS", "IDEIL_WEB_TEST_URL", "IDEIL_WEB_EXTERNAL",
      "IDEIL_DOCS_BASE"].all ns.contains) s!"{ns}"

/-! ## 6. The panel's tabs and its toolbar -/

/-- `s` with the panel open on tab `t`, settled. -/
def onTab (s : State) (t : PanelTab) : State :=
  PixelHitPath.settle { s with build := { s.build with visible := true },
                               panel := { s.panel with tab := t } }

/-- In a small window no drawn tab reaches the toolbar and the active tab is drawn. -/
def panelTabs (check : Check) : IO Unit := do
  let small := PixelHitPath.scene 700 450 #["/w/a.lean"]
  for t in #[PanelTab.build, .problems, .references, .terminal, .search, .scratch] do
    let s := onTab small t
    let l := layout s
    match l.px with
    | none => check s!"panel at 700 x 450 ({repr t}): a pixel layout" false ""
    | some p =>
      let ps := PxPanel.pills s p l
      let right := PxPanel.toolbarLeft s p l
      check s!"panel at 700 x 450 ({repr t}): no tab under the toolbar, the active tab drawn"
        (ps.all (fun pl => pl.box.x + pl.box.w ≤ right) && ps.any (·.tab == t))
        s!"{ps.map fun pl => (pl.label, pl.box.x + pl.box.w)} right {right}"
      if t == .search then
        check "panel at 700 x 450 (Search): the case under test (all tabs would reach the toolbar)"
          ((PxPanel.allPills s p).any fun pl => pl.box.x + pl.box.w > right) ""
  let wide := onTab (PixelHitPath.scene 1440 900 #["/w/a.lean"]) .search
  let l := layout wide
  match l.px with
  | some p =>
    let ps := PxPanel.pills wide p l
    let all := PxPanel.allPills wide p
    check "panel at 1440 x 900: every tab drawn where it was"
      (ps.size == all.size && (ps.zip all).all fun (a, b) => a.box.x == b.box.x) ""
  | none => check "panel at 1440 x 900: a pixel layout" false ""

/-! ## 7. Copies of a folder that is gone -/

/-- A copy planted for a missing root, one for an existing root; starts with and without a
folder. -/
def orphanCopies (check : Check) : IO Unit := LeanTests.Support.withTempDir fun tmp => do
  let saved ← Ideil.Project.Recovery.dirOverride.get
  let rdir := tmp / "recover"
  Ideil.Project.Recovery.dirOverride.set (some rdir)
  try
    let gone := (tmp / "gone-folder").toString
    let lost : Backup := { kind := .file, path := gone ++ "/a.lean", root := gone, time := 1,
                           text := "def lost := 1\n" }
    Ideil.Project.Recovery.write (Ideil.Project.Recovery.pathIn rdir lost.path) lost.encode
    let here := tmp / "here"
    IO.FS.createDirAll here
    let kept : Backup := { kind := .file, path := (here / "b.lean").toString,
                           root := here.toString, time := 1, text := "def kept := 1\n" }
    Ideil.Project.Recovery.write (Ideil.Project.Recovery.pathIn rdir kept.path) kept.encode
    let (inOther, _) ← Ideil.Project.Recovery.loadFor (tmp / "other").toString
    check "orphan copies: a start in another folder leaves them alone" inOther.isEmpty ""
    let (none_, _) ← Ideil.Project.Recovery.loadFor ""
    check "orphan copies: a start without a folder takes the copy of the folder that is gone, only"
      ((none_.map (·.backup.path)) == #[lost.path]) s!"{none_.map (·.backup.path)}"
    -- a start with no folder: the app launched from the Finder, whose working directory is `/`
    let cwd ← IO.currentDir
    let st ← try IO.Process.setCurrentDir "/"; initialState #[] "" 80 24
      finally IO.Process.setCurrentDir cwd
    let tab := st.allDocs.find? (·.doc.path.toString == lost.path)
    check "orphan copies: the window without a folder shows it as an unsaved tab with its notice"
      ((tab.map fun d => (d.buf.lines, d.doc.dirty, d.restored.isSome)) ==
        some (#["def lost := 1"], true, true)) s!"{st.allDocs.map (·.doc.path)} {st.message}"
    check "orphan copies: the copy of the folder that still exists stays in the recovery folder"
      (((← Ideil.Rt.IO.listDir rdir).filter Ideil.Project.Recovery.isCopyName).size == 2) ""
  finally
    Ideil.Project.Recovery.dirOverride.set saved

/-! ## 8. Stop Trusting -/

/-- A trusted Lake project subject at `p`, covered by `records`. -/
def trustedSubject (p : String) (records : Array String) : TrustSubject :=
  { path := p, kind := .lakeRoot, level := .trusted, records }

/-- The manage dialog, its button, the answer; the records with the real store. -/
def stopTrusting (check : Check) : IO Unit := do
  let s0 := base
  let (s, _) := evs s0 [.focus false]
  let sub := trustedSubject "/w/proj" #["/w"]
  let (s, _) := evs s [.app (.trustChecked { path := "/w/proj", subjects := #[sub] }),
    .app (.trustChecked { path := "/w/proj/A.lean", subjects := #[sub] })]
  check "manage: a trusted folder opens no prompt and shows no banner"
    (s.dialog?.isNone && (layout s).banner.isEmpty) ""
  let (s1, _) := cmd s .trustManage
  check "manage: Manage Trust on a trusted folder shows its state and the folder covering it"
    (match s1.dialog? with
     | some d => d.title == TrustPrompt.manageTitle &&
       d.body.any (·.contains "Lake project: /w/proj") && d.body.any (· == "  /w") &&
       (d.buttons.map (·.1)) == #["Stop Trusting", "Close"] && d.sel == 1
     | none => false) s!"{repr (s1.dialog?.map (·.body))}"
  check "manage: the root and the active file in the same Lake project list it once"
    (match s1.dialog? with
     | some d => (d.body.filter (·.contains "Lake project: /w/proj")).size == 1
     | none => false) s!"{repr (s1.dialog?.map (·.body))}"
  let (sc, cc) := pressButton s1 "Close"
  check "manage: Close changes nothing"
    (sc.dialog?.isNone && !hasJob cc (· matches .revokeTrust ..)) ""
  let (s2, c2) := pressButton s1 "Stop Trusting"
  check "manage: Stop Trusting removes exactly the records that cover the folder"
    (hasJob c2 (· == .revokeTrust #["/w"])) s!"{repr c2}"
  let s2 := { s2 with build := { s2.build with data := { s2.build.data with running := true } } }
  let (s3, c3) := evs s2 [.app (.trustRevoked #["/w"] true)]
  let (s3, c4) := evs s3 [.focus false, .focus false]
  check "manage: after Stop Trusting the folder is in restricted mode with its banner, no prompt"
    (!(layout s3).banner.isEmpty && s3.dialog?.isNone && s3.trust.restricted.size == 1)
    s!"{repr s3.trust.restricted}"
  check "manage: the answer names the folder once"
    (s3.message == "Stopped trusting proj: restricted mode") s3.message
  check "manage: … the engine restarts (its start path refuses now), a running build is cancelled"
    (c3.contains .restartEngine && c3.contains (.blueprint .cancelBuild)) s!"{repr c3}"
  check "manage: … and the root and the file are checked again"
    (hasJob (c3 ++ c4) (· == .checkTrust "/w/proj" false) &&
      hasJob (c3 ++ c4) (· == .checkTrust "/w/proj/A.lean" true)) ""
  let (s5, _) := evs s2 [.app (.trustRevoked #["/w"] false)]
  check "manage: a record that could not be removed is said, and nothing changes"
    (s5.message.startsWith "Could not remove the trust" && (layout s5).banner.isEmpty) s5.message
  -- the real store: a parent's record covers the folder, and both go
  LeanTests.Support.withTempDir fun tmp => do
    let tmp ← IO.FS.realPath tmp
    let f := tmp / "trust"
    let proj := tmp / "work" / "proj"
    IO.FS.createDirAll proj
    IO.FS.writeFile (proj / "lakefile.toml") "name = \"proj\"\n"
    IO.FS.writeFile f s!"{tmp / "work"}\n{proj}\n{tmp / "other"}\n"
    LeanTests.WorkspaceTrust.withMode (.store (some f)) do
      let subs ← Ideil.Project.Trust.subjectsOf proj false
      let rs := TrustPrompt.records subs
      check "manage, real store: the records covering the folder, its own and its parent's"
        (rs == #[(tmp / "work").toString, proj.toString]) s!"{rs}"
      for r in rs do discard <| Ideil.Project.Trust.revoke r
      check "manage, real store: Stop Trusting leaves the folder restricted and other records"
        ((← Ideil.Project.Trust.levelOf proj) == .restricted &&
          (← IO.FS.readFile f) == s!"{tmp / "other"}\n") (← IO.FS.readFile f)

/-- Every check of this module. -/
def run (check : Check) : IO Unit := do
  stopTrusting check
  orphanCopies check
  panelTabs check
  hooks check
  banner check
  closeRequest check
  afterMenu check
  names check

end LeanTests.TrustFixes
