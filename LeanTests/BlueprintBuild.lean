/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import IdeilGui.Stub
import IdeilGui.Loop
import IdeilGui.Menu
import IdeilGui.Script
import Ideil.UI.EngineBridge
import Ideil.Project.Build
import LeanTests.Support.TempDir
import LeanTests.Support.Check
import LeanTests.Support.Events
import LeanTests.Support.Fixtures
import LeanTests.Support.Flow
import LeanTests.Support.Mouse
import Ideil.UI.Panel

/-!
# Blueprint build, serve and cancel tests

Checks for the blueprint build / serve / cancel feature (`Ideil/Project/Build.lean`,
`Ideil/Project/Workspace.lean`, `Ideil/UI/RunBlueprint.lean`, the panel button row), run from
`LeanTests/Gui.lean`'s `main`: the `vbp` arguments, the Preview URL and progress parsing,
`parseOutput` on a vbp error, `Workspace.blueprint?` per marker on temp dirs, the reducer (commands
→ `Cmd.blueprint`, the mirror, the pending open), the status item (text, hit, hand), the `[Cancel]`
button (`Panel.buttons` / `buttonAt`, the click, the hand), the Blueprint menu, the hook through the
stub and the mouse-only script's pinned cells.
-/

namespace BlueprintBuild

open Ideil.Core Ideil.Term Ideil.UI IdeilGui
open LeanTests.Support (Check cmd evs hasJob guiDoc withTempDir)
open LeanTests.Support (Flow.mouseOnly Flow.presses Flow.hasStep Flow.expects)
open LeanTests.Support.Mouse (press)

/-- The blueprint operations among the commands (a menu command also records the MRU). -/
private def ops (cs : Array Cmd) : Array BlueprintOp := cs.filterMap
  fun | .blueprint o => some o | _ => none

/-- The GUI state of the script (140×40, sidebar, command bar and chrome on, a blueprint detected).
-/
def gui (cols := 140) (rows := 40) : State :=
  let s := guiDoc "/w/A.lean" "def a : Nat := 1\n" cols rows
  { s with blueprint := { detected := true, outDir := "/w/_out/site/html-multi" } }

/-- The script's running-build state: the Build tab shown with a running `vbp build`. -/
def running (s : State) : State :=
  s.applyEngineUpdate { build := some {
    lines := #["$ lake exe vbp build --verbose", "Blueprint: starting html-multi build"],
    running := true, summary := "vbp build: running 0.3 s", kind := .blueprint } }

/-- The cell the script clicks for `[Cancel]` (body row 0 of the panel, inside the label). -/
def cancelCell : Nat × Nat :=
  let l := layout (running gui)
  (l.panel.x + 2, l.panel.y + 1)

/-- The cell the script clicks on the status item (`▤ blueprint :8123`, chrome bar): inside the
word. -/
def statusCell : Nat × Nat :=
  let s := { (running gui) with blueprint := { (running gui).blueprint with serving := true, url? := some "http://127.0.0.1:8123/" } }
  let t := statusText s
  match RunChrome.blueprintItemCols s with
  | some (i, _) => (Ideil.Term.prefixWidth t i + 5, (layout s).status.y)
  | none => (0, (layout s).status.y)

/-- The blueprint build / serve / cancel checks. -/
def run (check : Check) : IO Unit := do
  -- 1. Project.Build: arguments, URL, progress, a vbp error line
  check "blueprint build: vbpArgs gives the build and serve arguments"
      (Ideil.Project.vbpArgs .blueprint == #["exe", "vbp", "build", "--verbose"] &&
    Ideil.Project.vbpArgs .blueprintServe == #["exe", "vbp", "build", "--verbose", "--serve"] &&
    Ideil.Project.vbpArgs .lake == #["build", "--no-ansi"]) ""
  check "blueprint build: parsePreviewUrl? reads the preview URL from output"
      (Ideil.Project.parsePreviewUrl? "Preview URL: http://127.0.0.1:8123/" ==
        some "http://127.0.0.1:8123/" &&
    Ideil.Project.parsePreviewUrl? "  Preview URL: http://127.0.0.1:8000" == some "http://127.0.0.1:8000" &&
    Ideil.Project.parsePreviewUrl? "Preview URL: http://localhost:9999/ (Ctrl-C stops)" == some "http://localhost:9999/" &&
    Ideil.Project.parsePreviewUrl? "Blueprint: finished html-multi in 12ms" == none &&
    Ideil.Project.parsePreviewUrl? "Preview URL: nothing" == none) ""
  check "blueprint build: previewPort? reads the port of the preview URL"
      (Ideil.Project.previewPort? "http://127.0.0.1:8123/" == some 8123 &&
    Ideil.Project.previewPort? "http://127.0.0.1:8000" == some 8000 && Ideil.Project.previewPort? "http://example.org/" == none) ""
  check "blueprint build: isBlueprintProgress recognises progress lines"
    (Ideil.Project.isBlueprintProgress "Blueprint: starting html-multi build" &&
    Ideil.Project.isBlueprintProgress "  Blueprint: finished html-multi in 12ms" &&
    !Ideil.Project.isBlueprintProgress "error: blueprint/Chapter.lean:3:1: unknown label") ""
  let es := Ideil.Project.parseOutput
    #["$ lake exe vbp build --verbose", "Blueprint: starting html-multi build",
    "error: blueprint/Chapter.lean:3:1: unknown label 'thm:missing'", "Preview URL: http://127.0.0.1:8123/"]
  check "parseOutput on a vbp error line"
    (es.size == 1 && es[0]!.file == "blueprint/Chapter.lean" && es[0]!.line == 3 &&
    es[0]!.col == 1 && es[0]!.isError && es[0]!.outLine == 2) s!"{repr es}"
  -- 2. Workspace.blueprint? per marker
  withTempDir fun tmp => do
    let mkWs (d : System.FilePath) : IO Ideil.Project.Workspace := do
      IO.FS.createDirAll d
      IO.FS.writeFile (d / "lakefile.toml") "name = \"p\"\n"
      return { root := d, lakefile := d / "lakefile.toml", name := "p", toolchain? := none }
    let w0 ← mkWs (tmp / "none")
    check "blueprint?: none without a marker" ((← w0.blueprint?).isNone) ""
    let w1 ← mkWs (tmp / "main")
    IO.FS.writeFile (w1.root / "BlueprintMain.lean") "def main := 1\n"
    let i1 ← w1.blueprint?
    check "blueprint?: BlueprintMain.lean (outDir _out/site/html-multi)" (i1.any fun i =>
      i.mainFile == w1.root / "BlueprintMain.lean" && i.outDir == w1.root / "_out" / "site" /
        "html-multi" && i.root == w1.root) s!"{repr i1}"
    let w2 ← mkWs (tmp / "vbp")
    IO.FS.writeFile (w2.root / "VbpMain.lean") ""
    check "blueprint build: the workspace finds VbpMain.lean as the main file"
      ((← w2.blueprint?).any (·.mainFile == w2.root / "VbpMain.lean")) ""
    let w3 ← mkWs (tmp / "dir")
    IO.FS.createDirAll (w3.root / "blueprint")
    check "blueprint?: a blueprint/ directory alone is none (it may be LaTeX)"
      ((← w3.blueprint?).isNone) ""
    let w4 ← mkWs (tmp / "manifest")
    IO.FS.writeFile (w4.root / "lake-manifest.json")
      "{\"packages\": [{\"name\": \"VersoBlueprint\", \"url\": \"x\"}]}\n"
    check "blueprint?: VersoBlueprint in lake-manifest.json"
      ((← w4.blueprint?).any (·.mainFile == w4.manifest)) ""
    let w5 ← mkWs (tmp / "other")
    IO.FS.writeFile (w5.root / "lake-manifest.json") "{\"packages\": [{\"name\": \"mathlib\"}]}\n"
    check "blueprint?: another manifest is none" ((← w5.blueprint?).isNone) ""
    -- a synthetic finished run and the cancel of a run without a child
    let r ← Ideil.Project.Run.message tmp #["x"] .blueprint 3
    let snap ← r.snapshot
    check "Run.message: finished, kind, no url" (snap.exitCode? == some 3 && r.kind == .blueprint
      && snap.url?.isNone && !(← r.running)) ""
    r.cancel  -- no child: nothing happens
    check "Run.cancel without a child is a no-op" ((← r.snapshot).lines == #["x"]) ""
  -- 3. the reducer: commands
  let g := gui
  let (b1, c1) := cmd g .blueprintBuild
  check "Blueprint: Build → Cmd.blueprint .build, the Build tab shown, building"
    (c1.contains (.blueprint .build) &&
    b1.build.visible && b1.panel.tab == .build && b1.blueprint.building && b1.message.startsWith
      "Building the blueprint") s!"{repr c1}"
  let (s1, c2) := cmd g .blueprintServe
  check "Blueprint: Build and Serve → .build + the site served in process when it exists"
    (c2.contains (.blueprint .build) &&
    (s1.blueprint.outExists == hasJob c2 (· matches .serveSite _)) &&
      (s1.site.pending?.map (·.serveOnly)) == some true) s!"{repr c2}"
  let (st0, c3) := cmd g .blueprintStop
  check "Stop Server with none: message, no Cmd"
    ((ops c3).isEmpty && st0.message == RunBlueprint.noServerMsg) st0.message
  let (st1, c4) := cmd { s1 with site := { s1.site with url? := some "http://127.0.0.1:9/" } } .blueprintStop
  check "Stop Server while serving → stopSite, url cleared"
    (hasJob c4 (· == .stopSite) && st1.site.url?.isNone &&
    st1.message == "Stopped the blueprint server") ""
  let (x0, c5) := cmd g .buildCancel
  check "Build: Cancel with no build: 'No build running'"
    ((ops c5).isEmpty && x0.message == RunBlueprint.noBuildMsg) x0.message
  let (x1, c6) := cmd (running g) .buildCancel
  check "Build: Cancel while running → .cancelBuild" (c6.contains (.blueprint .cancelBuild) &&
    x1.message == "Cancelling the build") ""
  -- 4. the mirror
  let m1 := g.applyEngineUpdate { blueprint := some {
    detected? := some true, outDir? := some "/w/_out/site/html-multi",
    url? := some (some "http://127.0.0.1:8123/"), serving? := some true, building? := some false, exit? := some none, outExists? := some true } }
  check "applyEngineUpdate: BlueprintUpdate → State.blueprint" (m1.blueprint.serving && m1.blueprint.url? == some "http://127.0.0.1:8123/" &&
    m1.blueprint.outExists && !m1.blueprint.building && m1.blueprint.port? == some 8123)
      s!"{repr m1.blueprint}"
  let m2 := m1.applyEngineUpdate { blueprint := some { serving? := some false, url? := some none } }
  check "applyEngineUpdate: partial update keeps the rest"
    (!m2.blueprint.serving && m2.blueprint.url?.isNone && m2.blueprint.outExists &&
    m2.blueprint.detected) ""
  check "applyEngineUpdate: no blueprint field leaves it"
    ((m1.applyEngineUpdate { message := some "x" }).blueprint == m1.blueprint) ""
  -- 5. status items (chrome and plain), hit, hand
  check "statusLeft: ▤ blueprint :8123 while served, ▤ blueprint when detected"
    (Chrome.statusLeft m1 == "⊗ 0 ⚠ 0  ▤ blueprint :8123" &&
    Chrome.statusLeft g == "⊗ 0 ⚠ 0  ▤ blueprint" && Chrome.statusLeft { g with blueprint := {} } ==
      "⊗ 0 ⚠ 0") (Chrome.statusLeft m1)
  check "blueprint status: the status line shows the running blueprint item"
      (((statusText m1).splitOn "▤ blueprint :8123").length > 1)
    (statusText m1)
  let plain : State :=
    { (State.ofDoc { buf := Buffer.ofString "x" } 120 30) with blueprint := m1.blueprint }
  check "plain status: | blueprint :8123"
    (((statusText plain).splitOn "| blueprint :8123").length > 1) (statusText plain)
  check "plain status without a blueprint: no item"
    (((statusText (State.ofDoc { buf := Buffer.ofString "x" } 120 30)).splitOn
    "blueprint").length == 1) ""
  let sc := statusCell
  check "statusHit: the item (through the wide ▤ glyph) → .blueprint"
    (RunChrome.statusHit (running m1) sc.1 == some .blueprint &&
    RunChrome.statusHit (running m1) (sc.1 - 5) == some .blueprint && RunChrome.statusHit
      (running m1) 1 == none) s!"{sc} {statusText m1}"
  -- the Ln item right of the wide glyph is still hit on its own cells
  let t := statusText m1
  let lnIdx := (RunChrome.findSub t s!"Ln 1, Col 1").getD 0
  check "statusHit: Ln, Col after the wide glyph (cells, not codepoints)"
    (RunChrome.statusHit m1 (Ideil.Term.prefixWidth t lnIdx + 1) == some .gotoLine) s!"{lnIdx}"
  let (o1, oc) := evs (running m1) [press sc.1 sc.2]
  check "a click on the status item runs Blueprint: Open (built → the in-process server)"
    (o1.message == "Serving the blueprint…" && (ops oc).isEmpty &&
    hasJob oc (fun | .serveSite o => o.toString == "/w/_out/site/html-multi" | _ => false))
      o1.message
  check "blueprint status: the pointer is a hand over the status item"
      (IdeilGui.shapeAt (running m1) sc.1 sc.2 ==
    .pointingHand) ""
  let plainHit :=
    { plain with prefs :=
      { plain.prefs with chrome := { plain.prefs.chrome with statusItems := false } } }
  let pt := statusText plainHit
  let pIdx := (RunChrome.findSubLast pt "| blueprint").getD 0
  check "statusHit (plain bar): | blueprint" (RunChrome.statusHit plainHit (pIdx + 4) ==
    some .blueprint && RunChrome.statusHit plainHit (pIdx + 1) == none) s!"{pIdx} {pt}"
  -- 6. Blueprint: Open and the pending open (a web tab over the in-process server)
  let (p1, pc) := cmd g .blueprintOpen  -- no _out: build first
  check "Blueprint: Open with no site builds first (site.pending?)"
    (pc.contains (.blueprint .build) &&
    p1.site.pending? == some {} && p1.blueprint.building) s!"{repr p1.site.pending?}"
  let (_, pc1) := evs p1 [.tick 4]
  check "pending: nothing while building" (!hasJob pc1 (· matches .serveSite _)) ""
  let p2 := p1.applyEngineUpdate
    { blueprint := some { building? := some false, exit? := some (some 0),
                          outExists? := some true } }
  let (p3, p3c) := evs p2 [.tick 5]
  check "the build ended: the site is served (serveSite), still pending"
    (hasJob p3c (fun | .serveSite o => o.toString == "/w/_out/site/html-multi" | _ => false) &&
    (p3.site.pending?.map (·.serveAsked)) == some true) s!"{repr p3c}"
  let (p3b, p3bc) := evs p3 [.app (.siteServed "/w/_out/site/html-multi" (some "http://127.0.0.1:8123/") "")]
  check "siteServed: the web tab opens at the URL, pending cleared"
    (p3bc.contains .docSwitched &&
    (p3b.curWeb?.map (·.url)) == some "http://127.0.0.1:8123/" && p3b.site.pending?.isNone && p3b.site.url? == some "http://127.0.0.1:8123/") s!"{repr p3bc}"
  let p4 := p1.applyEngineUpdate
    { blueprint := some { building? := some false, exit? := some (some 1) } }
  let (p5, _) := evs p4 [.tick 6]
  check "a failed build: the message names the exit code"
    (p5.message.startsWith "Blueprint build failed (exit 1)" && p5.site.pending?.isNone) p5.message
  let served := { m1 with site := { dir := "/w/_out/site/html-multi", url? := some "http://127.0.0.1:8124/" } }
  let (w4', w4c) := cmd served .blueprintOpenWeb
  check "Open in Web View while served: the tab at once" (w4c.contains .docSwitched && (w4'.curWeb?.map (·.url)) == some "http://127.0.0.1:8124/") s!"{repr w4c}"
  let (w5', w5c) := cmd w4' .blueprintOpen
  check "Open again: the same tab (reused), no new one"
    (w5'.webTabs.size == 1 && !w5c.contains .docSwitched) s!"{repr w5c}"
  let (_, bc) := cmd served .blueprintOpenBrowser
  check "Open in Browser while served: Cmd.openUrl" (bc.contains (.openUrl "http://127.0.0.1:8124/")) ""
  let (b2', b2c) := cmd m1 .blueprintOpenBrowser
  check "Open in Browser, not served yet: serveSite, pending browser"
    (hasJob b2c (· matches .serveSite _) && (b2'.site.pending?.map (·.browser)) == some true) ""
  let (b4', b4c) := evs b2' [.app (.siteServed "/w/_out/site/html-multi" none "address in use")]
  check "the server could not start: message, nothing opened"
    (b4'.message.startsWith "Could not serve the blueprint" && !b4c.any (· matches .openUrl _))
    b4'.message
  -- 7. the panel button row
  check "Panel.buttons: [Cancel] on a running Build tab only"
    ((Panel.buttons .build true).map (·.label) == #["Cancel"] &&
    (Panel.buttons .build false).isEmpty && (Panel.buttons .problems true).isEmpty) ""
  check "Panel.buttonAt: columns 1..8 of ` [Cancel]`"
    (Panel.buttonAt .build true 1 == some .buildCancel && Panel.buttonAt .build true 8 ==
    some .buildCancel &&
    Panel.buttonAt .build true 0 == none && Panel.buttonAt .build true 9 == none && Panel.buttonAt
      .build false 3 == none) ""
  let rs := running g
  let l := layout rs
  let scr := render rs rs.cols rs.rows
  let rowAt (y : Nat) : String := ((scr.rowText y).drop l.panel.x).toString
  check "the button row drawn as body row 0, the output below it"
    ((rowAt (l.panel.y + 1)).startsWith " [Cancel]" &&
    ((rowAt (l.panel.y + 2)).splitOn "$ lake exe vbp build").length > 1 &&
    ((rowAt l.panel.y).splitOn "[Cancel] stops").length > 1) s!"{rowAt (l.panel.y + 1)}"
  check "panelBody: one row less while the button row shows"
    (rs.panelBody + 1 == (layout rs).panel.h - 1 && g.panelBody == (layout g).panel.h - 1) ""
  let cc := cancelCell
  let (k1, kc) := evs rs [press cc.1 cc.2]
  check "a click on [Cancel] → .cancelBuild" (kc.contains (.blueprint .cancelBuild) &&
    k1.message == "Cancelling the build") s!"{cc} {repr kc}"
  check "shapeAt: hand over [Cancel], arrow beside it"
    (IdeilGui.shapeAt rs cc.1 cc.2 == .pointingHand &&
    IdeilGui.shapeAt rs (l.panel.x + 20) cc.2 == .default) ""
  let (_, kc2) := evs g [press cc.1 cc.2]
  check "no button when nothing runs: the click does nothing special"
    (!kc2.contains (.blueprint .cancelBuild)) ""
  -- a dimmed progress line in the Build panel
  let cell := scr.get (l.panel.y + 3) l.panel.x
  -- Dark 2026 paints default backgrounds
  check "blueprint build: progress lines are dimmed in the panel"
      ((rowAt (l.panel.y + 3)).startsWith "Blueprint: starting" &&
    cell.style.fg == rs.theme.dim.fg &&
    (cell.style.bg == rs.theme.dim.bg || rs.theme.dim.bg == .default))
      s!"{rowAt (l.panel.y + 3)} {repr cell.style}"
  -- 8. commands, menus, script
  check "titles / guiOnly / all" (Command.blueprintBuild.title == "Blueprint: Build" &&
    Command.blueprintServe.title == "Blueprint: Build and Serve" &&
    Command.blueprintStop.title == "Blueprint: Stop Server" && Command.blueprintOpen.title ==
      "Blueprint: Open" &&
    Command.blueprintOpenWeb.title == "Blueprint: Open in Web View" &&
      Command.blueprintOpenBrowser.title == "Blueprint: Open in Browser" &&
    Command.buildCancel.title == "Build: Cancel" && Command.blueprintOpenWeb.guiOnly &&
      !Command.blueprintOpenBrowser.guiOnly &&
    Command.all.contains .buildCancel && Command.all.contains .blueprintOpen) ""
  let bp := (Menu.menus.find? (·.1 == "Blueprint")).map fun (_, es) => es.map (·.title)
  -- Reveal: the last group (Scratchpad is in the Lean menu)
  check "Blueprint menu between Git and Terminal"
    (bp == some #["Build", "Rebuild (force)", "Build and Serve", "Stop Server", "", "Open",
    "Open in Web View", "Open in Browser", "Reveal in Blueprint", "", "Ready to Prove",
    "Sorry Tracker"] &&
    -- the bar
    (Menu.menus.map (·.1)) == #["IDEiL", "File", "Edit", "View", "Go", "Lean", "Part", "Git",
      "Blueprint", "Terminal", "Window", "Help"]) s!"{repr bp}"
  -- moved from View
  check "Lean menu: Cancel Build" ((Menu.menus.find? (·.1 == "Lean")).any fun (_, its) =>
    its.any (·.title == "Cancel Build")) ""
  check "Script.parse: menu Blueprint Build and Serve"
    ((Script.parse "menu Blueprint Build and Serve\n").toOption.any (·.size == 1)) ""
  -- 9. the hook through the stub: the menu's command reaches Hooks.onBlueprint
  let ops ← IO.mkRef (#[] : Array BlueprintOp)
  let hooks : Hooks := { onBlueprint := fun _ op => ops.modify (·.push op) }
  let r ← Stub.new 140 40
  let b := Stub.backend r
  r.menuRef.set #[(Menu.flat.findIdx? (·.cmd == some .blueprintServe)).getD 0]
  let some sh ← step b hooks { st := g } | check "step" false ""; return
  check "stub: Blueprint ▸ Build and Serve → onBlueprint .build (the server is in process)"
    ((← ops.get) == #[.build] && sh.st.blueprint.building) s!"{repr (← ops.get)}"
  r.events.set #[press cc.1 cc.2]
  let some _ ← step b hooks { sh with st := running sh.st } | check "step 2" false ""; return
  check "stub: the [Cancel] click → onBlueprint .cancelBuild"
    ((← ops.get) == #[.build, .cancelBuild]) s!"{repr (← ops.get)}"
  -- terminal: Blueprint: Open asks for the standalone viewer
  let tserved := { served with isGui := false }
  let (_, tc) := cmd tserved .blueprintOpen
  check "terminal: Blueprint: Open → viewerOpen url" (hasJob tc (· == .viewerOpen "http://127.0.0.1:8124/")) s!"{repr tc}"
  -- 10. the mouse-only script and its pinned cells
  let script ← IO.FS.readFile "tests/gui/blueprint_build_mouse.txt"
  let steps := (Script.parse script).toOption.getD #[]
  check "script: the blueprint flow parses into mouse-only steps"
      (steps.size > 8 && Flow.mouseOnly script) ""
  check "script: presses the panel's Cancel and the status item by name"
    (Flow.presses script ["panel.button:Cancel", "status:blueprint"] && Flow.expects script ≥ 8)
    s!"cancel {cc} status {sc}"
  check "script: every Blueprint menu item and Lean ▸ Cancel Build"
    (["menu Blueprint Build\n", "menu Blueprint Build and Serve", "menu Blueprint Stop Server",
    -- Lean menu
    "menu Blueprint Open in Web View", "menu Blueprint Open in Browser", "menu Lean Cancel Build",
      "menu View Close Web View"].all fun m => (script.splitOn m).length > 1) ""

end BlueprintBuild
