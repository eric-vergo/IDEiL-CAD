/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanTests.PixelChrome
import LeanTests.Support.Events
import LeanTests.Support.Check
import Ideil.UI.Panel

/-!
# Visual polish tests

Checks of the visual polish, run from
`LeanTests/Gui.lean`'s `main`: packed tab widths and their point → cell mapping, the title row's
inset and no-drag rectangles, the inactive window's shell, the Problems rows and the Welcome page
in pixels, the soft shadows.
-/

namespace VisualPolish

open Ideil.Core Ideil.Term Ideil.UI IdeilGui
open LeanTests.Support (Check)

/-- Runs the checks of this module, reporting each through `check`. -/
def run (check : Check) : IO Unit := do
  -- tabs: packed at their natural widths, every point of a tab on its own cells, never its ×
  let s := PixelChrome.guiDocs 1440 900 #["/w/a.lean", "/w/bb.lean", "/w/ccc.lean", "/w/dddd.lean"]
  let l := layout s
  let st := (PxTabs.strips s)[0]!
  let packed := (st.tabs.zip (st.tabs.extract 1 st.tabs.size)).all fun (a, b) => a.x + a.w == b.x
  let natural := st.tabs.all fun t => t.w == State.pxTabWidth s.uiMetrics (s.docs.getD t.i default)
  check "tabs: packed at their natural widths" (packed && natural)
      s!"{st.tabs.map (·.w)}"
  let ok := st.tabs.all fun t =>
    [t.x + 1, t.x + t.w / 2, t.x + t.w - 26].all fun x =>
      match PxTabs.cellAt? s x (st.rect.y + 10) with
      | some (c, _) => (s.tabAt l.tabBar.x c) == some (t.i, false)
      | none => false
  check
      "tabs: a point anywhere on a packed tab (but its close button) → that tab's cells, not \
            its ×" ok ""
  -- the hover pill: inset 2, radius 4, 6 % of the foreground over the strip
  let t3 := st.tabs[3]!
  let sh := { s with hoverPt := some (t3.x + 10, st.rect.y + 10) }
  check "tabs: an inactive tab's hover pill (inset 2, r4)"
    ((PxTabs.ops sh).any fun | .rect x _ w _ _ 4 _ => x == t3.x + 2 && w + 4 == t3.w | _ => false)
        ""
  -- the title row: the inset moves the left items, the no-drag list holds every item and the centre
  let g := s.pxGeom.get!
  let si := { s with pxGeom := some { g with titleInset := 80 } }
  check "title: the traffic lights' inset moves ≡ ← →"
    ((PxTargets.find? si "title.menu").map (·.x) == some 88 &&
        (PxTargets.find? s "title.menu").map (·.x) == some 8) ""
  check "title: the no-drag rectangles are the title row's items and the command center"
    ((PxTitle.noDrag si).size == 4 * ((PxTitle.items si).size + 1)) ""
  -- the inactive window's shell
  let su := { s with pxGeom := some { g with focused := false } }
  check
      "shell: an inactive window's shell is the editor background (titleBar.inactiveBackground)"
    ((PxFrame.cardOps su (layout su).px.get!)[0]? == some (.rect 0 0 1440 900 su.theme.editor.bg))
        ""
  -- soft shadows: the palette's is one shadow op (xl: 20, 15 %)
  let (s1, _) := update s (.app (.command .palette))
  check "shadows: the palette has one soft shadow (blur 20)"
      ((PxPick.ops s1).any (· matches .shadow _ _ 600 _ _ 8 20 _)) ""
  -- the Problems rows in pixels
  let dg : Diag :=
      { start := ⟨2, 4⟩, stop := ⟨2, 5⟩, severity := .error, message := "unknown identifier 'x'" }
  let sp := { s with build := { s.build with visible := true }, panel :=
                       { s.panel with tab := .problems },
                     docs := s.docs.modify 0 fun d => { d with diagnostics := #[dg] } }
  let lp := layout sp
  if let some pp := lp.px then
    if !sp.problems.isEmpty then
      let ops := PxPanel.problemOps sp pp
      let b := PxPanel.bodyRect pp
      check "problems: the row's message and place in the UI font, the error codicon"
        (ops.any (· matches .text _ _ "unknown identifier 'x'" 13 _ _ _) &&
         ops.any (fun | .text _ _ t 13 _ _ _ => t.endsWith "  [Ln 3, Col 5]" | _ => false) &&
         ops.any (fun | .icon c _ _ 16 _ _ => c == Codicon.cp "error" | _ => false)) ""
      check "problems: a point on row 0 → the cell of the list's first row"
        (PxPanel.cellAt? sp (b.x + 40) (b.y + 5) == some (lp.panel.x + 2, lp.panel.y + 1)) ""
  -- the Welcome page
  let sw := PixelChrome.guiDocs 1440 900 #[]
  let (sw, _) := sw.openWelcome
  let ops := PxWelcome.ops sw
  check "welcome: the title, the Start heading and the actions as links in the UI font"
    (ops.any (· matches .text _ _ "IDEiL-CAD" 26 _ _ _) &&
        ops.any (· matches .text _ _ "Start" 18 _ _ _) &&
     ops.any (· matches .text _ _ "Open Folder…" 13 _ _ _)) s!"{ops.size}"
  match (PxWelcome.area? sw).map (PxWelcome.placed sw) with
  | some pls =>
    let act := pls.find? (fun pl => pl.row == .action .newFile)
    let lw := layout sw
    let c := act.bind fun pl => PxWelcome.cellAt? sw (pl.box.x + 10) (pl.box.y + 5)
    check "welcome: a point on New File → its cell row (Welcome.rowAt)"
      ((c.bind fun (_, r) => Welcome.rowAt sw lw r) == some 2) s!"{c}"
  | none => check "welcome: the page is shown" false ""

  -- Hand-overs: overlays over a web page get holes, a failed page shows, the infoview yielding
  let (sweb, _) :=
      (PixelChrome.guiDocs 1440 900 #["/w/a.lean"]).openWebTab "http://127.0.0.1:9/" "Page"
  let lweb := layout sweb
  let (spal, _) := update sweb (.app (.command .palette))
  check "web: the quick pick leaves the page visible; its box is an overlay hole"
    (!(spal.webDrawsGroup (layout spal)).isEmpty &&
        (PxChrome.overlayRects spal).any (fun r => some r == (PxPick.geo? spal).map (·.box))) ""
  let stoast := { sweb with message := "Cannot load http://127.0.0.1:9/" }
  check "web: the toast's box is an overlay hole"
    ((PxChrome.overlayRects stoast).any fun r => some r == ((PxDialog.toast? stoast).map (·.1)))
        s!"{lweb.text.w}"
  let sfail := match sweb.curWeb? with
    | some w => sweb.setWebTab { w with failed := true }
    | none => sweb
  check "web: a failed page: the warning codicon on its tab"
    ((PxTabs.ops sfail).any fun | .icon c _ _ 16 _ _ => c == Codicon.cp "warning" | _ => false) ""
  let tb := render sfail sfail.cols sfail.rows
  let a := RunWebTab.area (layout sfail)
  let row := String.ofList ((tb.cells.getD a.y #[]).toList.map (·.ch))
  check "web: a failed page: `⚠ Cannot load` in its toolbar" (row.contains '⚠') row

end VisualPolish
