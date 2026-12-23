/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanTests.ChromePolish
import LeanTests.Support.Check
import LeanTests.Support.Events
import Ideil.UI.Panel

/-!
# Cell pages on the pixel layer

Checks of the cell pages on the pixel layer, run from
`LeanTests/Gui.lean`'s `main`: op-log geometry, named targets and states per surface.
-/

namespace CellPagesPixel

open Ideil.Core Ideil.Term Ideil.UI IdeilGui PixelChrome
open LeanTests.Support (Check)

/-- A Lean document with two goals in the infoview (shown, with the chrome's buttons). -/
def withGoals (s : State) : State :=
  let h : UIHyp := { names := #["h₁"], type := "a ≤ b" }
  let gs : UIGoals :=
      { goals := #[{ userName? := some "left", hyps :=
                       #[{ names := #["a", "b"], type := "Nat" }, h], type := "a + b = b + a" },
    { userName? := some "right", hyps := #[h], type := "a ≤ c" }] }
  let s := { s with prefs :=
                      { s.prefs with infoview := true, chrome :=
                                       { s.prefs.chrome with infoButtons := true } } }
  s.modifyDoc fun d => { d with info := { d.info with goals := gs } }

private def infoview (check : Check) : IO Unit := do
  let s := withGoals (guiDocs 1440 900 #["/w/a.lean"])
  let some (st, rs) := PxInfoBody.rows? s | check "infoview: rows" false ""; return
  let ops := PxInfoBody.ops s
  check "infoview: the GUI state draws with the Lean 4 extension's colours" st.gui ""
  check
      "infoview: the section head in the UI font (13) with a chevron codicon and the goal count \
            in goalCount"
    (ops.any (fun | .text _ _ "Tactic state" 13 _ 400 _ => true | _ => false) &&
     ops.any (fun | .icon cp _ _ 16 _ _ => cp == Codicon.cp "chevron-down" | _ => false) &&
     ops.any (fun | .text _ _ "2 goals" 13 c 600 _ =>
                    c == (s.theme.get .infoTurnstile).fg | _ => false)) ""
  check "infoview: each goal head gets a 14 point twistie; the case labels in infoview.case"
    ((ops.filter fun | .icon cp _ _ 14 _ _ => cp == Codicon.cp "chevron-down" | _ => false).size ==
        2 &&
     (Infoview.render st s.theme ((layout s).infoview.w - 1)).any fun r =>
       r.any fun c => c.ch == 'c' && c.style.fg == (s.theme.get .infoCase).fg) ""
  check "infoview: hypothesis names in infoview.hyp, the turnstile in infoview.turnstile (cells)"
    (let rows := Infoview.render st s.theme ((layout s).infoview.w - 1)
     rows.any (fun r => r.any fun c => c.ch == 'h' && c.style.fg == (s.theme.get .infoHyp).fg) &&
     rows.any (fun r => r.any fun c =>
       c.ch == '⊢' && c.style.fg == (s.theme.get .infoTurnstile).fg && c.style.bold)) ""
  check "infoview: the terminal keeps its styles (no gui flag without pixel geometry)"
    (!({ s with pxGeom := none }.infoState.gui)) ""
  check "infoview: rows stand on their own cell bands (one row per body row from the top)"
    (rs.size ≥ 10 && rs.all (fun r => r.box.h ≥ s.pxGeom.get!.cellH / 100) &&
     (rs.zip (rs.drop 1)).all fun (a, b) => b.box.y == a.box.y + a.box.h)
     s!"{rs.size} {rs.map (·.box.h)} {rs.map (·.box.y)}"
  let some rb :=
      PxTargets.find? s "infoview.restart" | check "infoview: restart target" false ""; return
  check "infoview: Restart File is a primary button (26 high) with its target"
    (rb.h == 26 && ops.any (fun | .text _ _ "Restart File" 13 _ _ _ => true | _ => false) &&
     ops.any (fun | .rect x y _ 26 _ 4 => x == rb.x && y == rb.y | _ => false)) s!"{repr rb}"
  -- the button's upper part (over the blank row) is the restart row's cell
  let some rr := rs.find? (·.role == .restart) | check "infoview: restart row" false ""; return
  let c := (VM.Hit.Map.of s).cellAt? (rb.x + 10) (rb.y + 2) true
  check "infoview: a press on the button's top edge is the restart row"
    (c.map (·.2) == some ((layout s).infoview.y + 1 + (rs.findIdx? (·.k == rr.k)).get!)) s!"{c}"
  check "infoview: targets infoview.section:Tactic_state and infoview.goal:1 / 2"
    ((PxTargets.find? s "infoview.section:Tactic_state").isSome &&
        (PxTargets.find? s "infoview.goal:2").isSome) ""
  -- collapsed: chevron-right
  let s2 := s.modifyDoc fun d => { d with info := Infoview.toggle d.info (.section .tacticState) }
  check "infoview: a collapsed section shows chevron-right and no goal heads"
    ((PxInfoBody.ops s2).any
        (fun | .icon cp _ _ 16 _ _ => cp == Codicon.cp "chevron-right" | _ => false) &&
     (PxTargets.find? s2 "infoview.goal:1").isNone) ""

private def panel (check : Check) : IO Unit := do
  let s := guiDocs 1440 900 #["/w/a.lean"]
  let hits : Array SearchHit :=
      #[{ path := "/w/A.lean", pos := ⟨1, 4⟩, len := 5, text := "    exact foo" },
    { path := "/w/A.lean", pos := ⟨7, 2⟩, len := 5, text := "  exact bar" },
    { path := "/w/sub/B.lean", pos := ⟨0, 0⟩, len := 5, text := "exact" }]
  let ss := { s with build := { s.build with visible := true }, panel :=
                       { s.panel with tab := .search, search :=
                                        { query := "exact", hits, root := "/w" }, searchSel := 1 } }
  let ops := PxPanelList.ops ss
  check "search: file rows with the file's name, the folder dim and the count as a badge"
    (ops.any (· matches .text _ _ "A.lean" 13 _ _ _) &&
        ops.any (· matches .text _ _ "B.lean" 13 _ _ _) &&
     ops.any (· matches .text _ _ "sub" 12 _ _ _) && ops.any (· matches .text _ _ "2" 11 _ 600 _))
     ""
  check "search: the match on the find-match background, the line number at the right"
    (ops.any (fun | .rect _ _ _ 16 c 2 => c == ss.theme.findMatchBg | _ => false) &&
     ops.any (· matches .text _ _ "exact" 13 _ _ _) && ops.any (· matches .text _ _ "8" 12 _ _ _))
     ""
  let some r1 := PxTargets.find? ss "panel.row:1" | check "search: row target" false ""; return
  let some f0 :=
      PxTargets.find? ss "panel.file:A.lean" | check "search: file target" false ""; return
  let l := layout ss
  check "search: a match row stands for its cell row, a file row for its first match's"
    ((VM.Hit.Map.of ss).cellAt? (r1.x + 30) (r1.y + 5) true ==
        some (l.panel.x + 2, l.panel.y + 2) &&
     (VM.Hit.Map.of ss).cellAt? (f0.x + 30) (f0.y + 5) true ==
     some (l.panel.x + 2, l.panel.y + 1) && f0.y < r1.y) ""
  -- sorries: the glyph as a codicon, the place dim
  let rows : Array AuditRow :=
      #[{ text := "? A.lean:2:3  a1", ok := false }, { text := "✓ B.lean:1:1  b1", ok := true }]
  let sr := { s with build := { s.build with visible := true }, panel :=
                       { s.panel with tab := .sorries, sorryRows := rows, sorriesUsed := true } }
  let ops := PxPanelList.ops sr
  check "sorries: warning / check codicons, the name then the place dim; no `?` text"
    (ops.any (fun | .icon c _ _ 16 _ _ => c == Codicon.cp "warning" | _ => false) &&
     ops.any (fun | .icon c _ _ 16 _ _ => c == Codicon.cp "check" | _ => false) &&
     ops.any (· matches .text _ _ "a1" 13 _ _ _) &&
     ops.any (· matches .text _ _ "A.lean:2:3" 13 _ _ _) &&
     !ops.any (fun | .text _ _ t _ _ _ _ => t.startsWith "?" | _ => false)) ""
  let some rb :=
      PxTargets.find? sr "panel.button:Refresh" | check "sorries: refresh target" false "";
                                                  return
  let lo := layout sr
  check "panel buttons: Refresh is a header icon action standing for the [Refresh] cell"
    ((PxPanel.ops sr).any
        (fun | .icon c x _ 16 _ _ => c == Codicon.cp "refresh" && x == rb.x + 3 | _ => false) &&
     (VM.Hit.Map.of sr).cellAt? (rb.x + 5) (rb.y + 5) true == some (lo.panel.x + 2, lo.panel.y + 1))
     ""
  -- the build's Cancel as a secondary button; the scratchpad's icons
  let sb := { s with build :=
                       { s.build with visible := true, data :=
                                        { s.build.data with running := true } }, panel :=
                       { s.panel with tab := .build } }
  check "panel buttons: Cancel is a text button in the header (no bracket text drawn)"
    ((PxTargets.find? sb "panel.button:Cancel").isSome &&
        (PxPanel.ops sb).any (· matches .text _ _ "Cancel" 12 _ _ _)) ""
  let sc := { s with build := { s.build with visible := true }, panel :=
                       { s.panel with tab := .scratch, scratchUsed := true } }
  check
      "scratchpad: Run / Clear / History as play / clear-all / history icons; the input's \
            chevron"
    ((PxTargets.find? sc "panel.button:Run").isSome &&
        (PxTargets.find? sc "panel.button:History").isSome &&
     (PxPanel.ops sc).any (fun | .icon c _ _ 16 _ _ => c == Codicon.cp "clear-all" | _ => false) &&
     (PxPanelList.scratchOps sc).any
     (fun | .icon c _ _ 16 _ _ => c == Codicon.cp "chevron-right" | _ => false)) ""
  check "panel: the body's cells 12 points in from the card (the terminal's columns leave them)"
    (let p := (layout sc).px.get!
     (p.tiles.find? (·.name == "panel")).any (·.x == p.colX (layout sc).panel.x + VsM.panelPad) &&
     (Terminal.bodyRect (layout sc)).w + 2 == (layout sc).panel.w) ""

private def hoverAbove (check : Check) : IO Unit := do
  let s := guiDocs 1440 900 #["/w/a.lean"]
  let s := s.setBuf
      (Buffer.ofString (String.intercalate "\n" ((List.range 40).map fun i => s!"def a{i} := {i}")))
  let s := ChromePolish.withHover s
  -- anchored on line 20: room above, so above (VS Code's `editor.hover.above`)
  let s20 := { s with hover? := s.hover?.map fun h => { h with anchor := ⟨20, 4⟩ } }
  let s0 := { s with hover? := s.hover?.map fun h => { h with anchor := ⟨0, 4⟩ } }
  match PxHover.hoverGeo? s20, PxHover.hoverGeo? s0 with
  | some g20, some g0 =>
    let p := (layout s).px.get!
    let (_, ay) := p.cellPt p.tiles 0 ((layout s).text.y + 20)
    check "hover: above the line when it fits (editor.hover.above), below on the first line"
      (g20.box.y + g20.box.h ≤ ay && g0.box.y > p.textTop) s!"{repr g20.box} {ay} {repr g0.box}"
  | _, _ => check "hover: geometry" false ""
  -- the suggest widget stays below-first
  check "suggest: place keeps below-first by default"
    ((PxHover.place ⟨0, 0, 800, 600⟩ 10 300 18 100 100).y == 318 &&
        (PxHover.place ⟨0, 0, 800, 600⟩ 10 300 18 100 100 true).y == 200) ""

private def tabThumb (check : Check) : IO Unit := do
  let names := (List.range 12).toArray.map fun i => s!"/w/a_rather_long_file_name_{i}.lean"
  let s := guiDocs 1000 700 names
  let some tb := PxTargets.find? s "tabs.thumb" | check "tab thumb: target" false ""; return
  let (cx, cy) := tb.centre
  let press : Mouse := { kind := .press, button := .left, col := 0, row := 0, pt := some (cx, cy) }
  let (s1, kept) := PxTabs.thumbEvents s #[press]
  check "tab thumb: a press on the thumb starts the drag (the event is taken)"
      (s1.tabThumbDrag?.isSome && kept.isEmpty) ""
  let (s2, _) := PxTabs.thumbEvents s1 #[{ press with kind := .drag, pt := some (cx + 100, cy) }]
  let off2 := s2.pxTabScroll (PxTabs.roomOf (PxTabs.strips s2)[0]!)
  check "tab thumb: dragging right scrolls the strip right (more than the pointer moved)"
    (off2 > 100 && s2.tabThumbDrag?.isSome) s!"{off2}"
  let (s3, _) := PxTabs.thumbEvents s2 #[{ press with kind := .release, pt := some (cx + 100, cy) }]
  check "tab thumb: the release ends the drag; the offset stays"
    (s3.tabThumbDrag?.isNone && s3.pxTabScroll (PxTabs.roomOf (PxTabs.strips s3)[0]!) == off2) ""
  let (_, kept) := PxTabs.thumbEvents s #[{ press with pt := some (cx, cy - 20) }]
  check "tab thumb: a press on a tab passes" (kept.size == 1) ""
  -- the fade: shown (alpha 133) while hovered, falling after the pointer left, none after 800 ms
  let r := ((PxTabs.strips s)[0]!).rect
  let away := { s with hoverPt := some (r.x + 20, r.y + 200), nowMs := 10_400, tabBarFade? :=
                         some (0, 10_000) }
  let alpha (st : State) := (PxTabs.ops st).filterMap fun | .rect _ _ _ 3 _ 0 a =>
                                                            some a | _ => none
  check "tab thumb: the scrollbar fades out over 800 ms after the pointer left"
    (alpha away == #[66] && alpha { away with nowMs := 10_900 } == #[] &&
     PxTabs.barShown { s with hoverPt := some (r.x + 20, r.y + 10) } == some 0) s!"{alpha away}"

/-- The infoview tile's x after syncing the panes and fitting the grid at cell size `g`. -/
def infoX (s : State) (g : PxGeom) : State × Nat :=
  let s := { s with pxGeom := some g }.syncPanePts
  let (c, r) := PxFrame.gridFor s g
  let s := { s with cols := c, rows := r }
  (s, (((layout s).px.get!.tiles.find? (·.name == "infoview")).map (·.x)).getD 0)

private def infoExact (check : Check) : IO Unit := do
  let s := withGoals (guiDocs 1440 900 #["/w/a.lean"])
  let s := { s with prefs := { s.prefs with infoWidth := 41 } }.syncPanePts
  let g := s.pxGeom.get!
  let (s0, x0) := infoX s g
  let ed0 := (layout s0).px.get!.editor
  let mut xs := #[x0]
  let mut ok : Bool := (layout s0).infoPt > 0
  for k in [13, 15, 10, 17] do
    let gk := { g with cellW := g.cellW * k / 12, cellH := g.cellH * k / 12, fontPt := k }
    let (sk, xk) := infoX s0 gk
    xs := xs.push xk
    let lk := layout sk
    let pk := lk.px.get!
    -- the editor's last column ends before the infoview tile; its cells inside the card
    ok := ok && pk.colX lk.infoview.x ≤ xk &&
        xk + lk.infoview.w * gk.cellW / 100 ≤ pk.editor.x + pk.editor.w
  check
      "infoview: point-exact at zoom 10, 12, 13, 15, 17 (the tile at the same x; the cells \
            inside)"
    (ok && xs.all (· == x0) && x0 + s0.prefs.infoPt == ed0.x + ed0.w - VsM.gap + VsM.gap)
        s!"{xs} {s0.prefs.infoPt} {repr ed0}"

private def toasts (check : Check) : IO Unit := do
  let s := guiDocs 1440 900 #["/w/a.lean"]
  let s1 := PxDialog.noteMessage { s with message := "First message", nowMs := 1000 }
  let quick := PxDialog.noteMessage { s1 with message := "Error: second", nowMs := 1500 }
  check "toasts: a message replaced within 2 s is not stacked" (quick.toastStack.isEmpty) ""
  let s2 := PxDialog.noteMessage { s1 with message := "Error: second", nowMs := 4000 }
  let ts := PxDialog.toasts s2
  check "toasts: a replaced message stays as a toast above the new one (stacked 8 apart)"
    (ts.size == 2 && ts[0]!.stack?.isNone && ts[1]!.msg == "First message" &&
     ts[1]!.box.y + ts[1]!.box.h + 8 == ts[0]!.box.y) s!"{ts.size}"
  check "toasts: each has a close codicon and targets toast.close / toast.close:0"
    (((PxDialog.toastOps s2).filter fun | .icon c _ _ 16 _ _ =>
                                          c == Codicon.cp "close" | _ => false).size == 2 &&
     (PxTargets.find? s2 "toast.close").isSome && (PxTargets.find? s2 "toast.close:0").isSome) ""
  -- the notices of a CAD view's commands, each shown for three seconds, after another message
  let cad (s : State) (m : String) : State :=
    PxDialog.noteMessage ({ s with message := m, nowMs := s.nowMs + 3000 }.noticed s)
  let c := cad (cad (cad s1 "Loft skin: straight") "Loft skin: smooth") "Loft matching: in order"
  check "toasts: a notice of a CAD view replaces the last one, and no other message"
    ((PxDialog.toasts c).map (·.msg) == #["Loft matching: in order", "First message"])
    s!"{(PxDialog.toasts c).map (·.msg)}"
  let d := PxDialog.noteMessage { c with message := "Build failed", nowMs := c.nowMs + 3000 }
  check "toasts: another message goes below a notice of a CAD view"
    ((PxDialog.toasts d).map (·.msg) ==
      #["Build failed", "Loft matching: in order", "First message"])
    s!"{(PxDialog.toasts d).map (·.msg)}"
  let cb := PxDialog.closeBox ts[0]!.box
  let (s3, kept) :=
      PxDialog.toastEvents s2
      #[{ kind := .press, button := .left, col := 0, row := 0, pt := some cb.centre }]
  let s3 := PxDialog.noteMessage s3
  check "toasts: closing the current one clears the message; the older stays"
    (kept.isEmpty && s3.message.isEmpty && (PxDialog.toasts s3).size == 1) ""
  let s4 := PxDialog.noteMessage { s3 with nowMs := 4000 + PxDialog.stackMs + 1 }
  check "toasts: an older toast goes after 10 s (the shell draws one frame then)"
    (PxDialog.toastExpired s3 (4000 + PxDialog.stackMs) && (PxDialog.toasts s4).isEmpty &&
        s4.toastStack.isEmpty) ""
  let s5 := PxDialog.noteMessage { s2 with message := "" }
  check "toasts: the reducer clearing its message clears the whole toast stack"
      ((PxDialog.toasts s5).isEmpty) ""

private def tooltips (check : Check) : IO Unit := do
  let s := guiDocs 1440 900 #["/w/a.lean"]
  let some r := PxTargets.find? s "activity:search" | check "tooltips: target" false ""; return
  let at_ := { s with hoverPt := some r.centre, hoverSince := 5000 }
  check
      "tooltips: none before VS Code's 1500 ms delay, the action's title after it (right of the \
            activity bar)"
    ((PxTargets.tooltipOps { at_ with nowMs := 6000 }).isEmpty &&
     (PxTargets.tooltipOps { at_ with nowMs := 6600 }).any
     (fun | .text x _ "Search" 13 _ _ _ => x > r.x + r.w | _ => false)) ""
  let some sp := PxTargets.find? s "tabs.split" | check "tooltips: split target" false ""; return
  check "tooltips: a tab strip action's tooltip under it; a labelled control has none"
    ((PxTargets.tooltipOps { s with hoverPt := some sp.centre, hoverSince := 0, nowMs := 2000 }).any
       (fun | .text _ y "Split Editor Right" _ _ _ _ => y > sp.y + sp.h | _ => false) &&
     (PxTargets.tooltipText "tab:a.lean").isNone && (PxTargets.tooltipText "tab.close:a.lean") ==
     some "Close") ""

/-- A scripted `move @target` keeps the hover (and so the tooltip) where it went, also when the
backend knows an older point of the real pointer: in a foreground run the real pointer was over the
window at some time, and the next frame must not put the hover back there. -/
private def scriptedHover (check : Check) : IO Unit := do
  let (r, b) ← PixelChrome.pxShell 1440 900
  let st := guiDocs 1440 900 #["/w/a.lean"]
  let some sh ← IdeilGui.step b {} { st } | check "scripted hover: shell" false ""; return
  -- the real pointer, seen in an earlier frame, somewhere over the editor
  r.ptRef.set (some (700, 400))
  let some sh ← IdeilGui.step b {} sh | check "scripted hover: frame" false ""; return
  r.events.set #[.mouse { kind := .drag, button := .none, col := 0, row := 0,
                          target := "activity:scm" }]
  let mut cur := sh
  for _ in [0:4] do
    let some sh' ← IdeilGui.step b {} cur | check "scripted hover: frames" false ""; return
    cur := sh'
  let some t := PxTargets.find? cur.st "activity:scm"
    | check "scripted hover: target" false ""; return
  check "a scripted move keeps the hover on its target (an older real pointer point)"
    (cur.st.hoverPt == some t.centre) s!"{cur.st.hoverPt} {t.centre}"
  -- a real move after it takes the hover again
  r.ptRef.set (some (720, 410))
  let some last ← IdeilGui.step b {} cur | check "scripted hover: last frame" false ""; return
  check "…and a real pointer move after it moves the hover"
    (last.st.hoverPt == some (720, 410)) s!"{last.st.hoverPt}"

private def image (check : Check) : IO Unit := do
  let s := guiDocs 1440 900 #["/w/a.lean"]
  let info : ImageInfo := { w := 2, h := 3, format := "PNG", bytes := 80 }
  let s := s.modifyDoc fun d =>
      { d with kind := .image info, doc := { d.doc with path := "/w/d.png" } }
  let ops := PxImage.ops s
  check
      "image: Fit / Zoom In / Zoom Out as codicons, 1:1 as a text action, the scale and the \
            info row in the UI font"
    (ops.any (fun | .icon c _ _ 16 _ _ => c == Codicon.cp "screen-full" | _ => false) &&
     ops.any (fun | .icon c _ _ 16 _ _ => c == Codicon.cp "zoom-in" | _ => false) &&
     ops.any (· matches .text _ _ "1:1" 12 _ 600 _) &&
     -- the scale and the info are status bar items (VS Code's image preview entries)
     Chrome.statusRightParts s == #["Whole Image", "2x3", "80B"]) ""
  let some zi := PxTargets.find? s "image.zoomIn" | check "image: zoom target" false ""; return
  let l := layout s
  check "image: a control stands for its [+] cells"
    (((VM.Hit.Map.of s).cellAt? zi.centre.1 zi.centre.2 true).any fun (c, r) =>
        RunImage.buttonAt l c r == some .zoomIn) ""

private def themeAndDiff (check : Check) : IO Unit := do
  let s := guiDocs 1440 900 #["/w/a.lean"]
  let te := (Command.run .openThemeEditor s).1
  let (tp, _) := (te.select (.slot .editor .fg)).openPicker .fg
  let some G := PxPicker.geo? tp | check "picker: geometry" false ""; return
  let ops := PxPicker.ops tp
  check
      "picker: a widget (r6, shadow), the title in the UI font, OK primary / Cancel / Default, \
            check / close icons"
    (ops.any (fun | .rect x y _ _ _ 6 _ => x == G.box.x && y == G.box.y | _ => false) &&
        ops.any (· matches .shadow ..) &&
     ops.any (fun | .text _ _ t 13 _ 600 _ => t.startsWith "editor.text" | _ => false) &&
     ops.any (· matches .text _ _ "OK" 12 _ _ _) &&
     ops.any (· matches .text _ _ "Default" 12 _ _ _) &&
     ops.any (fun | .icon c _ _ 16 _ _ => c == Codicon.cp "check" | _ => false)) ""
  check "picker: the hue strip as 24 swatches, the grid as 128, the inputs and the nudges"
    ((ops.filter fun (o : ChromeOp) => match o with | .rect _ _ _ _ (.rgb ..) 0 _ =>
                                                      true | _ => false).size ≥ 24 + 128 &&
     ops.any (fun | .icon c _ _ 12 _ _ => c == Codicon.cp "chevron-left" | _ => false) &&
     (PxTargets.find? tp "picker.button:OK").isSome) ""
  check "theme editor: no breadcrumbs row; the designer drawn in pixels over its cells"
    ((layout te).breadcrumbs.isEmpty && (PxThemeEd.geo? te).isSome &&
      !(PxThemeEd.ops te).isEmpty && (PxThemeEd.cellAt? te 700 400).isNone) ""
  -- the diff
  let dd := DiffData.make "a" "b" #["x", "y", "z"] #["x", "Y", "z", "w"]
  let sd := s.modifyDoc fun d => { d with kind := .diff dd }
  let ops := PxDiff.ops sd
  check
      "diff: the split as a 1 point line, the gutter's + / − / modified as codicons, an \
            overview ruler"
    (ops.any (fun | .rect _ _ 1 _ _ _ _ => true | _ => false) &&
     ops.any (fun | .icon c _ _ 12 _ _ =>
                    c == Codicon.cp "add" || c == Codicon.cp "diff-modified" | _ => false) &&
     ops.any (fun | .rect _ _ 6 _ _ 0 160 => true | _ => false)) ""

/-- A press + release at target `n` through the stub shell (`IdeilGui.step`) with no pointer motion
before it (the shell's hover elsewhere): the shell after it. -/
def pressCold (st : State) (n : String) : IO (Option State) := do
  let (r, b) ← pxShell 1440 900
  let some sh ← IdeilGui.step b {} { st := { st with pxGeom := none } } | return none
  let some sh ← IdeilGui.step b {} { sh with st := { sh.st with hoverPt := some (700, 450) } }
    | return none
  r.events.set #[.mouse { kind := .press, button := .left, col := 0, row := 0, target := n },
    .mouse { kind := .release, button := .left, col := 0, row := 0, target := n }]
  let some sh ← IdeilGui.step b {} sh | return none
  return some sh.st

private def pressNoMove (check : Check) : IO Unit := do
  let base := guiDocs 1440 900 #["/w/a.lean", "/w/b.lean"]
  let panel := { base with build := { base.build with visible := true }, panel :=
                             { base.panel with tab := .problems } }
  let cases : Array (String × State × String × (State → Bool)) := #[
    ("panel pill", panel, "panel.tab:Terminal", fun st => st.panel.tab == .terminal),
    ("panel action", panel, "panel.action:close", fun st => !st.build.visible),
    ("status item", base, "status:gotoLine", fun st => st.overlay.isSome),
    ("tab close", base, "tab.close:b.lean", fun st => st.docs.size == 1),
    ("tab", base, "tab:a.lean", fun st => st.active == 0),
    ("activity bar", base, "activity:search", fun st => st.overlay.isSome),
    ("title toggle", base, "title.panel", fun st => st.build.visible),
    ("toast close", { base with message := "hello" }, "toast.close", fun st => st.message.isEmpty)]
  for (what, st, n, ok) in cases do
    match ← pressCold st n with
    | some st' => check s!"press without a prior move: {what} (@{n}) acts on the press point"
                   (ok st') s!"{st'.message}"
    | none => check s!"press without a prior move: {what}" false "no shell"

/-- The infoview's redraw cost with 200 hypotheses (printed; a timing unit:
the timing stage of `scripts/qa.sh` runs it). -/
def infoTiming (check : Check) : IO Unit := do
  let hs : Array UIHyp := (Array.range 200).map fun i =>
      { names := #[s!"h{i}"], type := s!"x{i} = x{i}" }
  let gs : UIGoals := { goals := #[{ hyps := hs, type := "True" }] }
  let s0 := guiDocs 1440 900 #["/w/a.lean"]
  let s := { s0 with prefs :=
                       { s0.prefs with infoview := true, chrome :=
                                         { s0.prefs.chrome with infoButtons := true } } }
  let s := s.modifyDoc fun d => { d with info := { d.info with goals := gs } }
  let (n, frames) ← LeanTests.Support.timeOf do
    let mut n := 0
    for _ in [0:20] do
      let scr := render s s.cols s.rows
      let f := PxFrame.screen s scr
      n := n + f.chrome.size
    return n
  let (k, bodies) ← LeanTests.Support.timeOf do
    let mut k := 0
    for _ in [0:20] do k := k + (PxInfoBody.ops s).size
    return k
  LeanTests.Support.say
      note!"infoview, 200 hypotheses: composed frame {(frames / 20).usText} µs ({n / 20} chrome \
            ops), the body's pixel ops {(bodies / 20).usText} µs ({k / 20} ops)"
  LeanTests.Support.boundCheck check "infoview: 200 hypotheses redraw under 40 ms" (frames / 20)
    (.ofMs 40) "a frame" (strict := true)

/-- Runs the checks of this module, reporting each through `check`. -/
def run (check : Check) : IO Unit := do
  pressNoMove check
  infoview check; panel check; hoverAbove check; tabThumb check; infoExact check; toasts check;
      tooltips check; scriptedHover check; image check
  themeAndDiff check

end CellPagesPixel
