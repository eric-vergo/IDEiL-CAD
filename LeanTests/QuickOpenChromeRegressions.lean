/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import IdeilGui.Stub
import IdeilGui.Keys
import IdeilGui.Loop
import IdeilGui.Menu
import IdeilGui.Render
import LeanTests.Support.Check
import LeanTests.Support.Events
import Ideil.UI.Panel
import LeanTests.Support.Said

/-!
# Regression checks: terminal selection, quick open paths, chrome

Regression checks for terminal drag selection, the maximised panel, path queries in quick open,
tab close and pin messages, status bar items, breadcrumb picks, the infoview's width and the dead
key Alt-`, run from `LeanTests/Gui.lean`'s `main` on pure state and the stub backend.
-/

namespace QuickOpenChromeRegressions

open Ideil.Core Ideil.Term Ideil.UI IdeilGui
open LeanTests.Support (Check evs)

/-- The regression checks of the module. -/
def run (check : Check) : IO Unit := do
  -- the GUI layout (sidebar on): a drag that starts in the blank strip left of the
  -- terminal body (under the file tree) selects from the row's first column
  let g0 : State :=
    { State.ofDoc { buf := Buffer.ofString "def a := 1" } 140 40 with isGui := true }
  let g0 := { g0 with prefs := { g0.prefs with sidebar := true } }
  let (gs, _) := evs g0 [.key (.char '`') { alt := true }, .app (.ptySpawned 1 true ""),
    .app (.ptyOutput 1 ⟨"copy-me-456\r\n$ ".toUTF8⟩)]
  let b := Terminal.bodyRect (layout gs)
  check "terminal body right of the sidebar (setup)" (b.x > 3 && b.h > 0) s!"{repr b}"
  let strip := (gs.hitAt (b.x - 3) b.y).isNone
  let (sd, _) := evs gs [.mouse { kind := .press, button := .left, col := b.x - 3, row := b.y },
    .mouse { kind := .drag, button := .left, col := b.x + 5, row := b.y },
    .mouse { kind := .release, button := .left, col := b.x + 10, row := b.y }]
  check "terminal drag from the strip left of the body selects"
    (strip && Terminal.selText sd.term == "copy-me-456")
      s!"strip={strip} {repr (Terminal.selText sd.term)}"
  let (si, _) := evs gs [.mouse { kind := .press, button := .left, col := b.x + 2, row := b.y },
    .mouse { kind := .drag, button := .left, col := b.x + 6, row := b.y },
    .mouse { kind := .release, button := .left, col := b.x + 6, row := b.y }]
  check "terminal drag inside the body selects" (Terminal.selText si.term == "py-me")
    s!"{repr (Terminal.selText si.term)}"
  let (_, cc) := update si (.key (.ctrl 'c') { ctrl := true, cmd := true })
  check "terminal Cmd-C copies the drag" (cc == #[.setClipboard "py-me"]) s!"{repr cc}"
  -- `⤢` with 1, 2 and 10 tabs at 140x40 (command bar, breadcrumbs): the panel fills all
  -- but the tab bar and 3 editor rows, and `⤢` again restores it
  let tab (n : String) : EditorDoc :=
    { doc := { path := s!"/w/{n}.lean" }, buf := Buffer.ofString "theorem t : True := trivial" }
  for n in [1, 2, 10] do
    let docs := (List.range n).toArray.map fun i => tab s!"f{i}"
    let s0 : State := { docs, cols := 140, rows := 40, isGui := true }
    let s0 := (s0.withBar none).withChrome none
    let (sp, _) := update s0 (.app (.command .problems))
    let h0 := (layout sp).panel.h
    let sm := RunChrome.toggleMaxPanel sp
    let lm := layout sm
    let sr := RunChrome.toggleMaxPanel sm
    check s!"panel ⤢ with {n} tab(s) keeps the panel"
      (h0 > 0 && lm.panel.h ≥ 30 && lm.text.h ≥ 3 && (layout sr).panel.h == h0)
      s!"before {h0}, max {lm.panel.h} (text {lm.text.h}), restored {(layout sr).panel.h}"
  -- path queries in quick open
  let files := #["Check/Bad.lean", "Check/Basic.lean", "Check/Heavy.lean", "Other/Check.lean",
    "lakefile.lean"]
  let names (q : String) := (Fuzzy.rank q files (path := true)).toList.map fun (i, _) => files[i]!
  check "quick open: `Check/` lists the folder's files"
    ((names "Check/").length == 3 && (names "Check/").all (·.startsWith "Check/"))
      s!"{names "Check/"}"
  check "quick open: `Check/Ba` and `Ch/Hv` fuzzy inside segments"
    (names "Check/Ba" == ["Check/Bad.lean", "Check/Basic.lean"] && names "Ch/Hv" ==
      ["Check/Heavy.lean"])
    s!"{names "Check/Ba"} {names "Ch/Hv"}"
  check "quick open: without `/` unchanged" ((names "Check").length == 4)
    s!"{names "Check"}"
  -- the breadcrumb folder opens quick open with the scan (`Cmd.io .scanWorkspace`) and the files
  let bc : State :=
    { (State.ofDoc { doc := { path := "/w/Check/Lens.lean" },
                     buf := Buffer.ofString "def a := 1" } 140 40) with
    isGui := true, scan := some #["Check/Bad.lean", "Check/Lens.lean", "Main.lean"] }
  let bc := { bc with tree := { bc.tree with root := "/w" } }
  let (bq, _) := bc.openQuickOpen "Check/"
  let shown : List String := match bq.overlay with
    | some (.quickPick q) =>
      let its : Array PickItem := q.items
      q.filtered.toList.map fun (p : Nat × Nat) => ((its[p.1]?).map PickItem.label).getD ""
    | _ => []
  check "breadcrumb folder: quick open lists the folder"
    (shown.length == 2 && shown.all (·.startsWith "Check/")) s!"{shown}"
  -- `‖` pauses from any focus (the column found in the rendered title row)
  let iv0 : State :=
    { State.ofDoc { doc := { path := "/w/a.lean" },
                    buf := Buffer.ofString "theorem t : True := by\n  trivial\n" } 140 40
      with isGui := true }
  let iv0 := ((iv0.withBar none).withChrome none)
  let iv0 := { iv0 with prefs := { iv0.prefs with infoview := true } }
  for (focus, fname) in [(Focus.editor, "editor"), (Focus.infoview, "infoview")] do
    let s := { iv0 with focus }
    let li := layout s
    let row := (render s 140 40).rowText li.infoview.y
    let col? := (row.toList.zipIdx.find? (·.1 == '‖')).map (·.2)
    match col? with
    | none => check s!"‖ drawn ({fname} focus)" false row
    | some c =>
      let (sp, _) :=
        update s (.mouse { kind := .press, button := .left, col := c, row := li.infoview.y })
      check s!"‖ click pauses with {fname} focus" sp.cur.info.paused s!"col {c} row {row}"
  -- `×` twice on a dirty tab asks, and closes nothing
  let dt : State :=
    { docs := #[{ (tab "a") with doc := { path := "/w/a.lean", dirty := true } }, tab "b"],
                      cols := 140, rows := 40, isGui := true }
  let dt := (dt.withBar none).withChrome none
  let lt := layout dt
  let xcol := (List.range 140).find? fun c => dt.tabAt lt.tabBar.x c == some (0, true)
  match xcol with
  | none => check "tab × found" false ""
  | some c =>
    let press : Event := .mouse { kind := .press, button := .left, col := c, row := lt.tabBar.y }
    let (d1, _) := update dt press
    let (d2, _) := update d1 press
    check "tab × twice on a dirty tab asks and does not close"
      ((d1.mode matches .confirmClose 0) && d2.docs.size == 2 && d2.dialog?.isSome)
      s!"{d1.message} / {d2.docs.size}"
  -- GUI key names in the pin message
  let (pn, _) := RunInfoview.pin { iv0 with focus := .editor }
  check "pin message uses the shell's key names"
    -- the key the key map gives Pin/Unpin in the GUI
    ((pn.message.splitOn (KeyMap.keyName true .pinInfoview)).length == 2) pn.message
  -- the mark is on the keyword line (`sel`), not on the docstring the range starts with
  let lines := #["/-- The digits", "of something. -/", "theorem chi4 : True := trivial"]
  let dd : UIDeclStatus := { name := "chi4", kind := "theorem", start := ⟨0, 0⟩, stop := ⟨2, 30⟩,
                             sel := ⟨2, 8⟩, status := .accomplished }
  let dst : UIDeclStatuses :=
    { decls := #[dd], text := lines, version := 1, coveredThroughLine := 3, complete := true }
  check "decl mark on the theorem line, not the docstring"
    ((dst.atLine 3 2 lines[2]!).isSome && (dst.atLine 3 0 lines[0]!).isNone) ""
  -- the status bar never cuts an item in the middle; the pid tail goes first
  for (cols, chrome) in [(80, true), (80, false), (100, true), (140, true)] do
    let st0 : State :=
      LeanTests.Support.acknowledged
        { docs := #[tab "Chi4", tab "Heavy"], cols := cols, rows := 40, isGui := true }
    let st :=
      { st0 with engineLabel := "supervised idle (pid 76275) rss=2168M" }
    let st := { st with checkLabel := "check: con-leche ✓ 26 (56 ms)" }
    -- (the label keeps its tick for a document the engine finished and the re-check accepted)
    let st := LeanTests.Support.saidActive st fun d _ =>
      { engine := some (.ready, d.editGen), check := some (.accepted, d.editGen) }
    let st := st.withChrome (if chrome then none else some "off")
    let t := statusText st
    let items := ["supervised idle", "check: con-leche ✓ 26 (56 ms)",
      "check: con-leche ✓",
      "F1 commands", "Lean 4", "LF", "UTF-8", "Spaces: 2", "rss=2168M", "Col 1"]
    let tr := (t.trimAsciiEnd.toString)
    check s!"status at {cols} cols (chrome {chrome}) fits and ends on a whole item"
      (t.length ≤ cols && items.any (tr.endsWith ·) &&
        ((t.splitOn "(pid").length == 1 || t.length < cols)) t
  -- the breadcrumb symbol pick preselects the symbol at the cursor
  let txt := String.intercalate "\n" ((List.range 14).map fun i => s!"-- line {i}")
  let sym (n : String) (a b : Nat) : UISymbol :=
    { name := n, kind := "declaration", selection := (⟨a, 8⟩, ⟨a, 9⟩), depth := 0,
      range := (⟨a, 0⟩, ⟨b, 5⟩) }
  let bs0 : State :=
    { State.ofDoc { doc := { path := "/w/Check/Lens.lean" },
                    buf := (Buffer.ofString txt).setCursor ⟨10, 2⟩ } 140 40 with isGui := true }
  let bs0 := (bs0.withBar none).withChrome none
  let bs := bs0.modifyDoc fun d =>
    { d with symbols := #[sym "long_err" 0 3, sym "other" 4 7, sym "slow_one" 8 12] }
  let lb := layout bs
  let ccol := (List.range 140).find? fun c =>
    c ≥ lb.breadcrumbs.x &&
      (match Chrome.crumbAt bs (c - lb.breadcrumbs.x) with | some (.symbol _) => true | _ => false)
  match ccol with
  | none => check "breadcrumb symbol segment found" false (repr lb.breadcrumbs).pretty
  | some c =>
    let (bp, _) := update bs
      (.mouse { kind := .press, button := .left, col := c, row := lb.breadcrumbs.y })
    let selLabel := match bp.overlay with
      | some (.quickPick q) => ((q.selected?).map PickItem.label).getD "-"
      | _ => "no pick"
    check "breadcrumb symbol pick selects the current symbol" (selLabel == "slow_one")
      selLabel
  -- OUTLINE and `[ Restart File ]` without an engine
  let roBase : State :=
    { iv0 with prefs := { iv0.prefs with sidebar := true, infoview := true },
               engineLabel := "supervised idle" }
  let ro := roBase.modifyDoc fun d => { d with readOnly := true }
  let ext := { roBase with engineLabel := "external idle" }
  let scrText (s : State) : String := "\n".intercalate
    ((List.range 40).map (render s 140 40).rowText)
  let has (s : State) (t : String) : Bool := ((scrText s).splitOn t).length > 1
  -- the external engine answers symbols (`(no symbols yet)` until then); a read-only tab
  -- says "unavailable" only before its syntactic outline ran (`LeanOutline` checks it after)
  check
    "OUTLINE: read-only tab before the scan unavailable, external tab waits for symbols"
    (has ro "(symbols unavailable)" && has ext "(no symbols yet)" &&
      !has ext "(symbols unavailable)" && has roBase "(no symbols yet)")
      s!"{has ro "(symbols unavailable)"} {has ext "(no symbols yet)"} \
        {has roBase "(no symbols yet)"} {has roBase "OUTLINE"}"
  check "no [ Restart File ] on a read-only tab"
    (!has ro "[ Restart File ]" && has roBase "[ Restart File ]") ""
  -- the selected infoview row has one background (spans keep their fg)
  let th := Theme.gui
  let sp : UISpan := { start := 0, stop := 12, kind := "const", name? := some "rokickiDigit" }
  let hy : UIHyp := { names := #["h"], type := "rokickiDigit k = 1", typeSpans := #[#[sp]] }
  let g : UIGoal := { hyps := #[hy], type := "True", goalPrefix := "⊢ " }
  let ist0 : Infoview.InfoviewState := { goals := { goals := #[g] }, focused := true }
  let plain := ist0.render th 60
  let hrow := ((List.range plain.size).find? fun i =>
    (String.ofList ((plain.getD i #[]).toList.map (·.ch))).contains 'D').getD 0
  let rows := { ist0 with sel := hrow }.render th 60
  let bgs := ((rows.getD hrow #[]).toList.map (·.style.bg)).eraseDups
  check "selected infoview row: one background"
    (hrow > 0 && bgs == [th.selection.bg]) s!"row {hrow}: {bgs.length} bgs"
  -- a narrow window: the infoview yields width before the editor gets under 30 columns
  let nw : State :=
    { iv0 with cols := 50, rows := 15,
               prefs := { iv0.prefs with infoview := true, infoWidth := 32, sidebar := false } }
  let ln := layout nw
  check "narrow window: the editor keeps 30 columns next to the infoview"
    (ln.infoview.w == 20 && ln.gutter.w + ln.text.w == 30) s!"info {ln.infoview.w} text {ln.text.w}"
  -- an error whose start row is cut (`»`) shows its lens on its next row
  let longL := "theorem long_err : " ++ String.ofList (List.replicate 120 'x')
  let le0 : State :=
    { State.ofDoc { doc := { path := "/w/L.lean" },
                    buf := Buffer.ofString (longL ++ "\n  by simp\nend") } 80 20
      with errorLens := true }
  let dg : Diag :=
    { start := ⟨0, 8⟩, stop := ⟨1, 9⟩, severity := .error, message := "unsolved goals" }
  let le := le0.modifyDoc fun d => { d with diagnostics := #[dg] }
  let lyl := layout le
  let r0 := (render le 80 20).rowText lyl.text.y
  let r1 := (render le 80 20).rowText (lyl.text.y + 1)
  check "error lens on the first uncut row of the error"
    ((r0.splitOn "»").length == 2 && (r1.splitOn "unsolved goals").length == 2) s!"{r0} / {r1}"
  -- the dead key Alt-` leaves pending is undone on the next character
  let ag : Event := .key (.char '`') { alt := true }
  let ch (c : Char) : Event := .key (.char c) {}
  let (p1, e1) := Keys.undoDeadGrave none 1000 #[ag]
  let (p2, e2) := Keys.undoDeadGrave p1 1200 #[ch 'è', ch 'c', ch 'h', ch 'o']
  check "Alt-` then è types e" (e1 == #[ag] && p1 == some 1000 && e2 ==
    #[ch 'e', ch 'c', ch 'h', ch 'o'] && p2.isNone) s!"{repr e2}"
  let (_, e3) := Keys.undoDeadGrave (some 1000) 1300 #[ch '`', ch 'c', ch 'l']
  check "Alt-` then `c types c" (e3 == #[ch 'c', ch 'l']) s!"{repr e3}"
  let (p6, _) := Keys.undoDeadGrave none 1000 #[ag, ag]
  let (_, e4) := Keys.undoDeadGrave p6 3000 #[ch 'è']
  let (_, e5) := Keys.undoDeadGrave none 3000 #[ch 'è', ch '`']
  let (_, e7) := Keys.undoDeadGrave (some 1000) 9000 #[ch '`']
  check
    "è after Alt-` twice or without it stays; a lone backtick (F9 after Alt-`) is dropped"
    (p6.isNone && e4 == #[ch 'è'] && e5 == #[ch 'è', ch '`'] && e7.isEmpty) s!"{repr e4} {repr e7}"

end QuickOpenChromeRegressions
