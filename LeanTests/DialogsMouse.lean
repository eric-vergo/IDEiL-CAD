/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import IdeilGui.Stub
import IdeilGui.Loop
import IdeilGui.Menu
import IdeilGui.Script
import IdeilGui.Mouse
import LeanTests.Support.Check
import LeanTests.Support.Events
import LeanTests.Support.Fixtures
import LeanTests.Support.Flow
import LeanTests.Support.Mouse
import Ideil.UI.Panel

/-!
# Dialogs, popups and the find bar by mouse

Dialogs, popups and the find bar (mouse parity), run from `LeanTests/Gui.lean`'s `main`:
the shared dialog (`Ideil/UI/Dialog.lean`, `Ideil/UI/RunDialog.lean`: geometry, keys, mouse, the
quit / close / overwrite / replace-all flows button by button and key by key), the key reference's
`[×]` / wheel / outside press, the completion popup (click, wheel), the hover box (wheel, `Go to
Definition`), the find bar buttons, drag-select auto-scroll on the tick, the horizontal wheel
(decoders, reducer), the stub backend (pointer, `deco box`), and the cells of
`tests/gui/dialogs_mouse.txt`.
-/

namespace DialogsMouse

open Ideil.Core Ideil.Term Ideil.UI IdeilGui
open LeanTests.Support (guiDoc Check cmd evs keys typed)
open LeanTests.Support.Mouse (click mouse)

private def doc (p : String) (text : String) (dirty : Bool := false) : EditorDoc :=
  { buf := Buffer.ofString text, doc := { path := p, dirty }, savedLines :=
      if dirty then some #["saved"] else none }

/-- The GUI state of the script (140×40, sidebar, command bar and chrome on). -/
def gui (text : String) (cols := 140) (rows := 40) : State :=
  guiDoc "/w/ok.lean" text cols rows

/-- The find bar buttons' cells (`CellFind.cellHits`) of find state `f` drawn in `rc`. -/
def buttonHits (f : FindState) (rc : Rect) : Array (FindButton × Rect) :=
  (CellFind.cellHits (VM.Find.ofFind f) rc).filterMap fun
    | (.button b, r) => some (b, r)
    | _ => none

/-- The cell a click on find button `b` of find state `f` in `rc` presses (`(0, 0)`: none). -/
def findCell (f : FindState) (rc : Rect) (b : FindButton) : Nat × Nat :=
  match (buttonHits f rc).find? (·.1 == b) with
  | some (_, r) => (r.x + 1, r.y)
  | none => (0, 0)

/-- The `[×]` cells of the key reference box `r`: `(x, width)`. -/
def helpClose (r : Rect) : Nat × Nat :=
  (((CellHelp.cellHits r).get? .close).map fun c => (c.x, c.w)).getD (0, 0)

/-- A terminal state (80×24) with one dirty tab. -/
def tuiDirty : State := { docs := #[doc "/w/a.lean" "x\n" true], cols := 80, rows := 24 }

private def dialogOf (s : State) : Option Dialog := s.dialog?
private def buttonCell (s : State) (i : Nat) : Nat × Nat :=
  match s.dialog? with
  | some d => let rc := d.rect s.cols s.rows; match (d.buttonCells rc)[i]? with
    | some (_, x, _) => (x + 1, Dialog.buttonRow rc) | none => (0, 0)
  | none => (0, 0)

/-- The cells `tests/gui/dialogs_mouse.txt` presses (140×40, chrome on,
`tests/fixtures/ok.lean`). -/
structure ScriptCells where
  /-- The quit dialog's `[Cancel]` button. -/
  quitCancel : Nat × Nat := (77, 19)
  /-- The close dialog's `[Cancel]` button. -/
  closeCancel : Nat × Nat := (76, 19)
  /-- The word the double click selects. -/
  wordP : Nat × Nat := (45, 2)
  /-- The find bar's next button (after the two toggles for whole word and regex). -/
  findNext : Nat × Nat := (118, 37)
  /-- The find bar's match-case toggle. -/
  findCase : Nat × Nat := (122, 37)
  /-- The find bar's close button. -/
  findClose : Nat × Nat := (137, 37)
  /-- The key reference's `[×]` (the GUI key list is narrower: no shadowed keys). -/
  helpClose : Nat × Nat := (98, 1)
  /-- The cell the hover box is anchored at. -/
  hoverAnchor : Nat × Nat := (58, 2)
  /-- The hover box's `Go to Definition` row. -/
  hoverLink : Nat × Nat := (59, 4)

/-- Runs the checks of this module, reporting each through `check`. -/
def run (check : Check) : IO Unit := do
  -- 1. the dialog's pure parts
  let d : Dialog :=
      { title := "T", body := #["one", "two"], buttons :=
          #[("Save All", .saveAll), ("Discard", .discard), ("Cancel", .cancel)],
                      keys := #[(.ctrl 's', 0), (.ctrl 'q', 1)] }
  let rc := d.rect 80 24
  check "dialog: rect centred, body + 3 rows"
      (rc.h == 5 && rc.y == (23 - 5) / 2 && rc.x == (80 - rc.w) / 2 && rc.w ≥ d.buttonsWidth + 4)
      s!"{repr rc}"
  let cells := d.buttonCells rc
  check "dialog: button cells right-aligned, one space apart" (cells.size == 3 &&
    (cells.map fun (_, x, w) => (x, w)) ==
    #[(rc.x + rc.w - 2 - d.buttonsWidth, 10), (rc.x + rc.w - 2 - d.buttonsWidth + 11, 9),
      (rc.x + rc.w - 10, 8)]) s!"{repr cells}"
  check "dialog: buttonAt / cancelIdx / moveSel wraps / keyButton?"
      (d.buttonAt rc (rc.x + rc.w - 3) (Dialog.buttonRow rc) == some 2 &&
    d.buttonAt rc (rc.x + 1) (Dialog.buttonRow rc) == none &&
    d.buttonAt rc (rc.x + rc.w - 3) rc.y == none &&
    d.cancelIdx == 2 && (d.moveSel (-1)).sel == 2 && ((d.moveSel 1).moveSel 1).sel == 2 &&
    (d.moveSel 3).sel == 0 &&
    d.keyButton? (.ctrl 'q') == some 1 && d.keyButton? (.ctrl 'x') == none) ""
  -- 2. the quit flow (Ctrl-Q on a dirty tab), keys as before and the buttons
  let (q, cq) := keys tuiDirty [.ctrl 'q']
  check "quit: dialog + mode + message as before"
      (q.mode == .confirmQuit && cq.isEmpty && q.message == q.quitPromptFor &&
    (dialogOf q).map (·.buttons.map (·.1)) == some #["Save All", "Discard", "Cancel"] &&
    (dialogOf q).map (·.body) == some #["Unsaved changes in a.lean."]) q.message
  let (qq, cqq) := keys q [.ctrl 'q']
  check "quit: Ctrl-Q again is ignored: the dialog stays, nothing quits"
    (!cqq.contains .quit && qq.mode == .confirmQuit && (dialogOf qq).isSome) ""
  check "quit: Tab then Enter (Discard) quits" ((keys q [.tab, .enter]).2.contains .quit) ""
  let (qs, cs) := keys q [.ctrl 's']
  check "quit: Ctrl-S saves all and then quits when each save succeeded, dialog gone"
      (cs == #[.saveAll, .quitIfSaved] && qs.overlay.isNone && qs.mode == .normal &&
        qs.message == "") ""
  let (qe, ce) := keys q [.esc]
  check "quit dialog: Esc cancels the dialog"
      (ce.isEmpty && qe.overlay.isNone && qe.mode == .normal && qe.message == "") ""
  check "quit: Enter = Save All (selected), then the quit when each save succeeded"
    ((keys q [.enter]).2 == #[.saveAll, .quitIfSaved]) ""
  check "quit: Right Enter = Discard" ((keys q [.right, .enter]).2.contains .quit) ""
  check "quit: Tab Tab Enter = Cancel; Left wraps to Cancel"
      ((keys q [.tab, .tab, .enter]).1.overlay.isNone &&
        !(keys q [.tab, .tab, .enter]).2.contains .quit &&
    (dialogOf (keys q [.left]).1).map (·.sel) == some 2) ""
  let (qx, cx) := keys q [.char 'y']
  check "quit: other keys are swallowed (modal)"
      (cx.isEmpty && (dialogOf qx).isSome && qx.buf.lines == tuiDirty.buf.lines) ""
  let (c0, c1, c2) := (buttonCell q 0, buttonCell q 1, buttonCell q 2)
  check "quit: click [Save All]: the saves, then the quit when each succeeded"
    ((evs q (click c0.1 c0.2)).2 == #[.saveAll, .quitIfSaved]) s!"{c0}"
  check "quit dialog: clicking Discard quits" ((evs q (click c1.1 c1.2)).2.contains .quit) s!"{c1}"
  let (qc, ccm) := evs q (click c2.1 c2.2)
  check "quit dialog: clicking Cancel closes the dialog"
      (ccm.isEmpty && qc.overlay.isNone && qc.mode == .normal) s!"{c2}"
  let (qo, co) := evs q (click 5 5)
  check "quit: a press outside does nothing"
      (co.isEmpty && (dialogOf qo).isSome && qo.mode == .confirmQuit && qo.buf.cur == q.buf.cur) ""
  let (qm, _) := evs q [mouse .drag c1.1 c1.2 .none]
  check "quit: motion over a button selects it" ((dialogOf qm).map (·.sel) == some 1) ""
  let (cr, ccr) := evs tuiDirty [.closeRequest, .closeRequest]
  check "quit: the close button asks as Ctrl-Q does; a second close request leaves the dialog"
      (!ccr.contains .quit && cr.mode == .confirmQuit && (dialogOf cr).isSome) ""
  -- only the terminal's command in the way: [Quit] [Cancel]
  let busy : State :=
      { docs := #[doc "/w/a.lean" "x\n"], cols := 80, rows := 24, term :=
          { busy := true, alive := true } }
  let (qb, _) := keys busy [.ctrl 'q']
  check "quit: terminal busy → [Quit] [Cancel], Cancel selected"
      ((dialogOf qb).map (·.buttons.map (·.1)) == some #["Quit", "Cancel"] &&
    (dialogOf qb).map (·.sel) == some 1 && !(keys qb [.ctrl 'q']).2.contains .quit &&
    (keys qb [.tab, .enter]).2.contains .quit && !(keys qb [.enter]).2.contains .quit) ""
  -- 3. the close flow (Ctrl-W on a dirty tab; the tab's ×)
  let two : State :=
      { docs := #[doc "/w/a.lean" "a\n", doc "/w/b.lean" "b\n" true], active := 1, cols :=
          80, rows := 24 }
  let (w, cw) := keys two [.ctrl 'w']
  check "close: dialog + mode + message as before"
      ((w.mode matches .confirmClose 1) && cw.isEmpty &&
    w.message == "Unsaved changes in b.lean. Enter saves, Tab and Enter discard, Esc cancels" &&
    (dialogOf w).map (·.buttons.map (·.1)) == some #["Save", "Discard", "Cancel"]) w.message
  let w2 := (keys w [.ctrl 'w', .ctrl 'w']).1
  check "close: Ctrl-W again does not answer the dialog"
    (w2.docs.size == 2 && (dialogOf w2).isSome && w2.mode matches .confirmClose 1) ""
  check "close: Tab and Enter discard" ((keys w [.tab, .enter]).1.docs.size == 1) ""
  check "close: Esc keeps it"
      ((keys w [.esc]).1.docs.size == 2 && (keys w [.esc]).1.mode == .normal &&
        (keys w [.esc]).1.overlay.isNone) ""
  let (ws, cws) := keys w [.enter]
  check "close: Enter = Save (the tab stays, `.save` emitted)"
      (cws.contains .save && ws.docs.size == 2 && ws.active == 1 && ws.overlay.isNone)
      s!"{repr cws}"
  let (b0, b1, b2) := (buttonCell w 0, buttonCell w 1, buttonCell w 2)
  check "close dialog: clicking Save saves the tab" ((evs w (click b0.1 b0.2)).2.contains .save) ""
  check "close: click [Discard] closes the tab"
      ((evs w (click b1.1 b1.2)).1.docs.size == 1 && (evs w (click b1.1 b1.2)).1.mode == .normal) ""
  check "close dialog: clicking Cancel keeps the tab"
      ((evs w (click b2.1 b2.2)).1.docs.size == 2 && (evs w (click b2.1 b2.2)).1.overlay.isNone) ""
  -- Save from the other tab: Ctrl-W asked about tab 1 while tab 0 is active? (the × on a non-active
  -- tab)
  let (w0, _) := (keys { two with active := 0 } []).1.closeTab 1 |> fun (s, _) => (s, ())
  let (w0s, c0s) := keys w0 [.enter]
  check "close: Save on another tab switches to it first" (w0s.active == 1 && c0s.contains .save)
      ""
  -- the dirty tab's × while its close dialog is up does nothing (chrome on, 120 cols)
  let twoG : State := { two with cols := 120, rows := 30, isGui := true }
  let twoG := (twoG.withChrome (some "on")).ensureVisible
  let lG := layout twoG
  let scrG := render twoG 120 30
  let xs := (List.range 120).filter fun c => (scrG.get lG.tabBar.y c).ch == '×'
  match xs with
  | [x0, x1] =>
    let (g1, _) := evs twoG (click x1 lG.tabBar.y)
    let (g2, _) := evs g1 (click x1 lG.tabBar.y)
    check "close: tab × opens the dialog; × again does not answer it"
        ((g1.mode matches .confirmClose 1) && (dialogOf g1).isSome && (dialogOf g2).isSome &&
          g2.docs.size == 2)
        s!"{x0} {x1}"
    let (g3, _) := evs g1 (click x0 lG.tabBar.y)
    check "close: the other tab's × is swallowed while the dialog is up"
        (g3.docs.size == 2 && (dialogOf g3).isSome) ""
  | _ => check "close: two tab × cells" false s!"{xs}"
  -- 4. the overwrite flow (`State.overwriteDialog`, opened by the shell's `.save` on
  -- `.changedOnDisk`)
  let ov := tuiDirty.openDialog (State.overwriteDialog "a.lean")
  check "overwrite: Cancel selected, three buttons"
      ((dialogOf ov).map (·.sel) == some 2 && (dialogOf ov).map (·.buttons.map (·.1)) ==
        some #["Overwrite", "Revert", "Cancel"]) ""
  let (o1, c1o) := keys ov [.ctrl 's']
  check "overwrite: Ctrl-S again does not answer the dialog"
      (c1o.isEmpty && !o1.overwriteArmed && (dialogOf o1).isSome) ""
  check "overwrite: Enter = Cancel disarms"
      ((keys ov [.enter]).2.isEmpty && !(keys ov [.enter]).1.overwriteArmed &&
        (keys ov [.enter]).1.overlay.isNone) ""
  check "overwrite dialog: Esc disarms the overwrite"
      (!(keys ov [.esc]).1.overwriteArmed && (keys ov [.esc]).1.overlay.isNone) ""
  let (ob0, ob1, ob2) := (buttonCell ov 0, buttonCell ov 1, buttonCell ov 2)
  check "overwrite dialog: clicking Overwrite saves"
      ((evs ov (click ob0.1 ob0.2)).2 == #[.save] && (evs ov (click ob0.1 ob0.2)).1.overwriteArmed)
      ""
  check "overwrite: click [Revert] reloads from disk"
      ((evs ov (click ob1.1 ob1.2)).2 == #[.checkDisk false true] &&
        !(evs ov (click ob1.1 ob1.2)).1.overwriteArmed) ""
  check "overwrite dialog: clicking Cancel does not save"
      ((evs ov (click ob2.1 ob2.2)).2.isEmpty && !(evs ov (click ob2.1 ob2.2)).1.overwriteArmed) ""
  -- 5. Replace in Files: the confirmation is a dialog `[Replace N] [Cancel]`
  let s0 : State :=
      { docs := #[doc "/r/a.lean" "x one\nx", doc "/r/b.lean" "two x"], active := 1, cols :=
          100, rows := 30, tree := { root := "/r", cwd := "/r" } }
  let (s1, _) := evs s0 [.key (.char 'F') { alt := true }, .key (.char 'x') {}, .key .enter {}]
  let diskHits := (Search.inLines "/r/c.lean" #["x c"] "x").1
  let openHits := s1.search.buffers.flatMap fun b =>
    (Search.inLines b.tab.path b.lines "x").1.map fun h => { h with tabs := #[b.tab] }
  let hits := openHits ++ diskHits.filter (·.path == ("/r/c.lean" : System.FilePath))
  let (s2, _) := evs s1 [.app (.searchDone 1 hits { count := hits.size })]
  let (s3, _) :=
      evs s2 [.key (.ctrl 'h') { ctrl := true, shift := true }, .key .enter {}, .key (.char 'y') {},
        .key .enter {}]
  check "replace dialog: it shows the title and its buttons"
      ((dialogOf s3).map (·.title) == some "Replace in Files" &&
    (dialogOf s3).map (·.buttons.map (·.1)) == some #["Replace 4", "Cancel"] &&
    (dialogOf s3).map (·.body) == some #["Replace \"x\" → \"y\": 4 matches in 3 files?"])
    s!"{repr (dialogOf s3)}"
  let (s4, c4) := keys s3 [.enter]
  check "replace: Enter replaces (buffers edited, disk job)"
      (s4.docs[0]!.buf.lines == #["y one", "y"] && s4.docs[1]!.buf.lines == #["two y"] &&
    c4.any (fun | .io (.replaceInFiles ..) => true | _ => false) && s4.overlay.isNone) s!"{repr c4}"
  let (s5, _) := keys s3 [.esc]
  check "replace: Esc cancels, phase idle"
      (s5.overlay.isNone && (match s5.search.phase with | .idle => true | _ => false) &&
        s5.docs[1]!.buf.lines == #["two x"]) ""
  let (rb0, rb1) := (buttonCell s3 0, buttonCell s3 1)
  check "replace: click [Replace 4]"
      ((evs s3 (click rb0.1 rb0.2)).1.docs[1]!.buf.lines == #["two y"]) ""
  check "replace dialog: clicking Cancel changes no file"
      ((evs s3 (click rb1.1 rb1.2)).1.docs[1]!.buf.lines == #["two x"] &&
        (evs s3 (click rb1.1 rb1.2)).1.overlay.isNone) ""
  -- 6. `DialogAction.run` and `deletePath`
  let dr := tuiDirty.openDialog
      { title := "Run", buttons := #[("Palette", .run .palette), ("Cancel", .cancel)] }
  check "dialog: run c closes and runs the command"
      (match (keys dr [.enter]).1.overlay with | some (.quickPick _) => true | _ => false) ""
  let dd := tuiDirty.openDialog
      { title := "Delete",
        buttons := #[("Delete", .deletePath "/w/x.lean" false), ("Cancel", .cancel)] }
  check "dialog: deletePath arm (the shell's delete job)"
      ((keys dd [.enter]).1.overlay.isNone && (keys dd [.enter]).2 ==
        #[.io (.deletePath "/w/x.lean" false)]) ""
  -- 7. drawing: the TUI frame, the GUI's blank frame + `deco box`, the selected button
  let scrQ := render q 80 24
  let rq := (dialogOf q).get!.rect 80 24
  check "draw TUI: box-drawing frame, title, body, buttons"
      ((scrQ.get rq.y rq.x).ch == '┌' && (scrQ.get (rq.y + rq.h - 1) (rq.x + rq.w - 1)).ch == '┘' &&
    (scrQ.get (rq.y + 1) rq.x).ch == '│' && ((scrQ.rowText rq.y).splitOn " Quit ").length == 2 &&
    ((scrQ.rowText (rq.y + 1)).splitOn "Unsaved changes in a.lean.").length == 2 &&
    ((scrQ.rowText (Dialog.buttonRow rq)).splitOn "[Save All] [Discard] [Cancel]").length == 2 &&
    scrQ.cursor == none) s!"{scrQ.rowText rq.y}"
  check "draw TUI: the selected button in popupSel"
      ((scrQ.get (Dialog.buttonRow rq) c0.1).style == q.theme.popupSel &&
    (scrQ.get (Dialog.buttonRow rq) c2.1).style != q.theme.popupSel) ""
  let g0 := gui "theorem t : True := by\n  trivial\n"
  let (g1, _) := cmd g0 .toggleComment
  let (gq, _) := cmd g1 .quit
  let rg := (dialogOf gq).get!.rect 140 40
  let scrGq := render gq 140 40
  check "draw GUI: blank frame cells, rounded deco box, lines clipped under it"
      ((scrGq.get rg.y rg.x).ch == ' ' &&
    scrGq.decos.any
    (fun d => match d with | .box x y w h _ _ _ =>
                             x == rg.x && y == rg.y && w == rg.w && h == rg.h | _ => false) &&
    !scrGq.decos.any
    (fun d => match d with | .vline c r n .. =>
                             rg.x ≤ c && c < rg.x + rg.w && r ≤ rg.y && rg.y < r + n | _ => false))
                             s!"{repr rg}"
  -- 8. the key reference by mouse
  let (h0, _) := keys g0 [.fn 1]
  let (h1, _) := evs (cmd g0 .help).1 []
  check "help: F1 is the palette; `help` opens the reference"
      (h0.overlay.isSome && h1.mode == .help) ""
  let hr := (helpRect? h1).getD {}
  let (hx, hw) := helpClose hr
  let scrH := render h1 140 40
  check "help: [×] drawn on the title row"
      (((scrH.rowText (hr.y + 1)).drop hx).take hw == "[×]" && hx + hw == hr.x + hr.w - 2)
      s!"{scrH.rowText (hr.y + 1)}"
  check "help: click on [×] closes" ((evs h1 (click (hx + 1) (hr.y + 1))).1.mode == .normal) ""
  check "help: click outside closes, inside stays"
      ((evs h1 (click 2 (hr.y + 5))).1.mode == .normal &&
        (evs h1 (click (hr.x + 5) (hr.y + 5))).1.mode == .help &&
    (evs h1 (click 2 (hr.y + 5))).1.buf.cur == h1.buf.cur) ""
  let (hw1, _) := evs h1 [mouse .wheelDown (hr.x + 5) (hr.y + 5) .none]
  let (hw2, _) := evs hw1 [mouse .wheelUp (hr.x + 5) (hr.y + 5) .none]
  check "help: wheel scrolls 3 rows, back up, clamped"
      (hw1.helpScroll == 3 && hw2.helpScroll == 0 && hw1.mode == .help &&
    (evs h1 (List.replicate 200 (mouse .wheelDown (hr.x + 5) (hr.y + 5) .none))).1.helpScroll ==
    KeyMap.helpMaxScroll 40 true) s!"{hw1.helpScroll}"
  check "help: pointer hand over [×], default elsewhere in the box"
      (IdeilGui.shapeAt h1 (hx + 1) (hr.y + 1) == .pointingHand &&
    IdeilGui.shapeAt h1 (hr.x + 5) (hr.y + 5) == .default) ""
  -- TUI too (80×24, scrolled reference)
  let (th, _) := cmd tuiDirty .help
  let tr := (helpRect? th).getD {}
  let (tx, _) := helpClose tr
  check "help TUI: [×] closes, wheel scrolls"
      ((evs th (click (tx + 1) (tr.y + 1))).1.mode == .normal &&
    (evs th [mouse .wheelDown (tr.x + 3) (tr.y + 3) .none]).1.helpScroll == 3) ""
  -- 9. the completion popup: click accepts a row, the wheel scrolls
  let items : Array UICompletionItem := (Array.range 12).map fun i =>
      { label := s!"ab{Char.ofNat ('a'.toNat + i)}" }
  let cb : State :=
      { docs := #[{ buf := (Buffer.ofString "ab").setCursor ⟨0, 2⟩, doc :=
                      { path := "/w/c.lean" } }], cols := 80, rows := 24 }
  let cst : CompletionState := { items, filtered := Array.range 12, prefixStart := ⟨0, 0⟩ }
  let cb := { cb with completion? := some cst }
  let crc := completionRect cb (layout cb) cst
  check "completion: 10 rows below the word"
      (crc.h == 10 && crc.y == 1 && crc.x == (layout cb).text.x) s!"{repr crc}"
  let (ca, cca) := evs cb (click (crc.x + 2) (crc.y + 1))
  check "completion: click on row 1 accepts `abb`"
      (ca.buf.lines == #["abb"] && ca.completion?.isNone && cca.contains .docChanged)
      s!"{ca.buf.lines}"
  let (cw1, _) := evs cb [mouse .wheelDown (crc.x + 2) (crc.y + 1) .none]
  check "completion: wheel scrolls one row (the selection stays), clamped"
      (cw1.completion?.map (·.scroll) == some 1 && cw1.completion?.map (·.sel) == some 0 &&
    (evs cb (List.replicate 9 (mouse .wheelDown (crc.x + 2) (crc.y + 1) .none))).1.completion?.map
    (·.scroll) == some 2 &&
    (evs cw1 [mouse .wheelUp (crc.x + 2) (crc.y + 1) .none]).1.completion?.map (·.scroll) == some 0)
    s!"{repr (cw1.completion?.map (·.scroll))}"
  let (cw2, _) := evs cw1 (click (crc.x + 2) (crc.y + 0))
  check "completion: after the wheel, row 0 is item 1" (cw2.buf.lines == #["abb"])
      s!"{cw2.buf.lines}"
  check "completion: pointer hand over the rows; a press outside still closes it"
      (IdeilGui.shapeAt cb (crc.x + 2) (crc.y + 3) == .pointingHand &&
    (evs cb (click 70 20)).1.completion?.isNone) ""
  -- 10. the hover box: the wheel scrolls long docs, the link row goes to the definition
  let hv : UIHover :=
      { signature := "foo : Nat", doc :=
          "\n\n".intercalate ((List.range 14).map fun i => s!"para {i}") }
  let hb : State :=
      { docs := #[{ buf := Buffer.ofString "foo bar\nbaz\n", doc := { path := "/w/h.lean" } }],
        cols := 80, rows := 24 }
  let hs := { Hover.ofAnswer hv ⟨0, 0⟩ with gotoAnchor := true }
  let hb := { hb with hover? := some hs }
  let hrc := hoverRect hb (layout hb) hs
  check "hover: 8 rows + the link row, all rows kept"
      (hs.lines.size == 8 && hs.all.size > 8 && hrc.h == 9 && hs.visible == hs.lines)
      s!"{repr hrc} {hs.all.size}"
  let scrHv := render hb 80 24
  check "hover: the link row drawn last"
      (((scrHv.rowText (hrc.y + hrc.h - 1)).splitOn HoverState.linkText).length == 2 &&
    (scrHv.rowText (hrc.y + 7)).contains "…") s!"{scrHv.rowText (hrc.y + 8)}"
  let (hv1, _) := evs hb [mouse .wheelDown (hrc.x + 2) (hrc.y + 2) .none]
  check "hover: wheel scrolls the rows (no `…` once scrolled)"
      (hv1.hover?.map (·.scroll) == some 1 &&
    (hv1.hover?.map (·.visible)).map (·[0]!) == some hs.all[1]! &&
    !(render hv1 80 24 |>.rowText (hrc.y + 7)).contains "…" &&
    (evs hb (List.replicate 50 (mouse .wheelDown (hrc.x + 2) (hrc.y + 2) .none))).1.hover?.map
    (·.scroll) == some hs.maxScroll) s!"{repr (hv1.hover?.map (·.scroll))}"
  let (hl, _) := evs hb (click (hrc.x + 2) (hrc.y + hrc.h - 1))
  check "hover: click on Go to Definition asks for it at the anchor"
      (hl.hover?.isNone &&
        (match hl.navReq? with | some r =>
                                 r.kind == .definition && r.pos == ⟨0, 0⟩ | none => false)) ""
  let hsD := { hs with defOf? :=
                         some { path := "/w/h.lean", selection := (⟨1, 0⟩, ⟨1, 3⟩) }, gotoAnchor :=
                         false }
  let (hd, _) := evs { hb with hover? := some hsD } (click (hrc.x + 2) (hrc.y + hrc.h - 1))
  check "hover: a known location jumps there" (hd.buf.cur == ⟨1, 0⟩ && hd.hover?.isNone)
      s!"{repr hd.buf.cur}"
  check "hover: a press inside (not the link) keeps the box; motion inside keeps a mouse hover"
      ((evs hb (click (hrc.x + 2) (hrc.y + 1))).1.hover?.isSome &&
    (evs { hb with hover? := some { hs with byMouse := true } }
      [mouse .drag (hrc.x + 2) (hrc.y + 1) .none]).1.hover?.isSome) ""
  check "hover: pointer hand over the link, default on the text rows"
      (IdeilGui.shapeAt hb (hrc.x + 2) (hrc.y + hrc.h - 1) == .pointingHand &&
    IdeilGui.shapeAt hb (hrc.x + 2) (hrc.y + 1) == .default) ""
  -- 11. the find bar buttons
  let fb : State :=
      { docs := #[{ buf := Buffer.ofString "ab x\nAB y\nzz ab", doc := { path := "/w/f.lean" } }],
        cols := 80, rows := 24 }
  let f1 := typed (keys fb [.ctrl 'f']).1 "ab"
  let lf := layout f1
  let fs := f1.find?.get!
  let cellOfB := findCell fs lf.find
  check "find: six buttons on the find row ([ab] [.*]), drawn"
      ((buttonHits fs lf.find).size == 6 &&
    ((render f1 80 24).rowText lf.find.y).endsWith "[↑] [↓] [Aa] [ab] [.*] [×] " && fs.hits.size ==
    3 && fs.current == some 0) s!"{(render f1 80 24).rowText lf.find.y}"
  let (fn, _) := evs f1 (click (cellOfB .next).1 (cellOfB .next).2)
  let (fp, _) := evs fn (click (cellOfB .prev).1 (cellOfB .prev).2)
  check "find: [↓] next, [↑] previous"
      (fn.find?.bind (·.current) == some 1 && fn.buf.cur == ⟨1, 0⟩ && fp.find?.bind (·.current) ==
        some 0) ""
  let (fc, _) := evs f1 (click (cellOfB .matchCase).1 (cellOfB .matchCase).2)
  let (fc2, _) := evs fc (click (cellOfB .matchCase).1 (cellOfB .matchCase).2)
  let (fc3, _) := evs fc2 (click (cellOfB .matchCase).1 (cellOfB .matchCase).2)
  check "find: [Aa] smart → on (2 hits) → off (3) → smart"
      (fc.find?.bind (·.matchCase) == some true && fc.find?.map (·.hits.size) == some 2 &&
    fc2.find?.bind (·.matchCase) == some false && fc2.find?.map (·.hits.size) == some 3 &&
    fc3.find?.bind (·.matchCase) == none && fc.message == "Match case: on") s!"{fc.message}"
  check "find: [Aa] highlighted while on"
      ((render fc 80 24).get lf.find.y (cellOfB .matchCase).1 |>.style.reverse) ""
  check "find: Alt-C toggles too; the palette command"
      ((evs f1 [.key (.char 'c') { alt := true }]).1.find?.bind (·.matchCase) == some true &&
    (cmd f1 .findToggleCase).1.find?.bind (·.matchCase) == some true &&
    Command.findToggleCase.title == "Find: Toggle Match Case") ""
  check "find: [×] closes the bar"
      ((evs f1 (click (cellOfB .close).1 (cellOfB .close).2)).1.find?.isNone) ""
  check "find: pointer hand over a button, I-beam on the field"
      (IdeilGui.shapeAt f1 (cellOfB .next).1 (cellOfB .next).2 == .pointingHand &&
    IdeilGui.shapeAt f1 (lf.find.x + 12) lf.find.y == .ibeam) ""
  let f2 := typed (keys f1 [.ctrl 'f']).1 "Z"
  let lf2 := layout f2
  let fs2 := f2.find?.get!
  let cellOfB2 := findCell fs2 lf2.find
  check "find: replace row has [Replace] [All]" ((buttonHits fs2 lf2.find).size == 8 &&
    ((render f2 80 24).rowText (lf2.find.y + 1)).endsWith "[Replace] [All] ")
    s!"{(render f2 80 24).rowText (lf2.find.y + 1)}"
  let (fr1, _) := evs f2 (click (cellOfB2 .replaceOne).1 (cellOfB2 .replaceOne).2)
  let (fra, _) := evs f2 (click (cellOfB2 .replaceAll).1 (cellOfB2 .replaceAll).2)
  check "find: [Replace] one, [All] every match"
      (fr1.buf.lines == #["Z x", "AB y", "zz ab"] && fra.buf.lines == #["Z x", "Z y", "zz Z"])
      s!"{fr1.buf.lines} {fra.buf.lines}"
  -- a narrow bar drops the buttons and keeps the old hints
  let fnar : FindState := { query := "ab" }
  let (scrN, _) := CellFind.cells (Screen.blank 30 1) (VM.Find.ofFind fnar) ⟨0, 0, 30, 1⟩ Theme.dark
  check "find: no buttons on a 30-column bar"
      ((buttonHits fnar ⟨0, 0, 30, 1⟩).isEmpty && !(scrN.rowText 0).contains "[↓]") ""
  -- 12. drag-select auto-scroll on the tick
  let big : State :=
      State.ofDoc { buf :=
                      Buffer.ofString
                      ("\n".intercalate ((List.range 100).map fun i => s!"line {i}")), doc :=
                      { path := "/w/big.lean" } } 80 24
  let lb := layout big
  let (d1, _) := evs big [mouse .press (lb.text.x + 2) (lb.text.y + 2)]
  let (d2, _) := evs d1 [mouse .drag (lb.text.x + 2) (lb.text.y + lb.text.h + 1)]
  check "drag: the drag past the bottom edge is remembered"
      (d2.drag == some .select && d2.dragAt? == some (lb.text.x + 2, lb.text.y + lb.text.h + 1))
      s!"{repr d2.dragAt?}"
  let (d3, _) := evs d2 [.tick 100, .tick 200, .tick 300]
  check "drag: three ticks scroll three more lines and extend the selection"
      (d3.scrollLine == d2.scrollLine + 3 && d3.anchor == some ⟨2, 2⟩ &&
    d3.buf.cur.line == d3.scrollLine + lb.text.h - 1)
    s!"{d2.scrollLine} {d3.scrollLine} {repr d3.buf.cur}"
  let (d4, _) := evs d3 [mouse .release (lb.text.x + 2) (lb.text.y + lb.text.h + 1), .tick 400]
  check "drag: release stops it"
      (d4.drag.isNone && d4.dragAt?.isNone && d4.scrollLine == d3.scrollLine) ""
  let up0 := { big.setScroll 50 0 with }.setBuf (big.buf.setCursor ⟨52, 0⟩)
  let (u1, _) :=
      evs up0 [mouse .press (lb.text.x + 2) (lb.text.y + 2),
        mouse .drag (lb.text.x + 2) (lb.text.y - min lb.text.y 1), .tick 100]
  check "drag: past the top edge scrolls up"
      (u1.scrollLine == 49 || (lb.text.y == 0 && u1.scrollLine == 50))
      s!"{u1.scrollLine} {lb.text.y}"
  -- 13. the horizontal wheel: decoders, the reducer, Shift-wheel, the script step
  let wide : State :=
      State.ofDoc { buf :=
                      Buffer.ofString (String.ofList (List.replicate 200 'w') ++ "\nshort"), doc :=
                      { path := "/w/wide.lean" } } 80 24
  let lw := layout wide
  let (hw1s, _) := evs wide [mouse .wheelRight (lw.text.x + 5) lw.text.y .none]
  let (hw2s, _) :=
      evs hw1s [mouse .wheelRight (lw.text.x + 5) lw.text.y .none,
        mouse .wheelLeft (lw.text.x + 5) lw.text.y .none]
  check "hwheel: right scrolls 4 columns, left back"
      (hw1s.scrollCol == 4 && hw2s.scrollCol == 4 &&
        (evs hw2s [mouse .wheelLeft (lw.text.x + 5) lw.text.y .none]).1.scrollCol == 0)
        s!"{hw1s.scrollCol}"
  check "hwheel: clamped to the widest line's end in view (`maxScrollCol`); nothing outside \
      the text"
      (wide.maxScrollCol > 100 && (evs wide (List.replicate 100
            (mouse .wheelRight (lw.text.x + 5) lw.text.y .none))).1.scrollCol ==
              wide.maxScrollCol &&
    (evs wide [mouse .wheelRight 2 23 .none]).1.scrollCol == 0) ""
  check "hwheel: Shift-wheel over the text scrolls sideways"
      ((evs wide [mouse .wheelDown (lw.text.x + 5) lw.text.y .none
            { shift := true }]).1.scrollCol == 4 &&
    (evs wide [mouse .wheelDown (lw.text.x + 5) lw.text.y .none]).1.scrollCol == 0) ""
  check "hwheel: SGR 66 / 67 decode; Shift keeps the vertical kind with the modifier"
      ((Ideil.Term.Input.sgrMouse "<66;5;5" 'M').map (·.kind) == some MouseKind.wheelLeft &&
    (Ideil.Term.Input.sgrMouse "<67;5;5" 'M').map (·.kind) == some MouseKind.wheelRight &&
    (Ideil.Term.Input.sgrMouse "<69;5;5" 'M').map (fun m => (m.kind, m.mods.shift)) ==
    some (MouseKind.wheelDown, true)) ""
  check "hwheel: GUI words 6 / 7 decode"
      ((IdeilGui.Mouse.decode 10 20 #[(6 : UInt32) + 24, 55, 45, (7 : UInt32) + 24, 55, 45]).map
        (·.kind) == #[MouseKind.wheelLeft, .wheelRight]) ""
  check "hwheel: script `mouse hwheel`"
      ((Script.parse "mouse hwheel 3 4 -2\nmouse hwheel 3 4").toOption.map (·.size) == some 2 &&
    (match (Script.parse "mouse hwheel 3 4 -2").toOption with
      | some #[.input es] => es == #[mouse .wheelLeft 3 4 .none, mouse .wheelLeft 3 4 .none]
      | _ => false)) ""
  -- 14. the stub backend: the pointer shape over a dialog button through the real loop, `deco box`
  let pr ← Stub.new 140 40
  let pb := Stub.backend pr
  let sc : ScriptCells := {}
  pr.pointerRef.set (some sc.quitCancel)
  let some sh ← step pb {} { st := gq } | check "stub step" false ""; return
  let log ← Stub.take pr
  check "stub: cursor-shape pointing-hand over [Cancel], deco box for the dialog"
      (log.contains "cursor-shape pointing-hand" &&
    log.any (·.startsWith s!"deco box {rg.x} {rg.y} {rg.w} {rg.h}"))
    s!"{log.filter fun l => l.startsWith "deco box" || l.startsWith "cursor"}"
  pr.pointerRef.set (some (rg.x + 2, rg.y + 1))
  let some _ ← step pb {} sh | check "stub step 2" false ""; return
  check "stub: cursor-shape default on the body"
      ((← Stub.take pr).contains "cursor-shape default") ""
  -- 15. the mouse-only script and its pinned cells (140×40, chrome on, tests/fixtures/ok.lean)
  let okText ← IO.FS.readFile "tests/fixtures/ok.lean"
  let s0 := gui okText
  -- line 8 (`#eval double 21`): commenting it keeps the theorem intact
  let (s0c, _) := evs s0 (click 40 9)
  let (sd, _) := cmd s0c .toggleComment
  let (sq, _) := cmd sd .quit
  check "script: quit [Cancel] cell" (buttonCell sq 2 == sc.quitCancel && sd.doc.dirty)
      s!"{buttonCell sq 2}"
  let (scl, _) := cmd sd .closeTab
  check "script: close [Cancel] cell"
      (buttonCell scl 2 == sc.closeCancel && (scl.mode matches .confirmClose 0))
      s!"{buttonCell scl 2}"
  let (sw, _) :=
      evs sd [.mouse
        { kind := .press, button := .left, col := sc.wordP.1, row := sc.wordP.2, clicks := 2 },
        mouse .release sc.wordP.1 sc.wordP.2]
  let (sf, _) := cmd sw .find
  let lsf := layout sf
  let fsf := sf.find?.get!
  let fcell := findCell fsf lsf.find
  check "script: double click selects `p`, Edit ▸ Find takes it; the button cells"
      (fsf.query == "p" && fsf.hits.size ≥ 3 &&
    fcell .next == sc.findNext && fcell .matchCase == sc.findCase && fcell .close == sc.findClose)
    s!"{fsf.query} {fcell .next} {fcell .matchCase} {fcell .close}"
  check "script: the key reference's [×] cell"
      ((VM.CellHit.CellMap.of (cmd s0 .help).1).targetAt? sc.helpClose.1 sc.helpClose.2 ==
        some (.help .close)) ""
  let hpAnchor : Pos := ⟨0, ((okText.splitOn "\n")[0]!.splitOn "(hp")[0]!.length + 1⟩
  let hsP := { Hover.ofAnswer { signature := "hp : p", doc :=
                                  "" } hpAnchor true (layout s0).text.w with gotoAnchor := true }
  let hrP := hoverRect { s0 with hover? := some hsP } (layout s0) hsP
  check "script: `hp` under the pointer, the link row cell"
      (cellOf s0 (layout s0) hpAnchor == some sc.hoverAnchor && hrP.h == 2 &&
    hrP.y + hrP.h - 1 == sc.hoverLink.2 && hrP.x ≤ sc.hoverLink.1 && sc.hoverLink.1 < hrP.x + hrP.w)
    s!"{repr hrP} {repr (cellOf s0 (layout s0) hpAnchor)}"
  let script ← IO.FS.readFile "tests/gui/dialogs_mouse.txt"
  let steps := (Script.parse script).toOption.getD #[]
  check "script: the dialogs flow parses into mouse-only steps"
      (steps.size > 10 && LeanTests.Support.Flow.mouseOnly script) ""
  check "script: the menu items and the named targets, each step checked by an expect"
      (["menu IDEiL Quit IDEiL", "menu File Close Tab", "menu Edit Find", "menu Help Key Reference",
          "menu Edit Toggle Line Comment"].all
      (fun m => (script.splitOn m).length > 1) &&
    LeanTests.Support.Flow.presses script ["dialog.button:Cancel", "find.next", "find.case",
      "find.close", "help.close", "hover.link", "text:#eval_double"] &&
    LeanTests.Support.Flow.hasStep script "mouse press @text:p_q_: left 2" &&
    LeanTests.Support.Flow.hasStep script "move @text:hp_:_p" &&
    LeanTests.Support.Flow.expects script ≥ 20)
    s!"{sc.quitCancel} {sc.wordP}"

end DialogsMouse
