/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import IdeilGui.Stub
import IdeilGui.Loop
import IdeilGui.Menu
import Ideil.UI.EngineBridge
import LeanTests.Support.Check
import LeanTests.Support.Events
import LeanTests.Support.Fixtures
import LeanTests.Support.Mouse
import Ideil.UI.Panel

/-!
# Regression checks: placeholder tab, menus, prompts, breadcrumbs

Regression checks run from `LeanTests/Gui.lean`'s `main`: the Close Tab placeholder stays
writable across a workspace switch, menus taller than the screen scroll, the status bar's panel
menu opens the menu tree when the bar is hidden, the `.input` prompts' accept rows, the Close Tab
dialog's `[Save]` closes the tab once saved, the placeholder's breadcrumbs, the panel's size
message counts the bar, the scratchpad's hint on a non-Lean tab and the split placeholder's
language, Quick Fix… without an engine, the path prompt's start. The scratch memory cap is
`scratchRssCapTests` in `LeanTests/Engine.lean`.
-/

namespace PlaceholderMenuRegressions

open Ideil.Core Ideil.Term Ideil.UI IdeilGui
open LeanTests.Support (guiDocs Check evs)
open LeanTests.Support.Mouse (click mouse)

private def key (k : Key) (m : Mods := {}) : Event := .key k m
private def tdoc (p : String) (text : String := "def a : Nat := 1\n") : EditorDoc :=
  { doc := { path := p, existed := true, displayName := p }, buf := Buffer.ofString text }
private def has (s needle : String) : Bool := (s.splitOn needle).length > 1

/-- The GUI state (sidebar, command bar and chrome on). -/
def gui (docs : Array EditorDoc) (root : System.FilePath := "") (cols := 140) (rows := 40)
  (cwd : System.FilePath := "/") : State :=
  guiDocs docs cols rows (if root.toString.isEmpty then { cwd } else FileTree.ofRoot root cwd)

/-- The terminal at its defaults (the bar at 100+ columns, no chrome). -/
def tui (docs : Array EditorDoc) (root : System.FilePath := "") (cols := 120) (rows := 40)
  (cwd : System.FilePath := "/") : State :=
  let s : State := { docs, cols, rows }
  let s := { s with tree := if root.toString.isEmpty then { cwd } else FileTree.ofRoot root cwd }
  ((s.withBar none).withChrome none).ensureVisible

private def menu? (s : State) : Option ContextMenu :=
  match s.overlay with | some (.contextMenu m) => some m | _ => none
private def menuTitles (s : State) : List String :=
  ((menu? s).map fun m => m.items.toList.map (·.title)).getD []
private def menuRect (s : State) : Rect := ((menu? s).map (·.rect)).getD {}
private def menuSel (s : State) : Nat := ((menu? s).map (·.sel)).getD 999
private def menuScroll (s : State) : Nat := ((menu? s).map (·.scroll)).getD 999
/-- The cell of menu row `title` (its first text column) when it is in the window. -/
private def menuCell (s : State) (title : String) : Nat × Nat :=
  match menu? s with
  | some m =>
    match m.items.findIdx? (·.title == title) with
    | some i => (m.rect.x + 2, m.bodyY + i - m.scroll)
    | none => (0, 0)
  | none => (0, 0)
private def pick? (s : State) : Option QuickPickState :=
  match s.overlay with | some (.quickPick q) => some q | _ => none
private def dialog? (s : State) : Option Dialog := s.dialog?
private def buttonCell (s : State) (i : Nat) : Nat × Nat :=
  match s.dialog? with
  | some d => let rc := d.rect s.cols s.rows; match (d.buttonCells rc)[i]? with
    | some (_, x, _) => (x + 1, Dialog.buttonRow rc) | none => (0, 0)
  | none => (0, 0)

private def part1 (check : Check) : IO Unit := do
  -- the Close Tab placeholder across a workspace switch
  let ph : EditorDoc := {}  -- what `closeTabNow` leaves (`untitled.lean`, never on disk)
  check
    "isUntitled: the placeholder, New File's tab; not a loaded file nor a saved-as one"
    (ph.isUntitled && ({ ph with untitled := true, doc := { path := "untitled-1.lean" } } :
      EditorDoc).isUntitled &&
     !(tdoc "/w/untitled.lean").isUntitled && !(tdoc "/w/a.lean").isUntitled &&
     !({ ph with doc := { path := "/w/untitled.lean", existed := false } } : EditorDoc).isUntitled)
       ""
  let u1 := ph.underRoot "/w" "/Users/x/IDEiL/untitled.lean"
  check "underRoot leaves the placeholder writable"
    (!u1.readOnly && !u1.roByWorkspace) ""
  let s0 := tui #[tdoc "/w/Main.lean"] "/w" (cwd := "/Users/x/IDEiL")
  let (s1, _) := Command.closeTab.run s0
  check "Close Tab on the only tab leaves the placeholder"
    (s1.docs.size == 1 && s1.cur.isUntitled && s1.doc.path.toString == "untitled.lean") ""
  let (s2, _) := s1.setWorkspace "/w"
  check "Open Folder keeps it writable (no `[read-only]`, no `outside it` count)"
    (!s2.readOnly && !s2.cur.roByWorkspace && s2.message == "Workspace: w") s2.message
  let (s3, _) := update s2 (.key (.char 'y') {})
  check "typing lands in the placeholder" (s3.buf.getLine 0 == "y" && s3.doc.dirty)
    (s3.buf.getLine 0)
  -- the other tabs follow the rule as before
  let (s4, _) := (tui #[tdoc "/w/Main.lean", tdoc "/other/B.lean"] "/w").setWorkspace "/w"
  check "a clean tab outside the root is still read-only"
    ((s4.docs[1]!).readOnly && has s4.message "1 tab outside it is read-only") s4.message

  -- the placeholder's breadcrumbs in the GUI
  let g0 := gui #[tdoc "/tmp/x/ok.lean" "a\n"] "" (cwd := "/Users/x/IDEiL")
  let (g1, _) := update g0 (.key (.char 'z') {})
  let (g2, _) := Command.closeTab.run g1
  let (g3, _) := evs g2 (click (buttonCell g2 1).1 (buttonCell g2 1).2)  -- [Discard]
  check "Close Tab → [Discard] leaves the placeholder"
    (g3.cur.isUntitled && g3.overlay.isNone) ""
  let crumbs := Chrome.breadcrumbParts g3
  check "the placeholder's breadcrumb is its bare name, not the cwd's segments"
    (crumbs.map (·.1) == #["untitled.lean"]) s!"{crumbs.map (·.1)}"
  let scr := render g3 g3.cols g3.rows
  check "no `Users › x` on screen"
    (!(List.range g3.rows).any fun r => has (scr.rowText r) "Users ›") ""

  -- where the path prompt starts
  check "pickStartDir: the root first"
    ((tui #[tdoc "/w/Main.lean"] "/w" (cwd := "/Users/x/IDEiL")).pickStartDir == "/w") ""
  check "pickStartDir: no root → the active file's folder"
    ((tui #[tdoc "/tmp/p/Main.lean"] "" (cwd := "/Users/x/IDEiL")).pickStartDir == "/tmp/p") ""
  check
    "pickStartDir: no root, the placeholder → the start directory (not resolved against \
    it)"
    ((tui #[{}] "" (cwd := "/Users/x/IDEiL")).pickStartDir == "/Users/x/IDEiL") ""
  let (pp, _) := (tui #[tdoc "/w/Main.lean"] "/w" (cwd := "/Users/x/IDEiL")).pathPicked .folder
    .unsupported
  check "the terminal's Open Folder… prompt starts at the root"
    (((pick? pp).map (·.query)) == some "/w/") s!"{(pick? pp).map (·.query)}"
  let (pp2, _) := (tui #[{}] "/w" (cwd := "/Users/x/IDEiL")).pathPicked .folder .unsupported
  check "…also with the placeholder active" (((pick? pp2).map (·.query)) == some "/w/")
    ""

private def part2 (check : Check) : IO Unit := do
  -- the View menu on a 24-row terminal scrolls
  let t := tui #[tdoc "/w/Main.lean"] "/w" (rows := 24)
  let (m1, _) := evs t (click 6 0)
  let (m2, _) := evs m1 (click (menuCell m1 "View").1 (menuCell m1 "View").2)
  let n := (MenuTree.items false "View").size
  let m := (menu? m2).getD default
  check "120×24 View: every item kept, the box is the screen's height, it scrolls"
    (m.items.size == n && n > 24 && m.rect.h == 24 && m.rect.y == 0 && m.overflow && m.bodyRows ==
      22 && m.scroll == 0 && m.sel == 0) s!"{repr m.rect} {m.items.size}"
  let scr2 := render m2 120 24
  check
    "draw: `▲` (dim, nothing above) on row 0, `▼ 8 more` on row 23, the first item on \
    row 1"
    (has (scr2.rowText 0) "▲" && has (scr2.rowText 23) s!"▼ {n - 22} more" && has (scr2.rowText 1)
      "Toggle Sidebar") s!"{scr2.rowText 0}|{scr2.rowText 23}"
  -- Down past the window scrolls; End / Home
  let (m3, _) := evs m2 (List.replicate 23 (key .down))
  check "Down past the last row scrolls by one (sel 23, scroll 2)"
    (menuSel m3 == 23 && menuScroll m3 == 2) s!"{menuSel m3} {menuScroll m3}"
  let (m4, _) := evs m2 [key .endKey]
  check "End: the last item in view (`Redraw Screen`)"
    (menuSel m4 == n - 1 && menuScroll m4 == n - 22 && has ((render m4 120 24).rowText 22)
    "Redraw Screen") s!"{menuScroll m4}"
  let (m5, _) := evs m4 [key .home]
  check "Home: back to the top" (menuSel m5 == 0 && menuScroll m5 == 0) ""
  -- the wheel and the indicator rows
  let (m6, _) := evs m2 [mouse .wheelDown 20 10, mouse .wheelDown 20 10, mouse .wheelDown 20 10]
  check "three wheel notches scroll by three (the selection stays)"
    (menuScroll m6 == 3 && menuSel m6 == 0) s!"{menuScroll m6} {menuSel m6}"
  let (m7, _) := evs m6 (click 20 0)
  check "a press on `▲` scrolls back by one" (menuScroll m7 == 2) s!"{menuScroll m7}"
  let (m8, _) := evs m7 (click 20 23)
  check "a press on `▼` scrolls by one (nothing runs, the menu stays)"
    (menuScroll m8 == 3 && (menu? m8).isSome) ""
  -- the hidden tail is reachable: wheel to the end, click Redraw Screen's row
  -- 3 more theme items
  let (m9, _) := evs m2 (List.replicate (n - 22 + 2) (mouse .wheelDown 20 10))
  let rc := menuCell m9 "Redraw Screen"
  check "after enough notches `Redraw Screen` is on the last body row"
    (menuScroll m9 == n - 22 && rc.2 == 22 && has ((render m9 120 24).rowText 22) "Redraw Screen")
    s!"{rc}"
  let (m10, cs10) := evs m9 (click rc.1 rc.2)
  check "…and a click runs it (the menu closes, a redraw is asked)"
    (m10.overlay.isNone && cs10.contains .redraw) ""
  -- a row's cell maps through the scroll (`rowAt`), the indicator rows are no item
  check "rowAt through the scroll; the indicator rows are none"
    (((menu? m9).getD default).rowAt 20 1 == some (n - 22) && ((menu? m9).getD default).rowAt 20
      0 == none && ((menu? m9).getD default).rowAt 20 23 == none) ""
  -- the GUI at 140×30: the same rule
  let gS := gui #[tdoc "/w/ok.lean"] "/w" (rows := 30)
  let (gm1, _) := evs gS (click 6 0)
  let (gm2, _) := evs gm1 (click (menuCell gm1 "View").1 (menuCell gm1 "View").2)
  let gn := (MenuTree.items true "View").size
  check "GUI 140×30 View: every item kept, the box scrolls"
    ((menuTitles gm2).length == gn && gn > 30 && (menuRect gm2).h == 30 &&
    ((menu? gm2).map (·.overflow)) == some true) s!"{repr (menuRect gm2)}"
  -- a menu that fits is unchanged (no indicator rows)
  let (f1, _) := evs t (click 6 0)
  check "a menu that fits has no indicator rows"
    (((menu? f1).map (·.overflow)) == some false && has ((render f1 120 24).rowText 1) "File" &&
    !has ((render f1 120 24).rowText 1) "▲") ""

  -- 80×24, no bar: the status menu's `Menu ▸` opens the menu tree
  let small := tui #[tdoc "/w/Main.lean"] "/w" (cols := 80) (rows := 24)
  check "80 columns: no command bar" ((layout small).commandBar.isEmpty) ""
  let (r1, _) := evs small (click 10 23 .right)
  check "the status menu's first row is `Menu ▸`"
    ((menuTitles r1).head? == some "Menu" && ((menu? r1).bind fun m => m.items[0]?.map (·.keys)) ==
    some "▸") s!"{menuTitles r1}"
  let (r2, _) := evs r1 (click (menuCell r1 "Menu").1 (menuCell r1 "Menu").2)
  check "Menu ▸ opens the menu names (File … Terminal) above the bar"
    (menuTitles r2 == (MenuTree.topItems false).toList.map (·.title) &&
      (menuRect r2).y + (menuRect r2).h ≤ 23)
      s!"{menuTitles r2} {repr (menuRect r2)}"
  let (r3, _) := evs r2 (click (menuCell r2 "File").1 (menuCell r2 "File").2)
  check "File opens its items beside the names (Open Folder… reachable)"
    ((menuTitles r3).contains "Open Folder…" && (menuTitles r3).contains "Quit" &&
    ((menu? r3).bind (·.parent?)).isSome) s!"{menuTitles r3}"
  let (r4, cs4) := evs r3 (click (menuCell r3 "Save All").1 (menuCell r3 "Save All").2)
  check "a row runs its command (Save All)" (r4.overlay.isNone && cs4.contains .saveAll)
    r4.message
  let (r5, _) := evs r2 [key .esc]
  check "Esc closes the tree" (r5.overlay.isNone) ""
  -- with the bar (its `≡`) the menu is unchanged
  let (b1, _) := evs (tui #[tdoc "/w/Main.lean"] "/w") (click 9 39 .right)
  check "120 columns (the bar): no `Menu` row" ((menuTitles b1).head? == some "Problems")
    s!"{menuTitles b1}"
  let (gb1, _) := evs (gui #[tdoc "/w/ok.lean"] "/w") (click 60 39 .right)
  check "GUI with the chrome bar: no `Menu` row"
    ((menuTitles gb1).head? == some "Problems") ""

private def part3 (check : Check) : IO Unit := do
  -- the `.input` prompts' accept rows
  let base := gui #[tdoc "/w/ok.lean" "theorem t : True := trivial\n"] "/w"
  let rowOf (s : State) : Option (String × Nat × Nat) := do
    let (q, g) ← s.pickGeo?
    let lbl ← q.inputRow?
    let k ← q.filtered.findIdx? fun (i, _) => (q.items[i]?.map (·.label)) == some lbl
    pure (lbl, g.box.x + 2, g.firstItem + k)
  let typed (s : State) (t : String) : State := (evs s (t.toList.map fun c => key (.char c))).1
  -- Find in Files: [Search]
  let (fi, _) := Command.findInFiles.run base
  let fi := typed fi "trivial"
  check "Find in Files… shows `[Search]` with the query as its detail"
    ((rowOf fi).map (·.1) == some "[Search]" &&
      ((pick? fi).bind fun q => q.items[0]?.map (·.detail)) == some "trivial")
      s!"{(pick? fi).map (·.inputRow?)}"
  let some (_, fc, fr) := rowOf fi | check "[Search] row cell" false ""
  let (fi2, fcs) := evs fi (click fc fr)
  check "a click on `[Search]` searches (the pick closes, the job starts)"
    (fi2.overlay.isNone && fi2.search.query == "trivial" &&
      fcs.any (fun c => match c with | .io (.searchFiles ..) => true | _ => false))
      s!"{fi2.message}"
  check "the pointer is a hand over the row" (shapeAt fi fc fr == .pointingHand) ""
  -- Replace in Files: [Replace] twice (the find prompt, the replacement prompt)
  let (ri, _) := Command.replaceInFiles.run base
  let ri := typed ri "trivial"
  check "Replace in Files…: `[Replace]`" ((rowOf ri).map (·.1) == some "[Replace]") ""
  let some (_, rc1, rr1) := rowOf ri | check "[Replace] row cell" false ""
  let (ri2, _) := evs ri (click rc1 rr1)
  check "…accepts into the replacement prompt, with `[Replace]` again"
    (((pick? ri2).map (·.title)).any (has · "Replace trivial in files with") && (rowOf ri2).map
      (·.1) == some "[Replace]") s!"{(pick? ri2).map (·.title)}"
  -- Rename: [Rename] (the cursor on `trivial`)
  let rn0 := base.setBuf (base.buf.setCursor ⟨0, 21⟩)
  let (rn, _) := Command.rename.run rn0
  check "Rename Symbol: `[Rename]` with the identifier prefilled"
    ((rowOf rn).map (·.1) == some "[Rename]" && ((pick? rn).map (·.query)) == some "trivial") ""
  let rn := typed rn "triv2"  -- the selected text is replaced
  let some (_, nc, nr) := rowOf rn | check "[Rename] row cell" false ""
  let (rn2, _) := evs rn (click nc nr)
  check "a click on `[Rename]` asks the engine (the rename request)"
    (rn2.overlay.isNone && rn2.navReq?.any fun r => match r.kind
    with | .rename n => n == "triv2" | _ => false) s!"{rn2.message}"
  -- Commit: [Commit]
  let gitS :=
    { base with git := { base.git with enabled := true, root? := some "/w", branch := "main" } }
  let (ci, _) := Command.gitCommit.run gitS
  check "placeholder menu: the Git commit dialog has a Commit button row"
      ((rowOf ci).map (·.1) == some "[Commit]")
    s!"{ci.message}"
  let ci := typed ci "msg"
  let some (_, cc, cr) := rowOf ci | check "[Commit] row cell" false ""
  let (ci2, ccs) := evs ci (click cc cr)
  check "a click on `[Commit]` commits"
    (ci2.overlay.isNone && ccs.any (fun c => match c with | .io (.gitRun ..) => true | _ => false))
    s!"{ci2.message}"
  -- Save As (an untitled tab): [Save]
  let (nf, _) := Command.newFile.run base
  let (sa, _) := Command.save.run nf
  check "Save of an untitled tab: `[Save]`" ((rowOf sa).map (·.1) == some "[Save]") ""
  let sa := typed sa "fresh"
  let some (_, sc, sr) := rowOf sa | check "[Save] row cell" false ""
  let (sa2, scs) := evs sa (click sc sr)
  check "a click on `[Save]` names the file and saves"
    (sa2.overlay.isNone && scs.contains (.saveAs "/w/fresh.lean" .absent)) s!"{repr scs}"
  -- Go to Line…: the `.line` row accepts by click (as before)
  let (gl, _) := Command.gotoLine.run (gui #[tdoc "/w/ok.lean" "a\nb\nc\nd\n"] "/w")
  let gl := typed gl "3"
  match gl.pickGeo? with
  | some (_, g) =>
    let (gl2, _) := evs gl (click (g.box.x + 2) g.firstItem)
    check "Go to Line…: a click on `Go to line 3` jumps"
      (gl2.overlay.isNone && gl2.buf.cur.line == 2) s!"{repr gl2.buf.cur}"
  | none => check "Go to Line… geometry" false ""
  -- the TUI: the row too (the same prompt code)
  let (ti, _) := Command.findInFiles.run (tui #[tdoc "/w/Main.lean"] "/w")
  check "the terminal's prompt has the row too"
    ((rowOf (typed ti "a")).map (·.1) == some "[Search]") ""

private def part4 (check : Check) : IO Unit := do
  -- [Save] on the Close Tab dialog saves then closes
  let two := tui #[tdoc "/w/Main.lean", tdoc "/w/B.lean"] "/w"
  let (d1, _) := update two (.key (.char 'x') {})
  let (d2, _) := Command.closeTab.run d1
  check "the Close Tab dialog" (((dialog? d2).map (·.title)) == some "Close Tab") ""
  let (d3, cs3) := evs d2 (click (buttonCell d2 0).1 (buttonCell d2 0).2)  -- [Save]
  check
    "[Save]: the dialog closes, the save is asked, the tab is marked to close once saved"
    (d3.overlay.isNone && cs3.contains .save && d3.cur.closeAfterSave && d3.docs.size == 2) ""
  -- the shell's save answer (`markSaved`), then `closeAfterSaved`
  let d4 := d3.markSaved { d3.doc with dirty := false }
  let (d5, cs5) := d4.closeAfterSaved
  check "…once saved the tab closes (B.lean left, the engine told)"
    (d5.docs.size == 1 && d5.doc.path == "/w/B.lean" && cs5.contains .docSwitched)
    s!"{d5.docs.map (·.doc.path)}"
  -- a plain Ctrl-S never closes
  let (p1, _) := update two (.key (.char 'x') {})
  let p2 := p1.markSaved { p1.doc with dirty := false }
  check "a plain save keeps the tab" ((p2.closeAfterSaved).1.docs.size == 2 &&
    !p2.cur.closeAfterSave) ""
  -- [Discard] and [Cancel] as before
  let (e1, _) := evs d2 (click (buttonCell d2 1).1 (buttonCell d2 1).2)
  check "[Discard] closes without saving" (e1.docs.size == 1 && e1.overlay.isNone) ""
  let (e2, _) := evs d2 (click (buttonCell d2 2).1 (buttonCell d2 2).2)
  check "[Cancel] keeps the dirty tab"
    (e2.docs.size == 2 && e2.doc.dirty && e2.overlay.isNone && !e2.cur.closeAfterSave) ""
  -- the Save As prompt of an untitled tab, cancelled: the flag goes, a later save keeps the tab
  let (n1, _) := Command.newFile.run two
  let (n2, _) := update n1 (.key (.char 'q') {})
  let (n3, _) := Command.closeTab.run n2
  let (n4, cs4) := evs n3 (click (buttonCell n3 0).1 (buttonCell n3 0).2)
  check "[Save] on an untitled tab asks for the path"
    (n4.cur.closeAfterSave && cs4.contains .save) ""
  let (n5, _) := Command.save.run n4  -- the shell runs `.save`: the Save As prompt
  check "…the Save As prompt" ((pick? n5).isSome && n5.cur.closeAfterSave) ""
  let (n6, _) := evs n5 [key .esc]
  check "Esc in the prompt drops the close request"
    ((pick? n6).isNone && !n6.cur.closeAfterSave && n6.docs.size == 3) ""
  -- the overwrite dialog's [Cancel] / [Revert] drop it too
  let d6 := d3.openDialog (State.overwriteDialog "Main.lean")
  let (d7, _) := d6.dialogRun Command.run .cancel
  let (d8, _) := d6.dialogRun Command.run .revert
  check "the overwrite dialog's Cancel / Revert drop the close request"
    (!d7.cur.closeAfterSave && !d8.cur.closeAfterSave) ""
  let (d9, cs9) := d6.dialogRun Command.run .overwrite
  check "…Overwrite keeps it (the save then closes)"
    (d9.cur.closeAfterSave && cs9.contains .save) ""

  -- the panel's size message at 12 rows
  let g12 := gui #[tdoc "/w/ok.lean"] "/w" (cols := 40) (rows := 12)
  check "40×12 GUI: the bar is shown, the panel cannot"
    (!(layout g12).commandBar.isEmpty &&
    (layout { g12 with build := { g12.build with visible := true } }).panel.h ≤ 1) ""
  let (g12p, _) := Command.problems.run g12
  check "the message counts the bar's row: `needs at least 13 rows (now 12)`"
    (g12p.message == "The panel needs at least 13 rows (now 12)") g12p.message
  let (g12t, _) := Command.toggleTerminal.run g12
  let (g12s, _) := Command.scratchpad.run g12
  check "the terminal and the scratchpad say the same"
    (g12t.message == g12p.message && g12s.message == g12p.message) s!"{g12t.message}|{g12s.message}"
  let t12 := tui #[tdoc "/w/Main.lean"] "/w" (cols := 40) (rows := 12)
  let (t12p, _) := Command.problems.run t12
  check "40×12 terminal (no bar): the panel shows at 12 rows"
    ((layout t12p).panel.h > 1 && t12p.message.isEmpty) t12p.message
  let (t11p, _) := Command.problems.run (tui #[tdoc "/w/Main.lean"] "/w" (cols := 40) (rows := 11))
  check "40×11: `needs at least 12 rows (now 11)`"
    (t11p.message == "The panel needs at least 12 rows (now 11)") t11p.message
  let g13 := gui #[tdoc "/w/ok.lean"] "/w" (cols := 40) (rows := 13)
  let (g13p, _) := Command.problems.run g13
  check "40×13 GUI: the panel shows" ((layout g13p).panel.h > 1 && g13p.message.isEmpty)
    g13p.message

private def part5 (check : Check) : IO Unit := do
  -- the scratchpad on a non-Lean tab; the split placeholder's language
  let toml : EditorDoc := { tdoc "/w/lakefile.toml" "name = \"w\"\n" with lang := .toml }
  let sT := { tui #[toml] "/w" with engineLabel := "engine: -" }
  check
    "a TOML tab (the status `engine: -`): the hint is to switch to a Lean tab, not \
    `engine off`"
    (sT.scratchBlocked? == some RunScratch.needsLeanTabMsg) s!"{sT.scratchBlocked?}"
  let sL := { tui #[tdoc "/w/Main.lean"] "/w" with engineLabel := "engine: off" }
  check "a Lean tab with the engine off: still `engine off`"
    (sL.scratchBlocked? == some RunScratch.engineOffMsg) ""
  let sOk := { tui #[tdoc "/w/Main.lean"] "/w" with engineLabel := "supervised idle" }
  check "a Lean tab with a worker: allowed" (sOk.scratchBlocked? == none) ""
  let (sp, _) := Command.splitEditor.run (tui #[tdoc "/w/Main.lean"] "/w")
  check "the split placeholder is Lean 4 (`untitled-1.lean`)"
    (sp.cur.untitled && sp.cur.lang == .lean && sp.cur.lang.name == "Lean 4" &&
    sp.doc.path.toString == "untitled-1.lean") s!"{sp.cur.lang.name}"
  let spScr := render sp 120 40
  check "…the status bar reads `Lean 4`, not `Plain Text`"
    (has (spScr.rowText 39) "Lean 4" || !has (spScr.rowText 39) "Plain Text") (spScr.rowText 39)

private def part6 (check : Check) : IO Unit := do
  -- the split's other group has a scrollbar too
  let long := String.intercalate "\n" ((List.range 200).map fun i => s!"def x{i} : Nat := {i}") ++
    "\n"
  let sp0 := gui #[tdoc "/w/scroll.lean" long, tdoc "/w/ok.lean" "a\n"] "/w" (cols := 300)
    (rows := 80)
  -- the right group: the placeholder, focused
  let (sp1, _) := Command.splitEditor.run sp0
  let (sp2, _) := Command.focusGroup1.run sp1             -- back to the left group
  check "split: two text rects, the left group focused"
    (sp2.isSplit && sp2.activeGroup == 0 && !(layout sp2).text2.isEmpty) ""
  -- scroll.lean into the other (right) group…
  let (sp3, _) := Command.moveTabToOther.run sp2
  let (sp4, _) := Command.focusGroup1.run sp3             -- …and back to the left group (ok.lean)
  check "the other group holds scroll.lean (200 lines)"
    (sp4.activeGroup == 0 && (sp4.otherCur?.map (·.doc.path)) == some "/w/scroll.lean" &&
    (sp4.otherCur?.map (·.buf.lineCount)) == some 201) s!"{sp4.otherCur?.map (·.doc.path)}"
  let t2? := sp4.scrollTrack? .editor2
  check "a track on the other group's text (its last column, the text rows)"
    (t2? == some ⟨(layout sp4).text2.x + (layout sp4).text2.w - 1, (layout sp4).text2.y, 1,
      (layout sp4).text2.h⟩) s!"{repr t2?} {repr (layout sp4).text2}"
  check "…with a thumb (the file overflows), none for the focused short file"
    ((sp4.scrollThumbs.any (·.1 == .editor2)) && !(sp4.scrollThumbs.any (·.1 == .editor)))
    s!"{repr (sp4.scrollThumbs.map (·.1))}"
  let t2 := t2?.getD {}
  -- the track below the thumb, half way down: the other group jumps there
  let (sp5, _) := evs sp4 (click t2.x (t2.y + t2.h / 2))
  check "a press on the track scrolls the other group in place (the focus stays)"
    (sp5.activeGroup == 0 && ((sp5.otherCur?.map (·.scrollLine)).getD 0) > 0 && sp5.scrollLine == 0)
      s!"{sp5.otherCur?.map (·.scrollLine)}"
  let off5 := ((sp5.scrollThumbs.find? (·.1 == .editor2)).map fun (_, _, off, _) => off).getD 0
  let (sp6, _) := evs sp5 [mouse .press t2.x (t2.y + off5), mouse .drag t2.x (t2.y + off5 + 20),
    mouse .release t2.x (t2.y + off5 + 20)]
  check "a thumb drag scrolls it further"
    (((sp6.otherCur?.map (·.scrollLine)).getD 0) > ((sp5.otherCur?.map (·.scrollLine)).getD 0) &&
    sp6.drag.isNone) s!"{sp6.otherCur?.map (·.scrollLine)}"
  check "the pointer is a hand over the other group's thumb"
    ((sp4.scrollThumbs.find? (·.1 == .editor2)).any fun (_, r, off, _) => shapeAt sp4 r.x
    (r.y + off) == .pointingHand) ""
  let (sp7, _) := Command.joinEditors.run sp4
  check "no split: no second track" ((sp7.scrollTrack? .editor2).isNone) ""

  -- Quick Fix… without an engine answers at once
  let qOff := { tui #[tdoc "/w/Main.lean"] "/w" with engineLabel := "engine: off" }
  let (q1, _) := Command.quickFix.run qOff
  check "engine off: `No code actions (engine off)`, no request"
    (q1.message == CodeActions.engineOffMessage && q1.navReq?.isNone) q1.message
  let toml : EditorDoc := { tdoc "/w/lakefile.toml" "name = \"w\"\n" with lang := .toml }
  let (q2, _) := Command.quickFix.run { tui #[toml] "/w" with engineLabel := "engine: -" }
  check "a tab without an engine: `No code actions (no engine for this tab)`"
    (q2.message == CodeActions.noEngineTabMessage && q2.navReq?.isNone) q2.message
  let (q3, _) := Command.quickFix.run
    { tui #[tdoc "/w/Main.lean"] "/w" with engineLabel := "embedded idle" }
  check "with an engine the request goes out as before"
    (q3.message == CodeActions.lookingMessage && q3.navReq?.isSome) q3.message

/-- The cells of `tests/gui/input_picks_mouse.txt` (140×40, chrome on, ok.lean), replayed through
`update`. -/
def part7 (check : Check) : IO Unit := do
  let script ← IO.FS.readFile "tests/gui/input_picks_mouse.txt"
  let hasL (l : String) : Bool := (script.splitOn "\n").any (·.trimAscii.toString == l)
  let okText ← IO.FS.readFile "tests/fixtures/ok.lean"
  let g := gui #[tdoc "/w/ok.lean" okText] "/w"
  let rowOf (s : State) : Option (Nat × Nat) := do
    let (q, g) ← s.pickGeo?
    let lbl ← q.inputRow?
    let k ← q.filtered.findIdx? fun (i, _) => (q.items[i]?.map (·.label)) == some lbl
    pure (g.box.x + 2, g.firstItem + k)
  -- the script first presses `t` (Rename Symbol refuses `theorem`)
  let (r1, _) := Command.rename.run (g.setBuf (g.buf.setCursor ⟨0, 8⟩))
  check "script: Rename Symbol opens the prompt with `[Rename]`"
    (((pick? r1).bind (·.inputRow?)) == some "[Rename]" && ((pick? r1).map (·.query)) == some "t")
    s!"{(pick? r1).map (·.query)}"
  let some (rc, rr) := rowOf r1 | check "script: the [Rename] cell" false ""
  check "script: the [Rename] row is pressed by name"
    (hasL "mouse press @pick.item:[Rename]") "expected `mouse press @pick.item:[Rename]`"
  let (r2, _) := evs r1 (click rc rr)
  check "script: the press accepts (the prompt closes, the rename is asked)"
    (r2.overlay.isNone && r2.navReq?.isSome) r2.message
  let (f1, _) := Command.findInFiles.run g
  let some (fc, fr) := rowOf f1 | check "script: the [Search] cell" false ""
  check "script: the [Search] row is pressed by name"
    (hasL "mouse press @pick.item:[Search]") "expected `mouse press @pick.item:[Search]`"
  let (f2, _) := evs f1 (click fc fr)
  check "script: an empty query's `[Search]` says so and closes"
    (f2.overlay.isNone && f2.message == "Nothing to search for") f2.message

/-- The regression checks of the module. -/
def run (check : Check) : IO Unit := do
  part1 check
  part2 check
  part3 check
  part4 check
  part5 check
  part6 check
  part7 check

end PlaceholderMenuRegressions
