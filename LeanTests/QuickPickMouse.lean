/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import IdeilGui.Stub
import IdeilGui.Loop
import IdeilGui.Render
import IdeilGui.Script
import LeanTests.Support.Check
import LeanTests.Support.Events
import LeanTests.Support.Mouse

/-!
# Quick pick by mouse

The quick pick and the mouse, the command bar's right-press menu and the GUI script `menu` step,
run from `LeanTests/Gui.lean`'s `main`: the geometry against the drawn rows, the reducer
(`State.quickPickMouse` through `update`), the stub backend's pointer, and the cell coordinates
`tests/gui/quickpick_mouse.txt` uses (`docs/design/view-models.md`).
-/

namespace QuickPickMouse

open Ideil.Core Ideil.Term Ideil.UI IdeilGui
open LeanTests.Support (Check evs)
open LeanTests.Support.Mouse (click mouse press release)

private def text : String :=
    "def a := 1\ndef b := 2\ndef c := 3\ndef d := 4\ndef e := 5\ndef f := 6\ndef g := 7"

/-- The terminal at 80×24, chrome and bar off: the pick is centred. -/
private def tui : State :=
  (State.ofDoc { buf := Buffer.ofString text, doc := { path := "/w/a.lean" } } 80 24).ensureVisible

/-- The GUI the script resizes to: 140×40, the sidebar, the command bar and the chrome on. -/
def gui (cols := 140) (rows := 40) : State :=
  let s : State :=
      { State.ofDoc { buf := Buffer.ofString text, doc := { path := "/w/a.lean" } } cols rows with
    isGui := true }
  let s := { s with prefs := { s.prefs with sidebar := true } }.initTheme {}
  ((s.withBar none).withChrome (some "on")).ensureVisible

private def pick? (s : State) : Option QuickPickState :=
  match s.overlay with | some (.quickPick q) => some q | _ => none

private def geo (s : State) : PickGeo := ((s.pickGeo?).map (·.2)).getD default

private def isMenu (s : State) : Bool :=
    match s.overlay with | some (.contextMenu _) => true | _ => false

private def menuTitles (s : State) : Array String :=
  match s.overlay with | some (.contextMenu m) => m.items.map (·.title) | _ => #[]

/-- Rows of the box `g` whose cell at `col` has the `popupSel` look (the selected row's fill:
its background in the GUI, reverse video in the terminal). -/
private def selRows (scr : Screen) (th : Theme) (g : PickGeo) (col : Nat) : List Nat :=
  (List.range scr.cells.size).filter fun r =>
    g.box.y ≤ r && r < g.box.y + g.box.h &&
    (let st := (scr.get r col).style; st.reverse == th.popupSel.reverse && st.bg ==
        (scr.get r col).style.bg &&
      (if th.popupSel.reverse then st.reverse else st.bg == th.popupSel.bg && st.bg != th.popup.bg))

/-- The cells the GUI script `tests/gui/quickpick_mouse.txt` presses (140×40). -/
structure ScriptCells where
  /-- The command bar's centre box. -/
  barCentre : Nat × Nat := (70, 0)
  /-- The quick open list's first row, for the wheel. -/
  quickOpenWheel : Nat × Nat := (70, 1)
  /-- A cell outside the pick box. -/
  outside : Nat × Nat := (36, 8)
  /-- The command bar's menu entry for the palette. -/
  barMenuPalette : Nat × Nat := (72, 1)
  /-- The palette list's first row, for the wheel. -/
  paletteWheel : Nat × Nat := (70, 6)
  /-- The number of wheel steps the palette test sends. -/
  paletteWheelCount : Nat := 20
  /-- The palette's `Color Theme` row. -/
  colorThemeRow : Nat × Nat := (70, 9)
  /-- The palette's Light+ row. -/
  lightRow : Nat × Nat := (70, 5)  -- Light+ is the 5th preset
  /-- The palette's Dark reset row. -/
  darkResetRow : Nat × Nat := (70, 11)

/-- Runs the checks of this module, reporting each through `check`. -/
def run (check : Check) : IO Unit := do
  -- 1. geometry == the drawn rows: centred (terminal 80×24) and anchored (GUI 140×40)
  for (name, s0) in [("80x24 centred", tui), ("140x40 anchored", gui)] do
    let (s1, _) := Command.palette.run s0
    let (s1, _) := evs s1 [.key .down, .key .down]
    let some q := pick? s1 | check s!"geometry {name}: palette open" false ""; return
    let g := geo s1
    let scr := render s1 s1.cols s1.rows
    let anchored := name.startsWith "140"
    check s!"geometry {name}: cursor row == inputRow"
      (scr.cursor.map (·.1) == some g.inputRow && (layout s1).barAnchor?.isSome == anchored)
      s!"{scr.cursor} {repr g}"
    check s!"geometry {name}: selected row fill == firstItem + sel"
      (selRows scr s1.theme g (g.x0 + 1) == [g.firstItem + q.sel] && q.sel == 2 && g.nRows == 12)
      s!"{selRows scr s1.theme g (g.x0 + 1)} {repr g} sel {q.sel}"
    check s!"geometry {name}: first item label on firstItem"
      ((scr.rowText g.firstItem).contains ((q.items[q.filtered[0]!.1]!).label))
          (scr.rowText g.firstItem)
  -- the centred numbers the pty scenario 78 uses: x=5 w=70, y=3, input row 5, items from 6
  let (t1, _) := Command.palette.run tui
  let gt := geo t1
  check "geometry: 80x24 palette box (5, 3, 70, 16), input 5, items 6..17"
    (gt.box == ⟨5, 3, 70, 16⟩ && gt.inputRow == 5 && gt.firstItem == 6 && gt.nRows == 12)
        s!"{repr gt}"
  -- 2. a press on a row accepts it (one row left by the query): Toggle Line Comment
  for (name, s0) in [("tui", tui), ("gui", gui)] do
    let (s1, _) := Command.palette.run s0
    let s1 := "Toggle Line Comment".toList.foldl (fun s c => (update s (.key (.char c))).1) s1
    let g := geo s1
    let n := ((pick? s1).map (·.filtered.size)).getD 0
    let (s2, _) := evs s1 (click (g.x0 + 3) g.firstItem)
    check s!"press: a row runs its command ({name})"
      (n == 1 && s2.overlay.isNone && (s2.buf.getLine 0).startsWith "-- def a")
          s!"{n} {s2.buf.getLine 0}"
  -- 3. the wheel scrolls the full list by its distance (a notch: three cell rows in the
  -- terminal, two 22-point rows with a 6-point remainder in the GUI); the selection stays
  for (name, s0) in [("tui", tui), ("gui", gui)] do
    let rows := if s0.pxGeom.isSome then 2 else 3
    let (s1, _) := Command.palette.run s0
    let g := geo s1
    let (s2, _) := evs s1 [mouse .wheelDown (g.x0 + 3) (g.firstItem + 2) .none]
    let q := (pick? s2).getD default
    check s!"wheel: down scrolls by a notch's rows, the selection stays ({name})"
      (q.scroll == rows && q.sel == ((pick? s1).map (·.sel)).getD 99)
          s!"{q.scroll} {q.sel}"
    let (s3, _) :=
        evs s2 [mouse .wheelUp (g.x0 + 3) (g.firstItem + 2) .none,
          mouse .wheelUp (g.x0 + 3) g.firstItem .none]
    check s!"wheel: up clamps at 0 ({name})" (((pick? s3).map (·.scroll)) == some 0) ""
    -- the scroll is what the view draws: the first item row shows filtered[scroll]
    let scr := render s2 s2.cols s2.rows
    check s!"wheel: the drawn first row follows ({name})"
      ((scr.rowText g.firstItem).contains ((q.items[q.filtered[rows]!.1]!).label))
          (scr.rowText g.firstItem)
  -- 4. a press on the input row leaves the pick open (no text selection starts under it)
  for (name, s0) in [("tui", tui), ("gui", gui)] do
    let (s1, _) := Command.palette.run s0
    let g := geo s1
    let (s2, _) := evs s1 (click (g.x0 + 4) g.inputRow)
    check s!"press: the input row keeps the pick ({name})"
        ((pick? s2).isSome && s2.buf.cur == s1.buf.cur) ""
  -- 5. a press outside closes the pick (Esc's state) and places the text cursor
  for (name, s0) in [("tui", tui), ("gui", gui)] do
    let (s1, _) := Command.palette.run s0
    let g := geo s1
    let t := (layout s1).text
    -- line 1 (`def b`), column 2: a cell in the text left of the box (or below it)
    let row := t.y + 1
    let col := t.x + 2
    let inBox := g.box.contains col row
    let (row, col) := if inBox then (g.box.y + g.box.h + 1, t.x + 2) else (row, col)
    let line := row - t.y
    let (s2, _) := evs s1 (click col row)
    check s!"press outside: closes and places the cursor ({name})"
      (s2.overlay.isNone && s2.buf.cur == ⟨line, 2⟩ && s2.mode == .normal)
          s!"{repr s2.buf.cur} line {line} row {row} col {col}"
  -- 5b. go to line's preview is undone by a press outside (Esc's state), then the press acts
  let (gl, _) := Command.gotoLine.run tui
  let (gl, _) := evs gl [.key (.char '5')]
  let (gl2, _) := evs gl (click 7 22)
  check "press outside: go-to-line preview restored before the press"
    (gl.buf.cur.line == 4 && gl2.overlay.isNone && gl2.buf.cur == tui.buf.cur)
        s!"{repr gl.buf.cur} {repr gl2.buf.cur}"
  -- 6. a right press inside the palette opens its menu (Close); in other picks it is swallowed
  for (name, s0) in [("tui", tui), ("gui", gui)] do
    let (s1, _) := Command.palette.run s0
    let g := geo s1
    let (s2, _) := evs s1 [press (g.x0 + 3) (g.firstItem + 1) .right]
    check s!"right press: palette menu ({name})"
        (isMenu s2 && menuTitles s2 == #["Clear recently used", "Close"]) s!"{menuTitles s2}"
    let mr := match s2.overlay with | some (.contextMenu m) => m.rect | _ => {}
    let (s4, _) := evs s2 (click (mr.x + 1) (mr.y + 1))  -- Close is the second row
    check s!"right press: Close runs, nothing open ({name})"
        (s4.overlay.isNone && s4.buf.cur == s0.buf.cur) s!"{repr mr}"
    let tp := s0.openThemePick
    let gp := geo tp
    let (tp2, _) := evs tp [press (gp.x0 + 3) gp.firstItem .right]
    check s!"right press: swallowed in the Color Theme pick ({name})" ((pick? tp2).isSome) ""
  -- 7. an input prompt (rename): a press on the prompt row does nothing
  for (name, s0) in [("tui", tui), ("gui", gui)] do
    let s1 := s0.openQuickPick (.input "Rename to" fun _ => some .find)
    let s1 := match s1.overlay with
      | some (.quickPick q) => { s1 with overlay := some (.quickPick { q with query := "abc" }) }
      | _ => s1
    let g := geo s1
    let (s2, c2) := evs s1 (click (g.x0 + 5) g.inputRow)
    let (s3, _) := evs s1 (click (g.x0 + 5) g.firstItem)
    check s!"input prompt: press on the prompt row does nothing ({name})"
      ((pick? s2).map (·.query) == some "abc" && c2.isEmpty && (pick? s3).isSome) ""
  -- 8. the Color Theme pick: a press on Light+ applies the light spec
  for (name, s0) in [("tui", tui), ("gui", gui)] do
    let tp := s0.openThemePick
    let g := geo tp
    let q := (pick? tp).getD default
    let k := (q.filtered.findIdx? fun (i, _) => (q.items[i]?.map (·.label)) == some "Light+").getD
        99
    let (s2, _) := evs tp (click (g.x0 + 2) (g.firstItem + k - q.scroll))
    check s!"Color Theme: press on Light+ applies it ({name})"
      (s2.overlay.isNone && s2.themeSpec == ThemeSpec.light) s!"{k} {s2.themeSpec.name}"
  -- 9. the command bar box: a right press opens Command Palette… / Go to File… / Symbol… / Line…
  let bar := ["Command Palette…", "Go to File…", "Go to Symbol…", "Go to Line…"].toArray
  let tbar := (((State.ofDoc { buf := Buffer.ofString text, doc := { path := "/w/a.lean" } } 120
          30).withBar (some "on"))).ensureVisible
  for (name, s0) in [("tui 120x30", tbar), ("gui", gui)] do
    let b := (layout s0).barBox
    let (s1, _) := evs s0 [press (b.x + 5) b.y .right]
    check s!"bar: right press on the centre box opens its menu ({name})" (menuTitles s1 == bar)
        s!"{menuTitles s1} {repr b}"
    let mr := match s1.overlay with | some (.contextMenu m) => m.rect | _ => {}
    let (s2, _) := evs s1 (click (mr.x + 2) mr.y)
    check s!"bar: its Command Palette… row opens the palette ({name})"
      ((pick? s2).map (fun q => q.effMode == .commands && !q.quickOpen) == some true) ""
    -- with the quick open in the bar: a right press on the input row (the bar box) is the bar menu
    let (s3, _) := evs s0 [press (b.x + 5) b.y]
    let (s4, _) := evs s3 [press (b.x + 5) b.y .right]
    check s!"bar: left press opens quick open, right press on it the bar menu ({name})"
      ((pick? s3).map (·.quickOpen) == some true && menuTitles s4 == bar) s!"{menuTitles s4}"
  -- 10. the row's `×` (closeAction): rowAt reports it, a press runs it and keeps the pick open
  let (x1, _) := Command.palette.run tui
  let x1 := match x1.overlay with
    | some (.quickPick q) =>
      let i := q.filtered[0]!.1
      { x1 with overlay :=
                  some (.quickPick
                    { q with items := q.items.modify i fun it =>
                               { it with closeAction := some (.command .toggleComment) } }) }
    | _ => x1
  let gx := geo x1
  let qx := (pick? x1).getD default
  let xr := render x1 80 24
  check "×: rowAt on the × cell is (0, true), on the label (0, false)"
    (qx.rowAt gx gx.closeCol gx.firstItem == some (0, true) &&
        qx.rowAt gx (gx.x0 + 1) gx.firstItem == some (0, false) &&
     qx.rowAt gx gx.closeCol (gx.firstItem + 1) == some (1, false) &&
     qx.rowAt gx gx.x0 gx.inputRow == none &&
     (xr.get gx.firstItem gx.closeCol).ch == '×') s!"{(xr.get gx.firstItem gx.closeCol).ch}"
  let (x2, _) := evs x1 (click gx.closeCol gx.firstItem)
  check "×: a press runs the action and keeps the pick open"
    ((pick? x2).isSome && (x2.buf.getLine 0).startsWith "-- ") (x2.buf.getLine 0)
  -- 11. the GUI script's cells (tests/gui/quickpick_mouse.txt), pinned here
  let sc : ScriptCells := {}
  let g0 := gui
  let l := layout g0
  check "script: the bar's centre box holds (70,0); the outside cell is text"
    (l.barBox.contains sc.barCentre.1 sc.barCentre.2 && l.hit sc.outside.1 sc.outside.2 ==
        some .text) s!"{repr l.barBox} {repr l.text}"
  let (q1, _) := evs g0 [press sc.barCentre.1 sc.barCentre.2]
  let gq := geo q1
  check "script: quick open; the wheel cell is in its box, the outside cell is not"
    ((pick? q1).map (·.quickOpen) == some true &&
        gq.box.contains sc.quickOpenWheel.1 sc.quickOpenWheel.2 &&
     !gq.box.contains sc.outside.1 sc.outside.2) s!"{repr gq}"
  let (q2, _) := evs q1 (click sc.outside.1 sc.outside.2)
  check "script: the outside press closes it and places the cursor"
    (q2.overlay.isNone && q2.buf.cur.line == sc.outside.2 - l.text.y) s!"{repr q2.buf.cur}"
  let (m1, _) :=
      evs q2 [press sc.barCentre.1 sc.barCentre.2 .right, release sc.barCentre.1 sc.barCentre.2]
  let mrow := match m1.overlay with | some (.contextMenu m) =>
                                      m.rowAt sc.barMenuPalette.1 sc.barMenuPalette.2 | _ => none
  check "script: the bar menu's Command Palette… row" (mrow == some 0) s!"{mrow}"
  let (p1, _) := evs m1 (click sc.barMenuPalette.1 sc.barMenuPalette.2)
  let wheel := List.replicate sc.paletteWheelCount
      (mouse .wheelDown sc.paletteWheel.1 sc.paletteWheel.2 .none)
  let (p2, _) := evs p1 wheel
  let gp := geo p2
  let qp := (pick? p2).getD default
  let labelAt (q : QuickPickState) (g : PickGeo) (c : Nat × Nat) : String :=
    match q.rowAt g c.1 c.2 with
    | some (k, _) => ((q.filtered[k]?).bind fun (i, _) => q.items[i]?).map (·.label) |>.getD ""
    | none => ""
  check "script: after the wheel, Preferences: Color Theme… is under its cell"
    (labelAt qp gp sc.colorThemeRow == "Preferences: Color Theme…")
        s!"{labelAt qp gp sc.colorThemeRow} scroll {qp.scroll}"
  let (c1, _) := evs p2 (click sc.colorThemeRow.1 sc.colorThemeRow.2)
  let gc := geo c1
  let qc := (pick? c1).getD default
  check "script: the Color Theme pick, Light+ under its cell"
    (labelAt qc gc sc.lightRow == "Light+") s!"{labelAt qc gc sc.lightRow}"
  let (c2, _) := evs c1 (click sc.lightRow.1 sc.lightRow.2)
  check "quick pick: the flow applies the Light+ theme"
      (c2.themeSpec == ThemeSpec.light) c2.themeSpec.name
  let (d1, _) :=
      evs c2 [press sc.barCentre.1 sc.barCentre.2 .right, release sc.barCentre.1 sc.barCentre.2]
  let (d2, _) := evs d1 (click sc.barMenuPalette.1 sc.barMenuPalette.2)
  let (d3, _) := evs d2 wheel
  let gd := geo d3
  let qd := (pick? d3).getD default
  check "script: Preferences: Dark 2026 Theme (Reset) under its cell"
    (labelAt qd gd sc.darkResetRow == "Preferences: Dark 2026 Theme (Reset)")
        (labelAt qd gd sc.darkResetRow)
  let (d4, _) := evs d3 (click sc.darkResetRow.1 sc.darkResetRow.2)
  check "quick pick: the flow switches back to Dark+"
      (d4.themeSpec == d4.darkPreset && d4.overlay.isNone)
      d4.themeSpec.name
  -- 12. Script.parse: the `menu` step
  match Script.parse "menu View Command Palette…\nmenu Go Go to Line…" with
  | .ok steps =>
    check "script parse: menu View Command Palette… / Go Go to Line…"
      (steps == #[.input #[.app (.command .palette)], .input #[.app (.command .gotoLine)]])
          s!"{repr steps}"
  | .error e => check "script parse: menu step" false e
  check "script parse: an unknown menu item is an error"
    ((Script.parse "menu View No Such Item").toOption.isNone &&
        (Script.parse "menu Nope Save").toOption.isNone &&
     (Script.parse "menu IDEiL Hide IDEiL").toOption.isNone) ""
  -- 13. GUI stub: the pointer over the pick, a press through the real loop
  let pr ← Stub.new 140 40
  let pb := Stub.backend pr
  let (gs, _) := Command.palette.run gui
  let gg := geo gs
  pr.pointerRef.set (some (gg.x0 + 3, gg.firstItem + 2))
  let some sh ← step pb {} { st := gs } | check "stub step" false ""; return
  check "stub: cursor-shape pointing-hand over a pick row"
      ((← Stub.take pr).contains "cursor-shape pointing-hand") ""
  pr.pointerRef.set (some (gg.x0 + 3, gg.inputRow))
  let some sh ← step pb {} sh | check "stub step 2" false ""; return
  check "stub: cursor-shape default on the input row"
      ((← Stub.take pr).contains "cursor-shape default") ""
  let tx := (layout gs).text
  pr.pointerRef.set (some (tx.x + 2, tx.y + gg.box.h + 2))
  let some sh ← step pb {} sh | check "stub step 3" false ""; return
  check "stub: cursor-shape ibeam in the text outside the box"
      ((← Stub.take pr).contains "cursor-shape ibeam") ""
  -- a press on the Toggle Line Comment row: the palette is gone, the frame shows `-- def a`
  let qs := "Toggle Line Comment".toList.foldl (fun s c => (update s (.key (.char c))).1) sh.st
  let gq := geo qs
  pr.events.set #[press (gq.x0 + 3) gq.firstItem, release (gq.x0 + 3) gq.firstItem]
  let some sh ← step pb {} { sh with st := qs, prev := none }
    | check "stub step 4" false ""; return
  let log ← Stub.take pr
  check "stub: a press on a row runs it; the palette is gone, the frame shows its effect"
    (sh.st.overlay.isNone && (log.any fun t => t.startsWith "run " && t.contains "-- def a") &&
     !(log.any fun t => t.contains QuickPick.commandsTitle))
     s!"{(log.filter (·.startsWith "run ")).toList.take 8}"

end QuickPickMouse
