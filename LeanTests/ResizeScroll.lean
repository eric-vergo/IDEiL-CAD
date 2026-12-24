/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import IdeilGui.FrameTrace
import LeanTests.PixelChrome
import LeanTests.Support.Check
import LeanTests.Support.Events

/-!
# The editor's scroll on a resize, and on events that do not move the caret

Run from `LeanTests/Gui.lean`'s `main` (`docs/design/scrolling.md`). VS Code keeps
an editor's scroll on a layout and only clamps it to the new maximum, in both directions, so the
caret may leave the view; IDEiL's `State.resize` does the same (`State.clampScroll`). Checked
here, through the reducer's `.resize` event (the path the GUI's main and live frames take):

1. pixel chrome, the caret at column 200 of 262-column lines: 1000 → 990 → 1000 points keeps
   `scrollCol` and the x where document column 0 is drawn; so does a shrink from 1500 to 760
   points in 10-point steps (the side bar card stays), and a grow back;
2. a height shrink with the caret on the last visible row keeps `scrollLine`, and the caret is
   below the view;
3. the clamp: short lines scrolled sideways come back to column 0 once they fit; at the end of
   the widest line a wider window pulls the text right to the new maximum and no further; a
   `scrollLine` past the last line comes back to it;
4. both editor groups: the other group's scroll is kept, and clamped the same way;
5. the infoview's and the panel's scroll are left as they were;
6. the terminal (cells): 100 → 99 → 100 columns keeps `scrollCol`;
7. events that do not move the caret keep the view where the wheel put it: a navigation
   answer that leaves the caret (a hover), build output; an answer that moves the caret (a
   definition in the same file) still scrolls to it;
8. keys and commands that leave the caret, the text, the tab and the group as they were keep the
   view where the wheel put it (`State.revealAfterKey`): Toggle Panel, Toggle Sidebar, Toggle
   Infoview and Problems from the menu, Ctrl-J, Esc, the palette and Esc, Copy without a
   selection, a divider drag in cells; at the document's end Toggle Panel keeps the scroll too; a
   typed character, Down and Enter in the find bar (its only match under the caret) still bring
   the caret back into view;
9. the sweep, from the command table (`Command.all`, so a new command is covered): every menu
   command and every palette command that leaves the caret, the text, the tab and the group as
   they were leaves the scroll as it was, with pixel chrome and in cells.
-/

namespace ResizeScroll

open Ideil.Core Ideil.Term Ideil.UI IdeilGui
open LeanTests.Support (Check)

/-- 400 lines of 262 columns (as the feel baseline's `wide.lean`). -/
def wideText : String :=
  String.intercalate "\n" ((List.range 400).map fun i =>
    s!"-- line {i + 1000} " ++ String.join (List.replicate 25 "abcdefghij")) ++ "\n"

/-- The pixel-chrome state at `w × h` points (1 pixel a point) with `text`, the caret at
(`line`, `col`) and scrolled to it. -/
def wide (w h : Nat) (line col : Nat) (text : String := wideText) : State :=
  let s := PixelChrome.guiDocs w h #["/w/wide.lean"] (dpi := 100)
  let s := s.setBuf ((Buffer.ofString text).setCursor ⟨line, col⟩)
  s.ensureVisible

/-- The window resized to `w × h` points as the GUI's frame does it: the geometry, the grid the
point layout derives for it, then the reducer's `.resize`. -/
def resizePt (s : State) (w h : Nat) : State :=
  match s.pxGeom with
  | none => s
  | some g =>
    let s := { s with pxGeom := some { g with winW := w, winH := h } }
    let (cols, rows) := PxFrame.gridFor s s.pxGeom.get!
    if cols == s.cols && rows == s.rows then s else (update s (.resize cols rows)).1

/-- Where document column 0 is drawn, in hundredths of a point: the text's left edge less the
columns scrolled past. -/
def contentX (s : State) : Int :=
  let l := layout s
  match l.px, s.pxGeom with
  | some p, some g => Int.ofNat (p.colX l.text.x * 100) - Int.ofNat (s.scrollCol * g.cellW)
  | _, _ => 0

/-- The side bar card's width in points (0: hidden). -/
def sideW (s : State) : Nat := ((layout s).px.map (·.sidebar.w)).getD 0

/-- The other editor group's active tab's `scrollCol` (0 without a split). -/
def sc2 (s : State) : Nat := (s.otherCur?.map (·.scrollCol)).getD 0

/-- Checks 1–3: one editor group, pixel chrome. -/
def runOne (check : Check) : IO Unit := do
  -- 1. horizontal: the caret at column 200
  let a := wide 1000 700 0 200
  let a1 := resizePt a 990 700
  let a2 := resizePt a1 1000 700
  check "resize keeps scroll: 1000 → 990 → 1000 pt, the caret at column 200: scrollCol kept"
    (a.scrollCol > 0 && a1.scrollCol == a.scrollCol && a2.scrollCol == a.scrollCol &&
      a1.cols < a.cols)
    s!"{a.scrollCol} {a1.scrollCol} {a2.scrollCol} cols {a.cols} {a1.cols}"
  check "resize keeps scroll: … and document column 0 stays at the same x"
    (contentX a1 == contentX a && contentX a2 == contentX a)
    s!"{contentX a} {contentX a1} {contentX a2}"
  let b := wide 1500 900 0 202
  -- 1490 … 780: the side bar card stays (the editor is above its minimum)
  let steps := (List.range 72).map fun i => 1500 - 10 * (i + 1)
  let path := steps.scanl (fun s w => resizePt s w 900) b
  check "resize keeps scroll: 1500 → 780 pt in 10-point steps: scrollCol and the text's x kept"
    (path.all fun s => s.scrollCol == b.scrollCol && contentX s == contentX b && sideW s > 0)
    s!"{(path.map (·.scrollCol)).eraseDups} {(path.map contentX).eraseDups}"
  let narrow := [770, 700, 640].scanl (fun s w => resizePt s w 900) path.getLast!
  -- no pane is hidden by a resize (VS Code): at 640 points the editor is still above its
  -- minimum, so the side bar keeps its width and the text its x
  check "resize keeps scroll: … and on to 640 pt, the side bar kept: scrollCol and the x kept"
    (narrow.all fun s => s.scrollCol == b.scrollCol && sideW s == sideW b &&
      contentX s == contentX b)
    s!"{narrow.map (·.scrollCol)}"
  let back := steps.reverse.foldl (fun s w => resizePt s w 900) narrow.getLast!
  let back := resizePt back 1500 900
  check "resize keeps scroll: … and back to 1500 pt: the same view"
    (back.scrollCol == b.scrollCol && contentX back == contentX b && back.buf.cur == b.buf.cur)
    s!"{back.scrollCol} vs {b.scrollCol}"
  -- 2. vertical: the caret on the last visible row
  let v := wide 1000 700 0 5
  let v := v.setBuf (v.buf.setCursor ⟨v.editorRows - 1, 5⟩)
  let v1 := resizePt v 1000 500
  check "resize keeps scroll: a height shrink, the caret on the last visible row: scrollLine kept, \
      the caret below the view"
    (v.scrollLine == 0 && v1.scrollLine == 0 && v1.editorRows < v.editorRows &&
      v1.buf.cur.line ≥ v1.scrollLine + v1.editorRows)
    s!"sl {v1.scrollLine} rows {v.editorRows} → {v1.editorRows} caret {v1.buf.cur.line}"
  let v2 := resizePt v1 1000 700
  check "resize keeps scroll: … and taller again: still kept" (v2.scrollLine == 0) ""
  -- 3. the clamp
  let short := String.intercalate "\n" ((List.range 50).map fun i => s!"short line {i}") ++ "\n"
  let c := (wide 1000 700 0 0 short).setScroll 0 8
  let c1 := resizePt c 990 700
  check "resize clamps: short lines scrolled sideways are shown from column 0 (they fit)"
    (c1.scrollCol == 0 && c1.maxScrollCol == 0) s!"{c1.scrollCol}"
  let e := wide 1000 700 0 262  -- the caret at the end of the widest line: scrolled to the right
  let e1 := resizePt e 1100 700
  check "resize clamps: at the end of the widest line a wider window pulls the text right to the \
      new maximum (and no further)"
    (e.scrollCol > 0 && e1.scrollCol < e.scrollCol && e1.scrollCol == e1.maxScrollCol &&
      e.scrollCol ≤ e.maxScrollCol)
    s!"{e.scrollCol} → {e1.scrollCol} (max {e1.maxScrollCol})"
  let e2 := resizePt e 900 700
  check "resize clamps: … and a narrower one keeps it (the maximum only grows)"
    (e2.scrollCol == e.scrollCol) s!"{e2.scrollCol}"
  let mixed := String.intercalate "\n" ((List.range 30).map fun i =>
    String.join (List.replicate (i * 3) "ab中") ++ "\tx") ++ "\n"
  let m := wide 600 700 0 0 mixed
  let mx := m.maxScrollCol
  check "resize clamps: the cheap test agrees with the maximum (wide glyphs, a tab)"
    (mx > 0 && (List.range (mx + 20)).all fun sc => m.scrollColAllowed sc == decide (sc ≤ mx))
    s!"max {mx}"
  let p := (wide 1000 700 0 0).setScrollLine 500
  let p1 := resizePt p 990 700
  check "resize clamps: a scrollLine past the last line comes back to it"
    (p1.scrollLine == p1.buf.lineCount - 1) s!"{p1.scrollLine}"

/-- Checks 4–7: both groups, the other panes, cells, events that leave the caret. -/
def runMore (check : Check) : IO Unit := do
  let short := String.intercalate "\n" ((List.range 50).map fun i => s!"short line {i}") ++ "\n"
  -- 4. both groups
  let g := PixelChrome.guiDocs 1500 900 #["/w/a.lean", "/w/b.lean"] (dpi := 100)
  let g := (g.setBuf ((Buffer.ofString wideText).setCursor ⟨0, 120⟩)).ensureVisible
  let g := (g.splitEditor).1
  let g := (g.setBuf ((Buffer.ofString wideText).setCursor ⟨0, 120⟩)).ensureVisible
  let g := (g.swapped.setBuf ((Buffer.ofString wideText).setCursor ⟨0, 150⟩)).ensureVisible.swapped
  let g1 := resizePt g 1400 900
  let g2 := resizePt g1 1500 900
  check "resize keeps scroll: both editor groups keep scrollCol"
    (g.isSplit && g.scrollCol > 0 && sc2 g > 0 && g1.scrollCol == g.scrollCol &&
      sc2 g1 == sc2 g && g2.scrollCol == g.scrollCol && sc2 g2 == sc2 g)
    s!"{g.scrollCol}/{sc2 g} {g1.scrollCol}/{sc2 g1} {g2.scrollCol}/{sc2 g2}"
  let gs := { g with other? := g.other?.map fun (o : EditorGroup) =>
    { o with docs := o.docs.modify o.active fun d =>
      { d with buf := Buffer.ofString short, scrollCol := 6 } } }
  let gs1 := resizePt gs 1400 900
  check "resize clamps: the other group too" (sc2 gs == 6 && sc2 gs1 == 0) s!"{sc2 gs1}"
  -- 5. the infoview's and the panel's scroll
  let i := wide 1500 900 0 5
  let i := { i with prefs := { i.prefs with infoview := true } }
  let i := i.setInfo { i.cur.info with scroll := 3 }
  let out : BuildData := { lines := (List.range 40).toArray.map toString }
  let bs : BuildPanel := { i.build with visible := true, scroll := some 2, data := out }
  let i := { i with build := bs }
  let i1 := resizePt (resizePt i 1200 800) 1500 900
  check "resize keeps the infoview's and the panel's scroll"
    (i1.cur.info.scroll == 3 && i1.build.scroll == some 2)
    s!"{i1.cur.info.scroll} {i1.build.scroll}"
  -- 6. cells
  let t := { (wide 1000 700 0 0) with pxGeom := none, cols := 100, rows := 30 }
  let t := (t.setBuf (t.buf.setCursor ⟨0, 200⟩)).ensureVisible
  let t1 := (update t (.resize 99 30)).1
  let t2 := (update t1 (.resize 100 30)).1
  check "resize keeps scroll (cells): 100 → 99 → 100 columns"
    (t.scrollCol > 0 && t1.scrollCol == t.scrollCol && t2.scrollCol == t.scrollCol)
    s!"{t.scrollCol} {t1.scrollCol} {t2.scrollCol}"
  -- 7. no caret movement, no reveal
  let w := (wide 1000 700 0 0).setScrollLine 45  -- the wheel took the view away from the caret
  let h := { w with navInbox := #[.hover 1 none] }
  let (h1, _) := h.navTick
  check "a navigation answer that leaves the caret (a hover) keeps the wheel's scroll"
    (h1.scrollLine == 45 && h1.navInbox.isEmpty) s!"{h1.scrollLine}"
  let d := { w with navReq? := some { id := 2, kind := .definition, pos := ⟨0, 0⟩,
                                       path := w.doc.path },
                    navInbox := #[.definitions 2 #[{ path := w.doc.path,
                                                     selection := (⟨300, 0⟩, ⟨300, 4⟩) }]] }
  let (d1, _) := d.navTick
  check "a definition answer in the same file still scrolls to the caret it moved"
    (d1.buf.cur.line == 300 && d1.scrollLine ≤ 300 && 300 < d1.scrollLine + d1.editorRows)
    s!"{d1.scrollLine}"
  let b1 := w.applyEngineUpdate { build := some { lines := #["building"], running := true } }
  check "build output (the panel opening) keeps the editor's scroll"
    (b1.build.visible && b1.scrollLine == 45) s!"{b1.scrollLine}"

/-- 5000 short lines (as `big5k.lean`). -/
def bigText : String :=
  String.intercalate "\n" ((List.range 5000).map fun i => s!"theorem t{i} : {i} = {i} := rfl")

/-- A 5000-line tab at `w × h` points with pixel chrome (`px`) or in cells (100 × 30), the caret
at `line`, the view scrolled to it, then `n` wheel notches down over the text. -/
def wheeled (px : Bool) (line n : Nat) : State := Id.run do
  let s := PixelChrome.guiDocs 1440 900 #["/w/big.lean"] (dpi := 100)
  let s := if px then s else { s with pxGeom := none, cols := 100, rows := 30 }
  let mut s := (s.setBuf ((Buffer.ofString bigText).setCursor ⟨line, 0⟩)).ensureVisible
  let t := (layout s).text
  for _ in [0:n] do
    s := (update s (.mouse { kind := .wheelDown, col := t.x + 5, row := t.y + 5 })).1
  return s

/-- The editor's scroll: (`scrollLine`, `scrollSub`, `scrollCol`). -/
def scrollOf (s : State) : Nat × Nat × Nat := (s.scrollLine, s.scrollSub, s.scrollCol)

/-- The step from `a` to `b` left the caret, the text, the tab and the group as they were, and
asked for no jump. -/
def leftAlone (a b : State) : Bool :=
  b.active == a.active && b.activeGroup == a.activeGroup && b.docs.size == a.docs.size &&
    b.buf.cur == a.buf.cur && Ideil.Core.sameLines b.buf.lines a.buf.lines && !b.centerJump &&
    b.cur.kind == a.cur.kind

/-- Check 8: the named keys and commands keep the wheel's scroll; a typed character and Down
reveal the caret. -/
def runKept (check : Check) : IO Unit := do
  for px in [true, false] do
    let shell := if px then "pixel chrome" else "cells"
    let w := wheeled px 0 40
    check s!"scroll kept ({shell}): forty notches take the view away from the caret"
      (w.scrollLine > 50 && w.buf.cur.line == 0) s!"{scrollOf w}"
    let viaMenu : List (String × Command) := [("Toggle Panel", .togglePanel),
      ("Toggle Sidebar", .toggleSidebar), ("Toggle Infoview", .toggleInfoview),
      ("Problems", .problems), ("Copy without a selection", .copy)]
    for (name, c) in viaMenu do
      let (w1, _) := w.menuCommand c
      check s!"scroll kept ({shell}): {name} from the menu keeps the first shown line"
        (scrollOf w1 == scrollOf w) s!"{scrollOf w} → {scrollOf w1}"
    let viaKeys : List (String × List (Key × Mods)) := [("Ctrl-J", [(.ctrl 'j', {})]),
      ("Ctrl-B", [(.ctrl 'b', {})]), ("Esc", [(.esc, {})]),
      ("the palette, then Esc", [(.fn 1, {}), (.esc, {})])]
    for (name, ks) in viaKeys do
      let w1 := ks.foldl (fun s (k, m) => (update s (.key k m)).1) w
      check s!"scroll kept ({shell}): {name} keeps the first shown line"
        (scrollOf w1 == scrollOf w && w1.overlay.isNone) s!"{scrollOf w} → {scrollOf w1}"
    let (ty, _) := update w (.key (.char 'x') {})
    check s!"scroll kept ({shell}): a typed character still brings the caret into view"
      (ty.scrollLine == 0 && (ty.buf.getLine 0).startsWith "x") s!"{scrollOf ty}"
    let (dn, _) := update w (.key .down {})
    check s!"scroll kept ({shell}): Down still brings the caret into view"
      (dn.buf.cur.line == 1 && dn.scrollLine ≤ 1) s!"{scrollOf dn}"
    -- the find bar's Enter on its only match, the caret on it already: the match is revealed
    let f := LeanTests.Support.typed (update (wheeled px 0 0) (.key (.ctrl 'f') {})).1 "theorem t0 "
    let t := (layout f).text
    let f := (List.range 40).foldl (fun s _ =>
      (update s (.mouse { kind := .wheelDown, col := t.x + 5, row := t.y + 5 })).1) f
    let (f1, _) := update f (.key .enter {})
    check s!"scroll kept ({shell}): Enter in the find bar reveals its match (the caret on it)"
      (f.scrollLine > 50 && f.buf.cur == ⟨0, 0⟩ && f1.buf.cur == ⟨0, 0⟩ && f1.scrollLine == 0)
      s!"{scrollOf f} → {scrollOf f1} {repr f1.buf.cur}"
    -- at the document's end: the panel opening keeps the scroll (it does not follow the caret)
    let e := wheeled px 4999 0
    let e := e.setScrollLine (e.scrollLine - 30)
    let (e1, _) := e.menuCommand .togglePanel
    check s!"scroll kept ({shell}): Toggle Panel with the caret on the last line"
      (scrollOf e1 == scrollOf e) s!"{scrollOf e} → {scrollOf e1}"
  -- the cell path's divider drags (side bar, infoview, panel border) keep it too
  let c := wheeled false 0 10
  let c := { c with prefs := { c.prefs with infoview := true } }
  let l := layout c
  let drags : List (String × Nat × Nat) := [("the side bar's border", l.sidebar.w, l.text.y + 2),
    ("the infoview's border", l.infoview.x, l.text.y + 2)]
  for (name, col, row) in drags do
    let (c1, _) := update c (.mouse { kind := .press, button := .left, col, row })
    let (c2, _) := update c1 (.mouse { kind := .drag, button := .left, col := col - 3, row })
    check s!"scroll kept (cells): a drag of {name} keeps the first shown line"
      (scrollOf c2 == scrollOf c) s!"{scrollOf c} → {scrollOf c2} drag {repr c1.drag}"

/-- Check 9: every command of the command table, from the menu and from the palette. The command
that shows the file as rows and the CAD layout, which does so too, are left out, because they change
which lines there are to scroll. -/
def runSweep (check : Check) : IO Unit := do
  for px in [true, false] do
    let shell := if px then "pixel chrome" else "cells"
    let w := wheeled px 0 40
    let mut menuBad : Array String := #[]
    let mut menuLeft := 0
    for c in Command.all do
      if c == .toggleRows || c == .cadLayout then continue
      let (w1, _) := w.menuCommand c
      if leftAlone w w1 then
        menuLeft := menuLeft + 1
        if scrollOf w1 != scrollOf w then menuBad := menuBad.push s!"{c.key} {scrollOf w1}"
    check s!"scroll kept ({shell}): every menu command that leaves the caret keeps the scroll"
      (menuBad.isEmpty && menuLeft > 50) s!"{menuLeft} left the caret; moved: {menuBad}"
    -- the palette: open it, select the command's row, Enter
    let (p, _) := w.menuCommand .palette
    let mut palBad : Array String := #[]
    let mut palLeft := 0
    if let some (.quickPick q) := p.overlay then
      for (i, _) in q.filtered do
        let some it := q.items[i]? | continue
        let .command c := it.action | continue
        if c == .toggleRows || c == .cadLayout then continue
        let some k := q.filtered.findIdx? (·.1 == i) | continue
        let p1 := { p with overlay := some (.quickPick { q with sel := k }) }
        let (w1, _) := update p1 (.key .enter {})
        if leftAlone w w1 then
          palLeft := palLeft + 1
          if scrollOf w1 != scrollOf w then palBad := palBad.push s!"{c.key} {scrollOf w1}"
    check s!"scroll kept ({shell}): every palette command that leaves the caret keeps the scroll"
      (palBad.isEmpty && palLeft > 50) s!"{palLeft} left the caret; moved: {palBad}"

/-- Runs the checks of this module, reporting each through `check`. -/
def run (check : Check) : IO Unit := do
  runOne check
  runMore check
  runKept check
  runSweep check

end ResizeScroll
