/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import IdeilGui.Loop
import LeanTests.PixelChrome
import LeanTests.Support.Check
import LeanTests.Support.Events
import Ideil.UI.Panel

/-!
# The find bar's and the key reference's view models

The view models (`Ideil/UI/VM/Find.lean`, `VM/Help.lean`), their cell painters' hit rectangles
(`CellFind`, `CellHelp`), the cell hit map (`VM/CellHit.lean`) and the pixel painters' targets
(`PxFind.hits`, `PxHelp.hits`) for fixed states: content, state flags, the target list and its
names. Run from `LeanTests/Gui.lean`'s `main` (`lake exe ideil-gui-test --all`); the equivalence of
the
whole hit path and frame is `PixelHitPath`'s.
-/

namespace FindHelpViewModels

open Ideil.Core Ideil.Term Ideil.UI IdeilGui
open LeanTests.Support (Check cmd evs keys typed)

/-- A terminal state (80×24) on a three-line buffer. -/
def tui : State :=
  { docs := #[{ buf := Buffer.ofString "ab x\nAB y\nzz ab", doc := { path := "/w/f.lean" } }],
    cols := 80, rows := 24 }

/-- Every find target, in the widget's order. -/
def targets : Array VM.Find.Target :=
  #[.box, .input, .toggle, .replaceInput, .button .prev, .button .next, .button .close,
    .button .matchCase, .button .wholeWord, .button .regex, .button .replaceOne,
    .button .replaceAll]

/-- The find bar's view model: content, flags, buttons. -/
def findVM (check : Check) : IO Unit := do
  check "find VM: none while the bar is closed" (VM.Find.compute tui).isNone ""
  let f1 := typed (keys tui [.ctrl 'f']).1 "ab"
  match VM.Find.compute f1 with
  | none => check "find VM: open on `ab`" false ""
  | some vm =>
    check "find VM: the find field active with its cursor, the count, no replace row"
      (vm.find == { text := "ab", cursor := 2, active := true, selectAll := false } &&
       !vm.replace.active && vm.count == "1/3" && !vm.empty && !vm.countIsError &&
       !vm.showReplace && vm.focused && vm.replaceKey == "Ctrl-F")
      s!"{repr vm.find} {vm.count}"
    check
      "find VM: the find row's buttons in the terminal's order, labels, the options flagged"
      ((vm.buttons.map (·.button)) == #[.prev, .next, .matchCase, .wholeWord, .regex, .close] &&
       (vm.buttons.map (·.label)) == #["[↑]", "[↓]", "[Aa]", "[ab]", "[.*]", "[×]"] &&
       (vm.buttons.filter (·.option)).map (·.button) == #[.matchCase, .wholeWord, .regex] &&
       vm.buttons.all (!·.on) && vm.buttons.all (·.icon != 0))
      s!"{repr (vm.buttons.map (·.button))}"
  let f2 := (cmd f1 .findToggleCase).1
  check "find VM: match case on lights `[Aa]` only"
    (((VM.Find.compute f2).map fun vm => (vm.buttons.filter (·.on)).map (·.button)) ==
      some #[.matchCase]) ""
  let f3 := typed (keys f1 [.ctrl 'f']).1 "Z"
  check "find VM: the replace row: its field active, `[Replace] [All]` after the find row"
    ((VM.Find.compute f3).any fun vm =>
      vm.showReplace && vm.replace.active && vm.replace.text == "Z" && !vm.find.active &&
      vm.find.cursor == 0 && (vm.row true).map (·.button) == #[.replaceOne, .replaceAll]) ""
  let f4 := typed (keys tui [.ctrl 'f']).1 "qq"
  let e := VM.Find.ofFind {}
  check "find VM: no match is an error count; an empty query has none"
    ((VM.Find.compute f4).any (fun vm => vm.count == "No results" && vm.countIsError) &&
     e.count == "" && e.empty && !e.countIsError) ""
  check "find VM: target names (today's `@name`s)"
    (targets.map VM.Named.name ==
     #["find", "find.input", "find.toggle", "find.replaceInput", "find.prev", "find.next",
       "find.close", "find.case", "find.word", "find.regex", "find.replace", "find.replaceAll"]) ""

/-- The find bar's cell hits and the cell map. -/
def findCells (check : Check) : IO Unit := do
  let f1 := typed (keys tui [.ctrl 'f']).1 "ab"
  let l := layout f1
  let vm := (VM.Find.compute f1).get!
  let hs := CellFind.cellHits vm l.find
  check "find cells: the box, the find row, the buttons right-aligned one cell from the edge"
    (hs.map (fun (t, _) => VM.Named.name t) ==
       #["find", "find.input", "find.prev", "find.next", "find.case", "find.word", "find.regex",
         "find.close"] &&
     (hs.get? (.button .close)).any (fun r =>
       r.x + r.w + 1 == l.find.x + l.find.w && r.y == l.find.y) &&
     (hs.get? (.button .prev)).any (·.w == 3)) s!"{repr hs}"
  let (scr, cur, hs2) := CellFind.cells (Screen.blank 80 24) vm l.find Theme.dark
  check "find cells: the painter returns the same hits and the cursor after the query"
    (hs2 == hs && cur == some (l.find.y, l.find.x + CellFind.labelW + 2) &&
     (scr.rowText l.find.y).endsWith "[↑] [↓] [Aa] [ab] [.*] [×] ") s!"{cur}"
  let m := VM.CellHit.CellMap.of f1
  let nx := (hs.get? (.button .next)).getD {}
  check "cell map: a button, the field, nothing outside the bar"
    (m.targetAt? (nx.x + 1) nx.y == some (.find (.button .next)) &&
     m.targetAt? (l.find.x + 12) l.find.y == some (.find .input) && m.targetAt? 0 0 == none) ""
  check "find cells: a 30-column bar has no buttons, the count still fits on 30 columns"
    ((CellFind.cellHits vm ⟨0, 0, 30, 1⟩).size == 2 && CellFind.showsCount "1/3" 30 &&
     !CellFind.showsCount "1/3" 20) ""

/-- The key reference's view model and cell hits. -/
def help (check : Check) : IO Unit := do
  check "help VM: none while closed" (VM.Help.compute tui).isNone ""
  let h := (cmd tui .help).1
  match VM.Help.compute h with
  | none => check "help VM: open" false ""
  | some vm =>
    let lines := KeyMap.helpLines false
    check "help VM: the title, one row per reference line then the legend, the terminal's lines"
      (vm.title == lines[0]! && vm.rows.size + 1 == lines.size &&
       (vm.rows.map (·.line)) == lines.extract 1 lines.size &&
       (vm.rows.filter (!·.legend)).size == (KeyMap.referenceLines false).size) ""
    check "help VM: a command row's keys and title from the key map"
      ((vm.rows.find? (!·.legend)).any fun r =>
        !r.keys.isEmpty && !r.title.isEmpty && r.line.startsWith r.keys) ""
    check "help VM: the legend split at its first run of two spaces"
      ((vm.rows.find? fun r => r.legend && !r.keys.isEmpty).any fun r =>
        r.keys == "Arrows, Home/End, PgUp/PgDn" && r.title == "move (Shift selects)") ""
    check "help VM: scroll and its largest value"
      (vm.scroll == 0 && vm.maxScroll == KeyMap.helpMaxScroll 24 false) ""
    let r := CellHelp.rect vm 80 24
    let cm := VM.CellHit.CellMap.of h
    check "help cells: the box, `[×]` on the title row 3 cells before the frame"
      (CellHelp.cellHits r == #[(.box, r), (.close, ⟨r.x + r.w - 5, r.y + 1, 3, 1⟩)] &&
       cm.targetAt? (r.x + r.w - 4) (r.y + 1) == some (.help .close) &&
       cm.targetAt? (r.x + 1) (r.y + 3) == some (.help .box)) s!"{repr r}"
    check "help VM: the GUI rows name the GUI's keys"
      (VM.Help.guiRows.size == (KeyMap.helpLines true).size - 1) ""

/-- The pixel painters' targets and layers. -/
def pixels (check : Check) : IO Unit := do
  let s := PixelChrome.guiDocs 1440 900 #["/w/a.lean"]
  let g := typed (keys s [.ctrl 'f']).1 "a"
  match PxFind.frame? g with
  | none => check "find pixels: a widget" false ""
  | some (vm, hs) =>
    check "find pixels: targets in today's order" (hs.named.map (·.1) ==
      #["find", "find.input", "find.toggle", "find.prev", "find.next", "find.close", "find.case",
        "find.word", "find.regex"]) ""
    let cs := (hs.get? (.button .matchCase)).getD {}
    let input := (hs.get? .input).getD {}
    check "find pixels: the topmost target wins (a toggle inside the input)"
      (hs.at? (cs.x + 2) (cs.y + 2) == some (.button .matchCase) &&
       hs.at? (input.x + 2) (input.y + 2) == some .input) ""
    let cell := ((CellFind.cellHits vm (layout g).find).get? (.button .matchCase)).map fun r =>
      VM.PointHit.cell r.x r.y
    check "find pixels: a toggle stands for its cell of the cell bar, the box for no cell"
      (PxFind.hitOf vm (layout g) (.button .matchCase) == cell.getD .offGrid &&
       PxFind.hitOf vm (layout g) .box == .offGrid) ""
  let gh := (cmd s .help).1
  match PxHelp.frame? gh with
  | none => check "help pixels: a page" false ""
  | some (vm, hs) =>
    let r := CellHelp.rect vm gh.cols gh.rows
    check "help pixels: the box and the close action; close stands for `[×]`, the page is modal"
      (hs.named.map (·.1) == #["help", "help.close"] &&
       PxHelp.hitOf vm gh.cols gh.rows .close == .cell (r.x + r.w - 5) (r.y + 1) &&
       (PxHelp.layer vm gh hs).answer 0 0 true == .hit .offGrid) ""

/-- Every check of this file. -/
def run (check : Check) : IO Unit := do
  findVM check
  findCells check
  help check
  pixels check

end FindHelpViewModels
