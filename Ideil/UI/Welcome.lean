/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.RunTree

/-!
# The Welcome tab

What IDEiL shows when it starts with no file (both shells, `initialState`), after
`File: Close Folder`, and on `View: Welcome`. This is a read-only tab of kind `DocKind.welcome`,
labeled `Welcome`.

Its buffer holds one line for each row that can be selected (`items`). These are the actions
`Open Folder…`, `Open File…` and `New File`, then the recent projects (`State.recentProjects`) and
files (`State.recent`). Thus Up, Down, PgUp, PgDn and `Ln N` move the selection with no more work
(the cursor line is the selected row, as in ThemeEditor). Enter activates the row, and Esc closes
the tab (when another tab exists). Each recent row ends in a ` ×` cell that forgets the entry.

The cell drawing (`draw`) fills the whole editor area (gutter and text). It has the product line, a
`Start` header with the actions, the two recent lists under their headers, and a hint row. The pixel
page of the GUI is `Ideil/UI/PxWelcome.lean`. The reducer side (activation, keys, mouse,
`setWorkspace`) is `Ideil/UI/RunWorkspace.lean`.
-/

namespace Ideil.UI

open Ideil.Core Ideil.Term

namespace Welcome

/-- One drawn row of the page. -/
inductive Row where
  /-- The product line. -/
  | title
  /-- An empty row. -/
  | blank
  /-- A section header (`Start`, `Recent projects`, `Recent files`). -/
  | header (t : String)
  /-- A dimmed note (an empty list's, the hint row). -/
  | note (t : String)
  /-- An action (selectable). -/
  | action (c : Command)
  /-- A recent project (selectable). -/
  | project (p : System.FilePath)
  /-- A recent file (selectable). -/
  | file (p : System.FilePath)
deriving BEq, Inhabited

/-- The page's first row. -/
def productLine : String := "IDEiL-CAD — an IDE for Lean, in Lean"

/-- The actions, in order (`Down Down Enter` from the top is `New File`). -/
def actions : Array Command := #[.openFolder, .openFileDialog, .newFile]

/-- An action row's text. -/
def actionLabel : Command → String
  | .openFolder => "Open Folder…"
  | .openFileDialog => "Open File…"
  | .newFile => "New File"
  | c => c.title

/-- True if a row can be selected (an action or a recent entry). -/
def selectable : Row → Bool
  | .action _ | .project _ | .file _ => true
  | _ => false

/-- Every row, top to bottom. -/
def rows (s : State) : Array Row := Id.run do
  let mut out : Array Row := #[.title, .blank, .header "Start"]
  out := out ++ actions.map .action
  out := out ++ #[.blank, .header "Recent projects"]
  out := if s.recentProjects.isEmpty then
      out.push (.note "No recent projects: Open Folder… adds one")
    else out ++ s.recentProjects.map .project
  out := out ++ #[.blank, .header "Recent files"]
  out := if s.recent.isEmpty then out.push (.note "No recent files")
    else out ++ s.recent.map .file
  return out ++
    #[.blank, .note "Up/Down select, Enter opens, × forgets a recent entry, Esc closes"]

/-- The rows that can be selected, in order. Buffer line `i` is `items[i]`. -/
def items (s : State) : Array Row := (rows s).filter selectable

/-- A recent entry's shown name: the last path component. -/
def name (p : System.FilePath) : String := p.fileName.getD p.toString

/-- A row's text (the buffer line of a selectable row). -/
def label : Row → String
  | .title => productLine
  | .blank => ""
  | .header t | .note t => t
  | .action c => actionLabel c
  | .project p | .file p => name p

/-- The tab's document. -/
def doc (s : State) : EditorDoc :=
  let ls := (items s).map label
  { buf := Buffer.ofLines (if ls.isEmpty then #[""] else ls),
    doc := { path := "<Welcome>", displayName := "Welcome" },
    readOnly := true, kind := .welcome, gitHunks := some #[] }

/-- The page's area: the editor's gutter and text. -/
def area (l : Layout) : Rect := ⟨l.gutter.x, l.text.y, l.gutter.w + l.text.w, l.text.h⟩

/-- First column of the rows and their width (at most 76 cells). -/
def cols (a : Rect) : Nat × Nat :=
  let x0 := a.x + min a.w 2
  (x0, min 76 (a.w - min a.w 4))

/-- The selected item (the cursor line, clamped). -/
def selected (s : State) : Nat := min s.buf.cur.line ((items s).size - 1)

/-- The row index of item `i`. -/
def rowOfItem (rs : Array Row) (i : Nat) : Nat := Id.run do
  let mut k := 0
  for j in [0:rs.size] do
    if selectable rs[j]! then
      if k == i then return j
      k := k + 1
  return 0

/-- The points that a row takes on the pixel page, down to the top of the next row
(`PxWelcome.placed`). The title takes 36 and its subtitle 28, a blank 12, a heading 34, and the
other rows 24. -/
def advancePt : Row → Nat
  | .title => 64
  | .blank => 12
  | .header _ => 34
  | _ => 24

/-- The points the logo mark moves the title and the rows under it down by (`PxWelcome`). -/
def logoShiftPt : Nat := 68

/-- The largest first row.

* In the terminal (and without pixel geometry), this is the rows past a page of `h` rows.
* With pixel chrome, this is the row that the page shows first at its deepest position. The page
  scrolls as one, with its 40 point top margin above the first row. It also has the shift of the
  logo when a logo is known. The last row is at the bottom of the page (`RowScroll.maxOf`). The page
  is drawn in points, and its rows are taller than cells. -/
def maxTop (s : State) (h : Nat) : Nat := Id.run do
  let rs := rows s
  let cellMax := rs.size - min rs.size h
  let l := layout s
  let some p := l.px | return cellMax
  let a := area l
  let (_, y) := p.cellPt p.tiles a.x a.y
  let bot := p.editor.y + p.editor.h - min (p.editor.y + p.editor.h) 1
  let drop := if s.uiMetrics.logo.isEmpty then 0 else logoShiftPt
  let hs (j : Nat) : Nat := advancePt (rs.getD j .blank) + (if j == 0 then 40 + drop else 0)
  return (RowScroll.maxOf hs rs.size (bot - min bot y)).1

/-- The first shown row. This is where the wheel left it (`State.welcomeTop?`), when the item
selected then stays selected, or the selected row is in that view. Otherwise, it is 0 when the
selected row (and the row under it) fit. -/
def top (s : State) (h : Nat) : Nat :=
  let rs := rows s
  let r := rowOfItem rs (selected s)
  let mx := maxTop s h
  match s.welcomeTop? with
  | some (t, i) =>
    let t := min t mx
    if i == selected s || (t ≤ r && r < t + h) then t else
    min (if r + 2 > h then r + 2 - h else 0) mx
  | none => min (if r + 2 > h then r + 2 - h else 0) mx

/-- The points by which the first row of the pixel page is scrolled out (`State.welcomeSub`). This
applies when the first row of the wheel is the first row of the page (`top`). Otherwise, the value
is 0. -/
def subShown (s : State) (h : Nat) : Nat :=
  match s.welcomeTop? with
  | some (t, _) => if s.pxGeom.isSome && top s h == t then s.welcomeSub else 0
  | none => 0

/-- The `×` cell of a recent row. -/
def closeCol (a : Rect) : Nat := let (x0, w) := cols a; x0 + w - 1

/-- The item index (buffer line) under screen row `row`, if it is a selectable row. -/
def rowAt (s : State) (l : Layout) (row : Nat) : Option Nat :=
  let a := area l
  if row < a.y || row ≥ a.y + a.h then none else
  let rs := rows s
  let j := top s a.h + (row - a.y)
  match rs[j]? with
  | some r =>
    if !selectable r then none else
    some (((rs.extract 0 j).filter selectable).size)
  | none => none

/-- True if the cell is on the text of a row (the row width from `cols`). -/
def onRow (l : Layout) (col : Nat) : Bool :=
  let (x0, w) := cols (area l)
  x0 ≤ col && col < x0 + w

/-- True if the cell is the `×` of a recent row. -/
def onClose (s : State) (l : Layout) (col row : Nat) : Bool :=
  col == closeCol (area l) && (match (rowAt s l row).bind ((items s)[·]?) with
    | some (.project _) | some (.file _) => true
    | _ => false)

/-- True if the cell is a click target (the pointing hand of the GUI): a row that can be selected,
or its `×`. -/
def clickable (s : State) (col row : Nat) : Bool :=
  if s.cur.kind != .welcome || s.overlay.isSome then false else
  let l := layout s
  onRow l col && (rowAt s l row).isSome

/-- Draw the page into the editor's area. -/
def draw (scr : Screen) (s : State) (l : Layout) : Screen := Id.run do
  let th := s.theme
  let a := area l
  if a.w == 0 || a.h == 0 then return scr
  let bg : Style := th.editor
  let on (st : Style) : Style := { st with bg := bg.bg }
  let mut scr := scr
  for r in [0:a.h] do scr := scr.fill (a.y + r) a.x a.w { ch := ' ', style := bg }
  let (x0, w) := cols a
  if w < 4 then return scr
  let rs := rows s
  let t0 := top s a.h
  let sel := selected s
  let mut k := ((rs.extract 0 t0).filter selectable).size
  for r in [0:a.h] do
    let y := a.y + r
    let some row := rs[t0 + r]? | break
    let isSel := selectable row && k == sel
    let base := if isSel then th.popupSel else bg
    if isSel then scr := scr.fill y x0 w { ch := ' ', style := base }
    match row with
    | .title => scr := scr.putStr y x0 productLine { on th.accent with bold := true } w
    | .blank => pure ()
    | .header t => scr := scr.putStr y x0 t (on th.header) w
    | .note t => scr := scr.putStr y (x0 + 2) t (on th.dim) (w - 2)
    | .action c =>
      let st : Style :=
        if isSel then { base with bold := true } else { on th.accent with bold := true }
      scr := scr.putStr y (x0 + 2) (actionLabel c) st (w - 2)
    | .project p | .file p =>
      let n := name p
      scr := scr.putStr y (x0 + 2) n base (w - 4)
      let nw := listWidth n.toList
      let dir := match row with
        | .file q => (q.parent.map (·.toString)).getD ""
        | _ => p.toString
      if 2 + nw + 2 < w - 2 then
        let dst : Style := if isSel then base else on th.dim
        scr := scr.putStr y (x0 + 2 + nw + 2) (ellipsize dir (w - 2 - (2 + nw + 2))) dst
          (w - 2 - (2 + nw + 2))
      scr := scr.set y (closeCol a)
        { ch := '×', style := if isSel then { base with bold := true } else on th.dim }
    if selectable row then k := k + 1
  return scr

end Welcome

namespace State

/-- Rebuild every Welcome tab's buffer from the recent lists (the selection is kept, clamped). -/
def refreshWelcome (s : State) : State :=
  let d := Welcome.doc s
  { s with docs := s.docs.map fun x =>
      if x.kind != .welcome then x else
      let n := d.buf.lineCount
      let line := min x.buf.cur.line (n - 1)
      { x with buf := d.buf.setCursor ⟨line, 0⟩, anchor := none } }

/-- Open the Welcome tab, or switch to it (`ThemeEditor.openThemeEditor` pattern). -/
def openWelcome (s : State) : State × Array Cmd :=
  let s := s.refreshWelcome
  let (s, c0) := s.toGroupWith (·.kind == .welcome)  -- in the group that has it
  match s.docs.findIdx? (·.kind == .welcome) with
  | some i => let (s, c) := s.switchTab i; ({ s with focus := .editor }, c0 ++ c)
  | none =>
    let s := s.modifyDoc fun x => { x with undo := x.undo.breakGroup }
    ({ s with docs := s.docs.push (Welcome.doc s), active := s.docs.size, focus := .editor },
     #[.docSwitched])

/-- Forget a recent file (the Welcome row's `×`, the recent pick's `×`). -/
def forgetRecent (s : State) (p : System.FilePath) : State × Array Cmd :=
  let recent := s.recent.filter (· != p)
  ({ s with recent, message := s!"Removed {Welcome.name p} from the recent files" }.refreshWelcome,
   #[.io (.saveRecent recent)])

/-- Forget a recent project. -/
def forgetProject (s : State) (p : System.FilePath) : State × Array Cmd :=
  let recentProjects := s.recentProjects.filter (· != p)
  ({ s with recentProjects,
             message := s!"Removed {Welcome.name p} from the recent projects" }.refreshWelcome,
   #[.io (.saveProjects recentProjects)])

end State

end Ideil.UI
