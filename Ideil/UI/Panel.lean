/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.BuildPanel
import Ideil.UI.Layout.Cells
import Ideil.UI.Search
import Ideil.UI.Diff
import Ideil.UI.Commands
import Ideil.UI.KeyMap

/-!
# Bottom panel with tabs

The pane under the editor has these tabs:

* Build (`BuildPanel`, which holds the output, the visibility and the height rule);
* Problems (the diagnostics of each open document, and the build entries for files that are not
  open);
* References (filled through `PanelState.setReferences`). Until then, it is an empty list with a
  placeholder;
* Terminal;
* Search, Audit, Sorries and Scratchpad, after their first use.

```
| [Build: exit 1 in 0.9 s, 1 error] Problems (2) References  (F8 next, Esc hides) |
| error: Lakeproj/Bad.lean:6:8: Unknown identifier ...                           |
```

The header names the tabs, and the active tab is in brackets (`[Build] Problems (3) References`).
The Build tab shows its run summary inside the brackets. Each list tab keeps its own selection and
scroll. The problem rows are calculated from the state (`State.problems`, in `State.lean`) and given
to `Panel.draw`. The reducer side is in `Ideil/UI/RunPanel.lean`.

A tab can show a row of buttons as its first body row (`Panel.buttons`). The header can show some
buttons on its right (`Panel.headerButtons`).
-/

namespace Ideil.UI

open Ideil.Core Ideil.Term

/-- A tab of the bottom panel. -/
inductive PanelTab
  /-- The build output (`BuildPanel`). -/
  | build
  /-- The diagnostics of the open files and the last build. -/
  | problems
  /-- The references of the last Find All References. -/
  | references
  /-- The integrated terminal (`Ideil/UI/Terminal.lean` draws its body). -/
  | terminal
  /-- Project-wide search results (`Ideil/UI/Search.lean`). -/
  | search
  /-- The Comparator audit's verdict and per-declaration rows. -/
  | audit
  /-- The scratchpad (`Ideil/UI/Scratch.lean` draws its body). -/
  | scratch
  /-- The project-wide sorry tracker (`Ideil/UI/Sorries.lean`): an `AuditRow` list with a
  `[Refresh]` button. -/
  | sorries
deriving Repr, BEq, Inhabited

/-- A row of the Problems tab. -/
structure Problem where
  /-- Error, warning or information. -/
  severity : Severity
  /-- The file: the `doc.path` of an open tab, or the resolved path of a build entry. `""` means
  unknown. -/
  path : System.FilePath
  /-- The name that IDEiL shows (`Lakeproj/Bad.lean`). -/
  label : String
  /-- Where the message starts (0-based). -/
  pos : Pos
  /-- The message (only its first line is shown). -/
  message : String
deriving Repr, BEq, Inhabited

/-- A row of the References tab. -/
structure RefEntry where
  /-- The file. -/
  path : System.FilePath
  /-- The reference's position (0-based). -/
  pos : Pos
  /-- The line's text. -/
  text : String
  /-- True if the row is in another file that changed after its build. Then it is possible that the
  position moved. -/
  stale : Bool := false
  /-- True if the row is in a file outside the workspace's own sources (a package). Such a file
  is opened read-only. -/
  readOnly : Bool := false
deriving Repr, BEq, Inhabited

/-- The bottom panel's tabs: the active one and each list tab's rows, selection and scroll. -/
structure PanelState where
  /-- The active tab. -/
  tab : PanelTab := .build
  /-- The Problems tab's selected row. -/
  probSel : Nat := 0
  /-- The Problems tab's first row shown. -/
  probScroll : Nat := 0
  /-- The References tab's selected row. -/
  refSel : Nat := 0
  /-- The References tab's first row shown. -/
  refScroll : Nat := 0
  /-- The References tab's rows. -/
  refs : Array RefEntry := #[]
  /-- The Search tab's results and the find / replace in files state. -/
  search : SearchState := {}
  /-- The Search tab's selected row. -/
  searchSel : Nat := 0
  /-- The Search tab's first row shown. -/
  searchScroll : Nat := 0
  /-- The Comparator audit rows (verdict first). -/
  auditRows : Array AuditRow := #[]
  /-- The Audit tab's selected row. -/
  auditSel : Nat := 0
  /-- The Audit tab's first row shown. -/
  auditScroll : Nat := 0
  /-- True if the scratchpad was opened (the header lists its tab from then on). -/
  scratchUsed : Bool := false
  /-- The Sorries tab's rows. -/
  sorryRows : Array AuditRow := #[]
  /-- The Sorries tab's selected row. -/
  sorrySel : Nat := 0
  /-- The Sorries tab's first row shown. -/
  sorryScroll : Nat := 0
  /-- True if the Sorries tab was opened (listed in the header from then on). -/
  sorriesUsed : Bool := false
  /-- True if the wheel was the last to set the first row of the list tab. Then the pixel list
  starts there, also when the selection is outside it. A change of the selection clears this flag
  (`select`). -/
  listWheel : Bool := false
  /-- (GUI) The view that the wheel set with pixel chrome. This is the tab, its first shown row, and
  the points of that row scrolled out above the list. These points are less than the row height of
  22 points. It is read when `listWheel` is true for that tab (`PxPanelList.view?`). -/
  listView : Option (PanelTab × Nat × Nat) := none
deriving Repr, Inhabited

/-- The row text: `file:line:col severity: message`.

* The file is relative to the workspace (the `label`).
* The line and the column are 1-based, as in the status bar.
* Then comes the first line of the message, which the panel cuts with `…`.

The place comes first, so it always fits. Only the first `Ideil.Core.Text.renderLimit` codepoints of
the message are read. Thus a message that quotes a very long line costs the same as a short one. -/
def Problem.row (p : Problem) : String :=
  let msg := (((Text.shownPart p.message).splitOn "\n").headD "").trimAscii.toString
  s!"{p.label}:{p.pos.line + 1}:{p.pos.col + 1} {p.severity.word}: {msg}"

/-- What a reference row of a file edited after its build shows after its place. -/
def RefEntry.staleMark : String := "(edited since its build)"

/-- The row text: `name:line:col text`. This is the file name, then the 1-based line and column, as
in the status bar and the Problems tab. A file edited after its build adds `RefEntry.staleMark`
after the place. Only the drawn part of the line is read (`Ideil.Core.Text.shownPart`). -/
def RefEntry.row (r : RefEntry) : String :=
  let name := (r.path.fileName).getD r.path.toString
  let mark := if r.stale then s!" {RefEntry.staleMark}" else ""
  s!"{name}:{r.pos.line + 1}:{r.pos.col + 1}{mark} {(Text.shownPart r.text).trimAscii.toString}"

namespace PanelState

/-- Sets the first shown row of the list tab (its cell scroll) to `sc`. The selection stays. -/
def withListScroll (p : PanelState) (sc : Nat) : PanelState :=
  match p.tab with
  | .problems => { p with probScroll := sc }
  | .references => { p with refScroll := sc }
  | .search => { p with searchScroll := sc }
  | .audit => { p with auditScroll := sc }
  | .sorries => { p with sorryScroll := sc }
  | .build | .terminal | .scratch => p

/-- `p` without the view of the wheel on list tab `t` (`listView`). A list that a new list replaces
is shown from its top, as VS Code shows new results. -/
def dropView (p : PanelState) (t : PanelTab) : PanelState :=
  if p.listView.any (·.1 == t) then { p with listView := none } else p

/-- Shows a references list (Shift-F12) in the References tab: the rows `refs` of this file, then
the rows `others` of the other files. -/
def setReferences (p : PanelState) (refs : Array (System.FilePath × Pos × String))
    (others : Array RefEntry := #[]) : PanelState :=
  let p := p.dropView .references
  { p with tab := .references, refSel := 0, refScroll := 0,
           refs := refs.map (fun (path, pos, text) => { path, pos, text }) ++ others }

/-- Shows a list in a list tab (the Audit tab). This is a general form of `setReferences`. -/
def setList (p : PanelState) (t : PanelTab) (rows : Array AuditRow) : PanelState :=
  match t with
  | .audit =>
    let p := p.dropView .audit
    { p with tab := .audit, auditRows := rows, auditSel := 0, auditScroll := 0 }
  | .references => p.setReferences (rows.map fun r => (r.path, r.pos.getD ⟨0, 0⟩, r.text))
  -- the Sorries tab
  | .sorries =>
    let p := p.dropView .sorries
    { p with tab := .sorries, sorryRows := rows, sorrySel := min p.sorrySel (rows.size - 1),
             sorryScroll := 0, sorriesUsed := true }
  | _ => p

/-- True if an audit was made, or if the tab is shown. Then the header lists the Audit tab. -/
def auditUsed (p : PanelState) : Bool := p.tab == .audit || !p.auditRows.isEmpty

/-- True if a search was made, or if the tab is shown. Then the header lists the Search tab. -/
def searchUsed (p : PanelState) : Bool :=
  p.tab == .search || !p.search.query.isEmpty

/-- The header's tab labels with their column ranges (relative to the panel's x). -/
def tabLabels (p : PanelState) (b : BuildPanel) (problems : Nat) :
    Array (PanelTab × String × Nat × Nat) := Id.run do
  let names : Array (PanelTab × String) := #[
    (.build,
      if p.tab == .build && !b.data.summary.isEmpty then s!"Build: {b.data.summary}" else "Build"),
    (.problems, s!"Problems ({problems})"),
    (.references, "References"),
    (.terminal, "Terminal")] ++
    -- the Search tab shows once a search was made
    (if p.searchUsed then #[(.search, Search.label p.search)] else #[]) ++
    (if p.auditUsed then #[(.audit, "Audit")] else #[]) ++
    -- the Sorries tab once opened, with its count
    (if p.sorriesUsed || p.tab == .sorries then
      #[(.sorries, s!"Sorries ({p.sorryRows.size})")] else #[]) ++
    (if p.scratchUsed || p.tab == .scratch then #[(.scratch, "Scratchpad")] else #[])
  let mut x := 1
  let mut out := #[]
  for (t, n) in names do
    let label := if t == p.tab then s!"[{n}]" else s!" {n} "
    out := out.push (t, label, x, x + label.length)
    x := x + label.length
  return out

/-- The tab under header column `col` (relative to the panel's x). -/
def tabAt (p : PanelState) (b : BuildPanel) (problems col : Nat) : Option PanelTab :=
  ((p.tabLabels b problems).find? fun (_, _, a, z) => a ≤ col && col < z).map (·.1)

/-- Selection and scroll of the list tab, or `none` for Build. -/
def listPos (p : PanelState) : Option (Nat × Nat) :=
  match p.tab with
  | .problems => some (p.probSel, p.probScroll)
  | .references => some (p.refSel, p.refScroll)
  | .search => some (p.searchSel, p.searchScroll)
  | .audit => some (p.auditSel, p.auditScroll)
  | .sorries => some (p.sorrySel, p.sorryScroll)
  | .build | .terminal | .scratch => none  -- the scratchpad has no list

/-- Moves the selection of the list tab to `sel` (clamped to `n` rows), and keeps it inside a body
of `body` rows. The view of the wheel is removed. `State.panelSelect` keeps that view for a row in
view. -/
def select (p : PanelState) (sel n body : Nat) : PanelState :=
  let sel := min sel (n - 1)
  let (_, sc) := p.listPos.getD (0, 0)
  let body := max body 1
  let sc := if sel < sc then sel else if sel ≥ sc + body then sel + 1 - body else sc
  let p := { p with listWheel := false }
  match p.tab with
  | .problems => { p with probSel := sel, probScroll := sc }
  | .references => { p with refSel := sel, refScroll := sc }
  | .search => { p with searchSel := sel, searchScroll := sc }
  | .audit => { p with auditSel := sel, auditScroll := sc }
  | .sorries => { p with sorrySel := sel, sorryScroll := sc }
  | .build | .terminal | .scratch => p

/-- Moves only the selection of the list tab to `sel` (clamped to `n` rows). Its first shown row and
the view of the wheel stay, because the row is in view (`State.panelSelect`). -/
def setSel (p : PanelState) (sel n : Nat) : PanelState :=
  let sel := min sel (n - 1)
  match p.tab with
  | .problems => { p with probSel := sel }
  | .references => { p with refSel := sel }
  | .search => { p with searchSel := sel }
  | .audit => { p with auditSel := sel }
  | .sorries => { p with sorrySel := sel }
  | .build | .terminal | .scratch => p

/-- The wheel moves the first row of the list tab by `d` rows (clamped to `n` rows in a body of
`body` rows). The selection stays where it is, also outside the view. -/
def scrollList (p : PanelState) (d : Int) (n body : Nat) : PanelState :=
  let (_, sc) := p.listPos.getD (0, 0)
  let sc := min (n - min n (max body 1)) (Int.toNat (Int.ofNat sc + d))
  let p := { p with listWheel := true }
  match p.tab with
  | .problems => { p with probScroll := sc }
  | .references => { p with refScroll := sc }
  | .search => { p with searchScroll := sc }
  | .audit => { p with auditScroll := sc }
  | .sorries => { p with sorryScroll := sc }
  | .build | .terminal | .scratch => p

end PanelState

namespace Panel

/-!
### The panel button row

A tab can show a row of buttons as its first body row. Examples are `[Cancel]` on the Build tab when
a run is in progress, `[Refresh]` on Sorries, and `[Run] [Clear] [History]` on the Scratchpad. The
labels start at column 1, with two spaces between them.

* `buttonAt` maps a column to the command of the button.
* `findPanelMouse` and `RunChrome.mouse` run the command on a left press.
* The GUI shows a hand over a button.
-/

/-- A button of the panel: its label (drawn in brackets) and the command a press runs. -/
structure PanelButton where
  /-- The label, without the brackets. -/
  label : String
  /-- The command a press runs. -/
  cmd : Command
deriving Repr, BEq, Inhabited

/-- The buttons of a tab. `running` means that the run of the Build tab is in progress. -/
def buttons (t : PanelTab) (running : Bool := false) : Array PanelButton :=
  match t with
  | .build => if running then #[{ label := "Cancel", cmd := .buildCancel }] else #[]
  -- the scratchpad's buttons (`RunScratch`)
  | .scratch =>
    #[{ label := "Run", cmd := .scratchRun }, { label := "Clear", cmd := .scratchClear },
      { label := "History", cmd := .scratchHistory }]
  -- `[Refresh]` re-scans the project
  | .sorries => #[{ label := "Refresh", cmd := .sorryTracker }]
  | _ => #[]

/-- The body rows that the button row takes (0 or 1). -/
def buttonRows (t : PanelTab) (running : Bool := false) : Nat := min (buttons t running).size 1

/-- The text of the button row, and the `(first column, width)` of each button. -/
def buttonCells (t : PanelTab) (running : Bool := false) :
    String × Array (Nat × Nat × Command) := Id.run do
  let mut text := " "
  let mut cells := #[]
  for b in buttons t running do
    let label := s!"[{b.label}]"
    cells := cells.push (text.length, label.length, b.cmd)
    text := text ++ label ++ "  "
  return (text, cells)

/-- The button under column `col` (relative to the panel's x) of the button row. -/
def buttonAt (t : PanelTab) (running : Bool) (col : Nat) : Option Command :=
  ((buttonCells t running).2.find? fun (a, w, _) => a ≤ col && col < a + w).map (·.2.2)

/-! ### The buttons of the header -/

/-- The buttons of the header, drawn right-aligned before ` ⤢ ×` (`prefs.chrome.panelButtons`):

* `[+]` on the Terminal tab (a new shell);
* `[⟳]` on the Build tab (build again, but not when a build runs);
* `[⟳]` on the Search tab (the last search again, after its `Aa`, `ab` and `.*` toggles);
* `[⟳]` on the Audit tab (audit again). -/
def headerButtons (t : PanelTab) (running : Bool := false) : Array PanelButton :=
  match t with
  | .terminal => #[{ label := "+", cmd := .newTerminal }]
  | .build => if running then #[] else #[{ label := "⟳", cmd := .build }]
  -- the toggles, then the search again
  | .search =>
    #[{ label := "Aa", cmd := .searchToggleCase }, { label := "ab", cmd := .searchToggleWord },
      { label := ".*", cmd := .searchToggleRegex }, { label := "⟳", cmd := .searchAgain }]
  | .audit => #[{ label := "⟳", cmd := .comparatorAudit }]
  | _ => #[]

/-- The text of the header buttons (` [+]`), which ends 4 cells before the right edge of the panel
(the ` ⤢ ×` cells). Also the `(first column, width, command)` of each button, relative to the x of
the panel. -/
def headerButtonCells (t : PanelTab) (running : Bool) (panelW : Nat) :
    String × Array (Nat × Nat × Command) := Id.run do
  let bs := headerButtons t running
  if bs.isEmpty || panelW < 12 then return ("", #[])
  let mut text := ""
  let mut cells := #[]
  let total := bs.foldl (fun n b => n + Ideil.Term.listWidth b.label.toList + 3) 0
  let mut x := panelW - 4 - total
  for b in bs do
    let label := s!" [{b.label}]"
    cells := cells.push (x + 1, Ideil.Term.listWidth label.toList - 1, b.cmd)
    text := text ++ label
    x := x + Ideil.Term.listWidth label.toList
  return (text, cells)

/-- True if the toggle `c` of the Search tab (`searchToggleCase`, `Word` or `Regex`) is on. Match
case is on only when it is forced on. -/
def searchToggleOn (st : SearchState) (c : Command) : Bool :=
  match c with
  | .searchToggleCase => st.matchCase == some true
  | .searchToggleWord => st.wholeWord
  | .searchToggleRegex => st.regex
  | _ => false

/-- The header button under column `col` (relative to the panel's x). -/
def headerButtonAt (t : PanelTab) (running : Bool) (panelW col : Nat) : Option Command :=
  ((headerButtonCells t running panelW).2.find? fun (a, w, _) =>
    a ≤ col && col < a + w).map (·.2.2)

/-- The body of the Search tab. This is `Searching…` until the first hit, a placeholder, or the hit
rows. The match has the match color of the find bar. The rows grow when the search runs. -/
def drawSearch (scr : Screen) (p : PanelState) (rc : Rect) (th : Theme) (gui : Bool := false) :
    Screen := Id.run do
  let mut scr := scr
  let body := rc.h - 1
  if body == 0 then return scr
  let st := p.search
  if st.running.isSome && st.hits.isEmpty then
    return scr.putStr (rc.y + 1) rc.x s!" Searching… ({st.query})" th.dim rc.w
  if st.hits.isEmpty && st.notices.isEmpty then
    let msg := if st.query.isEmpty then
        s!" No search yet (Find in Files: {KeyMap.keyNames gui .findInFiles})"
      else s!" No results for {st.query}"
    return scr.putStr (rc.y + 1) rc.x msg th.dim rc.w
  let n := st.hits.size
  -- a capped search ends with a row that says so
  let rows := n + Search.noticeCount st
  let sel := p.searchSel
  let sc := min p.searchScroll (rows - min body rows)
  for i in [0:body] do
    let k := sc + i
    if k ≥ n && k < rows then
      let y := rc.y + 1 + i
      let st0 : Style := if k == sel then th.panelSel else th.dim
      if k == sel then scr := scr.fill y rc.x rc.w { ch := ' ', style := st0 }
      scr := scr.putStr y (rc.x + 1)
        (ellipsize s!"… {Search.notice st k}" (rc.w - 1)) st0
        (rc.w - 1)
    if h : k < n then
      let (text, a, z) := Search.row st.root st.hits[k]
      let y := rc.y + 1 + i
      let st0 : Style := if k == sel then th.panelSel else {}
      if k == sel then scr := scr.fill y rc.x rc.w { ch := ' ', style := st0 }
      let w := rc.w - 1
      scr := scr.putStr y (rc.x + 1) (ellipsize text w) st0 w
      -- the match: the find bar's colour (cells before the cut only)
      if k != sel then
        for c in [a:z] do
          if c + 1 < w then
            let cell := scr.get y (rc.x + 1 + c)
            scr := scr.set y (rc.x + 1 + c)
              { cell with style := { cell.style with bg := th.findMatchBg } }
      else
        for c in [a:z] do
          if c + 1 < w then
            let cell := scr.get y (rc.x + 1 + c)
            scr := scr.set y (rc.x + 1 + c)
              { cell with style := { cell.style with bold := true, underline := true } }
  return scr

/-- The style of a Sorries row by its first glyph:

* `?` (a sorry) in the warning color;
* `○` (not started) dim;
* `✓` in the "added" color. -/
def glyphStyle (th : Theme) (text : String) : Style :=
  if text.startsWith "?" then { fg := (th.diag .warning).fg }
  else if text.startsWith "○" then th.dim
  else if text.startsWith "✓" then { fg := th.gitAdded.fg }
  else {}

/-- The smallest number of cells in which a header hint is drawn. In fewer cells, the hint is
removed. -/
def minHintCells : Nat := 8

/-- The header hint `keys` in `room` cells: whole, cut to `…`, or `""` when the
room is under `minHintCells`. -/
def fitHint (keys : String) (room : Nat) : String :=
  if room < minHintCells then "" else ellipsize keys room

/-- Draws the panel into `rc`: the header row, then the body of the active tab. `reserveRight` is
the number of header cells on the right that the shell draws over after this (` ⤢ ×` and the ` [⟳]`
or ` [+]` buttons). The key hint stops before them. -/
def draw (scr : Screen) (p : PanelState) (b : BuildPanel) (problems : Array Problem) (rc : Rect)
    (th : Theme) (reserveRight : Nat := 0) (gui : Bool := false)
    (sorryEmpty : String := "No sorry in the project's .lean files (Refresh or F5 scans again)")
    (problemsEmpty : String := "No problems in the open files or the last build") :
    Screen := Id.run do
  if rc.isEmpty then return scr
  -- the button row (`[Cancel]` while a run is in progress) takes body row 0
  let bRows := buttonRows p.tab b.data.running
  -- the Build tab's body is the build panel (its header is replaced below)
  let mut scr :=
    if p.tab == .build then
      b.draw scr rc.x (rc.y + bRows) rc.w (rc.h - bRows) th (KeyMap.keyName gui .nextDiag)
        (KeyMap.keyName gui .build)
    else scr
  if bRows > 0 && rc.h > 1 then
    scr := scr.fill (rc.y + 1) rc.x rc.w Cell.blank
    scr := scr.putStr (rc.y + 1) rc.x (buttonCells p.tab b.data.running).1
      { th.accent with bold := true } rc.w
  let hdr := th.panelHeader
  scr := scr.fill rc.y rc.x rc.w { ch := ' ', style := hdr }
  let mut x := rc.x
  for (_, label, a, _) in p.tabLabels b problems.size do
    x := rc.x + a
    scr := scr.putStr rc.y x label hdr (rc.x + rc.w - min (rc.x + rc.w) x)
  let tabsEnd := ((p.tabLabels b problems.size).back?.map (·.2.2.2)).getD 0
  let nErr := (b.data.entries.filter (·.isError)).size
  let keys := match p.tab with
    | .build => if b.data.running then "([Cancel] stops, Esc hides)"
      else if nErr > 0 then s!"({KeyMap.keyName gui .nextDiag} next, Esc hides)"
      else s!"({KeyMap.keyName gui .build} rebuild, Esc hides)"
    | .problems => "(Enter jumps, Esc hides)"
    | .references => "(Enter jumps, Esc hides)"
    | .terminal =>
      s!"({KeyMap.keyName gui .focusNext} leaves, {KeyMap.keyName gui .toggleTerminal} hides)"
    | .search => "(Enter jumps, Esc hides)"
    | .audit => "(Enter jumps into the Solution, Esc hides)"
    | .scratch =>
      s!"(Enter runs, Up/Down history, {KeyMap.shellLiteral gui "Ctrl-L"} clears, Esc leaves)"
    | .sorries => "(Enter jumps, [Refresh] / F5 re-scan, Esc hides)"  -- the tab's own F5
  let kx := rc.x + tabsEnd + 2
  if kx + reserveRight < rc.x + rc.w then  -- never under the right-hand buttons
    let room := rc.x + rc.w - reserveRight - kx
    let hint := fitHint keys room
    unless hint.isEmpty do scr := scr.putStr rc.y kx hint hdr room
  if p.tab == .build then return scr
  if p.tab == .terminal then return scr  -- `Terminal.draw` fills the body
  if p.tab == .scratch then return scr  -- `ScratchState.draw` fills the body
  -- a list tab with a button row (Sorries) lists below it
  let top := rc.y + 1 + bRows
  let body := rc.h - 1 - bRows
  for i in [0:body] do
    scr := scr.fill (top + i) rc.x rc.w Cell.blank
  if p.tab == .search then return Panel.drawSearch scr p rc th gui
  let (rows, styles) : Array String × Array Style := match p.tab with
    | .problems => (problems.map (·.row), problems.map fun q => { fg := (th.diag q.severity).fg })
    -- ✓ rows in the "added" colour, ✗ rows in the error colour, `·` rows (a pass that does not
    -- stand now) dim, the verdict bold
    | .audit => (p.auditRows.map (·.text), p.auditRows.zipIdx.map fun (r, i) =>
        ({ fg := if !r.ok then (th.diag .error).fg else if r.held then th.gitAdded.fg else th.dim.fg
           bold := i == 0 } : Style))
    -- `?` rows (a sorry) in the warning colour, `○` rows (not started) dim, `✓` added
    | .sorries => (p.sorryRows.map (·.text), p.sorryRows.map fun r => Panel.glyphStyle th r.text)
    | _ => (p.refs.map (·.row), p.refs.map fun _ => {})
  if rows.isEmpty then
    let msg := if p.tab == .problems then " " ++ problemsEmpty
      else if p.tab == .audit then " No audit yet (Comparator: Audit Challenge vs Solution)"
      else if p.tab == .sorries then " " ++ sorryEmpty
      else s!" No references ({KeyMap.keyName gui .references} on an identifier lists them here)"
    if body > 0 then scr := scr.putStr top rc.x msg th.dim rc.w
    return scr
  let (sel, sc) := p.listPos.getD (0, 0)
  let sc := min sc (rows.size - min body rows.size)
  for i in [0:body] do
    let k := sc + i
    if h : k < rows.size then
      let st : Style := if k == sel then th.panelSel else styles.getD k {}
      if k == sel then scr := scr.fill (top + i) rc.x rc.w { ch := ' ', style := st }
      -- a row too long for the panel ends in `…`
      scr := scr.putStr (top + i) (rc.x + 1) (ellipsize rows[k] (rc.w - 1)) st (rc.w - 1)

  return scr

end Panel

end Ideil.UI
