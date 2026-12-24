/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.Config
import Ideil.UI.Layout.Px
import Ideil.Core.KeyValue

/-!
# Session file text

The session of a project (`~/.config/ideil-cad/sessions/<hash of the root>`, read and written by
`Ideil/Project/Session.lean`). It holds these values:

* the open tabs, with their cursors and scroll, and the active tab;
* the layout: the side bar and the infoview on or off and their widths, and the height, visibility
  and tab of the panel;
* the proportions of the editor groups, and the size of the GUI window.

The grammar is the grammar of `UIConfig`:

* one `key = value` on each line (the value is all text after the first `=`, trimmed);
* `#` comments and unknown keys are skipped;
* a tab is `tab = <path>\t<line>\t<col>\t<scroll>`, with a fifth field `\t<group>` for a tab of the
  right editor group.

A file of another `version`, or without a `root`, reads as nothing. The editor then opens with no
tabs, not with the tabs of the wrong project.

The pane sizes are in points, as the GUI lays out its panes (`sidebarWidthPt`, `infoWidthPt`,
`panelHeightPt`). With no panel height, the panel's own rule applies. The split is the widths
of the two groups when it was saved (`splitRatio = <left> <right>`), and only the ratio counts.
Cells are not written. The terminal derives its cells from the points at the cell of the default
editor font (`Session.cellW`, `Session.cellH`, the cell of Menlo 12). In this example, `→` stands
for a tab character:

```
version = 1
root = /Users/me/proj
active = 1
sidebar = on
sidebarWidthPt = 223
panelVisible = off
splitRatio = 640 512
tab = /Users/me/proj/A.lean→0→0→0
tab = /Users/me/proj/B.lean→2→4→0→1
```

**The cell form.** A file can also have the sizes in cells next to the points. These are
`sidebarWidth`, `infoWidth`, `panelRows` and `splitWidth`: the cells of the GUI at Menlo 12. It can
also have the split as the width of its right group. The reader takes both forms:

* A point key wins.
* A cell key alone becomes points at the default cell.
* `panelRows = auto` is the automatic height.
* A split written by `splitWidth` is kept as the width of its right group in points
  (`Session.splitPt`), until a layout gives it proportions.

A file in the cell form keeps `version = 1`. The point form also keeps it, and an IDEiL that writes
the cell form reads its points.

The types are here, below `AppJob` and `AppMsg`. The reducer side (`Session.ofState`,
`State.applySession`, `State.sessionKick`) is `Ideil/UI/Session.lean`. Both directions are pure:
`Session.toText` and `Session.ofText`.
-/

namespace Ideil.UI

/-- One open tab of a session. -/
structure SessionTab where
  /-- The file, as the tab names it. -/
  path : String
  /-- The 0-based line of the cursor. -/
  line : Nat := 0
  /-- The 0-based codepoint column of the cursor. -/
  col : Nat := 0
  /-- The first shown line (0-based). -/
  scrollLine : Nat := 0
  /-- The editor group, 0 left and 1 right (a fifth tab field, 0 when it is absent). -/
  group : Nat := 0
deriving Repr, BEq, Inhabited

/-- The session file of a project. -/
structure Session where
  /-- The version of the file format (1). -/
  version : Nat := 1
  /-- The workspace root to which the session belongs. -/
  root : String
  /-- The open tabs, in tab order. -/
  tabs : Array SessionTab := #[]
  /-- The index into `tabs`. -/
  active : Nat := 0
  /-- The sidebar is shown (`none`: not recorded). -/
  sidebar : Option Bool := none
  /-- The infoview is shown (`none`: not recorded). -/
  infoview : Option Bool := none
  /-- The width of the side bar card in points (`sidebarWidthPt`), or `none` if it is not recorded.
  -/
  sidebarPt : Option Nat := none
  /-- The width of the infoview in points, with its border (`infoWidthPt`). -/
  infoPt : Option Nat := none
  /-- The height of the panel card in points (`panelHeightPt`). With `none`, the panel's own rule
  applies. -/
  panelPt : Option Nat := none
  /-- True if the panel is shown. -/
  panelVisible : Bool := false
  /-- The `PanelTab` name (`build`, `problems`, …). `""` means no change. -/
  panelTab : String := ""
  /-- The widths of the editor groups in points when saved, `(left, right)`, of which the ratio
  counts (`splitRatio`). `none` means that no proportions are saved. -/
  splitRatio : Option (Nat × Nat) := none
  /-- The width of the right editor group in points (with its border), when no proportions are known
  yet. This is a split width that was not laid out after the user chose it. Or it is the width of a
  file in the cell form (`splitWidthPt`). With `none` and no `splitRatio`, the split is at half. -/
  splitPt : Option Nat := none
  /-- The height of the OUTLINE section in points, with its header (`outlinePt = <n>`,
  `LayoutPrefs.outlinePt`). It is written after its sash was dragged. -/
  outlinePt : Option Nat := none
  /-- The size of the GUI window in points (`window = <w> <h>`). Each value is at least 100. -/
  window : Option (Nat × Nat) := none
  /-- True if the CAD layout was on (`cadLayout = on`). The sizes and the groups of the file are
  those of the ordinary window all the same. -/
  cadLayout : Bool := false
  /-- The width of the text column of the CAD layout in points (`cadTextPt = <n>`), when it is not
  the default. -/
  cadTextPt : Option Nat := none
deriving Repr, BEq, Inhabited

namespace Session

open Ideil.Core.KeyValue (boolStr parseBool?)

/-!
The cell of the default editor font, and the cells and points of the panes at that cell. The
terminal derives its cells from the points of a session with these. Also, the cells of a file in the
cell form or of the terminal become points. Each pair is the GUI's own pair
(`State.syncPanePts`), so the cells stay the same after a round trip.
-/

/-- The width of a cell at the default editor font (Menlo 12), in hundredths of a point. -/
def cellW : Nat := 722

/-- The height of a cell (a text row) at the default editor font, in hundredths of a point. -/
def cellH : Nat := 1800

/-- The points of the border and header of a panel above its rows. -/
def panelHead : Nat := 2 + VsM.paneTitleH

/-- The points of the side bar for `c` columns at the default cell. -/
def sidebarPtOfCols (c : Nat) : Nat := c * cellW / 100

/-- The points of the infoview for `c` columns at the default cell (rounded up, as in the GUI). -/
def infoPtOfCols (c : Nat) : Nat := (c * cellW + 99) / 100

/-- The columns of a pane `pt` points wide at the default cell (rounded). -/
def colsOfPt (pt : Nat) : Nat := (pt * 100 + cellW / 2) / cellW

/-- The points of the panel card for `r` rows (with its header row) at the default cell. -/
def panelPtOfRows (r : Nat) : Nat := panelHead + (r - min r 1) * cellH / 100

/-- The rows of the panel (with its header row) in a card `pt` points high at the default cell. -/
def rowsOfPt (pt : Nat) : Nat := 1 + (pt - min pt panelHead) * 100 / cellH

/-- The points of the right group for `w` columns (with its border column) at the default cell. -/
def splitPtOfCols (w : Nat) : Nat := Layout.splitPtOf w cellW

/-- The columns of the right group (with its border column) in `pt` points at the default cell. -/
def splitColsOfPt (pt : Nat) : Nat := Layout.splitCellsOf pt cellW

/-- The `tab = …` line of `t` (the group field only for the right group). -/
def tabLine (t : SessionTab) : String :=
  s!"tab = {t.path}\t{t.line}\t{t.col}\t{t.scrollLine}" ++
    (if t.group == 0 then "" else s!"\t{t.group}")

/-- The pane sizes as `PanePts` (its keys are the keys of the file). -/
def panePts (s : Session) : PanePts :=
  { sidebar := s.sidebarPt, info := s.infoPt, panel := s.panelPt, split := s.splitPt }

/-- The lines of the file: `version`, `root`, `active`, the layout keys, then one line for each tab.
-/
def toLines (s : Session) : Array String :=
  #[s!"version = {s.version}", s!"root = {s.root}", s!"active = {s.active}"] ++
  (s.sidebar.map fun b => #[s!"sidebar = {boolStr b}"]).getD #[] ++
  (s.infoview.map fun b => #[s!"infoview = {boolStr b}"]).getD #[] ++
  s.panePts.toLines ++
  #[s!"panelVisible = {boolStr s.panelVisible}"] ++
  (if s.panelTab.isEmpty then #[] else #[s!"panelTab = {s.panelTab}"]) ++
  (s.splitRatio.map fun (l, r) => #[s!"splitRatio = {l} {r}"]).getD #[] ++
  (s.outlinePt.map fun n => #[s!"outlinePt = {n}"]).getD #[] ++
  (s.window.map fun (w, h) => #[s!"window = {w} {h}"]).getD #[] ++
  (if s.cadLayout then #["cadLayout = on"] else #[]) ++
  (s.cadTextPt.map fun n => #[s!"cadTextPt = {n}"]).getD #[] ++
  s.tabs.map tabLine

/-- The text of the file. -/
def toText (s : Session) : String := Ideil.Core.KeyValue.render s.toLines

/-- `key = value` split at the first `=` (it is possible that paths contain `=`). -/
def splitKV (l : String) : Option (String × String) := Ideil.Core.KeyValue.splitKV? l

/-- A tab from `<path>\t<line>\t<col>\t<scroll>[\t<group>]`. Missing or bad numbers read as 0, and a
group above 1 reads as 1. The value is `none` for an empty path. -/
def parseTab? (v : String) : Option SessionTab :=
  match v.splitOn "\t" with
  | [] => none
  | p :: ns =>
    let p := p.trimAscii.toString
    if p.isEmpty then none else
    let n (i : Nat) : Nat := ((ns[i]?).bind (·.trimAscii.toString.toNat?)).getD 0
    some { path := p, line := n 0, col := n 1, scrollLine := n 2, group := min 1 (n 3) }

/-- The sizes of the cell form in cells (`sidebarWidth`, `infoWidth`, `panelRows`, `splitWidth`), as
read. `none` means that the key was not in the file (`panelRows = auto` is `some none`). -/
structure OldCells where
  /-- `sidebarWidth`. -/
  sidebar : Option Nat := none
  /-- `infoWidth`. -/
  info : Option Nat := none
  /-- `panelRows` (`some none`: `auto`). -/
  panel : Option (Option Nat) := none
  /-- `splitWidth` (0: half). -/
  split : Option Nat := none
deriving Repr, BEq, Inhabited

/-- The sizes of a file in points:

* its point keys `pts`;
* where a key is missing, the cells `c` of the cell form, made into points at the default cell. They
  are first clamped as for the UI config.

Then each size is clamped as `PanePts.clamp` clamps. For the cell form, the panel height is its
`panelRows` (`auto` means the rule of the panel). The split is its `splitWidth` (0 or none means
half). This is so for any points that the file wrote next to them. -/
def ofOld (s : Session) (pts : PanePts) (c : OldCells) : Session :=
  let side := pts.sidebar.orElse fun _ => c.sidebar.map fun n =>
    sidebarPtOfCols (Ideil.Core.clampTo UIConfig.sidebarRange n)
  let info := pts.info.orElse fun _ => c.info.map fun n =>
    infoPtOfCols (Ideil.Core.clampTo UIConfig.infoRange n)
  let panel := match c.panel with
    | none => pts.panel
    | some none => none
    | some (some r) => pts.panel.orElse fun _ =>
      some (panelPtOfRows (Ideil.Core.clampTo UIConfig.panelRange r))
  let split := match c.split with
    | none => pts.split
    | some 0 => none
    | some w => pts.split.orElse fun _ => some (splitPtOfCols w)
  let q := ({ sidebar := side, info, panel, split } : PanePts).clamp
  { s with sidebarPt := q.sidebar, infoPt := q.info, panelPt := q.panel, splitPt := q.split,
           splitRatio := if c.split == some 0 then none else s.splitRatio }

/-- The lines of a session file, in either form (see the note of the module). The value is `none`
without a `root` or with another `version`. -/
def ofLines (ls : Array String) : Option Session :=
  let (s, pts, c) := (Ideil.Core.KeyValue.dropBom ls).foldl
      (init := (({ root := "", version := 0 } : Session), ({} : PanePts), ({} : OldCells)))
      fun (s, pts, c) l =>
    let l := l.trimAscii.toString
    if Ideil.Core.KeyValue.isSkipped l then (s, pts, c) else
    match splitKV l with
    | none => (s, pts, c)
    | some (k, v) =>
      let nat := v.toNat?
      match k with
      | "version" => ((nat.map fun n => { s with version := n }).getD s, pts, c)
      | "root" => ({ s with root := v }, pts, c)
      | "active" => ((nat.map fun n => { s with active := n }).getD s, pts, c)
      | "sidebar" => ({ s with sidebar := (parseBool? v).orElse fun _ => s.sidebar }, pts, c)
      | "infoview" => ({ s with infoview := (parseBool? v).orElse fun _ => s.infoview }, pts, c)
      | "panelVisible" =>
        ({ s with panelVisible := (parseBool? v).getD s.panelVisible }, pts, c)
      | "panelTab" => ({ s with panelTab := v }, pts, c)
      -- the OUTLINE section's points, at most 4000 (a hand-edited huge value is clamped by the
      -- layout to the side bar's room)
      | "outlinePt" =>
        ((nat.filter (· > 0)).map (fun n => { s with outlinePt := some (min n 4000) }) |>.getD s,
          pts, c)
      | "cadLayout" => ({ s with cadLayout := (parseBool? v).getD s.cadLayout }, pts, c)
      -- at most 4000, as `outlinePt`; the layout keeps the least width of a column
      | "cadTextPt" =>
        ((nat.filter (· > 0)).map (fun n => { s with cadTextPt := some (min n 4000) }) |>.getD s,
          pts, c)
      | "splitRatio" =>
        match (v.splitOn " ").filter (!·.isEmpty) |>.map String.toNat? with
        | [some a, some b] =>
          (if a > 0 && b > 0 then { s with splitRatio := some (a, b) } else s, pts, c)
        | _ => (s, pts, c)
      | "window" =>
        match (v.splitOn " ").filter (!·.isEmpty) |>.map String.toNat? with
        | [some w, some h] =>
          (if w ≥ 100 && h ≥ 100 then { s with window := some (w, h) } else s, pts, c)
        | _ => (s, pts, c)
      | "sidebarWidthPt" | "infoWidthPt" | "panelHeightPt" | "splitWidthPt" =>
        (s, (pts.read? k v).getD pts, c)
      -- the old form's cells
      | "sidebarWidth" => (s, pts, (nat.map fun n => { c with sidebar := some n }).getD c)
      | "infoWidth" => (s, pts, (nat.map fun n => { c with info := some n }).getD c)
      | "panelRows" =>
        if v == "auto" then (s, pts, { c with panel := some none })
        else (s, pts, (nat.map fun n => { c with panel := some (some n) }).getD c)
      | "splitWidth" => (s, pts, (nat.map fun n => { c with split := some n }).getD c)
      | "tab" =>
        match parseTab? v with
        | some t => ({ s with tabs := s.tabs.push t }, pts, c)
        | none => (s, pts, c)
      | _ => (s, pts, c)
  if s.version != 1 || s.root.isEmpty then none
  else
    let s := s.ofOld pts c
    some { s with active := if s.tabs.isEmpty then 0 else min s.active (s.tabs.size - 1) }

/-- The session in the text of a file (`ofLines`). -/
def ofText (t : String) : Option Session := ofLines (Ideil.Core.KeyValue.lines t)

/-- The reason that `ofText t` is `none` (for `session file ignored: <reason>`). -/
def ignoreReason (t : String) : String :=
  -- a leading byte-order mark is dropped, as `ofLines` does
  let kv := ((t.splitOn "\n").toArray.modify 0 fun l =>
      if l.startsWith "\uFEFF" then (l.drop 1).toString else l).toList.filterMap fun l =>
    splitKV l.trimAscii.toString
  match kv.find? (·.1 == "version") with
  | some (_, v) =>
    if v != "1" then s!"version {v} (this IDEiL reads version 1)" else "unreadable (no root line)"
  | none => "unreadable (no version line)"

end Session

end Ideil.UI
