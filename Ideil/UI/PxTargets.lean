/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.PxFrame
import Ideil.UI.RunChrome
import Ideil.UI.MathView  -- the `math:<i>` targets
import Ideil.UI.VM.Types
import Ideil.UI.EngineWorkers
import Ideil.UI.PxLibrary
import Ideil.UI.PxPlanes
import Ideil.UI.PxDialog  -- `wrapPt`, a long tooltip's lines

/-!
# Named mouse targets

The rectangle of each clickable chrome item in window points, by name (`docs/design/chrome.md`,
"Named targets"). It comes from the same placement functions that the drawing uses. These parts use
the names:

* Scripts address items by name (`mouse press @status:gotoLine`, `move @tab:ok.lean`,
  `IdeilGui.Script`).
* The GUI shell finds the rectangle of a name and sends a real point event at its center. Thus the
  test uses the real path from point to cell.
* `scripts/mac-drive.sh target <name>` clicks a target with real input (the targets file is next to
  the geometry file).
* Unit tests find items with `find?`.

Names are `kind:key`. These are the kinds:

- `card:<title|activity|sidebar|editor|panel|status>` and `tile:<tile name>`;
- `status:<item>`: the status items, named by what a click does (`RunChrome.StatusHit`: `gotoLine`,
  `problems`, `gitRefresh`, `lang`, `eol`, `blueprint`, `engine`, `check`, `fixes`, `help`,
  `file`, `sorries`). Other items are `status:<n>` (their index).
- `split.sash`, and `math:<i>` (the drawn formulas in screen order).

These targets of the frame are semantic (`FrameTarget`). The targets of each surface follow them, in
the order of `targets` (later entries are on top). `targets` and `lines` take the layout of the
frame when the caller has it (`VM.Hit.Map`).
-/

namespace Ideil.UI.PxTargets

open Ideil.Term

/-- `RunChrome.StatusHit` as a target key. -/
def hitKey : RunChrome.StatusHit → String
  | .gotoLine =>
    "gotoLine" | .problems => "problems" | .gitRefresh => "gitRefresh" | .lang => "lang"
  | .eol => "eol"
  | .blueprint => "blueprint" | .engine => "engine" | .check => "check"
  | .fixes => "fixes" | .help => "help" | .file => "file" | .sorries => "sorries"

/-- A card of the composed window. -/
inductive Card
  /-- The title bar card (the command bar). -/
  | title
  /-- The activity bar card. -/
  | activity
  /-- The side bar card. -/
  | sidebar
  /-- The editor card. -/
  | editor
  /-- The panel card. -/
  | panel
  /-- The status bar card. -/
  | status
deriving Repr, BEq, Inhabited

/-- The cards in the order of the targets. -/
def Card.all : Array Card := #[.title, .activity, .sidebar, .editor, .panel, .status]

/-- The rectangle of a card. -/
def Card.rect (p : PxLayout) : Card → PxRect
  | .title => p.title | .activity => p.activity | .sidebar => p.sidebar | .editor => p.editor
  | .panel => p.panel | .status => p.status

/-- A target of the frame: a card, a tile of the canvas, the sash of the split, a status item, or a
drawn formula. A status item is named by what a click does, or otherwise by its index. A formula has
its index in screen order. -/
inductive FrameTarget
  /-- A card `c` of the window. -/
  | card (c : Card)
  /-- The tile of the canvas called `name`. -/
  | tile (name : String)
  /-- The sash between the two editor groups. -/
  | splitSash
  /-- A status item: what a click does (`hit`), or otherwise its index `i`. -/
  | status (hit : Option RunChrome.StatusHit) (i : Nat)
  /-- The drawn formula with index `i` in screen order. -/
  | math (i : Nat)
deriving Repr, BEq, Inhabited

instance : VM.Named FrameTarget where
  name
    | .card c => "card:" ++ (match c with
        | .title => "title" | .activity => "activity" | .sidebar => "sidebar" | .editor => "editor"
        | .panel => "panel" | .status => "status")
    | .tile n => s!"tile:{n}"
    | .splitSash => "split.sash"
    | .status (some h) _ => s!"status:{hitKey h}"
    | .status none i => s!"status:{i}"
    | .math i => s!"math:{i}"

/-- The cards, the named tiles and the sash of the split (4 points around the point of the border).
-/
def frameHits (s : State) (l : Layout) (p : PxLayout) : VM.Hits FrameTarget := Id.run do
  let mut out : VM.Hits FrameTarget := #[]
  for c in Card.all do
    let r := c.rect p
    if !r.isEmpty then out := out.push (.card c, r)
  for t in PxFrame.tiles s (l := l) do
    if !t.name.isEmpty then out := out.push (.tile t.name, p.tileRect t)
  -- the split's sash
  if p.splitCol > 0 then
    out := out.push (.splitSash, ⟨p.splitX - min p.splitX 2, p.editor.y, 4, p.editor.h⟩)
  return out

/-- The status items. The status text and the ranges of the items are calculated one time for all of
them. There are none when the status bar is hidden. -/
def statusHits (s : State) (p : PxLayout) : VM.Hits FrameTarget := Id.run do
  if p.statusItems.h == 0 then return #[]
  let text := statusText s
  let ranges := RunChrome.statusRanges s text
  let segs := PxChrome.segments s.uiMetrics text p.statusItems p.geom.cellW PxChrome.placement
  let mut out := #[]
  for i in [0:segs.size] do
    let g := segs[i]!
    out := out.push
      (.status (RunChrome.statusHitIn ranges text g.col) i,
        (⟨g.x, p.statusItems.y, g.w, p.statusItems.h⟩ : PxRect))
  return out

/-- The drawn formulas, `math:0` … in screen order. -/
def mathHits (s : State) (l : Layout) (p : PxLayout) : VM.Hits FrameTarget := Id.run do
  let ts := PxFrame.tiles s (l := l)
  let ms := s.mathCellRects
  let mut out := #[]
  for h : i in [0:ms.size] do
    let (x, y, w, hh) := ms[i]
    out := out.push (.math i, PxFrame.rectPt p ts ⟨x, y, w, hh⟩)
  return out

/-- Every named target of the frame (empty without pixel geometry). Later entries are on top. -/
def targets (s : State) (l : Layout := layout s) : Array (String × PxRect) := Id.run do
  let some p := l.px | return #[]
  let mut out : Array (String × PxRect) := (frameHits s l p).named
  out := out ++ PxSide.targets s l
  out := out ++ PxTabs.targets s l
  out := out ++ PxGutter.targets s l ++ PxRows.targets s l
  out := out ++ PxCrumbs.targets s l
  out := out ++ PxInfo.targets s l
  out := out ++ PxInfoBody.targets s l
  out := out ++ PxPanelList.targets s l
  out := out ++ PxImage.targets s l
  out := out ++ PxPicker.targets s l
  out := out ++ PxPanel.targets s l
  out := out ++ PxScroll.targets s l
  out := out ++ PxPick.targets s l
  out := out ++ PxTitle.targets s l
  out := out ++ PxTrust.targets s l ++ PxRibbon.targets s l ++ PxBegin.targets s l ++
    PxCorner.targets s l ++
    PxCad.noteTargets s l
  let sketch (s : State) (l : Layout) := PxSketch.targets s l ++ PxPlanes.targets s l
  out := out ++ sketch s l ++
    (if l.splitBorder.isEmpty then #[] else let s2 := s.inactiveLook; sketch s2 (layout s2))
  out := out ++ PxForm.targets s l
  out := out ++ PxFind.targets s l
  out := out ++ PxWeb.targets s l  -- the web tab's toolbar
  out := out ++ PxHover.targets s l ++ PxHelp.targets s l ++ PxThemeEd.targets s l
  out := out ++ PxLibrary.targets s l
  out := out ++ PxMenu.targets s l
  out := out ++ PxDialog.targets s l
  out := out ++ (statusHits s p).named
  out := out ++ (mathHits s l p).named
  return out

/-- The rectangle of target `name` in `ts` (the last one of that name). -/
def findIn? (ts : Array (String × PxRect)) (name : String) : Option PxRect :=
  ((ts.reverse.find? (·.1 == name))).map (·.2)

/-- The rectangle of target `name` (the last one of that name). -/
def find? (s : State) (name : String) : Option PxRect := findIn? (targets s) name

/-!
### Tooltips for the controls that have only an icon

VS Code shows the title of an action in a hover after the pointer rests on it for
`workbench.hover.delay` (1500 ms on macOS). The hover widget (`editorHoverWidget.*`, r4,
`shadow-lg`, 13 point text, padding 4 / 8) is under the item (to its right in the activity bar).
`tooltipText` names the controls that have no label of their own. The shell draws a frame when the
delay is over. It does a check on each idle tick, and draws no frames otherwise (`Loop.present`).
-/

/-- `workbench.hover.delay` on macOS. -/
def tooltipDelay : Nat := 1500

/-- The tooltip text of the target called `name`, shown `tooltipDelay` after the pointer rests on
it. The value is `none` for a target without a tooltip. The web toolbar of the other group
(`web:2:<action>`) has the same tooltips as the web toolbar of the focused group. -/
def tooltipText (name : String) : Option String :=
  let name := if name.startsWith "web:2:" then "web:" ++ (name.drop 6).toString else name
  match name with
  | "activity:explorer" => some "Explorer" | "activity:search" => some "Search"
  | "activity:scm" => some "Source Control" | "activity:blueprint" => some "Blueprint"
  | "activity:docs" => some "Documentation" | "activity:settings" => some "Manage"
  | "title.menu" =>
    some "Application Menu" | "title.back" => some "Go Back" | "title.forward" => some "Go Forward"
  | "title.sidebar" => some "Toggle Primary Side Bar" | "title.panel" => some "Toggle Panel"
  | "title.infoview" => some "Toggle Infoview"
  | "tabs.split"
    | "tabs.split2" =>
    some "Split Editor Right" | "tabs.more" | "tabs.more2" => some "More Actions…"
  | "panel.action:close" => some "Hide Panel" | "panel.action:max" => some "Maximize Panel Size"
  | "panel.action:add" => some "New Terminal" | "panel.action:refresh" => some "Run Again"
  | "infoview.pin" => some "Pin" | "infoview.pause" => some "Pause Updating"
  | "side.action:newFile" => some "New File…" | "side.action:newFolder" => some "New Folder…"
  | "side.action:refresh" => some "Refresh Explorer"
  | "toast.close" => some "Clear Notification"
  | "image.fit" => some "Fit to Window" | "image.actual" => some "Actual Size"
  | "image.zoomIn" => some "Zoom In" | "image.zoomOut" => some "Zoom Out"
  | "web:back" => some "Back" | "web:forward" => some "Forward" | "web:reload" => some "Reload"
  | "web:lean.off" => some "No Lean declaration on this page"  -- the dimmed Lean
  | n =>
    if n.startsWith "tab.close:" then some "Close"
    else if n.startsWith "toast.close:" then some "Clear Notification"
    else if n.startsWith "panel.button:" && n != "panel.button:Cancel" then
      some (n.drop 13).toString
    else none

/-- The hover of the tab of document `i` when the tab shows its check state (the status bar is
hidden). It has these parts:

* the state (`TabCheck.describe`; for the active tab `State.describeCheck`, with the reason of a
  check that runs again because of a change found outside the editor);
* for the active tab, what the hidden status bar told about it. That is the engine item (the engine,
  its state, the toolchain), the check item, and the kept workers with their memory
  (`EngineWorkers.hoverText`). -/
def tabCheckTip (s : State) (i : Nat) : Option String := do
  let c ← s.tabCheckShown? i
  if i != s.active || s.drawingOther then return c.describe
  let c := s.describeCheck i c
  -- the check item as the bar would show it (`checkShown`: unsaved, partial)
  let items := [engineShown s, checkShown s].filter (!·.isEmpty)
  -- the workers' lines without the status item's own `Click: Restart Engine`
  let ws := ((EngineWorkers.hoverText s).map fun t =>
    (t.splitOn "\n").filter (· != "Click: Restart Engine")).getD []
  return "\n".intercalate (c :: items ++ ws)

/-- The hover of the engine item of the status bar: why the engine checks the active document
again, while its run is busy (`State.recheckWhy`, `State.engineRun`), then the kept workers
(`EngineWorkers.hoverText`). It is `none` when there is neither. -/
def engineTip (s : State) : Option String :=
  let why := if s.recheckWhy.isEmpty || !(s.engineRun matches .busy) then []
    else [State.checkingAgainText s.recheckWhy none]
  -- the program's own words, which the bar of the CAD layout does not say (`engineShown`)
  let why := why ++ if s.plainWords then [s.engineLabel, s.checkLabel].filter (!·.isEmpty) else []
  match why ++ (EngineWorkers.hoverText s).toList with
  | [] => none
  | ls => some ("\n".intercalate ls)

/-- The tooltip under the pointer at rest: its text and the box of its control (`none` before the
delay). -/
def tooltip? (s : State) (l : Layout := layout s) : Option (String × PxRect) := do
  let (x, y) ← s.hoverPt
  if s.nowMs < s.hoverSince + tooltipDelay || s.drag.isSome || s.overlay.isSome then none
  let (n, r) ← (targets s l).reverse.find? fun (n, r) => r.contains x y && (tipOf s n).isSome
  return ((tipOf s n).getD "", r)
where
  /-- The tooltip text of a target. These targets have one:

  * the targets of `tooltipText`;
  * the engine item of the status bar (`engineTip`: the reason of a check that runs again, its
    kept workers and their memory, `EngineWorkers.hoverText`,
    on more than one line);
  * the check state of a tab (`tabCheckTip`);
  * an entry of the ribbon (`PxRibbon.tip?`), and the rows under the picture of the CAD layout
    (`PxCad.noteTip?`), and its buttons in the corner (`PxCorner.tip?`);
  * the header of a row whose words are cut (`PxRows.tip?`);
  * a toast whose lines do not hold its whole message (`PxDialog.toastFull?`). -/
  tipOf (s : State) (n : String) : Option String :=
    if n == "status:engine" then engineTip s
    else if n.startsWith "ribbon." then PxRibbon.tip? s n
    else if n == "cad.note" then PxCad.noteTip? s
    else if n.startsWith "corner." then PxCorner.tip? n
    else if n.startsWith "row:" then PxRows.tip? s n
    else if n.startsWith "tab.check:2:" then
      (n.drop 12).toString.toNat?.bind (tabCheckTip s.inactiveLook)
    else if n.startsWith "tab.check:" then (n.drop 10).toString.toNat?.bind (tabCheckTip s)
    -- a toast too long for the room it has: the whole message
    else if n == "toast" || n.startsWith "toast:" then PxDialog.toastFull? s n
    -- the branch, which the hidden status bar showed
    else if n == "activity:scm" && !s.git.branch.isEmpty then
      some s!"Source Control\n⑂ {s.git.branch}"
    -- the site's freshness, which the hidden status bar showed
    else if n == "activity:blueprint" && !s.blueprint.freshLabel.isEmpty then
      some s!"Blueprint\n{s.blueprint.freshLabel}"
    else tooltipText n

/-- The box and ops of the tooltip. The box stays inside the window. A line wider than its room
wraps between words (`PxDialog.wrapPt`), and a word wider than the room wraps between its
characters. The room is the window less 4 points on each side. To the right of the activity bar, the
room is the space to the right of the control. -/
def tooltipOps (s : State) (l : Layout := layout s) : Array ChromeOp := Id.run do
  let some (t, r) := tooltip? s l | return #[]
  let some p := l.px | return #[]
  let m := s.uiMetrics
  let th := s.theme
  let side := r.x + r.w ≤ p.activity.x + p.activity.w
  -- the widest text that fits: the box's 8 points of padding each side and 4 of margin
  let room := if side then p.window.w - min p.window.w (r.x + r.w + 6 + 4)
    else p.window.w - min p.window.w 8
  let tw := max 1 (room - min room 16)
  -- a tooltip of several lines (the engine item's worker list) is as wide as its widest line
  let ls := (t.splitOn "\n").toArray.flatMap fun ln =>
    if m.widthPt 13 400 ln ≤ tw then #[ln] else PxDialog.wrapPt m ln tw
  let w := ls.foldl (fun a ln => max a (m.widthPt 13 400 ln)) 0 + 16
  let h := m.lineBox 13 * ls.size + 8
  let (bx, by0) := if side then (r.x + r.w + 6, r.y + (r.h - min r.h h) / 2)
    else
      (max 4
        (min (r.x + r.w / 2 - min (r.x + r.w / 2) (w / 2)) (p.window.w - min p.window.w (w + 4))),
        r.y + r.h + 4)
  let by0 := if by0 + h + 4 > p.window.h then r.y - min r.y (h + 4) else by0
  let bg := match (th.get .hover).bg with | .default => th.tabActiveBg | c => c
  let bd := match (th.get .hoverBorder).fg with | .default => th.borderLine | c => c
  let fg := match (th.get .hover).fg with | .default => th.editor.fg | c => c
  let box : Array ChromeOp :=
    #[.shadow bx by0 w h (.rgb 0 0 0) 4 8 36, .rect bx by0 w h bg 4, .stroke bx by0 w h bd 1 4]
  box ++ (ls.zipIdx.map fun (ln, i) => .text (bx + 8) (by0 + 4 + i * m.lineBox 13) ln 13 fg)

/-- The lines of the targets file: `name x y w h` in points (names have no spaces) for the targets
`ts` of state `s` (by default its own targets). -/
def lines (s : State) (l : Layout := layout s) (ts : Array (String × PxRect) := targets s l) :
    Array String := Id.run do
  let some p := l.px | return #[]
  -- the cell size and every tile (`#tile col row cols rows x y`), for `mac-drive.sh cell`
  let mut out := #[s!"#cell {p.geom.cellW} {p.geom.cellH} {s.cols} {s.rows}"]
  for t in PxFrame.tiles s (l := l) do
    out := out.push s!"#tile {t.src.x} {t.src.y} {t.src.w} {t.src.h} {t.x} {t.y}"
  return out ++ ts.map fun (n, r) => s!"{n} {r.x} {r.y} {r.w} {r.h}"

end Ideil.UI.PxTargets
