/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.Scene.Workbench
import Ideil.UI.Scene.Search
import Ideil.UI.Scene.Menu
import Ideil.UI.Scene.Hover
import Ideil.UI.Scene.Completion
import Ideil.UI.Scene.Dialog
import Ideil.UI.Scene.Terminal
import Ideil.UI.Scene.Diff
import Ideil.UI.Scene.Split
import Ideil.UI.Scene.Markdown
import Ideil.UI.Paint.Types
import Ideil.UI.Panel

/-!
# The sample scenes of the theme designer

Ten built-in states of the whole app that the theme designer previews and measures. IDEiL builds
them without IO from the defaults of the `State` record. They are the same for each user, frozen in
time (no clock, no pointer, no fades), and independent of the theme.

A scene is built and prepared one time for each (scene, size, UI metrics), and themed with `themed`
(`State.setTheme`). A new theme on a prepared scene gives the same frame as a new preparation.

- `Scene`: the id, title, minimum sizes, region table and builder of a scene.
- `all`: the scenes in `Id` order.
- `regionsOf`: the named regions of a laid-out state (panes, overlays, editor lines), in points in
  the GUI and in cells otherwise. `regionAt?` names a place.
- `refSize`, `refPreview`: the size at which each scene is measured, for each front end, from the
  layout constants of the designer.
- `fits`: all the regions for which a scene exists are shown at a size. The minimum sizes are where
  this starts to be true.
- `notDrawn`: the slots that a front end does not draw, by their position in `ThemeSlot.all`.

This module imports the state and the commands of the reducer. The state of the designer refers to
scenes only through `Ideil/UI/Scene/Id.lean`.

## References

* `docs/design/theme-designer.md`: the scene library, the reference size and the measured minimum
  sizes.
-/

namespace Ideil.UI.Scene

open Ideil.Term

/-- A built-in scene. `build` is pure and independent of the theme. It returns a state that went
through `prepareFrame` with the clock, the pointer, the hover delay, the fades and the caret frozen.
-/
structure Scene where
  /-- Which scene. -/
  id : Id
  /-- The name the designer shows. -/
  title : String
  /-- The smallest GUI window in points, for each axis, at which each region for which the scene
  exists is shown. This uses the app's own layout (`fits`).

  * The width is the width from which the scene fits at each width up to 1440, at a height of 900.
  * The height is the height from which it fits at each height up to 900, at a width of 1440.

  Both use the default cell metrics. -/
  minPt : Nat × Nat
  /-- The same in terminal cells, for each axis, against a 136 × 36 terminal. -/
  minCells : Nat × Nat
  /-- The region names that must be shown so that the scene shows what it is for. -/
  needs : Array String
  /-- The scene at a size. -/
  build : UiMetrics → Size → State

instance : Inhabited Scene :=
  ⟨{ id := .workbench, title := "", minPt := (0, 0), minCells := (0, 0), needs := #[],
     build := Workbench.build }⟩

/-! ## Regions -/

/-- The region name of the panel: its active tab. -/
def panelName (s : State) : String :=
  match s.panel.tab with
  | .build => "build" | .problems => "problems" | .references => "references"
  | .terminal => "terminal" | .search => "search" | .audit => "audit" | .scratch => "scratchpad"
  | .sorries => "sorries"

/-- The named regions of a laid-out state, largest first. Thus the last region that contains a place
is the most specific one (`regionAt?`).

* With pixel chrome, the boxes are in window points: the cards, the panes, the lines of the editor,
  then the overlays. The overlays are the find widget, completion list, hover, quick pick, context
  menu, dialog and notification toast.
* Without it, they are in cells: the panes, the lines of the editor and the same overlays. The
  notification is the message line when it shows a message. -/
def regionsOf (s : State) : Array (Paint.Box × String) := Id.run do
  let l := layout s
  let mut out : Array (Paint.Box × String) := #[]
  -- the editor's lines are named in text tabs only (a diff tab's rows are not lines)
  let lineCount := if s.cur.kind == .text then s.buf.lines.size else 0
  -- the line on each row, by screen row: hidden lines have none
  let editorRows : Array (Nat × Nat) :=
    if s.cur.kind == .text && s.folded then
      (s.viewRows l.text.h).rows.zipIdx.filterMap fun ((line, part), r) =>
        if part == .text then some (line, r) else none
    else (Array.range (min l.text.h (lineCount - min lineCount s.scrollLine))).map fun r =>
      (s.scrollLine + r, r)
  match l.px with
  | some p =>
    let ts := PxFrame.tiles s l
    let pt (r : Rect) : Paint.Box :=
      if r.isEmpty then ⟨0, 0, 0, 0⟩ else let q := PxFrame.rectPt p ts r; ⟨q.x, q.y, q.w, q.h⟩
    let px (r : PxRect) : Paint.Box := ⟨r.x, r.y, r.w, r.h⟩
    let add (b : Paint.Box) (n : String) (out : Array (Paint.Box × String)) :=
      if b.isEmpty then out else out.push (b, n)
    out := add (px p.title) "title bar" out
    out := add (px p.activity) "activity bar" out
    out := add (if l.sidebar.isEmpty then ⟨0, 0, 0, 0⟩ else px p.sidebar) "explorer" out
    out := add (px p.editor) "editor card" out
    out := add (px p.panel) (panelName s) out
    out := add (px p.statusItems) "status bar" out
    out := add (pt l.tabBar) "tab strip" out
    out := add (pt l.breadcrumbs) "breadcrumbs" out
    out := add (pt l.gutter) "gutter" out
    out := add (pt l.text) "editor" out
    out := add (pt l.tabBar2) "other group's tab strip" out
    out := add (pt l.text2) "other group" out
    out := add (pt l.infoview) "infoview" out
    for (line, r) in editorRows do
      out := add (pt ⟨l.text.x, l.text.y + r, l.text.w, 1⟩) s!"editor, line {line + 1}" out
    if let some (_, hs) := PxFind.frame? s l then
      if let some (_, b) := hs[0]? then out := add (px b) "find widget" out
    if let some sg := PxHover.suggestGeo? s l then out := add (px sg.box) "completion list" out
    if let some hg := PxHover.hoverGeo? s l then out := add (px hg.box) "hover" out
    if let some g := PxPick.geo? s l then out := add (px g.box) "quick pick" out
    for b in PxMenu.boxes s l do out := add (px b.box) "context menu" out
    if let some g := PxDialog.geo? s l then out := add (px g.box) "dialog" out
    if let some (b, _) := PxDialog.toast? s then out := add (px b) "notification" out
  | none =>
    let add (r : Rect) (n : String) (out : Array (Paint.Box × String)) :=
      if r.isEmpty then out else out.push (⟨r.x, r.y, r.w, r.h⟩, n)
    out := add l.commandBar "title bar" out
    out := add l.sidebar "explorer" out
    out := add l.panel (panelName s) out
    out := add l.status "status bar" out
    out := add l.message "message line" out
    out := add l.tabBar "tab strip" out
    out := add l.breadcrumbs "breadcrumbs" out
    out := add l.gutter "gutter" out
    out := add l.text "editor" out
    out := add l.tabBar2 "other group's tab strip" out
    out := add l.text2 "other group" out
    out := add l.infoview "infoview" out
    for (line, r) in editorRows do
      out := add ⟨l.text.x, l.text.y + r, l.text.w, 1⟩ s!"editor, line {line + 1}" out
    out := add l.find "find widget" out
    if let some c := s.completion? then out := add (completionRect s l c) "completion list" out
    if let some h := s.hover? then out := add (hoverRect s l h) "hover" out
    if let some (_, g) := s.pickGeo? then out := add g.box "quick pick" out
    if let some (.contextMenu m) := s.overlay then
      out := add (contextMenuRect s m) "context menu" out
    if let some d := s.dialog? then out := add (d.rect s.cols s.rows) "dialog" out
    if !s.message.isEmpty then out := add l.message "notification" out
  return out

/-- The name of the most specific region that contains the place `(x, y)` (points in the GUI, cells
otherwise). -/
def regionAt? (rs : Array (Paint.Box × String)) (x y : Nat) : Option String :=
  (rs.reverse.find? fun (b, _) => b.x ≤ x && x < b.x + b.w && b.y ≤ y && y < b.y + b.h).map (·.2)

/-- The size `sz` as a `w × h` area in its own units (window points, or cells). -/
def Size.area : Size → Nat × Nat
  | .px g => (g.winW, g.winH)
  | .cells c r => (c, r)

/-- The same size with another area (window points, or cells). -/
def Size.withArea (sz : Size) (w h : Nat) : Size :=
  match sz with
  | .px g => .px { g with winW := w, winH := h }
  | .cells .. => .cells w h

/-- The region table of a scene at a size. -/
def Scene.regions (sc : Scene) (m : UiMetrics) (sz : Size) : Array (Paint.Box × String) :=
  regionsOf (sc.build m sz)

/-! ## The scenes -/

/-- The default cell metrics of the GUI (Menlo 12) and DPI at a window size. -/
def defaultGeom (w h : Nat) : PxGeom :=
  { winW := w, winH := h, cellW := 722, cellH := 1800, dpi := 200 }

/-- Each scene, in `Id` order. The minimum sizes are measured with `fits` on the default cell
metrics (`defaultGeom`) and the UI metrics with icons. `LeanTests/ThScenes.lean` checks each one
against the next smaller size. -/
def all : Array Scene := #[
  { id := .workbench, title := "Workbench", minPt := (613, 183), minCells := (100, 13),
    needs := #["explorer", "editor", "infoview", "problems", "status bar"],
    build := Workbench.build },
  { id := .search, title := "Search", minPt := (444, 184), minCells := (12, 13),
    needs := #["editor", "find widget", "search", "quick pick", "status bar"],
    build := Search.build },
  { id := .menu, title := "Context menu", minPt := (439, 101), minCells := (8, 3),
    needs := #["editor", "context menu", "status bar"], build := Menu.build },
  { id := .hover, title := "Hover", minPt := (443, 228), minCells := (11, 9),
    needs := #["editor", "hover", "status bar"], build := Hover.build },
  { id := .completion, title := "Completion", minPt := (443, 426), minCells := (28, 20),
    needs := #["editor", "completion list", "status bar"], build := Completion.build },
  { id := .dialog, title := "Dialog", minPt := (439, 122), minCells := (8, 3),
    needs := #["editor", "dialog", "status bar"], build := Dialog.build },
  { id := .terminal, title := "Terminal", minPt := (444, 183), minCells := (8, 13),
    needs := #["editor", "terminal", "status bar"], build := Terminal.build },
  { id := .diff, title := "Diff", minPt := (439, 101), minCells := (8, 3),
    needs := #["editor", "status bar"], build := Diff.build },
  { id := .split, title := "Split editor", minPt := (660, 117), minCells := (108, 4),
    needs := #["editor", "other group", "notification", "status bar"], build := Split.build },
  { id := .markdown, title := "Markdown", minPt := (439, 101), minCells := (8, 3),
    needs := #["editor", "status bar"], build := Markdown.build }]

/-- The scene with id `i`. -/
def get (i : Id) : Scene := (all.find? (·.id == i)).getD all[0]!

/-! ## The reference size -/

/-- The layout constants of the designer from which the size of the preview comes. These are the
width of the list column in cells, and the rows of the header, the tray and the hint. Also the probe
line under or over the preview. -/
structure DesignerFrame where
  /-- The list column, in cells (with the divider next to it). -/
  listCols : Nat := 40
  /-- The rows of the header (the toolbar and the page pills). -/
  headerRows : Nat := 2
  /-- The rows of the tray (seeds and the ladder). -/
  trayRows : Nat := 4
  /-- The hint row. -/
  hintRows : Nat := 1
  /-- The probe line under the preview. -/
  probeRows : Nat := 1
deriving Repr, BEq

/-- The reference window in which the reference size of the GUI is derived (points). -/
def refWindow : Nat × Nat := (1440, 900)

/-- The reference size of the terminal: the preview of a 136 × 36 terminal. -/
def refCells : Nat × Nat := (96, 28)

/-- The preview rectangle in window points that the layout of the designer gives in the window `g`.
This is the area of the theme editor tab, less the list column on the left and the header, tray,
hint and probe rows. The area is `ThemeEditor.area`: gutter and text, with the side bar shown, no
infoview and no panel. -/
def refPreview (g : PxGeom) (f : DesignerFrame := {}) : PxRect :=
  let host := Build.start #[Build.doc "Sample.lean" ""] true
  let host := Build.atSize host { icons := true } (.px g)
  let s := Build.run host .openThemeEditor
  let l := layout s
  match l.px with
  | none => {}
  | some p =>
    let t := PxFrame.rectPt p (PxFrame.tiles s l) (ThemeEditor.area l)
    let dx := (f.listCols * g.cellW + 99) / 100
    let top := f.headerRows * g.cellH / 100
    let bottom := (f.trayRows + f.hintRows + f.probeRows) * g.cellH / 100
    ⟨t.x + dx, t.y + top, t.w - min t.w dx, t.h - min t.h (top + bottom)⟩

/-- The host cells that the preview rectangle `r` fully covers (columns, rows) in the window `g`. -/
def hostCells (g : PxGeom) (r : PxRect) : Nat × Nat :=
  (r.w * 100 / max g.cellW 1, r.h * 100 / max g.cellH 1)

/-- The size at which each scene is measured:

* In the GUI, this is the preview rectangle that the designer gives in a 1440 × 900 window. `gui` is
  the geometry of the host window, with its cell metrics kept.
* In the terminal and in the GUI drawn in cells, this is 96 × 28 cells. -/
def refSize (gui : Option PxGeom) : Size :=
  match gui with
  | some g =>
    let g := { g with winW := refWindow.1, winH := refWindow.2 }
    let r := refPreview g
    .px { g with winW := r.w, winH := r.h }
  | none => .cells refCells.1 refCells.2

/-- The scene grid: the cells that scene `i`, laid out at `sz`, has (the grid of its own window). -/
def sceneGrid (i : Id) (m : UiMetrics) (sz : Size) : Nat × Nat :=
  let s := (get i).build m sz
  (s.cols, s.rows)

/-- True if each region that the scene must show is shown at `sz`: present, not empty and inside the
window (or the grid). The app places its overlays inside the window, and clips them to the screen of
the terminal. Thus an overlay counts after it is drawn. -/
def Scene.fits (sc : Scene) (m : UiMetrics) (sz : Size) : Bool :=
  let rs := sc.regions m sz
  let (w, h) := sz.area
  sc.needs.all fun n => rs.any fun (b, n') => n' == n && !b.isEmpty && b.inside w h

/-! ## Themes -/

/-- The scene themed: `setTheme` with the color depth `caps` on a built scene. There is no rebuild
and no new lexer pass. -/
def themed (st : State) (sp : ThemeSpec) (caps : Ansi.Caps) : State :=
  { st with caps }.setTheme sp

/-- The slots front end `fe` does not draw, as positions in `ThemeSlot.all`. -/
def notDrawn (fe : ThemeSlot.FrontEnd) : Array Nat :=
  (Array.range ThemeSlot.all.size).filter fun i => !(ThemeSlot.all[i]!).drawnIn fe

end Ideil.UI.Scene
