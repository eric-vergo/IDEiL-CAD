/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.App
import Ideil.UI.KeyMap
import IdeilGui.Render
import IdeilGui.Mouse
import IdeilGui.Menu
import IdeilGui.Keys
import IdeilGui.WebSync
import IdeilGui.CadGpu
import IdeilGui.Ndof.Camera
import Ideil.UI.PxChrome
import IdeilGui.Palette
import Ideil.UI.PxFrame
import Ideil.UI.VM.Hit
import Ideil.UI.PxTargets
import Ideil.UI.Draw.Frame
import IdeilGui.Probe
import IdeilGui.FrameTrace
import Ideil.UI.MathView

/-!
# The GUI frame loop

A thin adapter over the shared loop of the terminal (`Ideil.UI.App`: `applyEvents`, `runCmds`,
`afterTick`, `tickOnce`). Events come from a `Backend` instead of stdin. Frames go through
`IdeilGui.Render` instead of ANSI. The `Platform` is the clipboard, font, panels and web views of
the backend.

One iteration (`step`) is one GUI frame. It has these steps:

1. The event poll of the window system runs first (`Backend.gatherInput`).
2. `readInput` gathers the events of the frame: keys, mouse, menu choices, documents, web events
   and the close button. It changes pixel positions into cells through the hit map of the frame
   (`VM.Hit.Map`).
3. `zoomEvents` takes the zoom keys.
4. The shared loop updates the state, and runs the commands and the engine hooks. It polls the
   hooks every `pollMs` (100 ms, the tick of the terminal).
5. `present` draws the frame, or waits in `Backend.idle` when nothing changed.

The close button becomes `Event.closeRequest`, which the reducer treats like Ctrl-Q. A dirty buffer
asks first, and the loop ends only on `Cmd.quit`. The crash-recovery file comes from the shared
loop (`App.syncRecovery`). It is written 1 s after the last change, and at most 3 s after the
first change not yet copied. Only the terminal also has the signal handler (`Raw.setRecovery`),
which the GUI never installs.

These parts are in the GUI only, and are here:

* zoom: the zoom keys and View menu items are taken before the reducer, and become
  `Platform.setFontSize`, then a resize;
* the window title `name • — IDEiL` (the terminal keeps `State.title`);
* the appearance of the title bar, and the palette of the theme;
* the pointer shape from the pane under the mouse;
* the hover point and tooltip timing of the pixel chrome;
* the named targets of the scripted runs.

## Main definitions

* `run`: the editor in a window of a backend, until quit.
* `step`, `readInput`, `present`: one frame, its events, its drawing.
* `tickPlan`: if a tick draws, waits for input or holds a background frame (pure).
* `liveResize`: a frame drawn from inside a window resize.

## Implementation notes

**Threads.** The loop runs on one Lean thread. A window resize can run inside the event poll at
the start of a step (`Backend.gatherInput`). Examples are the live-resize loop of AppKit, the zoom
animation, and full screen. It can also run inside the idle wait (`Backend.idle`, where AppKit does
a menu item chosen through Accessibility). In both cases, that same thread draws live frames
(`liveResize`, installed with `Backend.setLiveHook`). The live frames lay out the state last drawn
(`liveShown`) at the new size. They keep nothing other than the positions of the web views
(`liveAfter`). The same step then handles the real resize event, and draws its frame at the new
size. This frame paints everything again.

**Pace and idle.** `tickPlan` decides each tick. A frame is drawn only when something changed or
the backend wants one. The refresh interval of the display spaces frames that follow each other
(the `endFrame` of the backend). This gives 120 each second on a 120 Hz display when the view
moves. Else no
frame is drawn, and the loop waits for input in `Backend.idle`. The wait is 16 ms when input is
recent, else `bgIdleMs`.

The event that ends the wait is polled at the start of the next step, so it is drawn in the frame
of that step. An event for a native view (the scroll of a web page) is dispatched without a frame.
An open web tab does not make the wait shorter. The wait runs the main run loop, where WebKit does
its work. Each event that a page sends to Lean (`c/ideil_gui_webview.m`) ends the wait immediately
(`ideil_gui_wake`). Frames for background work alone (engine progress) come at most every
`bgFrameMs`.

## References

* `docs/design/live-resize.md`: the live resize.
* `docs/design/view-models.md`: the per-frame hit map.
* `docs/design/mac-bundle.md`: the start phases that `launchTrace` logs.
* `docs/design/frame-pacing.md`: the frame trace (`IdeilGui.FrameTrace`).
* `docs/design/frame-pacing.md`: the display-rate pace and the poll at the start of the step.
-/

namespace IdeilGui

open Ideil.Core Ideil.Term Ideil.UI

/-- True if a quit dialog is open in `after` (`State.quitDialogOpen`) that was not open in `before`:
none was open, or another one (other lines or buttons). A scroll of the same dialog is no new
one. -/
def quitDialogOpened (before after : State) : Bool :=
  after.quitDialogOpen && (!before.quitDialogOpen ||
    (before.dialog?.map fun d => (d.body, d.buttons.map (·.1))) !=
      (after.dialog?.map fun d => (d.body, d.buttons.map (·.1))))

/-- The default font size in points: the Menlo 12 of VS Code (line height 18). Zoom changes it in
steps of 1 point. -/
def defaultFontPx : Nat := editorFontPt
/-- The smallest zoomed font size, in points. -/
def minFontPx : Nat := 6
/-- The largest zoomed font size, in points. -/
def maxFontPx : Nat := 40

/-- The font size after zoom command `c` at `px`. The result is `none` for other commands. -/
def zoomPx (c : Command) (px : Nat) : Option Nat :=
  match c with
  | .zoomIn => some (min maxFontPx (px + 1))
  | .zoomOut => some (max minFontPx (px - 1))
  | .zoomReset => some defaultFontPx
  | _ => none

/-- The window title: `name • — IDEiL` (`•` when the active tab is dirty). -/
def guiTitle (s : State) : String :=
  s!"{s.cur.tabName}{if s.doc.dirty then " •" else ""} — IDEiL"

/-- The pointer shape over screen cell (`col`, `row`). `pt?` is the window point of the pointer, for
the pixel status bar. The shapes are these:

* a hand over menus, quick-pick rows, buttons, links and tabs;
* the I-beam over text;
* resize arrows over the pane borders and the panel header. -/
def shapeAt (s : State) (col row : Nat) (pt? : Option (Nat × Nat) := none) : CursorShape :=
  -- An open context menu.
  if (match s.overlay with | some (.contextMenu m) => m.rect.contains col row | _ => false) then
    .pointingHand else
  match s.pickPointer? col row with  -- the quick pick's rows
  | some h => if h then .pointingHand else .default
  | none =>
  -- dialog buttons, [×], popups, find bar buttons
  if let some h := s.overlayPointer? col row then (if h then .pointingHand else .default) else
  -- the form of an operation: the I-beam over its texts
  if let some t := pt?.bind fun (x, y) => PxForm.overText? s x y then
    (if t then .ibeam else .default) else
  -- scrollbar thumbs, gutter marks, ‹ ›, panel header buttons
  if let some h := s.barsPointer? col row then (if h then .pointingHand else .default) else
  if ThemeEditor.clickable s col row then .pointingHand else
  if Welcome.clickable s col row then .pointingHand else  -- the Welcome rows and their ×
  if Library.clickable s col row then .pointingHand else  -- the Library page's buttons
  -- an image tab's toolbar
  if let some btn := s.imagePointer? col row then (if btn then .pointingHand else .default) else
  -- a Markdown preview's toolbar, headings and links
  if let some h := s.mdPointer? col row then (if h then .pointingHand else .default) else
  if let some h := s.cadPointer? col row then (if h then .pointingHand else .default) else
  -- The pane under the cell: the wide border hits, the panel header's resize, the command bar's
  -- targets.
  match s.hitAt col row with
  | some .text | some .findBar => .ibeam
  | some .sidebarBorder | some .infoBorder => .resizeEW
  | some .panelHeader =>
      if (RunChrome.panelButtonAt s (layout s) col).isSome then .pointingHand else .resizeNS
  | some .breadcrumbs => .pointingHand
  -- the status items; with pixel chrome, found by the pointer's point
  | some .status =>
      if (RunChrome.statusHitM s { kind := .drag, col, row, pt := pt? }).isSome then
      .pointingHand else .default
  | some .commandBar => if ((layout s).barHit? col row).isSome then .pointingHand else .default
  | some .tabBar => .pointingHand
  | some .splitBorder => .resizeEW  -- between the two editor groups
  | some .text2 => .ibeam
  | some .tabBar2 | some .breadcrumbs2 => .pointingHand
  | some .infoview =>
      if RunInfoview.clickable s col row || RunChrome.infoClickable s col row then
      .pointingHand else .default
  -- the panel's button row and the scratch rows
  | some .panel =>
      if RunChrome.panelRowButton s col row || s.scratchClickable col row then .pointingHand else
      .default
  -- the outline in the side bar
  | some .sidebar =>
      if (Chrome.outlineRect s (layout s)).contains col row then .pointingHand else .default
  | _ => .default

/-- The backend's side of the shared loop. The reducer's `Cmd.setTitle` (`State.title`, the
terminal's format) is not used: `present` sets `guiTitle`. -/
def platformOf (b : Backend) : Platform where
  setClipboard := b.setClipboard
  getClipboard := b.getClipboard
  setFontSize px := do
    discard <| b.setFontSize px
    return some (← b.size)
  -- The native panel; without dialogs, the reducer's path prompt.
  pickPath k dir := do
    -- there is no native save panel: the export's path is typed in the path prompt
    if !(← b.hasDialogs) || k == .themeExport then return .unsupported
    match ← b.pickPath (k == .folder) dir.toString with
    | some p => return if p.isEmpty then .cancelled else .picked p
    | none => return .cancelled
  -- Web tabs (`front` raises a detached tab's window).
  webTabGo := some fun id v => if v == "front" then b.webViewDetach id "" "" else b.webViewGo id v
  webTabEval := some fun id tag js => b.webViewEval id tag js

/-- Documents sent to the running app, each with `true` for a folder. If no folder is open and none
is among them, the project of the first file (or its folder, `Tree.rootOfDir`) first becomes the
workspace. This is as for a file picked in the native panel. -/
def openPathsOf (root : System.FilePath) (ps : Array String) :
    IO (Array (System.FilePath × Bool)) := do
  let mut out : Array (System.FilePath × Bool) := #[]
  for p in ps do
    let fp : System.FilePath := p
    if ← fp.pathExists then out := out.push (fp, ← fp.isDir)
  if root.toString.isEmpty && !out.any (·.2) then
    if let some (f, _) := out[0]? then
      out := #[(← Ideil.Project.Tree.rootOfDir (f.parent.getD "/"), true)] ++ out
  return out

/-- The events of a `kind\tid\targ` line of `Backend.webViewPoll`. `key` (an IDEiL key that the
focused page left, packed as in `IdeilGui.Keys`) becomes that key. The rest become
`AppMsg.webEvent kind id arg`. -/
def webTabEventsOf (l : String) : Array Event :=
  match l.splitOn "\t" with
  | ["key", _, n] => Keys.decodeEvents #[(n.toNat?.getD 0).toUInt32]
  | k :: i :: rest => #[.app (.webEvent k (i.toNat?.getD 0) ("\t".intercalate rest))]
  | _ => #[]

/-- The width table of the UI font from the backend (`UiMetrics.faceKeys`). It also tells if the
icons and the logo are there, and if the drawn file icons are stored. They are read and stored the
first time (`IdeilGui.FileIconStore.load`). -/
def uiMetricsOf (b : Backend) : IO UiMetrics := do
  let cs := String.ofList UiMetrics.chars.toList
  let mut faces := #[]
  for (size, wt) in UiMetrics.faceKeys do
    faces := faces.push (UiMetrics.faceOf size wt (← b.uiAdvances cs size wt))
  let fileIcons ← if (← FileIconStore.stored.get).1.isEmpty then
      FileIconStore.load b (← b.fileIconsPath) else pure true
  return { faces, icons := ← b.iconsAvailable, logo := ← b.logoPath, fileIcons }

/-- With pixel chrome, `State.pxGeom` follows the window (points), the cell and the DPI scale. The
width table is measured again when the scale changes. A new cell height brings each part-row
position below it immediately (`State.normRowSubs`). Thus the events of the step see what the next
frame draws. A window that comes back to the front asks for every input of the followed tab's check
to be looked at again (`State.noteWindowFocus`). -/
def pxSync (b : Backend) (sh : Shell) : IO Shell := do
  if !b.pixelChrome then return sh
  let (w, h) ← b.windowPt
  let (cw, ch) := cellOf (← b.fontMetrics)
  let dpi := max 1 (← b.dpiScale)
  let g : PxGeom :=
    { winW := w, winH := h, cellW := cw * 10000 / dpi, cellH := ch * 10000 / dpi, dpi,
      statusH := statusBarPt, titleInset := ← b.titleInset, focused := ← b.windowFocused,
      fontPt := sh.fontPx, monoBase := (← b.monoBase) * 100 / dpi }
  if sh.st.pxGeom == some g then return sh
  let um ←
    if sh.st.pxGeom.map (·.dpi) == some dpi && !sh.st.uiMetrics.faces.isEmpty then
    pure sh.st.uiMetrics else uiMetricsOf b
  -- the window back in front: every input of the followed tab's check is looked at again
  let st := { (sh.st.noteWindowFocus (sh.st.pxGeom.map (·.focused)) g.focused) with
              pxGeom := some g, uiMetrics := um }
  let st := if sh.st.pxGeom.map (·.cellH) == some g.cellH then st else st.normRowSubs
  return { sh with st, needFrame := true }

/-- A mouse event in window points, as the grid cell for which it stands in the composed layout.
This uses the hit map `h` of the frame (`VM.Hit.Map.cellAt?`). A press in a gap between the cards
lands outside the grid. Events without a point (scripted cells, the terminal) are kept. -/
def remapMouse (h : VM.Hit.Map) (m : Ideil.Term.Mouse) : Ideil.Term.Mouse :=
  match m.pt, h.s.pxGeom with
  | some (x, y), some _ =>
    let strict := m.kind == .press || m.kind == .wheelUp || m.kind == .wheelDown
    match h.cellAt? x y strict with
    | some (c, r) => { m with col := c, row := r, frac := h.frac x c r,
                              nextRow := h.nextRow x y strict }
    | none => { m with col := h.s.cols, row := h.s.rows }
  | _, _ => m

/-- A left press on a pixel action, as its event (`VM.Hit.Map.actionAt?`). These are the split and
`…` of the tab strips, the chevron of the find widget, the activity bar, and the side bar title
actions. -/
def pixelAction (h : VM.Hit.Map) (m : Ideil.Term.Mouse) : Option Event := do
  if m.kind != .press || m.button != .left then none
  let (x, y) ← m.pt
  match ← h.actionAt? x y with
  | .cmd c => return .app (.command c)
  | .rightCell c r => return .mouse { m with button := .right, col := c, row := r }
  | .pressCell c r => return .mouse { m with col := c, row := r }
  | .pressPt a b => return .mouse (remapMouse h { m with pt := some (a, b) })

/-- Set when a scripted right press that `legacyCell` shifted opened the overlay that is now open (a
context menu at that cell). The cells of the overlay are also shifted when it stays open. -/
initialize legacyAnchor : IO.Ref Bool ← IO.mkRef false

/-- A scripted cell (no point, no target) names a cell of the older cell layout. That layout had no
tab strip with one document. Now the strip always shows (`LayoutPrefs.tabsAlways`), so the rows of
the editor column under it are one lower. Thus such a cell moves down one row. The scripts and the
cell tests that use them stay valid. -/
def legacyCell (st : State) (m : Ideil.Term.Mouse) (anchoredShifted : Bool := false) :
    Ideil.Term.Mouse :=
  if st.pxGeom.isNone || m.pt.isSome || !m.target.isEmpty then m else
  -- an overlay a shifted press opened (a context menu at that cell) is one row lower too; other
  -- overlays (the pick under the bar, dialogs) and modes keep their own cells
  if st.overlay.isSome || st.mode != .normal then
    if anchoredShifted then { m with row := m.row + 1 } else m else
  let l := layout st
  let legacy := layout { st with pxGeom := none }
  if !legacy.tabBar.isEmpty || l.tabBar.isEmpty then m else
  let x0 := l.tabBar.x
  let x1 := l.tabBar.x + l.tabBar.w
  let y0 := l.tabBar.y
  let y1 := legacy.gutter.y + legacy.gutter.h
  if x0 ≤ m.col && m.col < x1 && y0 ≤ m.row && m.row < y1 then { m with row := m.row + 1 } else m

/-- A scripted target with an offset, `<name> by <dx> <dy>` (`IdeilGui.Script`:
`mouse drag @sash:sidebar by 56 0`), as the name and the offset in points from its center. A
target without one has offset `(0, 0)`. -/
def targetOffset (t : String) : String × Int × Int :=
  match t.splitOn " by " with
  | [n, d] =>
    match (d.splitOn " ").map fun s => match s.toList with
        | '-' :: ds => (String.ofList ds).toNat?.map fun k => -(k : Int)
        | _ => s.toNat?.map Int.ofNat with
    | [some dx, some dy] => (n, dx, dy)
    | _ => (t, 0, 0)
  | _ => (t, 0, 0)

/-- The place of a scripted target `cad:<x>,<y>,<z>`: where the picture of the CAD view on screen
shows that point of the solid, as a rectangle of one point. -/
def cadSpot? (st : State) (name : String) : Option PxRect := do
  if !name.startsWith "cad:" then none
  let [x, y, z] ← ((name.drop 4).toString.splitOn ",").mapM Cad.plainNumber? | none
  let st := if st.cur.kind.isCad then st else st.swapped
  if !st.cur.kind.isCad then none
  let g ← RunCad.geom? (layout st) st.cur.cad
  let (u, v) := st.cur.cad.camera.project ⟨x, y, z⟩
  let (a, b) := g.ofView u v
  if a < 0 || b < 0 then none
  let whole (t : Float) : Nat := (t + 0.5).floor.toUInt64.toNat
  return { x := whole a, y := whole b, w := 0, h := 0 }

/-- Scripted mouse events at a named target (`Mouse.target`, `PxTargets`) get a point and a cell.
The point is the center of the target, moved by the offset of the target (`targetOffset`). The cell
is the cell for which the point stands. The names not found are returned, and their events dropped.
Motion to a target also moves `hoverPt`. The hit map of `st` is built on the first named target. -/
def resolveTargets (st : State) (evs : Array Event) (anchoredShifted : Bool := false) :
    Array Event × Array String :=
  let h := Thunk.mk fun _ => VM.Hit.Map.of st
  evs.foldl (init := (#[], #[])) fun (out, bad) e =>
    match e with
    | .mouse m =>
      if m.target.isEmpty then (out.push (.mouse (legacyCell st m anchoredShifted)), bad) else
      let (name, dx, dy) := targetOffset m.target
      match (h.get.find? name).orElse fun _ => cadSpot? st name with
      | some r =>
        let (cx, cy) := r.centre
        let pt := ((cx + dx).toNat, (cy + dy).toNat)
        let m := remapMouse h.get { m with pt := some pt }
        (out.push ((pixelAction h.get m).getD (.mouse m)), bad)
      -- a release whose target went with the press (a tab's close button) is dropped
      | none => if m.kind == .release then (out, bad) else (out, bad.push m.target)
    | _ => (out.push e, bad)

/-- The pointer events that the GUI shell handles in points, taken from the events, and their effect
on the state. These are the scrollbar thumb of the tab strip, and the sliders over a popup, a page
or a section. They are also the twisties of the search tree, the scroll range of the hover, and the
close buttons of the toasts. -/
def pxEvents (st : State) (ms : Array Ideil.Term.Mouse) : State × Array Ideil.Term.Mouse :=
  let (st, ms) := PxTabs.thumbEvents st ms
  let (st, ms) := PxScroll.overlayEvents st ms
  let (st, ms) := PxPanelList.twistieEvents st ms
  let (st, ms) := PxHover.wheelEvents st ms
  PxDialog.toastEvents st ms

/-- The point pass of the GUI shell as one step (`pxEvents`), the one that the shell runs and the
stub tests drive. The result has these parts:

* the full state that it returns;
* the events that it leaves for the reducer;
* if it changed anything, which asks for a frame.

It changed something if it took an event, or if its state is not the exact state it got. Each step
gives back the state that it got when an event is not its own. The shell keeps the full returned
state, so each field that a step changes gets to the reducer and the frame. There is no list of
fields to keep up to date. -/
def pxPass (st : State) (ms : Array Ideil.Term.Mouse) : State × Array Ideil.Term.Mouse × Bool :=
  let (st', ms') := pxEvents st ms
  (st', ms', ms'.size != ms.size || !Ideil.Core.samePtr st st')

/-- Scripted mouse events at `@text:<s>` (a cell that shows `s` in the last frame:
`Probe.findText?`) or `@chrome:<s>` (a pixel chrome label: `Probe.findChrome?`) get that cell. With
pixel chrome, they also get its point, so `legacyCell` does not shift it. If IDEiL does not find
it, the target is kept, and `resolveTargets` reports it. -/
def textTargets (st : State) (evs : Array Event) : IO (Array Event) := do
  if !(evs.any fun e => match e with
      | .mouse m => m.target.startsWith "text:" || m.target.startsWith "chrome:"
      | _ => false) then
    return evs
  let some scr ← Probe.lastScreen.get | return evs
  let h := VM.Hit.Map.of st
  return evs.map fun e => match e with
    | .mouse m =>
      if m.target.startsWith "text:" then
        -- `text:<s>@<target>`: only cells whose point lies in that named target (e.g.
        -- `@tile:infoview`)
        let within (r : PxRect) (cr : Nat × Nat) : Bool := match h.l.px with
          | some (p : PxLayout) =>
              let (x, y) := p.cellPt h.tiles cr.1 cr.2; r.contains (x + 1) (y + 1)
          | none => true
        let (t, inside) : String × Option (Nat × Nat → Bool) :=
          match ((m.target.drop 5).toString.splitOn "@") with
          | [t, n] => (t, (h.find? n).map within)
          | _ => ((m.target.drop 5).toString, none)
        match Probe.findText? scr t (inside.getD fun _ => true) with
        | some (c, r) =>
          let pt := h.l.px.map fun (p : PxLayout) =>
            let (x, y) := p.cellPt h.tiles c r
            (x + p.geom.cellW / 200, y + p.geom.cellH / 200)
          .mouse { m with target := "", col := c, row := r, pt }
        | none => e
      else if m.target.startsWith "chrome:" then
        match Probe.findChrome? scr (m.target.drop 7).toString with
        | some (x, y) => .mouse (remapMouse h { m with target := "", pt := some (x, y) })
        | none => e
      else e
    | _ => e

/-- The events of a script with the timed drags of a `stroke` step joined, as a stroke that fits
into one frame comes from the native view (`Mouse.joinTimed`). -/
def joinStrokes (evs : Array Event) : Array Event :=
  if !evs.any fun | .mouse m => m.kind == .drag && m.timeMs != 0 | _ => false then evs else
  evs.foldl (init := #[]) fun out e =>
    match out.back?, e with
    | some (.mouse p), .mouse m => out.pop ++ (IdeilGui.Mouse.joinTimed #[p, m]).map Event.mouse
    | _, _ => out.push e

/-- The events of one frame:

* a resize when the cell grid changed;
* keys;
* mouse: pixel positions as cells, pixel actions as their commands, scripted targets resolved;
* menu-bar choices, documents sent to the app, web tab events, and the close button;
* the updates of the shell itself: the geometry, the hover point and its fades, rendered formulas.

Pointer motion gets to the reducer one time for each new cell, and each time where
`State.finePointer` holds (`Mouse.dedupMotion`). A scroll event without a distance goes only there
(`Mouse.dropBare`). -/
def readInput (b : Backend) (sh : Shell) : IO (Shell × Array Event) := do
  let sh ← pxSync b sh  -- first: the grid follows from the geometry
  -- With pixel chrome the grid is the one the point layout derives from the window's points.
  let (cols, rows) ← match sh.st.pxGeom with
    | some g => pure (PxFrame.gridFor sh.st g)
    | none => b.size
  let mut evs : Array Event := #[]
  if cols != sh.st.cols || rows != sh.st.rows then evs := evs.push (.resize cols rows)
  let fine := sh.st.finePointer
  let (ms, lastMotion) :=
    IdeilGui.Mouse.dedupMotion sh.lastMotion (IdeilGui.Mouse.dropBare (← b.pollMouse) fine) fine
  -- The tab strip's scrollbar thumb, dragged in points, and the toasts' close buttons: their
  -- events never reach the reducer.
  let (st1, ms, moved) := if sh.st.pxGeom.isSome then pxPass sh.st ms else (sh.st, ms, false)
  let sh := { sh with st := st1, needFrame := sh.needFrame || moved }
  -- The points as cells, a press on a pixel action (the tab strips' split / more) as its
  -- command: one hit map for the frame's pointer events.
  let (actEvs, ms) := if ms.isEmpty then (#[], ms) else
    let h := VM.Hit.Map.of sh.st
    (ms.map (remapMouse h)).foldl (init := (#[], #[])) fun (a, k) m =>
      match pixelAction h m with | some e => (a.push e, k) | none => (a, k.push m)
  -- Undo what the dead key Alt-` leaves pending (`Keys.undoDeadGrave`).
  let (deadGraveAt, keys) := Keys.undoDeadGrave sh.deadGraveAt (← IO.monoMsNow) (← b.pollInput)
  -- Scripted `@name` steps; cell steps (`legacyCell`): a shifted right press that opened a menu
  -- keeps shifting the menu's cells while it is open.
  if sh.st.overlay.isNone then legacyAnchor.set false
  let anch ← legacyAnchor.get
  -- A scripted `@tab:<name>` off the scrolled strip is scrolled into view first.
  let sh := { sh with st := keys.foldl (init := sh.st) fun st (e : Ideil.Term.Event) => match e with
    | .mouse m => if m.target.startsWith "tab" then st.revealTabTarget m.target else st
    | _ => st }
  let keys ← textTargets sh.st keys  -- `@text:` / `@chrome:`
  let (keys, named) := resolveTargets sh.st keys anch
  let keys := joinStrokes keys
  -- A scripted press / drag / release at `@tabs.thumb` (points) drags the thumb too.
  let (st2, keys, moved2) := if sh.st.pxGeom.isNone then (sh.st, keys, false) else
    keys.foldl (init := (sh.st, #[], false)) fun (st, out, mv) e => match e with
      | .mouse m => if m.pt.isNone then (st, out.push e, mv) else
        let (st', kept, mv') := pxPass st #[m]
        (st', out ++ kept.map Event.mouse, mv || mv')
      | e => (st, out.push e, mv)
  let sh := { sh with st := st2, needFrame := sh.needFrame || moved2 }
  if sh.st.overlay.isNone && keys.any (fun e => match e with
      | .mouse m => m.kind == .press && m.button == .right && m.pt.isNone && m.target.isEmpty &&
          (legacyCell sh.st m).row != m.row
      | _ => false) then legacyAnchor.set true
  -- a script naming a target the frame does not have fails (gui-drive then reports its exit code)
  if let some n := named[0]? then throw (IO.userError s!"ideil-gui script: no target '{n}'")
  -- The pointer for the pixel chrome's hover states (a frame only when the chrome changes); a
  -- scripted move to a target moves it too, and it stays when the backend has none.
  let movedTo := keys.foldl (init := none) fun a e => match e with
    -- A scripted press / release at a point hovers there first, as a real pointer does: the
    -- pixel widgets act on the hovered item.
    | .mouse m =>
        if m.pt.isSome && (!m.target.isEmpty || m.kind == .press || m.kind == .release) then
        m.pt else a
    | _ => a
  let sh ← if sh.st.pxGeom.isNone then pure sh else do
    -- The window moved away from under a still pointer: no hover.
    let left ← b.pointerLeft
    let known ← b.pointerPt
    let pt := if left && movedTo.isNone then none else
      (movedTo.orElse fun _ => none) <|> known <|> sh.st.hoverPt
    -- The scripted point becomes the backend's last known one, which otherwise would put the
    -- hover back at an older real pointer point in the next frame (a foreground run).
    if movedTo.isSome then b.setPointerPt movedTo
    if pt == sh.st.hoverPt then pure sh else
    -- A move restarts the tooltips' hover delay.
    let st' := { sh.st with hoverPt := pt, hoverSince := sh.st.nowMs, tooltipShown := false }
    -- A scrollbar slider no longer shown starts fading out.
    let now := sh.st.nowMs
    let shownNow := PxScroll.shownPanes st'
    let gone := (PxScroll.shownPanes sh.st).filter (!shownNow.contains ·)
    let st' :=
      { st' with sliderFades :=
          (st'.sliderFades.filter fun (q, _) => !shownNow.contains q && !gone.contains q) ++
          gone.map (·, now) }
    -- The tab strip's scrollbar fades out too.
    let st' := match PxTabs.barShown sh.st, PxTabs.barShown st' with
      | some k, none => { st' with tabBarFade? := some (k, now) }
      | _, some _ => { st' with tabBarFade? := none }
      | _, _ => st'
    pure { sh with st := st', needFrame := sh.needFrame || PxChrome.ops st' != PxChrome.ops sh.st }
  evs := evs ++ keys ++ ms.map Event.mouse ++ actEvs
  -- A key or a press hides the tooltip until the pointer moves again (as VS Code's hovers do).
  let active := (keys ++ ms.map Event.mouse ++ actEvs).any fun e => match e with
    | .mouse m => m.kind == .press | .key .. => true | .app _ => true | _ => false
  let sh :=
    if active && sh.st.pxGeom.isSome then
      { sh with
        st := { sh.st with hoverSince := sh.st.nowMs + 1_000_000_000, tooltipShown := true } }
    else sh
  -- Menu-bar choices, as `AppMsg.command` (the reducer closes modes first); a choice taken from
  -- its key equivalent comes back as that key (`Menu.eventOf`).
  evs := evs ++ (← b.pollMenu).filterMap Menu.eventOf
  -- Documents sent to the running app (`open -a IDEiL x`).
  let opened ← b.pollOpen
  if !opened.isEmpty then
    let ps ← openPathsOf sh.st.tree.root opened
    if !ps.isEmpty then evs := evs.push (.app (.openPaths ps))
  evs := evs ++ (← b.webViewPoll).flatMap webTabEventsOf
  if ← b.shouldClose then evs := evs.push .closeRequest
  return ({ sh with lastMotion, deadGraveAt }, evs)

/-- True if `th` is a light theme: its editor (active tab) background is bright. -/
def themeIsLight (th : Theme) : Bool :=
  match th.tabActiveBg with
  | .rgb r g b => r.toNat * 299 + g.toNat * 587 + b.toNat * 114 > 128000
  | .std 7 | .bright 7 => true
  | _ => false

/-- The shortest time between two frames drawn for background work alone (2 Hz), after no input came
for `bgQuietMs`, in ms. -/
def bgFrameMs : Nat := 500
/-- The longest idle wait when input is not recent (the cadence of the engine poll then), in ms. -/
def bgIdleMs : Nat := 200
/-- How long without input before frames for background work alone are spaced by `bgFrameMs`, in
ms. -/
def bgQuietMs : Nat := 300

/-- What `present` does in a tick (`tickPlan`). -/
inductive Tick where
  /-- Draw the frame now. -/
  | draw
  /-- Nothing to draw: wait up to `ms` for input (`Backend.idle`). The next step polls it. -/
  | idle (ms : Nat)
  /-- A frame that only background work wants, held back: wait up to `ms` (input ends the wait
  early), then draw it. -/
  | hold (ms : Nat)
deriving BEq, Repr

/-- What `tickPlan` decides from. -/
structure TickIn where
  /-- True if something drawn changed (`Shell.needFrame`). -/
  needFrame : Bool
  /-- True if a timed change is due: a stacked toast expired, or the pointer rested for the tooltip.
  -/
  due : Bool := false
  /-- True if a frame was drawn before (`Shell.prev`). The first frame is always drawn. -/
  drawn : Bool := true
  /-- The backend wants a frame (`Backend.frameWanted`: a running script). -/
  wanted : Bool := false
  /-- A scrollbar slider or the scrollbar of the tab strip fades out, or a smooth scroll eases. -/
  fading : Bool := false
  /-- True if an engine answer changed what the infoview shows (`Shell.answerFrame`). It answers the
  move of the user, so it is drawn immediately. -/
  answer : Bool := false
  /-- The last frame left work that only a drawn frame finishes (`Shell.framePending`: the mask of a
  formula filled in the background). The screen comparison cannot see it. -/
  pending : Bool := false
  /-- The time now, in ms of the monotonic clock. -/
  now : Nat
  /-- Short idle waits until then (`Shell.activeUntil`, 500 ms after the last drawn frame). -/
  activeUntil : Nat := 0
  /-- The last input's time (`Shell.inputAt`). -/
  inputAt : Nat := 0
  /-- The last drawn frame's time (`Shell.frameAt`). -/
  frameAt : Nat := 0

/-- The pacing decision of one tick, pure. These are the rules:

* No frame when nothing changed, nothing is due and the backend wants none. The loop then waits for
  input. The wait is 16 ms when input is recent (in the last second, and a frame drawn in the last
  500 ms), else `bgIdleMs`.
* A frame that only background work wants is held until `bgFrameMs` after the last one. Such a
  frame has no input for `bgQuietMs`, nothing that fades or is due, and no engine answer that
  changed the goals.
* Else the frame is drawn now.

The backend spaces frames that follow each other by the refresh interval of the display
(`Backend.endFrame`). Thus a moving view draws at the rate of the display, and a still one draws
nothing. -/
def tickPlan (i : TickIn) : Tick :=
  if !i.needFrame && !i.due && i.drawn && !i.wanted then
    .idle (if i.now < i.activeUntil && i.now < i.inputAt + 1000 then 16 else bgIdleMs)
  else if i.drawn && !i.due && !i.wanted && !i.fading && !i.answer &&
      i.now ≥ i.inputAt + bgQuietMs && i.now < i.frameAt + bgFrameMs then
    .hold (i.frameAt + bgFrameMs - i.now)
  else .draw

/-- The pacing flags of `i` that ask for a frame, for the `why` field of the frame trace. -/
def traceFlags (i : TickIn) : Array String :=
  #[("first", !i.drawn), ("due", i.due), ("fade", i.fading), ("want", i.wanted),
    ("answer", i.answer)].filterMap fun (n, b) => if b then some n else none

/-- True if a frame that `i` asked for comes from background work alone. Such a frame can stay
undrawn when its screen is the one shown (`sameScreen`). The screen is the cells, the chrome and
pixel ops, the images, the tiles, the cursor, the web views and the count of the formulas. These
must all be true:

* a frame was drawn before;
* nothing is due, fades, is wanted by the backend, answers a move, or is pending. Pending work is
  work that only a drawn frame finishes: the frame that draws a background mask stores it.
* no input came for `bgQuietMs`.

Each other producer of a later frame does one of two things. It changes the state from which the
screen is made, so an unchanged screen is a frame with nothing new. Or it forgets the shown frame
(`Shell.prev`: a resize, a zoom, a native dialog, a change of a web view), which is always drawn. -/
def sameShown (i : TickIn) : Bool :=
  i.drawn && !i.due && !i.wanted && !i.fading && !i.answer && !i.pending &&
    i.now ≥ i.inputAt + bgQuietMs

/-- The frame of `st` as `present` draws it: the frame of the window (`Draw.frame`). It has the
cells, and with pixel chrome, the composed window with the embedded preview of the theme designer.
It also has the tooltip after the pointer rested. -/
def screenOf (st : State) (l : Layout := layout st) : Screen := Draw.frame st l

/-- The shell last drawn, when the event poll of the step or the idle wait runs (a live frame lays
it out again). -/
initialize liveShown : IO.Ref (Option Shell) ← IO.mkRef none
/-- The next step polls the events of the window system. This occurs after a drawn frame, a held
background frame, or an idle wait that an event ended. An idle wait that timed out saw an empty
queue. Thus the step after it skips the poll, and an idle editor makes no extra trip to the main
thread. An event that comes after the timeout ends the next wait immediately. -/
initialize pollDue : IO.Ref Bool ← IO.mkRef true
/-- Set by a live frame: the web views as it left them (the loop's next frame starts from them and
repaints everything). -/
initialize liveAfter : IO.Ref (Option WebSync) ← IO.mkRef none

/-- Draws the frame when `tickPlan` says so. That is, something changed (`needFrame`, as in the
terminal), or a timed change is due (a toast that expires, the tooltip delay). The frame is also
drawn when the backend wants one (the stub, a running script). Unchanged cells are not drawn again.
Before the frame, it sets the title, the appearance, the palette and the pointer shape, when they
changed.

Else there is no frame at all, and `Backend.idle` waits for input (the events of a web page end the
wait early). The `gatherInput` of the next step polls what woke it. The frame of that step draws it,
if it changed anything. -/
def present (b : Backend) (sh : Shell) : IO Shell := do
  let now ← IO.monoMsNow
  -- A stacked toast that expired takes one frame (checked every tick, no frame otherwise).
  let expired := sh.st.pxGeom.isSome && PxDialog.toastExpired sh.st sh.st.nowMs
  -- The pointer rested for the tooltip delay: one frame (the tooltip, if a control is there).
  let expired := expired || (sh.st.pxGeom.isSome && sh.st.hoverPt.isSome && !sh.st.tooltipShown &&
    sh.st.nowMs ≥ sh.st.hoverSince + PxTargets.tooltipDelay)
  let plan0 : TickIn :=
    { needFrame := sh.needFrame, due := expired, drawn := sh.prev.isSome,
      wanted := ← b.frameWanted, fading := !sh.st.sliderFades.isEmpty || sh.st.tabBarFade?.isSome ||
        sh.st.smooth.active, answer := sh.answerFrame, pending := sh.framePending,
      now, activeUntil := sh.activeUntil, inputAt := sh.inputAt, frameAt := sh.frameAt }
  let plan := tickPlan plan0
  match plan with
  | .idle ms | .hold ms =>
    -- The short idle waits only while input is recent: a frame drawn for background work alone,
    -- or an open web tab, does not keep the loop at 60 wakeups a second (the wait itself serves
    -- WebKit's run loop, and a page's events wake it). A held background frame (the engine's
    -- progress at 2 Hz; its messages are still applied as they come) stays wanted.
    -- The wait runs the run loop, where AppKit performs a menu item chosen through
    -- Accessibility and animates a zoom: a resize there draws the shown state live, as in the poll.
    if sh.prev.isSome then liveShown.set (some sh)
    let woke ← b.idle ms
    liveShown.set none
    FrameTrace.noteWake woke ms  -- the frame trace's wake time
    pollDue.set (woke || (← liveAfter.get).isSome || plan matches .hold _)
    return sh
  | .draw => pollDue.set true
  let mut sh := { sh with activeUntil := now + 500, frameAt := now, answerFrame := false }
  -- With pixel chrome: the tab strips' scroll as shown (the active tab revealed from there), the
  -- panes' sizes in points,
  if sh.st.pxGeom.isSome then sh := { sh with st := sh.st.syncTabScroll.syncPanePts }
  -- and the stacked toasts.
  if sh.st.pxGeom.isSome then sh := { sh with st := PxDialog.noteMessage sh.st }
  let t := Ideil.Term.Screen.safeText (guiTitle sh.st)  -- a file name's markers
  if t != sh.shownTitle then
    b.setTitle t
    sh := { sh with shownTitle := t }
  -- The title bar follows the theme (Light+ gets the light title bar).
  let light := themeIsLight sh.st.theme
  if sh.shownLight != some light then
    b.setAppearance light
    Probe.lastAppearance.set (some light)
    sh := { sh with shownLight := some light }
  -- The backend's palette (clear colour, cursor, default colours, ANSI) from the theme.
  let pal := Palette.ofTheme sh.st.theme
  if sh.shownPalette != pal then
    b.setPalette pal
    sh := { sh with shownPalette := pal }
  -- the frame's hit map (its layout and named targets serve the whole frame)
  let h := VM.Hit.Map.of sh.st
  let ptr ← match sh.st.pxGeom, ← b.pointerPt with  -- with pixel chrome, the cell under the point
    | some _, some (x, y) => pure ((h.cellAt? x y true).getD (sh.st.cols, sh.st.rows) |> some)
    | _, _ => b.pointer
  if let some (c, r) := ptr then
    let shape := shapeAt sh.st c r (← b.pointerPt)
    if shape.code.toNat != sh.pointerShape then
      b.setCursorShape shape
      sh := { sh with pointerShape := shape.code.toNat }
  -- the CAD views that the 3D pass draws, drawn before the frame that shows them, and what the
  -- pass did noted in their state (`IdeilGui.CadGpu`)
  sh := { sh with st := ← CadGpu.run b sh.st h.l }
  let mut scr := screenOf sh.st h.l  -- the same frame a live frame draws
  -- formulas with characters KaTeX's faces lack: their advances measured in the font that draws
  -- them, the formulas laid out again before the frame (once per character)
  let wants := sh.st.texWants scr
  if !wants.isEmpty then
    let got ← wants.mapM fun (f, c) => return ((f, c), ← b.glyphAdvance (TexMath.faceOf f) c)
    sh := { sh with st := (sh.st.texMeasured got).prepareFrame }
    scr := screenOf sh.st h.l
  if sh.st.pxGeom.isSome && sh.st.nowMs ≥ sh.st.hoverSince + PxTargets.tooltipDelay then
    sh := { sh with st := { sh.st with tooltipShown := true } }
  if let some g := sh.st.pxGeom then
    if ← b.wantsTargets then b.setTargets h.lines  -- only while a driver reads them
    b.setTitleNoDrag (PxTitle.noDrag sh.st h.l)  -- the unified title bar's controls
    -- the grid of this window and its extras (not the state's: a resize may still be on its way)
    let (fc, fr) := PxFrame.gridFor sh.st g
    b.setGrid fc fr (g.winW - min g.winW (fc * g.cellW / 100))
      (g.winH - min g.winH (fr * g.cellH / 100))
  let tl ← FrameTrace.stamp  -- (the frame trace: the Lean side's end)
  -- a frame that background work alone asked for and that would show what is shown already (an
  -- engine update the hidden status bar would have shown) is not drawn: no swap, no frame
  let same := sameShown plan0 && sh.prev.any (sameScreen · scr)
  -- a mask not filled yet (a large one fills in the background) asks for another frame
  let later ← if same then pure false else frame b sh.prev scr
  -- the input method's candidate window at the caret (or at the composition)
  -- and the text before the caret, which the input method reads
  let (before, imeBefore) := Composition.beforeMemo sh.st h.l sh.imeBefore
  -- a move of the caret since the last event (a reload, an engine's edit) counts before the push
  sh := { noteCaret sh none with imeBefore }
  -- (when they change, and after typed text, a replacement, a composition or a move:
  -- `Shell.imeDue`; without a place, the last place and no text), with the count of the view's
  -- text messages that the editor took, less the other caret moves
  let push := Composition.push? (Composition.rect? sh.st h.l scr) before
    (Composition.beforeShown sh.st h.l) sh.shownIme sh.imeDue
  if let some (v@(x, y, w, hh, t), moved) := push then
    sh := { sh with imeMoved := sh.imeMoved + (if moved then 1 else 0), shownIme := some v }
    b.setImeRect x y w hh t (Composition.count sh.imeTaken sh.imeMoved)
  sh := { sh with imeDue := false }
  unless same do FrameTrace.emitMain sh.st h.l tl (traceFlags plan0)
  -- what a script's `expect` / `probe` steps read (the test build only: `Probe.wanted`)
  if ← Probe.wanted then Probe.record sh.st scr
  -- The native web views follow the frame, with holes where the pixel overlays are.
  let webSync ←
    webSync b sh.st scr sh.webSync
      (if sh.st.pxGeom.isSome then (PxFrame.webRect sh.st · h.l) else fun _ => none)
      ((PxChrome.overlayRects sh.st h.l).flatMap fun r => #[r.x, r.y, r.w, r.h])
      sh.st.overlay.isSome
  -- Frames while a slider fades out; none once every fade has ended.
  let now := sh.st.nowMs
  let fading := sh.st.sliderFades.any fun (_, t0) => now < t0 + Ideil.UI.PxIcons.sliderFadeMs
  let st := if fading || sh.st.sliderFades.isEmpty then sh.st else { sh.st with sliderFades := #[] }
  -- And while the tab strip's scrollbar fades out.
  let tabFading := st.tabBarFade?.any fun (_, t0) => now < t0 + Ideil.UI.PxIcons.sliderFadeMs
  let st := if tabFading || st.tabBarFade?.isNone then st else { st with tabBarFade? := none }
  let fading := fading || tabFading
  -- And while a smooth scroll eases (`Ideil.UI.RunSmooth`; the next tick moves it on).
  let fading := fading || st.smooth.active
  return { sh with st, prev := some scr, needFrame := fading || later, framePending := later,
                   webSync }

/-- A frame drawn from inside a window resize, when the loop waits in the event poll of the step
(`Backend.gatherInput`, `Backend.setLiveHook`). Examples are the live-resize loop of AppKit, the
zoom animation, full screen, and a display with a different scale.

The shown state `sh` is laid out at the new size of the window, as the resize event will lay it
out. This uses `pxSync`, `gridFor`, the pure `closeMenu.resize` of the reducer, and `prepareFrame`.
The preview of the theme designer is composed again at its new size (the live step of
`ThemePreview.kick`). The frame is drawn fully, and ends in `drawOnly`.

No input is read. The reducer, the commands and the engine do not run. Nothing is kept other than
the positions of the web views (`liveAfter`). After the poll returns, the same step handles the
real resize. -/
def liveResize (b : Backend) (sh : Shell) : IO Shell := do
  let t0 ← FrameTrace.liveStamp
  let sh ← pxSync b sh
  let (cols, rows) ← match sh.st.pxGeom with
    | some g => pure (PxFrame.gridFor sh.st g)
    | none => b.size
  let st :=
    if cols != sh.st.cols || rows != sh.st.rows then (sh.st.closeMenu.resize cols rows) else sh.st
  let st := st.prepareFrame
  let st := if st.pxGeom.isSome then PxDialog.noteMessage st.syncTabScroll.syncPanePts else st
  -- the theme designer's preview at the new size (its probes wait for the next step)
  let st := (ThemePreview.kick st (live := true)).1
  let l := layout st
  let scr := screenOf st l
  let tl ← FrameTrace.liveStamp
  let _ ← frame b none scr (live := true)
  FrameTrace.emitLive st l t0 tl
  let ws ←
    webSync b st scr sh.webSync (if st.pxGeom.isSome then (PxFrame.webRect st ·) else fun _ => none)
    ((PxChrome.overlayRects st).flatMap fun r => #[r.x, r.y, r.w, r.h]) st.overlay.isSome
  liveAfter.set (some ws)
  return { sh with st, prev := some scr, webSync := ws }

/-- Take the zoom keys out of `evs` (the GUI owns its font): each one reloads the font
(`Platform.setFontSize`) and becomes `.app (.fontChanged cols rows)` plus the resize. -/
def zoomEvents (pf : Platform) (sh : Shell) (evs : Array Event) : IO (Shell × Array Event) := do
  let mut sh := sh
  let mut out : Array Event := #[]
  for e in evs do
    -- View > Zoom In / Out / Reset from the menu bar too; keys through the macOS GUI key map,
    -- where Control-minus is Go Back.
    let cmd? := match e with
      | .app (.command c) => some c
      | _ => KeyMap.lookup sh.st.focus e (KeyMap.macGui true)
    -- In an image tab the zoom keys go to the reducer, which zooms the image.
    match (if sh.st.cur.kind.isImage then none else cmd?).bind (zoomPx · sh.fontPx) with
    | none => out := out.push e
    | some px =>
      if px == sh.fontPx then continue
      if let some (c, r) ← pf.setFontSize px then
        -- With pixel chrome the panes keep their sizes in points (`syncPanePts`).
        sh :=
          { (if sh.st.pxGeom.isSome then sh else zoomPanes sh px) with fontPx := px, prev := none }
        out := out ++ #[.app (.fontChanged c r), .resize c r]
  return (sh, out)

/-- `present`. With `IDEIL_GUI_TRACE=1`, each drawn frame logs `frame <µs>` on stderr (the Lean side
of a frame: composition and the backend calls). -/
def presentTraced (b : Backend) (sh : Shell) : IO Shell := do
  let t0 ← IO.monoNanosNow
  let sh' ← present b sh
  if sh'.frameAt != sh.frameAt then
    if (← IO.getEnv "IDEIL_GUI_TRACE") == some "1" then
      IO.eprintln s!"frame {((← IO.monoNanosNow) - t0) / 1000}"
  return sh'

/-- The time of the last read of the system's appearance (`appearanceEvents`). -/
initialize appearAt : IO.Ref Nat ← IO.mkRef 0

/-- How often IDEiL reads the appearance of the system when the theme follows it, in ms. -/
def appearMs : Nat := 500

/-- When the theme follows the macOS appearance, IDEiL reads the appearance of the system
(`Backend.systemLight`) at most every `appearMs`. The idle wait wakes at least as often. A change,
or the first read, joins the events of the step as `AppMsg.appearance`. This applies the matching
theme (`State.followSystem`). Nothing is read when the follow is off. -/
def appearanceEvents (b : Backend) (sh : Shell) (evs : Array Event) : IO (Array Event) := do
  if !sh.st.themeFollow.on then return evs
  let now ← IO.monoMsNow
  if now < (← appearAt.get) + appearMs then return evs
  appearAt.set now
  match ← b.systemLight with
  | some light =>
    return if sh.st.sysLight? == some light then evs else evs.push (.app (.appearance light))
  | none => return evs

/-- One frame: size, events (zoom keys taken), update, hooks, draw. `none` when the user
quits. -/
def step (b : Backend) (hooks : Hooks) (sh : Shell) (pollMs : Nat := 100)
    (controller : Option (IO.Ref Ndof.Controller) := none) : IO (Option Shell) := do
  let pf := platformOf b
  -- The event poll first, so the input that woke the idle wait is read and drawn in this step;
  -- a window resize inside it draws the shown state live (`liveResize`).
  if ← pollDue.get then
    if sh.prev.isSome then liveShown.set (some sh)
    b.gatherInput
    liveShown.set none  -- (the state stays unshared for this step's update)
  -- (the frame trace's step start: after the poll, so live frames are not this frame's work)
  let t0 ← FrameTrace.stamp
  -- After live frames the canvas and the web views are as they left them: repaint from there.
  let sh := match ← liveAfter.modifyGet (·, none) with
    | some ws => { sh with prev := none, needFrame := true, webSync := ws }
    | none => sh
  -- A restored session's window size, once.
  let sh ← match sh.st.windowWant with
    | some (w, h) => do b.setWindowPt w h; pure { sh with st := { sh.st with windowWant := none } }
    | none => pure sh
  let (sh, evs) ← readInput b sh
  FrameTrace.noteStep t0 evs
  -- typed text (also text the editor drops), a replacement or a composition: this step's frame
  -- gives the view Lean's text before the caret, which replaces the view's copy
  let sh := if evs.any Composition.refreshes then { sh with imeDue := true } else sh
  -- the time of the last input, for the idle waits
  let sh ← if evs.isEmpty then pure sh else do pure { sh with inputAt := ← IO.monoMsNow }
  let (sh, evs) ← zoomEvents pf sh evs
  let evs ← appearanceEvents b sh evs
  let draw (sh : Shell) : IO Shell := do
    let some ref := controller | return ← presentTraced b sh
    let (c, st, changed) ← (← ref.get).poll b sh.st
    ref.set c
    let sh := if changed then { sh with st, needFrame := true, inputAt := st.nowMs } else sh
    return ← presentTraced b sh
  let r ← tickOnce hooks pf (fun _ => pure evs) draw pollMs sh
  -- a quit dialog that opens in this step (after a close request, the system's quit at a log-out,
  -- or a later write or save that the quit waited for): the window comes forward, as any macOS
  -- app with unsaved documents does (a background instance never activates:
  -- `Backend.bringForward` does nothing there)
  if let some sh' := r then
    if quitDialogOpened sh.st sh'.st then b.bringForward
  return r

/-- With `IDEIL_GUI_TRACE=1`, a start phase on stderr as `gui-launch <monotonic ms> <phase>`. Thus
the time to the menu bar splits into its parts. -/
def launchTrace (phase : String) : IO Unit := do
  if (← IO.getEnv "IDEIL_GUI_TRACE") == some "1" then
    IO.eprintln s!"gui-launch {← IO.monoMsNow} {phase}"

/-- The code points that the glyph atlas of the editor holds before a file is drawn
(`Backend.warmGlyphs`). These are printable ASCII and the symbols that Lean source uses most. Thus
the first frame of the first file does not rasterize them one by one. -/
def warmGlyphSet : String := Id.run do
  let mut s := ""
  for c in [0x21:0x7f] do s := s.push (Char.ofNat c)
  return s ++ "→←↔∀∃λ·×∘≤≥≠⟨⟩⊢∧∨¬ℕℤℚℝℂ∑∏∫∈∉⊆⊂∪∩∅↦⁻¹₀₁₂ₙ²αβγδεζηθικμνξπρστφχψω\
    ΓΔΘΛΣΦΨΩ∞≃≅∣ᶜ⦃⦄…⋯▸⁅⁆‹›«»‖ₖₘᵢ𝓝⊤⊥∂√⊓⊔⨆⨅≪≫⇑↑∠"

/-- Frames until quit. After the first frame, the common glyphs of the editor are rasterized
(`warmGlyphSet`). -/
def loop (b : Backend) (hooks : Hooks) (sh : Shell) : IO Unit := do
  let mut sh := sh
  let mut first := true
  let controller ← IO.mkRef ({} : Ndof.Controller)
  try
    repeat
      match ← step b hooks sh (controller := some controller) with
      | some sh' =>
        sh := sh'
        if first then
          launchTrace "first frame"; first := false
          b.warmGlyphs warmGlyphSet
          launchTrace "glyphs warmed"
      | none => break
  finally
    (← controller.get).close b

/-- Runs the editor on `paths` in a window of `b` of `cols × rows` cells (0: 100 × 32), until the
user quits. There is one tab for each path, and the first is active. `root?` is a folder argument.
The result is the exit code. -/
def run (b : Backend) (paths : Array System.FilePath) (hooks : Hooks := {})
    (startMsg : String := "")
    (cols rows cellW cellH : Nat := 0) (root? : Option System.FilePath := none) : IO UInt32 := do
  launchTrace "run"
  let st ← initialState paths startMsg 0 0 root?
  launchTrace "state"
  let cols := if cols == 0 then 100 else cols
  let rows := if rows == 0 then 32 else rows
  b.init cols rows (if cellW == 0 then 10 else cellW) (if cellH == 0 then 20 else cellH)
    (guiTitle st)
  launchTrace "window"
  FrameTrace.clockLine
  b.buildMenu Menu.encode
  launchTrace "menu"
  let (cols, rows) ← b.size
  -- The GUI starts with the file tree shown (the terminal with it hidden) unless the session or
  -- the UI config says otherwise; `isGui` picks GUI key names for the palette and hints and shows
  -- the GUI-only commands.
  let st :=
    { st with cols, rows, isGui := true, prefs :=
      { st.prefs with sidebar :=
        (st.sessionSaved.bind (·.sidebar)).getD (st.configSaved.sidebar.getD true) } }
  -- The command bar (`IDEIL_COMMAND_BAR=off` drops it) and the chrome rows.
  let st :=
    (st.withBar (← IO.getEnv "IDEIL_COMMAND_BAR")).ensureVisible
  let st := (st.withChrome (← IO.getEnv "IDEIL_CHROME")).ensureVisible
  -- Test hooks (the test build only, `Ideil.Rt.TestHooks`): a web tab's test URL, other sites in
  -- the tab instead of the browser, a local docs site.
  let testUrl := (← Ideil.Rt.TestHooks.get .webTestUrl).getD ""
  let st := { st with web := { st.web with testUrl } }
  let ext := (← Ideil.Rt.TestHooks.get .webExternal) == some "tab"
  let st := { st with web := { st.web with externalInTab := ext } }
  let st := { st with docsBase := (← Ideil.Rt.TestHooks.get .docsBase).getD "" }
  -- The theme: Dark 2026 (`dark2026`) unless `IDEIL_THEME` or `theme.conf` names another.
  let st := st.initTheme {}
  -- formulas LeAnTeX lays out, in KaTeX's fonts
  let fonts ← b.mathFonts
  if !fonts.isEmpty then
    for (face, file) in TexMath.faces do b.glyphFace face (fonts ++ "/" ++ file)
  hooks.onOpen st
  launchTrace "open"
  -- Frames during a window resize: the shell `present` is drawing, laid out at the new size.
  b.setLiveHook do
    if let some sh ← liveShown.get then
      try discard <| liveResize b sh catch _ => pure ()
  Ideil.Rt.Signal.install  -- SIGTERM / SIGHUP / SIGINT: an orderly quit (`Loop.signalQuit`)
  try
    loop b hooks { st, recentOn := true, shownTitle := guiTitle st }
  finally
    b.shutdown
    try hooks.onQuit catch _ => pure ()
  return 0

end IdeilGui
