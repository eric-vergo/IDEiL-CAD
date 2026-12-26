# Scrolling

How a wheel or trackpad event becomes a scroll distance, how every scrollable surface of the GUI keeps
its position in points and draws itself moved by part of a row, how the scroll bars map a pointer to a
position, how the optional smooth scrolling eases a scroll to its target, what the editor's scroll does
on a resize, and how the tab strip scrolls. IDEiL takes VS Code's behaviour as the reference
throughout; where logic is ported, the port is named below with its source.

Where it lives: `Ideil/UI/Wheel.lean` (the distance and the notch / trackpad classifier),
`Ideil/UI/RowScroll.lean` (positions by points over rows), `Ideil/UI/SmoothScroll.lean` and
`Ideil/UI/RunSmooth.lean` (smooth scrolling), `Ideil/UI/State/Layout.lean` (`scrollByPt`,
`revealTextRow`, `textRowOf`, `clampScroll`, `maxScrollCol`, `resize`), `Ideil/UI/Reduce.lean`
(`wheelRows`, `hscrollBy`), `Ideil/UI/RunMouse.lean` (`scrollbarMousePt`, `tabStripMouse`),
`Ideil/UI/RunSplit.lean` and `Ideil/UI/State/TabStrip.lean` (the tab strip), `Ideil/UI/PxScroll.lean`
and `Ideil/UI/ListSlider.lean` (sliders in points), `Ideil/UI/Layout/Px.lean` (`PxTile`),
`Ideil/UI/PxFrame.lean` (`scrolledOps`, `placeTiles`), `Ideil/UI/App/Loop.lean` (`pointerFirst`),
`IdeilGui/Mouse.lean` (decoding the C layer's records), `c/ideil_native_view.m` and
`c/ideil_native_pointer.c` (the native view's scroll events and their queue) and `c/ideil_gui_wheelinj.c`
(the test hook that posts scroll events through the window's input path).

## The problem

1. Each queued scroll event must reach the surface at its own point with its own size and
   modifiers. Excess events must leave the queued events intact.
2. A mouse notch and a trackpad's precise delta scroll different distances, and the distance must
   not depend on the surface's row height: a notch moves the editor, a list and a picker the same
   number of points. A stream of small deltas must travel exactly its sum, at any frame rate.
3. Surfaces scroll by points, not rows: the first row shown may be cut at the top, the row after the
   last whole one shown in part, and a press must land on the row drawn under the pointer.
4. The terminal UI, which draws cells, keeps scrolling by whole rows, and nothing in it changes.
5. The wheel moves a view, never a selection; a key that moves a selection brings it back into view.
6. Smooth scrolling, when switched on, eases a notch and the editor's scrolling keys over VS Code's
   curve; when off, every frame is what it would be without the feature.
7. A resize keeps the editor's scroll (clamped), as VS Code's editor does, so the text does not slide
   while a window edge is dragged.

## The design

### One wheel path

**From the OS to the reducer.** The native view's `scrollWheel:` gives one delta pair per OS event; for
a precise (trackpad) event the delta is the event's points times 0.1, for a mouse notch one line. The
view's queue (`c/ideil_native_pointer.c`, `ideil_native_scroll`) keeps the first 128 events between
drains. Each entry holds its offsets, the event point in the view and the mouse modifier bits.
The queue counts further arrivals for the trace and drops each excess event whole. This bounds
memory and work per drain. Adding the excess to the last entry can scroll the wrong pane or apply
Option to the wrong distance. Even at one point it can change the notch classifier.
Each frame the queue is emitted as records, one per event, with the header of each axis the event moved
(`IdeilGui.Mouse`), and the decoder makes one `Ideil.Term.Mouse` per OS event: the event's larger axis
is its kind (`wheelUp`, `wheelDown`, `wheelLeft`, `wheelRight`) with its size in `Mouse.amount`
(hundredths of a scroll step: a notch 100, a precise delta of p points 10 × p), the other axis in
`Mouse.cross`. `Mouse.dx` and `dy` hold both axes with their signs, `Mouse.phase` and `precise` tell a
trackpad's gesture. The fingers' first touch and lift can come without a distance: such an event
(`IdeilGui.Mouse.isBare`) goes only where `State.finePointer` holds, never to a surface that scrolls. A size of 0 (a terminal's SGR report, a scripted `wheel` step) counts as one notch.

**Distance.** The constants are ported from Code-OSS `scrollableElement.ts` and `mouseEvent.ts`
(commit `ba311972`, MIT licence; `docs/THIRD-PARTY.md`, "VS Code layout and scrolling logic
(ported)"): a wheel unit scrolls 50 points (`Wheel.notchU`, VS Code's `SCROLL_WHEEL_SENSITIVITY`),
Option multiplies by 5 (`Wheel.fastFactor`, VS Code's `fastScrollSensitivity`), and only the
predominant axis scrolls (`scrollPredominantAxis`). A precise delta scrolls 1.25 points per point
(`Wheel.trackpadPct` = 125): Chromium reports a trackpad's pixels and VS Code's scrollable element
divides them by 40 and scrolls 50 a unit. That factor is read from the source. The VS Code harness
posts wheel events that VS Code takes as notches; a synthesized precise gesture of 100 and 400 pixels
moved VS Code's view about 1.28 times its length (see Measurements), and no real trackpad's events were
measured against VS Code (`vscode-parity.md`).

**Units.** Distances are kept in wheel units of 1/600 point (`Wheel.unitsPerPt`). A notch (30,000), a
terminal row (10,000: three rows a notch, `cellRowU`), a terminal column (7,500: four a notch,
`cellColU`) and a trackpad's tenth of a point at 1.25 (75, `preciseU`) are all whole numbers of units,
so no conversion rounds and nothing drifts.

**Rows and the carried remainder.** A surface takes an event through one function,
`State.wheelRows` → `WheelState.take`, passing its row height in wheel units. `Wheel.advance` returns
the whole rows of the remainder carried so far plus the event's distance, rounded toward zero, and the
new remainder. When that is no row but the total points the way the event does, it moves one row in
that direction and carries the overshoot as a negative remainder (VS Code rounds each event's pixels
away from zero so that slow scrolling moves at all). So a slow swipe answers at once and still never
travels further than its points. The surfaces that scroll by points pass rows of one point; the
terminal passes its cell rows.

**One remainder, keyed by the surface.** `WheelState` keeps one remainder and the
`Wheel.Surface` (and axis) it belongs to; an event on another surface starts from zero. Only one
surface takes any event, so nothing else needs a remainder of its own. What is lost when the pointer
moves to another surface is a remainder of less than one row of the old one.

**Notch or trackpad.** The words of a scroll event carry its deltas only, not the event's precise-delta
flag (the native view gives its phase to the frame trace only). The kind is inferred from the deltas' shape
by a port of VS Code's `MouseWheelClassifier` (`Wheel.scoreOf`, `Wheel.weighted`, `Wheel.isPhysical`):
the last five events are each scored (both axes: a trackpad; a non-integer size: likelier a
trackpad; a multiple of the previous size: likelier a wheel), averaged with weights ½, ¼, ⅛, 1/16,
1/16, and a score of at most ½ is a physical wheel. Scores are kept in integer quarters and sizes in
hundredths of a step, so the arithmetic is exact. The classifier sees each OS event once, in
`State.update`, before any surface takes it (`WheelState.accept`), so an event that is re-dispatched
(a press or wheel in the other editor group) is not counted twice.

One rule differs from the original, because here the verdict picks the distance (a step is 50 points
or 10), while in VS Code it picks only between a smooth and an immediate scroll: the "multiple of the
previous delta" rule counts only between two events of whole steps, which a wheel's deltas always
are. Without this, a trackpad delta of a whole number of steps following a small one would read as a
wheel and move five times too far.

**The wheel scrolls the view, never the selection.** Panel lists (`PanelState.listView` while
`listWheel` is set), the quick pick (`QuickPickState.scrollByPt`), the completion list, context
menus and the Welcome page move only their view; a key that moves the selection brings it back into
view, as in VS Code. A press keeps a list's wheel view while the pressed row is drawn; a key keeps it
only while the new selection is drawn whole (`State.panelSelect`). The colour picker and image tabs
are not views: there the wheel is a spinner (one value step or one zoom step per notch's distance,
with Option not multiplying it, `fast := false`).

**The editor group without the focus.** A wheel over the other group scrolls it and leaves the focus
where it is, as VS Code does: the event is handled on the swapped state (`State.swapped`, which makes
the other group the focused one for the layout) and the state is swapped back, restoring the focus,
the hover and the completion popup. Every tab kind in that group takes the wheel through its own arm,
and the remainder is keyed by `.editor g`. A press in the other group focuses it, as in VS Code.

**The terminal** takes the wheel like every surface, Option included: the scrollback moves five times
as far, and in the alternate screen five times the Up / Down keys are sent. That the alternate
screen's keys are multiplied too is IDEiL's reading of xterm.js's wheel handling; it was not compared
against a running VS Code.

**Web tabs.** A wheel over a web tab does not reach this path: the web view sits in its host view
above the GL view (`c/ideil_gui_webview3.m`), AppKit sends the scroll to the view under the pointer,
the page scrolls natively, and the host's empty `scrollWheel:` takes what the page leaves at its top
or bottom. IDEiL neither intercepts nor re-posts these events. How promptly they are dispatched
depends on the frame loop polling input at the start of the frame (`frame-pacing.md`).

### Positions by points

Every GUI surface except the terminal, the menus and the image tab keeps its position as **the first
row shown and the points of it scrolled out above the surface's top**, not as one point position.
For the editor these are `EditorDoc.scrollLine` and `EditorDoc.scrollSub` (`Ideil/UI/State/Doc.lean`;
`scrollSub` in hundredths of a point, below the cell height), and `State.scrollPos` is
`scrollLine × rowHund + scrollSub`. The other surfaces keep a `scroll` (or `top`) and a `scrollSub`
of their own. The reason is that dozens of rules read the first row (keys, find, jumps, sessions, the
math rows, the terminal UI, the highlighter's visible range): the pair leaves every one of them as it
is and adds the part of a row only where the GUI uses it; the terminal never sets it (every
`scrollSub` stays 0 there). The cost is a reset rule wherever a key moves the first row:
`State.setScrollLine` keeps `scrollSub` only when the line stays.

`State.scrollByPt` moves the editor by whole points between the top and the last line's top (VS
Code's `editor.scrollBeyondLastLine`, on by default). `RowScroll.move` (`down`, `up`) is the one move
function of the other surfaces: rows may differ in height (the Explorer's folder header is 28 points,
its rows 22), so it walks them one row at a time and `sub` always stays below the height of the row it
is in. Their deepest position is `RowScroll.maxOf`: the position at which the last row ends at the
view's bottom, as VS Code's lists end.

| Surface | Position | Drawn by |
|---|---|---|
| editor, diff, Markdown preview (both groups) | `scrollLine` + `scrollSub` | the editor tile's `dy`; a preview's toolbar is the tile's `fixed` row |
| infoview | `InfoviewState.scroll` + `scrollSub`, kept for the first row `subAt` | the infoview tile's `dy` |
| Explorer tree | `FileTree.scroll` + `scrollSub` | `PxSide`, clipped to the tree's view (`treeTail`) |
| OUTLINE section | `outlineScroll?` + `State.outlineSub` | `PxSide.sidebarOps`, `outlineAfter?` |
| panel lists | `PanelState.listView` (display rows) | `PxPanel.listRows`, `listAfter` |
| build output | `BuildPanel` `scroll` + `scrollSub` | the panel tile's `dy` |
| scratchpad | `ScratchState.scroll` (rows up from the newest) + `scrollSub` | `PxPanel.scratchOps` |
| quick pick and pickers | `QuickPickState.scroll` + `scrollSub` | `PxPick.geo?` |
| completion list | `CompletionState.scroll` + `scrollSub` | `PxHover` |
| hover | `HoverState.scrollPt`, range `maxPt` | `PxHover.hoverGeo?` |
| key reference | `helpScroll` + `State.helpSub`, end `VM.Help.pxMax` | `PxHelp.ops` |
| Welcome page, Library page | as one page (`welcomeTop?` + `welcomeSub`; the Library's `top?` + `sub`) | `PxWelcome`, `PxLibrary` |
| tab strip | `State.tabScrollPx?` (points) | `PxTabs` |
| terminal | lines | cells |
| context menus | rows | `PxMenu` |
| image tab | zoom steps | — |

Panel lists scroll over display rows, not items: Search and References show a file head above its
matches, and an item index cannot name "the second match of a file whose head is scrolled away".
The Welcome page scrolls as one page: its 40-point top margin is part of the first row's travel
(`PxWelcome.scrollH`), as VS Code's Welcome page scrolls its whole slide. The scratchpad counts its
part of a row up from its newest rows, as its `scroll` does, so new output (which resets `scroll` to
0) and its keys keep their meaning.

**The row a view cuts.** A view is generally not a whole number of rows high. The tile model
(`PxTile` in `Ideil/UI/Layout/Px.lean`) carries the offset `dy` and the points of its pane under its
whole rows (`tail`); `PxTile.rowsAfter` is the number of rows after the last whole one that it shows
in part. A tile with rows after it is drawn by operations rather than as a plain canvas tile
(`PxFrame.scrolledOps`: a clip to the area, the tile's rows at the sub-point origin, the rows after,
the unclip), because canvas tiles have no clip. The cells of those rows are not part of the cell grid:
they are drawn into canvas rows that the pixel window never shows from the grid (the row under the
area, and for a second row the status row, which the pixel window draws in points) and carried as
`Screen.extra`, cells written into the canvas after the grid's own each frame. The grid, the terminal,
`Screen.diff` and the probe never see them, so every cell layout and digest stays as it is. A diff,
a preview, the infoview and the build output draw their area one row taller in the frame's one pass
(`View.renderCells`) and take that row out as `Screen.extra`, rather than rendering the area twice.
Formula images, decorations, gutter marks and the caret on those rows are placed through the tile
(`PxFrame.placeTiles`). The Explorer's view runs down to the OUTLINE section, which sits at the side
bar's bottom: IDEiL's side bar is one list of rows, so the points under all of them go to the tree.
The OUTLINE section and the build output at rest are whole numbers of rows high (no row is cut at
rest); scrolled by part of a row they show the row after in part.

**What follows the offset.** The caret (the backend's cursor moved up; on a row shown in part, a
2-point bar clipped to the text area), the selection and the find matches, decorations and gutter
marks (clipped to the text area), formula images, the hover and the completion popup (anchored at a
cell's point), and the hit map. Sliders do not move with the content; their track is the view.

**Presses on what is drawn.** The hit map (`VM.Hit.Map`, applied by `IdeilGui.Loop.remapMouse`)
gives each pointer event the cell of the row drawn under its point and, on a row after the last whole
one, a count in `Mouse.nextRow` (0, 1, 2) set by the surface that answers the point
(`PxSide.nextRow?`, `PxPanel.scratchNextRow`, `PxLayout.nextRowAt`). It defaults to 0, so the
terminal, scripts and decoders fill nothing. The editor reads the drawn row from the event's point
instead (`State.textRowOf`), because its tile geometry is visible to the reducer. A press on the
editor's line shown in part puts the caret there and scrolls that line whole into view by the least
distance (`State.revealTextRow`), as VS Code's editor does; a press on a list's row shown in part acts
on the row and does not scroll, as VS Code's lists do. A key that leaves the caret on the first row,
moved up under the top, shows that row whole (`ensureVisible`).

**Pointer events before wheel events.** The shell maps a pointer event's point with the frame drawn
last. When one batch of input holds both a wheel event and a later press, the press is moved before
the wheel events that came before it (`App.pointerFirst`), so it lands on the row that was drawn
there, not on a row the wheel has since moved under it; the wheel still applies right after. Keys and
other events keep their place, so text typed before a press goes where it was typed.

### Scroll bars in points

The sliders are VS Code's overlay sliders: 14 points wide on the editor, an 8-point thumb in a 10-point band on
the lists, over the
content at the pane's right edge (`PxScroll`). The thumb is placed at the position's exact share of
the deepest position (`PxScroll.thumbY`), so it moves continuously, also between rows.

A drag sets the position from the drawn thumb rather than adding the pointer's travel to the position
at the grab: `PxScroll.posAt` (`ListSlider.posAt`) is the least position whose thumb is drawn where
the pointer, less the grabbed point of the thumb, puts it. This is the same map as VS Code's, but it
cannot drift from what is drawn, whatever a pane rounds a position to (whole rows inside a display
formula, the terminal's rows). A press in the track off the thumb centres the thumb on the press and
holds it for a drag (VS Code's `AbstractScrollbar` default, `scrollByPage` off). The panes' sliders
(both editors, the Explorer, the infoview, the panel lists, the build output, the Markdown preview) go
through the reducer (`State.scrollbarMousePt`, the grab in `State.sbGrabPt?`); the sliders drawn over
a popup, a page or a section (the OUTLINE section, the key reference, the hover, the completion list,
and the `ListSlider` lists: the quick pick, the Library page, the theme designer's list) go through the
shell's point pass (`PxScroll.overlayEvents`, `State.overlayDrag?`), because they have no cell track.
Both use `posAt`. Cell events (the terminal UI, scripted cell presses) keep the row rules
(`Scrollbar.topFor`, `Scrollbar.jump`).

### Smooth scrolling

The setting is `smoothScrolling` in the UI config (`Ideil/UI/Config.lean`), off unless switched on,
as VS Code's `editor.smoothScrolling`; the palette command **View: Toggle Smooth Scrolling** switches
it and saves the change. It applies only with pixel chrome (`State.smoothOn`).

**The curve** is a port of Code-OSS `scrollable.ts` (`SmoothScrollingOperation`, `createEaseOutCubic`,
`createComposed`, the combine rule of `setScrollPositionSmooth`) and of `scrollableElement.ts`
(`mouseWheelSmoothScroll`, `isPhysicalMouseWheel`), commit `ba311972`, MIT licence. An ease
(`SmoothScroll.Ease`) lasts 125 ms (`durationMs`); at a fraction f of it the view has gone
1 − (1 − f)³ of the way (`outCubic`, computed in integers as d³ − (d − t)³ over d³). A distance of more
than two and a half views (`composeViews` = 25 tenths) is composed of two eases: the first 33 % of the
time (`cutPct`) covers three quarters of a view from the start, the rest the last three quarters of a
view into the target, and the middle is skipped. Positions are whole points, cut toward the start
(`SmoothScroll.step`), and the end is the target exactly. A notch during an ease starts a new ease from
where the view is to the old target plus the notch (`Ease.retarget`, VS Code's combine: the wheel adds
to the future position).

**What is eased.** A mouse-wheel notch (the classifier's physical wheel) over a surface that scrolls
by points (`State.easedSurface`), and in the focused editor a key or command that scrolls it (Page Up /
Page Down, a caret moved off the view, Go to Line and its preview, a search hit), as VS Code reveals
with `ScrollType.Smooth`. Not eased, as in VS Code: a trackpad's precise deltas, a press on the scroll
bar's track, a thumb drag, a press, a resize, the terminal, the menus. Keys in the lists are not eased
(VS Code's lists reveal a focused row at once), and answers from the engine that jump (Go to
Definition) are not eased, since they arrive as messages, not keys.

**Two mechanisms.** The focused editor eases by its position (`EditorRun`: an ease in hundredths of a
point, the group and document it belongs to, the position it set last). Its keys need VS Code's
future position: a key during an ease is handled at the ease's target and the new ease starts from
where the view is drawn (`RunSmooth.keyEase`, `RunSmooth.wheelNotch`). Every other surface has its own
position shape and clamp, so its notch is not eased by setting its position: the notch's points are
posted frame by frame as wheel events of whole points (`Mouse.easedPt`) through the surface's own
wheel arm (`WheelRun`, `RunSmooth.advanceEases`). The sum of the posted points is the notch's distance
exactly. A run cannot know its end in advance, so a posted frame that moves nothing ends it.

**An ease belongs to one surface and one document.** The shell's tick only marks the eases due; they
advance after the batch's events (`State.easeFrame` through `State.afterEvents`), so a press in the
batch meets the state the shell mapped it with. When something other than the ease moves the editor
(a press revealing a line, a resize), the ease ends where it is; when the editor's document is no
longer the one shown, its ease ends at its target on that document. A wheel run ends when its surface
closes or shows another document or tab (`State.surfaceOwner`), so a run never scrolls what it was not
started on. While an ease runs the shell draws every refresh, and nothing once it is over
(`frame-pacing.md`). With the setting off every event goes straight to the reducer
(`State.smoothStep`), so every frame is what it would be without the feature; switching it off during
an ease ends the ease at its target.

### The editor's scroll on a resize

A resize keeps the editor's scroll and only clamps it, in both axes, as VS Code's editor does on a
layout; the caret may leave the view and is not brought back (`State.resize` → `State.clampScroll`, for
the focused group and the other group's visible tab). `scrollLine` is clamped to the last line (its
part of a row dropped there), and `scrollCol` to `State.maxScrollCol`: VS Code's maximum `scrollLeft`
in cells, that is, the first column from which the widest line on screen, plus
`editor.scrollBeyondLastColumn` (4 columns) and, with pixel chrome, the 14-point overlay scroll bar,
still fills the text area. VS Code re-measures its widest line from the lines it renders, so "the
lines on screen" is its rule too, and it costs one pass over the visible rows, each read from its drawn
end back over the room's cells only. When every line on screen fits, the maximum is 0 and the text is
shown from its start. The buffer's widths are used, not the math preview's display widths; concealed
formulas are narrower than their source, so the clamp is never tighter than the display's. Tabs that
are not text keep their scroll. Before clamping, `State.normRowSubs` brings every part-row position
below the row height, since a zoom's resize comes with a new cell height. Live resize frames lay out
through the same `resize`, so a live frame and the frame after the drag agree (`live-resize.md`).

The same rule covers events that do not move the caret: after a key or command, the editor reveals the
caret only when the command changed the text, the caret, the tab or the group, or asked for a jump
(`State.revealWanted`); otherwise the scroll is kept and clamped (`State.revealAfterKey`). Toggling a
pane, Esc, a copy without a selection, a divider drag, build output arriving and a navigation answer
that leaves the caret (the hover a resting pointer asks for) therefore leave the view where the wheel
put it.

### The tab strip

With pixel chrome the tab strip scrolls horizontally by points, as VS Code's tabs container does, with
no `‹ ›` markers. `State.tabScrollPx?` holds an offset and the active tab it was set for, per group
(`State.swapped` swaps it with the group). `State.pxTabScroll` is the offset in force: the stored one
while the active tab is still the one it was set for (the user scrolled; the active tab may be out of
view), else the least change that shows the active tab whole (VS Code reveals the active tab), clamped
to the strip's overflow. `State.syncTabScroll` stores what was shown each frame, so the next reveal
starts from there. The tabs are clipped under the group actions pinned at the strip's right
(`State.pxTabRoom`).

Either wheel axis scrolls the strip through the shared path, with rows of one point
(`State.tabStripMouse`): a notch is 50 points. A 3-point overlay scroll bar along the strip's bottom
(`workbench.editor.titleScrollbarSizing`'s default) shows while the pointer is over an overflowing
strip, can be dragged (`PxTabs.thumbBand`, `PxTabs.thumbDragTo`) and fades like the other sliders. A
dragged tab within 24 points of either end of the room scrolls the strip by 12 points per motion event
(`State.tabDragAutoScroll`). A script's `@tab:<name>` or `@tab.close:<name>` whose tab is not whole in
view scrolls the strip to it first (`State.revealTabTarget`), so every tab target stays usable. In the
pixel strip each tab in view still owns cells (one per point's worth of its visible part, rounded
down), and `PxTabs` maps a point on a tab to its cells proportionally, so every cell rule (activate,
drag, middle press, menu, close) is unchanged. The terminal UI keeps its cell strip with `‹ ›`.

## Alternatives considered

- **One point position per surface** (`scrollTopPt`) instead of the first row plus points. Rejected:
  it would rewrite every rule that reads the first row and give the terminal a unit it has no use for.
- **A wider canvas or a taller cell text area for the rows a view cuts.** A spare canvas row needs C
  changes and a taller `Screen` (a full repaint whenever the offset reaches or leaves 0), and the
  live-resize size probe reads the canvas height; a taller text area would overlap the find, message
  or panel row and change every grid and digest. The canvas rows the pixel window never shows from
  the grid, carried as `Screen.extra`, need neither.
- **A flag on `Mouse` set by each decoder** for the row after the last whole one. Rejected for one
  field the hit map alone sets (`Mouse.nextRow`, default 0), so the terminal, decoders and scripts fill
  nothing.
- **A second editor wheel arm for the unfocused group.** Rejected: it would duplicate every tab
  kind's wheel arm; the swap is already how the inactive group is drawn (`State.inactiveLook`).
- **Resolving a press against a copy of the state that was drawn**, instead of reordering presses
  before the batch's earlier wheel events. Reordering is one place for every surface and needs no
  second state.
- **A position setter per surface for smooth scrolling.** Rejected: every surface has its own
  position shape and clamp; re-posting whole points through its wheel arm reuses all of it.
- **Clamping the resize to the horizontal wheel's maximum** (the widest line less one column).
  Rejected: it is not VS Code's maximum and loses the rule that text that fits is shown from its start.
- **Revealing the caret vertically on a resize.** Rejected for VS Code's rule.
- **Reading the precise and phase flags of the scroll event** to tell a trackpad from a wheel. That
  needs Objective-C, which IDEiL keeps out of this path; the classifier infers the kind instead (see
  Known limits).

## Measurements

Where a figure below names no machine or no date, it was not recorded.

The full tables are in `docs/measurements/smooth-scrolling.md` and `docs/measurements/vscode-parity.md`.

**VS Code, observed** (the pinned VS Code 1.145.3 driven by the parity harness, window 1440 × 900
points at zoom 0, Default Dark Modern, three runs each, November 2026; the method is the harness's
`scrollobs` and `smoothobs` sessions in `tests/parity/vscode/metrics.mjs`, which read the scroll
position from the DOM every animation frame). A CDP wheel event moves every list and editor by 50
pixels; `Input.synthesizeScrollGesture` gestures of 100 and 400 pixels moved it 128 [127–129] and
511 [506–512] pixels (median and range over five runs, on an Apple M2 Ultra). At rest the editor's
777-pixel view of 18-pixel lines shows 43 whole lines and 3 pixels of the
44th; the Explorer shows 32 whole rows and 6 pixels of the 33rd; the suggestion widget is sized to
whole rows. A press on the editor's line shown in part scrolls it whole into view; a press on the
Explorer's row shown in part does not scroll. The integrated terminal moves by whole lines. A sash
drag of 40 pixels, pressed at the sash's edge or 3 pixels into it, resizes by 40 pixels both times.
With smooth scrolling on, a notch down takes 16 frames over 133 ms (125 ms and the frame the notch
arrived in), positions 10, 17, 24, 29, 34, 38, 41, 43, 46, 47, 48, 49, 49, 49, 49, 50: the cubic ease-out
cut to whole pixels. A second notch 60 ms in eases to the old target plus 50 over a fresh 125 ms
(200 ms in all); Page Down and Cmd-Down (a jump of about 115 views) take 125 ms, the latter composed; a
press on the scroll bar's track moves in one frame.

**IDEiL** (the feel runner of `tests/parity/ideil/feel.sh`, hidden background instances at 1 pixel a
point, wheel events posted through the input path of raylib's window (GLFW's) by `c/ideil_gui_wheelinj.c`, window 1500 ×
900 points, under a machine-wide timing lock, November 2026; figures from `scripts/trace-stats.py` on
the frame trace). A stream of 240 notches at 120 Hz travels 12,000 points (50.0 a notch) over the
Explorer, Go to File, the Search list, Problems, the infoview and a Markdown preview, every event
delivered and the offsets monotone; at a load average of 25 the three list streams moved the view in
235 to 238 frames at 117.5 to 118.8 frames a second (frame rates move with the machine's load and are
indicative only). A recorded trackpad swipe (72 precise deltas, 180.7 points of delta) travels 225.88
points (180.7 × 1.25) on the Explorer, the OUTLINE section, the key reference, the hover, the completion
list and the Library page, the same at 120 Hz and at 60 Hz (0 % apart). Smooth scrolling on the editor
of a 5,000-line file, ten notches 400 ms apart: 12 or 13 moving frames per notch, the first to the last
moving frame 114.9 to 128.5 ms apart, 500.00 points in all, monotone; with the setting off one frame a
notch and the same 500.00 points. After eased notches the idle app used 0.60 % of a core over 10 s and
drew no frame after the last moving one. On a resize from 1500 to 760 points by the right edge with the
caret at column 202 of 262-column lines, `scrollCol` stays 91 in every frame (the text moves only when
the side bar is hidden, a layout change).

## What is tested and what is proved

Proved (in `proofs/`):

- `IdeilProofs.UI.Wheel.advance_total`, `advance_remainder_lt`, `take_total`, `wheelRun_total`,
  `distance_notch` (`proofs/IdeilProofs/UI/Wheel.lean`): one step's rows and remainder account for its
  distance, the carried remainder is less than one row, over any run of events on one surface no
  distance is lost or invented (`wheelRun`, a model in `proofs/` of the reducer applying
  `WheelState.accept` then `take` to each event; that `State.update` does exactly this is not proved), and an
  event of unknown size (amount 0: a terminal's report, a scripted `wheel` step) without Option is 50 points
  (a notch's 50 points also depend on the classifier's verdict and are tested, not proved). Which surface takes an event
  and the row heights the surfaces pass are not covered.
- `IdeilProofs.UI.RowScroll.ofPos_sub_lt`, `pos_ofPos` (`proofs/IdeilProofs/UI/RowScroll.lean`): for
  rows of one height the part of a row stays below the row's height and splitting a position and
  joining it again gives it back. `RowScroll.move` over rows of different heights is not covered.
- `IdeilProofs.UI.State.Layout.scrollByPt_normal` (`proofs/IdeilProofs/UI/State/Layout.lean`): after
  `scrollByPt` the editor's position is in normal form, its first line is a line of the buffer, and the
  position is the target clamped to the top and the last line's top (pixel chrome only, in a tab that hides no lines).
- `IdeilProofs.UI.SmoothScroll.pos_done`, `pos_start` (`proofs/IdeilProofs/UI/SmoothScroll.lean`): an
  ease whose time is over is at its target exactly, and an ease that is not composed starts at its
  start. The points of the curve in between and the two parts of a composed ease are not stated.
- `IdeilProofs.Gui.Mouse.decode_header`, `decode_pair` (`proofs/IdeilProofs/Gui/Mouse.lean`): the
  packed mouse words decode to the fields that were packed.

Tested:

- `LeanTests/NativeView.lean` checks two notches with an Option change before any motion, both
  axes in one event, the order of a click, wheel and motion, and overflow at a different point.
- `LeanTests/Wheel.lean`: distances, the classifier (including a trackpad table), the remainder, the
  surfaces, the terminal's rows.
- `LeanTests/PixelScroll.lean`: the editor's distances, the frame at each whole-point offset of a row,
  presses at three heights of every drawn row at every offset through the shell's hit map and the
  reducer, the caret, the reveal, the sliders, formula images, the terminal by lines.
  Scrolling by points in a tab with folded lines is not covered.
- `LeanTests/PaneScroll.lean` and `LeanTests/OutlineHelpScratch.lean`: the same per surface (the
  panes, lists, pickers, hover, infoview, diff and preview; the OUTLINE section, the key reference,
  the scratchpad), the trace's pane position.
- `LeanTests/SmoothScroll.lean`: the eases, what is and is not eased, retargeting, an ease ending when
  its surface or document changes, the setting off.
- `LeanTests/ScrollbarPoints.lean` and `LeanTests/ListSliders.lean`: the thumb in points, the drag
  within one point of the pointer, the press in the track, `pointerFirst`, the list slider model.
- `LeanTests/ResizeScroll.lean`, `tests/scenarios/08_resize.txt`: the kept and clamped scroll on a
  resize in both axes and both groups, and the sweep of every command that leaves the caret alone.
- `LeanTests/ScrollbarsTabsMouse.lean`, `LeanTests/TabStripRegressions.lean`,
  `tests/gui/tab_strip_mouse.txt`: the tab strip by mouse.
- `tests/gui/scrollbar_editor_mouse.txt`, `tests/gui/scrollbar_tree_mouse.txt`: scroll bars driven in
  the GUI.
- `scripts/parity.sh` (metric M2, see `vscode-parity.md`): the notch, a burst of five notches in one
  frame, the precise step, every posted event delivered, monotone offsets, and the trackpad trace at
  60 Hz against 120 Hz, gated on each run of the feel set.

## Known limits

- **The notch / trackpad verdict is inferred** from deltas only. A lone first precise delta of exactly
  one step (10 points) reads as a notch (pinned by a test); a run of four or more trackpad deltas that
  are all whole steps and multiples of each other can read as a wheel mid-gesture; a free-spinning or
  high-resolution mouse that delivers fractional line deltas reads as a trackpad, and its deltas are
  then applied at a tenth of their size.
- **Momentum is applied by magnitude.** The tail of a fling arrives as ordinary shrinking deltas and
  each scrolls by its size. IDEiL reads no "gesture ended" or "momentum began" signal: no rubber-band or
  snap at the end of a fling, no explicit cancel of momentum on a click, and no way to tell a momentum
  tail from a slow swipe. The classifier uses no event timestamps.
- **The trackpad factor 1.25 is inferred from VS Code's source.** VS Code's view moved about 1.28
  times a synthesized precise gesture; a real trackpad was not measured against VS Code.
- The GUI's test hook posts scroll events into the native view's queue; AppKit's routing of the event to
  the view is exercised by `ideil-native-test` (posted scroll events on the hidden window), not by the
  GUI's suites.
- Positions a key reaches are a row's top, which is a whole point only when the cell height is.
- The OUTLINE section and the build output show whole rows at rest (VS Code's Outline pane and Output
  view can cut a row at rest). The scratchpad has no scroll bar.
- The panel's lists, the tree and the OUTLINE section do not scroll on a press on a row shown in part
  (VS Code's lists neither); only the editor reveals.
- Smooth scrolling eases neither trackpad scrolling nor list keys, and a jump answered by the engine
  is not eased.
- A remainder of less than one row is dropped when the pointer moves to another surface.
