/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Manual.Figures.Arch
import Manual.Figures.Legend
import VersoManual
import Manual.Meta
import IdeilGui.Loop
import IdeilGui.Backend
import Ideil.UI.App
import Ideil.UI.VM.Hit

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open IdeilManual

#doc (Manual) "Pixel Chrome and Hit Testing" =>
%%%
tag := "arch-ui-chrome"
htmlSplit := .never
%%%

The macOS app looks like VS Code. It has these parts:

* rounded cards on a background
* tabs with icons and close buttons
* a title bar with a command center
* a status bar of icons and labels in a proportional font
* pop-ups with shadows.

None of these parts is a character grid. But the reducer, its mouse rules and thousands of tests
work in cells. Also, the terminal editor must stay exactly as it is. The *pixel chrome* solves this
problem with one rule. The reducer keeps its uniform cell grid, and the GUI draws a second layer in
window points over it. Pure functions of the same state calculate this layer, and in it *every point
stands for a cell*.

IDEiL translates a click anywhere in the window to the cell that the point stands for, and the cell
rules handle it. Thus the behavior of the GUI is the behavior of the terminal.

# Units and the Composed Layout
%%%
tag := "arch-ui-chrome-layout"
%%%

Before each frame, the GUI shell measures the window and the editor font, and puts the result in the
state ({name}`Ideil.UI.PxGeom`). The result has these values:

* the window in points
* the cell size in hundredths of a point (Menlo 12 is 7.22 points wide)
* the backing scale as a percentage
* the height of the status bar
* the inset of the title bar.

With no geometry, the state draws no pixel chrome. The terminal and most tests run in this way. All
other values in this chapter are in whole points. The metrics of VS Code are named constants
(`Ideil.UI.VsM`):

* the 32-point title bar and tab strips
* the 22-point breadcrumbs and list rows
* the 44-point activity bar
* the 8-point corner radii
* the 4-point gaps between cards.

The sizes of the panes in points come first ({ref "arch-ui-views-points"}[The Point Layout]), and
IDEiL derives the cell layout from them. {name}`Ideil.UI.Layout.compose` turns the two layouts into
a {name}`Ideil.UI.PxLayout`. It holds these items:

* the *cards* (title, activity bar, side bar, editor, panel, status). Each card is a rectangle of
  the window.
* the *tiles* ({name}`Ideil.UI.PxTile`). Each tile is a block of cells of the grid, drawn at a
  window point.

IDEiL still draws the grid itself as one canvas. The window shows the canvas piece by piece. Thus
the cells of the side bar are shown in the side-bar card, and the cells of the editor in the editor
card. Between the cards there are gaps and headers that no cell occupies.

```
   the reducer's grid                  the window (points)
  ┌───┬──────────────┐        ┌──┐ ┌────┐ ┌───────────────┐
  │sid│ tabs         │        │ac│ │side│ │ tabs (32 pt)  │
  │e  │ text …       │  ──▶   │ti│ │bar │ │ text tile     │
  │   │              │ tiles  │vi│ │tile│ │               │
  ├───┴──────────────┤        └──┘ └────┘ └───────────────┘
  │ status row       │        status bar (22 pt band; none while hidden)
  └──────────────────┘
```

{api}`Ideil.UI.PxFrame` is the only module that knows how cells and points meet. It has these
functions:

* {name}`Ideil.UI.PxFrame.tiles` lists the tiles.
* {name}`Ideil.UI.PxLayout.cellPt` places a cell.
* {name}`Ideil.UI.PxFrame.gridFor` gives the grid that the point layout derives for a window.
* {name}`Ideil.UI.PxFrame.sized` gives the state laid out for a rectangle of any size.
* {name}`Ideil.UI.PxFrame.screen` composes a frame.

A composed frame has the canvas tile by tile, the cards under the tiles and the pixel elements over
the tiles. The decorations, images, web views and the cursor move from their cells to the points of
the tiles that show those cells.

A composed frame can carry other composed frames, each as an {name}`Ideil.UI.Embed`. The preview of
the app in the theme designer is one example. An embed has a rectangle in window points and the host
cells that it covers ({name}`Ideil.UI.PxFrame.hostRect`). The frame composes an embed in these
steps:

* The cells of the embed are written into the grid of the host at that rectangle.
* The tiles of the host are cut around those cells ({name}`Ideil.UI.PxFrame.cutTile`, at most four
  pieces for each tile).
* The tiles of the embed follow the tiles of the host, moved to the rectangle.
* The operations of the embed under its own tiles go immediately before the tile marker of the host.
  Its other operations go immediately after the marker.
* Each run is clipped to the rectangle ({name}`Ideil.UI.PxFrame.clipRun`).

The GUI replays the two sides of the marker as two passes, each with its own clip stack. Thus a clip
never spans the marker. The pixel elements, borders, overlays and caret of the host stay over the
embed. Without embeds, the frame does not change.

A text tab in the GUI scrolls by points, as the editor of VS Code does
({ref "arch-ui-pixel-scroll"}[Pixel Scrolling]). Thus IDEiL can draw the first row part of a row
above the top of the text area. The tile of the tab then carries that offset
({name}`Ideil.UI.PxTile`'s `dy`, set by {name}`Ideil.UI.Layout.scrolledBy`). Thus each cell that the
tile places moves with the text. {name}`Ideil.UI.PxFrame.screen` draws such a tile with operations
before the tile marker, not as a tile ({name}`Ideil.UI.PxFrame.scrolledOps`). The operations are:

* a clip to the text area
* the rows of the tile at their exact origin in hundredths of a point
* the row after the text
* the end of the clip.

IDEiL draws that row into the canvas row under the text area. The window never shows this canvas row
from the grid (the `extra` cells of the frame). IDEiL cuts what it draws on the scrolled rows at the
text area ({name}`Ideil.UI.PxFrame.clipToScrolled`). The caret on a row that is shown only in part
is a clipped bar ({name}`Ideil.UI.PxFrame.partCaret?`). At offset 0, the frame does not change.

# The Status Bar and the Tabs' Check State
%%%
tag := "arch-ui-status-hidden"
%%%

The status bar is a layout preference ({name Ideil.UI.LayoutPrefs.statusBar}`LayoutPrefs.statusBar`,
the `statusBarVisible` setting). When the status bar is hidden, these changes occur:

* {name}`Ideil.UI.Layout.place` gives the grid no status row. The message line is the last row.
* {name}`Ideil.UI.Layout.compose` gives the window no status area. The cards go down to the bottom
  margin of the window ({name Ideil.UI.Layout.cardsBottom}`Layout.cardsBottom`).
* The status card is an empty band at the bottom, on which the toasts stand.
* No status target is named.

The default of the record is on, because each test builds its state from the record. A launch hides
the status bar, unless the settings file or the {env}`IDEIL_STATUS_BAR` hook of the test build shows
it ({name Ideil.UI.State.withStatusBar}`State.withStatusBar`).

When the status bar is hidden, each Lean tab carries the check state of its file
({api}`Ideil.UI.State.TabCheck`). IDEiL derives the check state of each tab each time that it draws
the tab. It uses what the engine of the file says at that time. The data comes from
{name Ideil.UI.State.verdictOf}`State.verdictOf`:

* the row of {name Ideil.UI.State.board}`State.board` for the path of the tab, but only when the row
  is of that same tab ({name Ideil.UI.EditorDoc.uid}`EditorDoc.uid`)
* a {name}`Ideil.UI.DocVerdict`. It holds the items of {api}`Ideil.UI.EngineReport`,
  {name}`Ideil.UI.EngineRun` and {name}`Ideil.UI.CheckRun`. IDEiL never parses these items from the
  text of a label.
* with each item, the {name Ideil.UI.EditorDoc.editGen}`editGen` of the text that the item is about.
  This is the generation that the bridge last gave to the engine.
* the diagnostics of the file and the re-check verdicts of its declarations.

No tab keeps a verdict. The engine bridge keeps one record next to each engine, and publishes the
records as the board ({name Ideil.UI.EngineUpdate.board}`EngineUpdate.board`, which is replaced as a
whole, and {ref "arch-engine"}[The Lean Engine]).

A positive state is a statement of a running engine about that text and its inputs. The bridge
reports {name Ideil.UI.EngineRun.ready}`EngineRun.ready` only when these conditions are true:

* The engine stated that the version is finished.
* The engine confirmed that the build products that it imported are the ones on disk. The bridge
  asks about every product one time before. It then asks about two parts on two periods
  ({name Ideil.Engine.InputsScope}`InputsScope`). The part `own` holds the products of the
  workspace and of its dependencies outside `.lake/packages`. The part `packages` holds the
  products under `.lake/packages`. The period of a part is 100 times T, at least two seconds and
  at most 30 seconds ({name Ideil.UI.EngineBridge.inputsIntervalMs}`inputsIntervalMs`). T is the
  shortest of the last four periodic questions of that part
  ({name Ideil.UI.EngineBridge.leastCost}`leastCost`). The bridge keeps these times for the followed
  document only ({name Ideil.UI.EngineBridge.PartCosts}`PartCosts`). Thus a document that becomes
  the followed one starts at two seconds. A question that the engine answers after the bridge
  stopped its wait counts with its full time. Each part uses about 1 % of one processor core while
  the period is shorter than 30 seconds. It uses more in two cases. The first four questions about a
  followed document come every two seconds, because T is 0 until then. When the questions take
  different times, the part uses more by the difference. At 30 seconds, a part uses the time of one
  question in each 30 seconds: 5 % of one core for a question of 1.5 seconds. The part `own` of
  most workspaces stays at two seconds. A Mathlib file opened in the Mathlib project has all of
  Mathlib in its part `own`, and its period grows as that of the packages. The bridge asks about
  every product at once after a build, a save or a change of the settings. It also does this when
  the window comes back to the front ({name Ideil.UI.EngineBridge.askInputs}`askInputs`).
* The {file}`lean-toolchain` and the lakefiles of the project are the ones that IDEiL created the
  engine for. The bridge compares them every two seconds for each project.

A changed import restarts the engine of the followed document, and makes a hidden engine
{name Ideil.UI.EngineRun.unconfirmed}`unconfirmed`.

The setup counts like the inputs. In two cases, the engine ran without the options that the project
sets:

* The answer of Lake for the file is still to come, for an engine started from an earlier answer
  ({name}`Ideil.Project.ProjectInfo.check?`).
* Lake gave no answer for the file ({name}`Ideil.Project.ProjectInfo.warning?`). For example, an
  import is not built, or a lookup failed, took too long or was stopped.

In these cases, IDEiL reports the finished check as
{name Ideil.UI.EngineRun.awaitingLake}`EngineRun.awaitingLake` or
{name Ideil.UI.EngineRun.noProject}`EngineRun.noProject`, never as ready. Then:

* The tab shows `⟳`, as in a check, while the answer is still to come. Without an answer it shows
  the errors found or `L?`.
* The gutter shows no dash and no tick ({name}`Ideil.UI.Chrome.declMark`). It shows the tick only
  while the engine item is ready for the generation of the text.
* The check item shows no tick ({name}`Ideil.UI.checkShown`).

There is one positive state, `passed`. It also needs a saved buffer and the acceptance of that same
text by con-leche (the verified re-check). `elaborated` is the statement that the elaborator of Lean
reported no errors. The kernel of the elaborator stays on and has no mark. IDEiL draws `elaborated`
dimmed, and never in the success color.

Each of these is a separate state:

* a rejection by the re-check
* a re-check that still runs
* a re-check that gave no verdict (`noVerdict`, mark `K-`)
* a check that is no longer confirmed
* a text that changed after the report (`outdated`, or `checking` on the active tab).

Thus a tab never shows a positive mark for another document, an earlier version or other imports. It
also never shows a positive mark for a state that the bar shows only with a qualification.

The generation changes only in the one function that changes the lines of a tab
({name}`Ideil.UI.EditorDoc.withText`). A tab that gets another path
({name}`Ideil.UI.EditorDoc.withPath`) keeps nothing that an engine said about the old path.
{file}`LeanTests/VerdictOracle.lean` checks the rule through the real loop and bridge. It uses
stand-in engines that keep the ground truth.

The bridge drops a re-check answer in these cases (see `forced` in
{file}`LeanTests/VerdictOracle.lean`):

* The answer is of an older op epoch.
* The answer is of another text generation than the one at which its question started.
* The answer arrives while an operation is in flight.

On a return, the bridge brings back the verdict label of a replay or a re-check only with the result
that the label names. The error, warning and prominent item colors of the bar
({name}`Ideil.UI.statusItemSlot?`) read the same data.

The pixel tab draws the check state after the label, in a space that each Lean tab reserves
({name Ideil.UI.State.pxTabW}`State.pxTabW`). Thus a tab keeps its width while its check continues.
The tab bar of the terminal adds the mark to the label. With one file, the message line shows the
mark next to the {kbd}[F1] hint. The hover target of the tab (`tab.check:<index>`) carries the
engine and check items that the bar showed.

:::drawn IdeilManual.Figures.Arch.verdictPicture
The states of {name}`Ideil.UI.TabCheck`, one for each constructor, in the order of the type. For
each state, the figure shows the mark that {name}`Ideil.UI.TabCheck.mark` gives and the start of the
doc string of the constructor.
:::

# Pixel Scrolling
%%%
tag := "arch-ui-pixel-scroll"
%%%

The scroll position of the editor is a number of points for each document
({name}`Ideil.UI.State.scrollPos`). It is `scrollLine` rows of the cell height and `scrollSub`
hundredths of a point below them (fields of {name}`Ideil.UI.EditorDoc`). The wheel moves the
position by whole points ({name}`Ideil.UI.State.scrollByPt`, the integer scroll position of VS
Code). Keys and jumps move it by lines, which put a row at the top. A key reveals a caret on the row
that moved up under the top. The terminal UI keeps lines (`scrollSub` stays 0).

The window shows one row more than the cell grid holds. The bottom row is shown in part. For a point
on that row, the hit map gives the last row of the grid (the region stays the text). The reducer
reads the drawn row from the point ({name}`Ideil.UI.State.textRowOf`). Thus a press, a drag,
Ctrl-click, the hover at rest and the context menu go to the line that is drawn there.

The highlight data also covers that row
({name Ideil.UI.State.prepareFrameGroup}`State.prepareFrameGroup`).
{file}`docs/design/view-models.md` gives the choices between the ways to show that row and to name
it in the hit map.

# Pixel Scrolling in the Panes and Lists
%%%
tag := "arch-ui-pane-scroll"
%%%

The other surfaces that scroll by points keep the same pair of values ({api}`Ideil.UI.RowScroll`):

* the first row shown. Each key and press rule already reads this index.
* the points of that row that are scrolled out above the surface.

{name}`Ideil.UI.RowScroll.move` walks rows of any height. Thus the 28-point folder header of the
Explorer and its 22-point rows scroll as one list.

The painters of these surfaces draw in points:

* the quick pick ({name}`Ideil.UI.PxPick.geo?`)
* the Explorer tree ({name}`Ideil.UI.PxSide.drawnRect`)
* the lists of the panel ({name}`Ideil.UI.PxPanel.listRows`)
* the completion list ({name}`Ideil.UI.PxHover.suggestOps`)
* the Welcome page ({name}`Ideil.UI.PxWelcome.placed`).

Each of these painters moves the rows up by the part of a row, and clips them to the view of the
surface. Then it draws the rows after them in part. The lists of the panel keep the view of the
wheel on their display rows, file heads included ({api}`Ideil.UI.PanelRows`,
{name}`Ideil.UI.PxPanelList.view?`). The first item of the cell list follows that view.

The infoview, a diff and a Markdown preview are tiles of the canvas, as the editor is. Their tiles
carry the offset. The toolbar row of a preview is the `fixed` row of the tile. It stays in place
over the rows that move up under it. IDEiL draws their rows after the area in the one pass of the
frame ({name}`Ideil.UI.withRowsAfter`).

A hover scrolls its laid-out contents by points. The GUI shell gives the hover its scroll range
before the reducer moves it ({name}`Ideil.UI.PxHover.wheelEvents`).

The sliders of the surfaces that scroll by points are at their exact share of the position
({name}`Ideil.UI.PxScroll.thumbY`). The sliders also move by points:

* {name Ideil.UI.PxScroll.position?}`PxScroll.position?` gives the position and the deepest position
  of a pane, in hundredths of a point.
* `posAt` is the inverse of `thumbY`.
* `setPos`, `press` and `dragTo` make a thumb drag follow the pointer exactly.
* The same functions make a press on the track center the thumb on the press and hold it for a drag.
  This is the default of VS Code (`editor.scrollbar.scrollByPage` off).
  {name Ideil.UI.Scrollbar.jump}`Scrollbar.jump` is the cell rule.

The sliders that IDEiL draws over the overlays (a hover, the completion list, the key reference)
work in the same way ({name Ideil.UI.PxScroll.Overlay}`PxScroll.Overlay`, `overlaySliders`,
`setOverlay`, `overlayEvents`). These fields hold them:
{name Ideil.UI.State.scrollbarMousePt}`State.scrollbarMousePt`,
{name Ideil.UI.State.sbGrabPt?}`State.sbGrabPt?` and
{name Ideil.UI.State.overlayDrag?}`State.overlayDrag?`. Cell events keep the cell rules.

The quick pick, the Library page and the list of the theme designer draw their own slider over their
right edge. They share one model in points, {name}`Ideil.UI.ListSlider`. The model has these parts:

* the height and the offset of the thumb
* the arithmetic of the drag and of the press
* the painter.

The painter draws the thumb translucent. It uses `scrollbarSlider.background`, `.hoverBackground`
under the pointer, and `.activeBackground` while the thumb is dragged. It draws the thumb while the
pointer is over the list or while the thumb is dragged. Each surface gives the model its content
height, view and position in points, and takes its position back (`setOverlay`). The point pass
above drags the thumb as it drags the other sliders.

A press on a row of a list that the wheel scrolled selects the row and does not move the list:

* {name Ideil.UI.State.panelSelect}`State.panelSelect` and
  {name Ideil.UI.PanelState.setSel}`PanelState.setSel` keep the view of the wheel while the selected
  row is drawn.
* {name Ideil.UI.PanelState.select}`PanelState.select` drops that view.
* The list of the theme designer keeps the view with
  {name Ideil.UI.State.holdListView}`State.holdListView`.

A list can show a row in part under its last whole row. A press on that row goes to that row. The
hit map gives the cell of the last whole row. It marks the event with the number of rows after that
row at which the point is (`nextRow` of {name}`Ideil.Term.Mouse`). The reducer of each surface
counts that many more rows.

A view is usually not a whole number of rows high, and VS Code also draws the row that it cuts at
rest. The canvas tiles keep the points of their pane under their whole rows (`tail` of
{name}`Ideil.UI.PxTile`). A tile that shows a row in part ({name}`Ideil.UI.PxTile.inPart`: a tail,
or an offset) is drawn by operations, as the scrolled editor is. It has one or two rows after its
last row ({name}`Ideil.UI.PxTile.rowsAfter`). The second row is there when the offset and the tail
reach it.

The frame keeps the cells of these rows in the canvas rows that the pixel window never shows from
the grid ({name}`Ideil.UI.afterRows`). These are the row under the area and the status row.

The painted lists do the same with their own view:

* The view of the tree goes down to the OUTLINE section. That section is at the bottom of the side
  bar ({name}`Ideil.UI.PxSide.treeTail`). After a drag of its sash, the section is at the height in
  points that the drag gave it ({name Ideil.UI.LayoutPrefs.outlinePt}`LayoutPrefs.outlinePt`).
* {name}`Ideil.UI.State.outlineFit?` gives the whole rows of the tree above the section, and the
  whole rows of the section under its header. The side bar of the cell layout is cut to them.
* The lists of the panel fill the body of the panel ({name}`Ideil.UI.PxPanel.listAfter`).

Each surface ends where it ends in VS Code, with its last row at the bottom of its view
({name}`Ideil.UI.RowScroll.maxOf`). The editor keeps the top of its last line. A press on a line
that the editor shows in part scrolls the full line into view ({name}`Ideil.UI.State.revealTextRow`,
the reveal of VS Code). A press on a row of a list acts on the row and does not scroll, as in the
lists of VS Code.

The Welcome page scrolls as one page, its top margin with its first row
({name}`Ideil.UI.PxWelcome.scrollH`). A goals update keeps the position of the infoview in points,
and only clamps it to its end ({name}`Ideil.UI.Infoview.clampRows`). The build output is the tile of
the panel, moved up by the part of a line ({name}`Ideil.UI.BuildPanel.subShown`,
{name}`Ideil.UI.State.buildScrollByPt`). The line after its body is drawn in part
({name}`Ideil.UI.panelRowsAfter`). The Library page scrolls as one page, as the Welcome page does
({name}`Ideil.UI.PxLibrary.scrollH`, {name}`Ideil.UI.Library.subShown`).

Two normal forms keep what is drawn and what a press reads the same. The first normal form is for
each position that is kept as a row and a part of a row. Before each frame, IDEiL brings the part
below the row height. These positions are the editor and infoview position of each tab, and the
positions of the build output, the completion list and the scratchpad output.
{name Ideil.UI.State.normRowSubs}`State.normRowSubs` does this with
{name Ideil.UI.State.resplit}`State.resplit`, in {api}`Ideil.UI.State.Layout`.

The `resize` of the reducer and the `pxSync` of the shell also run it when the cell height changes.
Thus a zoom in or out moves the line on by the whole rows of the offset.

The second normal form is for the wheel view of a panel list. Before each frame, IDEiL brings the
view to its normal form against the list ({name Ideil.UI.State.panelViewNorm}`State.panelViewNorm`
in `prepareFrame`). The view stays in the deepest position of the body, and the cell scroll of the
tab stays at its first row. A list that is replaced (a new search, references answered again, an
audit or a Sorries refresh) is shown from its top
({name Ideil.UI.PanelState.dropView}`PanelState.dropView`).

IDEiL applies a batch of events with the buttons of the pointer first (`App.pointerFirst`). The
button events go before the wheel events held after the last other event. Thus a press in a batch
with wheel turns acts on the row that was drawn.

Three more lists scroll by points with the same pair: the OUTLINE section, the Key Reference and the
scratchpad.

The OUTLINE section keeps its first symbol row. It does not follow the cursor, as the Outline view
of VS Code with Follow Cursor off ({name Ideil.UI.Chrome.outlineScroll}`Chrome.outlineScroll`). It
also keeps the points of that row that are scrolled out
({name Ideil.UI.State.outlineSub}`State.outlineSub`, read through {name}`Ideil.UI.Chrome.outlineSub`
and {name}`Ideil.UI.PxSide.outlineSub`). Its rows are 22 points high, and
{name Ideil.UI.RowScroll.move}`RowScroll.move` moves them. {name}`Ideil.UI.PxSide.sidebarOps` draws
the symbol rows moved up and the row after them in part ({name}`Ideil.UI.PxSide.outlineAfter?`),
clipped to {name}`Ideil.UI.PxSide.outlineBody`.

A press on that row is marked with `nextRow` ({name}`Ideil.UI.PxSide.outlineRowAt?`). The slider of
the section ({name}`Ideil.UI.PxSide.outlineThumb?`) is drawn while the pointer is over the section.

The Key Reference keeps {name Ideil.UI.State.helpSub}`State.helpSub` next to its first row. Its end
is at {name}`Ideil.UI.VM.Help.pxMax` (rows of 22 points under a heading of its own height).
{name}`Ideil.UI.PxHelp.offsets` and {name}`Ideil.UI.PxHelp.rowAt?` give the drawn row and the
hovered row.

The scratchpad keeps {name Ideil.UI.ScratchState.scrollSub}`ScratchState.scrollSub`, in hundredths
of a point up from its position ({name}`Ideil.UI.ScratchState.subShown`,
{name}`Ideil.UI.ScratchState.scrollByHund`). While it is scrolled by part of a row, its cells are
drawn one row taller ({name}`Ideil.UI.scratchSub`). The window over the body is one row longer, and
the input line is in the row under the panel. {name}`Ideil.UI.PxPanel.scratchOps` draws the moved
window, and the input line in place, over the tile of the panel at rest.
{name}`Ideil.UI.PxPanel.scratchNextRow` feeds the `nextRow` of the hit map.

The GUI shell runs the point pass ({name}`IdeilGui.pxEvents`) through {name}`IdeilGui.pxPass`. This
function returns the full state, the events left for the reducer, and if anything changed. The shell
keeps the full returned state. Thus a wheel over a hover scrolls the hover, and no list of fields
must be kept current.

The terminal UI scrolls by rows, and its frames do not change. The terminal panel, the menus and an
image tab (where the wheel zooms) keep their own rules. The lists of the theme designer in the
terminal also keep their own rules.

# Smooth Scrolling
%%%
tag := "arch-ui-smooth-scroll"
%%%

The `smoothScrolling` setting is the `editor.smoothScrolling` of VS Code, and it is off by default.
When the setting is on, a wheel notch eases to its target over 125 ms on the cubic ease-out of VS
Code ({api}`Ideil.UI.SmoothScroll`, {name}`Ideil.UI.SmoothScroll.Ease.pos`). In the editor, a key or
a jump that scrolls eases in the same way. A jump over two and a half views is composed of two
eases.

The entry of the reducer, {name}`Ideil.UI.State.smoothStep` ({api}`Ideil.UI.RunSmooth`), wraps the
reducer. With the setting off, this entry is the reducer itself, so each frame stays the same.

The focused editor eases its position (an {name}`Ideil.UI.SmoothScroll.EditorRun`). IDEiL handles a
notch or a key at the target of the ease in progress, which is the future position of VS Code. The
view eases from where it is drawn.

The other surfaces that scroll by points get the points of their notch frame by frame, through their
own wheel arm ({name}`Ideil.UI.SmoothScroll.WheelRun`, `easedPt` of {name}`Ideil.Term.Mouse`).
{name}`Ideil.UI.State.easedSurface` names these surfaces, which include the OUTLINE section, the Key
Reference and the scratchpad. Thus each surface keeps its clamp and its rows, and the posted points
add up exactly to the distance of the notch.

The tick of the shell marks the eases that are due. The eases advance after the events of the batch
({name}`Ideil.UI.State.easeFrame`, through {name}`Ideil.UI.State.afterEvents`, which the shell calls
one time for each batch). Thus a press in the batch meets the state that was drawn. While an ease
runs, the loop draws every refresh through the frame pacing. When the ease is over, the loop idles
again.

An ease belongs to one surface and one document. The ease of the editor is keyed by group and path.
When another document is shown, the ease ends at its target on its own document. A wheel run is
posted only while these two conditions are true ({name}`Ideil.UI.State.postRun`,
{name}`Ideil.UI.State.surfaceOwner`):

* The reducer routes its point to its surface.
* The surface shows what it showed at the notch.

IDEiL does not ease the precise deltas of a trackpad, a press on the scroll bar, a resize or the
terminal. {file}`docs/design/scrolling.md` gives the observations behind each rule.

# The Chrome as Operations
%%%
tag := "arch-ui-chrome-ops"
%%%

The pixel layer is a list of {name}`Ideil.Term.ChromeOp`s, carried in the `Screen` of the frame. The
operations are:

* rectangles and rounded rectangles
* strokes and lines
* text in the UI font
* icons, images and shadows
* clip rectangles
* a marker for what goes under the tiles ({ref "arch-term-layers"}[Layers for the GUI]).

{name}`Ideil.UI.PxChrome.ops` gathers the operations of every surface for a frame.
{name}`Ideil.UI.PxChrome.overlayOps` gathers the operations of the overlays that are drawn over
everything. Each surface has its own module. The module draws one VS Code element from the state,
with the measurements and theme colors of VS Code. The slots of the theme name the keys of VS Code
({ref "arch-ui-themes"}[Themes]). The modules are:

: The window frame

  * {api}`Ideil.UI.PxTitle`: the title bar. It has the `≡` menu, back and forward, the command
    center and the layout toggles.
  * {api}`Ideil.UI.PxSide`: the activity bar, and the tree and outline of the side bar.
  * {api}`Ideil.UI.PxTabs`: the connected tab strips.
  * {api}`Ideil.UI.PxCrumbs`: the breadcrumbs.
  * {api}`Ideil.UI.PxGutter`: diagnostic icons in the gutter.
  * {api}`Ideil.UI.PxScroll`: the overlay sliders and the sashes.
  * {api}`Ideil.UI.PxChrome`: the status bar.

: The panes and pages

  * {api}`Ideil.UI.PxPanel` and {api}`Ideil.UI.PxPanelList`: the title of the panel and its list
    tabs. The tabs that go as far as the buttons of the toolbar are left out, but the active tab
    stays ({name}`Ideil.UI.PxPanel.allPills`, {name}`Ideil.UI.PxPanel.pills`,
    {name}`Ideil.UI.PxPanel.toolbarLeft`).
  * {api}`Ideil.UI.PxInfo` and {api}`Ideil.UI.PxInfoBody`: the strip of the infoview and the prose
    rows of its body.
  * {api}`Ideil.UI.PxWelcome`: the Welcome page.
  * {api}`Ideil.UI.PxWeb`: the toolbar of a web tab.
  * {api}`Ideil.UI.PxImage` and {api}`Ideil.UI.PxDiff`: the chrome of the image and diff tabs.
  * {api}`Ideil.UI.PxCad`: the edges of a CAD view, as lines over its picture.

: The overlays

  * {api}`Ideil.UI.PxPick`: the quick pick.
  * {api}`Ideil.UI.PxMenu`: context menus.
  * {api}`Ideil.UI.PxDialog`: dialogs, and the notification toasts that the message line becomes.
  * {api}`Ideil.UI.PxHover`: the hover and the suggest widget.
  * {api}`Ideil.UI.PxFind`: the find widget.
  * {api}`Ideil.UI.PxHelp`: the key reference.

A dialog wraps its text by measured width ({name Ideil.UI.PxDialog.wrapPt}`PxDialog.wrapPt`,
`bodyLines`). It breaks a word longer than a line between its characters. The dialog grows with its
text, up to the window height less 20 points above and below (`margin`, `chromeH`, `lineH`). Then it
scrolls with the wheel ({name Ideil.UI.Dialog.scroll}`Dialog.scroll`, `scrollMax`,
{name Ideil.UI.Wheel.Surface.dialog}`Wheel.Surface.dialog`) and shows a slider (`VLine`).

Table rows keep their columns ({name Ideil.UI.Dialog.stops}`Dialog.stops`, in characters,
`rowCells?`, `colGap`, `minCol`). Verify This Build uses
{name Ideil.UI.VerifyBuild.Report.groupStops}`Report.groupStops` for this. The cell dialog keeps its
own geometry ({name Ideil.UI.PxDialog.Geo.lines}`Geo.lines`, `top`, `shown`).

The find widget becomes narrower as the find widget of VS Code does ({name}`Ideil.UI.PxFind.fit`, a
{name}`Ideil.UI.PxFind.Fit`). Its buttons are placed from the right of the box, in its editor group.
The widths are:

* In an editor 447 points wide or less, the widget shows no match count.
* In an editor 378 points wide or less, the widget is 257 points wide.
* In an editor 328 points wide or less, the widget is 170 points wide. It has no arrows, no toggles
  and no replace buttons.

An editor can be narrower than the widget and its 14 points. Then the widget goes past the left of
the editor, and the editor cuts it ({name Ideil.UI.PxFind.editorTile}`PxFind.editorTile`). The
operations of the widget are inside a `clip`, and the targets of its hit layer are cut
({name Ideil.UI.PxFind.cutTo}`PxFind.cutTo`).

The outline of the cursor line (`editor.currentLineBorder`) is four `hline` / `vline` decorations.
Their left edge is the left edge of the text, as in VS Code. When the theme gives the line no
background, IDEiL also draws the outline in the unfocused group of a split (the rule of VS Code).

A folder in the Explorer that holds changes takes the git color of its most important child
({name Ideil.UI.Git.dirMarksOf}`Git.dirMarksOf`, {name Ideil.UI.GitMark.weight}`GitMark.weight`,
{name Ideil.UI.GitState.dirFg?}`GitState.dirFg?`). The order of importance is a conflict, then
deleted, modified, added and untracked.

A decoration at `default` is painted in `chrome.borderLine`. Thus
{name Ideil.UI.ThemePalette.solidBg}`ThemePalette.solidBg` resolves a `default` background to the
color of the palette, and an unset border draws no visible edge.

Most surfaces draw *over* cells that the cell views still fill:

* The tabs of the tab strip are the tabs of the cell tab bar. Each tab gets as many cells as its
  pixel width needs. Thus a point over a pixel tab is over the cells of that tab.
* A list row of 22 points stands for its cell row.
* The buttons of the dialog stand for the buttons of the cell dialog.

The text and the code stay cells (the editor font is the cell font), and the chrome is the frame
around them.

IDEiL measures text in the UI font with pure functions. The GUI shell asks the backend one time for
the advances of a fixed character set, for each size and weight ({name}`Ideil.UI.UiMetrics`). The
backend draws text with exactly these advances and no kerning. Thus a width that the layout
calculates is the width that is drawn. Some characters are outside the table, and some faces were
never measured (the terminal, the stub, the tests). They get a fixed rule: 0.55 em, and 1 em for a
wide character.

The icons are Codicons, the icon font of VS Code, vendored. Three modules hold the icon data:

* {api}`Ideil.UI.Codicon` is the table from names to code points, generated from the CSS of the
  font.
* {api}`Ideil.UI.PxIcons` maps file types and symbol kinds to icons and colors.
* {api}`Ideil.UI.IconGap` holds the gaps between an icon and its label, measured from the
  stylesheets of VS Code. Thus no drawing site has its own constant.

# The Hit Map
%%%
tag := "arch-ui-chrome-hit"
%%%

The opposite direction, from a window point to what it stands for, has one function for each frame.
{name}`Ideil.UI.VM.Hit.Map.of` builds a *hit map* from the state. The hit map contains these items:

* the layout, calculated one time
* one *layer* for each surface, in a fixed priority ({name}`Ideil.UI.VM.Surface`)
* the *press actions*
* the named targets.

The priority of the layers, topmost first, is:

1. the status area
2. the modal dialog and the key reference
3. the title bar
4. an open menu or quick pick
5. the find widget
6. the pop-ups
7. the sliders
8. the tab strips
9. the side bar
10. the breadcrumbs
11. the pages
12. the infoview
13. the panel
14. the canvas.

A layer answers a point with one of these values:

* *pass* (not mine)
* *gap* (mine, and nothing is under it)
* a {name}`Ideil.UI.VM.PointHit`. This is the grid cell that the point stands for, or `offGrid` for
  a point on a surface that no cell stands for.

The first layer that does not pass decides.

: {name}`Ideil.UI.VM.Hit.Map.pointAt?`, {name}`Ideil.UI.VM.Hit.Map.cellAt?`

  What a pointer at a point stands for. This is the same as the grid cell of a mouse event. The
  shell puts this cell into the event before the reducer sees it.

: {name}`Ideil.UI.VM.Hit.Map.actionAt?`

  The few presses that are pixel actions and not cells:

  * the replace chevron of the find widget
  * the split and overflow buttons of the tab strips
  * the activity bar
  * the title actions of the side bar.

  Each action is a command or a press at a cell ({name}`Ideil.UI.VM.Action`).

: {name}`Ideil.UI.VM.Hit.Map.frac`

  The position of a point in its text cell. Thus a click on the right half of a character puts the
  caret after the character.

```lean (name := uiHitEx)
open Ideil.Core Ideil.Term Ideil.UI in
#eval do
  let g : PxGeom := { winW := 900, winH := 600,
                      cellW := 722, cellH := 1800 }
  let s0 := State.ofDoc { buf := .ofString "x := 1" }
  let s := { s0 with pxGeom := some g, isGui := true }
  let (c, r) := PxFrame.gridFor s g
  let s := (s.resize c r).withChrome (some "on")
  IO.println s!"grid {c} × {r}"
  let h := VM.Hit.Map.of s
  for (x, y) in [(300, 100), (26, 70), (450, 590)] do
    let cell := match h.pointAt? x y with
      | some (.cell c r) => s!"cell ({c}, {r})"
      | some .offGrid => "off the grid"
      | none => "a gap"
    let act := match h.actionAt? x y with
      | some (.cmd c) => s!", a press runs {c.title}"
      | _ => ""
    IO.println s!"({x}, {y}): {cell}{act}"
```

```leanOutput uiHitEx
grid 116 × 32
(300, 100): cell (34, 4)
(26, 70): cell (0, 2), a press runs Search: Find in Files…
(450, 590): cell (62, 31)
```

A point in the editor card stands for a text cell. The search icon of the activity bar is a pixel
action, *Search: Find in Files…*. A point in the status bar stands for a cell of the status row,
which is the last row of the grid.

The shell builds one map when it presents a frame. It uses that map for these items:

* the shape of the pointer
* the targets file
* the draggable regions of the title bar
* the rectangles of the web views.

The shell builds one more map for the mouse events that it reads. Thus each pointer question of a
frame is a lookup, and IDEiL calculates the geometry of the twenty surfaces one time.

# Named Targets
%%%
tag := "arch-ui-chrome-targets"
%%%

Each clickable item of the chrome has a *name* and the rectangle that it occupies in this frame. The
same placement functions that draw the item calculate the rectangle
({name}`Ideil.UI.PxTargets.targets`). Names have the form `kind:key`. Examples are `card:editor`,
`tab:Main.lean`, `tab.close:Main.lean`, `status:gotoLine`, `find.case`, `web:reload` and `math:0`. A
name never changes when the code behind its item changes.

A GUI script says `mouse press @status:gotoLine`. The shell turns the name into a real point event
at the center of the rectangle. Thus the script exercises the path from point to cell
({ref "arch-gui-testing"}[Testing the GUI]). A test with real input clicks a target by name.

While a script runs, the shell writes the list to a *targets file* next to the window, one line for
each target. The scripted runs of the test build do this
({name IdeilGui.Backend.wantsTargets}`Backend.wantsTargets`). Without a script, as in the product,
no frame builds or writes the list. Later targets are on top of earlier ones, because the list is in
paint order. The paint order is also the hit order.

IDEiL finds the tooltips in the same way. The pointer must stay still for one and a half seconds.
Then IDEiL finds the topmost target under the pointer by name in a table of tooltip texts.

# View Models
%%%
tag := "arch-ui-chrome-vm"
%%%

Most surfaces are *twins*. A twin surface has three parts:

* a cell painter in a `View` or `Run` module
* a pixel painter in a `Px` module
* a function of the pixel module (`cellAt?`) that maps a point of the pixel surface back to the cell
  of the cell surface.

The twins share nothing but the state, so each twin calculates again what the surface shows. Two
surfaces, the find bar and the key reference, are built in the other way, on a *view model*. The
view model is the documented pattern to convert a surface when it is reworked.

A view model carries the *content* and the *semantic targets* of a surface, and never geometry. For
the find bar ({name}`Ideil.UI.VM.Find.FindVM`), the view model holds these items:

* the two fields with their text and cursor, and which field is active
* the match count, and if it is an error
* the buttons with their state. Each button has a terminal label (`[Aa]`) and a codicon.

Each painter keeps its own geometry, and returns the rectangles of its targets with its drawing. The
bar of the terminal aligns bracketed labels to the right, and shortens its hint before its count.
The widget of VS Code is 419 points wide, with the option toggles in the input. A shared box model
with two projections was considered and rejected. The two geometries do not derive from each other.
A common geometry is wrong for one painter, or carries both.

```lean (name := uiVmEx)
open Ideil.Core Ideil.Term Ideil.UI in
#eval do
  let f : FindState :=
    { query := "foo", regex := true, current := some 1,
      hits := #[(⟨0, 0⟩, ⟨0, 3⟩), (⟨2, 1⟩, ⟨2, 4⟩)] }
  let vm := VM.Find.ofFind f
  IO.println s!"count {vm.count}"
  for b in vm.buttons do
    IO.print s!"{b.label}{if b.on then "*" else ""} "
  IO.println ""
  let bar : Rect := { x := 0, y := 22, w := 80, h := 1 }
  for (t, r) in CellFind.cellHits vm bar do
    IO.print s!"{VM.Named.name t}@{r.x} "
```

```leanOutput uiVmEx
count 2/2
[↑] [↓] [Aa] [ab] [.*]* [×]
find@0 find.input@0 find.prev@53 find.next@57 find.case@61 find.word@66 find.regex@71 find.close@76
```

The contract for a converted surface has these parts:

* `compute s` builds the view model one time for each frame (`none`: the surface is not shown).
  Content that depends only on static tables, such as the rows of the key reference, is calculated
  one time for the full run.
* The cell painter (`CellFind`, `CellHelp`) returns its hit rectangles in cells.
* The pixel painter (`PxFind`, `PxHelp`) first places its targets (`hits`, pure geometry), then
  draws over them (`ops`). It decides hover by *target* (the topmost target under the pointer),
  never by a second rectangle test. The hit order is the paint order: containers first, then what is
  on them.
* The `hitOf` of the pixel painter tells which cell each target stands for. It takes this from the
  rectangles of the cell painter, and its layer joins the hit map.
* The reducer asks the cell hit map ({name}`Ideil.UI.VM.CellHit.CellMap`) what a cell *is*. It does
  not derive the geometry of the painter again.

A conversion of a surface does not make the code shorter. The two converted surfaces added code,
mostly the types and docstrings of the view model. The other surfaces keep their twins by decision.
A conversion gives one hit path with typed targets. It also gives an import order in which the
reducer sees the rectangles of the painters. A surface is converted only when it is reworked for
other reasons.

The steps of a conversion are:

1. Write down what the old function from point to cell returns for each target, with its
   fall-throughs.
2. Add the view model with its `Target` type, whose names are the same as the current names.
3. Add the cell painter and its entry in the cell hit map.
4. Make the mouse rules of the reducer use the cell hit map.
5. Write `hits`, `ops` and `hitOf` of the pixel painter.
6. Replace the layer, the action and the targets of the surface in the hit map.
7. Delete the twins.
8. Show that nothing moved. The hit digests below and the check names of the three test suites do
   not change, and the goldens are identical to the pixel.

# Testing
%%%
tag := "arch-ui-chrome-tests"
%%%

The chrome is checked at three levels:

* The stub suite draws frames on a recording backend, and checks the operations and the named
  targets.
* A digest golden pins the hit map. For a matrix of chrome states, it probes a grid of window
  points. It records what a press, a drag and a hover do at each point. Thus a refactor of the hit
  path must leave every digest unchanged.
* Golden images of the real window compare the composed frames with recorded references, to a small
  tolerance ({ref "arch-testing-gui"}[Scripted GUI Runs]).

# Modules
%%%
tag := "arch-ui-chrome-modules"
%%%

: {api}`Ideil.UI.Layout.Px`, {api}`Ideil.UI.PxFrame`, {api}`Ideil.UI.PxChrome`

  * the measured geometry, the metrics of VS Code, the tiles and the composed layout
  * how cells and points meet
  * the operations of the frame and the status bar.

: {api}`Ideil.UI.PxTitle`, {api}`Ideil.UI.PxSide`, {api}`Ideil.UI.PxTabs`, {api}`Ideil.UI.PxCrumbs`,
  {api}`Ideil.UI.PxGutter`, {api}`Ideil.UI.PxScroll`, {api}`Ideil.UI.ListSlider`

  The surfaces of the window frame.

: {api}`Ideil.UI.PxPanel`, {api}`Ideil.UI.PxPanelList`, {api}`Ideil.UI.PxInfo`,
  {api}`Ideil.UI.PxInfoBody`, {api}`Ideil.UI.PxWelcome`, {api}`Ideil.UI.PxWeb`,
  {api}`Ideil.UI.PxImage`, {api}`Ideil.UI.PxDiff`, {api}`Ideil.UI.PxCad`,
  {api}`Ideil.UI.PxCadSelect`, {api}`Ideil.UI.PxSketch`, {api}`Ideil.UI.PxRing`

  The surfaces of the panes and pages.

: {api}`Ideil.UI.PxPick`, {api}`Ideil.UI.PxMenu`, {api}`Ideil.UI.PxDialog`, {api}`Ideil.UI.PxHover`,
  {api}`Ideil.UI.PxFind`, {api}`Ideil.UI.PxHelp`

  The surfaces of the overlays.

: {api}`Ideil.UI.UiText`, {api}`Ideil.UI.Codicon`, {api}`Ideil.UI.PxIcons`, {api}`Ideil.UI.IconGap`

  The UI font metrics, the generated icon table, the file and symbol icons, and the icon gaps.

: {api}`Ideil.UI.PxTargets`

  The named targets, the targets file and the tooltips.

: {api}`Ideil.UI.VM.Types`, {api}`Ideil.UI.VM.Hit`, {api}`Ideil.UI.VM.CellHit`

  The vocabulary of the view models (surfaces, point hits, layers, actions), the hit map of the GUI,
  the cell hit map.

: {api}`Ideil.UI.VM.Find`, {api}`Ideil.UI.VM.Help`, {api}`Ideil.UI.CellFind`,
  {api}`Ideil.UI.CellHelp`

  The two view models and their cell painters.
