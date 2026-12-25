/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import Manual.Meta
import Ideil.UI.App
import Ideil.UI.PxFrame
import Ideil.UI.EngineWorkers

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open IdeilManual

#doc (Manual) "Layout and Cell Views" =>
%%%
tag := "arch-ui-views"
htmlSplit := .never
%%%

A frame is a pure function of the state. It has three steps:

1. The *layout* tells where each pane goes, in cells.
2. `prepareFrame` updates the caches that a frame uses.
3. The *views* draw the state into a {name}`Ideil.Term.Screen` ({ref "arch-term-screen"}[The
   Screen]).

The terminal shows that grid as it is. The GUI shows the same grid, composed with its pixel chrome
({ref "arch-ui-chrome"}[Pixel Chrome and Hit Testing]). Thus the two front ends draw all that this
chapter describes.

# The Layout
%%%
tag := "arch-ui-views-layout"
%%%

In the terminal, IDEiL calculates the layout in cells. {name}`Ideil.UI.Layout.compute` is geometry
and nothing else. It calculates a {name}`Ideil.UI.Layout`, one {name}`Ideil.UI.Rect` for each pane,
from these inputs:

* the layout preferences ({name}`Ideil.UI.LayoutPrefs`): which panes are shown and how wide, the
  height of the panel, the command bar, the chrome switches
* the window size
* the number of open documents, and the build panel.

```
| command bar (GUI, or IDEIL_COMMAND_BAR)                      |
| side | tab bar (with 2+ documents)                | infoview |
| bar  | breadcrumbs                                |          |
|      | gutter | text …                            |          |
|      |-- panel (tabs, then the active tab's body) ----------|
|      | find bar (when open)                                  |
| message line                                                 |
| status bar                                                   |
```

{name}`Ideil.UI.layout` gives it the state. Each view, each mouse rule and each scroll calculation
reads the same rectangles. Thus IDEiL never draws a pane in one place and hits it in a different
place. The split views of the GUI, in cells, give the sizes of the panes
({ref "arch-ui-views-splitview"}[The Split View]):

* the row of side bar, editor and infoview ({name}`Ideil.UI.Layout.cellRow`). The editor is High,
  and the infoview is Low with at least 20 columns. Thus the infoview gives way before the editor
  goes under 30.
* the editor groups ({name}`Ideil.UI.Layout.cellGroups`): proportional, each group at least 30
  columns
* the column of editor and panel ({name}`Ideil.UI.Layout.cellColumn`). The panel gives way before
  the editor goes under three rows.

The window of the GUI clips the panes that go past its edge. A terminal cannot clip a pane at its
edge. Thus the terminal first decides which panes it shows:

* the panel, not below twelve rows
* the side bar, not below a hundred columns, and not where it makes the editor or the infoview
  narrower
* the infoview, not where it no longer fits next to a usable editor
* the split, not below 80 editor columns.

A window below the minimum shows one line that tells this. The terminal tests fix the geometry of a
plain 80 × 24 terminal. The text is at column 6, 74 wide and 22 high. The message line is on row 22,
and the status bar on row 23.

```lean (name := uiLayoutEx)
open Ideil.UI in
#eval do
  let p : LayoutPrefs :=
    { sidebar := true, infoview := true }
  for cols in [160, 99, 80] do
    let l := Layout.compute p cols 30 1 {}
    let (a, b, c) := (l.sidebar.w, l.text.w, l.infoview.w)
    IO.println s!"{cols}: side {a}, text {b}, infoview {c}"
```

```leanOutput uiLayoutEx
160: side 28, text 86, infoview 40
99: side 0, text 53, infoview 40
80: side 0, text 34, infoview 40
```

{name}`Ideil.UI.Layout.hit` answers the other question: to which region a cell belongs. The regions
are the text, the gutter, a border, a tab and a panel row. The mouse rules of the reducer start
there. In the GUI, the hit of a border takes one more cell on each side. The reason is that a border
of one cell is hard to grab with a pointer.

With pixel chrome, IDEiL makes the same {name}`Ideil.UI.Layout` in the opposite direction. It lays
out the panes in points, and calculates the cells from them
({ref "arch-ui-views-points"}[The Point Layout]).

# The Split View
%%%
tag := "arch-ui-views-splitview"
%%%

{name}`Ideil.UI.SplitView` is the layout of VS Code for a row or a column of panes. It is ported
from `splitview.ts` of Code-OSS (MIT). The references of the module and {file}`docs/THIRD-PARTY.md`
name the files and the commit. Each view has a minimum, an optional maximum, a priority and a snap
flag.

When the container changes size ({name}`Ideil.UI.SplitView.layout`), the change goes to the High
views first and to the Low views last. Each view is clamped to its limits. Look at the workbench
row. The activity bar is fixed, and the side bar is Low with 170 points and snap. The editor is High
with 220, and the infoview is Low with 170. In that row, a window resize moves only the right edge
of the editor, until the editor is at its minimum.

A proportional split view (the editor groups) keeps the saved share of each view instead. Thus the
ratio of a split stays the same at any window size. When all views have size zero, their shares
are an even split ({name Ideil.UI.SplitView.proportionalOf}`SplitView.proportionalOf`). Thus the
layout does not depend on the order in which IDEiL got to it.

A dragged sash ({name}`Ideil.UI.SplitView.dragTo`) moves the views on the two sides of it. A drag of
a snap view more than half its minimum below that minimum hides it, and IDEiL remembers its size. A
drag back shows it at the size that it had.

As in Code-OSS, a container smaller than the minimums of the views overflows. IDEiL does not hide
views to make them fit. The window of the GUI clips the overflow at its edge. The terminal, which
cannot clip, selects its panes before the layout ({ref "arch-ui-views-layout"}[The Layout]). The
caller gives the unit: points in the GUI, cells in the terminal.

```lean (name := uiSplitEx)
open Ideil.UI SplitView in
#eval do
  let row := SplitView.ofViews
    [(Part.activityBar 48, 48), (Part.sideBar, 196),
     (Part.editorW, 1256)] 1500
  for w in [1500, 900, 460, 400] do
    IO.println s!"{w}: {(row.layout w).sizes}"
```

```leanOutput uiSplitEx
1500: [48, 196, 1256]
900: [48, 196, 656]
460: [48, 192, 220]
400: [48, 170, 220]
```

The module is written for proof: folds over lists and structural recursion, natural-number sizes,
exact proportions. Its tests check, over generated split views, the properties that a proof can
state:

* Each view is in its limits.
* The sizes add up to the container, when the limits permit it.
* A resize changes only the High view, while that view stays in its limits.
* A layout to a different size and back gives the first sizes, when nothing was clamped.
* A proportional layout depends only on the saved proportions.

# The Point Layout
%%%
tag := "arch-ui-views-points"
%%%

With pixel chrome, {name}`Ideil.UI.layout` does not start from a cell grid. It lays out the window
in points with three split views ({api}`Ideil.UI.Layout.Points`), as the workbench of VS Code does:

: The root row

  * the activity bar (fixed)
  * the side bar (Low, at least 170 points, snap)
  * a gap
  * the editor part (High, at least the minimum of its groups)
  * the infoview (Low, at least 170 points)
  * the margin of the window.

  A window resize thus goes only to the editor part while each group is wider than 220 points. Thus
  the left edge of the editor and its text do not move. Then the side bar gives way, and then the
  infoview. Below the sum of the minimums, the views overflow the window and are cut at its right
  edge. A resize hides nothing.

: The editor groups

  A proportional split view in the editor part. Two groups keep the ratio that they got, each at
  least 220 points wide.

: The editor column

  The editor card (High, at least 70 points high), a gap and the panel card (at least 77 points).
  They are between the top edge of the cards, under the title row and the trust banner, and their
  bottom edge.

```lean (name := uiPointsEx)
open Ideil.UI Layout.Points in
#eval do
  for w in [1500, 800, 700, 600] do
    let pn := panes
      { winW := w, top := 32, bottom := 868, side := 300,
        sideShown := true, split := .even }
    let (a, b, c) := (pn.side, pn.left, pn.right)
    IO.println s!"{w}: side {a}, groups {b} + {c}"
```

```leanOutput uiPointsEx
1500: side 300, groups 571 + 571
800: side 300, groups 221 + 221
700: side 202, groups 220 + 220
600: side 170, groups 220 + 220
```

The cells follow ({name}`Ideil.UI.Layout.Points.cells`):

* Each pane gets the columns that fit in its points.
* The editor gets the rows that fit in its card, under the tab strip and the breadcrumbs.
* The panel gets the rows under its header.
* What is left over, less than one cell, is the part of the next row that a pane that scrolls by
  points shows there ({ref "arch-ui-pane-scroll"}[Pixel Scrolling in the Panes and Lists]). In the
  other panes, it is padding.

A sash drag is measured from the point where the pointer was pressed
({name}`Ideil.UI.State.sashDragTo`, the sash of VS Code). The automatic height of the panel is a
third of the window ({name}`Ideil.UI.State.pointInput`). The grid of the reducer is the sum of the
cells of the panes. Thus it is a result of the layout, and the `cols` and `rows` of the state only
keep a copy of it. {name}`Ideil.UI.Layout.compose` then puts the cards at the points of the panes
({ref "arch-ui-chrome-layout"}[Units and the Composed Layout]).

The state does not keep the split views. Each layout builds them again from the sizes of the panes
in points (the layout preferences) and the size of the window. This gives what the long-lived split
views of VS Code give.

The reason is that a change of size goes to the editor part first. That part has no maximum, so it
always holds what the others leave. For this, the sizes that a layout gives become the sizes of the
panes one time each frame ({name}`Ideil.UI.State.syncPanePts`). Thus a side bar that gave way to a
narrow window keeps that width when the window becomes larger again, as in VS Code.

IDEiL uses a split view that it built again as it is, if it already fills the window with each view
in its limits ({name}`Ideil.UI.SplitView.laidOut`). The layout runs many times each frame, and this
is so in each frame in which no pane gives way. Thus the layout is a function of the state and a
size in points and nothing else. {name}`Ideil.UI.PxFrame.sized` lays out a state for any rectangle.

A dragged border goes through the same split views ({name}`Ideil.UI.State.sashDragTo`). The drag
starts at the edge of the pane. Each motion resizes from the sizes at the start of the drag. The
side bar snaps shut more than half its minimum below 170 points.

# Drawing a Frame
%%%
tag := "arch-ui-views-render"
%%%

{name}`Ideil.UI.render` draws the state into a new screen. It paints the panes in a fixed order. The
order is the tab bar, the breadcrumbs, the side bar, the editor and the other group of the split
editor. Then the infoview, the panel, the find bar, the message line, the status bar and the command
bar. Then it paints the overlays on top. These are the key reference, a dialog, a popup, the quick
pick, the context menu, and the hover and completion pop-ups.

It puts the cursor, or hides it when an overlay or a special tab has no caret. It also collects the
layers of the GUI:

* the decorations: the edge lines of the panes, the outlines of the tabs, rounded boxes for the
  overlays, scrollbar thumbs
* the images
* the rectangles of the web views.

The cell painters are split by area. The areas are the status bar and the message line, the editor
area, and the bars above it. Others are the side panes and the split editor, and the overlays.
{api}`Ideil.UI.View` composes them. A painter gets the screen, the state and the layout, and returns
the screen. It reads the theme for each color ({ref "arch-ui-themes"}[Themes]), and nothing else of
the outside world.

```lean (name := uiRenderEx)
open Ideil.Core Ideil.Term Ideil.UI in
#eval do
  let msg := "unknown identifier 'foo'"
  let d : Diag :=
    { start := ⟨1, 4⟩, stop := ⟨1, 7⟩, severity := .error,
      message := msg }
  let b := Buffer.ofString "def x := 1\ndef foo := bar"
  let doc : EditorDoc :=
    { buf := b.setCursor ⟨1, 5⟩, diagnostics := #[d] }
  let s := (State.ofDoc doc 44 7).prepareFrame
  let scr := render s 44 7
  for r in [0:7] do IO.println s!"|{scr.rowText r}|"
```

```leanOutput uiRenderEx
|   1  def x := 1                            |
|   2 Edef foo := bar  unknown identifier 'f…|
|                                            |
|                                            |
|                                            |
|error: unknown identifier 'foo'             |
|IDEiL  untitled.lean  Ln 2, Col 6           |
```

The frame shows these parts:

* The gutter holds the line numbers and a marker column (the `E`).
* After the line, the *error lens* repeats the diagnostic, cut to the width.
* The message line shows the full diagnostic under the caret, wrapped onto a few rows if
  necessary.
* The status bar shows the file and the position. With the chrome on, it also shows the branch,
  the problem counts, the blueprint, the engine and the kernel.

In the GUI, the marker cell stays blank, and the pixel chrome draws an icon there instead. A letter
immediately before the code can read as part of the code. If a message does not fit its rows
({name}`Ideil.UI.messageRows`), IDEiL shows the short form that came with it
({name}`Ideil.UI.State.withMessageShort`, which tells its qualification first). If there is no
short form, IDEiL cuts the message with `…`. {name}`Ideil.UI.State.recentMessages` keeps the recent
messages for Notifications: Show Recent Messages.

With the pixel chrome, there is no message line:

* `View.render` writes no message rows.
* A message is a toast ({name}`Ideil.UI.PxDialog.toastOps`). {name}`Ideil.UI.PxDialog.toastFit`
  makes the same choice. The hover of the toast shows the full message exactly when the toast does
  not show it completely ({name}`Ideil.UI.PxDialog.toastFull?`).
* The diagnostic at the caret is in the error lens and the Problems panel.

The composed frame keeps the cell cursor only next to its point
({name Ideil.Term.Screen.cursorPt}`Screen.cursorPt`). A renderer that found no point can draw the
cell cursor at its raw canvas cell.

# The Editor Rows
%%%
tag := "arch-ui-views-rows"
%%%

IDEiL draws a text row in one pass over its *display map* ({ref "arch-ui-math-map"}[The Display
Map]). This is the buffer columns of the line from the horizontal scroll on. They are text segments
drawn cell by cell and, with the math preview, concealed formulas drawn as their rendered cells.

The style of each cell is the result of *decoration layers* applied in order, and a later layer
wins. The layers are these:

* the syntax colors and the semantic tokens
* the current line, indent guides and the git marks
* the selection, the find matches and the bracket pair
* the pending Unicode abbreviation
* the underlines of the diagnostics, and the error lens. Last, IDEiL replaces a bidirectional or
  invisible character ({name}`Ideil.Core.Invisible.kind?`) with its marker in the warning color, in
  a box with pixel chrome. Each layer has the buffer column as its key, never the screen column.
  Thus wide characters and concealed formulas do not move a decoration onto the incorrect text.

IDEiL draws a very long line only up to {name}`Ideil.Core.Text.renderLimit` (10,000 codepoints),
as `editor.stopRenderingLineAfter` of VS Code does. The `LineMap` of the line holds these items:

* the drawn part ({name Ideil.Core.Text.shownPart}`Text.shownPart`)
* the length `len` of the full line
* the cells of the `Show more (…)` marker after it (`DisplayMap.overflowMark`, `overflowCells`,
  {name Ideil.UI.LineMap.markCells}`LineMap.markCells`,
  {name Ideil.UI.LineMap.isCut}`LineMap.isCut`).

`toDisplay` of a column past the drawn part is the end of the drawn line, and the caret is drawn
after the marker. `toBuffer` of a cell past the text is the end of the line. Thus a click after the
marker puts the caret there.

A press on the marker ({name Ideil.UI.State.onLongLineMark}`State.onLongLineMark`,
{name Ideil.UI.State.showWholeLines}`State.showWholeLines`) sets
{name}`Ideil.UI.EditorDoc.renderAll` for the tab. This is the `stopRenderingLineAfter` of -1 of VS
Code for that editor. {name}`Ideil.UI.LineMap.identityAll` then maps its long lines. It uses a
window of `2 * renderLimit` codepoints from {name Ideil.UI.LineMap.base}`LineMap.base`, which is the
multiple of `renderLimit` at or before the scroll, with no marker.

`fitFrom` measures the full line from its end. A frame costs what the window costs, at any line
length. This was measured at 2,000,000 characters (`LongLine.timing`). A horizontal wheel step in
the middle of the line is as fast as on a line of 2,000 characters.

A line of {name}`Ideil.Core.Text.tokenLimit` (20,000) codepoints or more is not tokenized
({name Ideil.Core.Text.tooLongToLex}`Text.tooLongToLex`), as with `editor.maxTokenizationLineLength`
of VS Code. On such a line:

* Each `scanLine` returns no spans and the state without change.
* {name Ideil.Lang.MathScan.scanLine}`MathScan.scanLine` and `inMathAt` do the same.
* {name Ideil.UI.SemLines.forLine}`SemLines.forLine` gives it no tokens.

The horizontal clamp reads each line from its drawn end back over the cells of the room
(`maxScrollCol`, `scrollColAllowed`). For the rows that fit, it uses
{name Ideil.UI.State.fitFrom}`State.fitFrom` and `fitCount`. The reveal of the math preview in
`ensureVisible` finds its scroll by halving. All that quotes a line reads only what it shows.
Examples are {name Ideil.Core.Text.window}`Text.window` (by bytes on an ASCII line), `cutForView`,
`lineEndFrom` and `cutLongLines`. Others are {name Ideil.Core.Buffer.wordWindow}`Buffer.wordWindow`,
and the `previewAfter` of 250 characters after the match of a Search row.

The other tab kinds have their own painters:

* the two halves of a diff
* the toolbar and box of the image tab
* the laid-out rows of the Markdown preview
* the theme editor
* the Welcome page
* the toolbar of a web tab. Display formulas take their own rows below their line. Thus a screen row
  is a pair of a buffer line and a sub-row ({name Ideil.UI.State.viewRows}`State.viewRows`).

An image that PILean generated holds the declaration that made it. {api}`Ideil.UI.ImageSource`
reads that record from the first bytes of the file. The read is bounded: PNG `iTXt` chunks before
the image data with their CRCs, a GIF comment, an SVG element.
{name Ideil.UI.ImageSource.manifestVerdict}`ImageSource.manifestVerdict` decides what a
`manifest.json` next to the file says, over the bounded JSON reader of
{api}`Ideil.UI.ImageManifest`. That reader reads all the formats of the manifest that PILean
writes. In the current format, it also does the checks of the files of each motion that the reader
of PILean does. `manifestVerdict` gets the SHA-256 of the bytes that the `readImage` of the shell
read one time. The `imageVerdict` of the shell looks only in folders of the real path of the image,
up to the real top of the workspace.

The same bytes go to the texture cache of the GUI through {api}`Ideil.UI.App.ImageStore`, keyed by
that hash. Thus the picture is of the bytes about which the verdict is. `pollImages` compares the
open image files with their stamps and reads a changed file again. The image tab draws
{name Ideil.UI.ImageSource.row}`ImageSource.row` on its bottom row. {api}`Ideil.UI.RunImageSource`
changes a press on that row, or `g`, into the declaration lookup that a `lean:decl/` link takes.

# Hidden Lines and Rows
%%%
tag := "arch-ui-views-folding"
%%%

A tab can hide lines of its document. The document, its history and the diagnostics do not know
about it. Only the map from lines to rows on the screen changes.

* {name}`Ideil.UI.FoldMap` is that map. It has sorted bands of lines. A band can hide its lines,
  and can have rows above them (a header) and below them (a form). Without bands, a line is its own
  row, and the editor draws as if there were no map.
* {name}`Ideil.UI.Folding` is the field of the tab that says what is hidden: the closed folds, or
  the rows of a Lean file with the open and closed ones.
  {name Ideil.UI.EditorDoc.withText}`EditorDoc.withText` is the place where the text of a tab
  changes. It moves the folds and the rows by the difference of the two texts, so an edit reads
  again only the commands around it.
* The rows come from the text, not from the engine ({api}`Ideil.UI.CommandRows`). Every line is in
  one row, so nothing can be hidden without a header that stands for it.
* The scroll position is a line and a row of its group. Thus it stays correct when lines above it
  open or close.
* A caret in a hidden line opens what hides it when the editor scrolls to it. This serves find, Go
  to Definition, Next Problem and undo. A caret that stands for a row is the exception
  ({name Ideil.UI.State.atHeader}`State.atHeader`): the keyboard is with the header of the row, open
  or closed. {name Ideil.UI.State.headerKey}`State.headerKey` takes the keys that go from header to
  header, and a command of the caret changes no text from there.

# Frame Caches
%%%
tag := "arch-ui-views-caches"
%%%

The views do no lexing and no search. {name}`Ideil.UI.State.prepareFrame` calculates one time all
that is expensive in a frame, and keeps it in a cache in the tab. The shell loop calls it before
each frame. The views only read the caches.

: The highlight cache ({name}`Ideil.UI.HighlightCache`)

  The scanner state at the start of each line ({ref "arch-lang-model"}[The Line-Scanner Model]),
  valid up to a line. An edit splices the cached states at the changed lines, so that the unchanged
  suffix keeps its states, and lowers the valid mark. The next frame lexes again from there towards
  the bottom of the screen. It stops early when the end state of a line lexed again is equal to the
  stored state. The stored chain after that line must also be consistent. Thus an edit that does not
  open or close a comment or a string lexes again little more than the lines that it touched.

  IDEiL finds a buffer that changed outside an edit (undo, a reload) when it compares the lines. For
  an unchanged line, this is one pointer comparison. The edit finds its changed lines one time
  ({name}`Ideil.Core.LineDiff`).

  The cache keeps that change for its last few versions ({name}`Ideil.Core.LineLog`). The caches
  that follow it (the math spans, the scan for invisible characters) take from there the change
  after their own version. Thus a keystroke at the end of a file of 500,000 lines compares its lines
  one time, not one time for each cache. A cache writes an entry only when it changes. The reason is
  that the state of the GUI is shared with other threads, and a write to a shared array copies all
  of it.

: Far from the exact states: the guessed window and the catch-up

  A frame lexes at most a budget of lines past the exact states ({name}`Ideil.UI.FarLex`, 1,000
  lines). A jump far down a large file shows the visible lines from a guessed window instead.
  Examples are a jump to the end, Go to Line, and a drag of the thumb of the scroll bar. IDEiL lexes
  them over the current text from the first state of the language, 1,000 lines above the view.

  The math spans start 200 lines above. This gave the exact start state at each of 25,276 lines
  sampled across Mathlib. With 200 lines, 31 were incorrect. IDEiL cuts the window at each change
  above its lines. Thus it never holds a state of an earlier text.

  After such a frame, the shell asks for the catch-up ({api}`Ideil.UI.LexAhead`,
  {api}`Ideil.UI.RunLexAhead`). A task lexes and scans the remaining part of the text. The reducer
  takes its answer when it is for the current text of the tab. When edits came in meanwhile, the
  reducer starts the next task from it, through the change after its version. Thus typing during
  the catch-up costs the task only the lines that changed.

  Each task has a job number ({name}`Ideil.UI.State.jobSeq`, never given two times in a run). The
  tab that asked for the task takes its answer by that number, for any current path of that tab.
  The same is true for the outline tasks of a large file. A tab closed and opened again, or an
  `untitled-1.lean` used again, never takes the answer of the closed text. Save As during a
  catch-up does not wait for the next one.

  Until the answer arrives (about 1.2 s for 500,000 lines on a quiet machine), a wrong guess shows
  incorrect colors on the visible lines. Nothing on the main thread is linear in the line count.

: The spans of the visible rows

  The token spans of the rows on the screen, with the semantic overlay applied, and the bracket pair
  at the caret. They hold the generation of the text for which they were made. A view that sees a
  different generation ignores them, and does not draw stale colors.

: Semantic tokens ({name}`Ideil.UI.SemLines`)

  The tokens of the engine for each line, together with the text of each line for which they were
  calculated. IDEiL uses the tokens of a line only while its text is unchanged. It has a fallback
  for lines that an insertion or deletion only moved. Thus a token never gives a color to text for
  which it was not calculated.

: The math spans and the enclosing symbols

  The formulas of the lines down to the bottom of the screen, and the outline symbols around the
  caret (the breadcrumbs). IDEiL calculates each again only when the text or the caret moved. The
  cache of the symbols ({name Ideil.UI.EditorDoc.encCache}`EditorDoc.encCache`) also holds the index
  of the innermost symbol ({name Ideil.UI.EditorDoc.currentSymIdx?}`EditorDoc.currentSymIdx?`,
  `enclosingIdx`, `encEntry`). The highlight of the outline reads it
  ({name Ideil.UI.Chrome.currentSymbol?}`Chrome.currentSymbol?`), and does not search the outline
  each frame. The math cache also lists the lines that end display math. Thus the scrollbar of the
  editor adds the block rows of those lines only, not of each line above the view.

: The bidirectional and invisible characters ({name}`Ideil.Core.Invisible.Scan`)

  For each line of each open text tab, how many such characters it holds and where the first one is.
  Also the summary of the document, from which IDEiL makes the row of the Problems tab for the file.
  The lines that the text shares with the last frame keep their counts (the common prefix and
  suffix, one pointer comparison for each line).

  IDEiL reads again only the lines between them, and, of a line changed in place, only the part that
  the edit changed. IDEiL skips the scan of a tab when it already holds the exact lines of the tab.
  {name Ideil.Core.Invisible.Scan.update}`Invisible.Scan.update` always ends with the lines to which
  it was brought. Thus IDEiL compares a background tab reloaded from disk one time.

The rule that `prepareFrame` is the only place that lexes keeps the reducer cheap: a key press does
not lex. It also makes the cost of a frame proportional to what changed and what is visible.

# Scrollbars
%%%
tag := "arch-ui-views-scrollbars"
%%%

The GUI has scrollbars on the editor, the file tree, the infoview and the panel. The terminal has
none, and the wheel and the keys scroll there. Their geometry is pure and in cells
({name}`Ideil.UI.Scrollbar.thumb`). There is a track of one cell at the right edge of the pane, and
a thumb sized by the visible fraction.

A press on the thumb starts a drag. A press above or below it scrolls so that the thumb is centered
on it. The press also starts a drag there ({name}`Ideil.UI.Scrollbar.jump`, the default of VS Code).

The pixel chrome draws the overlay sliders of VS Code over these cells, and moves them by points
({ref "arch-ui-pane-scroll"}[Pixel Scrolling in the Panes and Lists]). The cell events of the
terminal keep these cell rules. The quick pick, the Library page and the list of the theme designer
draw their slider in points, with one shared model ({name}`Ideil.UI.ListSlider`). The lists of
VS Code also have this slider, and the pointer drags it like the sliders of the panes.

# Testing
%%%
tag := "arch-ui-views-tests"
%%%

These tests cover the views:

* The layout is tested at many sizes, also at the collapse thresholds and the fixed 80 × 24
  geometry.
* The point layout is tested through the stub shell's own frames. The tests drag a window from
  1500 to 600 points and drag sashes by pointer events. They also check the derived cells at three
  cell sizes.
* The views are tested when they render states. The tests compare rows of text, styles and
  decorations.
* The highlight cache is tested when its incremental results are compared with a full lex after
  random edits.
* The pty suite compares the full screen of the terminal editor with expected text.
* The golden images of the GUI compare the composed frames
  ({ref "arch-testing-gui"}[Scripted GUI Runs]).

# Modules
%%%
tag := "arch-ui-views-modules"
%%%

: {api}`Ideil.UI.Layout`, {api}`Ideil.UI.Layout.Rect`, {api}`Ideil.UI.Layout.Cells`

  The umbrella. `Rect` in cells and `PxRect` in points. The preferences,
  {name Ideil.UI.Layout.compute}`Layout.compute` (the layout of the terminal on the split views,
  in cells), the hit regions and the composition into the pixel layout.

: {api}`Ideil.UI.Layout.SplitView`

  The split-view layout of VS Code for a row or a column of panes, in any unit. Layout by priority
  or proportion, sash drags with snap, hidden views with their cached size, the workbench part
  table.

: {api}`Ideil.UI.Layout.Points`

  The layout of the GUI in points on three split views, and the cell layout that comes from it.

: {api}`Ideil.UI.State.Layout`, {api}`Ideil.UI.State.Frame`, {api}`Ideil.UI.State.TabStrip`

  The layout, hit tests, scrolling and resize of the state. `prepareFrame` and the decoration
  hooks. The labels and widths of the tab strip, in cells and in points.

: {api}`Ideil.UI.Folding`, {api}`Ideil.UI.State.Fold`, {api}`Ideil.UI.RunFold`,
  {api}`Ideil.UI.FoldRanges`

  What a tab hides and how an edit moves it. The changes to it on the state. The commands, the
  chevrons and the mark of a closed fold. The ranges of a file that can be closed.

: {api}`Ideil.UI.CommandRows`, {api}`Ideil.UI.RowHeaders`, {api}`Ideil.UI.PxRows`

  The commands of a Lean file read from its text. What the header of each row on the screen shows.
  The cards and headers of the GUI, and the place of a block below a row.

: {api}`Ideil.UI.View`, {api}`Ideil.UI.View.StatusBar`, {api}`Ideil.UI.View.Editor`,
  {api}`Ideil.UI.View.Bars`, {api}`Ideil.UI.View.Panes`, {api}`Ideil.UI.View.Overlays`

  `render` and the decorations. The status bar and message line. The editor area for each tab kind.
  The tab bar, breadcrumbs and command bar. The infoview, side bar, panel and split. The overlays.

: {api}`Ideil.UI.Composition`

  The text that an input method composes, written at the caret of the editor, the rectangle of the
  candidate window, and the text before the caret for the input method
  ({ref "arch-gui-marked-text"}[Marked Text]).

: {api}`Ideil.UI.AccessibleText`

  The text of a tab, its selection and its positions in UTF-16 units, as the accessibility functions
  of macOS count them. No window gives this text to macOS yet. Only tests use the module.

: {api}`Ideil.UI.EngineWorkers`

  The engine workers kept for the open documents. The engine item of the status bar lists them in
  its hover, and *Lean: Show Engine Workers* lists them on the message line
  ({ref "arch-engine-pool"}[A Worker per Open Document]).

: {api}`Ideil.UI.Highlight`, {api}`Ideil.UI.Scrollbar`

  The incremental highlight cache and the semantic tokens. The geometry and state of the
  scrollbars.

: {api}`Ideil.UI.LexAhead`, {api}`Ideil.UI.RunLexAhead`

  The catch-up of the lexer in a task: its seed, the catch-up itself, and the rebase onto a newer
  text. The request for it after a frame that showed guessed lines, and the use of its answer.
