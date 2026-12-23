# The window chrome

The chrome is everything in IDEiL's window that is not text: the title row, the activity bar and the side bar,
the tab strips and breadcrumbs, the panel, the status bar, the popups, menus, dialogs and toasts, and the lists
inside them. In the macOS app it is drawn in window points, with VS Code's measurements and VS Code's colours;
in the terminal editor it is drawn in cells. This note describes what each element is and where its geometry and
colours come from. How points and cells meet (the composed frame, the hit map, the named targets) is the subject
of `pixel-chrome.md`, and the two view-model surfaces of `view-models.md`; scrolling by points is
`scrolling.md`.

Where the parts live:

- `Ideil/UI/Layout/Px.lean`: the measured window (`PxGeom`), VS Code's metrics as named constants (`VsM`), the
  composed layout (`PxLayout`, `PxTile`); `Ideil/UI/PxFrame.lean` composes a frame, including the cards
  (`PxFrame.cardOps`).
- One painter per element: `Ideil/UI/PxTitle.lean` (the title row), `PxSide.lean` (activity bar, side bar),
  `PxTabs.lean` (tab strips), `PxCrumbs.lean` (breadcrumbs), `PxGutter.lean` (gutter marks), `PxScroll.lean`
  and `ListSlider.lean` (sliders, sashes), `PxChrome.lean` (the status bar and the frame's list of operations),
  `PxPanel.lean`, `PxPanelList.lean` (the panel), `PxInfo.lean`, `PxInfoBody.lean` (the infoview's strip and
  body), `PxWelcome.lean`, `PxWeb.lean`, `PxImage.lean`, `PxDiff.lean` (pages and tabs), `PxPick.lean`,
  `PxMenu.lean`, `PxDialog.lean`, `PxHover.lean`, `PxFind.lean`, `PxHelp.lean` (the overlays), all under
  `Ideil/UI/`.
- Shared tables: `Ideil/UI/IconGap.lean` (icon-to-label gaps), `Ideil/UI/PxIcons.lean` (file and symbol icons),
  `Ideil/UI/Codicon.lean` (the icon font's code points), `Ideil/UI/PxTargets.lean` (named targets, tooltips).
- The cell-level chrome shared with the terminal: `Ideil/UI/Chrome.lean` (declaration marks, breadcrumbs, the
  outline section, indent guides, status items) and the decorations of `Ideil/Term/Screen.lean`.
- The native window: `c/ideil_gui_titlebar.m` (the unified title row), `c/ideil_native_pointer.c` (the press queue).
- The default theme: `Ideil/UI/ThemeVsCode.lean` (generated), `Ideil/UI/ThemeSpec.lean`, `Ideil/UI/RunTheme.lean`,
  `IdeilGui/Palette.lean`; the maintainers' reference is `docs/THEMES.md`.

The architecture chapter is `manual/Manual/Architecture/UiChrome.lean`.

## The problem

1. The app is meant to feel like VS Code to a user who knows VS Code: the same window structure, the same sizes
   to the point, the same default colours. The reference is VS Code's own published defaults, not a remembered
   picture of them.
2. The reducer, its mouse rules and the terminal editor work on a uniform character grid, and the terminal's
   output must not change because the app draws something in points. Every pixel element must therefore be a
   function of the same state, and a press on it must end in a cell rule the terminal also has.
3. Nothing in the chrome may cost frames while the user does nothing: an idle window draws no frame. An
   animation is allowed only when it ends by itself after a fixed time.
4. Some of IDEiL's pages (the key reference, the theme designer, the Welcome page's logo, the web tab of
   IDEiL's own sites) have no VS Code original and must still look like part of the same window.
5. IDEiL deliberately shows less than VS Code in two places: the status bar is hidden by default, and a web tab
   on one of IDEiL's own sites gets a slim row without an address. What the hidden parts said must still be
   available.

## The design

### Cards on a shell

The window follows VS Code's floating-panels workbench: the window background (the *shell*) is the title bar's
background, `chrome.titleBar` (VS Code's `modernUI.shellBackground`, which defaults to
`titleBar.activeBackground`), and each part is a card with a 1-point border and 8-point corners, 4 points apart.
`PxFrame.cardOps` draws the shell and the cards (activity bar, side bar, editor, panel) under the cell tiles.
When the window is not key and the preset is dark (the editor background's channels sum to at most 384), the
shell is the editor background, which is what VS Code's `titleBar.inactiveBackground` is in the dark presets
(Dark 2026 `#121314`, Dark Modern `#1F1F1F`); in a light preset the active colour stays.

The metrics are constants in `VsM`, each with its VS Code source in its docstring:

| Element | Points | VS Code source |
|---|---|---|
| Title row | 32 | the custom title bar's `DEFAULT_HEIGHT` |
| Restricted-mode banner under it | 26 | `BannerPart`'s height |
| Card gap and outer margin | 4 | `--modern-ui-floating-card-margin` (`spacing.size40`) |
| Card corner radius / small radius | 8 / 4 | `cornerRadius.large` / `cornerRadius.small` |
| Activity bar card | x 4, 44 wide; items 44 apart | `FLOATING_ACTIVITYBAR_WIDTH` 36 plus the 8-point lane |
| Editor tab strip (bottom border included) | 32 | `EDITOR_TAB_HEIGHT.modernUI` |
| Breadcrumbs | 22 | `BreadcrumbsControl.HEIGHT` |
| Side bar title, panel header | 35 | `TITLE_HEIGHT`, `HEADER_HEIGHT` |
| List and tree rows, section headers | 22 | `ITEM_HEIGHT` |
| Panel body padding | 12 | the terminal and output views' padding |
| Status area: padding, item band, padding | 2 + 22 + 4 = 28 | `.part.statusbar` 22 with the floating paddings |

The numbers were read from VS Code 1.145.2's workbench stylesheet and script and from a capture of its window
(a 2x display, measured in pixels and halved); the side-by-side harness measures behaviour against a later
pinned copy, 1.145.3 (`tests/parity/vscode/pins.txt`). The colours come from VS Code 1.146.0 through a vendored snapshot
(below). The editor font is Menlo 12 on 18-point lines; the caret is 2 points wide (`editor.cursorWidth`).

### The elements

Each painter draws over cells that the cell views still fill, and each drawn control stands for a cell of the
reducer's grid (`cellAt?` in each module), so a press reaches the same rule in the app and in the terminal. The
details, by module:

- **Title row** (`PxTitle`): the `≡` menu and Back / Forward at the left (dim when there is nothing that way),
  the command centre in the middle (`commandCenter.background` and its border, radius 6, 22 high, at most 38 %
  of the window and 600 points, the search icon and `file — workspace` at 12 points), the layout toggles at the
  right (`layout-sidebar-left`, `layout-panel`, `layout-sidebar-right` for the infoview). The row is unified with
  the native title bar: `c/ideil_gui_titlebar.m` gives the window a full-size content view under a transparent,
  title-less title bar, centres the traffic lights in the 32-point row (centres 17, 40 and 63 points from the
  left, re-placed whenever AppKit lays them out again), and reports an 80-point inset for the row's left items
  (0 in full screen; `PxGeom.titleInset`). A local event monitor sees every left press in the top 32 points
  first: on an IDEiL control (the rectangles Lean sends each frame, `PxTitle.noDrag`), on a traffic light or in
  the window's resize margin the press goes on as usual; elsewhere on the row it starts a window drag, and a
  double press zooms or minimises as the user's system setting says. The window title is not drawn by AppKit
  (the command centre shows it) but is still set, for the Window menu and Mission Control.
  `IDEIL_TITLEBAR=native` keeps the native title bar with IDEiL's row under it.
- **Activity bar** (`PxSide`): Explorer, Search, Source Control (a badge with the changed files), Blueprint,
  Documentation, and the Manage gear at the bottom; codicons of 24 points; the active view on
  `activityBar.activeBackground` as a rounded 32-point square. A press is an action: Explorer toggles the side
  bar, Search is Find in Files, Source Control opens the git menu, Blueprint is Blueprint: Open, Documentation
  is Help: Documentation (`Command.helpDocs`; icon `library`, beside Blueprint's `book`), the gear opens the
  Manage menu. Help: Documentation brings an open manual tab forward as it stands (`State.docsTab?`, the web
  tab whose site is the served manual's URL) and asks for the documentation server only when there is none, so
  a reader deep in the manual does not lose the page; the menu entry, the palette and the button run the same
  command.
- **Side bar** (`PxSide`): the 35-point title (`EXPLORER` at 11 points; New File, New Folder, Refresh on hover),
  then 22-point rows: the folder's section header (11 points, bold, upper case), the tree (indent 8 per level, a
  16-point twistie, the 16-point icon, the 13-point label, the git letter at the right), the OUTLINE section.
  The selection is `list.activeSelectionBackground` with the focus outline while the tree has focus, else the
  active file's row in `list.inactiveSelectionBackground`; hover rows `list.hoverBackground`; indent guides
  while the pointer is over the tree. A sash in points separates the tree and the OUTLINE section
  (`LayoutPrefs.outlinePt`, kept in the session): each keeps a header and at least one row, a row left over in
  part stays blank, folding keeps the height, and a double click gives back the automatic height (VS Code's
  sash double click). The Explorer's new-file, new-folder and rename inputs are drawn inline in the tree when
  the side bar shows the place (`State.treeInline?`): rename on the row, New Folder under the folder's row, New
  File after its sub-folders, with VS Code's validation messages; the keys are the reducer's quick-pick input,
  so the terminal keeps the centred prompt. A press elsewhere commits a valid name (else cancels) and then acts.
  IDEiL also refuses a `/` inside a name, and prefills a default name selected (`new-file.lean`,
  `new-folder`), so a mouse-only user can create a file without typing.
- **Tab strips** (`PxTabs`): VS Code's connected tabs: a 32-point strip on
  `editorGroupHeader.connectedTabsBackground` (no slot of its own; `chrome.widget`, the same value in Dark 2026,
  `#202122`), the active tab on the editor background joined to the editor, inactive tabs with 1 × 16 dividers;
  per tab padding 8, the icon 16, gap 6, the 13-point label, a 28-point actions slot (close button 16, shown on
  the active and hovered tab; a dirty tab shows a dot that turns into the close button on hover); the group
  actions (split, more) at the right, 26 apart. The tabs are the cell strip's tabs, each given the cells its
  pixel width needs, so drag, middle press, context menu and `‹ ›` are the cell rules. The strip's 3-point
  scrollbar thumb is draggable in the strip's bottom 4 points (`PxTabs.thumbEvents`, handled in the GUI shell).
  A Lean tab reserves 26 more points (`pxTabCheckW`) for its check mark, so tabs do not move as a check runs.
- **Breadcrumbs** (`PxCrumbs`): 22 points, from 20 in, 13-point text in `breadcrumb.foreground` (hovered
  `breadcrumb.focusForeground`), the file with its icon, symbols with their kind icons, `chevron-right` (16)
  between segments. The path comes from `Chrome.breadcrumbParts`: the path relative to the root, then the
  enclosing symbols, outermost first. A press on a folder opens quick open in it, on a symbol the outline pick.
  The Welcome page, the theme designer, the Library and a web tab of IDEiL's own sites have no breadcrumbs
  (`State.layoutPrefs`), as VS Code's resource-less pages have none.
- **Gutter marks** (`PxGutter`): the marker column's `E`, `W`, `I` and the light bulb become 9-point codicons
  (`error`, `warning`, `info`, `light-bulb`) in VS Code's glyph-margin colours, starting 3 points into the spacer
  cell, so they do not read as part of the code. The declaration marks (`Chrome.declMark`) are in the number
  column's leading cell; what they mean is `proved-and-marks.md`.
- **Infoview strip** (`PxInfo`): VS Code shows the Lean infoview as an editor group with one tab, so IDEiL's
  infoview gets the same 32-point strip with one active tab (`Lean InfoView`), the position dim after it,
  `(updating…)` while stale, and pin and pause as icon actions. Its body stays the reducer's uniform cell rows
  (`Infoview.render`, shared with the terminal), with the prose rows drawn by `PxInfoBody`.
- **Panel** (`PxPanel`, `PxPanelList`): a 35-point header with the tabs in 13-point title case on 24-point pills
  (`list.inactiveSelectionBackground`, radius 4), counts as badges, the actions at the right as icons. VS Code
  1.145.2 draws title-case pills, not the classic upper-case titles with an underline, and IDEiL follows the
  current one. A tab's own buttons (Refresh; Run, Clear, History; Cancel) are drawn in the header left of the
  actions, as VS Code keeps a view's actions in its title bar. Tabs that would reach the actions go behind a
  `...` button after the last pill that fits, whose menu lists them; the active tab always keeps its pill
  (`PxPanel.allPills`, `pills`, `toolbarLeft`). The body tile sits 12 points in from the card's edge. Search and
  References are drawn as VS Code's search view: a file row (chevron, icon, name, folder dim, count badge) above
  its match rows (the match on `editor.findMatchHighlightBackground`); a file row's twistie collapses it
  (`State.listCollapsed`, `PxPanelList.twistieEvents`, in the GUI shell only), a press elsewhere on it jumps to
  its first match, and the line number shows on the hovered and the selected row only. Sorries and Audit are
  flat rows with the glyphs as codicons. The Build output is the editor font, one row per output line, with an
  entry's `file:line:col` underlined in `editorLink.activeForeground` under the pointer. The scratchpad follows
  VS Code's Debug Console (the input under a 1-point rule after a `chevron-right`).
- **Diff tab** (`PxDiff`): a 1-point split line, `add` / `remove` / `diff-modified` indicators in the gutter, an
  overview ruler of the changed rows at the right edge; the line backgrounds stay cells.
- **Status bar** (`PxChrome`): a 22-point band in the 28-point status area on the shell colour, 12-point text,
  codicons of 16. The reducer keeps its status row (`View.statusText`); the painter cuts it into pieces at the
  separators (`|` and runs of two or more spaces) and lays them out by measured width with VS Code's paddings
  (`Placement.packed`: the left group from 12 + 3 points, the right group ending 15 from the edge). `hitCol`
  maps a point of the band back to the cell column `RunChrome.statusHit` reads, so a click in points and a
  click in cells reach the same item.
- **Web tab toolbar** (`PxWeb`): VS Code's Simple Browser bar: codicon buttons, the address in an input box,
  `Lean`, Open in Browser and Detach as labels with codicons.

### Popups, menus, dialogs, toasts

- **Quick pick** (`PxPick`): 600 points wide (`QuickInputController.MAX_WIDTH`, at most the window less 2 × 20),
  centred under the title row; `quickInput.background`, a 1-point `widget.border`, radius 8, the widget shadow;
  the input 26 high with `focusBorder`; rows 22, radius 3, padding 4, matched characters bold in
  `list.highlightForeground`; key bindings as key caps (11 points, a 1-point border, radius 3, padding 5).
- **Context menus** (`PxMenu`): radius 8, 4 points of padding; items 24 high with 4-point margins, the selected
  one on `menu.selectionBackground` with radius 6; the title from 24 points in, the key hint right-aligned and
  dim; separators in `menu.separatorBackground`; a submenu beside its parent's row, overlapping by 4. The menu
  opens at the cell the reducer anchored it to, moved to stay inside the window.
- **Hover and suggest widget** (`PxHover`): the hover has `editorHoverWidget.background` and border, radius 8,
  contents padded 4 / 8, at most 500 wide, the signature as a code block in the editor font, a rule, then the
  docstring's Markdown in the UI font at 13 on 19-point lines, and IDEiL's Go to Definition link in VS Code's
  hover status row (22 high). The suggest widget is 430 wide with rows of the editor's line height (18) in the
  editor font, as VS Code's (`suggestLineHeight` 0 means the editor's), the kind's codicon in VS Code's
  `symbolIcon.*Foreground`, the focused item's type in a details panel at the right when there is room, else
  right-aligned and dim in its row. The hover opens above its line when it fits (VS Code's
  `editor.hover.above`, `PxHover.place … (preferAbove := true)`); the suggest widget opens below. The reducer
  keeps its cell boxes; a point outside the pixel box whose cell lies under the cell box stands for no cell, so
  a press there closes the popup and does not land in the text.
- **Find widget** (`PxFind`): 419 wide, 34 high (64 with replace), 14 points in from the editor's right; the
  input 24 high with the case, whole-word and regex toggles inside it; narrows as VS Code's
  `_tryUpdateWidgetWidth` does (`PxFind.fit`).
- **Dialogs** (`PxDialog`): 480 points wide, centred a third down, radius 8, a 32-point icon (warning when a
  button discards, else info), the title bold 13, buttons 26 high, at least 80 wide, 8 apart, the selected one
  primary with the focus border. The body is wrapped by measured width between words (a word longer than a line
  between characters), table rows keep measured columns, the rows of a list of items (the quit dialogs) are one
  line each, fitted together so that no two are drawn alike (`QuitRule.fitRows`, in
  `docs/design/recovery-and-hot-exit.md`), and the box grows up to the window less a margin, then scrolls with a
  slider.
- **Toasts** (`PxDialog`): the reducer has one message line; it becomes a notification toast 450 wide, 7 in
  from the right, above the status area, radius 8, the severity icon and the text wrapped to 3 lines, with a
  close button. A replaced message that was shown for at least 2 s is kept as an older toast
  (`State.toastStack`, `PxDialog.noteMessage`): at most 2, each for 10 s; a notice of a CAD view's command takes
  the place of the one before it (`State.cadNotice`); a message replaced sooner was a step of
  a flow and is not kept. The reducer clearing its message clears them all.
- **Tooltips** (`PxTargets.tooltipText`): icon-only controls (the activity bar, the title row's toggles, the
  tab strip's and the panel's actions, the infoview's pin and pause, the side bar title's actions, a toast's
  close, the image controls) show their title after the pointer rests 1500 ms on them (`tooltipDelay`, VS Code's
  `workbench.hover.delay` on macOS), found by name as the topmost target under the pointer. A key or a press
  hides it until the pointer moves.

### IDEiL's own pages

Pages without a VS Code original follow the nearest VS Code widget. The key reference (`PxHelp`) is a centred
widget like the quick pick (a 35-point header, 22-point rows, each command's keys as the quick pick's key caps,
`PxPick.keyCapOps`). The theme designer's list is drawn by `PxThemeEd` (`theme-designer.md`). The Welcome page
(`PxWelcome`) follows VS Code's getting-started editor (title 26, headings 18, rows 24 with a 16-point codicon),
with IDEiL's logo mark above the title: a 64-point square (`logoPt`) whose 52-point tile starts on the rows'
left edge, the title and every row under it moved down by `logoShift` (the tile and a 16-point gap). The mark
is left out without a logo file, on a page narrower than `logoMinW` (240), when the page is scrolled past the
title, and when the shift would push a row off the page (`showsLogo`): content wins over the picture. A press is
mapped through the same placement the painter uses, so it lands on the row drawn under it with or without the
mark.

### Lists: one slider model

The lists that draw their own overlay slider (the quick pick, the Library page, the theme designer's list) share
`Ideil.UI.ListSlider`, VS Code's `ScrollbarState` arithmetic in natural numbers: the thumb is the view's share of
the content, at least `minThumb`, placed at the position's share of its room rounded down, so it is at the top
at 0, exactly at the bottom at the deepest position, and never moves against the position; a drag inverts that
placement (`posAt`); a track press centres the thumb on the press (VS Code's default with `scrollByPage` off).
The editor's slider is 14 points wide (`editor.scrollbar.verticalScrollbarSize`), the lists' 10, in
`scrollbarSlider.background`, `hoverBackground` and `activeBackground`. The sash between the side bar and the
editor is the 4-point card gap, which shows `sash.hoverBorder` at once while hovered or dragged. The tab
strip's and the dialog's sliders keep their own arithmetic.

### Spacing tables

No drawing site has its own icon gap: `Ideil/UI/IconGap.lean` holds one table, each entry with the VS Code
1.145.2 rule it comes from: `label` (tabs, tree rows, file breadcrumbs, Welcome links) 6 after the icon
(`.monaco-icon-label:before { padding-right: 6px }`); `symbolCrumb` 1 before and 6 after; `status` one 12-point
space (the literal space of `$(icon) text`); `paneHeader` 2 on each side; `toast` 4 after. A tree row follows
VS Code's tree renderer: the twistie is padded `8 + 8 × (depth − 1)`, its chevron 3 points into a 22-point box
(16 plus `padding-right` 6), so the label is 44 points after the indent at every depth; indent guides are at
`16 + 8k`.

### Icons

Codicons are VS Code's icon font, vendored (`docs/THIRD-PARTY.md`, "Codicons (VS Code icon font)"), with the
name table generated from its stylesheet into `Ideil/UI/Codicon.lean`. VS Code's default file icon theme draws
glyphs of its own font; IDEiL draws codicons in those glyphs' colours (`PxIcons`: `.lean` `file-code` blue,
`.md` `markdown` blue, `.json` yellow, configuration files `gear` grey, images `file-media` purple, folders
`folder` / `folder-opened`), unless IDEiL's own drawn file icons are present for the backing scale and the
`fileIcons` setting is not `glyph` (`images-and-figures.md`).

### Bounded animations

The loop draws a frame only when something changes, so an animation must end by itself. Three are present:

- **Slider fade-out** (VS Code's `.invisible.fade { transition: opacity .8s linear }`): when the pointer leaves
  a pane whose slider was shown, `State.sliderFades` records the pane and the time, and `PxScroll` draws the
  slider with its alpha falling linearly from 133 to 0 over `PxIcons.sliderFadeMs` (800 ms). The loop asks for
  frames only while a fade is live and drops the entry when it ends. The tab strip's thumb fades the same way
  (`State.tabBarFade?`).
- **Tooltip delay**: one frame when the 1500 ms rest has passed, checked per idle tick.
- **Toast expiry**: one frame when an older toast's 10 s are over.

Left out by design: fades and scales of the quick pick and menus (100 to 250 ms in VS Code), a smoothly blinking
caret, the hover's fade-in, the find widget's slide, and the 300 ms delay before a sash's hover highlight.
Smooth scrolling, a 125 ms ease when the user turns it on, is in `scrolling.md`.

### The reduced chrome

**The status bar is hidden by default.** This deviates from VS Code (`workbench.statusBar.visible` defaults to
true). The setting is `statusBarVisible` in the UI config (`Ideil/UI/Config.lean`), named after the last part of
VS Code's key like the file's other VS Code settings; it is global, not per folder. A file without the key hides
the bar, so an existing settings file needs no change; the key is written once the bar is toggled away from the
launch's state (`RunBounds`). The toggle is View ▸ Status Bar (beside Scrollbars) and View: Toggle Status Bar
Visibility (`State.toggleStatusBar`), which leaves the scroll where it was, clamped. Hidden, the grid has no
status row and the window no status area: the cards reach the bottom margin and the toasts stand on it. The
`LayoutPrefs.statusBar` record defaults to shown, so stub tests build their state with the bar; a launch applies
the product's hidden default (`State.withStatusBar`) unless the test build's `IDEIL_STATUS_BAR` hook says
otherwise. `scripts/home-isolate.sh` and the terminal harness set it to `on`; the product reads no such hook
(`product-build.md`).

What the bar said goes elsewhere while it is hidden:

- Each Lean tab shows its file's check state after the label (`Ideil/UI/State/TabCheck.lean`): errors and
  warnings as VS Code's problem decorations (the label in the error or warning colour, the count after it),
  and one codicon for the states VS Code has no item for. The states, and the rule that a tab never shows a
  positive mark the bar would have qualified, are in `proved-and-marks.md`. The tab's hover (`tab.check:<i>`)
  carries the engine and check items the bar showed. With the bar shown the tabs carry no mark, since
  the bar says it.
- In the terminal the hidden bar's row goes to the editor and the message line takes the last row; the tab bar
  appends each Lean file's mark (`⊗2`, `⚠1`, `✓`, `⟳`, `✗`, `⊘`, `RO`), and with one file the message line shows
  it beside the `F1` hint.
- A search in files that ends with its results off screen says so on the message line, and the activity bar's
  Blueprint item carries a badge while the site is behind its sources (`LeanTests/HiddenBarSignals.lean`).

The View menu's Status Bar entry carries no check mark: IDEiL's menu bar (`c/ideil_gui_menu.m`) builds no checked
items; the toast says what changed.

**The slim row of IDEiL's own sites.** A web tab whose page is on one of IDEiL's own sites (the documentation
server with the manual and the bundled books, a blueprint, a generated site: `WebSource.of`, or the site the tab
was opened on) shows `◀ ▶ ⟳` on the left and `Lean` on the right, with no address and no breadcrumbs
(`State.webSlim`). Open in Browser and Detach are in the View menu (View: Open Web Page in Browser, Move Web Page
to New Window), the palette and the tab's menu. An external page keeps the full toolbar with its address, so the
user always sees where an outside page is, and so does a page of IDEiL's own sites that failed to
load, so the failure and its address are visible.

### The first press on a window that is not key

With another window in front, the first press on an IDEiL window both activates it and acts (a tab switches, a
folder opens). The window's content view accepts the first mouse (AppKit's `acceptsFirstMouse:` answers yes),
so AppKit delivers the activating press to it; `c/ideil_native_pointer.c` queues every button edge with the point of
the event being dispatched, and neither `IdeilGui/Loop.lean` nor the reducer tests whether the window is key.
The key state picks only the inactive title-bar and shell colours (`PxGeom.focused`).

### Decorations and the terminal's borders

Lines that cross cells (the side bar's and infoview's borders, the tab bar's bottom edge, the cursor line's
outline) are `Screen.decos`, GUI-only hints in cell units that `Screen.diff` and the ANSI renderer never read;
the GUI replays them over the canvas each frame (`c/ideil_gui_win.c`), because a line drawn into the per-cell
canvas would be overwritten by the next change to any cell it crosses. In the terminal the same borders are
`│` glyphs (and `┴` where the panel header meets the side bar border); in the app those cells are blank. The
cursor line's outline is four edges in `editor.currentLineBorder`; a theme that leaves the border unset draws
each edge in the colour under it, so no outline shows, as VS Code draws none without
`editor.lineHighlightBorder`. A decoration at `default` is painted in `chrome.borderLine`, so the edges take a
`default` background through `ThemePalette.solidBg`, which resolves it to the palette's colour (the theme's
`editor.bg`, else `#1E1E1E`).

### Dark 2026: the default theme and its sources

IDEiL's built-in default is **Dark 2026**, VS Code's default dark theme, in the app and on a 24-bit terminal
(`State.darkPreset`, `Ideil/UI/RunTheme.lean`). Its values follow VS Code's published defaults: Code - OSS
(MIT), the built-in themes of `extensions/theme-defaults`, the colour registry's defaults and the git
extension's colours, read from an installed VS Code 1.146.0 into the vendored snapshot
`vendor/vscode-theme/vscode-1.146.0.json` (`docs/THIRD-PARTY.md`, "VS Code theme colours"), and the Lean 4
extension's grammar scopes (vscode-lean4 0.0.240). `scripts/gen-theme-vscode.py` writes
`Ideil/UI/ThemeVsCode.lean` from that snapshot, one row per slot and preset (`dark2026Rows`, `darkModernRows`,
`light2026Rows`, `darkPlusVsRows`, `lightPlusVsRows`), each with the VS Code key, the value as VS Code writes
it, its source, the base an alpha colour is blended onto, and the blended value. No colour is typed by hand.
The generator resolves the chain of theme files as VS Code merges it (the including theme's colours win; token
rules are concatenated), evaluates registry defaults that a theme leaves out (references, `transparent`,
`darken`, `lighten`, `oneOf`, `ifDefinedThenElse`, `opaque`), and matches Lean scopes against the token rules by
TextMate specificity. How the snapshot is kept in step is in `theme-designer.md`.

Where IDEiL departs from what VS Code shows:

- **Opaque cells.** A cell colour has no alpha, so every `#RRGGBBAA` is blended onto its role's base
  (`ThemeVsCode.blend`: `(c·a + b·(255 − a) + 127) / 255` per channel; the editor background for editor
  overlays, the side bar for list rows and focus borders, the status bar for its items, the tab strip for tabs,
  otherwise the panel, widget, menu, quick input or terminal background). The pixel painters take an alpha and
  draw the raw value where the base under them is not the documented one (`ThemeVsCode.rowOf?`).
- **Undrawn roles.** A role the registry leaves null in a theme is `default` there; for keys whose null means
  "same as another" in VS Code's own code the generator follows that (`nullFallbacks`: the terminal background
  as the panel's, the gutter and breadcrumb backgrounds as the editor's, and so on).
- **Lean keywords.** `private`, `noncomputable`, `partial` and the like are `storage.modifier.lean4` in VS Code
  (`#569CD6`); IDEiL's lexer classes them as keywords (`#FF7B72`). Numbers are `#B5CEA8` and attributes `#569CD6`
  because the more specific Dark (Visual Studio) rules win over Dark 2026's `constant` and `storage`. No token is
  bold, as in Dark 2026.
- **Flags of IDEiL's own roles.** The section headers keep bold (VS Code's are bold), diagnostics are
  underlined, the error lens is italic.
- **Terminal variants.** A 24-bit terminal gets `dark2026Term`: Dark 2026's colours for the slots drawn on the
  editor text (`ThemeSpec.termOverlaySlots`: tokens, semantic tokens, selection, find, bracket, trailing
  whitespace, indent guides, accent, breadcrumbs, lens, git, diff) over Dark+'s terminal structure (the
  terminal's own editor colours, reverse-video bars, the 16 ANSI colours for diagnostics). The blended colours
  were blended onto `#121314`, so on a terminal with another dark background they are close, not exact. A
  256-colour terminal gets Dark+, because Dark 2026's greys do not map well onto the 6 × 6 × 6 cube; a 16-colour
  terminal gets Dark (16 colours).
- **Older presets.** Dark+ and Light+ take VS Code's Dark+ and Light+ but keep IDEiL's yellow cursor and IDEiL's
  own 16 ANSI colours.
- **Backend colours.** The app's default cell colours, the window's clear colour, the cursor, an undecorated
  line and the ANSI palette are read from the theme (`IdeilGui/Palette.lean`, `Backend.setPalette`), not from
  constants in C.

Light 2026 comes from the same generator, as a preset; with it the window gets the light title bar.

## Alternatives considered

- **The classic workbench metrics** (35-point tabs, a 48-point activity bar, upper-case panel titles with an
  underline, a coloured status bar). Rejected: the current VS Code release draws the floating-panels workbench,
  and the comparison a user makes is with that.
- **The native title bar with IDEiL's row under it.** This gives 60 points of title, the most visible
  difference from VS Code side by side. Rejected for the unified row; the native bar remains as
  `IDEIL_TITLEBAR=native`.
- **Drawing decorations into the canvas, or box-drawing glyphs in the app.** The canvas is updated per cell, so
  a line across cells would have to be redrawn whenever any of them changes; a font's `│` leaves gaps at larger
  line heights and cannot round corners. Rejected for replaying a small list over the canvas.
- **Suggest rows of 22 points.** VS Code's suggest rows are the editor's line height in the editor font;
  rejected for 18.
- **Tab check marks always shown** (VS Code's `workbench.editor.decorations.*`). Rejected: with the bar shown
  they duplicate it, and every recorded frame with a Lean tab would change.
- **The status-bar default steered by an environment variable the product honours.** Rejected: the product's
  default would then depend on the environment; the switch is a test hook.
- **A check mark on View ▸ Status Bar.** Not built: the menu bar has no checked items, and adding them needs new
  Objective-C.
- **Fades of menus and the quick pick, a blinking caret.** Each would be bounded in the same way; left out as
  not worth their frames.
- **The Welcome mark always drawn, letting rows fall off a short window.** Rejected: it hides recent entries to
  show a picture.
- **A separate "focus the manual" command for the Documentation button.** Rejected: two behaviours for one name.
  Recognising the manual's tab by its title was also rejected, since the page's title replaces the tab's.
- **An outline edge in the line's background when the border is unset.** Every preset that gives the line a
  background and no border would then show a one-point stub in the gutter. Rejected for `solidBg`.

## What is tested and what is proved

The chrome is tested; nothing here is proved.

- Stub suite (frames drawn on a recording backend, run from `LeanTests/Gui.lean`):
  `LeanTests/PixelChromeBase.lean` (the primitives, `PxLayout` invariants at several window sizes and at 200 %,
  the status bar's pieces and hit targets), `LeanTests/PixelChrome.lean` (the composed frame, named targets,
  one block per element), `LeanTests/ChromePolish.lean` (popups, icon gaps, the tab strip), and
  `LeanTests/VisualPolish.lean` (packed tab widths, the title row's inset and no-drag rectangles, the inactive
  shell, soft shadows).
- Elements and pages: `LeanTests/DocsButton.lean`, `LeanTests/WelcomeLogo.lean`, `LeanTests/WelcomeTab.lean`,
  `LeanTests/OutlineSash.lean`, `LeanTests/ListSliders.lean`, `LeanTests/PanelOverflow.lean`,
  `LeanTests/DialogLayout.lean`, `LeanTests/FileIconsDrawn.lean`, `LeanTests/BannerSlots.lean`,
  `LeanTests/TargetsFile.lean`, `LeanTests/IdleFrames.lean`.
- The reduced chrome: `LeanTests/StatusBarHidden.lean` (both front ends, the freed rows and points, the toast,
  each tab's state, the setting's key and its default), `LeanTests/TabCheckStates.lean`,
  `LeanTests/HiddenBarSignals.lean`, `LeanTests/WebSlimRow.lean`, and `LeanTests/ProductBuild.lean` for the
  status bar hook being absent from the product.
- Dark 2026: `LeanTests/Dark2026Theme.lean` (the generated tables in slot order and every row's blend, the
  presets against the documented VS Code values, `docs/THEMES.md`'s table equal to `ThemeVsCode.markdown`,
  contrast of the text roles at 4.5:1 with VS Code's own exceptions listed, the text format's round trip, the
  terminal variant, the start themes). `scripts/gen-theme-vscode.py --check --self-test` is the `theme-sync`
  stage of `scripts/qa.sh`.
- The real window: `tests/gui/golden.sh` compares composed frames with recorded references within a tolerance;
  `scripts/reference-shots.sh` runs `tests/gui/reference_chrome_mouse.txt` for the reference states; the hit map is pinned
  by the digest golden described in `pixel-chrome.md`.
- The first press: `tests/gui/first_click_check.sh` gives the key window to a second window of the same
  process, then posts one in-process press on the main window and requires it to act, logging that the window
  was not key when the press was posted.

## Known limits

1. **The references are fixed VS Code releases.** The metrics follow VS Code 1.145.2's workbench as the module
   docstrings name it, the colours the 1.146.0 snapshot, the measured behaviour the parity harness's 1.145.3; a later VS Code changes nothing in IDEiL until a new
   snapshot is adopted and the metrics are re-read.
2. **Metrics are not re-measured by a test.** The tests pin IDEiL's own geometry; that it matches VS Code was
   established by reading VS Code's stylesheet and script and one window capture, not by a running comparison.
3. **The first-press test is in-process.** It covers AppKit's first-mouse rule inside the app and IDEiL's own
   handling; a press from the window server with another application in front needs a physical click, which
   the suites do not make.
4. **The text stays cells.** The editor, the infoview body, the Build output and diff lines are the cell grid in
   the editor font. The infoview's rows have no margins between goals (VS Code's web infoview has some), and the
   Build output does not wrap long lines.
5. **Alpha in cells is an approximation.** Colours blended onto a documented base are exact only on that base;
   on a terminal whose background is not `#121314` the terminal variant's blended colours are close, not exact.
6. **Things VS Code has that the chrome does not draw**: the minimap, editor actions and the account icon, a
   notification centre (at most two older toasts), italic preview tabs, a checkerboard behind transparent
   images, signature help.
7. **Tab sizing is in whole cells.** A pixel tab's width is rounded up to whole cells of the strip (at most one
   cell of extra padding at the right), and the strip scrolls by whole tabs.
