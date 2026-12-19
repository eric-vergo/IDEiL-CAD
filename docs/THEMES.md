# Themes

IDEiL's colours are data: a `ThemeSpec` (`Ideil/UI/ThemeSpec.lean`) gives every `ThemeSlot`
(`Ideil/UI/ThemeSlot.lean`, 190 slots) a style. This file is the maintainers' reference: the presets,
the theme file with its recipe lines, where the VS Code presets come from, import and export, the slot
keys, the designer's metadata and the recipes. What the user sees and does is in the manual's guide
chapter *Themes*; how the designer is built is in its architecture chapter *Themes*
(`manual/Manual/Architecture/UiThemes.lean`).

## The presets

**Dark 2026** (VS Code's default dark theme; IDEiL's default in the app and on a terminal with 24-bit
colour), **Dark Modern**, **Dark+** (the default on a 256-colour terminal), **Dark (16 colours)**
(chosen on a 16-colour terminal), **Light+** and **Light 2026** are VS Code's themes. **IDEiL Dark**
and **IDEiL Light** are IDEiL's own, derived from a recipe of seeds and rules (below, "Theme
recipes") and solved for contrast: every declared pair meets its target in both modes.

- The palette: `Preferences: Color Theme…` (the presets, `Custom (theme.conf)` when a theme file was
  read, and Follow macOS Appearance as its last row), one command per preset (`Preferences: Dark 2026
  Theme (Reset)`, `Preferences: Dark Modern Theme`, `Preferences: Dark+ Theme`, `Preferences: Dark
  16-Colour Theme`, `Preferences: Light Theme`, `Preferences: Light 2026 Theme`, `Preferences: IDEiL
  Dark Theme`, `Preferences: IDEiL Light Theme`, `Preferences: Custom Theme (theme.conf)`; all in the
  View menu), `Preferences: Save Theme`, `Preferences: Follow macOS Appearance`, `Preferences: Color
  Theme Editor`, `Preferences: Import VS Code Color Theme…`, `Preferences: Export Color Theme for VS
  Code…`. A change applies at once to every tab and pane, in both front ends.
- `IDEIL_THEME` at launch: unset, `~/.config/ideil-cad/theme.conf` if it exists, else the built-in default
  (Dark 2026 in the app and on a 24-bit terminal, Dark+ on 256 colours, Dark (16 colours) on 16);
  `off`, the built-in default with no file read or written (the test harness's default); `dark` /
  `light`, the built-in default / Light+; a path, that file instead of the theme file (read at launch,
  written by Save).
- Following the macOS appearance (`Preferences: Follow macOS Appearance`, VS Code's
  `window.autoDetectColorScheme`): the app shows the dark theme while macOS is dark and the light one
  while it is light. On IDEiL Dark or IDEiL Light, or on a light and dark pair made in the designer,
  the two are the pair's modes; otherwise Dark 2026 and Light 2026 until others are chosen. IDEiL only
  reads the system's appearance. The terminal editor does not follow it.

## The theme designer

`Preferences: Color Theme Editor` opens the *Color Theme* tab ("Preview first"): a preview of the
whole app drawn by the app's own code from built-in sample scenes, a narrow list of the current
page with the selected value's card, and a tray of seeds and the neutral ladder along the bottom. Its
header has the toolbar (Undo, Redo, Cancel, Save, the name with `● edited`, the Mode switch, Follow
macOS in the app, the Contrast control, the counts) and the pills row (the filter, then the nine
pages with their `●N` and `✗N` counts). The manual's guide chapter describes every page, key and
control; the keys, for reference:

| Key | Action |
|---|---|
| `1`–`9`, `[` `]` | pages: Palette, Editor, Syntax, Workbench, Widgets, Status and Git, Info and Panel, Terminal, Check |
| `↑` `↓`, `Enter` | rows; open the card, again the colour picker |
| `Esc` | stop stepping, close the card, clear the filter, else close the tab |
| `/` | the filter (Enter or an arrow ends typing; Esc or `×` clears it) |
| `t` `T`, `b` | step through the preview's regions; the probed element's background |
| `s` `S` | next / previous scene |
| `v` | hide the list (wide) or swap it for the preview (narrow) |
| `g` | go to the value the selection follows |
| `r`, `p`, `l` | reset to the rule; pin; link to the value it follows, or unlink |
| `f`, `a`, `F` | fix the selection's worst failing pair; fix every failure on the page; Fit to theme |
| `C` | the contrast level, Normal or High |
| `q` | the preview at 256 colours, 16 colours, full colour |
| `m`, `o`, `M`, `P` | the other mode; generate the other mode again; follow macOS; the Pair view |
| `I`, `E` | import a VS Code colour theme; export the theme for VS Code |
| `i` `u`, `d` `D` | italic, underline; foreground / background to the default colour |
| `z` `Z`, `Ctrl-S` | undo, redo; save |
| `c` | says that there is no colour-blindness view |

Contrast targets (WCAG 2.2): Normal is text 4.5:1, large text and marks (lines, borders, guides,
icons, the caret) 3:1; High is text 7:1, large text and marks 4.5:1. The level is the recipe's
(`#@ contrast`); the pills' counts, the Check page, `f`, `a` and the card judge against it, and Fit
keeps it.

In a terminal the designer asks the terminal for its default foreground and background and its 16
palette colours once at start-up (OSC 10, 11 and 4; `Ideil/Term/ColorQuery.lean`): replies are
parsed with bounds, only the standard `rgb:` forms, and change nothing but the stored colours. Pairs
drawn in the terminal's own colours are then measured against them; a terminal that does not answer
leaves them "not measurable". Nothing is asked when the output is not a terminal, inside tmux or GNU
screen, or with `IDEIL_TERM_COLORS=off`; the app never asks.

## File format

One `key = value` per line; blank lines and lines starting with `#` are ignored; slots missing
from the file keep their Dark+ style, so a file that lists fewer slots still loads. A line with an
unknown key, an unknown word or a bad colour (`#GGGGGG`, `#12345`, `idx:` above 255, `std:` /
`bright:` above 7, a negative `radius`) is ignored as a whole, and IDEiL says so once at launch:
`theme.conf: N lines ignored (first: line K)`. An edited theme is named `<preset> (edited)`.

```
name = Dark+
radius = 6
token.keyword = #569CD6 bold
editor.selection = fg:default bg:#264F78
chrome.status = reverse
editor.text = default
```

- `name`: the theme's name; `radius`: the corner radius of the app's rounded boxes in points (0 =
  square).
- A style is a list of words: a bare colour (the foreground), `fg:<colour>`, `bg:<colour>`, and the
  flags `bold`, `italic`, `underline`, `reverse`. `default` alone is the plain style.
- Colours: `#rrggbb` (24-bit; mapped to the nearest colour on 256- and 16-colour terminals),
  `idx:N` (the xterm 256-colour palette), `std:N` / `bright:N` (the 16 ANSI colours, N = 0..7),
  `default` (the terminal's or the app's own colour).
- Colour-only slots read one component: the **background** of `editor.currentLineBg`,
  `editor.trailingWsBg`, `editor.bracketMatchBg`, `editor.findMatchBg`, `editor.findCurrentBg`,
  `chrome.tabActiveBg`, `chrome.tabInactiveBg`, `chrome.sidebar`, `git.diffAddedBg`,
  `git.diffRemovedBg`; the **foreground** of `editor.abbrevFg`, `chrome.borderLine`,
  `chrome.tabUnderline`, `panel.edge`, `panel.findEdge`, `diag.message*`.
- When `editor.text` has explicit colours (Light+), every cell left at the default colours is
  painted with them, so no pane shows the terminal's own background.
- 17 slots are in the theme file, the theme editor and the VS Code snapshot mapping but no view
  draws them: they wait for features IDEiL does not have (`docs/design/theme-designer.md`;
  their docstrings in `Ideil/UI/ThemeSlot.lean` say "Not drawn yet."):
  `editor.wordHighlightBg`, `editor.ruler`, `editor.codeLens`, `editor.stickyScrollBg`,
  `chrome.activityActive`, `chrome.statusBorder`, `chrome.dropdown`, `chrome.dropdownBorder`,
  `chrome.notifyHeader`, `chrome.peekBorder`, `chrome.peekTitle`, `chrome.peekEditorBg`,
  `chrome.peekResult`, `chrome.peekMatchBg`, `chrome.titleBarBorder`, `diag.hint`,
  `git.treeIgnored`. Every other slot is drawn.
- Which front end draws a slot is part of its metadata (`ThemeSlot.drawnIn`, see "The theme
  designer's metadata" below). Drawn by the terminal only: `chrome.border`, `chrome.borderActive`,
  `chrome.helpBorder` (cell borders the app leaves blank). Drawn only by the app in cells
  (`IDEIL_PX_CHROME=off`): `panel.edge` and `panel.findEdge` (the pixel chrome draws the panel and
  the find widget as cards). Drawn by the app only: `infoview.goal`, `infoview.hyp`,
  `infoview.turnstile`, `infoview.case` (the terminal keeps its own goal styles), `editor.cursor`
  and the sixteen `terminal.*` ANSI colours (the terminal shows its own), and the chrome the pixel
  painters draw.
- A few slots paint more than their name says: `panel.progress` is the gutter's `▎` while a file is
  being checked; `chrome.success` is also the gutter's `✓` declaration mark and the infoview's
  `Goals accomplished` row; `chrome.accent` the infoview's goal count and active buttons, the current
  OUTLINE row and the active panel tab's underline; `git.added`, `git.modified` and `git.deleted`
  the Explorer's letters and the gutter's change bars (foreground only); `git.diffAddedBg` and
  `git.diffRemovedBg` a diff tab's changed lines (background only); `diag.lens*` the error lens
  text after a line, its whole style.
- The infoview's goal text is coloured by the delaborator's spans with the token slots: a constant
  is `semantic.function`, a local `semantic.variable`, a keyword or a sort `token.keyword`, a
  numeric literal `token.number`, a metavariable `infoview.stale`'s foreground; other text keeps the
  row's style. Only the foreground (and bold or italic) of a token slot is used, so a selected row's
  reverse video still works.
- In the app the pixel primitives take an alpha (`ChromeOp`, 0–255), so a VS Code `#RRGGBBAA`
  colour can be drawn as it is there; cell colours stay opaque.

`Preferences: Save Theme` writes every slot, so a saved file is the complete theme. The designer's
Save adds the recipe as `#@` lines after the slot lines (below, "Theme recipes").

## Dark 2026 and the VS Code presets

**Dark 2026**, **Dark Modern** and **Light 2026** are VS Code's themes, slot for slot:
`scripts/gen-theme-vscode.py --refresh` reads the VS Code installed on the Mac (the theme files of
`extensions/theme-defaults/themes` with their `include` chain, the colour-registry defaults compiled
into the workbench for keys a theme leaves out, the git extension's colours, and the Lean 4
extension's grammar scopes matched against the themes' TextMate rules the way VS Code does) into a
vendored snapshot, `vendor/vscode-theme/vscode-<version>.json`; the script writes
`Ideil/UI/ThemeVsCode.lean` from the product's snapshot, and `--check` compares the two (the
`theme-sync` stage), so a VS Code update changes nothing until a snapshot is adopted
(`docs/design/theme-designer.md`). Colours with an alpha (`#RRGGBBAA`) are blended onto the
background the role sits on (the editor's for editor overlays, the side bar's for list rows, the
status bar's for status items; the table's `base`), because a cell colour is opaque. Sources and
deviations: `docs/design/chrome.md`.

- Lean tokens get what VS Code shows for Lean in Dark 2026: keywords, `#check`-style commands,
  `Type` / `Prop` / `Sort` and the braces of `s!` strings `#FF7B72` (`keyword` / `storage.type`),
  comments and doc comments `#8B949E`, strings and chars `#A5D6FF`, numbers `#B5CEA8`
  (`constant.numeric` from Dark (Visual Studio) is more specific than Dark 2026's `constant`),
  attributes `@[…]` `#569CD6` (`storage.modifier`, also from Dark (Visual Studio)), `sorry` `#FFA198`
  italic (`invalid.illegal`); semantic tokens (on in Dark 2026): functions and constants `#D2A8FF`,
  variables and properties `#C9D1D9`. No token is bold (VS Code draws none bold).
- Dark+ and Light+ take VS Code's Dark+ and Light+, but keep IDEiL's yellow cursor and its own 16
  ANSI colours. A role VS Code leaves undrawn in a theme (no colour at all, such as Dark Modern's
  `editor.lineHighlightBackground` or Dark+'s `tab.hoverBackground`) is `default` there.
- A 24-bit terminal starts in its own **Dark 2026**: Dark 2026's token, semantic and editor-overlay
  colours (selection, find, bracket, indent guides, lens, git, diff, accent) on Dark+'s terminal
  structure: the terminal's own editor colours, reverse-video bars, the 16 ANSI colours for
  diagnostics. `Preferences: Color Theme…` still offers the app's full palette.
- The app's backend takes its colours from the theme (`IdeilGui/Palette.lean`): the default cell
  colours and the window's clear colour from `editor.text`, the cursor from `editor.cursor`, an
  undecorated line from `chrome.borderLine`, `std:N` / `bright:N` from `terminal.*` (VS Code's
  `terminal.ansi*`).

The Dark 2026 table (generated; `LeanTests/Dark2026Theme.lean` checks that this block equals
`ThemeVsCode.markdown ThemeVsCode.dark2026Rows`). `tm:<scope>` is a Lean grammar scope; `reg`
the colour-registry default; an arrow the blended value the preset uses; `(extra)` marks a slot
outside the original 74, which older `theme.conf` files do not list:

<!-- dark2026 table begin -->
| key | VS Code fg / bg | fg | bg | flags | from (fg / bg) |
|---|---|---|---|---|---|
| `editor.text` | `editor.foreground` / `editor.background` | `#BBBEBF` | `#121314` | — | 2026-dark / 2026-dark |
| `editor.gutter` | `editorLineNumber.foreground` / `editorGutter.background` | `#858889` | `#121314` | — | 2026-dark / 2026-dark |
| `editor.gutterCurrent` | `editorLineNumber.activeForeground` / — | `#BBBEBF` | — | — | 2026-dark / — |
| `editor.currentLineBg` | — / `editor.lineHighlightBackground` | — | `#242526` | — | — / 2026-dark |
| `editor.selection` | — / `editor.selectionBackground` | — | `#276782DD` → `#245C73` | — | — / 2026-dark |
| `editor.trailingWsBg` | — / `alpha:errorForeground:40` | — | `#F4877140` → `#4B302B` | — | — / errorForeground (2026-dark) at alpha 40 |
| `editor.bracketMatchBg` | — / `editorBracketMatch.background` | — | `#3994BC55` → `#1F3E4C` | — | — / 2026-dark |
| `editor.findMatchBg` | — / `editor.findMatchHighlightBackground` | — | `#27678280` → `#1D3D4B` | — | — / 2026-dark |
| `editor.findCurrentBg` | — / `editor.findMatchBackground` | — | `#27678290` → `#1E4252` | — | — / 2026-dark |
| `editor.abbrevFg` | `textLink.foreground` / — | `#48A0C7` | — | — | 2026-dark / — |
| `editor.indentGuide` | `editorIndentGuide.background1` / — | `#8384854D` → `#343536` | — | — | 2026-dark / — |
| `editor.currentLineBorder` | `editor.lineHighlightBorder` / — | `#282828` | — | — | reg / — |
| `editor.indentGuideActive` (extra) | `editorIndentGuide.activeBackground1` / — | `#838485` | — | — | 2026-dark / — |
| `editor.bracketBorder` (extra) | `editorBracketMatch.border` / — | `#2A2B2C` | — | — | 2026-dark / — |
| `editor.selHighlightBg` (extra) | — / `editor.selectionHighlightBackground` | — | `#27678260` → `#1A333D` | — | — / 2026-dark |
| `editor.wordHighlightBg` (extra) | — / `editor.wordHighlightBackground` | — | `#27678250` → `#192D37` | — | — / 2026-dark |
| `editor.inactiveSelBg` (extra) | — / `editor.inactiveSelectionBackground` | — | `#27678260` → `#1A333D` | — | — / 2026-dark |
| `editor.cursor` (extra) | `editorCursor.foreground` / — | `#BBBEBF` | — | — | 2026-dark / — |
| `editor.whitespace` (extra) | `editorWhitespace.foreground` / — | `#8C8C8C4D` → `#373838` | — | — | 2026-dark / — |
| `editor.hoverHighlightBg` (extra) | — / `editor.hoverHighlightBackground` | — | `#FFFFFF13` → `#242526` | — | — / 2026-dark |
| `editor.ruler` (extra) | `editorRuler.foreground` / — | `#848484` | — | — | 2026-dark / — |
| `editor.codeLens` (extra) | `editorCodeLens.foreground` / — | `#8C8C8C` | — | — | 2026-dark / — |
| `editor.linkActive` (extra) | `editorLink.activeForeground` / — | `#3A94BC` | — | — | 2026-dark / — |
| `editor.stickyScrollBg` (extra) | — / `editorStickyScroll.background` | — | `#121314` | — | — / 2026-dark |
| `token.keyword` | `tm:keyword.other.lean4` / — | `#FF7B72` | — | — | tm 2026-dark `keyword` / — |
| `token.hashCommand` | `tm:keyword.other.lean4` / — | `#FF7B72` | — | — | tm 2026-dark `keyword` / — |
| `token.comment` | `tm:comment.line.double-dash.lean4` / — | `#8B949E` | — | — | tm 2026-dark `comment` / — |
| `token.docComment` | `tm:comment.block.documentation.lean4` / — | `#8B949E` | — | — | tm 2026-dark `comment` / — |
| `token.string` | `tm:string.quoted.double.lean4` / — | `#A5D6FF` | — | — | tm 2026-dark `string` / — |
| `token.interp` | `tm:string.interpolated.lean4 keyword.other.lean4` / — | `#FF7B72` | — | — | tm 2026-dark `keyword` / — |
| `token.char` | `tm:string.quoted.single.lean4` / — | `#A5D6FF` | — | — | tm 2026-dark `string` / — |
| `token.number` | `tm:constant.numeric.lean4` / — | `#B5CEA8` | — | — | tm dark_vs `constant.numeric` / — |
| `token.attribute` | `tm:storage.modifier.lean4` / — | `#569CD6` | — | — | tm dark_vs `storage.modifier` / — |
| `token.sorry` | `tm:invalid.illegal.lean4` / — | `#FFA198` | — | italic | tm 2026-dark `invalid.illegal` / — |
| `token.symbol` | — / — | — | — | — | — |
| `token.ident` | — / — | — | — | — | — |
| `token.text` | — / — | — | — | — | — |
| `semantic.function` | `tm:entity.name.function` / — | `#D2A8FF` | — | — | tm 2026-dark `entity.name.function` / — |
| `semantic.variable` | `tm:variable.other.readwrite` / — | `#C9D1D9` | — | — | tm 2026-dark `variable.other` / — |
| `semantic.property` | `tm:variable.other.property` / — | `#C9D1D9` | — | — | tm 2026-dark `variable.other` / — |
| `chrome.tabBar` | `tab.inactiveForeground` / `editorGroupHeader.tabsBackground` | `#8C8C8C` | `#191A1B` | — | 2026-dark / 2026-dark |
| `chrome.tabActive` | `tab.activeForeground` / `tab.activeBackground` | `#BFBFBF` | `#121314` | — | 2026-dark / 2026-dark |
| `chrome.tabActiveBg` | — / `tab.activeBackground` | — | `#121314` | — | — / 2026-dark |
| `chrome.tabInactiveBg` | — / `tab.inactiveBackground` | — | `#191A1B` | — | — / 2026-dark |
| `chrome.tabUnderline` | `tab.activeBorderTop` / — | `#3994BC` | — | — | 2026-dark / — |
| `chrome.border` | `panel.border` / — | `#2A2B2C` | — | — | 2026-dark / — |
| `chrome.borderLine` | `sideBar.border` / — | `#2A2B2C` | — | — | 2026-dark / — |
| `chrome.borderActive` | `focusBorder` / — | `#3994BCB3` → `#2F708C` | — | — | 2026-dark / — |
| `chrome.header` | `sideBarSectionHeader.foreground` / `sideBarSectionHeader.background` | `#BFBFBF` | `#191A1B` | bold | 2026-dark / 2026-dark |
| `chrome.dim` | `descriptionForeground` / — | `#8C8C8C` | — | — | 2026-dark / — |
| `chrome.status` | `statusBar.foreground` / `statusBar.background` | `#8C8C8C` | `#191A1B` | — | 2026-dark / 2026-dark |
| `chrome.confirm` | `button.foreground` / `button.background` | `#FFFFFF` | `#297AA0` | — | 2026-dark / 2026-dark |
| `chrome.popup` | `quickInput.foreground` / `quickInput.background` | `#BFBFBF` | `#202122` | — | 2026-dark / 2026-dark |
| `chrome.popupSel` | `quickInputList.focusForeground` / `quickInputList.focusBackground` | `#FFFFFF` | `#297AA0` | — | 2026-dark / 2026-dark |
| `chrome.promptBorder` | `widget.border` / — | `#2A2B2C` | — | — | 2026-dark / — |
| `chrome.helpBorder` | `widget.border` / — | `#2A2B2C` | — | — | 2026-dark / — |
| `chrome.commandBar` | `commandCenter.foreground` / `commandCenter.background` | `#BFBFBF` | `#191A1B` | — | 2026-dark / 2026-dark |
| `chrome.accent` | `panelTitle.activeBorder` / — | `#3994BC` | — | — | 2026-dark / — |
| `chrome.breadcrumbFg` | `breadcrumb.foreground` / — | `#8C8C8C` | — | — | 2026-dark / — |
| `chrome.success` | `gitDecoration.addedResourceForeground` / — | `#73C991` | — | — | 2026-dark / — |
| `chrome.sidebar` | — / `sideBar.background` | — | `#191A1B` | — | — / 2026-dark |
| `chrome.sidebarFg` (extra) | `sideBar.foreground` / — | `#BFBFBF` | — | — | 2026-dark / — |
| `chrome.sidebarTitle` (extra) | `sideBarTitle.foreground` / — | `#BFBFBF` | — | — | 2026-dark / — |
| `chrome.sectionHeader` (extra) | `sideBarSectionHeader.foreground` / `sideBarSectionHeader.background` | `#BFBFBF` | `#191A1B` | bold | 2026-dark / 2026-dark |
| `chrome.sectionBorder` (extra) | `sideBarSectionHeader.border` / — | `#2A2B2C` | — | — | 2026-dark / — |
| `chrome.activityBar` (extra) | `activityBar.foreground` / `activityBar.background` | `#BFBFBF` | `#191A1B` | — | 2026-dark / 2026-dark |
| `chrome.activityInactive` (extra) | `activityBar.inactiveForeground` / — | `#8C8C8C` | — | — | 2026-dark / — |
| `chrome.activityActive` (extra) | `activityBar.activeBorder` / — | `#BFBFBF` | — | — | 2026-dark / — |
| `chrome.activityActiveBg` (extra) | — / `activityBar.activeBackground` | — | `#313233` | — | — / 2026-dark |
| `chrome.activityBorder` (extra) | `activityBar.border` / — | `#2A2B2C` | — | — | 2026-dark / — |
| `chrome.badge` (extra) | `activityBarBadge.foreground` / `activityBarBadge.background` | `#FFFFFF` | `#307E9F` | — | 2026-dark / 2026-dark |
| `chrome.tabBorder` (extra) | `tab.border` / — | `#2A2B2C` | — | — | 2026-dark / — |
| `chrome.tabBarBorder` (extra) | `editorGroupHeader.tabsBorder` / `editorGroupHeader.connectedTabsBackground` | `#2A2B2C` | `#202122` | — | 2026-dark / 2026-dark |
| `chrome.tabHover` (extra) | `tab.hoverForeground` / `tab.hoverBackground` | `#BFBFBF` | `#121314` | — | 2026-dark / 2026-dark |
| `chrome.tabInactiveFg` (extra) | `tab.inactiveForeground` / — | `#8C8C8C` | — | — | 2026-dark / — |
| `chrome.tabUnfocusedFg` (extra) | `tab.unfocusedActiveForeground` / — | `#8C8C8C` | — | — | 2026-dark / — |
| `chrome.breadcrumbBg` (extra) | — / `breadcrumb.background` | — | `#121314` | — | — / 2026-dark |
| `chrome.breadcrumbFocusFg` (extra) | `breadcrumb.focusForeground` / — | `#BFBFBF` | — | — | 2026-dark / — |
| `chrome.statusBorder` (extra) | `statusBar.border` / — | `#2A2B2C` | — | — | 2026-dark / — |
| `chrome.statusHoverBg` (extra) | — / `statusBarItem.hoverBackground` | — | `#323233` | — | — / 2026-dark |
| `chrome.statusProminent` (extra) | `statusBarItem.prominentForeground` / `statusBarItem.prominentBackground` | `#FFFFFF` | `#3994BC` | — | 2026-dark / 2026-dark |
| `chrome.statusError` (extra) | `statusBarItem.errorForeground` / `statusBarItem.errorBackground` | `#FFFFFF` | `#C72E0F` | — | reg / reg |
| `chrome.statusWarning` (extra) | `statusBarItem.warningForeground` / `statusBarItem.warningBackground` | `#FFFFFF` | `#7A6400` | — | reg / reg |
| `chrome.sliderBg` (extra) | — / `scrollbarSlider.background` | — | `#A8A9AA85` → `#606162` | — | — / 2026-dark |
| `chrome.sliderHoverBg` (extra) | — / `scrollbarSlider.hoverBackground` | — | `#A8A9AA90` → `#676869` | — | — / 2026-dark |
| `chrome.sliderActiveBg` (extra) | — / `scrollbarSlider.activeBackground` | — | `#A8A9AA9C` → `#6E6F70` | — | — / 2026-dark |
| `chrome.scrollbarShadow` (extra) | `scrollbar.shadow` / — | `#191B1D4D` → `#141517` | — | — | 2026-dark / — |
| `chrome.focusBorder` (extra) | `focusBorder` / — | `#3994BCB3` → `#2F708C` | — | — | 2026-dark / — |
| `chrome.widget` (extra) | `editorWidget.foreground` / `editorWidget.background` | `#BFBFBF` | `#202122` | — | 2026-dark / 2026-dark |
| `chrome.widgetBorder` (extra) | `widget.border` / — | `#2A2B2C` | — | — | 2026-dark / — |
| `chrome.widgetShadow` (extra) | `widget.shadow` / — | `#0000005C` → `#0C0C0D` | — | — | reg / — |
| `chrome.input` (extra) | `input.foreground` / `input.background` | `#BFBFBF` | `#191A1B` | — | 2026-dark / 2026-dark |
| `chrome.inputBorder` (extra) | `input.border` / — | `#333536` | — | — | 2026-dark / — |
| `chrome.inputPlaceholder` (extra) | `input.placeholderForeground` / — | `#555555` | — | — | 2026-dark / — |
| `chrome.dropdown` (extra) | `dropdown.foreground` / `dropdown.background` | `#BFBFBF` | `#191A1B` | — | 2026-dark / 2026-dark |
| `chrome.dropdownBorder` (extra) | `dropdown.border` / — | `#333536` | — | — | 2026-dark / — |
| `chrome.button` (extra) | `button.foreground` / `button.background` | `#FFFFFF` | `#297AA0` | — | 2026-dark / 2026-dark |
| `chrome.buttonHoverBg` (extra) | — / `button.hoverBackground` | — | `#2B7DA3` | — | — / 2026-dark |
| `chrome.buttonBorder` (extra) | `button.border` / — | `#297AA0` | — | — | 2026-dark / — |
| `chrome.buttonSecondary` (extra) | `button.secondaryForeground` / `button.secondaryBackground` | `#CCCCCC` | `#00000000` → `#191A1B` | — | dark_modern / dark_modern |
| `chrome.listActiveSel` (extra) | `list.activeSelectionForeground` / `list.activeSelectionBackground` | `#EDEDED` | `#FFFFFF22` → `#383939` | — | 2026-dark / 2026-dark |
| `chrome.listInactiveSel` (extra) | `list.inactiveSelectionForeground` / `list.inactiveSelectionBackground` | `#EDEDED` | `#2C2D2E` | — | 2026-dark / 2026-dark |
| `chrome.listHover` (extra) | `list.hoverForeground` / `list.hoverBackground` | `#BFBFBF` | `#FFFFFF14` → `#2B2C2D` | — | 2026-dark / 2026-dark |
| `chrome.listFocusOutline` (extra) | `list.focusOutline` / — | `#3994BCB3` → `#2F708C` | — | — | 2026-dark / — |
| `chrome.listHighlight` (extra) | `list.highlightForeground` / — | `#48A0C7` | — | — | 2026-dark / — |
| `chrome.menu` (extra) | `menu.foreground` / `menu.background` | `#BFBFBF` | `#202122` | — | 2026-dark / 2026-dark |
| `chrome.menuSel` (extra) | `menu.selectionForeground` / `menu.selectionBackground` | `#BFBFBF` | `#3994BC26` → `#243239` | — | 2026-dark / 2026-dark |
| `chrome.menuBorder` (extra) | `menu.border` / — | `#2A2B2C` | — | — | 2026-dark / — |
| `chrome.menuSeparator` (extra) | `menu.separatorBackground` / — | `#2A2B2C` | — | — | 2026-dark / — |
| `chrome.suggest` (extra) | `editorSuggestWidget.foreground` / `editorSuggestWidget.background` | `#BFBFBF` | `#202122` | — | 2026-dark / 2026-dark |
| `chrome.suggestSelBg` (extra) | — / `editorSuggestWidget.selectedBackground` | — | `#FFFFFF26` → `#414243` | — | — / 2026-dark |
| `chrome.suggestBorder` (extra) | `editorSuggestWidget.border` / — | `#2A2B2C` | — | — | 2026-dark / — |
| `chrome.suggestHighlight` (extra) | `editorSuggestWidget.highlightForeground` / — | `#BFBFBF` | — | — | 2026-dark / — |
| `chrome.hover` (extra) | `editorHoverWidget.foreground` / `editorHoverWidget.background` | `#BFBFBF` | `#202122` | — | reg / 2026-dark |
| `chrome.hoverBorder` (extra) | `editorHoverWidget.border` / — | `#2A2B2C` | — | — | 2026-dark / — |
| `chrome.notification` (extra) | `notifications.foreground` / `notifications.background` | `#BFBFBF` | `#202122` | — | 2026-dark / 2026-dark |
| `chrome.notifyBorder` (extra) | `notificationToast.border` / — | `#2A2B2C` | — | — | 2026-dark / — |
| `chrome.notifyHeader` (extra) | `notificationCenterHeader.foreground` / `notificationCenterHeader.background` | `#BFBFBF` | `#242526` | — | 2026-dark / 2026-dark |
| `chrome.peekBorder` (extra) | `peekView.border` / — | `#2A2B2C` | — | — | 2026-dark / — |
| `chrome.peekTitle` (extra) | `peekViewTitleLabel.foreground` / `peekViewTitle.background` | `#BFBFBF` | `#242526` | — | 2026-dark / 2026-dark |
| `chrome.peekEditorBg` (extra) | — / `peekViewEditor.background` | — | `#191A1B` | — | — / 2026-dark |
| `chrome.peekResult` (extra) | `peekViewResult.fileForeground` / `peekViewResult.background` | `#BFBFBF` | `#191A1B` | — | 2026-dark / 2026-dark |
| `chrome.peekMatchBg` (extra) | — / `peekViewEditor.matchHighlightBackground` | — | `#3994BC33` → `#1F323B` | — | — / 2026-dark |
| `chrome.titleBar` (extra) | `titleBar.activeForeground` / `titleBar.activeBackground` | `#8C8C8C` | `#191A1B` | — | 2026-dark / 2026-dark |
| `chrome.titleBarBorder` (extra) | `titleBar.border` / — | `#2A2B2C` | — | — | 2026-dark / — |
| `chrome.commandBarBorder` (extra) | `commandCenter.border` / — | `#2E3031` | — | — | 2026-dark / — |
| `chrome.editorGroupBorder` (extra) | `editorGroup.border` / — | `#FFFFFF17` → `#272829` | — | — | dark_modern / — |
| `chrome.iconFg` (extra) | `icon.foreground` / — | `#8C8C8C` | — | — | 2026-dark / — |
| `chrome.toolbarHoverBg` (extra) | — / `toolbar.hoverBackground` | — | `#5A5D5E50` → `#2D2F30` | — | — / reg |
| `chrome.sashHover` (extra) | `sash.hoverBorder` / — | `#3994BCB3` → `#2F708C` | — | — | reg / — |
| `chrome.pickerGroup` (extra) | `pickerGroup.foreground` / — | `#BFBFBF` | — | — | 2026-dark / — |
| `chrome.pickerGroupBorder` (extra) | `pickerGroup.border` / — | `#2A2B2C` | — | — | 2026-dark / — |
| `chrome.banner` (extra) | `banner.foreground` / `banner.background` | — | — | — | — |
| `chrome.bannerIcon` (extra) | `banner.iconForeground` / — | — | — | — | — |
| `infoview.goal` | `editor.foreground` / — | `#BBBEBF` | — | — | 2026-dark / — |
| `infoview.hyp` | `lean4:lean4.infoView.hypothesisName` / — | `#FFCC00` | — | — | lean4 lean4.infoView.hypothesisName / — |
| `infoview.turnstile` | `lean4:lean4.infoView.turnstile` / — | `#569CD6` | — | — | lean4 lean4.infoView.turnstile / — |
| `infoview.case` | `lean4:lean4.infoView.caseLabel` / — | `#A1DF90` | — | — | lean4 lean4.infoView.caseLabel / — |
| `infoview.stale` | `disabledForeground` / — | `#555555` | — | — | 2026-dark / — |
| `panel.header` | `panelTitle.activeForeground` / `panel.background` | `#BFBFBF` | `#191A1B` | — | 2026-dark / 2026-dark |
| `panel.selection` | `list.activeSelectionForeground` / `list.activeSelectionBackground` | `#EDEDED` | `#FFFFFF22` → `#383939` | — | 2026-dark / 2026-dark |
| `panel.error` | `errorForeground` / — | `#F48771` | — | — | 2026-dark / — |
| `panel.edge` | `panelTitle.activeBorder` / — | `#3994BC` | — | — | 2026-dark / — |
| `panel.findEdge` | `editorWidget.border` / — | `#2A2B2C` | — | — | 2026-dark / — |
| `panel.progress` | `progressBar.background` / — | `#878889` | — | — | 2026-dark / — |
| `panel.body` (extra) | `foreground` / `panel.background` | `#BFBFBF` | `#191A1B` | — | 2026-dark / 2026-dark |
| `panel.border` (extra) | `panel.border` / — | `#2A2B2C` | — | — | 2026-dark / — |
| `panel.titleInactive` (extra) | `panelTitle.inactiveForeground` / — | `#8C8C8C` | — | — | 2026-dark / — |
| `diag.error` | `editorError.foreground` / — | `#F14C4C` | — | underline | reg / — |
| `diag.warning` | `editorWarning.foreground` / — | `#CCA700` | — | underline | reg / — |
| `diag.info` | `editorInfo.foreground` / — | `#59A4F9` | — | underline | reg / — |
| `diag.messageError` | `errorForeground` / — | `#F48771` | — | — | 2026-dark / — |
| `diag.messageWarning` | `list.warningForeground` / — | `#E5BA7D` | — | — | 2026-dark / — |
| `diag.messageInfo` | `notificationsInfoIcon.foreground` / — | `#3A94BC` | — | — | 2026-dark / — |
| `diag.lensError` | `editorError.foreground` / — | `#F14C4C` | — | italic | reg / — |
| `diag.lensWarning` | `editorWarning.foreground` / — | `#CCA700` | — | italic | reg / — |
| `diag.lensInfo` | `editorInfo.foreground` / — | `#59A4F9` | — | italic | reg / — |
| `diag.hint` (extra) | `editorHint.foreground` / — | `#EEEEEEB3` → `#ACADAD` | — | — | reg / — |
| `git.added` | `editorGutter.addedBackground` / — | `#72C892` | — | — | 2026-dark / — |
| `git.modified` | `editorGutter.modifiedBackground` / — | `#0078D4` | — | — | dark_modern / — |
| `git.deleted` | `editorGutter.deletedBackground` / — | `#F28772` | — | — | 2026-dark / — |
| `git.diffAddedBg` | — / `diffEditor.insertedLineBackground` | — | `#347D3926` → `#17231A` | — | — / 2026-dark |
| `git.diffRemovedBg` | — / `diffEditor.removedLineBackground` | — | `#C93C3726` → `#2D1919` | — | — / 2026-dark |
| `git.diffAddedTextBg` (extra) | — / `diffEditor.insertedTextBackground` | — | `#57AB5A4D` → `#274129` | — | — / 2026-dark |
| `git.diffRemovedTextBg` (extra) | — / `diffEditor.removedTextBackground` | — | `#F470674D` → `#562F2D` | — | — / 2026-dark |
| `git.treeAdded` (extra) | `gitDecoration.addedResourceForeground` / — | `#73C991` | — | — | 2026-dark / — |
| `git.treeModified` (extra) | `gitDecoration.modifiedResourceForeground` / — | `#E5BA7D` | — | — | 2026-dark / — |
| `git.treeDeleted` (extra) | `gitDecoration.deletedResourceForeground` / — | `#F48771` | — | — | 2026-dark / — |
| `git.treeUntracked` (extra) | `gitDecoration.untrackedResourceForeground` / — | `#73C991` | — | — | 2026-dark / — |
| `git.treeIgnored` (extra) | `gitDecoration.ignoredResourceForeground` / — | `#8C8C8C` | — | — | 2026-dark / — |
| `git.treeConflict` (extra) | `gitDecoration.conflictingResourceForeground` / — | `#F48771` | — | — | 2026-dark / — |
| `terminal.text` (extra) | `terminal.foreground` / `terminal.background` | `#CCCCCC` | `#191A1B` | — | dark_modern / 2026-dark |
| `terminal.cursor` (extra) | `terminalCursor.foreground` / — | `#BFBFBF` | — | — | 2026-dark / — |
| `terminal.selectionBg` (extra) | — / `terminal.selectionBackground` | — | `#3994BC33` → `#1F323B` | — | — / 2026-dark |
| `terminal.black` (extra) | `terminal.ansiBlack` / — | `#000000` | — | — | reg / — |
| `terminal.red` (extra) | `terminal.ansiRed` / — | `#CD3131` | — | — | reg / — |
| `terminal.green` (extra) | `terminal.ansiGreen` / — | `#0DBC79` | — | — | reg / — |
| `terminal.yellow` (extra) | `terminal.ansiYellow` / — | `#E5E510` | — | — | reg / — |
| `terminal.blue` (extra) | `terminal.ansiBlue` / — | `#2472C8` | — | — | reg / — |
| `terminal.magenta` (extra) | `terminal.ansiMagenta` / — | `#BC3FBC` | — | — | reg / — |
| `terminal.cyan` (extra) | `terminal.ansiCyan` / — | `#11A8CD` | — | — | reg / — |
| `terminal.white` (extra) | `terminal.ansiWhite` / — | `#E5E5E5` | — | — | reg / — |
| `terminal.brightBlack` (extra) | `terminal.ansiBrightBlack` / — | `#666666` | — | — | reg / — |
| `terminal.brightRed` (extra) | `terminal.ansiBrightRed` / — | `#F14C4C` | — | — | reg / — |
| `terminal.brightGreen` (extra) | `terminal.ansiBrightGreen` / — | `#23D18B` | — | — | reg / — |
| `terminal.brightYellow` (extra) | `terminal.ansiBrightYellow` / — | `#F5F543` | — | — | reg / — |
| `terminal.brightBlue` (extra) | `terminal.ansiBrightBlue` / — | `#3B8EEA` | — | — | reg / — |
| `terminal.brightMagenta` (extra) | `terminal.ansiBrightMagenta` / — | `#D670D6` | — | — | reg / — |
| `terminal.brightCyan` (extra) | `terminal.ansiBrightCyan` / — | `#29B8DB` | — | — | reg / — |
| `terminal.brightWhite` (extra) | `terminal.ansiBrightWhite` / — | `#E5E5E5` | — | — | reg / — |
<!-- dark2026 table end -->

## Importing and exporting VS Code colour themes

`Preferences: Import VS Code Color Theme…` (View menu; `I` in the designer) reads a VS Code colour
theme file through the same slot map the presets were generated with (`ThemeVsCode.keyMap`, emitted
by `scripts/gen-theme-vscode.py`; `Ideil/Project/ThemeImport.lean`). The file is data and nothing in
it runs: comments and trailing commas are allowed; `include` is followed only to `.json` files below
the theme's folder (no absolute path, no `..`, no link, at most four deep, 2 MiB per file, nesting at
most 64 levels); `#RRGGBBAA` colours are blended onto the slot's `base` as in the table above;
`tokenColors` rules are matched to the Lean scopes as VS Code matches them, then to general fallbacks
(`tokenAlt`); a key the file leaves unset leaves the slot `default`. The theme is shown in the
designer's preview with the counts (keys read and ignored, slots set and at default, contrast
problems) until it is accepted (Enter, Accept: its recipe is fitted in the background) or cancelled
(Esc, Cancel: nothing changed).

`Preferences: Export Color Theme for VS Code…` (`E` in the designer) writes the theme in use with
`colors` and `tokenColors`, and an `ideil` object (`radius`, `styles`: slot key to a style in this
file's format) for the slots VS Code's keys cannot carry exactly; VS Code ignores it, and IDEiL's
import reads it, so an export imports back slot for slot (Dark 2026 needs no `ideil` object). It
writes only the file named, and replaces an existing file only when it is a colour theme already
and the question "`<name>` already exists. Replace it?" is answered with Replace (Cancel selected).
A symbolic link at the path is replaced by the new file and the file it points to is left as it is.
The prompt's offered file name is selected, so typing replaces it.
The colours of an imported theme belong to its author. Decision:
`docs/design/theme-designer.md`.

## Keys

### Editor

| key | slot |
|---|---|
| `editor.text` | `editor` |
| `editor.gutter` | `gutter` |
| `editor.gutterCurrent` | `gutterCurrent` |
| `editor.currentLineBg` | `currentLineBg` |
| `editor.selection` | `selection` |
| `editor.trailingWsBg` | `trailingWsBg` |
| `editor.bracketMatchBg` | `bracketMatchBg` |
| `editor.findMatchBg` | `findMatchBg` |
| `editor.findCurrentBg` | `findCurrentBg` |
| `editor.abbrevFg` | `abbrevFg` |
| `editor.indentGuide` | `indentGuide` |
| `editor.currentLineBorder` | `currentLineBorder` |
| `editor.indentGuideActive` | `indentGuideActive` (extra) |
| `editor.bracketBorder` | `bracketMatchBorder` (extra) |
| `editor.selHighlightBg` | `selectionHighlightBg` (extra) |
| `editor.wordHighlightBg` | `wordHighlightBg` (extra) |
| `editor.inactiveSelBg` | `inactiveSelectionBg` (extra) |
| `editor.cursor` | `cursor` (extra) |
| `editor.whitespace` | `whitespace` (extra) |
| `editor.hoverHighlightBg` | `hoverHighlightBg` (extra) |
| `editor.ruler` | `ruler` (extra) |
| `editor.codeLens` | `codeLens` (extra) |
| `editor.linkActive` | `linkActive` (extra) |
| `editor.stickyScrollBg` | `stickyScrollBg` (extra) |

### Tokens

| key | slot |
|---|---|
| `token.keyword` | `tokKeyword` |
| `token.hashCommand` | `tokHashCommand` |
| `token.comment` | `tokComment` |
| `token.docComment` | `tokDocComment` |
| `token.string` | `tokString` |
| `token.interp` | `tokInterp` |
| `token.char` | `tokChar` |
| `token.number` | `tokNumber` |
| `token.attribute` | `tokAttribute` |
| `token.sorry` | `tokSorry` |
| `token.symbol` | `tokSymbol` |
| `token.ident` | `tokIdent` |
| `token.text` | `tokText` |

### Semantic

| key | slot |
|---|---|
| `semantic.function` | `semFunction` |
| `semantic.variable` | `semVariable` |
| `semantic.property` | `semProperty` |

### Chrome

| key | slot |
|---|---|
| `chrome.tabBar` | `tabBar` |
| `chrome.tabActive` | `tabActive` |
| `chrome.tabActiveBg` | `tabActiveBg` |
| `chrome.tabInactiveBg` | `tabInactiveBg` |
| `chrome.tabUnderline` | `tabUnderline` |
| `chrome.border` | `border` |
| `chrome.borderLine` | `borderLine` |
| `chrome.borderActive` | `borderActive` |
| `chrome.header` | `header` |
| `chrome.dim` | `dim` |
| `chrome.status` | `status` |
| `chrome.confirm` | `confirm` |
| `chrome.popup` | `popup` |
| `chrome.popupSel` | `popupSel` |
| `chrome.promptBorder` | `promptBorder` |
| `chrome.helpBorder` | `helpBorder` |
| `chrome.commandBar` | `commandBar` |
| `chrome.accent` | `accent` |
| `chrome.breadcrumbFg` | `breadcrumbFg` |
| `chrome.success` | `success` |
| `chrome.sidebar` | `sidebar` |
| `chrome.sidebarFg` | `sidebarFg` (extra) |
| `chrome.sidebarTitle` | `sidebarTitle` (extra) |
| `chrome.sectionHeader` | `sectionHeader` (extra) |
| `chrome.sectionBorder` | `sectionHeaderBorder` (extra) |
| `chrome.activityBar` | `activityBar` (extra) |
| `chrome.activityInactive` | `activityBarInactiveFg` (extra) |
| `chrome.activityActive` | `activityBarActiveBorder` (extra) |
| `chrome.activityActiveBg` | `activityBarActiveBg` (extra) |
| `chrome.activityBorder` | `activityBarBorder` (extra) |
| `chrome.badge` | `badge` (extra) |
| `chrome.tabBorder` | `tabBorder` (extra) |
| `chrome.tabBarBorder` | `tabBarBorder` (extra) |
| `chrome.tabHover` | `tabHover` (extra) |
| `chrome.tabInactiveFg` | `tabInactiveFg` (extra) |
| `chrome.tabUnfocusedFg` | `tabUnfocusedActiveFg` (extra) |
| `chrome.breadcrumbBg` | `breadcrumbBg` (extra) |
| `chrome.breadcrumbFocusFg` | `breadcrumbFocusFg` (extra) |
| `chrome.statusBorder` | `statusBarBorder` (extra) |
| `chrome.statusHoverBg` | `statusItemHoverBg` (extra) |
| `chrome.statusProminent` | `statusItemProminent` (extra) |
| `chrome.statusError` | `statusItemError` (extra) |
| `chrome.statusWarning` | `statusItemWarning` (extra) |
| `chrome.sliderBg` | `scrollbarSliderBg` (extra) |
| `chrome.sliderHoverBg` | `scrollbarSliderHoverBg` (extra) |
| `chrome.sliderActiveBg` | `scrollbarSliderActiveBg` (extra) |
| `chrome.scrollbarShadow` | `scrollbarShadow` (extra) |
| `chrome.focusBorder` | `focusBorder` (extra) |
| `chrome.widget` | `widget` (extra) |
| `chrome.widgetBorder` | `widgetBorder` (extra) |
| `chrome.widgetShadow` | `widgetShadow` (extra) |
| `chrome.input` | `input` (extra) |
| `chrome.inputBorder` | `inputBorder` (extra) |
| `chrome.inputPlaceholder` | `inputPlaceholder` (extra) |
| `chrome.dropdown` | `dropdown` (extra) |
| `chrome.dropdownBorder` | `dropdownBorder` (extra) |
| `chrome.button` | `button` (extra) |
| `chrome.buttonHoverBg` | `buttonHoverBg` (extra) |
| `chrome.buttonBorder` | `buttonBorder` (extra) |
| `chrome.buttonSecondary` | `buttonSecondary` (extra) |
| `chrome.listActiveSel` | `listActiveSel` (extra) |
| `chrome.listInactiveSel` | `listInactiveSel` (extra) |
| `chrome.listHover` | `listHover` (extra) |
| `chrome.listFocusOutline` | `listFocusOutline` (extra) |
| `chrome.listHighlight` | `listHighlight` (extra) |
| `chrome.menu` | `menu` (extra) |
| `chrome.menuSel` | `menuSel` (extra) |
| `chrome.menuBorder` | `menuBorder` (extra) |
| `chrome.menuSeparator` | `menuSeparator` (extra) |
| `chrome.suggest` | `suggest` (extra) |
| `chrome.suggestSelBg` | `suggestSelBg` (extra) |
| `chrome.suggestBorder` | `suggestBorder` (extra) |
| `chrome.suggestHighlight` | `suggestHighlight` (extra) |
| `chrome.hover` | `hover` (extra) |
| `chrome.hoverBorder` | `hoverBorder` (extra) |
| `chrome.notification` | `notification` (extra) |
| `chrome.notifyBorder` | `notificationBorder` (extra) |
| `chrome.notifyHeader` | `notificationHeader` (extra) |
| `chrome.peekBorder` | `peekBorder` (extra) |
| `chrome.peekTitle` | `peekTitle` (extra) |
| `chrome.peekEditorBg` | `peekEditorBg` (extra) |
| `chrome.peekResult` | `peekResult` (extra) |
| `chrome.peekMatchBg` | `peekMatchBg` (extra) |
| `chrome.titleBar` | `titleBar` (extra) |
| `chrome.titleBarBorder` | `titleBarBorder` (extra) |
| `chrome.commandBarBorder` | `commandBarBorder` (extra) |
| `chrome.editorGroupBorder` | `editorGroupBorder` (extra) |
| `chrome.iconFg` | `iconFg` (extra) |
| `chrome.toolbarHoverBg` | `toolbarHoverBg` (extra) |
| `chrome.sashHover` | `sashHover` (extra) |
| `chrome.pickerGroup` | `pickerGroup` (extra) |
| `chrome.pickerGroupBorder` | `pickerGroupBorder` (extra) |
| `chrome.banner` | `banner` (extra) |
| `chrome.bannerIcon` | `bannerIcon` (extra) |

### Infoview

| key | slot |
|---|---|
| `infoview.goal` | `infoGoal` |
| `infoview.hyp` | `infoHyp` |
| `infoview.turnstile` | `infoTurnstile` |
| `infoview.case` | `infoCase` |
| `infoview.stale` | `infoStale` |

### Panel

| key | slot |
|---|---|
| `panel.header` | `panelHeader` |
| `panel.selection` | `panelSel` |
| `panel.error` | `panelError` |
| `panel.edge` | `panelEdge` |
| `panel.findEdge` | `findEdge` |
| `panel.progress` | `progress` |
| `panel.body` | `panel` (extra) |
| `panel.border` | `panelBorder` (extra) |
| `panel.titleInactive` | `panelTitleInactive` (extra) |

### Diagnostics

| key | slot |
|---|---|
| `diag.error` | `diagError` |
| `diag.warning` | `diagWarning` |
| `diag.info` | `diagInfo` |
| `diag.messageError` | `msgError` |
| `diag.messageWarning` | `msgWarning` |
| `diag.messageInfo` | `msgInfo` |
| `diag.lensError` | `lensError` |
| `diag.lensWarning` | `lensWarning` |
| `diag.lensInfo` | `lensInfo` |
| `diag.hint` | `diagHint` (extra) |

### Git

| key | slot |
|---|---|
| `git.added` | `gitAdded` |
| `git.modified` | `gitModified` |
| `git.deleted` | `gitDeleted` |
| `git.diffAddedBg` | `diffAddedBg` |
| `git.diffRemovedBg` | `diffRemovedBg` |
| `git.diffAddedTextBg` | `diffAddedTextBg` (extra) |
| `git.diffRemovedTextBg` | `diffRemovedTextBg` (extra) |
| `git.treeAdded` | `gitTreeAdded` (extra) |
| `git.treeModified` | `gitTreeModified` (extra) |
| `git.treeDeleted` | `gitTreeDeleted` (extra) |
| `git.treeUntracked` | `gitTreeUntracked` (extra) |
| `git.treeIgnored` | `gitTreeIgnored` (extra) |
| `git.treeConflict` | `gitTreeConflict` (extra) |

### Terminal

| key | slot |
|---|---|
| `terminal.text` | `terminal` (extra) |
| `terminal.cursor` | `terminalCursor` (extra) |
| `terminal.selectionBg` | `terminalSelectionBg` (extra) |
| `terminal.black` | `ansiBlack` (extra) |
| `terminal.red` | `ansiRed` (extra) |
| `terminal.green` | `ansiGreen` (extra) |
| `terminal.yellow` | `ansiYellow` (extra) |
| `terminal.blue` | `ansiBlue` (extra) |
| `terminal.magenta` | `ansiMagenta` (extra) |
| `terminal.cyan` | `ansiCyan` (extra) |
| `terminal.white` | `ansiWhite` (extra) |
| `terminal.brightBlack` | `ansiBrightBlack` (extra) |
| `terminal.brightRed` | `ansiBrightRed` (extra) |
| `terminal.brightGreen` | `ansiBrightGreen` (extra) |
| `terminal.brightYellow` | `ansiBrightYellow` (extra) |
| `terminal.brightBlue` | `ansiBrightBlue` (extra) |
| `terminal.brightMagenta` | `ansiBrightMagenta` (extra) |
| `terminal.brightCyan` | `ansiBrightCyan` (extra) |
| `terminal.brightWhite` | `ansiBrightWhite` (extra) |

## The theme designer's metadata

`Ideil/UI/ThemeSlot.lean` gives every slot (`ThemeSlot.info`, read off the painters):

- **Tab** (`tab`): Editor, Syntax, Workbench, Widgets, Status and Git, Info and Panel, Terminal,
  by what the slot paints (`panel.progress` is on Editor, `chrome.success` on Info and Panel,
  `editor.abbrevFg` on Syntax). Palette (the seeds) and Check (the audit) hold no slot.
- **Subheading** (`heading`) inside the tab, in the designer's order (`headings`): Editor has Text
  and gutter, Current line and selection, Highlights, Guides and whitespace, Overlays; Syntax has
  Keywords, Names, Literals, Comments, Plain text; Workbench has Title and command bar, Activity
  bar, Side bar, Tabs, Breadcrumbs, Lists, Borders, Scrollbars, Toolbars, Text and accents; Widgets
  has Popups and quick pick, Widgets and find, Inputs, Buttons, Menus, Completion, Hover,
  Notifications, Peek; Status and Git has Status bar, Diagnostics, Messages, Error lens, Git
  marks, Diff, Git tree; Info and Panel has Infoview, Panel; Terminal has Terminal, ANSI colours,
  Bright ANSI colours.
- **What it paints** (`paints`): text, a mark (a line, border, guide, icon or caret: a 3:1 contrast
  target instead of 4.5:1), a surface, or text or a mark on its own surface.
- **Surfaces** (`surfaces`, `surface`): the backgrounds its foreground is drawn on, the usual one
  first; a slot with its own surface lists itself first. Code text lists the editor, the current
  line, the selection, find and bracket matches and the diff lines.
- **Front ends** (`drawnIn`, `drawn`, `guiOnly`, `terminalOnly`): the GUI with its pixel chrome,
  the GUI in cells, the terminal. A slot read only as the fallback of another (`tabActiveBg` under
  an unset `chrome.widget`) counts as drawn.

## Theme recipes

`Ideil/UI/ThemeRules.lean` and `Ideil/UI/ThemeRecipe.lean` describe a theme by **seeds and rules**.

- **Seeds** (`Seed`): `background` (one per mode), `accent`, `error`, `warning`, `info` (also git's
  "modified"), `success` (also "added"), `keyword`, `string`, `number`, `function`, `attribute`,
  `variable`. The hues are picked in the recipe's `native` mode; in that mode a seed is used as
  picked wherever it meets its target, in the other mode its lightness is solved so that it keeps
  its own contrast (hue and chroma kept).
- **Controls**: `contrast` (`normal`: text 4.5, large text and marks 3; `high`: text 7, large text
  and marks 4.5; the designer's Contrast control and `C`), `tint` (per
  cent of the background's chroma the neutrals carry), `spread` (per cent of the ladder's distances).
- **Ladder** (`Step`): `S0` is the background; `S1` 1.06 (side bar, panel, status bar, tabs), `S2`
  1.12 (popups, menus, widgets), `S3` 1.18 (current line), `S4` 1.30 (hover rows, selection), `S5`
  1.55 (selected rows), `S6` 1.85, `K1`–`K3` 2.4 / 2.7 / 3.0 (scrollbar), `SH` 1.12 on the
  background's own side (shadows): WCAG ratios from `S0`, away from it.
- **Tiers** (`Tier`): text (design 9), strong (12), muted (5), comment (5.5), mark (3.2), a seed as
  text, a seed's bright variant (its own contrast × 1.25); the minimum is the WCAG target above.
- **Rules** (`Rule`, one for the foreground and one for the background of every slot, `rule`): a
  ladder step, a neutral tier solved on every surface the slot is drawn on, a seed in a tier, a
  solid fill that carries white text, a seed's tint at a ladder step, a link to another slot, a fixed
  colour, the default, or one rule per mode. Text on a tinted surface is solved against the tint's
  step times 1.05, so a seed's hue never moves the text around it.
- **Overrides** (per mode, a slot's whole style), **pins** (frozen: an override in both modes that
  Fix never moves), **links** (a slot's colours follow another slot's; a cycle is refused).
- **Fit** (`ThemeRecipe.fit`): any spec becomes seeds (from the anchor slots `Seed.anchor`),
  controls (grid search) and the fewest overrides, with links where an equal slot reproduces a slot;
  deriving the result reproduces the spec exactly. The shipped presets fit to 110–144 overrides;
  IDEiL Dark to none.
- **Contrast**: every declared pair of IDEiL Dark and IDEiL Light (each foreground against every
  surface `surfaces` lists) meets its target, except the two shadows (`chrome.scrollbarShadow`,
  `chrome.widgetShadow`), which no colour below a dark background can make 3:1.
  `ThemeRules.failuresOnTab` counts the failing declared pairs per designer page.

The recipe is kept in `theme.conf` as `#@` lines after the slot lines; a build that does not know
them skips them as comments. The header line is required; every other line is `#@ key = value`:

```
#@ recipe 1
#@ native = dark
#@ mode = dark
#@ name.dark = IDEiL Dark
#@ name.light = IDEiL Light
#@ radius = 6
#@ seed.background.dark = #14161A
#@ seed.background.light = #FCFCFD
#@ seed.accent = #3994BC
#@ contrast = normal
#@ tint = 100
#@ spread = 100
#@ override.light.token.keyword = #010203 bold
#@ pin = editor.gutter
#@ link.editor.codeLens = chrome.dim
```

The other seeds (`seed.error`, …, `seed.variable`) follow `seed.accent`. A line the reader does not
understand is reported by number and skipped.

A recipe made in both modes (a light and dark pair: the designer generated or edited its other
mode) adds `#@ pair = on`; one that follows the macOS appearance adds `#@ follow = on`; both take
`on` or `off`. A recipe of one mode writes neither line, and a file without them reads as one mode
that does not follow. An IDEiL that does not know the two lines reports them as not understood and
reads the rest. The slot lines are those of the mode the theme was
saved in (`#@ mode`); the designer takes the file's recipe in the other mode when that is the theme
in use (`ThemeFile.designerRecipe`), and a pair that follows starts following at launch
(`ThemeFile.atLaunch`, `ThemeFile.followOfText`).

The last `#@` line of a file written with a recipe is the digest line, `#@ digest = <slots>
<recipe>`: two words of 16 lowercase hexadecimal digits, the 64-bit FNV-1a digests of the slot
colours (every slot's key and style in `ThemeSlot.all`'s order) and of the recipe's `#@` lines as
they are printed (`ThemeFile.digestLine`). On load it says which side was edited by hand:

- the slot lines match their digest and the recipe lines do not: only the recipe was edited (a
  seed, the contrast level, a tint); the recipe wins, the theme is derived from it and nothing
  becomes an override (`Contents.recipeEdited`);
- the slot lines differ: they win as overrides, as below;
- both differ: the slot lines win, and the launch message says both were edited
  (`Contents.bothEdited`).

A file without the line, or with one that is not understood (reported as an ignored line), loads as
if a slot line had been edited; a wrong digest only means "edited".

Reading and writing the whole file (`Ideil/Project/ThemeFile.lean`):

- **Save** (`ThemeFile.toText sp (some r)`, `ThemeFile.saveRecipe`) writes the complete slot lines
  exactly as without a recipe, then the `#@` lines. The designer's Save (`AppJob.saveThemeHome`
  with its recipe) writes the whole recipe: seeds, controls, both modes' overrides, pins, links,
  names, radius, then the digest line. *Preferences: Save Theme* outside the designer writes the
  same: the recipe of a designer tab when one holds it (`State.designerRecipe?`), else the recipe the
  designer would open with and save (`ThemeFile.saveRecipeFor`, through `ThemeFile.save`: the file's
  own recipe when its slot lines are the theme's, else a fit, off the main thread).
  `IDEIL_THEME=off` (and the test executables) write nothing, as for every save. The file is
  written to a temporary file of its own beside it, flushed and renamed into place (mode 0600).
- **Load** (`ThemeFile.ofText`, `ThemeFile.readContents?`) gives the slot lines' spec (exactly what
  `ThemeSpec.ofText` gives), the recipe, the slots edited outside and every ignored line. The slot
  lines win: one that disagrees with what the recipe derives in its shown mode becomes an override
  (seeds kept, no link inferred), its slot is listed as edited outside, and the shown mode's name
  and the radius are taken from the `name` and `radius` lines.
- **Rejected `#@` lines**, each by its 1-based number in the one launch message about ignored
  lines: longer than 512 characters; holding a control character (C0, DEL, C1), a line or
  paragraph separator, or a bidirectional or invisible format character; after the first 4096
  `#@` lines; or not understood. The rest of the file still loads.
- **No header, no recipe**: a file without `#@ recipe 1` is read as slot lines only; its `#@` lines
  are comments and none is reported.
- **When it is read**: start-up reads the file once, through the bounded settings reader (at most
  4 MiB, a regular file, UTF-8; otherwise `theme.conf not read: <why>; the default theme is used`),
  for the slot lines, the Custom entry and whether the pair follows (`ThemeFile.atLaunch`). The
  designer asks for its recipe in a job (`AppJob.themeRecipe`) when it shows a theme without one:
  the file's (`ThemeFile.designerRecipe`, reconciled with the slot lines) when the theme in use is
  the file's, else IDEiL Dark's or IDEiL Light's own, else the theme fitted to seeds. The slots
  edited outside are named once on the designer's hint row.
- Names are kept without those characters and at most 256 characters long, so that what is written
  reads back the same.

## Where the pixel chrome takes its colours

`docs/design/chrome.md` draws VS Code's chrome from the slots: the window (shell) is
`chrome.titleBar`'s background, the cards `chrome.activityBar`, `chrome.sidebar`, `editor.text` and
`panel.body`, their borders `chrome.activityBorder`, `chrome.editorGroupBorder`, `panel.border`; the
tab strip `chrome.widget` (VS Code's `editorGroupHeader.connectedTabsBackground`, which has no slot:
in Dark 2026 it is `#202122`, the same as `editorWidget.background`), the tabs `chrome.tabActive`,
`chrome.tabInactiveFg`, `chrome.tabHover`, `chrome.tabBorder`; lists `chrome.listActiveSel`,
`chrome.listInactiveSel`, `chrome.listHover`, `chrome.listFocusOutline`, `chrome.listHighlight`; the
scrollbar sliders `chrome.slider*` (drawn at VS Code's alpha 133 over the text); menus `chrome.menu*`;
the quick pick `chrome.popup`, `chrome.popupSel`, `chrome.input`, `chrome.focusBorder`; toasts
`chrome.notification*`; buttons `chrome.button*`; the status items `chrome.status`,
`chrome.statusHoverBg`. A slot a theme leaves `default` falls back to the role the cell renderer
gives it. Every painter's reads are recorded as paint provenance (`Ideil/UI/Paint/*`), which the
designer's pointing and its Check page use.
