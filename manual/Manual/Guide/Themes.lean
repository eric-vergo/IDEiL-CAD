/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Manual.Figures.Legend
import VersoManual
import Manual.Meta

open Verso.Genre Manual
open IdeilManual

#doc (Manual) "Themes" =>
%%%
tag := "themes"
htmlSplit := .never
%%%

The colors of IDEiL come from a *theme*. A theme is a style for each of the 190 color roles of
IDEiL. The roles go from the syntax colors of Lean to the selection, the status bar and the sixteen
colors of the terminal. IDEiL includes the themes of VS Code, among them Dark 2026, its current
default, so the window looks as a VS Code user expects. IDEiL also has an editor to make your own
themes. A theme applies at once to every tab and pane.

# Choosing a Theme
%%%
tag := "theme-presets"
%%%

{cmd}[Preferences: Color Theme…] ({menu}[View ▸ Color Theme…], or the Manage menu of the gear of
the activity bar) lists the themes and marks the current theme. {kbd}[Enter] or a click applies the
selected theme. Each theme also has its own command in the {menu}[View] menu:

:::table +header
* * Theme
  * Command
  * Notes
* * Dark 2026
  * {cmd}[Preferences: Dark 2026 Theme (Reset)]
  * the default dark theme of VS Code, and the default of IDEiL in the app and on a terminal with
    24-bit color
* * Dark Modern
  * {cmd}[Preferences: Dark Modern Theme]
  * the previous default of VS Code
* * Dark+
  * {cmd}[Preferences: Dark+ Theme]
  * the classic VS Code dark theme. It is the default on a 256-color terminal.
* * Dark (16 colours)
  * {cmd}[Preferences: Dark 16-Colour Theme]
  * for terminals with only the 16 basic colors. It is the default there.
* * Light+
  * {cmd}[Preferences: Light Theme]
  * the classic VS Code light theme
* * Light 2026
  * {cmd}[Preferences: Light 2026 Theme]
  * the current light theme of VS Code
* * IDEiL Dark
  * {cmd}[Preferences: IDEiL Dark Theme]
  * IDEiL's own dark theme, made from a few seed colors by written rules (see below)
* * IDEiL Light
  * {cmd}[Preferences: IDEiL Light Theme]
  * the same seeds and rules in the light mode
* * Custom
  * {cmd}[Preferences: Custom Theme (theme.conf)]
  * your theme file, which IDEiL reads again from disk
:::

The VS Code themes are exact copies of the colors of VS Code. IDEiL Dark and IDEiL Light are
different. IDEiL builds them from twelve *seed* colors and a written rule for every color role. The
seed colors are the background, an accent, four status colors and six syntax colors. Each rule is
solved for contrast.

Every text color in IDEiL Dark and IDEiL Light reaches at least 4.5:1 against every surface that it
is drawn on. Every line and icon reaches at least 3:1 (WCAG 2). This holds in both modes. The
light mode comes from the same seeds as the dark mode.

In the app, the title bar of the window and the web pages (blueprints, this manual) follow the
theme. A light theme gives them the light appearance of macOS. A dark theme gives them the dark
appearance.

# Following the macOS Appearance
%%%
tag := "theme-follow"
%%%

{cmd}[Preferences: Follow macOS Appearance] ({menu}[View ▸ Follow macOS Appearance], or the last row
of the Color Theme list) makes the window app follow the system. While macOS is dark, the app shows
the dark theme. While macOS is light, it shows the light theme. The app changes as soon as the
system does (in half a second), and the title bar and the web pages change with it. Run the command
again to stop. This is the `window.autoDetectColorScheme` of VS Code:

* A theme can be IDEiL Dark or IDEiL Light, or a theme made in the theme designer as a light and
  dark pair. Then the two themes are the two modes of that pair. Otherwise they are Dark 2026 and
  Light 2026, as in VS Code, until you choose others.
* While it is on, a theme that you choose by hand becomes the theme for the appearance that macOS
  has now. The Color Theme list says which: "Color Theme for the macOS dark appearance". The theme
  for the other appearance stays. VS Code does the same with its "preferred dark" and "preferred
  light" themes.
* In the theme designer, {kbd}[Shift-M] or its {menu}[Follow macOS] button follows the appearance
  with the pair that you design. If you save the theme, it keeps that, and IDEiL follows the
  appearance from its next start.
* After you switch it on, it stays on across launches until you switch it off. IDEiL remembers the
  theme for each appearance. VS Code keeps `window.autoDetectColorScheme` and its preferred themes
  in its settings in the same way. The `config` file of the settings folder holds
  `autoDetectColorScheme`, `preferredDarkColorTheme` and `preferredLightColorTheme`. IDEiL
  remembers a theme by its name in the Color Theme list. An edited theme that is not saved has no
  name, and the last name stays.

IDEiL only reads the appearance of the system. It never changes it. The terminal `ideil` does not
follow it, and the command says so there.

:::callout "note"
A choice of a theme changes the colors for this session. To keep a theme, save it with
{cmd}[Preferences: Save Theme]. IDEiL writes it to `~/.config/ideil-cad/theme.conf` and starts with
it from then on.
:::

# VS Code Themes
%%%
tag := "theme-vscode"
%%%

IDEiL reads and writes VS Code color theme files. These are the `.json` files that a VS Code color
theme extension includes. They can contain comments, as in VS Code.

{cmd}[Preferences: Import VS Code Color Theme…] ({menu}[View ▸ Import VS Code Color Theme…], or
{kbd}[Shift-I] in the theme designer) asks for a theme file. The app uses the Open panel, and the
terminal uses a path prompt. It opens the file in the theme designer as a preview. The whole window
shows the imported theme. The toolbar of the designer says what the import found:

* *keys read* are the entries of the `colors` of the file, the `tokenColors` rules and the IDEiL
  entries that gave IDEiL a color. *ignored* are the other entries. These are color keys that IDEiL
  has no role for, values that are not colors, and rules that match none of the syntax of Lean.
* *slots set* are the color roles that the file colored. *at default* are the roles that it leaves
  unset. They keep the default color (in the terminal, the terminal's own colors) and not a
  color that IDEiL invents.
* *contrast problems* are the pairs that the Check page lists for the imported theme, measured on
  its scenes. The count reads `contrast problems …` until they are measured.

{kbd}[Enter] or {menu}[Accept] makes the imported theme the theme that you edit. IDEiL fits its
seeds and rules in the background, so the tools of the designer work on it. {kbd}[Esc] or
{menu}[Cancel] restores the theme that you had, exactly as it was. While the preview is shown, you
can look only at the pages, the rows and the scenes. An accepted theme is kept like any other
theme. {cmd}[Preferences: Save Theme] (or {kbd}[Ctrl-S] in the designer) writes it to your theme
file.

IDEiL reads these items:

* colors written `#RGB`, `#RGBA`, `#RRGGBB` or `#RRGGBBAA`. IDEiL mixes a color with transparency
  over the surface that it is drawn on, as VS Code shows it.
* the syntax colors from `tokenColors`. IDEiL matches them to the syntax of Lean as VS Code matches
  them (the most specific scope wins). If a theme has no rule for one of the scopes of Lean, IDEiL
  uses a related general rule. Examples are `keyword.control` for keywords and `support.function`
  for functions.
* `include`, the base theme that a file extends. IDEiL reads it if it is a `.json` file in the
  theme's own folder or below it, at most four files deep.
* `banner.background`, `banner.foreground` and `banner.iconForeground`, the colors of the banner
  that says that a folder is in restricted mode. A theme that sets none of them shows the banner in
  the colors of the active selection of the list, as VS Code does. Every built-in theme sets none of
  them. IDEiL replaces a text color that is too faint on the background of the banner (below 4.5:1)
  by white or black. It replaces an icon color below 3:1 by the text color. The Workbench page of
  the designer lists the two roles (`chrome.banner`, `chrome.bannerIcon`). Its Check page measures
  the pair of the banner.

A theme file is only data. IDEiL runs nothing in it. IDEiL refuses these items:

* an `include` that leads outside the folder of the theme (an absolute path, `..`, a link)
* a file over 2 MiB
* a file nested too deeply.

A damaged file gives one message and changes nothing.

{cmd}[Preferences: Export Color Theme for VS Code…] ({menu}[View ▸ Export Color Theme for VS Code…],
or {kbd}[Shift-E] in the designer) writes the theme in use as a VS Code color theme file. The path
prompt offers a name made from the name of the theme (`dark-2026-color-theme.json`). You can type
another path. The offered name is selected, so the text that you type replaces it. An absolute path
that you type after it replaces the whole text.

The file has the `colors` and `tokenColors` of VS Code. If VS Code has no key for a role of IDEiL,
the exact style of the role goes into an `ideil` section. This also happens if two roles of IDEiL
share one key with different colors. VS Code ignores that section. Thus an import of the file gives
the same theme again.

Export writes only the file that you name. It never writes your theme file. It writes over an
existing file only when that file is a color theme already.

It does this only after you answer the question "`<name>` already exists. Replace it?" with
{menu}[Replace] ({menu}[Cancel] is selected). If the path is a symbolic link, the new file replaces
the link, and the file that the link points to stays as it is. The question says so.

:::callout "note"
The colors of an imported theme belong to its author. Check the license of the theme before you
give a theme that you exported from it to others.
:::

# The Theme Editor
%%%
tag := "theme-editor"
%%%

{cmd}[Preferences: Color Theme Editor] ({menu}[View ▸ Color Theme Editor]) opens the *Color
Theme* tab, the theme designer. Most of the tab is a preview of the whole app. The preview shows
the explorer, the editor with diagnostics, the infoview, the problems and the status bar, or one of
nine other built-in scenes. The code of the app draws it with the theme that you edit, so it looks
exactly like the real thing.

On the left is a list of the current page. Along the bottom, the tray shows the seed colors of the
theme and its ladder of surfaces with their contrast against the background. Every change shows at
once in the preview and in every other tab.

:::annotated IdeilManual.Figures.Shots.themeDesigner
The theme designer. It shows the values of the current page on the left and the preview of the app
on the right.
:::

: The header

  The first row of the toolbar holds these items:

  * {menu}[Undo], {menu}[Redo], {menu}[Cancel] and {menu}[Save]
  * the name of the theme, with `● edited` after you changed it
  * the {menu}[Mode] switch
  * {menu}[Follow macOS] (in the window)
  * the Contrast control
  * the counts of the theme (`12 seeds · 3 overrides · 2 ✗`).

  When the tab is narrow, the row keeps to one line. It drops and shortens items in a fixed order,
  and it never cuts a word in half:

  * first the seeds and overrides counts
  * then Undo, Redo, Cancel and Follow macOS (their keys {kbd}[z], {kbd}[Shift-Z] and
    {kbd}[Shift-M] still work)
  * then the Contrast control ({kbd}[Shift-C] still works) and the word Mode
  * at the very narrowest, `● edited` becomes `●`, and the name of the theme loses words from its
    end.

  The second row starts with the filter, then the page pills.

: Pages

  {kbd}[1] to {kbd}[9] (or the bracket keys `[` and `]`) show the pages in this order:

  * Palette (the seeds)
  * Editor
  * Syntax
  * Workbench
  * Widgets
  * Status and Git
  * Info and Panel
  * Terminal
  * Check.

  The pill of each page shows how many contrast problems the page has (`✗3`, or `…` while IDEiL
  measures the scenes). It also shows how many values of the page the last edit changed (`●2`).

: Find a value

  Press {kbd}[/], or click the filter at the start of the pills row, to type a filter text. Every
  page then lists only the rows that contain the text, ignoring case. The text can match these
  items:

  * the key of a value (`token.keyword`)
  * its heading or group
  * its VS Code key (`editorCursor.foreground`)
  * the name of a seed
  * on the Check page, the color, surface or place of a problem.

  The pills count what the filter keeps. The total of the toolbar stays the total of the whole
  theme. If the filter hides the selected value, the selection moves to the first value that the
  filter keeps on the page.

  The line under the preview follows. Thus the keys act on a row that you see. {kbd}[Enter] or an
  arrow key ends the input of the text and keeps the filter. {kbd}[Esc] or the `×` of the filter
  clears it.

: Choose a value

  Move with {kbd}[Up] and {kbd}[Down], or click a row. Click the pill of a page to show the page.
  Click a seed in the tray to select the seed.

  The line under the preview says what paints the element under the pointer as you move over it:
  `token.ident · follows editor.text · on editor.text bg`, the contrast and its target. In the
  window, a frame shows the element. A click on the preview selects the value that controls what
  you clicked (a keyword, an identifier, the status bar…). {kbd}[g] goes to the value that it
  follows.

  {kbd}[t] and {kbd}[Shift-T] move through the regions of the preview in reading order.
  {kbd}[Enter] selects the region that you moved to. {kbd}[b] switches between its text and its
  background. {kbd}[s] and {kbd}[Shift-S] show the next or previous scene.

  Where the selection paints, the preview underlines it, and in the window it outlines it too. The
  outline also covers the values that follow the selection through a link, for example the
  interpolation braces, which follow the keyword color. An edit of the selection changes them as
  well. IDEiL draws a scene that it did not show before at once, and it draws the preview at once
  after a mode switch. The pointer works on the new scene when its map of what paints where arrives
  a moment later. A click that you make in the meantime selects then.

: The card

  {kbd}[Enter] opens the card of the selection under its row. The card shows these items:

  * its value
  * where it comes from (a rule of the recipe of the theme, an override, a pin, a link)
  * its contrast against every surface that it is drawn on, with a place for each
    (`on editor.selection · 3.94✗ · editor, line 9`). Rows marked `via` are drawn through a value
    that follows this one.

  The last rows of the card hold its controls, which you can click: `Enter colour`, `r reset`,
  `p pin`, `l link`, `g source`, `f fix`. {kbd}[Esc] (or the close button of the card in the
  window) closes the card. In the window, the card also shows the OKLCH lightness, chroma and hue
  of the color as three strips. Click a strip to set that value, or click its `◂ ▸` to change it a
  little.

: Change a color

  {kbd}[Enter] on the card (or its {menu}[Colour…] button) opens the color picker on the selection.
  The picker has a hue strip, a saturation and lightness grid, R, G, B and hex fields, and the
  flags. To change the color, use one of these:

  * Click or drag on the strip and the grid.
  * Use the arrow keys ({kbd}[Shift] for finer steps).
  * Use the wheel.
  * Use the `◂ ▸` buttons of the fields.
  * Type six hex digits.

  {menu}[OK] ({kbd}[Enter]) keeps the color. {menu}[Cancel] ({kbd}[Esc]) restores the color that the
  picker opened with. {menu}[Default] uses the default color of the terminal or window. On the
  Palette page, the picker changes a seed, and every value made from it follows.

: Fix contrast

  {kbd}[f] fixes the worst contrast problem of the selected value. It changes the lightness only,
  until the value meets its target. A pinned value never moves.

  Sometimes the value cannot reach the target on its own side of the surface (black text on a dark
  background). Then Fix moves it to the other side and says so. If no lightness reaches the target
  on that surface, the bottom row says so and tells what white and black reach.

  {kbd}[a] fixes every problem on the page at once, each value against all the surfaces that it is
  drawn on. Thus a fix keeps the pairs that were fine. A problem never prevents a save.

  Some values are drawn reversed. Their background is the color of the text, as in a reversed status
  bar. For such a value, Fix changes the color that is drawn. If the value has no color of its own
  (it shows the text of the editor, for example), Fix gives it one, an override. The Check page says
  so before you press it.

: The Check page

  Page 9 lists every contrast problem of the theme, worst first. It first lists each pair of a
  color drawn on a surface in the scenes that is below its target. Then it lists the pairs of
  values that no scene draws yet, marked `declared`.

  Each problem has two lines. The first line has the contrast now and after Fix (`2.34 → 4.54`) with
  the value. The second line has the surface, where in which scene it is seen, and a {menu}[Fix]
  button. If Fix leaves the problem alone, a third line says why. These are the reasons:

  * the value is pinned
  * no lightness reaches the target on that surface
  * no single lightness meets all its surfaces.

  These keys work on the Check page:

  * {kbd}[Up] and {kbd}[Down] move through the problems. The preview shows the scene of the problem
    and outlines where its value paints.
  * {kbd}[f] or {menu}[Fix] fixes the selected problem.
  * {kbd}[a] or {menu}[a Fix all] fixes all problems.
  * {kbd}[Enter] shows the value on its own page with its card.
  * {kbd}[Shift-F] or {menu}[F Fit] turns the theme into seeds and overrides again from its colors
    as they are now. The colors do not change. {kbd}[z] restores the old design.

  Below the problems, the page lists what it does not judge:

  * colors that the program of the terminal chose for its output
  * outlines drawn in the color of their own fill
  * fixed colors that are not part of the theme
  * colors that the app blends
  * in a terminal, the pairs drawn in the terminal's own colors ("12 pairs use your terminal's
    own colours"), which IDEiL cannot measure.

  IDEiL Dark and IDEiL Light have no problem on this page. There is no color-blindness view, and
  {kbd}[c] says so.

: The contrast level

  The Contrast control of the toolbar (`Contrast ◂ Normal ▸`, or {kbd}[Shift-C]) chooses the
  targets for the theme, from WCAG 2.2. *Normal* asks 4.5:1 for text, and 3:1 for large text and
  marks (lines, borders, guides, icons, the caret). *High* asks 7:1 for text, and 4.5:1 for large
  text and marks. A press switches between them.

  The rules of the theme solve for the level that you choose. Thus IDEiL Dark and IDEiL Light become
  higher-contrast themes at once. The counts, the Check page, {kbd}[f], {kbd}[a] and the card judge
  against the level. Fit keeps it. IDEiL Dark and IDEiL Light have no contrast problem at High
  either. Save writes the level as `#@ contrast = high`.

: Color depth

  {kbd}[q] (or the {menu}[q 24-bit] control on the Check page) shows the preview as a terminal with
  256 colors draws it. A second press shows it as a terminal with 16 colors draws it. A third press
  shows the full color again. The line under the preview says "as a 256-colour terminal shows it".

  The Check page then lists the problems at that depth. It measures them on the colors that such a
  terminal draws (the theme's own ANSI colors for the first sixteen). It also names the values
  that a 16-color terminal draws in another color (the borders, which become gray: "16-colour
  fallback").

  This is always the picture of the terminal, in the window too, because only a terminal draws with
  fewer colors. Fix works on the full colors. Press {kbd}[q] to return to them first.

: Rules, pins and links

  {kbd}[r] resets the value to its rule. {kbd}[p] pins it, and Fix leaves a pinned value alone.
  {kbd}[l] links it to the value that it follows, or unlinks it. {kbd}[i] and {kbd}[u] toggle italic
  and underline. {kbd}[d] and {kbd}[Shift-D] set the foreground or the background to the default.

: Undo, Cancel, Save

  {kbd}[z] and {kbd}[Shift-Z] (or {menu}[Undo] and {menu}[Redo]) undo and redo, one edit at a time.
  A pin, and a link that changes no color, are steps of their own. {menu}[Cancel] returns to the
  theme that you opened the designer with. {menu}[Save] (or {kbd}[Cmd-S] in the tab, or
  {cmd}[Preferences: Save Theme]) writes the theme to `~/.config/ideil-cad/theme.conf`. IDEiL writes
  nothing before that.

  Save writes every color and the design that they were made from: the seeds, the contrast level,
  the overrides, the pins and the links. When IDEiL starts again with that file, the designer shows
  them as you left them. An edited theme is called `<theme> (edited)`. The designer shows its
  messages on its bottom row.

: Design preparation

  IDEiL first turns a theme that was not made in the designer, for example a VS Code theme, into
  seeds and overrides. These give exactly the same colors. This takes a moment and happens in the
  background while the designer opens. Until it is done, the source column of the list says
  `preset`. IDEiL keeps the edits and a Save that you make in the meantime, and applies them, in
  order, as soon as the design is ready.

  IDEiL also prepares the edits that change the whole theme in the background. These are the
  {menu}[Mode] switch, {kbd}[o], {kbd}[Shift-C] and {menu}[Follow macOS]. They generate the other
  mode, or derive the theme again, off the main thread. Until the theme changes, the bottom row says
  `<edit>: being prepared…`. IDEiL applies keys that you press in the meantime after it, in order.
  {kbd}[z] before the edit is done cancels the edit.

: Dark and light

  The {menu}[Mode] switch of the toolbar shows which mode of the theme you edit, `Dark` or `Light`.
  {kbd}[m] (or a click on the other side) shows and edits the other mode, in the preview and in the
  whole window.

  A theme made in one mode gets its other mode the first time that you switch. IDEiL makes the other
  mode by these rules:

  * Each color that you changed keeps its hue and the contrast that it had, solved again against
    the background of the other mode.
  * A pinned color is copied as it is.
  * Every contrast target that the first mode meets is met in the other mode too.

  From then on, you edit the two modes like one. The color of a seed belongs to both modes. The
  backgrounds and your changes to single values belong to one mode. {kbd}[o] generates the other
  mode again from the mode that you edit, and replaces what you changed there. {kbd}[z] undoes it.
  Save keeps both modes.

: Both modes side by side

  {kbd}[Shift-P] (or the {menu}[Pair] button of the tray) shows the scene twice. The dark mode is on
  the left and the light mode is on the right, each in its own colors. The line under the previews
  says which one you edit. The pointer and the outlines work on that preview. The other preview
  shows what an edit does to the other mode. {kbd}[Shift-P] again shows one preview.

  The previews must have a window that is wide enough for two. Below that width, IDEiL shows one
  preview. The bottom row says "Pair: needs a wider window to show the scene in both modes (P again:
  one preview)". The view stays on and shows both when the window is wide enough.

: The tray

  Along the bottom, the tray shows the seed colors of the theme as chips (a click selects the seed,
  and Palette lists them too). It also shows the *ladder* of the theme. The ladder has the neutral
  surfaces:

  * the background `S0`
  * the side bar and panels (`S1`)
  * popups (`S2`)
  * the current line (`S3`)
  * hovered and selected rows (`S4`, `S5`)
  * the steps of the scrollbar and the shadows.

  Each surface shows its contrast against the background underneath. IDEiL makes the ladder from the
  background seed. If you change the background, every surface follows at the same distances. At the
  end of the tray is the {menu}[Pair] control.

: The preview's size

  {kbd}[v] hides the list, so the preview gets the whole width. When the window is too small for
  both, the list fills the tab, and {kbd}[v] shows the preview instead. When the row is too narrow
  for all page pills, the pills shorten their names, or show one page between `◂` and `▸`.

  In the window, the preview is the app itself. The same code that draws the window draws it at the
  size of the preview, with its fonts, icons and controls. The pointer names exactly what you point
  at. The places that an edit of the selection changes are outlined. If you resize the window, IDEiL
  lays out the preview again as you drag.

: The terminal's own colors

  In the terminal, some themes draw with the terminal's own colors, which only the terminal
  knows. These are Dark (16 colours), and the default foreground and background of the terminal
  under any theme. When `ideil` starts, it asks the terminal for these colors, once. They are the
  default foreground and background and the 16 palette colors. IDEiL does not wait for the answer.
  The answer arrives in half a second or is ignored.

  Contrast figures that IDEiL can compute only with those colors then say "measured against your
  terminal's colours". They say it on the card, on the line under the preview, and after the counts
  in the toolbar. The page counts include them. A terminal that does not answer leaves those figures
  "not measurable".

  IDEiL asks nothing when the output is not a terminal, or inside tmux or GNU screen (which answer
  for themselves, or not at all). It also asks nothing with `IDEIL_TERM_COLORS=off`. The window app
  never asks.

# The Theme File
%%%
tag := "theme-file"
%%%

`~/.config/ideil-cad/theme.conf` is plain text, with one `key = value` for each line and `#`
comments. You can edit it by hand and load it with {cmd}[Preferences: Custom Theme (theme.conf)]:

```
name = My Theme
radius = 6
token.keyword = #569CD6 bold
editor.selection = fg:default bg:#264F78
chrome.status = reverse
```

`name` is the name of the theme. `radius` is the corner radius of the rounded boxes of the app in
points. Every other key is a color role (the theme editor shows the key of each role). Its value is
a style:

* a color alone for the foreground
* `fg:` and `bg:` for both
* any of the flags `bold`, `italic`, `underline`, `reverse`.

A color is `#rrggbb`, `idx:N` (the 256-color palette), `std:N` or `bright:N` (the 16 basic colors,
`N` from 0 to 7), or `default`. Roles that the file does not mention keep the colors of Dark+.
IDEiL skips a line that it cannot read, and says once at start which line was the first one
skipped.

A theme file can also hold the recipe of the theme, as lines that start with `#@` after the color
lines. The recipe has the seeds, controls, overrides, pins and links that the theme was made from,
for both the light and the dark mode. The Save of the designer writes these lines.
{cmd}[Preferences: Save Theme] outside the designer writes the same recipe as the Save of the
designer does. A program that does not know these lines reads them as comments and still gets every
color.

The last `#@` line, `#@ digest = <slots> <recipe>`, holds two digests. One is of the color lines
and one is of the recipe lines, as Save wrote them. At the next start, they tell IDEiL which side
you edited by hand:

- You edited only a recipe line (a seed, the contrast level, a tint). The recipe wins, and IDEiL
  derives the theme from it. Nothing becomes an override.
- You edited a color line. The color lines win, and IDEiL keeps your value as an override of the
  recipe. The designer says so on its bottom row the next time that it opens.
- You edited both. The color lines win, as above, and the start-up message says that you edited
  both.

IDEiL reads a file without the digest line as if you edited a color line. IDEiL skips a `#@` line
that is damaged, too long or has control characters, and counts it in the start-up message. The
rest of the theme still loads.

A theme made as a light and dark pair says so with `#@ pair = on`. A theme that follows the macOS
appearance says so with `#@ follow = on`. The color lines are those of the mode that you saved in.
A file without these lines holds the colors of a theme only.

If the theme gives no text color for some items, they draw their text white or black, whichever
reads better. These items are buttons, the lit segment of the {menu}[Mode] switch, badges and the
selected row of the quick pick.

{env}`IDEIL_THEME` chooses the theme at start:

* If it is unset, IDEiL uses the theme file, if there is one.
* `light` is for Light+.
* `dark` is for the default dark theme.
* A path is for another theme file (read at start, written by Save).
* `off` is for the default, with no file read or written.

In a terminal with fewer colors, IDEiL maps 24-bit colors to the nearest colors that the terminal
has.
