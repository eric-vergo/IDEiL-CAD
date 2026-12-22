/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import Manual.Meta

open Verso.Genre Manual
open IdeilManual

#doc (Manual) "The Terminal Editor" =>
%%%
tag := "tui"
htmlSplit := .never
%%%

`ideil` is IDEiL in a terminal. It is the same program as the app in all parts except the drawing
and the input. These parts are the same:

* the commands and the menus
* the Lean engines
* the infoview
* the panel and its tabs
* the Explorer and the blueprint tools.

`ideil` runs in a terminal emulator that supports UTF-8 and the escape sequences of xterm
(`TERM=xterm-256color`), for example Terminal.app. The terminal tests run it in pyte, a terminal
emulator written in Python, and they check the key sequences of Terminal.app. No test runs it in
other terminals, for example iTerm2, kitty or WezTerm. `ideil` runs locally or over SSH. It works
without a mouse.

# Starting the Terminal Editor
%%%
tag := "tui-start"
%%%

Run `lake build` in the repository of IDEiL. The program is `.lake/build/bin/ideil`. Run the
program on a folder, on files, or on both:

```
ideil                                   # the Welcome tab, in the current folder
ideil ~/src/my-project                  # a folder
ideil MyProject/Basic.lean Main.lean    # files, one tab each
ideil --engine external ~/src/my-project
```

The first argument that is a folder becomes the workspace. The other arguments are files. The
options come before the paths:

: `--engine supervised|embedded|external|off`

  This sets the Lean engine (see {ref "engines"}[Engines and Toolchains]). It is the same as
  {env}`IDEIL_ENGINE`.

: `--checker con-leche|off`

  This sets the second checker that runs after a save. It is the same as {env}`IDEIL_CHECKER`.

: `--blueprint-status <folder>`

  This prints the freshness of the blueprint for the folder (the fingerprint, the record and the
  verdict). Then the program exits with one of these codes:

  * `0` for fresh
  * `1` for stale or never built
  * `2` for no blueprint.

  This option is useful in scripts.

Any other option prints a short usage text with the main environment variables. Then the program
exits.

# How It Differs from the App
%%%
tag := "tui-differences"
%%%

: Keys

  {kbd}[Ctrl] takes the place of {kbd}[Cmd]. {kbd}[Ctrl-S] saves, {kbd}[Ctrl-P] goes to a file and
  {kbd}[Ctrl-K Ctrl-P] pins the infoview. A terminal cannot tell some keys apart. Thus a few
  commands have other keys in the terminal editor (the {ref "key-reference"}[Key Reference] lists
  both):

  * {kbd}[F1] for the command palette
  * {kbd}[Alt-Shift-F] for Find in Files
  * {kbd}[Alt-\`] for the terminal panel
  * {kbd}[Alt-Enter] for Quick Fix
  * {kbd}[F9] for the infoview.

  {kbd}[Alt] keys arrive as {kbd}[Esc] followed by the key. Thus {kbd}[Esc] then {kbd}[b] is also
  a word left.

  IDEiL never types the string control sequences that a terminal sends into the text, whatever
  their length. These sequences are OSC, DCS, APC, PM and SOS, for example answers to queries.
  IDEiL drops a sequence that never ends after 5 s of silence. When `ESC ]`, `ESC P`, `ESC X`,
  `ESC ^` or `ESC _` comes alone, it becomes its {kbd}[Alt] chord after 50 ms.

: Menus

  The {kbd}[≡] at the top left opens the menus. The menus of the terminal editor add
  {menu}[File ▸ Quit] ({kbd}[Ctrl-Q]) and {menu}[View ▸ Redraw Screen] ({kbd}[Ctrl-L]). They leave
  out what must have a window: zoom, web tabs and scrollbars.

  If the terminal application shows a title, it is `IDEiL - Basic.lean`. A `*` is in the title
  while the file has unsaved changes.

  IDEiL shows the title row when the terminal is at least 100 columns wide. `IDEIL_COMMAND_BAR=on`
  shows it always. Without the title row, a right click on the status bar opens a menu. The first
  row of that menu leads to the menus.

  The same menu lists the tabs of the panel (Problems, Build, Terminal, Search, Audit, Sorries,
  Scratchpad). A right click on the header of the panel lists them too, after the rows that belong
  to the header. Thus you can reach the tabs with the mouse while the status bar is hidden.

: Layout

  The side bar starts hidden. It also hides below 100 columns. The chrome is simpler: IDEiL draws
  the panes with box characters, and the status bar shows its items as text. All panes still work.
  {kbd}[Ctrl-B], {kbd}[F9], {kbd}[F10] and {kbd}[Alt-\`] show them.

  A long message continues on up to three rows over the editor, to the right of the side bar. Thus
  the last rows of the side bar stay visible. If a message is too long for these rows, it ends with
  `…`.

  A message whose meaning rests on a qualification is different. Examples are an acceptance of the
  compiled build beside sources that changed, and the second check of a declaration. IDEiL shows
  such a message in a short form. The short form says the qualification first ("kernel replay:
  sources changed since the build — only the compiled build was accepted"). Thus a cut never leaves
  the positive half alone.

  {cmd}[Notifications: Show Recent Messages], or a click on the message line, shows the recent
  messages whole. The newest message is first. The list also has a message that the next message
  replaced at once. A message that quotes a result of `#cad` begins with how long ago it was first
  shown. {kbd}[Page Down] and {kbd}[Page Up] scroll a long list.

: Mouse

  Clicks, drags, the wheel and right clicks work in terminals that report the mouse. Nearly all
  terminals do. To use the text selection of the terminal instead, hold the key that your terminal
  uses for this, often {kbd}[Option] or {kbd}[Shift]. Or start IDEiL with `IDEIL_NO_MOUSE=1`.

: Clipboard

  Copy and Cut send the text to the clipboard of the terminal with the OSC 52 escape sequence.
  Most terminals accept this sequence. Some terminals accept it only when it is set to On. For
  paste, use the paste of your terminal.

: Colors

  IDEiL uses 24-bit color when the terminal says that it has it (`COLORTERM=truecolor`). Otherwise
  IDEiL uses 256 or 16 colors, with a theme for each. `IDEIL_COLORS=16|256|24` overrides the
  detection.

: Math and images

  IDEiL shows formulas as a Unicode approximation (`\frac{1}{1-x}` as `1⁄(1-x)`). It shows images
  as a box with their size and format.

: Files

  Open Folder and Open File ask for a path in a prompt that lists the entries of the folder. There
  is no file dialog.

# Web Pages
%%%
tag := "tui-web"
%%%

The terminal has no web tabs. {cmd}[Blueprint: Open] and {menu}[Help ▸ Documentation] open the
page in a small viewer window. The window is the web view of the app, without the editor. This
happens when you work at the Mac and `IDEiL-CAD.app` (or `ideil-gui`) is installed. Links from
the blueprint to Lean declarations still open the declarations in the terminal editor.

Over SSH, or with `IDEIL_VIEWER=off`, the page opens in your web browser instead. The message says
why. The terminal editor reads the manual from `IDEiL-CAD.app`. This is the copy in
`/Applications` (or `~/Applications`), or an `IDEiL-CAD.app` in the same folder as the `ideil`
program. It never reads the manual of an app with another name. {env}`IDEIL_DOCS` names another
folder.

# The Screen
%%%
tag := "tui-screen"
%%%

IDEiL uses the alternate screen of the terminal, as full-screen programs do. It gives the screen
back when it quits. Thus the scrollback of your shell is not changed. `IDEIL_NO_ALT_SCREEN=1`
stays on the normal screen.

IDEiL follows the size of the terminal when you resize the window. If the screen looks wrong, for
example after another program wrote to the terminal, press {kbd}[Ctrl-L] ({cmd}[Redraw Screen]).
IDEiL then draws the screen again from scratch.

If a signal stops IDEiL (a closed terminal window, `kill`), IDEiL restores the modes of the
terminal. It also writes the recovery copies of unsaved files before it ends (see
{ref "recovery"}[Recovery of Unsaved Changes]).

# The Terminal's Menus
%%%
tag := "tui-menus"
%%%

The {kbd}[≡] menu lists the menu names (File, Edit, View, Go, Lean, Git, Blueprint, Terminal,
Help). Press {kbd}[Enter] or click a name to open that menu beside the list. Press {kbd}[Up] and
{kbd}[Down] to move, and {kbd}[Enter] to pick an entry. Press {kbd}[Esc] to close the menu. Every
entry shows its key.
