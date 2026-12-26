/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import Manual.Meta

open Verso.Genre Manual
open IdeilManual

#doc (Manual) "Editing Text" =>
%%%
tag := "editing"
htmlSplit := .never
%%%

The IDEiL editor works like VS Code and other modern editors. You type at the cursor, and the
arrow keys move the cursor. To select text, press {kbd}[Shift] with a movement key. The usual
macOS keys move the cursor to the start or the end of a line or a file. This chapter lists the
details that matter when you write Lean:

* how indentation works
* what counts as a word
* how undo groups your edits
* the line commands
* the Unicode input that you know from other Lean editors.

Each IDEiL editor has one cursor. IDEiL does not have more than one cursor or column selection.
For a change in many places, use {ref "find-bar"}[Replace] (with a regular expression if
necessary) or {cmd}[Rename Symbol].

# Typing and Indentation
%%%
tag := "typing"
%%%

Lean source is indented with spaces. IDEiL indents in steps of two:

* {kbd}[Enter] starts the new line with the indentation of the current line. After a line that opens
  a block, it adds two more spaces (see below).
* {kbd}[Tab] inside the leading spaces of a line indents to the next two-column stop. Elsewhere it
  inserts two spaces.
* {kbd}[Backspace] inside the leading spaces moves to the previous two-column stop.

A line opens a block if it ends in `by`, `:=`, `where`, `do`, `=>`, `then` or `else`. A line also
opens a block if it ends in an opening bracket `(`, `[`, `{` or `⟨`, or if the line has only `·`.

If the cursor is on or directly after a bracket (`( ) [ ] { } ⟨ ⟩ ⦃ ⦄ « »`), IDEiL highlights the
partner of the bracket. IDEiL does not count brackets in comments or strings.

# Moving and Selecting
%%%
tag := "moving-selecting"
%%%

The arrow keys, {kbd}[Page Up] and {kbd}[Page Down] move the cursor. With {kbd}[Shift], they
select. In the app, the macOS keys work as in every Mac text field:

:::table +header
* * Key (app)
  * Moves to
* * {kbd}[Cmd-Left] / {kbd}[Cmd-Right]
  * the start of the line (first the first non-blank character, then column 1) / the end
* * {kbd}[Cmd-Up] / {kbd}[Cmd-Down]
  * the top / the bottom of the file
* * {kbd}[Option-Left] / {kbd}[Option-Right]
  * the previous / next word
* * {kbd}[Cmd-Backspace] / {kbd}[Cmd-Delete]
  * deletes to the start / the end of the line
* * {kbd}[Option-Backspace] / {kbd}[Option-Delete]
  * deletes the previous / next word
* * {kbd}[Home] / {kbd}[End]
  * the start (first non-blank, then column 1) / the end of the line
:::

If you add {kbd}[Shift] to a movement, it selects instead. In the terminal editor,
{kbd}[Ctrl-Left] and {kbd}[Ctrl-Right] move by word. {kbd}[Alt-Backspace] and {kbd}[Alt-D] delete a
word. {kbd}[Ctrl-Home] / {kbd}[Ctrl-End] go to the top and the bottom of the file.

*Words* follow the identifiers of Lean. Letters of any script, digits, `_`, `'`, `!`, `?` and
subscripts belong to a word. Thus `h₁`, `α'` and `Nat.succ_le` (up to the dot) are each one word. A
run of other symbols is a word of its own.

The mouse works as follows:

* A click places the cursor. A drag selects. Past the top or the bottom of the text, the editor
  scrolls.
* {kbd}[Shift] and a click extend the selection to the click.
* A double click selects the word. A triple click selects the line.
* The wheel scrolls. A horizontal wheel or trackpad swipe scrolls long lines sideways. If you turn
  the wheel while you drag a selection, the selection extends to the text under the pointer.

{kbd}[Esc] clears the selection.

In the app, the line with the cursor has a thin outline (the `editor.currentLineBorder` of the
theme). The outline never covers the text. Its left edge is the last point of the gutter. A theme
that leaves that color unset draws no visible outline.

## Very Long Lines
%%%
tag := "long-lines"
%%%

IDEiL draws a line that is longer than 10,000 characters only up to there. The line ends with a
`Show more (1.9 MB)` marker that gives the size of the rest, as `editor.stopRenderingLineAfter` does
in VS Code. IDEiL draws the cursor after the marker if the cursor is past that point. A click after
the marker puts the cursor at the end of the line. Sideways scrolls stop where the marker fits.

Everything else works on the whole line: the typed text, the selection, find, brackets, copy and
save. A click on the marker draws the rest of the line, as in VS Code. From then on, that editor tab
draws its long lines whole as you scroll in them. Each frame draws the 20,000 characters around the
scroll position. Thus even a line of 2,000,000 characters scrolls as fast as a short line.

IDEiL draws a line of 20,000 characters or more in the text color, without syntax or semantic
colors (`editor.maxTokenizationLineLength` in VS Code). Neither limit is a setting in IDEiL.

A key on a long line costs about the same as a key on a short line, if the line is plain ASCII. A
key on a line of 2,000,000 characters takes about 3 ms of the frame.

A line can have other characters (Greek letters, mathematical symbols). On such a line, a typed
character or a Backspace takes about 6 ms of the frame, anywhere on the line. The editor remembers
where its last edit cut the line, and finds the next column from there. Enter in the middle of such
a line still takes about 20 ms. On a line of 20,000,000 characters with other characters, each key
takes about 40 ms. The check for invisible characters reads the changed line once.

The other places that quote a line read only what they show:

* A Search row keeps about 30 characters before its match and 250 after it.
* The messages and hovers of the infoview, and the Problems rows, cut a line past 10,000
  characters with `…`.
* A diff tab draws each half of a line up to 10,000 characters.

# The Gutter
%%%
tag := "gutter"
%%%

The gutter, to the left of the text, shows the line numbers. Between the line numbers and the
text, it has one column of marks. Each mark is also a button:

: Line numbers

  A click on a line number puts the cursor at the start of that line.

: Diagnostics

  An error, warning or information icon is on a line with a message. A click shows the message. If
  Lean offers fixes there, a click also shows the list of fixes ({ref "diagnostics"}[Diagnostics]).

: The light bulb

  The light bulb shows that Lean has code actions for the line. A click opens {cmd}[Quick Fix…]
  ({ref "code-actions"}[Code Actions]).

: Declaration marks

  The marks `✓✓`, `–`, `?`, `!` and `✗` are on the first line of a declaration
  ({ref "decl-status"}[Declaration Marks]).

: Git bars

  Git bars show the lines that were added, modified or deleted since the last commit. A click
  opens the menu to show the diff or to revert the block ({ref "git-marks"}[Change Marks]).

# Clipboard and Undo
%%%
tag := "undo-clipboard"
%%%

{kbd}[Cmd-X], {kbd}[Cmd-C] and {kbd}[Cmd-V] cut, copy and paste through the system clipboard.
{kbd}[Cmd-A] selects all. If nothing is selected, Cut and Copy do nothing, and IDEiL says so.

{kbd}[Cmd-Z] undoes and {kbd}[Cmd-Shift-Z] (or {kbd}[Cmd-Y]) redoes. Undo works in these steps:

* A run of typed characters is one step.
* A run of deleted characters is another step.
* Every command is one step of its own, for example a line move, a comment toggle, a replace-all,
  a rename or a code action.

A pause of a second, a click or a cursor move ends a run. If the undo reaches the saved text, the
tab is clean again.

In the terminal editor, Cut and Copy also send the text to the clipboard of your terminal. They use
the OSC 52 escape sequence, where the terminal permits it. IDEiL inserts a paste from the terminal
(its own paste key) as one edit, without auto-indentation or abbreviations. A paste stays one paste
when the terminal pauses while it sends the paste. After five seconds of silence, IDEiL pastes the
text that it received so far.

# Lines and Comments
%%%
tag := "line-commands"
%%%

: {kbd}[Cmd-/] — {cmd}[Toggle Line Comment]

  This command comments or uncomments the line of the cursor, or every line that the selection
  touches. It uses the line comment of the file: `--` in Lean, and `#` in TOML, YAML, Python and
  shell files. JSON, Markdown and plain text have no line comment. For these files, IDEiL does not
  change the lines and says so.

  If every non-blank line is already commented, IDEiL removes the comment marks. Otherwise it adds
  the mark and a space at the smallest indentation. Thus the block stays aligned.

  In the terminal, {kbd}[Ctrl-K Ctrl-C] and {kbd}[Ctrl-K Ctrl-U] do the same. In VS Code for Mac,
  whose keys the app follows, these keys add and remove a comment. IDEiL does not have this.

: {kbd}[Option-Shift-Down] — {cmd}[Duplicate Line], {kbd}[Option-Shift-Up] — {cmd}[Copy Line Up]

  Duplicate Line copies the line, or the selected lines, below itself. The cursor goes to the copy.
  Copy Line Up copies them above. The cursor stays on the upper copy. In the terminal,
  {kbd}[Ctrl-D] duplicates the line.

: {kbd}[Cmd-\]] / {kbd}[Cmd-\[] — {cmd}[Indent Line] / {cmd}[Outdent Line]

  Indent Line indents the line or the selected lines by two spaces. IDEiL does not change a blank
  line inside a selection. Outdent Line removes up to two spaces from each line. The cursor moves
  with the text. In the terminal, {kbd}[Tab] indents at the cursor.

: {kbd}[Option-Up] / {kbd}[Option-Down] — {cmd}[Move Line Up] / {cmd}[Move Line Down]

  These commands move the line or the selected lines. The selection stays.

Each of these commands is one undo step.

# Folding
%%%
tag := "folding"
%%%

A range of lines can be closed, so that only its first line stays on screen. The text does not
change, and the hidden lines are saved, searched and checked as before. A range is a line with
deeper lines below it, a block comment, a namespace or section, or a heading in Markdown.

* Move the pointer over the line numbers. A chevron shows at each line that starts a range. Click it
  to close or open the range.
* A closed line has the mark `⋯` after it. Click the mark to open the range.
* Up and Down go over the hidden lines. Find, Go to Definition, Next Problem and undo open the range
  that they lead into.

: {kbd}[Option-Cmd-\[] — {cmd}[Fold], {kbd}[Option-Cmd-\]] — {cmd}[Unfold]

  Fold closes the innermost open range around the cursor. Unfold opens the range that is closed at
  the line of the cursor. {cmd}[Toggle Fold] ({kbd}[Cmd-K Cmd-L]) does the one or the other.

: {kbd}[Cmd-K Cmd-0] — {cmd}[Fold All], {kbd}[Cmd-K Cmd-J] — {cmd}[Unfold All]

  These commands close and open every range of the file.

: {cmd}[Lean Text / Rows]

  This command shows a Lean file as rows, one for each declaration and each `#` command, with a
  header that names it. All rows are closed at first. Click a header to open the row, and click it
  again to close it. An error, a warning or the word `sorry` in a row shows on its header. The
  command also goes back to the plain text. Both are the same document with one undo history.

  After a click on a header the keyboard is with the header, which has a ring around it, also when
  the row is open. {kbd}[Up] and {kbd}[Down] go from header to header, {kbd}[Left] closes the row
  and {kbd}[Right] opens it. No key there changes the code. Click in the code or press
  {kbd}[Enter] to edit it in place, and press {kbd}[Esc] to go back to the header.

  A selection has a closed row as a whole, with its doc comment and its attributes, and the header
  of each selected row is marked. If some of them are not on screen, the message line says how
  many. From the header of a closed row, {kbd}[Shift-Up] and {kbd}[Shift-Down] select rows: Delete
  removes them, and typing, Cut and Paste do nothing. A selection that begins in the code is one
  of text, and typing replaces it with the marked rows.

  An undo or a redo lights up the rows that it changes, until the next key or click. It also opens
  the first of them. With the next change, that row closes again, unless you click in its code or
  press {kbd}[Enter].

# Unicode Input
%%%
tag := "abbreviations"
%%%

The notation of Lean is Unicode. IDEiL has the same backslash abbreviations as the Lean extension
for VS Code (its table of more than a thousand entries). Type `\` and the name of the
abbreviation. IDEiL replaces the text when no longer name can follow, or when you type a space,
{kbd}[Tab] or {kbd}[Enter]:

:::table +header
* * You type
  * You get
* * `\to`, `\r`, `\->`
  * `→`
* * `\a`, `\b`, `\G`
  * `α`, `β`, `Γ`
* * `\N`, `\Z`, `\R`
  * `ℕ`, `ℤ`, `ℝ`
* * `\forall`, `\ex`, `\la`
  * `∀`, `∃`, `λ`
* * `\le`, `\ne`, `\sub`
  * `≤`, `≠`, `⊆`
* * `\<`, `\>`
  * `⟨`, `⟩`
* * `\x`, `\o`, `\circ`
  * `×`, `∘`, `∘`
* * `\_1`, `\^2`
  * `₁`, `²`
:::

A space or {kbd}[Enter] that completes an abbreviation is also typed. {kbd}[Tab] completes the
abbreviation and types nothing. {kbd}[Backspace] shortens the name. {kbd}[Esc] or a cursor move
leaves the text as typed. `\\` gives a backslash. Some abbreviations place the cursor inside the
result (`\<>` gives `⟨⟩` with the cursor between the brackets).

Abbreviations work in Lean and Markdown files, in the editor only. The search box, the command
palette, Go to File and the other prompts take the text as typed, as in VS Code (see
{ref "find-in-files"}[Searching Files]). Inside a TeX formula of a comment or a Markdown text, the
backslash starts a TeX command instead. Thus `$\alpha$` stays as you type it (see
{ref "math"}[Math Preview]). {cmd}[Toggle Unicode Abbreviations]
({menu}[View ▸ Unicode Abbreviations]) switches the abbreviations between on and off.

IDEiL shows characters that change how text reads but that you cannot see. It does not hide them.
A bidirectional control reorders the text after it. The bidirectional controls are U+061C, U+200E,
U+200F, U+202A to U+202E, and U+2066 to U+2069. IDEiL shows each of them as `⇄`.

IDEiL shows an invisible character as `▯`. These are the invisible characters:

* U+200B to U+200D, and U+2060 to U+2064
* U+FEFF
* the soft hyphen U+00AD
* U+034F
* the Hangul fillers U+115F, U+1160, U+3164 and U+FFA0
* U+17B4 and U+17B5
* U+180B to U+180F
* the line and paragraph separators U+2028 and U+2029
* the deprecated format characters U+206A to U+206F
* the variation selectors U+FE00 to U+FE0F and U+E0100 to U+E01EF
* the tag characters U+E0000 to U+E007F.

Each marker is in a cell of its own, in the warning color and, in the macOS app, boxed. The cursor
moves over a marker as over any character. A file that has any of these characters gets one
warning in the Problems tab. The warning is at the first of them. It gives their number and the
name of the first one. Such text can read differently from what Lean reads.

The app uses the same markers instead of these characters wherever it shows a file name or another
text that it did not write. These places are the tabs, the Explorer, the Problems tab, the
breadcrumbs, the title bar and the title of the window. Thus a name that holds U+202E cannot pass
for another name.

A control character (U+0000 to U+001F, and DEL) shows as its picture from the Control Pictures of
Unicode. Examples are `␇` for BEL, `␛` for ESC and `␡` for DEL. VS Code draws them in the same way.
This applies in names, titles, the editor and the cells of the terminal editor. A tab character is a
blank.

The C1 controls are U+0080 to U+009F. The editor of the app shows U+0085 as `�` (U+FFFD), and
draws the others as its font does, as the editor of VS Code does. The terminal editor shows every
C1 control as `�`. A C1 control that is written to a terminal is a control sequence.

Some spaces show as `␣` in these places:

* the file names and titles of the app
* every other text of its own chrome
* the title of the window.

These are the spaces other than the plain space that the invisible-character highlight of VS Code
boxes: U+00A0, U+2000 to U+200A, U+202F, U+205F and U+3000. The editor and the terminal editor show
them as blanks.

A web tab shows its page path percent-decoded only if the decoded text holds none of these
characters, and no control character or soft hyphen. Otherwise it shows the path as encoded.

# Languages and Highlighting
%%%
tag := "languages"
%%%

IDEiL picks the language of a file from its name. These are the languages:

* Lean 4 (`.lean`, {file}`lakefile.lean`)
* Markdown (`.md`)
* TOML (`.toml`, `lakefile.toml`)
* JSON (`.json`, {file}`lake-manifest.json`)
* YAML
* Shell (`.sh`, `.bash`, `.zsh`)
* Python
* Plain Text ({file}`lean-toolchain` and everything else).

Each language has its own syntax colors. After a Lean file is checked, Lean itself refines its
colors (semantic highlighting). Only Lean files have an engine.

When the status bar is shown, it has the language at the right. Click the language, or run
{cmd}[Change Language Mode] ({menu}[View ▸ Change Language Mode…]), to switch the tab to another
language. Markdown, TOML, Python, shell and YAML files have an outline too. It has their headings,
tables, functions and keys (see {ref "outline"}[The Outline and Breadcrumbs]).
