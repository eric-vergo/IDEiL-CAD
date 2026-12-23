# Scenarios: deterministic regression steps

Every `*.txt` file here runs as one test in `tests/pty/test_scenarios.py` (pexpect + pyte;
no browser). Run them all with `python3 -m unittest tests/pty/test_scenarios.py -v`, or one
with `... -k 03_big5k`. A failure prints `file:line: step failed` and the screen. The last
screen of every scenario is written to `tests/pty/shots/scenario-<name>.txt`.

Format: one step per line, `<command> <argument>`. The argument is the rest of the line
after the first space and is taken verbatim, so regexes need no quoting. Lines starting with
`#` and blank lines are ignored. In paths, `$TMP` (a fresh temp dir per scenario), `$FIXTURES`
and `$ROOT` are substituted, then `$RECOVER{<path>}` by the place of that file's crash-recovery
copy under the scenario's `env` (`recovery_path` in `tests/pty/harness_py.py`). Escapes (`\n \t \r \e \s \\ \xNN \uNNNN`) are decoded only
where noted.

| step | argument |
|---|---|
| `env K=V` | environment for later `open` steps (e.g. `env IDEIL_FAULT=...`) |
| `unenv K` | later `open` steps run without `K` (`unenv IDEIL_ENGINE`: the default engine, which is `supervised`) |
| `kill_child <name>` | SIGKILL every descendant of the app named `<name>` (`ideil-engine`, `lean`); fails when there is none |
| `timeout <s>` | timeout for later expect/assert steps (default 10) |
| `copy <src> <dst>` | copy a file (to edit a fixture without changing it) |
| `write <path> <content>` | create a file (and its directory); content escapes decoded |
| `open <path>... [COLSxROWS]` | start ideil (default 80x24) and wait for the status bar; closes the previous app; several paths open one tab each |
| `type <text>` | text with `<Name>` tokens: `type def a<Enter>b<C-s>` |
| `key <Name> [<Name>...]` | named keys without brackets: `key C-z C-z Up` |
| `raw <bytes>` | raw bytes, escapes decoded |
| `click <col> <row> [left\|right]` | a mouse click (SGR 1006 press + release) on the 1-based cell; default `left` |
| `paste <text>` | bracketed paste, escapes decoded |
| `expect <regex>` / `expect_not <regex>` | wait until the whole screen matches / stops matching (Python `re`) |
| `expect_row <n> <regex>` | wait until row n (negative = from the bottom, -1 = status bar) matches; trailing blanks stripped, so `$` works |
| `expect_cell <row> <col> <attr>=<value>...` | wait until the cell has every attribute (pyte names: `data fg bg bold underscore reverse italics`; colours as pyte names them, e.g. `fg=red`, `bg=default`; booleans `true/false`; `data` escapes decoded, `data=\s` is a space) |
| `expect_cell_re <row> <regex> <attr>=<value>...` | the same for the cell where the first match of `<regex>` (one word, `\s` for spaces) starts in the row |
| `resize <cols> <rows>` | resize, then wait 400 ms (one app tick, so the next resize is seen separately) |
| `expect_cell <row> <col> <attr>=<value>...` | wait until a cell's pyte attributes match; attrs `data fg bg bold underscore reverse` (row < 0 from the bottom): `expect_cell 0 6 fg=blue bold=True`; 16-colour names (`brown` is ANSI 33), hex for truecolour (`fg=569cd6`) |
| `shot <name>` | text dump to `tests/pty/shots/<name>.txt` (PNG screenshots: `tests/harness`) |
| `assert_file <path> <content>` | exact file bytes (UTF-8), escapes decoded, retried until `timeout` |
| `assert_no_file <path>` | the file does not exist |
| `run <shell command>` | runs the command with `sh` in `$TMP` (`$TMP`/`$ROOT`/`$FIXTURES` substituted), waits for it; fails on a non-zero exit |
| `assert_alive` | the app is still running |
| `wait_exit [code]` | wait for the app to exit, optionally check the status |
| `sleep <ms>` | milliseconds, a whole number (a fraction is refused); use rarely; prefer `expect` |

Writing robust steps:
- After an action, wait for its effect, usually the status bar `Ln L, Col C` or the `*` dirty mark.
- pyte cuts rows at the new width and shifts them up when the terminal shrinks. After a
  `resize`, expect text only the app's repaint can produce (see `05_goals_pane.txt`).
- Regex metacharacters in screen text need escaping: `\| Goals`, `q\.lean\*`, `\(no goals\)`.
- Wide characters (CJK, emoji) take two cells in both the app and pyte, which joins the empty
  continuation cell away, so a row reads as the plain text: `expect_row 0 ^   1  -- 漢字$`.
  `Col` in the status bar counts codepoints, not cells (see `14_wide_chars.txt`).

Key names for `key` and `<Name>` tokens in `type` (`tests/pty/harness_py.py` `KEYS`):
`Enter Tab BS Backspace Del Ins Space Esc Up Down Left Right Home End PgUp PgDn F1`..`F12`,
`C-a`..`C-z` (`C-h` is byte 0x08, Backspace), `C-Up C-Down C-Left C-Right C-Home
C-End C-PgUp C-PgDn C-Space C-Slash C-]`, `S-Tab S-Left S-Right S-Up S-Down S-Home S-End S-F3
S-F6 S-F8 S-F12`, `C-S-Left C-S-Right C-S-Up C-S-Down`, `A-Left A-Right A-Up A-Down A-BS A-Enter
A-Grave A-b A-f A-d A-F A-1`..`A-9` (`A-F` is `ESC F`, Alt-Shift-F). Byte sequences are xterm's: `CSI 1;<m>X` with m = 2 Shift, 3 Alt, 5
Ctrl, 6 Ctrl-Shift; `CSI <n>;2~` for Shift-F-keys; Alt without a CSI form is `ESC` + key.

Terminal panel scenarios: `61_terminal_echo` (Alt-` opens a zsh, `echo hi`, hide/show
keeps the screen, `exit` shows the exit line and Enter restarts), `62_terminal_resize_scroll`
(`seq 1 40`, wheel `raw \e[<64;10;18M` scrolls 3 rows a notch with the `[-N]` header marker,
`resize 100 30` + `echo $COLUMNS $LINES`), `63_terminal_focus_keys` (`/bin/sh`: Ctrl-C interrupts
`sleep 5`, Esc and Shift-Tab go to the shell, F6 leaves, Ctrl-Q is the IDE's quit prompt). They
isolate the shell: `env IDEIL_SHELL=/bin/zsh`, `env IDEIL_SHELL_ARGS=` (no `-l`), `env HOME=$TMP`,
`env ZDOTDIR=$TMP` and `write $TMP/.zshrc PS1='$ '\nsetopt no_prompt_sp\nPROMPT_EOL_MARK=\n`
(for `/bin/sh`: `env ENV=$TMP/shrc`). At 80x24 the panel header is row 14 and the body rows 15..21.

Progress and error lens: `65_progress_lens` (`env IDEIL_ERROR_LENS=on`, embedded engine:
the `declaration uses …` warning italic `fg=brown` after a warning line and `unsolved goals` italic
`fg=brightred` after the error's start line only; F1 "toggle error lens" removes both; then
`slow.lean`: `embedded ⟳ L<n>` and `▎` `fg=brown` in the marker cell while busy, gone when idle).
The harness starts every app with `IDEIL_ERROR_LENS=off`, so other scenarios see no lens.
Boundaries and the command bar: `64_boundaries` (120x40, `env IDEIL_CHROME=on`,
`env IDEIL_COMMAND_BAR=on`: row 0 is the bar ` ◀ ▶ … Main.lean — proj … ▯ ▭ ▯` and every pane is one
row lower; a raw SGR press / drag / release on the sidebar border moves its `│`, a double click
resets it to column 27, Ctrl-P puts `> ` on row 0). The harness sets `IDEIL_CONFIG=off`, so no
scenario reads or writes `~/.config/ideil-cad/config`. The bar is the terminal's default at
100+ columns (`docs/design/keys-and-menus.md`); the harness sets
`IDEIL_COMMAND_BAR` = `on` iff `IDEIL_CHROME=on`, else `off`, so the scenarios above keep their rows;
`unenv IDEIL_COMMAND_BAR` sees the real default. Menus by mouse: `94_tui_menus` (120x40 at
the defaults: row 0 is ` ◀ ▶  ≡ …`; `click 7 1` on `≡` lists the menus on rows 1..8 at x 6, a row opens
its items beside it (Lean at x 17 from row 5), Down/Right/Enter work too; `click 10 40 right` on the
status bar opens the panel menu above it, rows 30..38: Problems … Scratchpad, Key Reference).

Find / replace in files: `66_find_in_files` (100x30, `$TMP/proj` without a lakefile, so
the root is the file's directory; key `<A-F>` = `ESC F`: the query box, `[Search (6)]` with rows
`a.lean:1:5  def needle := 1` (the open buffer's unsaved line included, `.lake/d.lean` not),
the match `bg=brown`; Down Enter jumps to `Ln 2, Col 4`; palette "replace in files", `pin`,
the pre-filled query (F-3), `Replace "needle" → "pin": 6 matches in 3 files?`, Enter: `assert_file` on the CRLF and final-newline files, the
open file unchanged on disk, its buffer changed and restored by one Ctrl-Z).

Git marks: `68_git_marks` (120x40, `env IDEIL_GIT=on`; `run git init -q` and an initial
commit in `$TMP`, Ctrl-B shows the sidebar): `⑂ master|main` in the status bar, an untracked file
written later shows ` ?` after F5, editing + saving line 2 gives `a.lean M` and the gutter `▎`
`fg=brown` (16-colour modified), deleting line 4 + saving gives `▔` `fg=brightred` on the line
below the gap, palette "Git: Commit…" with a message says `Committed` and the ` M` / `▎` / `▔`
marks go (the untracked file keeps ` ?`). The harness starts every app with `IDEIL_GIT=off`, so
no other scenario shows git marks.

Diff view and Comparator: `69_diff_view` (100x30, no engine: palette "Compare: Active
File with…", quick open picks `b.lean`, the tab `a.lean ⇄ b.lean`, row 2 `line two` on `bg=red` /
`line 2` on `bg=green`, an added row green, an equal row `bg=default`, Down → `Ln 2`, Esc closes
the tab), `70_comparator_audit` (120x40, `IDEIL_ENGINE=supervised`, `run` copies
`tests/engine/fixtures/comparator` into `$TMP/proj/Comparator`: "Comparator: Audit" gives
`✗ Solution differs: 1 sorry (double_even)`, the `[Audit]` rows and the
`Challenge.lean ⇄ Solution.lean` tab; `run sed` replaces the sorry, a second `open` audits to
`✓ Printed statements match: 3 declarations, 0 sorry, …`).

Code actions: `71_code_actions` (120x30, embedded engine, `tests/engine/fixtures/actions.lean`
copied to `$TMP`): Down to the `exact?` line gives `1 fix (Alt-Enter)` in the status bar, `<A-Enter>`
opens "Quick Fix (Enter applies, Esc closes)" with `Try this: exact Nat.add_comm a b`, Enter puts
it in the buffer (`actions.lean*`, `Applied: …`), one Ctrl-Z restores `exact?`; Down to the
`dropsArg` line, `<A-Enter>` Enter gives `(n _m : Nat)`.

Theme editor: `72_theme_editor` (120x40, `IDEIL_COLORS=24`, `IDEIL_THEME=off`: palette
"Color Theme Editor" opens the `Color Theme` tab (`[Save] [Reset] [Light+]`, the slot list, the
sample on the right), 12 × Down → `Ln 13` = `token.keyword`, Enter opens the picker
(`token.keyword · foreground`), typing `ff0000` shows `#FF0000`, Enter closes it; the sample's
`theorem` (row 2) is `fg=ff0000`, Esc closes the tab and the real tab's `theorem` (row 0) is
`fg=ff0000` too). It never presses Save, so no theme file is written.
VS Code chrome: `73_chrome_tui` (`env IDEIL_CHROME=on`, 120x40, embedded engine, `ok.lean`
in `$TMP/proj` with a `B.lean`): row 0 is the command bar, row 1 the breadcrumbs ` ok.lean › t` once
the symbols arrived, the status bar has `⊗ 0 ⚠ 0`; quick open of `B.lean` gives ` ok.lean ×  B.lean ×`
on row 1, `click 20 2` on B's `×` closes it; F9 shows ` ok.lean:1:1  ⌖ ‖`, F10 a panel header ending
in ` ⤢ ×`, Ctrl-B the sidebar's `▾ OUTLINE` with `ƒ t` / `ƒ double`. `74_decl_marks`
(`env IDEIL_CHROME=off`, embedded engine, `tests/engine/fixtures/status.lean`): the gutter's leading cell has `–`
(`fg=brightblack`: a dim dash, an accomplished declaration without an independent check; `✓✓` in
the success colour only when a second checker accepted it) on `fine`, `?` (`fg=brown`) on `holed`, `!` on `dropsArg`, `✗` (`fg=red`) on `broken`;
a space typed at the end of line 1 clears its mark until the next status brings it back. The
harness starts every app with `IDEIL_CHROME=off`; `64_boundaries` does not set
`IDEIL_CHROME=on` (it would add the breadcrumbs row); `IDEIL_COMMAND_BAR=on` gives it its bar.
The declaration marks are not gated: scenarios with an engine see `✓✓`/`–`/`?`/`!`/`✗`/`⟳` in column 0
of the gutter (`^.  1  …` rather than `^   1  …`).

Blueprint build / serve / cancel: `tests/pty/test_blueprint_commands.py` (a Python test, not a scenario: it
checks processes). It fakes the toolchain: `tests/fixtures/blueprint/mkproj.sh <dir>` writes a Lake project
with `BlueprintMain.lean` whose `lean-toolchain` is `leanprover/lean4:v4.36.0` and a fake elan tree
`<dir>/elan/toolchains/leanprover--lean4---v4.36.0/bin/{lean,lake}`; the app runs with
`ELAN_HOME=<dir>/elan` (so `Ideil.Project.binDir` resolves the fake `lake`, `tests/fixtures/blueprint/fake-lake.sh`:
progress lines, an `error: file:l:c:` line, a tagged python3 grandchild that sleeps on the first build, the
`Preview URL: http://127.0.0.1:8123/` and a tagged server grandchild with `--serve`), `IDEIL_ENGINE=embedded`
(the build hooks live in the engine bridge; with `IDEIL_ENGINE=off` there are none) and
`IDEIL_OPEN_URL=<dir>/open.sh` (the browser opener, logging the URL to `<dir>/opened.txt`). The same fixture
drives `tests/gui/blueprint_build_mouse.txt` in `scripts/gui-smoke.sh`. A scenario can do the same with
`env ELAN_HOME=$TMP/elan`, `env IDEIL_ENGINE=embedded` and a `run bash $ROOT/tests/fixtures/blueprint/mkproj.sh $TMP`
step before `open $TMP/proj/A.lean 160x40` (160 columns: the check label leaves room for `| blueprint :8123`).

Blueprint viewer in the terminal: `96_blueprint_viewer_tui` (the same project, 160x40): with no
window server (`IDEIL_VIEWER=off`, the harness default) `Blueprint: Open` serves the site in process (`|
blueprint :<port>`), falls back to the browser (the URL reaches `IDEIL_OPEN_URL`), Stop Server takes the port
away. The viewer itself with a fake `IDEIL_GUI_BIN` and the jump back: `tests/pty/test_blueprint_viewer.py`.

Sorry tracker: `89_sorry_tracker` (140x40, no engine; `$TMP/proj` with three
files and four real `sorry`, plus one in a line comment, one in a block comment and one in a string):
`Lean: Sorry Tracker` shows `[Sorries (4)]` with the `[Refresh]` row and `? <file>:<line>:<col>  <decl>` rows,
the plain bar gets `| ? 4 sorries` once the scan answered, Down Down Enter jumps to `B.lean` Ln 2 Col 23, typing
`trivial -- ` before the sorry and Ctrl-S recounts to `(3)`. Ready to Prove: `98_ready_to_prove` (160x40, the fake toolchain with the
fixture `_out`, which has a `Ready-to-Prove/index.html` in the fork's markup): `Blueprint: Ready to Prove` serves
the site and hands `http://127.0.0.1:<port>/Ready-to-Prove/` to the browser fallback; with the page removed, the
message says the site has none.
