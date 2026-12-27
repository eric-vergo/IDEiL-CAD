/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import VersoManual
import Manual.Meta
import Ideil.Project.Tree
import Ideil.Rt.IO

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open IdeilManual

#doc (Manual) "The Test System" =>
%%%
tag := "arch-testing"
htmlSplit := .never
%%%

IDEiL is tested in layers, from pure functions to the real app driven by a script. Its repository
must pass a small number of *gates*. A gate is a check that fails the build of a release when a rule
is broken. It is not a document that asks people to obey the rule.

{file}`scripts/qa.sh` runs all the gates that need no display (about eight minutes). The GUI suites
run their windows as background instances. Only the few checks that need the visible screen or real
input take a lock.

The layers follow from the architecture. The editor is a pure reducer
({ref "arch-overview-reducer"}[The Pure Reducer]). Thus most of its behavior can be tested without a
terminal or a window: the test gives it events, and compares states and frames. Only what is outside
the reducer needs the slower layers: the shells, the operating system, the processes of the engines
and the pixels.

# The Test Layers
%%%
tag := "arch-testing-layers"
%%%

The test programs below start nothing without a selection. The option `--all` runs all their checks,
and `--help` gives the list of the options. A program refuses an option that it does not know.

: Unit — `ideil-test` ({file}`LeanTests/Unit.lean`)

  The unit layer tests these parts:

  * the core, the lexers and the terminal layer
  * the pty calls of the runtime
  * the pure parts of the project services
  * the reducer driven by keys: open, type, save, undo, find, the file tree, git and the diff
  * the terminal emulator against its fixtures.

: Stub — `ideil-gui-test` ({file}`LeanTests/Gui.lean` and the modules that it runs)

  The GUI shell's own loop on a *stub backend* ({api}`IdeilGui.Stub`). The stub records what is
  drawn, and lets the test inject input. Each area has its own test module. The areas include the
  menus, mouse handling, dialogs, the pixel chrome and the web tabs. They also include math
  rendering, the find bar, sessions and themes.

  The stub runs the same code as the real app. The step language of the scripted GUI (below) also
  runs on it. Thus a script can be checked without a window.

: Engine — `ideil-engine-test`, {file}`tests/engine/run.sh`

  The pure helpers of the engines that need `Lean.*`. Then the three engines against fixture files
  with expected outputs, and the supervised engine directly against the embedded engine. Also the
  watchdog, through `ideil-engine --watch` ({ref "arch-engine-tests"}[The Engines]).

: Runtime, interpreter, kernel — `ideil-rt-test`, `ideil-interp-test`, {file}`tests/kernel/run.sh`

  * file and process calls against the real system
  * the IR interpreter against Lean's own evaluator, on a corpus of fifty programs
  * the second checker, con-leche, and the rule that judges its answers
    ({ref "arch-kernel-tests"}[Kernel Checks]).

: Fuzz — `ideil-fuzz` ({file}`LeanTests/FuzzMain.lean`, {file}`LeanTests/Fuzz/`)

  Random inputs for each parser and pure helper that reads text that IDEiL did not write. Each
  result is checked against an oracle. Failing inputs are shrunk, and kept as regression cases
  ({ref "arch-testing-fuzz"}[Fuzzing]).

: Pty — `python3 -m unittest discover -s tests/pty`

  The real terminal editor `ideil`, run in a pseudo-terminal and read through the `pyte` terminal
  model. This layer has 144 *scenarios* in {file}`tests/scenarios/`. It also has Python test modules
  for the flows that need more:

  * projects and builds
  * blueprints
  * crashes and recovery
  * the engines in the editor
  * a Mathlib project, when `IDEIL_MATHLIB_DIR` is set
  * a stress run.

: Scripted GUI — {file}`scripts/gui-smoke.sh`, {file}`scripts/gui-regress.sh`

  The real macOS app under a step script, with screenshots, assertions on the state of the app,
  pixel checks and golden images.

Each test executable turns off the settings files of the user before it runs. Each settings module
has a `disabled` flag for this. The pty suite and the GUI scripts set the corresponding `IDEIL_*`
variables to `off`. Thus no test can read or change the configuration of a user.

# Scenarios
%%%
tag := "arch-testing-scenarios"
%%%

A scenario is a text file of steps. The steps run against the terminal editor in a pseudo-terminal
of a given size. A step can do one of these actions:

* open a file
* type, or press keys
* wait for text
* check a screen row against a regular expression
* check the contents of a file on disk
* take a screenshot
* wait for the exit code.

```
open $TMP/new.lean
expect_row -1 ^IDEiL  .*new\.lean  Ln 1, Col 1
type theorem t : 1 = 1 := rfl<Enter>-- ∀ x, x = x
expect Ln 2, Col 14
key C-s
expect Saved
assert_file $TMP/new.lean theorem t : 1 = 1 := rfl\n-- ∀ x, x = x\n
key C-q
wait_exit 0
```

The runner ({file}`tests/pty/harness_py.py`) gives each scenario its own temporary directory, a time
limit and the isolation variables. Scenarios are the preferred regression tests for a reported bug.
The steps of the bug become a file, and the file stays.

For an interactive investigation, {file}`tests/harness/` drives the same binary from the command
line. It has these parts:

* a daemon that runs the app under a pty
* an `xterm.js` oracle for the text, cursor and attributes
* a headless browser for PNG screenshots of the terminal.

Thus a person or a script can examine the terminal editor step by step, and turn what they find into
a scenario.

# Scripted GUI Runs
%%%
tag := "arch-testing-gui"
%%%

The macOS app reads a step script from {env}`IDEIL_GUI_SCRIPT` ({api}`IdeilGui.Script`). The steps
include these:

* `wait`, `key` and `type`
* `mouse press|release|drag|wheel` at a cell or *at a named target*
* `move`, `menu <Menu> <Item>`, `resize`, `shot <png>` and `quit`
* two assertion steps, `expect` and `probe`.

The assertion steps read the state and the composed screen of the last frame
({api}`IdeilGui.Probe`). Examples are the active tab, the cursor, the overlay, the panel, the
messages and the web tabs. The steps wait until a condition holds, or fail the run.

The events of the script are injected into the real event loop at frame boundaries. Real input still
flows. A pointer step can aim at a point near a target: `mouse <kind> @<name> by <dx> <dy>` and
`move @<name> by <dx> <dy>`. The offset is in points from the center of the target.

Some of the targets and probe keys are these:

* the target `pick.close:<k>`: the `×` of a quick-pick row
* the target `gutter.mark:<line>`: the diagnostic mark of a shown line, 1-based
* the probe key `image` (`fit`, `300%`)
* the probe key `scroll`: the first shown line of the focused editor, 1-based
* the probe key `cell`: the cell of the editor font in hundredths of a point
* the probe key `masks` (`masks N bytes B evicted E refused R within caps`): the formula mask store.

The step `masks <n> <w> <h>` stores masks of that size. The step `web <id> flood <n> <link>` is for
the test build only (`ideil_gui_webview_flood` in {file}`c/ideil_gui_testhooks.c`, with a stand-in
in {file}`c/ideil_gui_nohooks.c`). In one native call, it queues `n` lines that a page can cause in
bulk. Then it queues a press in the page and a jump to `link`, with which the flow of the web gate
ends. A `quit` step repeats its Ctrl-Q confirmation every 30 frames, at most ten times. When the
app exits with code 0 before all `expect` steps run, {file}`scripts/gui-drive.sh` fails the run
with exit code 4. It also names each `expect` step that did not run. All flow runners use it. The
runner writes the log of the app (`gui.log`) into the folder `<work>.run` next to the work folder,
and counts the `expect` steps that ran there. The work folder is the workspace of the app. Thus the
Explorer, Go to File and the search do not show the files of the runner, and a replace cannot change
them. A flow can end when the app exits, if its last step is `quit` and each `expect` step ran.

```
resize 140 40
wait 1500
mouse press @text:bar_:=_1 left 2
mouse release @text:bar_:=_1
menu Edit Find
expect find ~ /5 case=smart word=false regex=false
mouse click @find.word
expect find ~ /4 case=smart word=true regex=false
shot find_bar_word.png
```

*Named targets* make such scripts robust. Each clickable part of the pixel chrome registers a name
with its rectangle: a tab, a button, a toggle, a line of text. A step can say `@find.word` instead
of a pixel position. Thus a change of layout does not break the script, but a target that is gone
does.

Each user-visible feature gets a *mouse-only* script. Such a script has only `wait`, `move`,
`mouse`, `menu`, `resize`, `shot`, `quit` and assertions. Thus each feature can be reached without a
keyboard shortcut. The named targets are part of the hit testing of the user interface, and are
documented with it ({ref "arch-ui-chrome-targets"}[Named Targets]).

{file}`scripts/gui-smoke.sh` runs a smoke script and the scripts for each feature.
{file}`scripts/gui-regress.sh` runs regression scripts with pixel checks on their shots. It also
runs the *golden-image* comparison ({file}`tests/gui/golden.sh`). This comparison takes the stable
states of the chrome at a fixed size and theme:

* the empty window
* a project
* split tabs
* the problems panel
* the palette
* a tab menu
* the find bar
* the rendered math.

It compares them with `tests/gui/golden/*.png`, to a small tolerance for each channel. The blinking
cursor and the status card, which depends on timing, are masked. A run with a different editor
font on the same cell grid must fail
(`GOLDEN_ENV=IDEIL_GUI_FONT=/System/Library/Fonts/SFNSMono.ttf`). This shows that the comparison
is sharp enough.
An update of the goldens needs an explicit flag, and the new images are reviewed before they are
committed.

One more golden pins the hit testing of the GUI without pixels. For a matrix of chrome states, the
stub suite probes a grid of window points. It digests what a press, a drag and a hover do at each
point, with the named targets and the composed frame. Then it compares the digests with
{file}`tests/digests/hit-digests.txt`. A refactor of the hit path or the painters must leave every
digest unchanged. A change that must change them says so, and generates the file again.

Real input, such as clicks from another app and physical window drags, is checked by hand or with
{file}`scripts/mac-drive.sh`. This script posts events only to a process that it started, and only
keys from an allow-list. Before it posts, it checks that the window is frontmost and that the
pointer is in it.

Scripted runs are background instances. These are never active and never on a screen, so many of
them run at the same time. Only what activates an app, posts real input or needs the frontmost
window takes the GUI lock (`/tmp/ideil-gui.lock`). Thus two such runs never compete for the screen
({ref "arch-gui-testing-parallel"}[Many Runs on One Machine]). `gui-lock.sh run --waited FILE`
records how long a run waited for the lock. `scripts/mac-smoke.sh --selftest` checks the smoke
runner without a window.

The same scripts take the screenshots of the manual. {file}`scripts/docs-shots.sh` runs the
`tests/gui/docs_*.txt` flows hidden, and writes their shots into the image folder of the manual.
`bash scripts/docs-shots.sh --list` prints the flows that a run without names takes. This list
leaves out the `docs_*_mouse.txt` flows, which are smoke flows of {file}`scripts/gui-smoke.sh`, not
pictures.

# The Feature Registry
%%%
tag := "arch-testing-features"
%%%

{file}`docs/FEATURES.md` is a matrix with one row for each registered feature and one column for
each test layer. The features are each palette command, menu entry, key binding, mouse target and
setting. Each cell names the tests that exercise the feature, by check name, scenario, test method
or script.

IDEiL reads the registry from the code, and nobody keeps it by hand. `ideil-features`
({file}`LeanTests/FeatureDump.lean`) prints these items:

* the command table
* the macOS menu bar and the menu tree of the terminal
* the key map and its chords
* the configuration keys.

{file}`scripts/feature-coverage.sh` checks the matrix against this output. It fails in these cases:

* A feature has no row.
* A row names a feature that is gone.
* A row cites a test that does not exist.
* A row cites a GUI script without a recognized invocation.
  The runners are {file}`scripts/qa.sh`,
  {file}`scripts/accept.sh`, {file}`scripts/gate.sh`, {file}`scripts/gui-smoke.sh`,
  {file}`scripts/gui-regress.sh`, {file}`tests/gui/app-flows.sh`, the modules of the pty suite, and
  the scripts that they call. The check reads the commands and the flow lists. It does not
  execute the tests. Use the suite results to see which tests ran and passed.
  A script that a person runs by hand gets the mark
  `manual: docs/hand-tests/<file>.md` in the column of real QA.

Thus a new command without a test cannot land without notice. Also, a renamed test cannot leave its
rows without a test.

The manual obeys the same rule ({ref "arch-testing-gates"}[Gates]). Each row of the matrix must map
to a section of the User Guide. The Key and Command References are generated from the same registry.

# Fuzzing
%%%
tag := "arch-testing-fuzz"
%%%

Some input was not written by IDEiL:

* the files of an opened project
* the output of the tools that run on it
* the bytes that a program prints in the terminal
* the requests that a local process sends to the site server.

`ideil-fuzz` gives the code that reads this input random inputs. It checks each result against an
*oracle*. An oracle is one of these:

* a round trip: decode what the encoder wrote, or parse what the printer wrote.
* a reference. Examples are the linear {file}`.gitignore` glob against the backtracking definition
  that it replaced, and the matcher of the find bar against a set-based matcher. Another example is
  the diff against a longest common subsequence.
* an equivalence. Examples: a stream given whole or in reads of any size, and a lexer cache updated
  after an edit or built from the start.
* an invariant. Examples: spans in their line and in order, and the cursor of the terminal in its
  grid. Also a permitted web action after a recent press, and a recovery copy whose name is one safe
  path component.

`ideil-fuzz --list` names the targets and what each one checks.

Each input is a byte string. The generator of a target writes bytes biased toward its grammar, that
is, the delimiters, escapes and keywords that change its state. Some targets need parameters, such
as a grid size, an edit, or how a stream is cut into reads. Such a target reads them from the first
bytes of the input, with zero past the end. Thus each byte string is an input of each target, and
one shrinker and one file format serve all targets.

A check also fails when the code under test panics. An index out of range prints a message on the
standard error of Lean and continues. Thus the harness sends that stream to a buffer while each
input runs.

The harness *shrinks* a failing input. It deletes chunks, then replaces single bytes by simpler
ones, while the input still fails. It writes the input as `tests/fixtures/fuzz/<target>/<hash>.bin`.
Each run replays the stored cases first.

A case named `open-<hash>.bin` is a defect that is known and not fixed. The run replays and reports
it, but does not fail because of it. Its target tells which inputs show the defect. Thus the random
inputs that find it are counted, not failed. The fix removes both marks.

Inputs too large for the random targets run one time each, and are timed:

* nesting a hundred thousand levels deep
* a megabyte of one delimiter
* a hundred thousand terminal parameters
* a glob of twenty stars.

These inputs find a recursive parser that uses all of the stack, and a scan that became quadratic.

The `fuzz` stage of {file}`scripts/qa.sh` runs these parts:

* the replay
* a self-test of the harness. Bugs planted in copies of two real parsers must be found and shrunk to
  the smallest failing input. A planted panic must be caught, and a written case replayed.
* the extreme inputs
* each target on a fixed number of inputs from a fixed seed. Thus the stage is the same on each run.

{file}`scripts/fuzz-long.sh` runs the targets on request, at new random seeds and with longer
inputs, for a given time. It prints each seed that it used.

Some oracles refuse most random inputs before their real check. Examples are a recovery copy header,
and a settings or session file. Such a target tells which inputs get to that check
(`Target.reaches`). It also gives the smallest part of a run that must get there
(`Target.minReachPct`). A run below this limit fails. Thus a generator that moves away from the
grammar cannot pass by a test of nothing.

The `recovery-copy` and `settings-session` targets mutate well-formed files (`Gen.mutate`), so that
about half of their inputs get to the check. The self-test of the harness plants bugs in copies of
the copy and session writers, which the run must find. The `library-record` target writes and reads
back the download record of the Library. Each value obeys its rules, the record has five lines, and
the round trip holds.

# Gates
%%%
tag := "arch-testing-gates"
%%%

: `build` — `lake build --wfail`

  Each target, test executables included, with warnings as errors. Each C and Objective-C object is
  compiled with `-Werror`.

: `purity` — {file}`scripts/purity-check.sh`

  * The runtime IO of the toolchain is only on the allow list of {file}`docs/PURITY.md`, and never
    under {file}`Ideil/Rt/`.
  * Each C file has fewer than a hundred lines.
  * Each non-Lean file in the repository is in the ledger, with a header comment, a purpose and a
    comment on each function.
  * The Non-Lean Surface part of the manual matches the ledger
    ({ref "arch-overview-io"}[Where IO Happens]).

: `brand`

  The product is written *IDEiL* in all text that a person reads. Environment variables stay
  `IDEIL_*`, and Lean names stay {api}`Ideil`. The gate has a self-test.

: `feature-coverage`, `docs`

  The feature matrix above, and {file}`scripts/docs-build.sh`. This script builds this manual. A
  warning fails it, for example a missing docstring, a broken reference or an example whose output
  changed. The script checks the site, and runs {file}`scripts/docs-coverage.sh`. That script checks
  these properties:

  * Each feature row has a User Guide section.
  * Each `IDEIL_*` variable is described.
  * The generated references are current.
  * An Architecture chapter describes each module outside the user interface.

: `proofs` — {file}`scripts/proofs-check.sh`

  The theorems about the code of IDEiL are in the separate Lake package {file}`proofs/`. The check
  has these parts:

  * The check runs in a sealed build ({file}`scripts/sealed-build.sh`). The script makes a new
    private directory for each run. It writes only the tracked sources of the checked libraries into
    it, each file from its git blob. It puts each dependency there at its pinned revision, from the
    git objects of the package. The check never reads the build folders of the checkout.
  * Before a program of the toolchain runs, the script compares each file of the toolchain with its
    digest in {file}`scripts/toolchain-pins.txt`.
  * The script gives its directory to the caller only in a result file that the caller made. It
    removes a directory only directly under its root, with its marker, and it follows no link.
  * In the sealed directory, Lake builds the checker first. Lake then names the source file of each
    checked module. The checker scans those files before Lake builds anything of IDEiL. Lake then
    builds the theorems and the product programs, and the checker reads the built modules.
  * The export takes only Lean sources, the C sources of {file}`c/` and a short list of files. It
    refuses a build folder, a hidden file and a compiled file. The script makes the build folders
    itself, and they are empty before the build. Before and after the build, no folder of the
    search path of Lean other than the toolchain's has an entry with the name of a module root of
    the toolchain, such as `Init`. Thus the commit cannot replace a module of the toolchain.
  * The script writes a seal manifest with the SHA-256 of each built file.
  * Before it runs another trusted script, the release script compares each file of
    {file}`scripts/trusted-base.txt` in the checkout with the file of the commit. It prints the
    digest of these files at the start and at the end. The operator compares this digest with the
    digest of the commit that a person reviewed (`--trusted-digest`). A reader of a release runs
    `--trusted-digest` with the commit of the release first, before any other script of the
    source, and compares it with the digest of the release notes. When the commit is checked out,
    this command also compares each trusted file of the checkout with the file of the commit. Git
    runs with no replace objects and no grafts in each step of the release and of the check of the
    reader. Thus a replace ref cannot put other bytes in the place of a file of the commit.
  * The release script ({file}`scripts/release-build.sh`) runs the steps that the check does not
    read in a sandbox first ({file}`scripts/phase-a.sb`). These steps work in a copy of the commit.
    For a bundle of a checkout, they work in a copy of its tracked files and build folders.
    The sandbox prevents writes outside the folder of the step. It also prevents reads of the home
    folder, the shared temporary folder, other volumes and the temporary folder of the account,
    outside the folder of the step and the toolchains. It prevents most system services and signals
    to the release. A process of a step can continue after the step, and the sandbox continues to
    limit it. A trusted script removes the folder of the step and follows no link.
  * Then the release script runs the sealed build. A trusted script
    ({file}`scripts/release-data.py`) copies the output of the sandbox. It accepts only files and
    folders with plain names. Then trusted scripts make the bundle. They use each system tool by its
    full path.
  * The process of the verdict makes all checks first. Only when no check failed, it writes the
    chapter as data: each theorem, its statement as Lean printed it in that process, its docstring
    and its axioms. To print the statements, it loads only the `Init` modules of the toolchain. A
    trusted script ({file}`scripts/proved-pages.py`) removes the Proved Properties chapter that the
    sandboxed manual build made. It then writes each page of the chapter from that data. Each
    statement is in its own box under a caption that only the script writes. The docstrings are in
    a different box, marked as text of the authors that the check did not examine. The pages have
    no script and load nothing. The release script compares each page with the pages that the data
    gives, in the bundle and in the disk image, and prints the result. The command Help ▸ Proved
    Properties opens the first page directly, as an ordinary page of the manual, and the server of
    the manual runs no script in the chapter. The app makes no claim of its own about these pages.
  * The process of the verdict also writes the version that the sealed build compiled. The release
    uses this version, and it must be the same as the version that the release read first.
  * As its last step, the release script compares each program of the bundle and of the disk image
    with its digest in the seal manifest. It also compares the signature of each program with a
    fixed policy.
  * `--log FILE` as the first argument copies all the output of the run into `FILE`. The exit
    status stays the status of the run. `FILE` must not exist: the script refuses a file, a
    symbolic link, a FIFO and a folder, and it does not open them. `--final-check` does the final
    verification again on a bundle or a disk image of a release. It needs the checkout of the
    release with the commit checked out, each trusted file and {file}`manual/proved-chapter.json`
    as the commit has them, the sealed directory of the release, its seal digest and the phase-A
    manifest that the release keeps with its logs. The self-test runs the final check on a
    stand-in bundle with a check of the reader that fails, and the final check must fail.
  * The gate and the release run the same proofs stage on the sealed directory. The proofs stage
    compares the generated chapter with the committed one. It runs the self-test and con-leche.
    Only the release gives the guarantee of the check. The gate runs its proofs stage near tests
    that have no sandbox, so a PASS of the gate is a check for the developer.
  * The scripts of the trusted phases and {file}`scripts/fetch-packages.sh` go through a lint (the
    `tools` command of
    {file}`scripts/release-data.py`). Only {file}`scripts/fetch-packages.sh` can fetch with git.
    Each program has its full path on the list of the trusted
    base. In the forms that the lint reads, no script runs a string as code: no `trap` with a
    string, no shell or Python with `-c`, no `awk` program that starts a command, and no `source` of
    a computed path. Python always runs
    with `-I -S`, so a file beside a trusted script cannot replace a module of the standard
    library. The lint reads each command word after quote removal, also in each arm of a `case`.
    It refuses the builtins that run code, such as `eval`, `let`, `enable` and `mapfile`. An
    assignment before a command can set only a name of a closed set. A variable in arithmetic
    can get its value only from digits. Git gets only the settings, subcommands and options that
    the scripts use. The variables that a path to a trusted script starts from get only fixed
    values. Each form that the self-test plants must be refused. The lint refuses the forms that it
    knows. It is a pattern check over the forms of the scripts, not a parser of bash or Python. A
    form that it does not know can pass it, for example a variable that `read` sets and a form
    that the lint does not read exports, a function that is defined after its call, or a Python
    call through `importlib` or `ctypes`. The self-test lists such forms and requires that each
    pass. The digest of the trusted base and the review fix what a release runs. The lint helps
    the review.
  * The package builds with warnings as errors, with the pinned toolchain by full path. The stage
    fails when the toolchain is missing. The proxies of elan are never called.
  * Each constant that the package declares is exported with the `leanexport` of the toolchain, and
    judged by con-leche (`ideil-engine --check-export`, the rule of the editor). Thus a declaration
    that the kernel of Lean never checked fails the stage.
  * Each declaration rests only on `propext`, `Classical.choice` and `Quot.sound`.
  * The sources, examples included, are scanned for what the rule bans: `sorry`, `native_decide`,
    `bv_decide`, `warn.sorry`, `debug.` options, `addDecl` and metaprogram commands.
  * No theorem can be about a definition that the compiler replaces.
  * Each theorem has a docstring.
  * The chapter {ref "proved-properties"}[Proved Properties] and the links of the API pages to it
    are current. The chapter chooses its theorems by kind and origin, not by name.

  The check is a Lean program ({file}`proofs/ProofsCheck.lean`), with a self-test on planted faults
  ({file}`tests/fixtures/proofs/`).

: `abbrev-sync`, `casefold-sync`, `codicon-sync`, `theme-sync`, `art-sync`

  The generated abbreviation table, the case-folding table, the codicon names and the VS Code theme
  tables are generated again from their sources. They must match the committed tables. The
  case-folding table ({file}`Ideil/Core/CaseFold.lean`) comes from the Unicode data of Python, which
  must be Unicode 15.0.0: the generator refuses an interpreter with other data. The gate runs the
  same checks in its `syncs` step.

  The pictures are Lean values drawn by `ideil-art` ({file}`IdeilArt/Main.lean`, with PILean).
  `ideil-art check` renders the app icon set, the mark of the Welcome page, both disk-image
  backgrounds and the drawn file icons. It then checks these properties:

  * The SHA-256 of each picture is equal to the value in {file}`tests/art/hashes.txt`, which
    `ideil-art check --record` writes.
  * The mark does not change pixels on or outside the rim of the tile at any size.
  * The front, top and side of each bar have the specified colors at sample points in the
    256-pixel and 1024-pixel icons.
  * The 16-pixel and 32-pixel icons have the specified depth in rows and columns of whole
    pixels. No pixel inside the tile mixes colors from two surfaces.
  * Black and white label text both reach 4.5 to 1 on the label plates of the disk image.
  * The plates are at the label rows.
  * Each letter that the art needs has a drawn glyph.

  `ideil-art check --selftest` plants a changed pixel, a changed recorded hash, a missing picture
  and a text without glyphs. It puts marks on and outside the rim, exchanges the two color
  fractions, removes a top row and mixes two colors in one pixel. Each test must find its
  error.

: `dmg-layout`, `dmg-build`

  {file}`tests/build/dmg_layout_test.py` checks the window layout of the disk image. It reads what
  {file}`scripts/dmg-layout.py` writes, back with the independent reader
  {file}`scripts/dmg-layout-read.py`. It checks each field, the record order of Finder, planted
  faults and hostile input. It also checks the background alias on a scratch HFS+ image.

  {file}`tests/build/dmg_build_test.py` builds the designed image through
  {file}`scripts/dmg-build.sh` around a small stand-in app. It checks the shipped image alone. It
  checks the items, the hidden picture equal to a new render, and the volume icon and its
  custom-icon bit. It also checks the layout read back and the `.sha256` file. In this repository
  `bundle-app.sh --dmg` is refused, and the test checks the refusal in both builds: its reason, exit
  status 2, and nothing built.

  The test expects these faults to be reported: a moved icon, a missing picture and a missing volume
  icon. It also expects a cleared custom-icon bit, an extra file and the read-write form to be
  reported. A step that fails while the image is attached must leave nothing attached.

  The test watches `/Volumes` and `hdiutil info` while the image is built (`MountWatch`), and
  nothing can be mounted there. The test takes case names to run a part. Each image is attached
  under `/tmp` with `-nobrowse -noautoopen`, and Finder is never used.

: `home-leak`, `crashdump`

  A test executable that runs with a throwaway home directory must leave it empty. Each shard of the
  stub suite runs in this way (below). A QA run must leave no new crash dumps
  ({file}`scripts/crashdump-check.sh`, which only reads the crash folders).

  Test scripts first detach from an inherited crash reporter. Thus a child that aborts writes a
  small report, not a full memory dump. A test whose own child crashes on purpose starts it under a
  handler that the test installs itself, which answers the crash as handled. This is `QuietCrashes`
  in {file}`scripts/crashpad_off.py`, and `App(quiet_crash=True)` in the terminal harness. Thus the
  system writes no report and shows no dialog for it. The children that IDEiL starts itself still
  get to the reporter of the system, because IDEiL resets their crash ports under any inherited
  handler.

: `toolchain-suites`, `elan-default`

  No suite depends on the toolchain that `elan default` names. {file}`scripts/env.sh` puts the `bin`
  of the toolchain that the {file}`lean-toolchain` of the checkout names first on `PATH`. It finds
  that toolchain in the folder of elan by name, and does not ask elan.
  {file}`scripts/home-isolate.sh` sources {file}`scripts/env.sh`, so each suite does.
  {file}`scripts/home_isolate.py` is its Python twin.

  The scratch home of a run records the process that made it, and the run removes the home when it
  exits. `python3 -I scripts/home_isolate.py sweep` removes only the homes whose process is gone. It
  never removes a home of a run that continues. You can source {file}`scripts/home-isolate.sh` from
  bash or zsh. {file}`scripts/gate.sh` does not use the log folder of a gate that continues, and it
  moves an old log folder aside.

  A fixture names its own toolchain in its {file}`lean-toolchain`. Its tests run that toolchain by
  full path. If it is not installed, they skip and name it.

  {file}`scripts/toolchain-suites-check.py` fails in these cases:

  * a bare `lean`, `lake` or `elan` that can get to the choice of elan
  * a Lake project among the fixtures without a {file}`lean-toolchain`
  * the proxies of elan before the pinned toolchain.

  It also probes the setup under a fake elan whose default is another toolchain. Its rule H makes
  {file}`proofs/` and {file}`manual/` name the toolchain of the root, and checks their pins of
  shared packages.

  {file}`scripts/elan-default-check.sh` is a row of {file}`scripts/accept.sh`. It runs
  `qa.sh --quick` and the engine suite under a scratch `ELAN_HOME` whose default is the 4.36.0-rc2
  toolchain. The installed toolchains are linked in read-only folders.

: `merge-markers`

  {file}`scripts/merge-marker-check.py` fails when a tracked text file holds the opening or closing
  marker line of an unresolved merge. Its self-test plants a conflict in a scratch repository.

: `release-check`

  {file}`scripts/release-check.sh` reads the tracked files as they are when published
  ({file}`scripts/release-tree.sh` exports that tree). It fails in these cases:

  * a machine path
  * a work identifier or a workflow word, also in the prose of the manual and in docstrings
  * a path that a text names and that the tree does not hold
  * a file over 1 MiB
  * a missing {file}`README.md`, {file}`LICENSE` or {file}`SECURITY.md`
  * with `--tracked`, a tracked path that {file}`.gitignore` ignores.

  Accepted hits are rows of {file}`scripts/release-allow.txt`. Its self-test plants one fault for
  each rule.

: `reach`, `product-names`, `gui-flows`

  These are checks of the shape of the code.

  The reach gate ({file}`LeanTests/Reach.lean`, `lake exe ideil-reach`) reads the environment and
  the C objects that the build made. It reads the root module of each program and the modules that
  the root imports. It does not read a module that no program imports, because an old `.olean` file
  of such a module can import a module that has no source now. It knows these kinds of effect:

  * a process start
  * a load of native code
  * an import of compiled modules
  * an elaboration
  * an evaluation
  * a file open
  * a folder listing
  * the making of a permit
  * the writing of what an engine says about a document, or the making of the board from which the
    marks of the tabs are derived.

  For each kind, the gate finds each declaration from which a primitive of that kind can be reached.
  It follows the references that the compiler follows, which include `@[implemented_by]`, `@[csimp]`
  and the unsafe twin of a `partial def`. Each such declaration must be a function that takes a
  permit ({api}`Ideil.Rt.Permit`). If not, it must be named with its kind and reason in
  {file}`LeanTests/Reach/Allow.lean`. The search goes up to the first function that takes a permit,
  or that is listed as sealed. The gate does not examine what is behind those functions.

  A kind is *sealed* or *open*:

  * Sealed: nothing is followed past it. Examples are IDEiL's own program on its own files, and
    an action of the user. Other examples are a bounded reader such as
    {name}`Ideil.Rt.IO.readUser`, and the one walk {name}`Ideil.Project.Tree.walkWith`.
  * Open: a primitive, or a step toward a gate. Whatever refers to it is checked in turn.

  A listing named as one level cannot be recursive. Each `@[extern]` must bind a symbol that IDEiL's
  own C defines.

  For C and Objective-C, the gate compares the symbols that each object imports with the record
  {file}`scripts/c-symbols.txt`. The record also holds the names of the `IDEIL_` variables that
  each object holds as text. An import that starts, looks up, opens or lists needs a reason. The
  string constants of the objects are scanned for a short list of names. The code of an object must
  be only in its text section, and that section can hold no system-call instruction. An object
  outside the drawing backend can import no Metal symbol
  ({ref "arch-gui-render-native"}[The Drawing Interface]), and no object can import a symbol of
  raylib, GLFW or OpenGL.

  The same gate checks the theorems of {file}`proofs/` against the shipped programs
  ({file}`LeanTests/Reach/Theorems.lean`). It imports the root of each program, and calculates what
  its code can run from `main` and the module initializers. Each theorem must mention a definition
  that one of them runs. The other IDEiL definitions that it mentions must be there only to state
  the property. If not, the theorem must be named with the reason in
  {file}`LeanTests/Reach/Allow.lean`.

  The README of the repository gives the number of theorems of each kind. `counts --check`
  calculates these numbers from {file}`manual/proved-subjects.tsv` and the list of theorems about
  a definition that no shipped program runs, and compares them with the README. A theorem whose row
  names no IDEiL definition is about the operations of Lean itself. A theorem on that list is about
  a definition that no shipped program runs. All the other theorems are about what runs. The gate
  step runs `counts --check` after `check`, and `check` makes sure that the shipped programs give
  the same numbers. `counts --update` writes the numbers into the README.

  `selftest` compiles plants (Lean, C, Objective-C), and each must be reported. `plants` removes a
  trust check from each start site in turn, and the compiler must refuse the module.
  {file}`LeanTests/Reach/Rules.lean` and {file}`LeanTests/Reach/CObjects.lean` state what the gate
  does not establish ({ref "guide-hostile-projects"}[Opening Projects You Did Not Write]).

  {file}`scripts/product-check.sh` (`names`, `static`) compares each `IDEIL_` variable that the
  sources and programs of the product name with the environment page of this manual. No variable is
  undocumented, and none is a test hook. The names of the test hooks come from the literals of
  {file}`Ideil/Rt/TestBuild.lean` and from the names that the C test objects hold, as the record
  {file}`scripts/c-symbols.txt` gives them.

  {file}`scripts/gui-flow-check.py` keeps the scripted GUI flows honest from their text. It checks
  these rules:

  * No step aims at a window position. A step uses a named target, with an offset if necessary.
  * A flow that acts has at least one `expect`.
  * An `expect` pattern has no run of spaces, because the parser joins the words of a step with one
    space.
  * A `*_mouse.txt` flow is mouse-only.
  * A flow that puts the code of a page into the Scratchpad checks that Enter is refused. It runs
    the code with the Run button before it expects result rows.
  * `docs-shots.sh --list` takes no mouse-only flow.
  * No page served from {file}`tests/fixtures/web/` has an inline script in its body, which the
    content policy never runs. `served-policy.html` keeps one on purpose.
  * No flow, served page or runner source pins a line number of the source of IDEiL
    (`Ideil/…/X.lean:<line>`, or `expect cursor = <line>:…` in such a file). Such a number moves
    each time that the file changes. The runner calculates the line from the file that it copies.

  Both checks have allow-lists with a reason for each entry, and a self-test.

: `registry`, `gate-selftest`

  The lists to which many branches add are generated, or merged with the `union` driver of git
  ({file}`.gitattributes`). These lists are:

  * the units of the stub suite
  * the default GUI flows ({file}`tests/gui/smoke-flows.list`, {file}`tests/gui/app-flows.list`)
  * {file}`manual/coverage.tsv`
  * the recorded digests
  * the ledger of {file}`docs/PURITY.md`
  * the allow-lists
  * the tables of {file}`docs/FEATURES.md`.

  `scripts/gen-registry.py --check` fails in these cases:

  * a line or a key kept two times (which a union merge of two edits of one line leaves)
  * a listed flow without its arm in the runner
  * a list without its merge rule.

  Its self-test makes two scratch branches that each add to each list, and merges them. Test modules
  need no entry in the lakefile, because one library covers each module under {file}`LeanTests/`.

  {file}`scripts/gate.sh` is the one gate that a change runs before it is merged. It runs these
  parts:

  * the build, with warnings as errors. The build always includes the test programs that the
    steps of the gate run and do not build themselves (`ideil-gui-test` and `ideil-test`). With
    `--no-build`, the gate does not start when Lake must build one of these programs, or a program
    of `--targets`, again. Lake compares the hashes of the inputs of the program with the hashes
    that it recorded when it built the program. It does not read the program file.
  * the change's own tests, with the stub units that pin recorded values across themes
  * the full stub suite, in four shards that run at the same time, as the `gui-<k>` stages of
    `qa.sh` run it. The step fails when a shard fails or when the shards did not claim each unit.
  * each fast static and documentation check that `qa.sh --quick` runs: these checks and their
    self-tests, the syncs, `doc-check`, `feature-coverage` and the API pages
  * the proofs, each time
  * the guards of the digests and the manual build, when asked.

  Its summary names the `qa.sh --quick` stages that it did not run. The full suites run in the full
  gate, {file}`scripts/qa.sh`. The second stage checks the summary on stand-in steps. It also checks
  that the gate names each stage of `qa.sh` as run or as left out, and runs the stub suite's step on
  a stand-in test program: with a failed shard, and with a unit that no shard claimed, the step
  fails.

: `par-selftest`, `fuzz`, `trust-suites`, `auto-blueprint`, `provenance`, `th-provenance`

  * `par.py` ends the process group of each job with the job (below).
  * the fuzz targets (above)
  * the trust setup of each suite ({ref "arch-project-trust"}[Workspace Trust])
  * the extractor on its fixture
  * the build manifests without a bundle
  * the provenance of the theme designer on the presets.

: `accept.sh`

  The full acceptance on the product build and the test build. It includes the build, `qa.sh`, the
  engine suite, the bundle checks, and the GUI smoke and regression runs. It also includes the menu
  check, idle CPU, crash dumps and the home guard.

  A check that the run cannot make (a missing fixture, a tool that is not there) is a `SKIPPED` row
  with its reason. It is never a silent pass, and the last line counts it as not passed:
  `ACCEPT FAIL (N of M checks not passed: F failed (…), S skipped (…))`. A check that failed and
  then passed alone is a `RETRIED` row when it is in {file}`scripts/timing-bound.txt`, and a
  `FLAKY` row otherwise. A `FLAKY` row is not a pass. The last line is `ACCEPT PASS` only when each
  check passed.

  `bash scripts/accept.sh --selftest` checks those rows and the last line on made-up rows. It also
  checks the hand-over between the bundle checks, and runs no check (the `accept-selftest` stage of
  `qa.sh`). {file}`scripts/elan-default-check.sh` denies the network, except the loopback names
  (`NO_PROXY`).

The gates are shell or Python, not Lean, on purpose. Each gate must run before anything is built, or
around binaries from outside, and its header says so.

# How the Gate Runs the Suites
%%%
tag := "arch-testing-gate-run"
%%%

{file}`scripts/qa.sh` builds first, one target after the other. Then it gives its test stages to
{file}`scripts/par.py`, which runs them side by side. `par.py` follows these rules:

* It starts the long stages first.
* It runs at most a few *heavy* stages at a time. These start a build or many processes of their
  own: the pty suite, the manual, the doc check, the engine suite and the auto-blueprint fixtures.
* It starts fewer stages while the load average is above the number of cores. Thus a gate next to
  other gates does not keep its own stages from the CPU until their time limits.
* Each stage has a limit of at least one and a half times the longest run seen next to other gates.
* A failed test binary runs one more time alone, again through `par.py`
  ({file}`scripts/retry_rule.py`). If that run passes, and each check that failed the first time is
  in {file}`scripts/timing-bound.txt`, the stage is `RETRIED`. This is a pass, and the summary
  counts it. Each line of the list names a check that asserts only a time, CPU or memory bound,
  and gives the quantity that it bounds. If another check failed the first time, the stage is
  `FLAKY`. If the first run crashed, stopped on a signal or a time limit, or ended with a status
  other than 1, the stage is also `FLAKY`, whatever checks it named. This is a
  failure, and the log of the first run stays as `<stage>.first.log`. All runners use the same rule.
* It runs each job in its own process group, and ends the group when the job ends. Thus no child of
  a finished or timed-out stage continues to run. The stage `par-selftest`
  ({file}`tests/build/par_groups.sh`) checks this.

The engine suite runs in one process by default. With `qa.sh --low-memory`, only one heavy stage
runs at a time. The engine suite runs eight shards in order, then its timing units. Each process
releases the memory of its imports before the next starts. `par.py --engine` checks each shard
against the inventory from `ideil-engine-test --list-units` and checks its totals. Missing,
duplicate or inconclusive results fail the stage. `IDEIL_TEST_RESERVE_GIB` sets the minimum free
space in GiB on the checkout's volume during this stage (zero by default).

An import stays in the memory of its process until the process ends. Thus a unit of the engine suite
that imports `Lean` or `CadView` many times has parts ({file}`LeanTests/Support/Parts.lean`).
Each part runs in a process of its own, with not more than three of these imports. The checks of a
part count as checks of the unit. A part whose process ends too early is a failed check.

The alarm of a terminal scenario is the larger of 90 s and three times its longest `timeout` step.

The units of the stub suite are the lines of `LeanTests.StubUnits.all`, written `units% do`
({ref "arch-testing-layers"}[The Test Layers], {file}`LeanTests/Support/Units.lean`). Each line that
calls a test module with the check callback is a *unit*, numbered in order. A new module adds one
line there, anywhere in the list. {file}`scripts/gen-registry.py` writes the imports of the file
from the lines.

The file is merged with the `union` driver of git. Thus two branches that each add a unit merge
without a conflict. The stage `registry` fails on a unit listed two times, or on imports that do not
agree with the lines.

The gate runs the suite as four shards that share the units as they go. Each unit runs in the shard
that claims it first (a folder entry for each unit). The costliest units go first, by the unit times
of the previous run. Thus the shards end at about the same time, whatever a module costs. Together,
the shards run each unit one time, and the gate checks that the claims cover each unit.

Some units elaborate the text of a user's file, as the CAD worker does, and look at what the view
makes of it. The test program imports the modules of such a file one time, and the units of the
process share them ({file}`LeanTests/Support/Header.lean`). No test module runs checks while it is
built. The stage `registry` refuses a `run_cmd` there, and such a unit without its line.

Each shard runs under a throwaway home directory that must stay empty. Thus the home-leak guard
covers each check while the suite runs one time.

The unit suite is written in units in the same way. The stage `unit` runs its untimed units
(`IDEIL_TEST_SHARD=1/1`). The stage `unit-timing` runs its timing units one after the other, under
the timing lock, late in the run. A timing unit can be picked by name (`IDEIL_TEST_UNITS`), or run
in a run of each unit. In both cases, the rule of the timing stage below judges it, wherever it
runs. The rule is the lock, one retry, and *not comparable* above `IDEIL_TIMING_MAX_LOAD`.

A unit that throws is one failed check (`FAIL: unit <name> ended with an error`, `guardUnit` in
{file}`LeanTests/Support/Units.lean`), and the units after it run. A name in `IDEIL_TEST_UNITS` that
matches no unit is a failed check. The stub main installs a hook table that reads no hook. Thus the
frame loop keeps frames for the probes and the `@text:` targets, as the test build does.

Single test modules have their own selectors for the runs of one change. Examples are
`IDEIL_LONG_LINES_ZOOM_ONLY=1`, `IDEIL_WORKSPACE_TOOLCHAIN_ONLY=1`, `IDEIL_MATH_COST_ONLY=1` and
`IDEIL_THEME_SLOTS_ONLY=1`. The long-line bench runs with `IDEIL_LONG_LINE_BENCH=1`
(`IDEIL_LONG_LINE_PROFILE=<kind>`, `IDEIL_LONG_LINE_N`).

Selectors are only for the runs of one change. The stub check `TestEntryPoints` names each `run`
or timing entry point under {file}`LeanTests/` that no unit line of a main reaches. Thus a module
that only a selector runs fails the gate.

A unit whose function has a last name component that contains `timing` bounds a measured time. These
units run in their own stage, `gui-timing`, one after the other. Each runs under the machine-wide
timing lock (`/tmp/ideil-timing.lock`). The stage starts after the other stages started, when only a
few of them still run.

Such a check can fail while the load average stays above the number of cores. Then the processes
wait for a core, and a measured time measures the wait. In this case, the unit runs one more time.
If it fails again above that load, it is reported *not comparable*, not failed. The stage passes and
names it. At or below that load, a failure fails the gate.

A timing unit gets a measured time only as a `Span` ({file}`LeanTests/Support/Timing.lean`). A
span is the carrier of an opaque constant of that module: it has no constructor, no field and no
recursor, so no instance that a test writes or derives can see its value. A test can add, scale and
sum spans, take their median, and show them as text. In safe code that names no private constant
of the support module, a comparison of a span does not compile. Only `boundCheck` compares a span
with its limit. A failed bound has the name
`time bound exceeded: <name>`. A state of the same run (a count, a cursor, a text) is an ordinary
check, without that prefix. `measureTwice` measures one
time more when a bound fails. A state passes only when it passed in the two tries. The retry rule
lets a failed timing stage pass on its retry only when each failed check of the stage is a bound.

The type system refuses a comparison of a span and a derived instance of one:
{file}`LeanTests/OpaqueTimes.lean` holds such forms, and the build must refuse each one. The type
system does not see code that names a private constant of the support module, or code that the
compiler takes from a different source (`unsafe`, `implemented_by`, `extern`, `csimp`). The clock
rule on the built environment sees them, and it is the check that decides
(`lake exe ideil-reach clocks`, {file}`LeanTests/Reach/Clocks.lean`, in the reach stage of the
gate). It reads each constant that a test module declares, as the compiler sees it. Thus a macro, an
`elab`, code that a command elaborates from a string, and a name for a clock are the same
reference as the plain name. The rule refuses these constants:

* a constant that refers to a private constant of the support module;
* an unsafe constant, a constant with `implemented_by`, `extern` or `csimp` data, and a constant
  that refers to `unsafeCast`, `ptrAddrUnsafe`, `lcProof`, the unsafe runs of `IO` or the
  evaluators of Lean, outside the modules of {file}`scripts/native-allow.txt` (these modules name no
  measured time, and their native code does not take a type as a parameter);
* an instance of a class for `Span`, `Stamp`, `SpanText` or `Note`;
* a constant that refers to a clock source, or to a timer source (a sleep, a timer, or a function
  that tells if a task ended, such as `IO.hasFinished` and `IO.waitAny`), when
  {file}`scripts/clock-allow.txt` does not name its declaration with the reason.

The clock sources come from the environment, not from a list of names. A clock source is each
constant of the toolchain or of IDEiL from which a clock is reachable through values, whatever its
name and whatever its type. The clocks are a short list: the functions that the toolchain and IDEiL
bind to clocks in C, and the fields that hold a file time. A call graph of the native code found
these functions. The timer sources are the same for the sleeps, the timers and the functions that
tell if a task ended. Two functions are not sources, and each has its reason in the rule
(`exclusions`). Thus a wait of IDEiL that gives back a `Bool` or an `Option` is a source too. A row
of {file}`scripts/clock-allow.txt` is for a whole declaration. It records each source that the
declaration refers to, and the number of the references (`ideil-reach clocks --record` writes the
record). The rule fails when the record and the declaration are different. Thus a new reference to
a clock or a sleep in a declaration that has a row gets a review. The record counts references, not
how many times they run. The self-test
(`ideil-reach clocks-selftest`) compiles planted modules in a scratch folder, and each plant must
fail the check. The static rule in {file}`scripts/retry_rule.py` reads the source text. It is a fast
first line, and it also refuses a clock read in each function that a timing unit reaches.

The rule does not see these things:

* a check callback of the test that a bound calls;
* a count that the test keeps itself, also a counter that a task increments while the work runs;
* a wait of the support module that a test uses as a timer;
* what a declaration takes from a source that its row records, for example a time limit that it
  sets on a wait of the product (the reading of the reason must check this);
* the output or the log that a test reads back;
* a time that a different process gives, and the time of a process that a test measures from
  outside;
* a polymorphic function outside {file}`LeanTests/` that unsafe code implements;
* a clock reading that native code keeps in memory and that a different function gives back, when
  the rule does not list that function, and a wait that native code makes through Objective-C
  messages.

A wait for a state uses `waitUntil`, which reads the clock in the support module and returns
nothing, or `waitCheck`, which makes a wait that ends at its limit a failed ordinary check. A check
that something did not occur comes after an event that shows the decision, not after a pause.

Each Lean test main keeps its scratch files in one folder in `$TMPDIR` and removes it when it ends,
also after a failed check or an error (`withScratch` in {file}`LeanTests/Support/Check.lean`). The
gate runs each shard of the stub suite with a `TMPDIR` of its own and fails when a shard leaves a
temporary folder or a file of one process (`ideil-stderr-<pid>.log` and the like) there. The
terminal harness ({file}`tests/pty/harness_py.py`, `private_tmpdir`) gives each process that a test
starts a `TMPDIR` of its own, whatever its settings folder: the folder of the test file when the
runner ({file}`tests/pty/run_par.py`) runs it, which the runner removes when the run ends, else
the `tmp/` folder of the scratch home. {file}`scripts/gui-drive.sh` gives each GUI run the `tmp/`
folder of its scratch home. Thus a killed instance leaves no file in the shared temporary folder.
The one exception is a test that unsets `TMPDIR` on purpose (the stderr logs without a `TMPDIR`
in {file}`tests/pty/test_crash.py`); that test removes what it makes there. The gate gives each of
its `--test` commands a private `TMPDIR` and checks only those folders and the folders it recorded
for the GUI runs. It does not read the shared folder, because another checkout's run can write
there at the same time.

The load guard reads the 1-minute load average before and after each attempt of a timing unit, and
uses the larger value (`sampledAround`). A latency bound checked outside the timing stages goes
through `loadBoundTime` ({file}`LeanTests/Support/Timing.lean`). This function reports a failure
above that load in the same way. The functional half of such a property is a separate check, with a
wait that does not measure the machine.

The scheduling checks of the engine suite (`ideil-engine-test --spawn-class`, the pool bridge)
measure the class at which a child runs. They fail, with the reason, at a raised nice level. A shell
detached with `&` puts its jobs at that level, so a gate is started as an ordinary command. The idle
CPU row of the parity runner is refused at a raised nice level in the same way.

The smoke flow `child_fds` and {file}`tests/pty/test_child_fds.py` check that a child gets only its
three descriptors, and that a build ends with the editor.

# Modules
%%%
tag := "arch-testing-modules"
%%%

The test code is outside the {api}`Ideil` library. It is in these folders:

* {file}`LeanTests/`: the mains and modules of the test executables
* `LeanTests/Support`: the shared helpers. These are the check callback and counter, event builders,
  mouse helpers, GUI fixtures, temporary directories, and `ctorNames%`.
* `LeanTests/Fuzz`: the fuzz harness and its targets
* {file}`tests/`: fixtures, scenarios, the pty suite, the engine and kernel suites, the GUI scripts
  and goldens, and the terminal harness
* {file}`scripts/`: the gates and the suite runners.

`ctorNames%` ({file}`LeanTests/Support/Ctors.lean`) reads the constructors of an inductive type from
the type, for the tables that must cover each constructor.

The production modules written for the tests are {api}`IdeilGui.Script` and {api}`IdeilGui.Probe` in
the GUI shell, and {api}`IdeilGui.Stub`, the stub backend.
