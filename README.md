# IDEiL-CAD

IDEiL-CAD is an editor for [Lean 4](https://lean-lang.org) with a workspace for solid modelling. You
write a part as Lean text, and the CAD view beside the file shows the solid. Each number about the
solid comes with a word that says how far you can rely on it.

It is a fork of [IDEiL](https://github.com/eric-vergo/IDEIL), a Lean editor written in Lean, and has
everything that IDEiL has: goals and messages beside the source, go to definition, completion, a
build panel, git marks, a terminal, a formula preview and a reader for blueprint sites. The solids
are computed by [leancad](https://github.com/netrondev/leancad), a CAD kernel in pure Lean 4 by Rouan
van der Ende, in a [fork with changes](https://github.com/eric-vergo/leancad). The code and the
manual use the name IDEiL for the editor itself.

The manual is online: <https://eric-vergo.github.io/IDEiL-CAD/>.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="manual/static/shots/cad-first-dark.png">
  <img alt="A Lean file with a block, a hole and a chamfer, and the solid in the CAD view beside it"
  src="manual/static/shots/cad-first-light.png">
</picture>

**This is prototype software.** It is useful to try, and it has gaps; the main ones are under
[Known limits](#known-limits). No binary is published: you build the app yourself. It runs on macOS 26
or later on Apple silicon, is built with one Lean version (4.36.0), and its file formats and
interfaces may change.

## What works today

- **`#cad`** on a solid gives its volume, area and the count of its faces, edges and vertices. The app
  carries leancad, so a file outside any project can use it after `import CadView`.
- **The CAD view** draws the solid with Metal beside the file and follows your edits. The terminal
  editor (`ideil`) shows the numbers and has no CAD view.
- **From a face to the text and back:** click a face or an edge and the text that made it is marked;
  put the cursor in a piece of the text and its faces light up.
- **Sketches:** points, lines, segments, circles and arcs with constraints, as Lean text
  (`import SketchView`, `#sketch`). In sketch mode you draw, constrain and drag; every change is an
  edit of the file, with undo.
- **Lofts:** a skin through two or more outlines, smooth or straight. You change its kind in the text,
  from a list or on a ring over the picture.
- **Rings:** round menus of up to eight commands, opened with the right button or with Ctrl+Shift and
  a button. You choose the commands in the settings file.
- **STEP files:** leancad writes them, reads each one back, compares it with the solid and says in the
  file what it could check. The export is a line of Lean, not yet a command of the app.
- **Sets of Mathlib:** with the package `space/`, `#cad` shows a set such as a closed ball, and says
  "Proved" when Lean accepted a proof that the set is the solid shown.

## What the words beside a number mean

| Word | What it says |
|---|---|
| **guaranteed** | An interval such as `12.5664 ± 0.0005`. Lean checked a proof about the calculation: whenever it gives an interval, the volume of the recipe lies in it. Only volumes can have this word. You still trust Lean, its compiler and the machine |
| **exact, not proved** | A closed formula from leancad's exact arithmetic. A second program measured the same. No proof covers the measurement |
| **computed bounds** | An interval without the first word: "not proved" for sums of several bodies or when no proof covers this kind of loft, "not confirmed" when nothing confirmed that the interval belongs to your term, "being confirmed" while Lean still checks |
| **approximate** | Without an interval, the decimal has no stated error bound. Read any interval with its own label. |
| **Proved** | Only for a statement that Lean accepted as a theorem: that a set of Mathlib is the solid shown. Never for a number |

The picture is always approximate. No word says that the solid is the part you need, and a file can run
code of its own that writes the same words: open only folders whose authors you trust. The manual's
section *The Words Beside a Number* has the full table.

## Try it

Build the app (below) and open a folder that you trust. Then save this as `Plate.lean`:

```lean
import CadView

open LeanKernel Solid

/-- A block of 40 by 30 by 10 with a hole of radius 6. -/
def plate : Solid :=
  block (vec 0 0 0) (vec 40 30 10) \ cylinder (vec 20 15 (-1)) (vec 20 15 11) 6

#cad plate
```

Run *CAD: Open CAD View to the Side* from the palette (Cmd-Shift-P) and press *Iso*. With the cursor on
the `#cad` line, the infoview shows the numbers. [`samples/`](samples/) has more parts, sketches and
lofts. The manual (*Help ▸ Documentation*) goes on from here in the chapter *Computer-Aided Design*.

## What you need

- A Mac with Apple silicon and macOS 26 or later, with the Xcode command line tools or Xcode
  (`clang`, `git`, `codesign` and the other tools bundling uses) and Python 3 (`python3`). Either
  one may be the selected developer directory (`xcode-select -p`); the build works the same.
- [elan](https://github.com/leanprover/elan) with Lean 4.36.0 (`scripts/bootstrap.sh` installs
  both).
- For the app, a macOS 26 SDK among the installed SDKs, from the command line tools
  (`xcode-select --install`) or from Xcode in the Applications folder: it has the AppKit, Metal
  and WebKit frameworks the app links, and the app links no library outside the SDK. The build
  picks the newest installed SDK that the Lean toolchain's linker can read (the macOS 26 SDKs,
  not the macOS 27 ones), the same one whichever developer directory is selected and however
  the build is started (it does not read `SDKROOT`), and says what it found when there is
  none. `IDEIL_MACOS_SDK=<SDK folder>` names an SDK in another place for an ordinary build
  (`docs/design/mac-bundle.md`, "The SDK"). The shaders
  are compiled when the app starts, so no Metal compiler is needed.
- For `scripts/qa.sh`: GNU `timeout` (`brew install coreutils`), and the Python modules `pexpect`
  and `pyte` for the terminal suite (`python3 -m pip install pexpect pyte`; `qa.sh --no-pty`
  leaves that suite out). `qa.sh` names every missing tool before it runs anything. The first
  `python3` on `PATH` must have Unicode 15.0.0 data (Python 3.12): the case-folding table is
  pinned to it, and `scripts/gen-casefold.py` refuses an interpreter with other data.
- Optional: Node 22, only for the browser harness (`tests/harness`) and the comparison with VS Code
  (`tests/parity/vscode`).

## Build

```sh
git clone https://github.com/eric-vergo/IDEiL-CAD.git
cd IDEiL-CAD
bash scripts/bootstrap.sh      # elan and Lean 4.36.0; the test suites' Python packages
lake build                     # the terminal editor and the engine worker
lake build ideil-gui           # the app's program
.lake/build/bin/ideil-gui path/to/a/lean/project
.lake/build/bin/ideil path/to/a/lean/project
```

Read `scripts/bootstrap.sh` before you run it: it downloads. When it installs elan, open a new
terminal after it, so that `lake` is found. It leaves elan's default toolchain as it is. IDEiL brings no Lean of its own: it uses the toolchains elan keeps in `~/.elan`. The first
`lake build` clones LeAnTeX, PILean and leancad (below) at the revisions `lake-manifest.json` pins;
later builds use no network, except where a command below says so.

The programs above are the test builds, which the suites drive through test hooks (environment
variables). The product build honours none of them:

```sh
lake build ideil-product ideil-gui-product ideil-engine
bash scripts/fetch-packages.sh      # once, after the first build: the full history of the packages (network)
bash scripts/bundle-app.sh --no-docs --no-generator   # dist/IDEiL-CAD.app and dist/ideil (it runs the app's worker)
```

The bundle is built from the packages' git objects, and Lake's own clones hold only a part of them:
without `fetch-packages.sh` the bundle stops at its check of the packages.

With the manual and the blueprint site generator inside the app:

```sh
bash scripts/docs-build.sh                # the manual (manual/, a Verso document); clones its packages
bash scripts/generator-build.sh --fetch   # the site generator (generator/); clones what is missing
bash scripts/bundle-app.sh --no-books
```

`scripts/bundle-app.sh` refuses `--dmg` and `--install` here: they would act under IDEiL's own name. To install the app, copy `dist/IDEiL-CAD.app` to
`/Applications`. It runs beside an installed IDEiL and keeps its settings in `~/.config/ideil-cad`.

The manual and the generator are Lake packages of their own, with their own pinned dependencies.
Without `--no-books` the app also holds the Lean Language Reference to read offline
(`scripts/books-build.sh`, whose header says how to build it). [`docs/MAC-APP.md`](docs/MAC-APP.md)
describes the bundle and its signature.

## Tests

```sh
bash scripts/qa.sh --quick
```

runs the build with warnings as errors, the unit suites, the suite that drives the GUI's code
without a window, the terminal suite (the real `ideil` in a pseudo-terminal), the engine's unit
program, the fuzz targets, the proofs with their axiom check, the static checks and the manual's
build. The suites run under a scratch home folder and do not read or write your settings.

- `bash tests/engine/run.sh` runs the engine suite: the engine program in its three modes against
  fixtures, and against the language servers of other Lean versions where those are installed.
- `bash scripts/proofs-check.sh` builds `proofs/`, has con-leche check its export and checks its
  axioms.
- `bash scripts/space.sh gate` and `bash scripts/sketch-proofs.sh gate` check the two packages of
  proofs about solids and sketches. They need a built Mathlib on the machine.
- [`docs/QA-GUI.md`](docs/QA-GUI.md) describes the suites that drive the built app as hidden
  windows.
- [`docs/FEATURES.md`](docs/FEATURES.md) lists every feature with the tests that cover it, by test
  layer.

## What is proved, and what is not

About solids: leancad's package of proofs shows that the interval behind "guaranteed" holds the volume,
and gives each recipe a set of points of Mathlib's `EuclideanSpace ℝ (Fin 3)`. The package
[`space/`](space/) builds on it; the manual's chapter *Workspace is R^3* lists each theorem with its
statement, and the open goals, and *Parts and Their Theorems* shows parts with theorems about their
shape, their fit and motion, and their volume. That the *exact* volume and area are right for every
recipe is an open goal. The boundary, the triangles of the picture and most of the edits have tests and
no theorem.

About the editor: `proofs/` is a Lake package of theorems about IDEiL's own code, listed in the
manual's chapter *Proved Properties*.

<!-- Theorem counts: written by `lake exe ideil-reach counts --update`; the gate checks them -->
- There are 320 theorems: the public theorems of `proofs/` that the manual's chapter lists,
  one row each in `manual/proved-subjects.tsv`, which `bash scripts/proofs-check.sh --update`
  writes (the lemmas the proofs share and private lemmas are checked the same way and are not
  counted). "Proved" here means only this: `bash scripts/proofs-check.sh`, described below,
  passes on the commit in question; the gate runs that check every time. The theorems fall into
  three groups, by the definitions their statements mention:
  - 270 are about functions a shipped program runs (the text buffer's edits, undo, the
    wheel's bookkeeping, the parsing of a `lean-toolchain` file, the buttons the Library offers,
    and more): the statement mentions a definition that the code of the terminal program, the app
    or the engine refers to, and every other IDEiL definition it mentions is one written only to
    state the property (named, with its reason, in `specificationDefs` of
    `LeanTests/Reach/Allow.lean`). The gate checks this against the compiled Lean environments of
    those programs' root modules (`lake exe ideil-reach check`). It is a fact about references in
    that compiled code, not about which branches run.
  - 41 are about an IDEiL definition that no shipped program refers to: for example a fold
    written in `proofs/`, a stated invariant of the GUI's drawing (`balanced`, `Valid`) that no
    program computes, or a Lean decoder of the GUI's frame bytes that only the tests run.
    `theoremsNotRun` in the same file names each of them with the reason it is kept.
  - 9 mention no IDEiL definition: they are lemmas about Lean's own operations on strings,
    lists, arrays and characters that IDEiL's code uses.
<!-- End of the theorem counts. -->
- `scripts/proofs-check.sh` fails unless every declaration rests only on Lean's three standard
  axioms (`propext`, `Classical.choice`, `Quot.sound`): no `sorry`, no axiom of the package's own,
  no `native_decide`. The export is checked by con-leche first.
- **The program as a whole is not verified.** Most of IDEiL (the drawing, the engine's use of Lean,
  the C and Objective-C layer, everything that talks to the system) has tests and no theorem.
  [`docs/SECURITY.md`](docs/SECURITY.md) says row by row which behaviour has a test and which also
  has a theorem. For example, the theorems about the saved file's text and its re-check are about
  pure functions: a tab's record of the bytes of its file (`SavedTab`, whose `byteDirty` is the tab's
  flag of unsaved changes), and the bridge's `recheckStep` as a rule over four Booleans. That the
  record has the bytes that were read or written, and that the engine elaborates the saved text afresh for the re-check, are held
  by tests (`docs/proved/MARKS.md`, "What is proved of the ticks").

IDEiL also shows marks about *your* Lean files. The manual's page *What IDEiL's Marks Mean and Do
Not Mean* defines them:

- A Lean check establishes a Lean statement. Whether that statement says what a paper or a
  blueprint says is a judgement a person makes; no mark in IDEiL depends on it.
- The tick `✓✓` means that the second checker accepted this saved version, with everything it
  uses, and it shows only while the engine says it has finished this text. Only the tab you are
  working in shows a tick.
- The dim dash `–` says only that Lean's elaborator reported no errors. It is not a tick.
- A blueprint site says *proved* only for a declaration that two checkers (`con-leche` and
  `con-ron`) accepted, under no axiom outside Lean's standard three.
- No tab keeps a mark: each is derived, when it is drawn, from what the file's engine says then.
  This rule is tested (`LeanTests/VerdictOracle.lean`, `LeanTests/VerdictCurrency.lean`,
  `tests/pty/test_verdict_currency.py`, `tests/pty/test_verdict_ground.py`), not proved.

[`docs/proved/`](docs/proved/README.md) lists every mark with the condition under which it shows,
a screenshot of each state, what each kind of check trusts
([`VOCABULARY.md`](docs/proved/VOCABULARY.md)), and questions for a reviewer.

## Known limits

The CAD workspace (the manual's page *Known Limits of the CAD Workspace* has the longer list):

- Volumes of some shapes, such as a ring cut by a plane, have only an interval, and it can be wide.
  Areas never have one.
- Chamfers and rounds along selected edges are always "approximate". A few give a slightly wrong
  volume or take an edge that you did not select, and rounds exist only along lines and circles.
- leancad refuses some correct shapes because it cannot decide a step. The message gives the reason.
- Some faces have no triangles in the view, and the view names them.
- A solid can take many seconds to measure, and leancad's work in the process of the file has no limit
  on its memory.
- A STEP file can say "not checked" although it is right.
- Sets of Mathlib need the package `space/`, which the app does not contain.
- The directions of a SpaceMouse have not been confirmed on a device.

The editor:

- The app is for macOS on Apple silicon only. The terminal editor is meant to run wherever Lean
  does, but the suites run on macOS only.
- IDEiL needs Lean 4.36.0 installed. A project on another Lean version is checked by that
  version's own language server; there its strongest mark is the dash `–`. The manual's section
  *Engines and Toolchains* says what works there.
- Checking a Lean file runs code the project supplies, without a sandbox. A folder stays in
  *restricted mode* until you trust it; IDEiL then starts nothing the folder chooses and loads none
  of its code. This is IDEiL's own rule, not an operating-system guarantee, and it does not cover
  what you open or type yourself. See the manual's page *Opening Projects You Did Not Write*.
- A tick says what the file's engine said when IDEiL last asked it. Some changes are found only by
  asking (an import rebuilt outside IDEiL, a file replaced on disk), and imports and files are
  identified by modification time and size, not by content.
  [`docs/proved/MARKS.md`](docs/proved/MARKS.md) lists every such bound.
- The second checker does not see `unsafe` declarations, the bodies of `partial` definitions or
  `example`s. A file containing only `example : 1 = 1 := rfl` adds no constant to check, so its
  active terminal tab shows a dash (`–`). Add a theorem and save the file. If con-leche accepts
  the theorem and there are no errors or warnings, the tab shows `K∅` because the example
  remains outside the check. Code that `@[implemented_by]` or
  `@[extern]` replaces is judged by its definition in Lean's logic, not by the code that runs.
- A blueprint site's marks are its generator's. The two-checker rule holds for sites built with
  IDEiL's bundled generator or the verso-blueprint fork at the pinned revision or later; for any
  other site the web tab says that IDEiL has not checked its marks.
- IDEiL downloads nothing and installs no toolchain unless you ask (the Library's *Get*, a build
  you start in a trusted project).
- Features modelled on VS Code (the fuzzy scorer, the wheel, the split view; sources in
  [`docs/THIRD-PARTY.md`](docs/THIRD-PARTY.md)) do not claim identical behaviour.

## Security

To report a suspected vulnerability, see [`SECURITY.md`](SECURITY.md). Please do not open a public
issue for it.

## Related repositories

- [leancad](https://github.com/netrondev/leancad), by Rouan van der Ende, under MIT or Apache 2.0:
  the CAD kernel. The app carries the branch `ideil-cad` of
  [this fork](https://github.com/eric-vergo/leancad); [`docs/THIRD-PARTY.md`](docs/THIRD-PARTY.md)
  lists the changes. Its proofs, which the app does not contain, use Mathlib and
  [LeanCert](https://github.com/alerad/leancert).
- [IDEiL](https://github.com/eric-vergo/IDEIL): the editor without the CAD workspace.
- [LeAnTeX](https://github.com/eric-vergo/LeAnTeX): TeX math layout in Lean, ported from KaTeX.
  IDEiL uses it for formulas in the editor (KaTeX fonts) and in generated blueprint sites
  (New Computer Modern).
- [PILean](https://github.com/eric-vergo/PILean): an image library in Lean. `ideil-art` draws
  IDEiL's icon and pictures with it, and the manual its figures.
- Forks of [Verso](https://github.com/eric-vergo/verso),
  [SubVerso](https://github.com/eric-vergo/subverso) and
  [verso-blueprint](https://github.com/eric-vergo/verso-blueprint), under
  `github.com/eric-vergo`: the manual and the bundled site generator are built against them, on
  the branches `release/v4.36.0` (verso), `release/verso-v4.36.0` (subverso) and `v4.36.0`
  (verso-blueprint). The forks carry changes meant to be offered upstream; IDEiL does not depend on
  them staying forks.

All are pinned by revision in the `lake-manifest.json` files, so a build takes exactly those
revisions.

## Layout

| Path | What |
|---|---|
| `Ideil/` | the editor: core data structures, the Lean lexer, the terminal layer, editing, the UI reducer and views, the runtime, the second checker, the engines, projects |
| `IdeilGui/`, `c/` | the app's shell on AppKit and Metal, and a thin C and Objective-C layer ([`docs/PURITY.md`](docs/PURITY.md) lists every non-Lean file and why it exists) |
| `cadview/` | the command `#cad`, the triangles, the scene format and the measuring program |
| `sketch/`, `sketch-proofs/` | the sketcher, and the proofs about its checker |
| `space/` | sets of Mathlib in `#cad`, and theorems about the solids |
| `samples/` | parts, sketches and lofts to open in the app |
| `IdeilArt/` | the icon and pictures, drawn in Lean |
| `LeanTests/`, `tests/` | the suites |
| `proofs/` | theorems about the code |
| `manual/` | the manual: user guide, architecture, API reference |
| `generator/` | the blueprint site generator the app ships |
| `scripts/` | build, bundle and check scripts |
| `mac/`, `vendor/` | bundle resources; vendored third-party files with their licences |

[`docs/design/`](docs/design/) holds a design note per topic (the problem, the design, the
alternatives rejected, what is tested and proved, known limits), and `docs/measurements/` the
measurement records they cite. [`docs/STYLE.md`](docs/STYLE.md) is the code style (Mathlib's, with
the project's additions) and [`docs/THEMES.md`](docs/THEMES.md) the theme file format.

## Licence

IDEiL-CAD is released under the Apache License 2.0 ([`LICENSE`](LICENSE)). It uses leancad under its
Apache 2.0 option. Third-party code, fonts and
data, with their licences and where each is used, are listed in
[`docs/THIRD-PARTY.md`](docs/THIRD-PARTY.md); the licence texts are in `vendor/licenses/`.

Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic) and GPT-6.3 Astra (OpenAI).
