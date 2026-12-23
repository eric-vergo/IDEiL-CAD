# IDEiL

IDEiL is an editor for [Lean 4](https://lean-lang.org), written in Lean 4. It comes as a Mac app
(`IDEiL.app`, drawn with Metal) and as a terminal editor (`ideil`), both built from one code base.
It has goals and messages beside the source, go to definition, completion, a build panel, git
marks, a terminal, a Markdown and formula preview, a theme designer, and a reader for a project's
blueprint site.

Two things set it apart. A file's tick (`✓✓`) means that a second checker, con-leche, accepted
the saved text with everything it uses; the tick is never inferred from the absence of errors.
And `proofs/` holds theorems about IDEiL's own code, which the project's gates build and check.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="manual/static/shots/window-dark.png">
  <img alt="The IDEiL window: the explorer, a Lean file with a formula in its comments, the infoview
  with the tactic state, and the Problems panel" src="manual/static/shots/window-light.png">
</picture>

**Manual:** <https://eric-vergo.github.io/IDEIL/> (the user guide, the architecture and the API
reference; the app shows the same manual under *Help ▸ Documentation*).

## Status

IDEiL is a preview, at version 0.0.1. The source is published so that others can read, build and
judge it. No binary is published: there is no GitHub release and no notarised download, so you
build the app yourself (below). `bash scripts/bundle-app.sh --dmg` makes a disk image
(`dist/IDEiL-0.0.1-arm64.dmg`) on your own machine, signed ad hoc.

The app runs on macOS 26 or later on Apple silicon only. IDEiL is built with one Lean version
(4.36.0), and its interfaces and file formats may change.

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

## Quick start

```sh
bash scripts/bootstrap.sh      # elan and Lean 4.36.0; the test suites' Python packages
lake build                     # the terminal editor and the engine worker
lake build ideil-gui           # the app's program
.lake/build/bin/ideil-gui path/to/a/lean/project
.lake/build/bin/ideil path/to/a/lean/project
```

Read `scripts/bootstrap.sh` before you run it: it downloads. It leaves elan's default toolchain as
it is. IDEiL brings no Lean of its own: it uses the toolchains elan keeps in `~/.elan`. The first
`lake build` clones LeAnTeX and PILean (below) at the revisions `lake-manifest.json` pins; later
builds use no network.

The programs above are the test builds, which the suites drive through test hooks (environment
variables). The product build honours none of them:

```sh
lake build ideil-product ideil-gui-product ideil-engine
bash scripts/bundle-app.sh --no-docs --no-generator   # dist/IDEiL-CAD.app and dist/ideil (it runs the app's worker)
```

With the manual and the blueprint site generator inside the app:

```sh
bash scripts/docs-build.sh          # the manual (manual/, a Verso document)
bash scripts/generator-build.sh     # the site generator (generator/)
bash scripts/bundle-app.sh --no-books
```

`bash scripts/docs-publish.sh` builds the manual and publishes it to GitHub Pages (the `gh-pages`
branch). It runs only on a clean tree at `origin/main`.

The manual and the generator are Lake packages of their own, with their own pinned dependencies.
Without `--no-books` the app also holds the Lean Language Reference to read offline
(`scripts/books-build.sh`, whose header says how to build it). [`docs/MAC-APP.md`](docs/MAC-APP.md)
describes the bundle, its signature and the disk image.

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
- [`docs/QA-GUI.md`](docs/QA-GUI.md) describes the suites that drive the built app as hidden
  windows.
- [`docs/FEATURES.md`](docs/FEATURES.md) lists every feature with the tests that cover it, by test
  layer.

## What is proved, and what is not

`proofs/` is a Lake package of theorems about IDEiL's own code, listed in the manual's chapter
*Proved Properties*.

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

IDEiL is released under the Apache License 2.0 ([`LICENSE`](LICENSE)). Third-party code, fonts and
data, with their licences and where each is used, are listed in
[`docs/THIRD-PARTY.md`](docs/THIRD-PARTY.md); the licence texts are in `vendor/licenses/`.

Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic) and GPT-6.3 Astra (OpenAI).
