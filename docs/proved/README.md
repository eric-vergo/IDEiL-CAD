# What IDEiL's marks mean

These documents are for a reviewer who knows Lean and nothing about this project. They set out every mark,
word and colour with which IDEiL says that something was checked, the exact condition behind each, the code
that decides it and the test that holds it, and they ask you to attack one property: **no display says or
implies "checked", "proved", "accepted" or "matches" unless that is exactly and currently true.** A positive
mark needs a current positive statement from a running checker about that exact text and its inputs; the
absence of bad news is never one. Every path below is relative to the repository root.

## What IDEiL is

IDEiL is an IDE for Lean 4, written in Lean 4, for macOS. It has a window (`ideil-gui`, bundled as
`IDEiL.app`) and a terminal front end (`ideil`), both driving the same editor core. Lean files are checked by
an *engine*: by default a worker process (`ideil-engine`) running Lean 4.36.0's elaborator on the file as you
type, supervised by the editor; projects on other Lean versions are checked by that toolchain's own
`lean --server`. Lean's own kernel stays on while a file is elaborated, and IDEiL claims nothing from it. After a
save, a second checker (con-leche, a Lean kernel reimplementation shipped with the toolchain) checks the file's
declarations and everything they use again, in a separate process, from an export of the engine's environment (an
`unsafe` declaration, a `partial` definition's body and an `example` are not in the export and are shown as not
judged). That environment is of a fresh elaboration of exactly the saved text, one that took no result from an
earlier run of the engine (`MARKS.md`, "The re-check judges a fresh elaboration of the saved text");
its acceptance is the only source of a positive mark in the editor. The checker program must be the one IDEiL's
build recorded: it is read once, compared with the recorded size and SHA-256, and those bytes are run from a
private folder.

IDEiL also shows a project's blueprint site, and for a project without one it generates a site from the
compiled code: one node per declaration, a dependency graph, and a Project Stats page with a *headline* that
compares the project's Comparator challenge (a module stating the main theorems with `sorry`) with its
solution. While a site is generated, everything its declarations depend on is exported and checked again by
the project toolchain's two checkers, `con-leche` and `con-ron`, each from its own built-in prelude;
"proved", a check mark and the success colour need that replay's acceptance by both, and a declaration that
rests on an axiom outside Lean's standard three is not checked. The sites IDEiL generates are built by the
bundled generator, the project's fork of verso-blueprint at the revision `generator/lake-manifest.json` pins
(`c9dc314c`), whose changes are meant for upstream; a written blueprint is built by
the VersoBlueprint its project pins, and IDEiL shows a frame line when it cannot tell from the site's own record
that the two-checker replay made it.

IDEiL's own code carries theorems too: the Lake package `proofs/`, listed in the manual's chapter "Proved
Properties". There "proved" means only that `bash scripts/proofs-check.sh` passes on the commit in question
(the top-level `README.md` gives the counts), and each theorem's docstring says where it stops. Two groups are
about what a user is shown or keeps: the ticks (`MARKS.md`, "What is proved of the ticks") and the quit rule
(`proofs/IdeilProofs/UI/QuitRule.lean`, `named_or_kept`: when `mustName` gives no entry, each entry's item is
named by the record and among the copies removed, or the entry says its copy is current and its item is among
the copies kept). The theorems speak of the entries and the record they are given. That the entries cover every
unsaved item and say truly whether each copy is current on the disk, that the record is that of a dialog the
user answered, and that a quit on a signal (which skips the check) writes its copies are tested, not proved
(`docs/design/recovery-and-hot-exit.md`, "What is tested and what is proved").

## What you are asked to do

1. Read `VOCABULARY.md` (what each kind of check claims, trusts, and how it can be wrong).
2. Pick displays from `MARKS.md` (the editor) and `SITES.md` (the generated site) and try to make one say
   more than is true. `QUESTIONS.md` has 31 concrete starting points.
3. Report what you find, with a reproduction. Also report wording you find misleading even where it is
   technically right, and your view on the choices in `OPEN-CHOICES.md`.

## The files

| File | What it holds |
|---|---|
| `VOCABULARY.md` | the seven kinds of check, the qualifier "checked without the project's settings", "which build", and which checks exist on each engine route |
| `MARKS.md` | every mark and wording in the editor: the exact state condition, the code that decides it, the tests; what workspace trust guarantees before a mark is computed; what is not detected |
| `SITES.md` | the generated site: headline, kernel replay, node marks, colour, counts, numbering, informal statements, claims and attestations; the headline against `lake comparator`; what a site does not establish |
| `FIGURES.md` | what a PILean figure's theorem does and does not establish, and the rule that ties a theorem to its figure |
| `MATRIX.md` | the test matrix of site states and editor states, with the sentences each shows and its pictures; how the pictures were made |
| `OPEN-CHOICES.md` | wording and design choices open to discussion, with the case for each side |
| `QUESTIONS.md` | questions for you |
| `shots/` | the pictures `MATRIX.md` refers to |

Code references are `path` plus a function name; `fork:` paths are in the fork's sources at the pinned
revision (Lake checks them out under `generator/.lake/packages/VersoBlueprint/`), `pilean:` paths in PILean at
the revision `lake-manifest.json` pins (under `.lake/packages/pilean/`). The design behind these documents, with
the alternatives that were weighed and the measurements, is in `docs/design/proved-and-marks.md`,
`docs/design/second-checker.md`, `docs/design/site-kernel-replay.md`, `docs/design/workspace-trust.md`,
`docs/design/project-settings.md` and `docs/design/images-and-figures.md`; the reader's version of the marks is
the manual page `manual/Manual/Guide/Marks.lean`.

## How to reproduce

All commands run from the repository root on macOS with elan and the toolchain `leanprover/lean4:v4.36.0`
installed (the file `lean-toolchain`). Nothing below downloads anything except where it says so.

**The two builds.** The repository builds two flavours from the same `Ideil` library (`lakefile.lean`): the
product (`lake build ideil-product ideil-gui-product ideil-engine`, what `scripts/bundle-app.sh` ships) honours
no test hook; the test build (`lake build ideil ideil-gui ideil-engine`) is what the suites run and what the
pictures came from. A test bundle: `bash scripts/bundle-app.sh --flavour test`. Environment switches used
here, honoured by both builds (all in `manual/Manual/Guide/Environment.lean`): `IDEIL_ENGINE` (`supervised`,
`embedded`, `external`, `off`), `IDEIL_CHECKER` (`con-leche`, `off`).

**Run under a scratch home**, so that your own settings are not touched: `source scripts/home-isolate.sh` in the
shell first; then run the toolchain's programs by full path, not elan's proxies.

**The end-to-end tests of the marks.**

```
python3 -m unittest discover -s tests/pty -p test_verdict_currency.py   # the terminal UI, real engine
python3 -m unittest discover -s tests/pty -p test_project_settings.py   # L?, the real terminal UI
lake build ideil-gui-test
IDEIL_TEST_UNITS=VerdictOracle.run,TabCheckStates.run,CheckedWords.run .lake/build/bin/ideil-gui-test
lake exe ideil-reach check        # the reach gate (also: selftest, plants)
bash tests/gui/app-flows.sh <out-dir> trust hostile replay   # hidden GUI instances
```

**Hidden GUI flows.** `bash tests/gui/app-flows.sh <out-dir> [flow…]` runs scripted flows on background instances
that never take focus (`docs/QA-GUI.md`); the output folder must be a path with a slash. The flows that touch
these documents: `trust`, `hostile` (workspace trust and the hostile project of `tests/gui/hostile-project.sh`),
`replay` (the kernel replay's 16 states on sites generated in the app from `tests/fixtures/replay-states`:
accepted, a forged proof rejected by both checkers or by one, the checkers disagreeing, one declining or
giving no answer, a checker variable naming no file, a toolchain without the two checkers, a mixed project, a
challenge edited or declared as a definition, no time, a forged constant in a dependency rejected, one module
name with two compiled files not compared), `stats` and `nodeview` (the Project Stats page and the graph's node
view), `policy`, `staticmath`, `scaffold` (Create from Code), and `codesite` (a site generated from a project's
build; not in the default set, it needs built test projects). Single step scripts run with
`bash scripts/gui-drive.sh <script> [files…]`; the step language is in `IdeilGui/Script.lean` and
`docs/QA-GUI.md`.

**The pictures.** `bash tests/gui/proved-shots/run.sh <out-dir> [editor] [sites] [example] [rokicki]` makes
every picture of `shots/` again (`MATRIX.md`, "How the pictures were made"). It needs the test build's
`ideil-gui`, `ideil-engine` and `ideil-engine-rt`, the generator library (`bash scripts/generator-build.sh`),
`node` with Playwright's Chromium in `tests/harness/node_modules`, and no volume already mounted at
`/Volumes/Home`. The groups `example` and `rokicki` need `PROVED_SHOTS_EXAMPLE` and `PROVED_SHOTS_ROKICKI`, each
the folder of a built checkout; a group whose folder is not given is skipped with a line saying so.

**The example project** (matrix rows M6, M7). It is a port of one problem of OpenAI's public release of
model-produced mathematics, `github.com/openai/math` at commit `4eaee875` (licence Apache-2.0): the finite
congruence lattice criterion, theorem `OAI.FiniteCongruence.graph_criterion`, accompanying the manuscript
"Finite congruence lattices: characterization and undecidability". Its files are not in this repository. To
rebuild the port (this downloads the files and Mathlib):

1. Take from the release's `lean/` folder `OAI/Algebra/Universal/Congruence.lean`,
   `OAI/Algebra/Universal/GraphCriterion.lean`, `ComparatorChallenges/FiniteCongruenceGraph.lean` and its
   `.json`, and the repository's `LICENSE` and `README.md`. Do not change the text of any Lean file.
2. Write `lean-toolchain` (`leanprover/lean4:v4.36.0`) and a `lakefile.toml` with package `OAI`, default targets
   `OAI` and `Comparator`, `autoImplicit = false`, a `require` of `mathlib` at `v4.36.0`, a library `OAI` with
   globs `OAI.Algebra.Universal.+` and a library `Comparator` with globs `Comparator.+`.
3. Put the challenge in the single-challenge layout: `Comparator/Challenge.lean` (the release's challenge file,
   moved), `Comparator/Solution.lean` (the release's `GraphCriterion.lean`, moved: the module that proves the
   judged theorem, which imports the library's `Congruence`), and `comparator.json` at the root (the release's
   `.json` with `challenge_module` and `solution_module` set to `Comparator.Challenge` and
   `Comparator.Solution`, and without the key `enable_nanoda`, which the layout does not allow). Then open the
   folder in IDEiL, trust it, and choose **Blueprint: Migrate Comparator Layout…** and **Move Files**: the
   generator's `vbp comparator-migrate` moves the three files into `Comparator/Main/` (the folder layout of the
   fork manual's chapter "Comparator challenges", the only one the generator accepts) and rewrites the modules'
   names. A port that keeps the release's layout gets IDEiL's layout message and no site.
4. `lake exe cache get` and `lake build` (the toolchain's `lake`), then choose Blueprint ▸ Open.
   `ideil-engine --code-site DIR` generates the same site from the command line; for the pictures,
   `PROVED_SHOTS_EXAMPLE` names this folder. The pictures of rows M6 and M7 were taken on such a port, built
   offline with the Mathlib packages of the Rokicki test copy at the same revision.

The release itself is on Lean 4.34.1 with another Mathlib; the port is another build (`VOCABULARY.md`, "Which
build").

**Rokicki's constant** (row M8) is a written Verso blueprint with a Comparator challenge: the public
`Rokicki-s-Constant` project's port to Lean 4.36.0 and Mathlib `v4.36.0`, built with
`lake build`, then `lake exe vbp build`, at the VersoBlueprint revision `MATRIX.md` names; for the pictures,
`PROVED_SHOTS_ROKICKI` names a checkout whose blueprint builds offline.

## Limits

Stated as plainly as the rest. Each is also marked where it matters in the other files.

1. **`lake comparator` is not run** by IDEiL or by any test here: it needs Linux (`bwrap`). Every statement
   about what it does is read from its documentation and from the fork's code that mirrors its comparison.
2. **The product bundle was not used** for the pictures: they come from the test build, and the sites from the
   test build's engine program with the generator library IDEiL ships (`MATRIX.md`). That the marks are the same
   in the product is read from the build (the same `Ideil` library), not shown.
3. **The lean-beam route and the `missing` route** (`VOCABULARY.md`, the route table) have no picture; their
   rows are read from the code. The states `K⟳` and `L?` have no picture either; `L?` is held
   by a terminal test (`MATRIX.md`, end of part 2).
4. **The verdict oracle uses stand-in engines** (`LeanTests/VerdictOracle.lean`); the real engines' "finished"
   is tested end to end only by the cases of `tests/pty/test_verdict_currency.py`,
   `tests/pty/test_project_settings.py` and the GUI flows.
5. **PILean and its Mathlib package are not built** by IDEiL's tests; `FIGURES.md` quotes their sources and
   documentation at the pinned revision.
6. **The fork's own tests** of the replay and the colours run in the fork's repository, not here; the flow
   `replay` of `tests/gui/app-flows.sh` is the test on this side.
7. **The site's kernel checkers are not pinned**: they are the project toolchain's `con-leche` and `con-ron`
   (`SITES.md`, `OPEN-CHOICES.md` item 9), while the editor's re-check takes a verdict only from the program
   IDEiL's build recorded.
8. **What the export leaves out** (`unsafe` declarations, `partial` bodies, `example`s) is not judged by
   con-leche, and only Lean's own kernel can have checked it; a file in which IDEiL finds such an item shows `K∅`
   on the tab and `∅` in the gutter, never a double tick. The items are found from the elaborated document: an
   `example` from Lean's information trees wherever it was elaborated (under `#guard_msgs in`, from a macro, from
   `run_cmd` or an `elab` command), with a declaration whose constant was not kept and a command Lean kept no
   record of as items too; a command that is not a declaration is not counted. An `example` that a command's own
   code elaborates and then removes the record of is not found, so a file holding only such an item can show a
   double tick (`VOCABULARY.md`, item 3; `MARKS.md`, "The rule of the judged part";
   `docs/design/second-checker.md`, "What the tree cannot show"; Q7b, Q7c).
9. **A site's marks follow the generator's own record** (the schema on its Project Stats page, exactly 9): a false record is
   not detected, and the system browser shows no frame line (`SITES.md`, "Whose rules the site's marks follow").
10. Not attempted: a project on another toolchain with a rebuilt import (Q10), a rebuild that keeps
   modification time and size (Q8), two editor groups on one file (Q1).
