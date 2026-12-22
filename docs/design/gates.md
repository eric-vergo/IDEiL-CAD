# The static gates

How IDEiL keeps its repository to rules that a reader can rely on, by checks that fail rather than by
documents that ask: the style gate, the purity ledger and its gate, the per-file header, the feature
matrix, the docs gate, the layer gate, the quick gate (`scripts/qa.sh --quick`) that runs them with
the test suites, the gate a change runs before it is merged (`scripts/gate.sh`), and the check
of the published tree. The manual's chapter "The Test System" ("Gates",
`manual/Manual/Architecture/Testing.lean`) lists every stage; this note gives the design behind the
main ones. The isolation of the suites the gate runs is in `testing.md`; the layer gate in
`view-models.md`.

Where it lives: `scripts/style-check.sh` → `scripts/style-check.py`, `scripts/style-enforced.txt`,
`LeanTests/DocCheck.lean` (`ideil-doc-check`), `docs/STYLE.md`; `scripts/purity-check.sh`,
`scripts/purity-doc.py`, `docs/PURITY.md`, `manual/Manual/NonLean.lean` (generated);
`scripts/feature-coverage.sh` → `scripts/feature-coverage.py`, `LeanTests/FeatureDump.lean`
(`ideil-features`), `docs/FEATURES.md`; `scripts/docs-build.sh`, `scripts/docs-publish.sh`,
`scripts/docs-coverage.sh`, `scripts/api-coverage.sh`, `manual/coverage.tsv`; `scripts/brand-check.sh`;
`scripts/qa.sh`, `scripts/par.py`, `LeanTests/Support/Units.lean`, `LeanTests/TestEntryPoints.lean`;
`scripts/gate.sh`; `scripts/release-tree.sh`, `scripts/release-check.sh`,
`scripts/release_check.py`.

## The problem

1. Formatting, documentation and naming rules (Mathlib's, adapted) must hold for every Lean file,
   and a reader must not meet internal work identifiers or history in comments.
2. Every file that is not Lean must be listed with its purpose and the reason it is not Lean, and the
   amount of non-Lean code and of raw runtime IO must stay visible and bounded.
3. Every user-visible feature (command, menu entry, key binding, mouse target, setting, environment
   variable) must have a row naming the tests that exercise it, and those tests must exist.
4. The manual must build without warnings, resolve every cross-reference, document every feature
   row and every module, and keep its generated references current.
5. The gate must be fast enough to run on every change and robust against a loaded machine: a stage
   must not pass only on a retry, and a timing check must not measure the load.
6. Every test entry point must be run by some gate; a test that only a selector runs must not count.
7. The tree that is published must not carry what belongs only to the working repository.

## The design

### Two style checkers, split by what they need to see

- **Text rules** (`scripts/style-check.py`, wrapped by `scripts/style-check.sh`) read the text and
  build nothing, so they run in about a second and can check a fixture tree (`--root`). The rules:
  `header` (exactly the four header lines below), `module-doc` (the first thing after the imports is
  the module docstring with a `#` title; a Verso document's `#doc` title stands for it),
  `line-length` (at most 100 Unicode codepoints, as Lean counts them; Mathlib's URL and import-line
  exemptions are adopted), `ticket`, `trailing-ws`, `tab`, `final-newline`, `crlf`, `blank-lines`
  (at most one blank line in a row), `syntax` (`$`, `λ`, `by` alone on a line, in code only) and
  `removal` (a folder tree is removed only with `Ideil.Rt.IO.removeAll`, in code only; the files that
  cannot import IDEiL's runtime are listed with their reasons in `REMOVAL_ALLOWED`).
  In `EngineMain.lean`, `raw-print` checks each output call. The two wrappers and the export
  must print a direct call to `Screen.safeLines` or `jsonEscapeHigh` on a single name at the end
  of the line. A helper name elsewhere on the line says nothing about the printed argument.
  This narrow convention keeps the check independent of a build. It does not resolve aliases
  or detect shadowing.
  The one piece of real work is a scanner that classifies every character as code, string literal,
  comment, docstring, module docstring or Verso text (nested block comments, escapes and string gaps,
  raw strings, character literals such as `'"'`, the holes of `s!` / `m!` / `f!` strings, everything
  after a `#doc` line). `--explain RULE` prints each rule; `--selftest` runs every rule on generated
  fixtures.
- **Docstrings** (`lake exe ideil-doc-check`, `LeanTests/DocCheck.lean`) need the elaborated
  environment: whether a declaration is public, generated, an instance or a `where` helper is a fact
  about the environment, not the text. The checker imports the built `.olean` files. Its exemptions
  are those of Lean core's `linter.missingDocs` (theorems, instances, `deriving` output, generated
  declarations, a structure's `mk`, `extends` projections, `where` and `let rec` helpers), so that
  switching that linter on reports nothing new. The executable roots each declare `main` and cannot
  share one environment, so the files fall into import groups and the checker runs itself as a child
  per group (`--entries FILE…`). The API reference generator reuses it through `--tsv`
  (`scripts/api-coverage.sh`). `--naming` is a report, never a failure.

**Ticket references.** The `ticket` rule flags work-package, test-pass and fix identifiers and
numbered working rounds in comments, docstrings, module docstrings and Verso text, never in string literals (a test's
check name may keep an identifier that links it to a defect row). Bare short identifiers (a capital and one
or two digits, maybe a letter) are ambiguous in general (`F12` is a key), so they are flagged only where they can only be a
reference: a comment's first word followed by `:`, alone in parentheses, alone at the end of a
comment, or a block marker. A `docs/…` path in a module docstring may contain an identifier.

**Enforcement.** `scripts/style-enforced.txt` lists selectors (a file, a directory ending in `/`, a
glob with `*` within a segment and `**` across); both checkers read it. The report modes fail only for
violations under an enforced selector, and for a `removal` violation in any checked file (`ALWAYS`:
a rule about safety, not about form, so it does not wait for a file to be cleaned); `--enforce` with
no paths checks exactly the list, and the `removal` rule over every file. Entries are
only appended, so a file once clean stays clean. Test inputs under `tests/` (whose bytes are what the
tests read) and `vendor/` are not checked; `manual/` is checked by the text rules and by its own
build for docstrings.

**`--fix-safe`** applies only fixes that cannot change what Lean reads: insert the header, rewrite a
header that carries a copyright line into the current one, strip trailing whitespace and CR, collapse
blank-line runs, normalise the final newline, each outside string literals; never a rewrap and never a
generated file (the generator is fixed instead). It refuses to run without a selector.

**Mathlib conventions not adopted** are listed in `docs/STYLE.md` with the reason for each.

### The per-file header

Every file written for IDEiL starts with two content lines and nothing else: the licence line
`Released under Apache 2.0 license as described in the file LICENSE.` and an `Authors:` line. In a Lean
file they stand alone in a block comment `/- … -/` (four lines in all; the exact blocks are `HEADERS` in
`scripts/style-check.py`, with the contributor combinations listed in `docs/STYLE.md`). Other languages carry the same two lines in their comment syntax (`/* */` in C and Objective-C, `#` in
shell and Python, `//` in JavaScript, `<!-- -->` in HTML and the plist, after a shebang, XML prolog or
doctype). The licence is the unedited Apache License 2.0 text in `LICENSE`; the header names no year
or holder. Vendored and third-party files keep their own headers untouched. The `header` rule of the
style gate checks the Lean form; `scripts/purity-doc.py` checks the other languages and rejects a
header with a copyright line. The generators that emit files with a header (`purity-doc.py chapter`,
`scripts/docs-reference.sh`) emit this one.

### The purity ledger and its gate

`docs/PURITY.md` holds, between `<!-- ledger:begin -->` and `<!-- ledger:end -->`, one row per non-Lean
file of IDEiL's own code and per data tree, with seven cells: path (or a glob), kind, group, purpose,
why not Lean, licence, functions. The kinds are `code` (IDEiL's own C, Objective-C, shell, Python,
JavaScript, HTML, the plist), `third-party`, `data`, `fixture`, `docs` and `config`. A glob row may cover
only non-code: a `.c .h .m .sh .py .js .mjs` file needs its own row, so code cannot hide under a
glob. For a `code` file:

- the header above, then a comment saying what the file is for, how it is run or called, its contract
  where it matters (threads: AppKit, WebKit and Metal's drawing are main-thread-only; ownership; units: points,
  device pixels or cells) and why it is not Lean;
- every function has a comment of at least three words: above it, at the end of its first line, or,
  for a run of one-line definitions, above the run naming it; Python functions a docstring or a
  comment directly above;
- the ledger's functions cell names exactly the file's top-level names.

`scripts/purity-check.sh` (stage `purity`) passes when:

1. every use of the toolchain's runtime IO (`IO.FS.`, `IO.Process.`, `Std.Internal`) under `Ideil/` is
   on the allow list in `docs/PURITY.md`, with at most the listed number of hits per file, and
   `Ideil/Rt/` has none;
2. every C and Objective-C file under `c/` and `mac/` is under 100 lines and has a `code` row;
3. every C object of `lakefile.lean` is built with `-Werror`;
4. the ledger covers every tracked non-Lean file and names each code file's top-level functions
   exactly (`purity-doc.py ledger`);
5. every code file has the header, a purpose comment and a comment on every function
   (`purity-doc.py check`);
6. the checker's self-test passes: in a scratch folder it writes a file in each language three ways
   (documented; one undocumented function; no header) and requires only the first to pass, and a file
   outside the ledger to fail;
7. the manual's chapter "Non-Lean Surface" (`manual/Manual/NonLean.lean`, generated by
   `python3 -I scripts/purity-doc.py chapter`) matches the ledger. The chapter carries no line counts,
   so an edit of a C file does not make it stale; `purity-doc.py totals` prints them on demand.

The checks cannot judge whether a comment is right, and a function defined inside a shell
here-document or a JavaScript string is not seen.

### The feature matrix

The registry is read from the code, not kept by hand. `lake exe ideil-features`
(`LeanTests/FeatureDump.lean`) prints one tab-separated line per feature from the tables that
dispatch them: `Command.all` (key, title, `guiOnly`, `hidden`), the macOS menu bar
(`IdeilGui.Menu.flatWithMenu`) and the terminal-only rows of `MenuTree.menus`, `KeyMap.table ++
KeyMap.chords`, and the keys `UIConfig.toLines` writes. `IDEIL_*` variables are not a table in the
code, so the checker greps their string literals in `Ideil/`, `IdeilGui/`, `c/`, `Main.lean` and
`EngineMain.lean`. A dump executable rather than parsing Lean source with regular expressions means a
constructor added to `Command` and to `all`, a menu row or a binding is seen exactly as the app sees
it.

`docs/FEATURES.md` has one row per feature and the columns `unit | stub | pty | gui script | real QA`.
A row is covered when one of the first four cites a test; otherwise a cell says `none`,
`n.a. (why)` or `pending (why)`. `scripts/feature-coverage.sh` (stage `feature-coverage`) builds the
dump and runs `scripts/feature-coverage.py`, which fails when a registered feature has no row, a row
of an enumerated section names a feature that is gone, a menu row's command differs from the menu's,
a cell is malformed, or a cited test does not exist. "A test exists" means, per layer: unit and stub,
a string literal starting with the cited prefix in the cited `LeanTests/<File>.lean`, and the file
belongs to that layer's executable (a prefix, because many check names are interpolated); or a cited
`engine:` text in `tests/engine/run.sh`; pty, the scenario file or `def test_x` in the cited Python
file; gui script, `tests/gui/<name>.txt` / `.sh` or `scripts/<name>.sh` with a registered invocation; real QA,
free text whose paths are checked.

The GUI column uses static registration. The checker reads `qa.sh`, `accept.sh`, `gate.sh`,
`gui-smoke.sh`, `gui-regress.sh`, `tests/gui/app-flows.sh`, and the PTY suite's `test_*.py`
modules. It follows local script invocations under `scripts/` and `tests/` without executing them.

- Shell commands can invoke scripts directly or through Bash, sh or Python. The checker follows
  simple assignments, calls to local functions, literal Bash command strings, QA stages, gate
  steps and acceptance jobs. A path in a message, a file check or an unused assignment gives
  no credit. The scanner declines multiline quoted commands, literal variable references and
  quoted shell separators. Calls for help, classification, capability checks and self-tests
  are excluded.
- Python registration requires a call through the imported `subprocess` module to `run`, `call`,
  `Popen`, `check_call` or `check_output`. The argument list must resolve to strings. The checker
  follows simple module statements and direct local function calls with positional arguments.
  Use an inline argument list. Named mutable lists can change before a call.
- A step script needs its input position in a GUI driver or a recognized `run` helper. The
  checker reads the smoke and app lists and the regression runner's main list. The app runner
  also exposes explicit selections for `docs`, `trust-fsmonitor`, `codesite`, `bundle-books`,
  `bundle-proved` and `bundle-codesite`. These selections need their own fixtures or built
  artifacts. The scanner recognizes the smoke loops and the app runner's hot exit and trust
  script choices. It checks the registered name even when the runner prepares a work copy.
  The three `run` helpers must bind the script parameter to the expected driver input in
  order. A change to their launch syntax requires a review of the matching rule.

The real-QA cell can mark a hand test with `manual: docs/hand-tests/<file>.md`. That file must
exist and name the script. The self-test uses temporary runner sources and inert test files.
Mouse targets and behaviours are not enumerable from the code; their cited tests
are still validated. Menu rows are covered by a registry-wide wiring check (every menu id runs its
command by mouse and by key equivalent) and single keys and chords by round-trip checks; whether the
command's behaviour is tested is the command row's business. `--suggest` prints heuristic rows for
bootstrapping; it over-matches and is not the gate.

### The docs gate

`scripts/docs-build.sh` (stage `docs`) builds the manual, a Verso site in the Lake package `manual/`:

- it fingerprints its inputs (the manual's sources, screenshots, licence texts, manifests, IDEiL's
  Lean sources whose docstrings and code the manual shows, and what the checked roles read:
  `docs/FEATURES.md`, `docs/PURITY.md`, the C sources, the tracked paths, `scripts/layers.txt`) and
  stops with "fresh" when the site matches;
- `lake build` in `manual/` fails on a warning (a missing docstring, a broken checked reference, an
  example whose output changed); `manual/tests/RoleChecks.lean` must give exactly its expected errors;
- the generator's output goes to a log, and the build fails, writing no fingerprint, when the
  generator exits non-zero or its log reports an error (an unresolved `{ref}` prints
  `No destination found …`); the script then names where each unresolved tag is used;
- examples are held to "no warnings" on the generated site: no page may carry the `has-info warning`
  or `has-info error` mark, because the manual genre shows an example's messages on the page and not
  in the build log;
- the site is checked: the landing page, each part, the local copies of scripts, no script or
  stylesheet loaded from the network, every screenshot a page shows present;
- then `scripts/docs-coverage.sh`: every row of `docs/FEATURES.md` resolves through
  `manual/coverage.tsv` to a section tag that exists; every `IDEIL_*` variable of the settings rows is
  named in the Environment Variables chapter; the Key and Command References are current
  (`scripts/docs-reference.sh --check`); every module of `Ideil/` and `IdeilGui/` is named in an
  Architecture chapter; and a ratchet keeps the listed chapters from gaining plain spans that could be
  checked roles.

`docs-build.sh --selftest` (stage `docs-selftest`) checks that the log and example checks catch
planted inputs. `scripts/api-coverage.sh` (stage `api`) regenerates the per-module API pages into a scratch
folder and fails on any difference from the committed ones (`--update` writes them).

### The brand gate

`scripts/brand-check.sh` (stages `brand`, `brand-selftest`) fails on the token `IDEIL` in any tracked
text file except an environment variable (`IDEIL_*`, `IDEIL=`) and on any other capitalisation of the
name except `ideil` (binaries, folders, C symbols) and `Ideil` as a Lean name; exceptions are rows of
`scripts/brand-allow.txt`, each with a reason.

### The quick gate: stages, shards, limits

`scripts/qa.sh` sources the isolation scripts (`testing.md`), snapshots the crash folders, builds
first (one target after another: `build`, the test executables), then hands every test stage to
`scripts/par.py`, which runs them side by side; the summary line lists the stages in the order of the
serial run (`--serial` runs them one at a time). `--quick` leaves out the stress tests. Among the
stages: `unit` and `unit-timing` (the unit suite's untimed and timing units), the stub suite's shards
`gui-1` … `gui-4` and `gui-timing`, `engine-unit`, `auto-blueprint`, `pty`, `docs`, `api`,
`purity`, `layer`, `style`, `doc-check`, `feature-coverage`, `brand`, the sync stages (`abbrev-sync`,
`casefold-sync`, `codicon-sync`, `theme-sync`, `art-sync`), `fuzz`, `proofs`, `reach`, `product-names`, `gui-flows`, `registry`,
`merge-markers`, `trust-suites`, `toolchain-suites`, `provenance`, `local-headers`, `dmg-layout`,
`dmg-build`, the self-tests of the gate's own tools, and `crashdump` last.

- **Native signatures.** After the product and test builds, the reach stage runs
  `tests/build/NativeSignatures.lean`. It reads declarations from generated C for tracked
  modules, so spaces and comments in Lean attributes do not affect the inventory. Copies of a
  declaration in callers must agree. Each wrapper marked with `LEAN_EXPORT` must have a binding,
  except for the separate engine entry point. The compiler sees these declarations as
  prototypes when it compiles each C and Objective-C wrapper in a temporary folder.
  A zero-argument declaration uses `(void)` because an empty parameter list permits extra
  arguments in older C dialects. The check reads exported names from both the temporary objects
  and the build objects. It requires both implementations of the WebView test hooks and the
  SpaceMouse binding. Both reach stages build the two GUIs, the GUI stub tests and the fuzzer.
  Only the product GUI can import the HID reader functions. The ring test uses synthetic data.
  The link alone cannot check argument types. The prototypes cannot distinguish a borrowed
  Lean object from one that the callee must release.
  Every binding that the generated C of `Ideil/` names must be defined in the static library
  `libideil_c`: the manual links that library, and has stand-ins only for the bindings under
  `IdeilGui/`.
- **Admission.** `par.py` starts the long stages first (`--first`), runs at most a few heavy stages
  at once (`--heavy`: those that start a build or many processes: the pty suite, the manual, the
  auto-blueprint fixtures, the engine suite, the provenance clone), starts fewer stages while the load
  average is above the core count, and starts the timing stages late (`--late`), once every other stage
  has started and few still run.
- **Serial engine shards.** By default `engine-unit` runs the whole executable in one process.
  `qa.sh --low-memory` admits one heavy stage at a time and runs the engine suite with
  `python3 -I scripts/par.py --engine .lake/build/bin/ideil-engine-test` (also available to
  `scripts/gate.sh --test` under home isolation). Repeated Lean imports in the same process can retain memory
  across units. Each of eight serial shards releases its process before the next starts. Static
  assignment by index modulo eight separates the queued imports and keeps every unit's steps
  together. A final process runs the timing units. The executable lists the names, indices and kinds
  from the same `units%` expansion that runs them. Each shard must report its assigned units once,
  in order, with matching check totals. Unit names must be unique. The runner relays diagnostics on
  stderr and fails on a failure or an inconclusive check even when the child exits successfully.
  On a hangup, interrupt or termination it ends the active process group and reaps its leader. The
  deadline covers the inventory and every shard together. `IDEIL_TEST_RESERVE_GIB` sets a floor on
  free space on the checkout's volume during the split. Below it the runner ends the active child
  group and fails the stage. The floor defaults to zero.
- **Units in parts.** An import stays in the memory of its process until the process ends, and the
  embedded engine imports in the process that creates it. A unit that makes many such imports gives
  its checks in parts to `runParts` (`LeanTests/Support/Parts.lean`). Each part runs in a new process of
  the test program, and its checks count as the unit's. A process that ends too early is a failed
  check. A part has at most three imports of `Lean` or of `CadView`, about 2 GB each, so its process
  stays below 8 GB in every run, with `--low-memory` and without it.
- **Shards that claim units.** The stub suite's `main` is written `units% do`
  (`LeanTests/Support/Units.lean`): every top-level line that calls a test module with the check
  callback is a numbered unit, so a new module adds one line and nothing else. The gate runs four
  shards (`IDEIL_GUI_SHARDS`) with `IDEIL_TEST_SHARD=k/4` and a claims folder: each shard walks the
  units, the costliest first by the previous run's unit times, and runs a unit when it is the first to
  claim it, so the shards end close together whatever a module costs and together run every untimed
  unit once; `qa.sh` fails a shard stage when the claims do not cover every unit. A retried shard runs
  again exactly the units it claimed. A fixed round-robin or a hash of the module name was rejected:
  the slowest unit and its neighbours land wherever the assignment puts them. One shard's floor is the
  slowest unit, so more shards would only wait on it.
- **One run under an empty home.** Each shard runs under `scripts/home-leak-check.sh`, a throwaway
  home that must stay empty, so the home-leak guard covers every check while the suite runs once.
- **Timing units in their own stage**, one after the other under the machine-wide timing lock, with
  the load rule described in `testing.md`: above the core count a failure that repeats is reported
  `gui-timing=ok(not comparable: <checks>)`, at or below it a failure fails.
- **Limits.** Every stage's limit is at least 1.5 times the longest run seen beside other gates
  (for example `gui-<k>` 480 s, `gui-timing` 300 s, `engine-unit` 5600 s, `pty` 900 s, `docs`
  1800 s), so a stage does not pass only on its retry. The shard that takes the verdict oracle
  (`LeanTests/VerdictOracle.lean`, about 141 s of a 173 s shard, the other shards about 33 s each,
  measured with the units' times) is bounded at twice what was seen. In the engine suite four units
  open many files over the CAD library (`LeanTests/DocumentIdentity.lean`, `FreshImports.lean`,
  `TypedBelow.lean`, `PackageOverrides.lean`). Beside much other work each took 500 to 1200 s, about
  3300 s together, and all other units together about 450 s. A failed test-binary stage
  runs once more alone (`scripts/retry_rule.py`); its pass is `RETRIED`, a counted pass, only when every
  check that failed the first time (its `FAIL:` lines) is timing-bound (`scripts/timing-bound.txt`: in
  the timing stages, a bound through `boundCheck`, `FAIL: time bound exceeded: <name>`) and the first run ended with the "checks failed" status 1 (a crash, a signal or
  the stage's timeout is never retried as a bound), and `FLAKY`, a failure, otherwise; the retry names
  the failed checks, each whole. Splitting the stub suite into stages by selectors was
  rejected: it needs a selector per half and a check that the halves equal the suite.
- **Every entry point is run.** `LeanTests/TestEntryPoints.lean`, a unit of the stub suite, reads the
  sources under `LeanTests/` and fails, by name, on every entry point (a public top-level `def` whose
  last name component is `run` or contains `timing`, taking a check callback and returning `IO Unit`)
  that no main's unit lines reach, directly or through other bodies; its self-test runs the same
  reading over a planted tree. A Lean check was chosen over a Python one (the project's main
  language) and over reading the compiled environment (the mains cannot be imported together, and a
  module no main imports would be invisible). A unit that throws is one failed check
  (`guardUnit`) and the units after it run; a name in `IDEIL_TEST_UNITS` that matches no unit is a
  failed check.
- Scenario numbers are unique (`tests/pty/test_scenarios.py`, with a planted duplicate), except two
  older pairs it lists.

### The gate a change runs before it is merged

`scripts/gate.sh` runs, on a branch with the main line merged in (its logs in `/tmp/<id>-gate`, which
records the gate's pid and start time: a folder whose gate still runs is refused, an older one is moved
aside, never deleted): first the source scan of the proofs' sealed build (step `source-scan`,
`docs/design/proofs-package.md`, "The gate"), which needs no build and ends the gate when it finds a fault,
such as a pin that is missing; the build with warnings as
errors and the executables named; the change's own tests (stub units by name, always with the units
that pin recorded values across themes; shell commands such as a scenario or a hidden GUI flow; the
engine suite's lookup lane); the whole stub suite (step `stub-suite`: its untimed units in four
shards side by side that claim them as they go, as `qa.sh`'s `gui-<k>` stages run them, each under
a home that must stay empty; it fails when a shard fails or the claims leave a unit out, with no
retry, since a shard holds no timing unit); every fast static and documentation stage of `qa.sh --quick` (the
checks and their self-tests, the syncs, `doc-check`, `feature-coverage`, the API pages,
`docs-coverage`); the proofs every time (what decides their result, the walked
modules, the lakefiles, manifests and pins, `.gitattributes`, the toolchain, the trusted base and the
generated files, is most of the tree, so a list of paths that trigger them was dropped as one more thing
that could miss a change), always in a sealed build (`scripts/sealed-build.sh`: a new private directory with the branch's tracked files,
the packages at their pins and a clean environment, so the checkout's `.lake`, where the tests and the
manual build, is never what the check reads). For that reason the proofs run beside the steps that
follow the reach step, and so do the self-tests of the tools, which work in scratch folders of their
own (`beside`, `joined`); the change's own tests and every step that reads a clock have ended by then.
One of these self-tests reads a program of the checkout, `ideil-gui`, which the reach step built and no
later step builds again.
A gate that is told to stop (`kill` of its process, or Ctrl-C) ends every program that its steps started,
and no other (`stop_steps`): it finds them by parent and process group, tells one process from another by
the time it started, sends TERM once, so that the scripts remove their folders, and kills what is left
after 30 seconds. A gate that is itself killed with KILL cannot do this.
The gate's proofs stage is a development check: it runs
in the developer's account beside the unsandboxed tests, which could write its sealed directory, so
only the release (`scripts/release-build.sh`, which runs repository code only in its sandbox before
the sealed build) carries the claim of `docs/design/proofs-package.md`, "The trusted base"; with
`--frames`, the guards of the recorded digests; with `--manual`, the full manual build behind a gate
place (at most two heavy runs at once). Every step runs; the summary names each with ok or FAIL, then
the `qa.sh --quick` stages it did not run, and ends `GATE PASS` or `GATE FAIL`. Its
self-test (stage `gate-selftest`) checks the summary on stand-in steps, that every stage of
`qa.sh` is named in it as run or as left out, and the stub suite's step on a stand-in test program
(a failed shard fails it, and so does a unit that no shard claimed).

**The whole stub suite in every gate.** The change's own stub units alone let a check in another
module stay broken until the next full run: a change to the GUI loop can fail the loop's own check
in `LeanTests/Gui.lean` while every unit the change names passes. The suite
costs about the time of its slowest unit, the verdict oracle (138 s of wall time for the four
shards beside a load of 4 to 6, 268 s of unit time in all; a gate with a warm build otherwise takes
about seven minutes). Running it only when the diff touches the loop, the native layer or the input
path was rejected: a change to the reducer or a view model breaks stub checks as easily, and a list
of paths would need its own upkeep.

### The check of the published tree

`scripts/release-tree.sh <folder>` writes the files of the commit `HEAD` into an empty folder, each
from its blob (`scripts/tree-export.py`: never from the working folder, so no untracked file, and no
attribute, filter or end-of-line conversion of the checkout applies; an attribute that would change a
file fails the export). Every tracked file is published:
the maintainers' working notes and tool state stay on disk under paths `.gitignore` ignores, and the
export refuses a commit that tracks such a path; `release-check.sh --tracked` reports such a path
in the gate. `scripts/release-check.sh <tree>` runs
`scripts/release_check.py`, which reads every file and path and fails on a path under a user's home
folder (other than the placeholder names the tests use), a tool's scratch folder, a working-session
link or id, the working branch's name, a work identifier, a numbered working round, a working log, a
word for a workflow role, a word from a private list, a short work tag (in a Lean file read in its
comments, docstrings, strings and the Verso text after `#doc`, without fenced code blocks and inline
code spans; a lower-case word of two letter-and-digit groups counts in prose too), a path under `docs/`, `scripts/`, `LeanTests/`
or `tests/` that a text file names and the tree does not hold, a file over 1 MiB, and a missing
`README.md`, `LICENSE` or `SECURITY.md`. A hit is accepted only by a row of the tree's
`scripts/release-allow.txt` (`<rule> <path glob> <regular expression>`); a row that accepts nothing
fails the check, so the list cannot go stale. The search patterns are stored in ROT13, so the
checker's own file passes without an exemption. `--tracked` checks the checkout's tracked files as
they would be published; `--selftest` plants one fault per rule.

## Alternatives considered

- **One style checker in Lean.** Rejected: the text rules must run before and without a build, and
  public-ness is not a fact of the text, so each half sits where its facts are.
- **Parsing Lean source for the feature registry.** Rejected for the dump executable, which reads the
  same tables the app dispatches on.
- **Porting the gates' tooling to Lean.** The gates are shell or Python because each must run before
  anything is built or around binaries from outside; each says so in its header, and the purity
  ledger records the reason per file.
- **A shared shell library for the scripts.** Not built: the repeated pieces are one-liners, the
  isolation blocks differ per script, and the pass/fail lines are formats other tools read.
- **The whole stub suite in the gate only when the diff touches the loop, the native layer or the
  input path.** Rejected (see The gate a change runs before it is merged): other changes break stub
  checks as easily, and the suite costs about its slowest unit.

## Measurements

Where a figure below names no machine or no date, it was not recorded.

- Docstring check, peak memory footprint measured with `/usr/bin/time -l`: importing all import
  groups in one process, 13 GB; the parent with one child per group, 13 MB, each child about one
  `import Lean`, 6–10 s for the whole tree.
- Stub suite in one process, on a 24-core machine shared with other runs: 123 s at load average
  10–21 (125 units, 118.9 s in units; the slowest unit 33.3 s). This is the figure behind four
  claimed shards.
- The gate's `stub-suite` step, four claimed shards side by side on an Apple M2 Ultra (24 cores),
  December 2026, load average 4 to 6: 138 s of wall time, 225 untimed units, 268 s in units, the
  slowest unit the verdict oracle (137.9 s), so the wall time is that unit's.

## What is tested and what is proved

- Every gate here has a self-test run as a stage of `scripts/qa.sh`: `feature-coverage.py --selftest`
  (in `feature-coverage`: the run-by-a-runner rule on a planted tree), `retry_rule.py selftest` (in
  `qa-retry-selftest`), `style-check.sh --selftest`,
  `ideil-doc-check --selftest` (in `doc-check`), `purity-doc.py selftest` (in `purity`),
  `brand-check.sh --selftest`, `docs-build.sh --selftest`, `layer-check.sh` (its self-test first),
  `gate.sh --selftest`, `tests/build/par_groups.sh`, `tests/build/qa_first_failures.sh`
  (a retry names the failed checks), `release-check.sh --selftest`.
- `LeanTests/TestEntryPoints.lean` (entry points claimed by a main), `tests/pty/test_scenarios.py`
  (unique scenario numbers).
- Nothing here is proved in `proofs/`; the proofs have their own gate (`proofs-package.md`).

## Known limits

- The style gate fails only under `scripts/style-enforced.txt`; outside it, it reports.
- Bare short identifiers in positions other than those listed are not machine-checked; the checklist
  in `docs/STYLE.md` covers them.
- The purity gate cannot judge whether a comment is right, and does not see functions defined inside
  here-documents or JavaScript strings.
- The feature matrix checks registrations. It cannot establish that a given run selected a
  flow, met its conditions, passed its assertions or tested the stated feature. Shell recognition
  covers the runner conventions above. It does not evaluate general control flow, expansions,
  working directories or command overrides. Review changes to dispatch and the rows' meaning
  against the actual suite results.
- The quick gate's figures and limits are taken from the machine they were measured on; on a much
  slower machine a limit can be reached.
- The release check searches for patterns; a private matter phrased in words not on its lists is not
  found.
