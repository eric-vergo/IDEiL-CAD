# The kernel replay behind "proved" on a generated site

A blueprint site says "Lean statement proved" in its headline, draws a check mark on a node and fills it green
only for Lean declarations that a **kernel replay** checked again while the site was generated: the
declaration and every constant it depends on, in the project, in its dependencies and in Lean's own library,
exported from the loaded compiled modules by a worker process and checked by **two** checkers that ship with
the project's Lean toolchain, `con-leche` and `con-ron`. The replay accepts only when both accept. This note
describes what the replay reaches, why it runs two checkers, how it runs inside bounded time and memory, what
it leaves trusted, and IDEiL's part in it.

The replay is code of the verso-blueprint fork that builds IDEiL's sites, at the revision
`generator/lake-manifest.json` pins (`VersoBlueprint` at `64883f4b`).
Paths written `fork:…` are in that package's sources at that revision, which Lake checks out under
`generator/.lake/packages/VersoBlueprint/`: `fork:src/VersoBlueprint/Stats/RunReplay.lean` holds the two halves
of a replay (`loadModules`, `restingAxioms`, `prepareExport` in the worker; `checkExport`, `parseAnswer`,
`combineRuns` for the checkers), `fork:src/VersoBlueprint/Stats/Comparator.lean` the request and the headline
computed in the loaded environment (`ReplayRequest.run`, `ProjectStats.withKernelReplayAt`), and
`fork:src/VersoBlueprint/Replay.lean` the result and its words (`Informal.Replay`). On IDEiL's side:

- `Ideil/Project/CodeSite.lean`: a site generated from a project's compiled code (`runGenerator`,
  `replayEnv`, `sysrootOf?`, `sysrootEnv`, `replaySeconds`, `cancel`);
- `Ideil/Project/Build.lean`: a written blueprint's build, and what every generator IDEiL starts is given
  (`replayRecordEnv`, `replayCheckerEnv`, `replayRecordName`, `startWith`);
- `Ideil/Project/SiteGenerator.lean`: the generator's progress lines and the build message's clause on the
  replay (`replayPrefix`, `replayNote`, `qualifyReplay`);
- `Ideil/Project/SiteMarks.lean`: what a generated site's Project Stats page says of its marks and of
  sources that changed since the build (`read`, `sourcesChanged`).

Every word a site shows, with the condition behind it, is in the review packet's `docs/proved/SITES.md`
(headline verdicts, the band "Kernel replay", node marks, colours, counts). This note gives the design behind
them.

## The problem

A site is generated from compiled modules (`.olean` files). What they record (a statement, the absence of
`sorry`, a list of axioms) is what Lean's elaborator recorded. A file can keep the kernel from seeing a
declaration (`set_option debug.skipKernelTC true` with `Lean.addDecl`), in the project or in anything it
depends on. A proof that rests on such a constant has no `sorry` and no extra axiom, so the comparison with a
Comparator challenge accepts it. The requirements:

1. A positive statement on a site ("proved", a check mark, a green fill or count) rests on a check of the
   declaration **and of everything it depends on**, wherever that lies: a forged constant in a dependency
   must be found as surely as one in the project.
2. The constants checked are exactly the constants the site reports on: no second lookup of a module by name
   may find another file than the one the comparison and the marks were computed from.
3. The checkers are the toolchain's own programs, not code compiled into the generator, and the mistake of
   one implementation alone is not enough to show "proved".
4. A large project (Mathlib-sized dependencies) gets a verdict or a stated reason within a time limit and
   without exhausting the machine's memory; a replay stopped at a limit is never an acceptance.
5. A site built outside IDEiL (`lake exe vbp build`) says the same as one IDEiL builds.
6. The environment IDEiL was started with cannot choose the programs whose acceptance a site reports.

## The design

### What is reached

The **roots** are the Lean declarations of the site's nodes (`ReplayRequest.targets`) and, when the project
has Comparator challenges, the theorems each headline band judges. From each root the dependencies are followed
through its type and its value (statement and proof; for an inductive type its constructors and recursors), to
the end: the project's modules, its dependencies (Mathlib included) and Lean's own library (`Init`, `Std`,
`Lean`). Nothing is exempt as toolchain: each checker starts from nothing but its own built-in prelude (its
`--help` lists it: the basis blocks `Eq`, `Nat`, `Empty`, `False`, `Quot` and the toolchain's `Bool` and `And`),
so Lean's own library is checked like everything else. A judged theorem's challenge statement is covered
because the comparison requires it to be the identical term of the solution's. Constants that no exported
root depends on are not checked.

### The axiom split

Both checkers decline a whole export that uses `sorryAx` or another axiom outside Lean's standard three
(`propext`, `Classical.choice`, `Quot.sound`): `con-leche --help` says so ("Any USE of the name … DECLINES the
run (exit 2) … Every other non-pinned axiom declines at its own record"), and both do so when run. So the
worker walks the terms under each root for the axioms it rests on (`restingAxioms`; it does not read the axiom
tables that compiled modules record) and splits the roots:

- a root that rests on the standard three at most is **exported** with everything it depends on;
- a root that rests on any other axiom (`sorryAx`, an axiom of the project, the axioms `native_decide` adds) is
  **not exported and not checked** (`Prepared.axioms`): the band lists it under "Declarations not checked",
  its node keeps a mark that is not `✓` (`⚠`, or `A` for the axiom itself), and its tooltip says "not
  checked by the kernel replay: it rests on … (NAME), and a replay checks only what rests on Lean's standard
  three axioms alone".

So a project with one open proof is still checked everywhere else: the export holds every root that can be
checked, and the page lists the others. A judged theorem that rests on such an axiom is not called proved,
also when its challenge's `permitted_axioms` lists the axiom: the checkers cannot check it.

### How it runs

1. **The worker loads, compares and exports.** A worker process reads a request file, loads the compiled
   modules that hold the roots (and, with a challenge, the modules the comparison needs) into one environment by
   the build's search path (`loadModules`), recomputes the headline in that environment (`Headline.computeIn`),
   walks the terms under each root for its axioms, and writes the roots that can be checked, with every
   constant they depend on, to an export file with the Lean toolchain's exporter (`LeanExport`,
   `prepareExport`). It runs with `LEAN_SYSROOT` set to the toolchain the modules are loaded on, and leaves its
   reply in a second file.
2. **Each checker checks the whole export.** `con-leche`, then `con-ron`, each run as `--verified --jobs=N
   FILE` with `N` half the machine's hardware threads, at most 8 and at least 2 (`jobsFor`). Before they run,
   the generator counts the file's declaration records (`exportCensus`: the lines that start a `def`, `thm`,
   `opaque`, `axiom`, `inductive` or `quot` record) and checks that the file is exactly the one the worker
   wrote (its size) and ends with a complete line; an export without a declaration record is not checked.
3. **Each answer is read from the exit status first and the words second** (`parseAnswer`). Status 0 is an
   acceptance only with the checker's line `accepted N declarations` and `N` at least the census's count:
   both checkers accept an empty, metadata-only or cut-off file with status 0, so the status alone says
   nothing. Status 1 is a rejection only with the checker's words of rejection (`invalid: …` from `con-leche`,
   `rejected: …` from `con-ron`); status 1 with an uncaught exception is an error. Status 2 is a decline.
   Status 3 (in `con-ron`'s `--help`: "3 usage/malformed/internal"), any other status, a signal, or a process
   stopped at a limit is no answer.
4. **The verdict of the two** (`combineRuns`): accepted when both accept; **rejected** when one rejects and
   neither accepts (naming the checker, or both); **the checkers disagree** when one accepts and the other
   rejects, a state of its own that counts as a rejection; otherwise no verdict, with the reason (a limit, a
   decline, an error, no answer), naming the checker.

The worker and the checkers run one after the other, each under `nice -n 10`, under one time limit for the
whole replay and a memory limit each; the export has a size limit. Without a worker there is no replay, and
the page says so.

### Why two checkers

`con-leche` is a checker written in Lean, built with the Lean compiler and run on the Lean runtime. `con-ron`
is a checker written in Rust, built with the Rust compiler and run with the memory allocator its `--help`
names. Its `--help` calls it "con-leche's pure checker over an append-only DAG of per-constructor handle
arrays, with con-leche's command line and con-leche's exit codes", and says it compares against con-leche's
own pinned data: it is a second implementation of the same checker design in another language, built with
another compiler and runtime, not a checker of an independent design. What the pair guards against is a fault
of one implementation, its compiler or its runtime (a miscompilation, a memory error, a wrong optimisation, a
fault in a runtime's memory management) letting a bad export through: such a fault would have to strike both
programs the same way. A flaw in the shared design is not guarded against by the second program. Each
checker's `--help` states theorems about its verified mode (that a file declaring a theorem of type `False` is
never accepted in it); the replay runs both in that mode (`--verified`), IDEiL does not check those theorems,
and a site cites them nowhere.

### One environment

Everything a positive statement rests on is taken from the one environment the worker loaded: the comparison
of a judged theorem with its challenge, the axioms under it, and the constants that are exported and checked.
The checkers are given no module name and read no compiled module; they read the export. So they cannot be led
to another file than the one the site reports on.

The loaded environment itself is found by module name on the search path. A loaded module, or the challenge,
whose compiled file exists in more than one directory of the search path could be either file depending on the
order of the path, so the replay then gives no verdict and names the module and the directories
(`duplicateModule?`). Directories are compared by their real paths; a symbolic link to the same file counts
once, a hard link as a second file, and on a file system that ignores case two names that differ only by case
are two candidates for one module.

### What the page says

- **"Lean statement proved"** needs the same statement as the challenge, no `sorry`, only permitted axioms (all
  three from the loaded environment), and an accepted replay that covers the theorem. The line under it says
  what was checked: "Kernel replay: con-leche and con-ron (Lean 4.36.0) each checked this theorem and every
  constant it depends on, in this project, in its dependencies and in Lean's own library, starting from its
  own built-in prelude, and both accepted it (in this run, or in an earlier one for an export identical to
  this build's)." IDEiL generates its sites `--reproducible`, so its pages do not say which of the two it was.
- **A rejection** gives "Not accepted: a kernel checker rejected this build", with the checker (or both) named
  and quoted, in the error colour; **a disagreement** gives "Not accepted: the two kernel checkers disagree on
  this build", naming which accepted and which rejected. One export holds what every exported root depends
  on and a checker names the first declaration it rejects, so what else it would have rejected is not known:
  either stands against every node and the headline.
- **No verdict** (a replay started and stopped: a time or memory limit reached, a checker that declined,
  ended with an error or gave no answer, a checker variable that names no file, the replay's switch set to
  anything but `off`, a module with two compiled files) gives the neutral wording with the reason: "Same Lean
  statement as the challenge; no sorry; permitted axioms: as the compiled files report, with no verdict of a
  kernel replay", and the node mark `◇`. **Nothing replayed** (the project's toolchain ships neither checker,
  the export over its size limit, no worker, the replay switched off) says "…, not replayed by a kernel" with
  the reason, for example "this project's Lean (v4.36.0) ships no con-leche or con-ron". The words of every
  state are in the fork's manual, "What each state says", and its test `BlueprintReplayWording` renders each
  combination. When the worker stopped before it compared anything, a site from code has no headline card but
  "Not compared: the compiled modules were not loaded for the comparison" with the reason.
- **The band "Kernel replay"** on the Project Stats page gives the outcome, each checker's answer ("con-leche
  (Lean 4.36.0) accepted the export (N declaration records)", "con-ron (Lean 4.36.0) rejected the export: …"),
  the number of declarations and constants checked, where the constants come from (this project, each
  dependency by name, Lean's own library), the declarations checked, those left out with the reason, those
  not checked because they rest on an axiom, and what stays trusted.

### Colour follows the replay

Green is a statement. Every success colour of the site's stylesheets is a custom property with two values
(`fork:src/VersoBlueprint/StatusColors.lean`, `successColors`, `replayScopeCss`): the property the stylesheets use
carries a neutral grey and takes its green value only inside an element marked as covered by an accepted replay
(the class `bp_replay_accepted` or the attribute `data-bp-replay-scope="accepted"`; `bp_replay_none` and
`bp_replay_rejected` switch it back). A page, element or custom stylesheet that carries no such mark shows no
green, so a forgotten mark fails towards grey. A node is green when both checkers accepted an export that
holds every Lean declaration of the node; the darker "dependencies too" fill needs the same of every node it
depends on; counts, bars and legends are green only when that holds for every node counted
(`Replay.siteState`). A declaration written in a code block of the blueprint's own text records the module it
was elaborated in; one whose module is not among those replayed, or not known, is not covered.

### The record of accepted exports

An export is not checked twice. The key of an export both checkers accepted is the SHA-256 of the export's
contents and its count of declaration records, together with both checkers, each by its name, the SHA-256 of
its program file and its Lean version. An entry stands for that export and those two programs and nothing
else; the export is written and hashed from the loaded environment on every run, and only the checkers' runs
are saved. Any change to a constant a root depends on changes the export, and any change to either checker's
file changes the key.

The record is never looked for inside the project: a record says that the checkers accepted something, and a
project must not be able to bring such a statement with it. `vbp build` outside IDEiL keeps it in the user's
cache directory (`verso-blueprint/kernel-replay-checkers.json`, a file of its own beside the one-checker
record of older generators). IDEiL names the file in the generator's environment
(`VERSO_BLUEPRINT_KERNEL_REPLAY_RECORD`, `Build.replayRecordName`): beside the generated site for a site from
code (`CodeSite.replayEnv`, in the auto-blueprint's cache folder), and in IDEiL's blueprint cache for a written
blueprint (`Build.replayRecordEnv`), with an empty value (no record) when that cache is off; a value in IDEiL's
own environment is not used. So generating a site writes nothing into the project.

### Finding the checkers and the worker

The generator looks for `con-leche` and `con-ron` in `LEAN_SYSROOT`'s `bin` and beside the running program; no
toolchain is looked up by name on the `PATH`. Lake sets `LEAN_SYSROOT` for `vbp build`; for a site from code
IDEiL passes the project's own Lean installation (`CodeSite.sysrootOf?`, the project's toolchain under elan),
and when that is not installed it passes none, removing an inherited one (`CodeSite.sysrootEnv`), so the
replay finds no checker rather than another installation's. Nothing is asked of elan. The page names the
programs that ran, with their Lean version and the first digits of each program file's SHA-256.

The generator also reads `VERSO_BLUEPRINT_CON_LECHE` and `VERSO_BLUEPRINT_CON_RON` (another program in place of
each checker) and `VERSO_BLUEPRINT_KERNEL_CHECKER` (`off` switches the replay off; any other value gives no
verdict and says that the checkers are named by the two variables). **IDEiL's product removes all three from
the environment of every generator it starts** (`Build.replayCheckerEnv`, used by `CodeSite.replayEnv` and
`Build.replayRecordEnv`): a variable set in the environment IDEiL was started with (`launchctl setenv`, a
shell profile) cannot choose the programs whose acceptance a site reports. In the test build each takes the
value of a test hook (`IDEIL_SITE_CON_LECHE`, `IDEIL_SITE_CON_RON`, `IDEIL_SITE_KERNEL_CHECKER`,
`Ideil.Rt.TestHooks`), which the replay flow uses for its stand-in checkers. The other replay variables (the
time, memory and export limits) are passed through: a limit can only stop a replay, never make it accept.

The generator of a written blueprint runs under `lean --run` with the project's modules already loaded, and
loading them again in the same process would hold a second copy of each in memory. So the loading and the
export happen in a process of their own. `vbp build` names itself as the worker (`--kernel-replay-with`); a
compiled generator is its own worker. IDEiL's bundled generator is a library that the shared-runtime launcher
`ideil-engine-rt` loads, so IDEiL names the worker with the launcher's paths followed by the library's
(`VERSO_BLUEPRINT_KERNEL_REPLAY_WORKER`, one per line; `CodeSite.replayEnv`).

### Limits

| Limit | Default | Set by |
|---|---|---|
| time of the whole replay (worker and both checkers) | 900 s in the generator; for a site IDEiL generates from code, the generator's limit less two minutes: 780 s with the default 900 s (`CodeSite.replaySeconds`, `IDEIL_CODE_SITE_TIMEOUT_MS`), so a replay that does not finish leaves time to write a site that says so | `VERSO_BLUEPRINT_KERNEL_REPLAY_SECONDS` |
| memory of the worker, and of each checker | a quarter of the machine's physical memory each (4 GiB when it cannot be read), sampled every 500 ms: the physical footprint on macOS, the anonymous and swapped memory on Linux, the resident size elsewhere | `VERSO_BLUEPRINT_KERNEL_REPLAY_MEMORY_MB` (`0`: none) |
| size of the export | 4 GiB | `VERSO_BLUEPRINT_KERNEL_REPLAY_EXPORT_MB` (`0`: none) |
| what a process writes | 1 MiB per stream is kept; the rest is read and dropped | |

Stopped at a limit, the outcome is no verdict with the limit named ("the replay was stopped: … went over its
memory limit of N MiB", "… did not finish within N s"). IDEiL starts the generator in a process group of its
own (`SpawnArgs.ownGroup`), which also holds the worker and the checkers, so all of them end at IDEiL's time
limit, at Build: Cancel (`CodeSite.cancel`) and when IDEiL ends. While a site from code is generated the
message line shows each of the generator's replay lines ("checking 59,247 constants (381 MiB, 57,135
declaration records) with con-leche", "con-leche ran for 11 s, at most 461 MiB of memory", the same for
`con-ron`, "accepted by both checkers, 59,247 constants"), and the build message ends with the last of them
(`SiteGenerator.replayNote`). An acceptance is of the export of the compiled build: when the generated
site's Project Stats page says that a source changed since that build or is not known to match it (its
start tags: the band's list of such modules, `bp_stats_replay_source_changed`, or the summary's
`data-bp-replay-sources`; `Ideil.UI.SiteMarks.sourcesChanged`), a last line in the bare form is said as
the site says it: "both checkers accepted the compiled build (N constants), not the sources: they changed
since that build or are not known to match it; build it again after an edit"
(`SiteGenerator.qualifyReplay`). A generator that qualifies its own line is quoted as it wrote it. Either
qualified form comes with a short form that says the qualification first (`SiteGenerator.replayShort?`,
`CodeSite.generatedMessage`), which the message line and the toast show where the message does not fit
(`proved-and-marks.md`, "A message cut to its rows").

## Alternatives considered

- **One checker** (the toolchain's `leanchecker`, Lean's C++ kernel). One program's acceptance would carry
  "proved" alone, and `leanchecker --from-export` accepts an export that declares and uses an axiom, so the
  axioms had to be shown beside an acceptance. Rejected for two implementations that both have to accept and
  that decline what rests on another axiom, so that an acceptance covers only what rests on the standard
  three.
- **Exporting every root, axioms included**, and reporting the decline. One open proof would then leave the
  whole project unchecked. Rejected for the axiom split: the roots that can be checked are, and the others are
  listed as not checked.
- **Trusting the exit status.** Both checkers accept an empty, metadata-only or cut-off file with status 0.
  Rejected: an acceptance needs the checker's count of accepted declaration records to reach the census's.
- **Letting the environment name the checkers in the product.** It is the generator's interface, and useful
  for a test; but whatever sets IDEiL's environment could then make a site show "proved" on a stand-in's word.
  Rejected: the product removes the variables, the test build takes them from test hooks.
- **Replaying each project module on top of its imports** (a checker per module). It keeps a changed module
  cheap to re-check, but it never checks a dependency's constants, and a verdict would rest on two mechanisms
  and a link between them: that the files the per-module checker resolves by name are the files the comparison
  was made from. Rejected for one export of what is reached, checked from nothing but each checker's prelude:
  one mechanism, no name resolved to a file by a checker, one sentence of claim. Its price: any change to a
  reached constant changes the export, so all of it is checked again.
- **A replayer compiled into the generator.** The trusted checker would then be code compiled with the
  generator, not the toolchain's programs.
- **Loading the modules again in the generator's own process** when no worker is named. Rejected: a generator
  without a worker gives no verdict and says so.
- **Running the replay in IDEiL rather than in the generator.** A site built with `vbp build` outside IDEiL would
  then say something else than the same site built in IDEiL.
- **Keeping "proved" with a stronger footnote.** A badge is read before its footnote.
- **A 64-bit hash for the record** (Lean's `Hashable`). An export must not be taken for another, so the record
  uses SHA-256.
- **For colour**: a page-wide marker read with the CSS `:has()` selector (a node inside an accepted page could not
  be told apart, and a browser without `:has()` would keep the green); recomputing the graph's statuses with the
  replay as a condition (the statuses are also the site's query data and its counts, which say what the
  compiled files report); a separate bar segment for "without sorry, not replayed" (more to read; the uncovered
  nodes are listed on the Project Stats page instead).
- **Green per node on a partly rejected project.** A checker names the first declaration it rejects, so which
  other declarations are sound is not known. Rejected: a rejection stands against every node.

## Measurements

Apple M2 Ultra, 64 GiB, 24 cores (so `--jobs=8` for each checker), Lean 4.35.0, November 2026. Times and peaks
are the generator's own progress lines (memory sampled twice a second).

Load averages of 7 to 24 from other work on the machine during these runs.

| Project | Roots | Constants (declaration records) | Export | Worker | `con-leche` | `con-ron` | Site build, first / unchanged |
|---|---|---|---|---|---|---|---|
| Rokicki's constant (`vbp build`) | 82 and the judged theorem | 59,247 (57,135) | 381 MiB | 32 s, 1,055 MiB | 11 s, 461 MiB | 6 s, 717 MiB | 213 s (VersoBlueprint rebuilt at the new pin) / 152 s (worker 51 s, checkers skipped: "an identical export (381 MiB) was accepted by both checkers before") |
| Rokicki's constant (site from code: `ideil-engine --code-site` with the bundled generator) | 87 | 59,263 | | | | | 117 s for the whole generation (extraction, replay, site) |
| `tests/fixtures/replay-states` (site from code, `ideil-engine --code-site` with the bundled generator) | 5 | 91 (5 of the project, 86 of Lean's own library) | | | | | 4.6 s for the whole generation |

Every state of the replay flow generates and reads its site in 10 to 14 s, the page view included, at a
load average under 12. The other projects measured with the one-checker replay (the example port,
Noperthedron, a copy of the Prime Number Theorem project) were not measured again: their test copies on this
machine are damaged or not built.

## What is tested and what is proved

- `tests/gui/app-flows.sh` flow `replay`: copies of `tests/fixtures/replay-states`, built with IDEiL's toolchain's
  own Lake, each trusted and its site generated from code, read back in a hidden web view (the flow is skipped
  when no site generator with the two-checker replay is found, or the toolchain ships no checker). The states:
  an honest solution (proved, the check mark, green); the forged solution (rejected by both checkers, each
  named, with their messages); the forged one with a stand-in `con-ron` that gives no answer (rejected by
  `con-leche` alone); the honest one with a stand-in `con-ron` that rejects (the checkers disagree), declines
  (no verdict), or says it accepted fewer declaration records than the export holds (no answer); a
  `con-ron` variable that names no file, and the replay's switch set to `leanchecker` (no verdict, the setting
  named); a toolchain without the two checkers (nothing replayed, the Lean version named); a mixed project (a
  `sorry`, a theorem that uses it and one on an axiom of the project are not checked, the rest is, and the
  site's counts stay grey); a challenge edited after the build (IDEiL builds it again: "Lean statement
  differs"); a judged name that the challenge declares as a definition (the generator's layout rule C3 refuses the
  generation, and IDEiL's message line names the rule; the verdict "Not a theorem in the challenge" stays in the
  fork's vocabulary for a name its source check passes); a
  replay that gets no time (nothing loaded, nothing compared, with the reason); a solution resting on a forged
  constant of a dependency (rejected, naming the dependency's constant); and the forged solution beside a
  harmless compiled file of the same module name in a dependency's build folder (no verdict, not compared);
  and, without a page view, the product's engine (`ideil-engine --code-site`, the bundled generator) on the
  honest solution while its environment names accepting stand-ins for both checkers and switches the replay
  off: the site still says proved, by the real pair (`productenv`). Without the real pair's acceptance nothing is written to the record. Flows `codesite` and `stats` read the
  pages.
- `LeanTests/SiteGenerator.lean`: the record beside the site, the worker named with the launcher's paths, no
  checker variable and no inherited `LEAN_SYSROOT` reaching the generator, a test hook's stand-in reaching it
  in the test build only, a blueprint build's record in IDEiL's cache or none; the replay's lines and its
  clause in the build message; Build: Cancel ends the generator and the processes it started.
- `LeanTests/ProductBuild.lean`: the product passes no checker variable, whatever the environment.
- `LeanTests/CodeSiteUi.lean`: the replay's lines on the message line while a site from code is generated, and
  Build: Cancel.
- The fork carries its own tests of the replay (worker, census, every answer a checker can give from
  stand-ins, the record, limits, verdicts, the mixed fixture), run in the fork's repository.

No theorem of `proofs/` covers the replay.

## Known limits

1. **Constants that no exported declaration and no judged theorem depends on are not checked**, in the project
   or outside it; a declaration that rests on an axiom outside the standard three is not checked at all; and
   nothing is checked where the band says "Not replayed".
2. **The export is trusted to be the loaded modules.** The generator writes it with the toolchain's exporter;
   nothing reads it back against the environment. Both checkers read the same file, so a fault of the
   exporter is not one the second checker guards against.
3. **The two checkers share their design** (`con-ron` implements `con-leche`'s checker and reads its pinned
   data), so a flaw in that design is not caught by running both. Their `--help` texts state theorems about
   their verified mode, which IDEiL does not check.
4. **The compiled modules are trusted to be an honest build of the sources shown.** The replay checks the
   `.olean` files; the step from source text to compiled module is Lean's elaborator, run by the project's own
   build. The headline shows the challenge's source statement, and its verdict is about the compiled challenge
   and solution and everything they rest on, so the fork holds the **import closure** to its sources: the
   challenge module and the project modules it imports, then the solution module and the project modules it
   imports, directly or not, are each compared with Lake's build record of their compiled module
   (`<module>.trace`; `sourcesUnavailable?` in `fork:src/VersoBlueprint/Stats/Comparator.lean`). One that
   changed since the build, or whose build record does not say which source was compiled, leaves the
   challenge not compared, and the headline names it ("Not compared: a module the proof uses changed since
   the build (M in F); build it again after an edit."): a library lemma the proof uses that was turned into
   `sorry` after the build is not hidden behind a verdict about the compiled one. The check runs when the
   headline is computed and once more just before the pages are written. A node's `◌` follows the same
   closure: a module that imports a changed project module gets `◌` with the module named ("Lean proof: Comparator.Main.Solution (Comparator/Main/Solution.lean) imports
   Demo.Basic in Demo/Basic.lean, which changed since the build"). The closure reads the imports from sources known to be the text
   that was compiled and stops at a changed module; it does not follow the modules of other packages and of
   Lean. For a site from code IDEiL asks Lake about these before it generates (`docs/design/blueprint.md`,
   "What is up to date"). A package by path is the user's own source, as the project is: an edit there that
   is not built puts the site out of date, and in a site made then no declaration that rests on it is called
   proved, the headlines are not compared, and the page and the message give the reason and the command
   (`lake build M`). A git package is held to its build in the same way. In a written blueprint's own
   `vbp build` these modules are built with the site. For a site from code IDEiL also builds the challenge from its current source before
   generating (`CodeSite.buildChallenges`) and asks for a check of the site when a challenge's source is saved
   (`CodeSiteView.challengeSrcs`).
5. **The checkers are the project toolchain's**, found in its installation under elan (`ELAN_HOME`, which the
   environment decides, as it decides IDEiL's own toolchain: `docs/SECURITY.md`, S-12); IDEiL pins neither of
   them for a site. The page names each program with its Lean version and the first digits of its file's
   SHA-256.
6. **Code that a build runs with the user's rights can write the record**, as it can write the site: building
   a project is trusting its build.
7. **A memory limit sampled twice a second can be overshot between two samples**; it stops a process that keeps
   growing.
8. **One rejection stands against the whole site**, also against nodes that do not depend on the rejected
   constant.
9. **The export is written and hashed again on every build**, also when the record then saves the checkers'
   runs.
10. **A replay says nothing about what a statement means**, nor about a release a site was ported from (another
    Lean, another Mathlib): the site reports on the build it was generated from.
11. **A written blueprint is built by the project's own pinned VersoBlueprint**; it has this replay only when
    that pin is at a revision that carries it, and the environment IDEiL gives that generator holds no checker
    variable either way.
