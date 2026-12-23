# The generated site: its wording, its counts and its headline

The pictures and the words quoted from them (`MATRIX.md`) are of a build on Lean 4.36.0.

IDEiL can show a project's blueprint site: either the project's own Verso blueprint, or a site IDEiL
generates from the compiled code of a project that has none ("Blueprint: Open" on such a project). The two are
built differently. A site IDEiL generates is built by the bundled generator (`fork:` below, the project's fork of
verso-blueprint) at the revision `generator/lake-manifest.json` pins
(`13fc95c2`). A written blueprint is built by whatever VersoBlueprint the project
pins (`MATRIX.md` names it per row), and **the two-checker statement below holds only for the fork at the pinned
revision**: for any other generator IDEiL reads the site's own record of it and shows a frame line
("Whose rules the site's marks follow", below). The fork's changes are meant for upstream. The site reads everything from the compiled modules of one build, and
**while it is generated the generator runs a kernel replay of what the site's declarations depend on**: the
declarations of its nodes and the theorems its headline judges, each with every constant it depends on, in
the project, in its dependencies and in Lean's own library, exported in one file and checked by **two**
checkers that ship with the project's Lean toolchain, `con-leche` and `con-ron`, each starting from its own
built-in prelude, in a worker process with bounded time and memory ("The kernel replay" below). A site says
"proved", draws a check mark and uses its success colour only for what that replay covers and **both**
checkers accepted; a declaration that rests on an axiom outside Lean's standard three is not checked at all. The design is `docs/design/site-kernel-replay.md`.

The pages that carry the words are: the front page; the chapter pages (one card per node: the informal
statement, if any, beside the Lean code); the dependency graph with its node view; the Blueprint Summary; and
the Project Stats page ("Headline result", "Kernel replay", "How far along", "Does it build", "What the Lean
code rests on", "What this page reports, and what it does not"). Pictures: `MATRIX.md`. In the quotations below, words
in capitals stand for what a page fills in: ONE and OTHER for the two checkers, each with its version (`con-ron
(Lean 4.36.0)`), NAME for an axiom, REASON for a reason.

## The headline (Project Stats)

A project with Comparator challenges gets one headline band per challenge (`ProjectStats.challenges`, each band
titled by its challenge's name), with a card per judged theorem; without a challenge the card reads "No
headline result: a Comparator challenge (a module that states the main theorems with sorry, and a solution
module that proves them) would add one here." A challenge is a folder `Comparator/<Name>/` with `Challenge.lean`,
`Solution.lean` and `comparator.json`, the one layout the generator accepts (the fork manual's chapter
"Comparator challenges" has its rules; a project off it fails generation, and the single-challenge layout
`Comparator/Challenge.lean` with a `comparator.json` at the root is off it). Each band is judged on its own: one
challenge can be proved while another is not compared. The site also has a "Comparator" index page and one page
per challenge (`Comparator/<Name>/`: the band exactly as Project Stats shows it, both files in full, the
`comparator.json`, links to Project Stats and to the challenge's neighbourhood in the graph, "What this means",
the repository links), drawn from the same statistics, so the words and verdicts are those of the band.

**What it computes** (`fork:src/VersoBlueprint/Stats/Comparator.lean` `Headline.compute`):

1. Find the challenge configuration, for each challenge: the `comparator.json` in its folder (`challenge_module`,
   `solution_module`, `theorem_names`, `definition_names`, `permitted_axioms`; the rules for the file are in the fork manual's chapter "Comparator challenges"),
   naming the modules `Comparator.<Name>.Challenge` and `Comparator.<Name>.Solution`.
2. Read the challenge's compiled module (`.olean`) **without importing it** (the two modules declare the same
   names). If it is not there: "Not compared: the challenge module has not been built (REASON)." with the
   build's reason. If its theorems' name ranges do not spell their names in the current source (`matchesSource`):
   "Not compared: the compiled challenge module does not match its source; build it again after an edit."
3. Check that the generator's environment imports everything the challenge imports and the solution module.
4. For each judged theorem: the solution's constant of that name must be the same kind with the same universe
   parameters and type; every declaration of the challenge module that this type reaches must be the
   identical term in the solution (a definition hole and another judged theorem only by type)
   (`firstDifference`). The axioms of the solution's theorem must not contain `sorryAx`, and none may be
   outside the permitted list (`axiomsNotAllowed`).
5. The conditions of step 4 are `HeadlineTheorem.conditionsMet`.
6. With a kernel replay, steps 2 to 5 are made **again in the environment the replay exports from**
   (`ReplayRequest.run`, `Headline.computeIn`), and that headline replaces the one captured with the site's
   data. Its axioms are found by walking the terms of that environment (`restingAxioms`,
   `Headline.withWalkedAxioms`), not read from the axiom tables that compiled modules record.
7. The verdict (`fork:src/VersoBlueprint/Commands/Stats.lean` `headlineVerdict`, `headlineStanding`) joins the
   conditions with what the replay established for the judged theorem (`Replay.provedStanding`): the replay
   checked it with everything it depends on, and found no axiom under it that the challenge does not permit.

| Verdict token | Words | When |
|---|---|---|
| `proved` | "Lean statement proved" | the conditions hold **and** the replay accepted an export that holds the theorem with every constant it depends on, and found no axiom under it outside the permitted list |
| `rejected` | "Not accepted: a kernel checker rejected this build" (one or both checkers rejected and neither accepted), or "Not accepted: the two kernel checkers disagree on this build" (one accepted and the other rejected; counted as a rejection) | the conditions hold and the replay rejected the export, or the two checkers disagree |
| `not-replayed` | "Same Lean statement as the challenge; no sorry; permitted axioms: as the compiled files report, with no verdict of a kernel replay" (a replay was started and stopped, at a limit or on an error), or "…, not replayed by a kernel" (no replay ran, it was switched off, no checker was found, the export went over its limit before the checker ran, or the replay accepted the build without covering the theorem) | the conditions hold and no replay gave a verdict that covers the theorem |
| `axioms` | "Same Lean statement as the challenge; not checked by the kernel replay: it rests on an axiom outside Lean's standard three (NAME), and a replay checks only what rests on the standard three alone, so it is not shown as proved" | the conditions hold as the compiled files report, and the replay found under the theorem an axiom outside the standard three: the theorem is not exported and not checked, also when the challenge permits the axiom |
| `sorry` | "Same Lean statement as the challenge; the proof uses sorry" | |
| `axioms` | "Same Lean statement as the challenge; the proof rests on an axiom the challenge does not permit (NAME)" or "… an axiom outside Lean's standard three (NAME)" | |
| `open` | "Same Lean statement as the challenge; not proved" | |
| `differs` | "Lean statement differs from the challenge: WHY (DECLARATION)" | |
| `not-theorem` | "Not a theorem in the challenge: the challenge declares a definition; only a theorem is judged as proved" | a judged name that the challenge declares as a definition |
| `missing`, `hole`, `not-compared` | "Not in the solution", "Definition hole", "Not compared" | |

A theorem that does not meet the conditions keeps its own verdict in every replay state, without a line under
it. Under a verdict that rests on the conditions stands one line (`replayNoteText`): "Kernel replay:
con-leche and con-ron (Lean 4.36.0) each checked this theorem and every constant it depends on, in this
project, in its dependencies and in Lean's own library, starting from its own built-in prelude, and both
accepted it." (when the record answered: "(in an earlier run, for an export identical to this build's)"; on a
reproducible build, which is how IDEiL generates its sites, "(in this run, or in an earlier one for an export
identical to this build's)") / "Kernel replay: con-leche (Lean 4.36.0) and con-ron (Lean 4.36.0) rejected this
build: MESSAGE. The replay covers the whole build, and a checker stops at the first declaration it rejects, so a
rejection stands against every theorem judged on this site, also one whose proof does not use the rejected
declaration." (error colour; for a disagreement "the two checkers disagree on this build: ONE accepted it and
OTHER rejected it" and the rejecting checker's words, then the same sentence) / "No kernel replay: REASON." / "No verdict of a kernel
replay: REASON." / "Kernel replay: not checked: it rests on an axiom outside Lean's standard three (NAME), and
a replay checks only what rests on the standard three alone." Under the cards (`headlineMethodText`):
"Comparator challenge X, solution Y. Compared by this site's generator from the compiled modules of this build,
which it does not rebuild in a sandbox as lake comparator does. The comparison runs no kernel: a verdict says
"proved" only when a kernel replay accepted the theorem with everything it depends on." (not shown when
nothing was compared). The card's order: the verdict; the node link ("Its node on this site" on a site
generated from code, "This site's Theorem N" on a written blueprint); the replay line; "Lean statement, from
the challenge" (the statement's text from the challenge's **source**); "Axioms of the solution's proof" with "no
axioms" or "the standard axioms of Lean's logic only" beside "Lean statement proved", and beside any other verdict
"Axioms of the solution's proof, as the build reports them, not confirmed by the kernel checkers" with "none
reported" or "only the standard axioms of Lean's logic reported" (`axiomsCaption`, `axiomsNoteText`); the
docstring under "Docstring in the challenge (not checked against the Lean statement)"; the author's claim, if
any; below the cards "Definitions of the challenge: X (same in the solution)".

When the compiled modules could not be loaded for the replay (a module name with two compiled files, the
worker stopped at a limit), a site generated from code has no card: "Not compared: the compiled modules were
not loaded for the comparison (REASON)." A band also reads "Not compared" when a module the comparison rests
on is not known to match the build (`sourcesUnavailable?`): the challenge module and the project modules it
imports, then the solution module and the project modules it imports, directly or not, must each be the text
that was compiled, by Lake's build record. Otherwise the headline is "Not compared: a module the proof uses
changed since the build (M in F); build it again after an edit.", "Not compared: a module the proof uses is not
known to match the build (M in F: WHY).", or, for a module the challenge imports, "Not compared: the compiled
challenge module does not match its source (it imports M in F, which changed since the build); …". Modules of
the project's dependencies and of Lean are not followed. The check is made when the headline is computed and
once more just before the pages are written (`withHeadlineSourcesNow`), so an edit while the site is generated
takes the verdict back too. IDEiL's flow `replay`, state `importchanged`, edits a library lemma the solution
uses after the build and requires this headline, `◌` on every node and no positive mark. A written blueprint keeps the comparison captured when its
generator was compiled, with the neutral verdict.

## The kernel replay

`fork:src/VersoBlueprint/Stats/RunReplay.lean` (`loadModules`, `restingAxioms`, `prepareExport`, `checkExport`,
`duplicateModule?`), `fork:src/VersoBlueprint/Stats/Comparator.lean` (`ReplayRequest.run`,
`ProjectStats.withKernelReplayAt`); the words in `fork:src/VersoBlueprint/Replay.lean`.

- **What is checked.** The roots are the Lean declarations of the site's nodes and the theorems the headline
  judges. Each root is checked together with every constant it depends on: through its type and its value
  (statement and proof; for an inductive type its constructors and recursors), to the end, wherever that leads:
  the project's modules, its dependencies (Mathlib included), and Lean's own library (`Init`, `Std`, `Lean`).
  **Nothing is exempt as toolchain.** Constants that no root depends on are not checked.
- **How.** A worker process loads the compiled modules into one environment, takes the roots from it and
  writes them, with everything they depend on, to a file in the export format of the Lean toolchain, using the
  toolchain's own exporter (`LeanExport`, the code of `leanexport`). Then `con-leche` and `con-ron` each check
  the whole file (`--verified --jobs=N FILE`, `N` half the machine's hardware threads, at most 8, at least 2),
  each starting from its own built-in prelude (its `--help` lists it: `Eq`, `Nat`, `Empty`, `False`, `Quot`,
  `Bool`, `And`), and not from an empty environment. An answer is read from the exit status first and the
  words second: status 0 is an acceptance only with the checker's line "accepted N declarations" and `N` at
  least the number of declaration records the generator counted in the file (both checkers accept an empty or
  cut-off file with status 0); status 1 is a rejection only with "invalid: …" (`con-leche`) or "rejected: …"
  (`con-ron`); status 2 is a decline; status 3, any other status, a signal or a limit is no answer. **The replay
  accepts only when both accept.** One rejects and neither accepts: **rejected**. One accepts and the other
  rejects: **the checkers disagree**, which counts as a rejection.
- **Two checkers.** `con-leche` is written in Lean and built with the Lean compiler and runtime; `con-ron` is
  written in Rust and built with the Rust compiler and the memory allocator its `--help` names. Its `--help`
  calls it "con-leche's pure checker over an append-only DAG … with con-leche's command line and con-leche's
  exit codes", and it uses con-leche's pinned data: **a second implementation of the same design** in another
  language, compiler and runtime, not a checker of an independent design. The pair guards against a fault of one
  implementation, its compiler or its runtime letting a bad export through; it does not guard against a flaw of
  the shared design. Their `--help` texts state theorems about their verified mode; IDEiL does not check them
  and a site cites them nowhere.
- **One environment.** The comparison with the challenge, the axioms and the exported constants come from the
  same loaded modules ("The headline", step 6). The checker is given no module name and reads no compiled
  module, so it cannot be led to another file than the one the site reports on.
- **A module name with two files.** The environment is loaded by module name. A loaded module, or the
  challenge, whose compiled file is in more than one directory of the search path gives no verdict, in either
  order of the path: "module M has a compiled file in more than one directory of the search path (DIRS), so
  which of them a build means depends on the order of the path". Directories are compared by their real
  paths: a symbolic link to the same file counts once; a hard link counts as a second file; on a file system
  that ignores case, two names that differ by case are two files for one module.
- **Axioms.** Both checkers decline an export that uses `sorryAx` or any axiom outside `propext`,
  `Classical.choice` and `Quot.sound`. So the worker walks the terms under each root for the axioms they rest on
  (`restingAxioms`) and splits the roots: a root that rests on the standard three at most is exported with
  everything it depends on; a root that rests on another axiom (`sorry`, an axiom of the project, the axioms
  `native_decide` adds) is **not exported and not checked**. The band lists it under "Declarations not checked:
  each rests on an axiom outside Lean's standard three, as the replay found by walking the terms"; its node mark
  is `⚠` (`A` for an axiom node), not `✓`. The rest of the project is exported and checked. A judged theorem
  that rests on such an axiom is never shown as proved, also when the challenge permits the axiom.
- **The worker.** The generator of a written blueprint runs under `lean --run` with the project's modules
  loaded, and a second copy of a compiled module in one process is read into memory again. So the loading and
  the export happen in a process of their own: `vbp`, which `vbp build` names to the generator
  (`--kernel-replay-with`); for IDEiL's bundled generator, the shared-runtime launcher with its paths, which
  IDEiL names (`VERSO_BLUEPRINT_KERNEL_REPLAY_WORKER`, `Ideil/Project/CodeSite.lean` `replayEnv`). A generator
  without a worker gives no verdict and says so.
- **Which checkers run.** `con-leche` and `con-ron` are looked for in `LEAN_SYSROOT`'s `bin` and beside the
  running program; no toolchain is looked up by name on the `PATH`. Lake sets `LEAN_SYSROOT` for `vbp build`;
  for a site from code IDEiL passes the project's own Lean installation (`CodeSite.sysrootOf?`, `runGenerator`)
  and, when it is not installed, removes an inherited one (`CodeSite.sysrootEnv`), so the replay finds no checker
  rather than another installation's. So the site's checkers are the **project toolchain's** programs, and
  IDEiL's checker pins (`Ideil/Kernel/CheckerPins.lean`, which hold for the editor's re-check) are not applied
  to them (`OPEN-CHOICES.md`, item 9). The page names each program with its Lean version and the first digits
  of its file's SHA-256. A toolchain that ships neither gives nothing replayed: "this project's Lean (v4.36.0)
  ships no con-leche or con-ron". The generator also reads `VERSO_BLUEPRINT_CON_LECHE`,
  `VERSO_BLUEPRINT_CON_RON` (another program in place of a checker) and `VERSO_BLUEPRINT_KERNEL_CHECKER` (`off`
  switches the replay off; anything else gives no verdict and says that the checkers are named by the two
  variables). **IDEiL's product removes all three from the environment of every generator it starts**
  (`Build.replayCheckerEnv`), so the environment IDEiL was started with cannot choose the programs whose
  acceptance a site reports; the test build takes them from test hooks (`IDEIL_SITE_CON_LECHE`,
  `IDEIL_SITE_CON_RON`, `IDEIL_SITE_KERNEL_CHECKER`), which the flow `replay` uses for its stand-in checkers
  (`LeanTests/ProductBuild.lean`, `LeanTests/SiteGenerator.lean`).
- **The record.** The key of an accepted export is the SHA-256 of the export's contents and its count of
  declaration records, with both checkers, each by its name, the SHA-256 of its program file and its Lean
  version. An entry stands for that export and those two programs and nothing else; the export is written and
  hashed from the loaded environment on every build, and only the checkers' runs are saved. The record is never
  read from the project: `vbp build` keeps it in the user's cache directory
  (`verso-blueprint/kernel-replay-checkers.json`), IDEiL names the file `kernel-replay-checkers.json` beside the
  generated site (a site from code, `replayEnv`) and in its blueprint cache (a written blueprint,
  `Ideil/Project/Build.lean` `replayRecordEnv`, `Build.replayRecordName`); a record path in IDEiL's own
  environment is not used. So "accepted" can mean that both accepted an export identical to this build's in an earlier run; the
  line under the verdict says so (a reproducible build says "in this run, or in an earlier one").
- **The band "Kernel replay"** on the Project Stats page (`Replay.Result.summary`): "Accepted: con-leche and
  con-ron (Lean 4.36.0) each checked N declarations and everything they depend on, C constants in all (A of this
  project, B of Mathlib, … and D of Lean's own library (Init)), starting from its own built-in prelude, and
  both accepted them." (from the record: "Accepted: … both accepted an export identical to this build's in an
  earlier run: …"; reproducible: "… both accepted this build's export, in this run or, for an identical export,
  in an earlier one: …") / "Rejected: con-ron (Lean 4.36.0) rejected this build (the export of this site's
  declarations and what they depend on). Nothing on this site counts as checked by a kernel." / "Rejected: the
  two checkers disagree on this build: ONE accepted it and OTHER rejected it. Nothing on this site counts as checked
  by a kernel." / "No verdict of a kernel replay: REASON. The marks on this site say what the compiled files
  report." / "Not replayed by a kernel: REASON. The marks on this site say what the compiled files report."
  An acceptance is of the compiled build's export. When a project module the site's marks or a headline rest on
  changed since the build, or is not known to be the text that was compiled (`fork:` `ProjectStats.buildSources`,
  `replaySummaryText`), the band does not begin "Accepted:", has no check mark and is never in the success
  colour: "Accepted for the compiled build, not for the sources shown: con-leche and con-ron (Lean 4.36.0) each
  checked … and both accepted them. The sources changed since that build (M in F); build it again after an
  edit." / "Accepted for the compiled build, which is not known to match the sources shown: … The sources shown
  are not known to be the text that was compiled (M in F, which is not known to match the build: WHY); build it
  again to compare them." (at most three modules, or challenges not compared for that reason, then "and N
  more"); its element has the class `bp_stats_replay_changed` with the mark `◌` in place of
  `bp_stats_replay_accepted`, `data-bp-replay="changed"` and `data-bp-replay-sources` (`changed` or
  `unknown`), and the declarations are listed as "Declarations checked in the compiled build, each with
  everything it depends on". The generator's last line about the replay says the same ("both checkers accepted
  the compiled build (N constants), not the sources: they changed since that build (…); build it again after an
  edit"), and IDEiL's build message quotes it; given an older generator's bare "accepted by both checkers"
  beside such a page (its band's list of changed modules, `bp_stats_replay_source_changed`, or the attributes
  above), IDEiL says "both checkers accepted the compiled build (N constants), not the sources: they changed
  since that build or are not known to match it; build it again after an edit" (`SiteGenerator.qualifyReplay`).
  Where the message does not fit its rows, the message line and the notification show its short form, the
  qualification first ("kernel replay: sources changed since the build — only the compiled build was accepted
  (N constants)", `SiteGenerator.replayShort?`), never a cut that ends before the qualification.
  Below it each checker's answer: "con-leche (Lean 4.36.0) accepted the export (57,090 declaration records) (14
  s, at most 606 MiB of memory); its file's SHA-256 begins 58dec62973c7", "con-ron (Lean 4.36.0) rejected the
  export: …"; on a reproducible build, which is how IDEiL generates its sites, without the count, the time and
  the memory ("con-leche (Lean 4.36.0) accepted the export; its file's SHA-256 begins 58dec62973c7"). Then folded lists: the declarations checked; the
  declarations of the site that the replay does not cover, each with its reason (not in the compiled modules
  that were loaded, in another module there, unsafe code); the declarations not checked because each rests on an
  axiom outside the standard three, with the axioms; the nodes not part of the replay; the nodes without `sorry`
  that rest on such an axiom. Then what a replay is and what it leaves trusted (`Replay.trustedText`): "… It
  leaves trusted: the export, which the generator writes from the modules it loaded with the toolchain's
  exporter; con-leche, a checker written in Lean, with the Lean compiler and runtime it is built with; con-ron,
  a checker written in Rust, with the Rust compiler and the memory allocator it is built with; and Lean's
  elaborator, for the step from the source text to the compiled module. A replay says nothing about what a
  statement means."
- **Reasons for no verdict or nothing replayed** (`Replay.Result.whyNot`): "this project's Lean (v4.36.0) ships
  no con-leche or con-ron"; "ONE declined to check the export: …"; "the replay with con-leche and con-ron (Lean
  V) did not finish within N s"; "the replay was stopped: WHO went over its memory limit of N MiB"; "the export
  of what the site's declarations depend on went over its size limit of N MiB, so the checker was not run";
  "the replay could not run to a verdict: WHY" (a module with two files, modules that cannot be loaded together,
  no worker program, a checker variable that names no file, one that is set to anything but `off`, a checker
  that gave no answer, ended with an error, or said it accepted fewer declaration records than the export
  holds); "the kernel replay was switched off for this build"; "this site was generated without a kernel
  replay".
- **Limits.** Time: the whole replay (worker and both checkers) has 900 s in the generator; for a site IDEiL generates
  from code, the generator's limit less two minutes, 780 s with the default 900 s (`CodeSite.replaySeconds`,
  `IDEIL_CODE_SITE_TIMEOUT_MS`), so a replay that does not finish leaves time to write a site that says so.
  Memory: the worker and each checker have a cap (`VERSO_BLUEPRINT_KERNEL_REPLAY_MEMORY_MB`; by default a
  quarter of the machine's physical memory each, 4 GiB when it cannot be read), sampled every 500 ms (the
  physical footprint on macOS, the anonymous and swapped memory on Linux), so a process can overshoot between two samples. Size: the export has a cap of
  4 GiB (`VERSO_BLUEPRINT_KERNEL_REPLAY_EXPORT_MB`). Stopped at a limit, the outcome is no verdict with the
  limit named. IDEiL runs the generator in a process group of its own, so the generator, its worker and the
  checkers end at its time limit, at Build: Cancel and when IDEiL ends (`CodeSite.cancel`,
  `LeanTests/SiteGenerator.lean`, `LeanTests/CodeSiteUi.lean`).
- **Cost, measured** (Apple M2 Ultra, 64 GiB, 24 cores, Lean 4.36.0, November 2026; times and peaks from the
  generator's own progress lines): Rokicki's constant (`vbp build`), 82 declarations and the judged theorem,
  59,220 constants, export 382 MiB, 57,090 declaration records; worker 23 s at most 995 MiB; `con-leche` 14 s at
  most 606 MiB; `con-ron` 17 s at most 1300 MiB. Built again unchanged (another run), the worker took 26 s and the checkers were
  skipped ("an identical export (382 MiB) was accepted by both checkers before"). An unchanged project pays the
  worker's time again on every build and skips the checkers.

**Against `lake comparator`.**

| | `lake comparator` | the site's headline |
|---|---|---|
| Builds challenge and solution from source | yes, in a `bwrap` sandbox (Linux) | no: reads the `.olean` files the project's own build wrote |
| Compares the terms | yes, on the two exports | yes, the same rule, on the loaded environment |
| Checks the axioms | yes, against `permitted_axioms` | yes, the same, from the challenge's `comparator.json` |
| Replays the solution in a kernel | yes, with its imports (with `--paranoid` in further checkers) | yes: the judged theorem with every constant it depends on, each checker from its own built-in prelude, by `con-leche` and `con-ron`, both of which must accept; a theorem resting on an axiom outside the standard three and constants it does not depend on are not checked |
| Runs on macOS | no | yes |

**A forged proof** (`MATRIX.md` row M10): a solution whose proof uses a constant added with the kernel switched
off (`set_option debug.skipKernelTC true` with `Lean.addDecl`) has no `sorry` and no extra axiom, so step 4
accepts it. Both checkers reject the export ("Kernel replay: con-leche (Lean 4.36.0) and con-ron (Lean 4.36.0) rejected
this build: invalid: type mismatch in theorem sneaky [at theorem sneaky, fold position 158]
(--verified)"), and the verdict reads "Not accepted: a kernel checker rejected this build". Neither the editor
nor the fork flags `debug.skipKernelTC` in a source; the
replay is what notices.

**The same in a dependency** (`MATRIX.md` row M12, `tests/fixtures/replay-states/dependency`): the solution's
own module is sound, and its proof rests on a constant of that kind in a dependency. The replay of what the
theorem depends on rejects it, naming the dependency's constant the same way ("invalid: type mismatch in
theorem Lemmas.helper …").

**One module name, two files** (`MATRIX.md` row M13, `tests/fixtures/replay-states/namesake`): the forged
solution, and a harmless compiled file of the same module name in a dependency's build folder. Nothing is
loaded, nothing is compared, no verdict is given, and the band says why.

These states are a test: the flow `replay` of `tests/gui/app-flows.sh` builds copies of
`tests/fixtures/replay-states` with the toolchain's own Lake, generates each site in the app and reads the
pages and their computed colours in a hidden web view. It has 16 states: an honest solution (`proved`), the
forged one (`forged`, both checkers reject), the forged one with a stand-in `con-ron` that gives no answer
(`rejectone`), the honest one with a stand-in `con-ron` that rejects (`disagreed`), declines (`declined`) or
says it accepted fewer declaration records than the export holds (`noanswer`), a checker variable that names
no file (`misnamed`), the replay's switch set to `leanchecker` (`checkervar`), a toolchain without the two
checkers (`nocheckers`), a project with a `sorry`, a theorem that uses it and one on an axiom of the project
(`mixed`), a challenge edited after the build (`challengeedit`), a judged name the challenge declares as a
definition (`notheorem`: the generator's rule for judged theorems refuses the generation before anything is built, IDEiL's
message line names the rule, and no site opens), a replay that gets no time (`timeout`), a forged constant in a dependency
(`forgeddep`), one module name with two files (`namesake`), and the product's engine generating the honest
site while the environment names stand-in checkers that accept and switches the replay off (`productenv`: both
real checkers still run and the site says proved). The fork carries its own tests of the replay
(`tests/VersoBlueprintTests/BlueprintKernelReplay.lean` in the fork, among them a forged constant in a
dependency, one module name with two files in both orders of the path with a symbolic and a hard link, an
axiom, the record not reused for another export, and the limits), run in the fork's repository.

**Several challenges** (`MATRIX.md` rows M14 to M19): the flow `challenges` of `tests/gui/app-flows.sh` generates, with the
product's engine and the toolchain's real checkers, a project of two challenges (`Comparator/Main/` and a second one,
`Comparator/Second/` or the forged `Comparator/Forged/`) in these states: `sound` (both bands proved), `forged` (the
forged second: the build is rejected and no challenge is proved), `notbuilt` and `forgednotbuilt` (the second does not
build: its band is not compared and the other keeps its verdict), `edited` and `forgededited` (the second's statement
is edited after the build: IDEiL builds it again and the statement differs) and `namesake` (the forged solution beside
a harmless compiled file of its module name in a dependency: no verdict at all). The verdict of each band is read from
the Project Stats page, the Comparator page and the challenge's own page, which must agree; nothing on the site says
"proved" of a challenge whose band is not proved. A project off the layout does not generate: the message line names
the first rule broken (or, for the single-challenge layout, rule L1 and Blueprint: Migrate Comparator Layout…, which
shows the fork's `comparator-migrate` moves and makes them only after Move Files).

**What follows from comparing the compiled challenge** while the card shows the *source* statement: an edit
inside a challenge statement that moves no theorem name leaves the compiled module as it was (`matchesSource`'s
own comment: "An edit that moves a theorem breaks this, one inside a statement may not: Lake decides when the
module is rebuilt"). The fork therefore also compares the challenge's source with Lake's build record of its
compiled module (`<module>.trace`): an edit made outside IDEiL and not rebuilt is out of date, and a challenge
without such a record is "not compared". For a site from code IDEiL builds the challenge before generating
(`CodeSite.buildChallenges`), and a save of a challenge's `Challenge.lean` in IDEiL asks for a check of the site, which then
reports it out of date (`LeanTests/CodeSiteUi.lean`; flow `replay`, state `challengeedit`). An edit made outside
IDEiL and not rebuilt is not tested.

**Axioms and "proved".** "Lean statement proved" needs every axiom under the theorem permitted: the list in
the challenge's `comparator.json`. A proof that rests on a project axiom gets the
verdict `axioms`, never "proved" (`MATRIX.md` row M5): it is not exported and not checked, and this holds
also when `comparator.json` permits that axiom.

## Node marks

`fork:src/VersoBlueprint/Informal/Block/Render.lean` `statusGlyph`, `StatusGlyphKind`. Every meaning is about
the node's Lean code. "C" below is "con-leche and con-ron (Lean 4.36.0)", the checkers with the version as the page names them.

| Mark | When | Words (tooltip, node view) |
|---|---|---|
| `✓` | every Lean declaration of the node, with everything it uses, is free of `sorry` (the inspection could read every body it reached), no axiom outside the standard three, **and the kernel replay checked every declaration of the node with everything it depends on, found no axiom outside the standard three under them, and both checkers accepted** | "Lean proof complete: no sorry in it or in what it uses; checked again by con-leche and con-ron (Lean 4.36.0), with everything it depends on, and both accepted it" (theorem), "Lean definition complete: …" (definition) |
| `◇` (neutral colour) | the same without an accepted replay that covers it: the replay accepted the build without covering the node (a declaration is not in the compiled modules that were loaded, is in another module there, is unsafe code, or its module is not known: a code block in a file that is never compiled), a replay was started and stopped, or nothing was replayed | "Lean proof without sorry, as the compiled files report; not replayed by a kernel (not part of the replay: REASON)", "…; no verdict of a kernel replay (REASON)" or "…; not replayed by a kernel (REASON)" |
| `⊘` (error colour) | the same, and the replay rejected the build, or the checkers disagree: every such node, since a checker names only the first declaration it rejects | "Lean proof not accepted: ONE rejected this build" (both, when both did); when they disagree "Lean proof not accepted: the two checkers disagree on this build: ONE accepted it and OTHER rejected it" |
| `⚠` | free of `sorry` and resting on an axiom outside the standard three or on compiled code, the declaration not checked | "Lean proof without sorry, as the compiled files report; not checked by the kernel replay: it rests on an axiom outside Lean's standard three (NAME), and a replay checks only what rests on Lean's standard three axioms alone, so it is not shown as proved" / "… it rests on the result of compiled code (NAME) …" |
| `⚠` | the same, where the compiled files report no axiom and the replay found one in the terms | the same, ending "(the replay found it in the terms; the compiled files report none)" |
| `⚠` | free of `sorry` and resting on an axiom or compiled code the compiled files report, under a replay that rejected, disagreed, stopped or did not run | "Lean proof without sorry, as the compiled files report, resting on NAME; not accepted: ONE rejected this build" (or the disagreement), "…; no verdict of a kernel replay (REASON)" or "…; not replayed by a kernel (REASON)" |
| `⚠` | an axiom or opaque constant as the node's declaration | "Declared without a proof or a body (an axiom or an opaque constant): assumed, not proved"; for a declaration attached to the node's proof "a declaration attached to the proof is declared without a proof or a body (an axiom or an opaque constant): assumed, not proved" |
| `⚠` | a `sorry` in the statement, or code that could not be inspected | "Lean code needs a look: a sorry in the statement, an axiom (declared, or used beyond Lean's standard three, which a kernel replay does not check), or code that could not be inspected" |
| `◐` | a `sorry` in the proof or in what it uses | "Lean code incomplete: a sorry in the proof or in what it uses" |
| `◌` | the Lean source of the node's module, or of a project module it imports (directly or not), differs from the text that was compiled, or is not known to match it (Lake's build record decides) | the legend's "Lean source changed since the build, in its module or a project module it imports, or not known to match it: nothing about it is shown as checked"; "Lean proof: the source of M (F) changed since the build, so nothing is shown as checked: what the compiled files report and what a kernel replay found are about the compiled modules as they were built, not the sources as they read now", or for an import "Lean proof: M (F) imports MOD in FILE, which changed since the build, so nothing is shown as checked: …"; the code entry's class `bp_code_link_status_changed`; nothing about the node is shown as checked |
| `✗` | the named declaration is not in the environment | "Lean declaration missing" |
| `○` | no declaration attached | "No Lean declaration" |

The code entry of a node (the Lean link in its header, `fork:src/VersoBlueprint/Informal/CodeSummary.lean`
`codeEntryVisual`) carries the class of the mark it shows, so a style or a reader of the page never takes another
mark for a proof: `bp_code_link_status_proved` only beside `✓`, `bp_code_link_status_rejected` beside `⊘`,
`bp_code_link_status_reported` beside `◇`, `bp_code_link_status_warning` beside `⚠` and
`bp_code_link_status_changed` beside `◌`.

The status legend ends "A mark is about the Lean code only. No tool checks that an informal statement says
the same as the Lean statement." The graph's legend: border "In Lean, no sorry", fill "Lean code without
sorry" / "Lean code without sorry, dependencies too", with "A status is about Lean code: no tool checks that a
Lean statement says what its informal statement says."

## Colour

`fork:src/VersoBlueprint/StatusColors.lean` `successColors`, `replayScopeCss`;
`fork:src/VersoBlueprint/ReplayView.lean`; `fork:src/VersoBlueprint/Replay.lean` `siteState`.

Green is a statement, so it follows the replay as the check mark does. Every success colour is a custom
property with two values; the property the stylesheets use carries a neutral grey and takes its green value
only inside an element marked as accepted (the class `bp_replay_accepted`, or the attribute
`data-bp-replay-scope="accepted"`). A page or an element that carries no such mark shows no green.

| What | Green when | Otherwise |
|---|---|---|
| A node: its fill and border in the dependency graph, its mark, the status chips of its Lean code | the check mark's rule: the accepted replay covers every Lean declaration of the node, each with everything it depends on, **and** found no axiom outside the standard three under them (`Replay.provedStanding`) | grey fill and border; `◇`, `⊘` or `⚠` |
| The graph's darker fill, "dependencies too" | as above, for every node the node depends on as well, directly or not | the node is drawn as complete on its own (the lighter fill) |
| Counts, bars, legends: the progress bar and its legend on Project Stats, the chapter table's bars, the cards "Fully closed" and "Lean complete, dependencies open" of the Blueprint Summary, the graph's legend | the replay accepted the build, no node with Lean code is left uncovered **and** no node without `sorry` rests on an axiom outside the standard three (`Replay.siteState`: `accepted`) | grey, in words that fit the state. After an accepted replay that leaves U nodes uncovered or R nodes resting on an axiom: each legend entry "(the kernel replay accepted the build; on this site U nodes with Lean code are not part of the replay, R nodes without sorry rest on the axiom NAME)", a Summary card "Counted as the compiled files report: the kernel replay accepted the build, and on this site …, so it was not checked and is not shown as proved.", the page once "The kernel replay accepted the build, and the counts are as the compiled files report: …"; Project Stats lists those nodes. After a stopped replay: "(as the compiled files report, with no verdict of a kernel replay)" and "The counts are as the compiled files report, with no verdict of a kernel replay: REASON." When nothing was replayed: "(as the compiled files report, not replayed by a kernel)" and "The counts are as the compiled files report, not replayed by a kernel: REASON." |
| After a rejected replay | nothing | grey fills, bars and cards; the legend entries say "(a kernel checker rejected this build)", a Summary card adds "A kernel checker rejected this build."; the sentence "A kernel checker rejected this build: the counts say what the compiled files report, and nothing here counts as checked by a kernel." and the headline are in the error colour; the same when the two checkers disagree |

**No per-node green on a partly rejected project.** One export holds what every node depends on, and
a checker names the first declaration it rejects: what else it would have rejected is not known. So a rejection
stands against every node, and so does a disagreement of the two checkers. Per-node grey exists only under an accepted replay, for the nodes it does not cover or
that rest on an axiom.

**Every sentence about the replay fits its state.** The site's words come from five kinds of state
(`fork:src/VersoBlueprint/Replay.lean` `SiteState.sentence`, pinned for every combination by
`fork:tests/VersoBlueprintTests/BlueprintReplayWording.lean`): accepted (both checkers), rejected, the checkers
disagree (counted as a rejection), no verdict (a replay started and stopped) and nothing replayed. A site whose replay accepted the build while a node rests on an
axiom outside the standard three (`MATRIX.md` row M5) says that the replay accepted the build and names the
nodes and the axiom; "not replayed by a kernel" is said only when nothing was replayed. The Blueprint
Summary's card "Missing informal statement or proof" counts the nodes with Lean code that lack an informal
statement or, for a theorem-like node, an informal proof, and its description gives both parts ("Nodes with
Lean code: 4 nodes without an informal statement, 3 nodes of the theorem-like ones without an informal proof;
a node without either is counted once."); Project Stats' "Informal statements: 1 of 5 nodes has one." counts
statements over every node, in the same terms (`m1-proved-summary.png`).

**A code block in a file that is never compiled.** A declaration written in a code block of the blueprint's
own text records the module the block was elaborated in (`Data.LiterateDef`). The node is covered only when
the replay checked that declaration in that module; otherwise its mark is `◇` with "not part of the replay: D
is not in the compiled modules that were loaded" (or "… the module of D is not known"), its fill is grey, and
the site's counts are grey with "1 node with Lean code is not part of the replay".

The headline's card and the sentence "Accepted: …" of the replay band are marked by their own standing, so
they stay green on a site whose counts are grey because one node is uncovered or rests on an axiom. The work
queue's "ready" stripe is the graph's blue for "ready", not a success colour.

**A node that rests on an axiom** (a project axiom, or the result of compiled code): the mark `⚠`, a grey
fill, and grey counts for the site with "N nodes without sorry rest on the axioms NAMES, so they were not checked and are
not shown as proved" (`MATRIX.md` row M5). It is still counted under "Lean complete",
which counts `sorry`-freedom (`OPEN-CHOICES.md`, item 2).

## Counts ("How far along") and the ledger

`fork:src/VersoBlueprint/Commands/Stats.lean` `leanCompleteText`, `informalText`;
`fork:src/VersoBlueprint/Stats/Collect.lean` `leanProgressOf`.

- "N nodes: T theorems, D definitions" (every non-theorem declaration is a definition).
- "Lean complete (a Lean statement, and no sorry in a node's Lean code or in what that code uses): a of T theorems, b of D
  definitions." **A node resting on a project axiom or on compiled code counts as Lean complete** here (the
  count is of `sorry`-freedom), while its mark is `⚠`, not `✓`. The axioms are listed in the ledger instead.
- "Informal statements: none. Every node shows its Lean code alone." or "Informal statements: K of N nodes
  have one. No tool has checked any of them against the Lean statements." A node counts when its statement
  has a body (`Node.hasStatementBody`); Create from Code leaves a theorem without a docstring with an empty
  statement, never "Statement to be written." (`LeanTests/CheckedWords.lean`).
- The bar's buckets "Lean complete, dependencies too" and "Lean complete, a dependency is not", and, when a module's
  source, or a project module it imports, differs from the build, the bucket "Lean source changed since the build,
  in its module or a project module it imports, or not known to match it, not shown as checked"; the chapter
  table's column "Lean complete" (nodes whose own Lean code has no `sorry`).
- "What the Lean code rests on" (the ledger): rows "a sorry of its own", "sorry through a dependency", "axioms
  beyond Lean's standard three", "the result of compiled code (native_decide)", "Lean names not found",
  "references to no node"; when empty: "No node's Lean code uses sorry, an axiom outside Lean's standard three
  or the result of compiled code, as Lean reports the axioms of this build."
- "Does it build": "4 of 4 Lean files compiled: 3 imported by the site, 1 built by another target." (a compiled file exists; not that it is current), "No Lean
  declaration of a node has a sorry of its own."
- Identity: the site's title is the Lake package's name; then licence, Lean version, package revisions, and
  "This page reports on one build, made with Lean v4.36.0 and the package revisions above. No other toolchain
  or revision was checked."
- "What this page reports, and what it does not": entries "Lean complete", "Green", "Kernel replay, and the
  check mark on a node", "Axioms", "Lean statement proved, in the headline", "This build", "Not checked by any
  tool" (`MATRIX.md`, `m1-proved-meaning.png`).

A blueprint written by Create from Code names the project as its root (`verso.blueprint.projectRoot`), so its
site keeps the project's headline (`LeanTests/CheckedWords.lean`; `MATRIX.md` row M7).

## Numbering

A site generated from code numbers nothing (`fork:src/VersoBlueprint/Informal/Block/Model.lean`
`NumberingMode`): nodes are titled by kind and declaration name ("Theorem OAI.FiniteCongruence.graph_criterion"),
chapters carry no number, and the front page says "Nodes are named by their declarations and carry no numbers:
nothing here is the numbering of a paper." (`fork:src/VersoBlueprint/CodeSite/Build.lean`). A written blueprint
keeps its author's numbers; the headline links to "This site's Theorem 7.2" (or "Its node on this site" on a
site generated from code). A paper's own number appears only where an author supplies it in
`informal-claims.json`. Test: `tests/VersoBlueprintTests/BlueprintMeaning.lean` in the fork.

## Informal statements: their sources

`fork:src/VersoBlueprint/Meaning.lean` `sourceTag?`, `uncheckedNote`, `uncheckedTag`.

| Label | Source |
|---|---|
| no tag | a statement written in a Verso blueprint: the words of the page's own author |
| "From the project's TeX blueprint" | a `leanblueprint` folder's TeX |
| "From a blueprint attribute" | the docstring inside a `@[blueprint]` attribute |
| "From the docstring" | the declaration's docstring |
| "Docstring in the challenge (not checked against the Lean statement)" | the challenge theorem's docstring, on the headline card |
| "Author's claim" | the project's `informal-claims.json` |

The tag stands under the statement, on the chapter page and in the node view. That no tool compared informal
text with a Lean statement is said by the legend of the marks, by the explanation on Project Stats ("No tool has
checked that this text says the same as the Lean statement."), by the summary of a node's Lean code and by the
caption of a challenge's docstring. All of it is rendered as escaped text.

## Author's claims and attestations

`informal-claims.json` at the project root (format: `manual/Manual/Guide/Marks.lean`, "Saying Which Result a
Declaration Is Meant to State"; reader: `fork:src/VersoBlueprint/Stats/Claims.lean`; view:
`fork:src/VersoBlueprint/ClaimView.lean`): the source (title, authors, version, address) and per declaration the
result's own number in the source, its informal statement and attestations (who, when, a note). Shown on the
headline card, in the node's view and on its chapter page, under "Author's claim"; for declarations the
headline does not judge, in a band "Author's claims". An attestation reads "Attested by R. Reader,
2026-01-31: compared with v2", followed by "An attestation is a person's statement, not a check."; without one,
"Nobody has recorded comparing it with the Lean statement." **Attestations are not signed**, and nothing checks
who wrote them; no mark, colour or count changes because of one. The file is separate from a challenge's `comparator.json` on
purpose: that file configures a judgement a tool makes.

## Whose rules the site's marks follow

When IDEiL serves a blueprint site, written or generated, it reads the site's Project Stats page
(`Project-Stats/index.html` below the site's root; `Ideil/Project/SiteMarks.lean` `read`, with a bounded read) and
the value of its `data-bp-schema-version` (`Ideil.UI.SiteMarks.ofStatsPage`, `Ideil/UI/BlueprintFresh.lean`).
The value is read as an attribute of the page's stats element, the start tag the generator writes with the class
`bp_project_stats` (`SiteMarks.startTags`, `SiteMarks.schemaOf`), never from text: the attribute counts only when
it occurs once in the page, on that element, in double quotes and as a number in the generator's form (digits, no
sign, no space, no leading zero). One inside a comment, a script, another attribute's value or a sentence is no
schema; two of them, two stats elements, or the attribute's name anywhere else in the text (in any case, also
where a browser's reading of comments and raw text would differ from IDEiL's) are read as more than one schema, and
a tag that the page's end cuts off is no tag.

| The page | `SiteMarks` | The web tab's slim row |
|---|---|---|
| schema exactly 11 (the generator IDEiL ships: the two-checker replay, whose replay record names its checkers, one headline band per Comparator challenge, and no positive mark for a module whose source differs from the build) | `twoChecker` | no line |
| another schema (earlier revisions of the fork write schema 10, 9 or 8, its Lean 4.35 revision schema 7, and neither is known, nor is an older generator or a later one IDEiL does not know yet) | `unknown` | the frame line |
| a page that states no schema, or more than one; no page; a page that cannot be read | `unknown` | the frame line |

The frame line is in IDEiL's own chrome, on the slim row of the web tab, in the warning colour: "This site's marks
come from the project's own generator (WHY); IDEiL has not checked them", where WHY is "its Project Stats page
has schema N, not 11", "its Project Stats page states no schema", "its Project Stats
page states more than one schema", "it has no Project
Stats page" or "its Project Stats page could not be read". Where the whole line does not fit the row it reads
"IDEiL has not checked this site's marks" (`SiteMarks.note?`, `siteNoteShort` in `Ideil/UI/State/Layout.lean`,
`State.siteNote?`). Tests: `LeanTests/WebSlimRow.lean`, `LeanTests/TrustPrompt.lean` (a real serve reads the
page), and the hidden flow `sitemarks` of `tests/gui/app-flows.sh` (a copy of a site built by the fork: no line;
the same site with schema 8: the line; without a stats page: the line).

Limits. The record is the generator's own word: a generator that writes a false schema is not detected. The
system browser, which IDEiL opens a site in on request, shows no row. The line says that IDEiL has not checked the
marks; it does not say the marks are wrong.

**When a generated site is served.** Whether a site IDEiL generated is served while out of date is decided by a
typed reason, `Ideil.UI.SiteStale`, never by its words: `SiteStale.unserved` is true for a site with no record of
its generation (`noRecord`) and for one another generator wrote (`generatorChanged`), which are shown only after
they are generated again; any other stale site is served.

## What a site does not establish

1. Anything by a kernel about constants that no node's declaration and no judged theorem depends on, in the
   project or outside it; anything about a declaration that rests on an axiom outside Lean's standard three
   (it is not checked); and nothing by a kernel at all where the band says "Not replayed".
2. That the export is the loaded modules: the generator writes it with the toolchain's exporter, and nothing
   reads it back against the environment.
3. That the compiled modules are an honest build of the sources shown: they are the project's own build output;
   the replay checks the compiled modules, not that they came from the sources shown.
4. That a build did not interfere: code that a project's build runs with the user's rights can write the
   replay's record, as it can write the site.
5. That the checkers are particular programs: the site's `con-leche` and `con-ron` are the project toolchain's,
   found through `LEAN_SYSROOT` in the project's installation under elan, whose folder (`ELAN_HOME`) the
   environment IDEiL was started with decides (`docs/SECURITY.md`, S-12): an elan folder whose toolchain holds
   other programs under those names makes the site report their answers. They are not compared with a pin; the page
   names each with its Lean version and the first digits of its SHA-256. The two share their design (`con-ron`
   implements `con-leche`'s checker and reads its pinned data), so a flaw in that design is not caught by
   running both.
6. That a Lean statement says what its informal statement, docstring, claim or attestation says.
7. That the release a site was ported from (another Lean, another Mathlib) checks.
8. Anything about results of a paper that are not formalized: a site shows the theorems it has.
