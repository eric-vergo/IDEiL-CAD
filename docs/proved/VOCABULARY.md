# The kinds of check, and on which engine route each one exists

IDEiL's rule for every display is: **a mark says what was looked at, by what, and nothing more**. A positive
mark needs a current positive statement from a running checker about that exact text and its inputs; the
absence of bad news is never one. In the editor no tab keeps such a statement: a tab's mark is derived, when
it is drawn, from the record of the engine that holds its file. The followed tab's engine is read on every
poll (at most 50 ms apart in the terminal, 200 ms in the window) and the file's identity is read from the
disk again every 250 ms (`Config.holdMs`); the engines of the tabs that are not followed are read again when
any record changed and at the first poll one second after the last such reading (`hiddenHoldMs`). A
statement is of the lines the engine was handed (`MARKS.md`, "The construction", which also lists how long a
mark can stand after a change that nothing tells the editor). Seven different things can be established about a Lean declaration or a
project, plus one fact that qualifies all of them (which build). Each has one word in the product, and no
display uses the word of a stronger one. This file defines them; `MARKS.md` and `SITES.md` say where each word
appears.

The reader's version is the manual page `manual/Manual/Guide/Marks.lean` ("What IDEiL's Marks Mean and Do Not
Mean"); the design behind it is `docs/design/proved-and-marks.md`, the checkers are described in
`docs/design/second-checker.md`, the generated site's replay in `docs/design/site-kernel-replay.md`. Every row
below names the code that decides it.

Paths are relative to the repository root unless they start with `fork:` (the project's fork of
verso-blueprint, the site generator, at the revision `generator/lake-manifest.json` pins,
`13fc95c2`; Lake checks it out under `generator/.lake/packages/VersoBlueprint/`;
the fork's changes are meant for upstream) or `pilean:` (the PILean image library, see `FIGURES.md`).

## 1. Elaborated without errors

- **Claim.** Lean's elaborator processed the declaration (the file) as it is now and reported no error.
- **Established by.** The engine's diagnostics for the current text.
- **Trusts.** The elaborator and every program the file and its imports run while it is elaborated: macros,
  tactics, elaborators, `#eval`, `run_cmd`, the `initialize` blocks of the imported modules.
- **How it can be wrong.** It is not a claim about truth. A declaration with `sorry` elaborates with a
  warning, not an error. A file can turn the kernel off for a declaration (`set_option debug.skipKernelTC
  true`) and can add a declaration without any check (`Lean.addDecl` under that option; the test
  `tests/pty/test_verdict_currency.py` uses exactly this, its text `FORGED`).
- **Words.** "No errors"; the engine item's word `idle` (`Ideil/UI/EngineBridge/Poll.lean` `idleMark`); on a tab
  and in the gutter a dimmed dash `–`, with "Lean's elaborator reported no errors or warnings for this text; not
  checked by a second checker: WHY" (`Ideil/UI/State/TabCheck.lean` `TabCheck.describe`); never "proved",
  "checked", "accepted" or a tick.

## 2. Accepted by Lean's kernel while it was elaborated (no word)

- **Claim.** When the declaration was added to the environment, Lean's own kernel (C++, in the elaborating
  process) type-checked it.
- **Established by.** Elaboration, as the language server elaborates: Lean's kernel is always on in IDEiL's
  engines. Nothing in IDEiL repeats it, and IDEiL shows nothing of its own for it: no mark, no status item, no
  hover.
- **Trusts.** The kernel in the toolchain binary; the process it runs in, which also runs the project's
  metaprograms; the compiled modules (`.olean`) of every import, which are loaded and not checked again;
  the options in force.
- **How it can be wrong.** A kernel bug; the kernel switched off for a declaration (item 1); an imported
  `.olean` that is not the honest build of its source.
- **Not a per-declaration fact.** IDEiL does not know, per declaration, whether the kernel saw it: a file that
  uses `debug.skipKernelTC` for one declaration shows nothing different while it is edited. Only the re-check
  (item 3) notices, after a save.
- **Words.** None.

## 3. Accepted by a second checker

One check runs inside IDEiL, con-leche on an export after a save; a stronger kind of check is named but not
run.

| Route | What is checked | By what | Trusts | Does not cover |
|---|---|---|---|---|
| The re-check on save (on by default; `IDEIL_CHECKER` = `con-leche` or `off`; `Ideil/Kernel/Verify.lean` `check`) | the file's own constants (without `unsafe` ones and `partial` definitions, which no safe declaration can use; an `example` adds no constant) **and their whole dependency closure** (imported constants of Mathlib and of Lean's own library included), exported from the engine's memory as NDJSON with the toolchain's exporter (`exportNdjson`, `LeanExport`), written to a private folder and read back (`census`) | `con-leche --verified --jobs=N FILE`, the toolchain's checker written in Lean, in a separate process; a private copy of the program's bytes, which must have the size and SHA-256 IDEiL's build recorded (below); its answer read by `judge` | the exporter, which runs in the engine's process on the environment the elaborator built; con-leche's build (compiler, runtime, arithmetic library), outside its theorem | that the exported terms are what the source text means (that is the elaborator's work); declarations of the imports that the file does not use; **`unsafe` declarations, the bodies of `partial` definitions and `example`s**, which are not in the export, so only Lean's own kernel can have checked them (see "What the export leaves out", below) |
| `lake comparator` | a challenge and a solution from a sandboxed build | Lean's kernel in a fresh process; with `--paranoid` further checkers | those checkers; its sandbox (`bwrap`, Linux) | **not run by IDEiL**; the manual names it as the stronger check |

- **Why con-leche.** Its `--help` states the theorem its verified mode is about: "a file that declares a theorem
  of type False is never accepted in this mode" (`ConLeche.no_False_declaration`, `ConLeche/MainTheorem.lean`,
  the 4.36.0 program), proved through a model of the checked environment (`ConLeche.model_exists`). What the
  theorem does not cover is in `docs/design/second-checker.md`, "Why con-leche".
- **The rule of its answer** (`Ideil/Kernel/Verify.lean` `judge`, by the exit code first and the wording
  second). Exit 0 is an acceptance only with con-leche's line "accepted N declarations" and N at least the
  declarations IDEiL wrote, counted as con-leche counts them, after IDEiL read the export back and found a record of every judged
  constant and a complete last line (con-leche itself exits 0 on an empty export, on one of only the metadata
  line and on one cut at a line boundary); exit 1 is a rejection only with its wording `invalid:` (with an
  uncaught exception, such as a missing file, it is an error); exit 2 is a decline; exit 3 is "no answer"
  (a usage or parse error, or its fuel ran out on a proof Lean's kernel accepted), shown as "con-leche gave no
  answer: …"; anything else is an error. Only an acceptance is positive.
- **The checker program is pinned.** While IDEiL is compiled, `Ideil/Kernel/CheckerPins.lean` records the size
  and SHA-256 of `con-leche` beside the `lean` that compiles it (`checkerPins`, the term
  `build_checker_pins%`). Before each run `Ideil/Kernel/Verify.lean` `stageChecker` reads the program once,
  compares those bytes with the pin, and runs a copy of exactly those bytes from the run's private folder
  (mode 0700). A missing checker, a toolchain whose build recorded no pin, or a program that differs gives the
  outcome `unavailable` with the reason: the tab shows the dash with "no second checker on this route
  (REASON)" (`CheckRun.notRun?`), never a tick. What stays open: a process running as the same user could
  replace the copy between its write and its start. In the test build only, a test hook names a folder of
  stand-in checkers, which are not compared.
- **How it can be wrong.** A bug in con-leche's build, which its theorem does not cover; an exporter that does
  not export what the environment holds; anything that controls the engine's process (the project's own
  metaprograms run in that process, item 1); an elaboration that depends on more than the saved text and its
  inputs (a metaprogram that reads another file or the clock), which a fresh run repeats as it is. con-leche declines (exit 2) a file that uses `sorryAx` or an axiom
  outside its own basis (an `axiom` the file declares, the one `native_decide` adds); a decline is "not
  re-checked", never a pass and never a failure (`Ideil/UI/EngineReport.lean` `CheckRun.declined`,
  `CheckRun.qualifier?`); so is a missing answer (`CheckRun.noAnswer`).
- **The re-check is asked for by a save, and by a new run of the engine.** It runs after a save from IDEiL,
  and whenever a file's check ends without errors for the first time after the file was opened or after its
  engine started again (Restart Engine, an import built again, a worker the engine replaced; with the
  embedded engine, which follows the shown tab, also each time the tab is shown again)
  (`manual/Manual/Guide/Lean.lean`, "Declaration Marks"; `Local.openCheckDone`), once the engine holds the
  saved text and can be asked, on an environment in the engine's memory (exported from memory, not read from
  disk). That environment is of a **fresh elaboration** of exactly the saved text, which the bridge hands the
  engine: one that takes no
  result from an earlier run of a command, made beside the engine's own run with the header's import shared
  (`Engine.verify`, `Embedded.sideRun`), or the engine's run itself when it is already one (an open, a
  restart, a refresh); a re-check superseded by a later save answers an error, never an acceptance
  (`MARKS.md`, "The re-check judges a fresh elaboration of the saved text"). Its answer is a verdict only
  at the operation epoch and the text generation its question started at, with no operation in flight
  (`Ideil/UI/EngineBridge/Poll.lean`, the `checkAnswer` branch; `Local.checkRunGen?`). An unsaved buffer is
  never "accepted by a second checker" (`State.kernelOf`: no acceptance while `dirty`).
- **Words of the re-check.** `check: con-leche ✓ N (T ms)`; on a tab the double tick `✓✓` in the success
  colour; in a declaration's message "accepted by a second checker" (`Ideil/UI/RunMouse.lean`
  `declStatusText`). These belong to the re-check alone, and the double tick of the tab and the `✓` of the bar are
  shown only when no item was left out of the export (below); `K∅`, `∅` and "partly judged" are the words of an
  acceptance of the judged part and use no word of the stronger one (no "accepted by a second checker", no tick).
- **Only the followed tab.** The tick and the dash are shown only for the followed tab: the
  active tab of the focused editor group, whose engine is read on every poll (`State.follows`,
  `State.verdictOf`). Every other tab, hidden or shown in the other group, reads its engine's finished check
  as `seen` (`EngineRun.seen`, `TabCheck.seen`): a dim dot `·`, never the success colour, with the words "No
  errors or warnings when this tab was last in front. A tab that is not in front is not confirmed: it is
  checked again when it is shown". Those words claim a past state and nothing about now. Errors, warnings
  and the re-check's rejection are shown on any tab.
- **What the export leaves out.** Three kinds of item are not judged by con-leche, because none is in its
  export: an `unsafe` constant (any `unsafe` declaration, an `unsafe instance`, a member of a `mutual` block
  that is `unsafe`), a `partial` definition's body (the helper `X._unsafe_rec` of a `partial def X`; the opaque
  constant `X` itself is exported and judged), and an `example`, which adds no constant at all. The compiler's
  copy `X._unsafe_rec` of a safe structural or well-founded definition `X` is left out too, but `X` is judged, so
  it is no item (`Ideil.Kernel.Verify.compilerCopy`, `unjudgedKind?`, `unjudgedOf`). The engine finds the items
  (`Ideil/Engine/Embedded/Status.lean`: `computeCmd`, `foundOf`, `statusesOf`, `scopeOf`;
  `docs/design/second-checker.md`, "What the export leaves out"): an `example` wherever Lean's information tree
  records that it elaborated one (under `#guard_msgs in` or a command combinator, from a macro, from
  `elabCommand` in `run_cmd`, an `elab` command or a tactic), and two more kinds of item, a declaration Lean
  elaborated whose constant it did not keep ("NAME, whose constant was not kept") and a command of which Lean
  kept no record ("a command with no record of what it elaborated"). An `example` that a command's own code
  elaborates and then removes the record of is not found (the limit in that design note). Commands that are not declarations (`notation`, `macro`, `syntax`, `elab`,
  `initialize`, `run_cmd`, `#eval`) are not counted as items: the safe constants they add are exported and judged.
  An `axiom` makes con-leche decline the file. When con-leche accepted and the file holds such items, the answer is
  an acceptance of the judged part (`CheckRun.acceptedExcept`) and the displays say so with their own words: the
  tab `K∅` (dim, the codicon `eye-closed`) with "N declaration(s) … M item(s) were not judged … not in the export, so
  only Lean's own kernel can have checked it/them"; the gutter `∅` (dim) beside each declaration that holds an
  item, with "not judged by con-leche: … so only Lean's own kernel can have checked it"; the bar "check: partly
  judged: con-leche accepted N, M not judged (T ms)", with no tick. **The rule:** a tick beside a declaration needs
  every constant it introduced judged and accepted; the tab's double tick and the bar's `✓` need the whole file
  judged (`MARKS.md`, "The rule of the judged part"). These words are the not-judged words alone: no label of an
  acceptance is used for them, and the success colour is never used for them.
- **What the export covers.** A theorem proved from a constant an import forged with Lean's kernel switched
  off for it is rejected: the export holds that constant (`tests/pty/test_verdict_currency.py`
  `test_forged_import_is_rejected_by_the_recheck`: `K✗`, no tick anywhere).
- **One word kept on purpose.** The feature is called "the verified re-check" in the manual and in some tab
  hover lines ("Rejected by the re-check: the verified re-check: …"); "verified" names the checker's mode
  (`con-leche --verified`), and no label that states an outcome uses it alone (`OPEN-CHOICES.md`, item 11).

## 4. Free of `sorry`

- **Claim.** `sorryAx` is not among the axioms the declaration depends on, directly or through anything it
  uses.
- **Established by.** In the editor, the axioms the engine reports per declaration (Lean's `collectAxioms`,
  what `#print axioms` prints) together with the "declaration uses 'sorry'" warning
  (`Ideil/Engine/Embedded/Status.lean` `classify`). The Sorry Tracker is a separate text search of the
  project's `.lean` files, not an axiom check (`Ideil/UI/Sorries.lean`, its empty text "No sorry in the
  project's .lean files (Refresh or F5 scans again)"). On a generated site, the fork's inspection of the
  declaration's dependency closure (`fork:src/VersoBlueprint/SorryAnalysis.lean` `inspectSorryDependencies`),
  which certifies absence only when it could read every body it reached and otherwise marks the node "needs a
  look"; and, for a check mark, the kernel replay's own walk of the terms (`SITES.md`).
- **Trusts.** In the editor, the environment as loaded from the compiled modules of the imports, as item 2
  does: on Lean 4.35 `collectAxioms` answers for an imported declaration from the axiom table its module
  recorded when it was compiled.
- **How it can be wrong.** As item 2. Free of `sorry` says nothing about other axioms (item 5) and nothing
  about a declaration added with the kernel off (item 1): a forged constant made with `Lean.addDecl` is a
  theorem, not an axiom, so it adds nothing to the list.
- **Words.** "no sorry", "contains sorry"; on a site "Lean complete" (theorems and definitions alike); never
  "proved" for a definition.

## 5. Which axioms

- **Claim.** The list of axioms the declaration depends on.
- **Classes** (read from the axiom's name; `Ideil.Project.AutoBlueprintCore.axiomClass` for the data IDEiL
  hands the site generator):
  - *standard*: `propext`, `Classical.choice`, `Quot.sound`;
  - *sorry*: `sorryAx`;
  - *the result of compiled code*: an axiom with a `_native` component in its name
    (`<declaration>._native.<tactic>.ax_<n>`), which `native_decide` (`decide +native`) and `bv_decide` add on
    Lean 4.35 after compiling and running a computation; the proof then trusts Lean's compiler, its
    interpreter and every `@[implemented_by]` and `@[extern]` the computation reaches;
  - *other*: any other axiom, for example one the project declares. A project on an older toolchain whose
    compiled-code axioms have other names shows them as *other*, which still flags them.
- **How it can be wrong.** As item 4. The class is read from the name, so a project axiom named with a
  `_native` component is shown as compiled code: a mislabel that still flags it.
- **Words.** The axioms by name, with "the standard three", "sorry", "the result of compiled code
  (native_decide)", "an axiom outside Lean's standard three".

## 6. Same Lean statement as a Comparator challenge ("Lean statement proved")

A Comparator challenge is a pair of modules (in a folder `Comparator/<Name>/` with its `comparator.json`; a project has one folder per challenge, and a site judges each on its own band): a *challenge* that states theorems with `sorry` (and the
definitions they need), and a *solution* that states the same theorems and proves them. Three things in
this area have different strength:

| Who | What it compares | What it does not do | Words |
|---|---|---|---|
| `lake comparator` (not run by IDEiL; needs Linux) | builds both from source in a `bwrap` sandbox, exports both, compares the exports, checks the solution's axioms against `permitted_axioms`, replays the solution in Lean's kernel (with `--paranoid` in further checkers) | — | — |
| The site's headline (`fork:src/VersoBlueprint/Stats/Comparator.lean` `Headline.compute`, `Headline.computeIn`, `firstDifference`, `axiomsNotAllowed`, `ReplayRequest.run`; `fork:src/VersoBlueprint/Stats/RunReplay.lean` `prepareExport`, `checkExport`) | the same comparison of terms (same kind, universe parameters and type for the judged theorem; every declaration of the challenge module that this type reaches identical in the solution, a definition hole by type only), no `sorryAx`, no axiom outside `permitted_axioms` (of the challenge's `comparator.json`); **and a kernel replay**: the judged theorem is exported from the loaded modules with every constant it depends on (project, dependencies, Lean's own library) and the toolchain's `con-leche` and `con-ron` each check the export from their own built-in prelude, both having to accept (a judged theorem that rests on an axiom outside the standard three is not exported and not checked); the comparison, the axioms and the export come from the same loaded modules | builds nothing from source; does not check constants the judged theorem does not depend on; reads the challenge from its compiled module and the solution from the modules loaded for the replay, so the comparison is of the `.olean` files the project's own build wrote, and the export that is checked is written from those same loaded modules by the generator | "Lean statement proved" (only with an accepted replay that covers the theorem), "Not accepted: a kernel checker rejected this build", "Not accepted: the two kernel checkers disagree on this build", "Not a theorem in the challenge: the challenge declares a definition; only a theorem is judged as proved", "Same Lean statement as the challenge; no sorry; permitted axioms: as the compiled files report, with no verdict of a kernel replay" or "…, not replayed by a kernel", "Same Lean statement as the challenge; not checked by the kernel replay: it rests on an axiom outside Lean's standard three (NAME), and a replay checks only what rests on the standard three alone, so it is not shown as proved", "Same Lean statement as the challenge; the proof uses sorry", "…; the proof rests on an axiom outside …", "Lean statement differs from the challenge: …", and the band "Kernel replay" |
| The editor's Comparator audit (`Ideil/UI/Diff.lean` `compare`) | the declarations of two open files matched by name, with equal **printed** types, no `sorry` and no axiom outside the standard three | compares no term and no definition body; two different terms can print alike | "✓ Printed statements match: …" (a drafting aid); "· Matched when the audit ran, not confirmed now (WHY): …" while no engine confirms the two files over the same imports |

- **Trust.** For the headline: everything of items 2, 4 and 5, plus the compiled challenge being the build of
  the challenge's current source. The headline checks that last point only by the text at each theorem's
  *name* range (`Comparator.lean` `matchesSource`), so an edit inside a statement that moves no name, not
  rebuilt, is not detected there. For a site generated from code IDEiL builds each challenge from its current
  source before generating (`Ideil/Project/CodeSite.lean` `buildChallenges`) and asks for a check of the site (which then reports it out
  of date) when a challenge's source is saved in IDEiL (`CodeSiteView.challengeSrcs`; test `LeanTests/CodeSiteUi.lean`).
- **A forged proof.** A solution whose proof rests on a constant added with the kernel off has no `sorry` and no
  extra axiom, so the comparison's conditions are met. The kernel replay rejects the export (both checkers, or one
  of them), and the headline says "Not accepted: a kernel checker rejected this build" with the checkers' messages (`MATRIX.md` rows M10
  and M12). Where no replay gives a verdict (a replay stopped at a limit or on an error, such as a module with two
  compiled files: "with no verdict of a kernel replay"; a toolchain without the two checkers, a site built
  without a replay: "not replayed by a kernel") the headline does not say "proved" (rows M11, M13).

## 7. The Lean statement says what the informal statement says

- **Claim.** The Lean statement is the theorem of the paper, the docstring or the blueprint's prose.
- **Established by.** Nothing in IDEiL, the fork, Lean or `lake comparator`. A person establishes it by
  reading both.
- **Words.** Informal text that the page's own author did not write in the blueprint is shown with its source
  ("From the docstring", "From the project's TeX blueprint", "Docstring in the challenge", "Author's claim"). The
  explanation of the marks says "No tool has checked that this text says the same as the Lean statement." (`fork:src/VersoBlueprint/Meaning.lean` `uncheckedNote`).
  A person's comparison is shown as "Attested by NAME, DATE: NOTE" followed by "An attestation is a person's
  statement, not a check." (`fork:src/VersoBlueprint/ClaimView.lean`). No mark, colour or count is derived
  from informal text or from an attestation.

## A qualifier: checked without the project's settings (`L?`)

A Lean file of a Lake project is elaborated with what Lake says about it: the import roots, the native
libraries and plugins, and the options the lakefile sets (`autoImplicit = false`, for example). A file
elaborated without them can succeed where `lake build` fails. So whenever IDEiL has no answer from Lake for the
file, or the file runs on IDEiL's own Lean outside its project, a finished check is reported as
`EngineRun.noProject why`, never as `ready` (`Ideil/UI/EngineBridge/Poll.lean`, the step that builds the engine
item, from `ProjectInfo.warning?` and `ProjectInfo.check?`; design: `docs/design/project-settings.md`).

- **When.** Lake's lookup of the file (`lake --no-build setup-file`) named imports that are not built, failed,
  took longer than its limit, was stopped because trust was taken back, or printed output that could not
  be read; the dependencies are not downloaded; or the project's toolchain is not installed (route `missing`,
  below). When the engine started from an earlier answer (the project record, or the one kept for this file,
  also when it imports again) and Lake's own answer for this file now is still to come, the file reads as in
  the check: `⟳` on the tab and `⟳ [awaiting Lake]` in the engine item (`EngineRun.awaitingLake`), with no dash
  and no tick.
- **What is shown.** Errors found that way are shown as errors (`⊗N`); otherwise the tab shows `L?` (a dimmed
  question mark) with "Not checked with the project's settings: WHY (Lean: Restart Engine asks Lake again)"
  (`TabCheck.noProject`). The gutter shows errors, `sorry` and warnings, and neither the dash nor the tick, a
  second checker's acceptance included (`Ideil/UI/Chrome.lean` `declMark`). The status bar's engine item reads
  `idle [no project settings]` in the warning slot, and
  a check label that would carry `✓` reads `check: - (no project settings)` (`StatusBar.lean` `checkForm`, `checkNoProject`). `ideil-engine` queries print two
  `project:` lines and exit with status 3; `--check` gives no verdict (exit 3).
- **Tests.** `tests/pty/test_project_settings.py` (the real terminal UI: an import edited and not rebuilt in a
  project with `autoImplicit = false`, a slow lookup on both engines, a folder trusted while the editor runs,
  trust taken back during the lookup), `tests/engine/run.sh` lane `lookup`, `LeanTests/TabCheckStates.lean`,
  `LeanTests/VerdictOracle.lean` (the stand-in's operation that withholds Lake's answer).

## A qualifier: not every input watched (`·`)

A finished check counts as current only while IDEiL watches what it rests on. IDEiL watches the files the
import of its header read (of each module outside the toolchain's own library: the `.olean`, the
`.olean.server` and `.olean.private` of a `module` file, the compiled code `.ir.sig` and `.ir`), the native
libraries of the project that the engine's process loaded, and the project's settings. When IDEiL cannot
list or read one of them, a finished check is reported as `EngineRun.uncovered why`, never as `ready`
(`MARKS.md`, "The engine's verdict for a document"; design: `docs/design/proved-and-marks.md`, "A tick needs
every input watched"). What is not watched at all is stated in `MARKS.md`, "What is not detected" (items 3,
4, 5 and 15).

- **When.** The engine's answer is `InputsState.incomplete`: it did not read the header, a native library of
  the project changed after its process loaded it, or (a defence that Lean 4.36 does not reach) it cannot
  resolve a module its header imported to a build product. Or one of IDEiL's own engines answers
  `InputsState.untracked` for a check it states finished, which the bridge reads as a gap ("its engine
  listed no imports", `Poll.lean` `noListWhy`). Or the scan of the project's settings reached a bound or a
  file it could not read: more than 64 package folders, a settings file over 1 MiB, more than 8 MiB of them
  in all, a link or another kind of file, a file without read permission, a file that went away
  (`Project.SettingsScan.gap?`). Which files are the toolchain's own (not inputs) is decided by the folder
  they are in, by whole path components, never by a module's name: a project's own `Lean.Foo` is an input.
- **What is shown.** The neutral dot `·` (dim, never the success colour) with "No errors or warnings; not
  confirmed as current: WHY. IDEiL cannot watch every input of this check" (`TabCheck.uncovered`); errors,
  warnings and a rejection are shown as found. The engine item reads `idle [not confirmed: WHY]` in the warning
  slot, a check label that would carry `✓` reads `check: - (not confirmed)`, and the gutter shows neither
  the dash nor the tick.
- **Tests.** `tests/pty/test_verdict_ground.py` (a project module under `Lean.` and `LeanSearchClient.`
  rebuilt outside the editor; the private part of a `module` file rebuilt with its `.olean` kept),
  `tests/pty/test_verdict_currency.py` (a lakefile over 1 MiB), `tests/engine/run.sh` lane `lookup` (the
  inputs the engines list, a header not read, every part of a `module` file's build product),
  `LeanTests/ProjectSettings.lean` (the scan's coverage, a lakefile without read permission),
  `LeanTests/EngineInputs.lean` (the toolchain's folder by whole components, the parts of an import, the
  stamp of a loaded library), `LeanTests/VerdictOracle.lean` (the directed case `uncovered`: an engine that
  cannot list every input, and one that lists nothing), `LeanTests/TabCheckStates.lean`.

## Sketch values

The `Sketch` library computes exact values without a proof. A theorem of the form
`s.check values moot = true` states that the exact checker accepts these values with
these boundary exceptions. Only a current positive verdict for that theorem justifies
"proved" for this statement, at its ordinary theorem mark. By itself it establishes no theorem
about real coordinates, uniqueness, a profile or a solid. The words for it are "the exact checker
accepts these values".

The package `sketch-proofs/` proves what follows from it. The words below are for a theorem that is
stated and proved there, or in a file that imports it, and never for the checker equation alone.

- **"the constraints hold over the real numbers"**: `s.Satisfies moot values.drawing`, from
  `Sketch.check_sound`. Each choice holds too, or has its point on the boundary if it is listed as an
  exception (`moot`). Say so when the list is not empty. The two points of each line, segment and arc
  are at two places, and every radius is above zero. An angle is meant up to a half turn, and "on"
  and "tangent to" an arc mean its whole circle: the direction of an arc is not covered.
- **"this is the only solution with these choices"**: the values satisfy the sketch and every drawing
  that does agrees with them, from `Sketch.solve_unique` (the solver solved the sketch) or
  `Sketch.proposal_unique` (the checker accepts the solver's proposal). Both allow the choices that
  the solver lists as exceptions on their boundary. Say so when the list is not empty: such a sketch
  can have no drawing that meets every written choice. Never from
  `Sketch.check_sound`: the checker accepts many values for a sketch with a free point. Never without
  "with these choices": the constraints alone can have infinitely many solutions.

Neither says anything about a profile or a solid, and the app shows neither on its own. A fit from `SketchNumeric`,
its residual and degrees of freedom, and every drag preview are approximate.
A solid made from the rounded fit has approximate values in `#cad`, with the floating-point
warning. See `docs/design/sketcher.md`.

## The labels of a CAD value

The `#cad` command of the CAD view's library (`import CadView`; `docs/design/cad-command.md`)
reports leancad's values for a solid: its volume, its area, the counts of its boundary. These are
values, not statements, and none of the checks above applies to them. Each carries one of the labels
below, and no display gives a value the label of a stronger one. The labels do not change the meaning
of any word above.

- **proved.** Only a Lean theorem has it, under the rules above: the theorem's mark (a tick) after
  IDEiL's re-check accepted its current text. A theorem is linked to a solid by the attribute
  `@[cad_proves s]`, whose check requires an occurrence of `s` outside equalities `s = s`
  (`cadview/CadView/Cad/Link.lean` `mentions`). The link shows the theorem's name and statement
  beside the values. It gives no verdict on the theorem or the values. The tick appears on the
  theorem's tab and in the gutter (`MARKS.md`). It never appears in a message of `#cad`, a scene
  file or the CAD view. A message of `#cad` has the word for one kind of statement and no value: that a
  set of Mathlib is the solid shown, or lies between the two solids shown (`cadview/CadView/Cad/Shown.lean`
  `judge`). `#cad` adds the statement to the file as a theorem and says "Proved:" when it rests on Lean's
  three standard axioms alone and Lean's kernel accepts it again, with Lean's library, leancad's kernel
  and Mathlib taken as built, and the scan of the recipe finds no compiled code that need not compute
  the value of a constant (`implemented_by`, for example). Else it says "Claimed, not proved:" with the reason. The message says that
  it is not about the volume and the area.
- **exact, not proved.** A closed form from leancad's exact arithmetic (`4 - 1/16·π`) that no proof
  checks. It requires live authorization from a verified host. Lean's kernel must accept
  the complete recipe and eligible angle arguments for this term. A separate measuring
  program supplies the report. A memo hit requires the same checks. An ordinary import
  without verified startup can show only approximate measurements, with a warning.
  The command gives this label only when both boundary reports are exact
  (`cadview/CadView/Cad/Exactness.lean` `kernelWord`: leancad's own mark on the boundary,
  `LeanKernel.Brep.exactness`, is `exact`, and the boundary shows no traced curve and no end known
  only approximately) and the term uses no function of the weakening list
  (`cadview/CadView/Cad/Weaker.lean` `weakerList`: functions that round their input, operations that
  read the boundary of the solid they are given, functions that are given a boundary), nothing that
  works in floating point, no definition of its own with `implemented_by`, `extern` or `export` (the
  exception: the constructor index that Lean generates for a type of the file, with its
  `implemented_by` set once; an index of an imported module keeps the weaker label), no constant
  under whose symbol a declaration of its own is exported, no constant under whose symbol the
  process can hold code of a module that the file need not import (`heldUnder?`: a name under Lake
  or another part of Lean's toolchain, a module compiled in a package whose symbols begin as those
  of a package of the app's programs), no name that an earlier `#cad` of the same process saw
  exported or under such code, no copy of leancad other than the one the library was built with
  (`kernelDiffers?`), no `partial` definition of its own, no `opaque` constant of its own
  (unless its type is a type of types or fixes its value), no declaration of its own that the
  compiler runs in the place of a constant (a twin `Compiler.mkUnsafeRecName c` other than the one
  Lean makes for a recursive definition) and no constant that an initialization sets
  (`compiledOther?`), and no function of Lean's own library whose value rests on an opaque constant
  to which Lean's logic gives no value that compiled code computes (one that compiled code runs as
  other code, a `partial` definition, or one compiled from the value it was declared with;
  `opaqueCode`, `opaqueBelow`), as a complete scan of the term shows. A call of `LeanKernel.degrees`
  written in the term, with a closed angle that reaches nothing outside leancad and Lean's own
  library, needs a checked argument and two exact marks (`LeanKernel.degreesExactness`).
  Such a call does not count as a use of the list unless a `@[csimp]` lemma in force,
  declared outside leancad and Lean's library and whatever its proof, puts other code in
  the place of `degreesExactness` or of a function that the term names (`angleBlockers`).
  Where it appears: the information message of `#cad` (in the editor's
  diagnostics, the Infoview's messages and hover, and in a verified compiler's output); in the scene
  format, the label byte `exact` of a face or an edge (`docs/design/cad-scene-format.md`, "Labels").
  The CAD view reads no label from a scene: it shows every part of a scene as approximate, and never
  says "exact" (`docs/design/cad-view.md`, "Labels").
- **guaranteed.** Two numbers that the volume lies between, written as one number with
  a ±, computed by leancad from the recipe alone (`LeanKernel.Solid.volumeWithin`). Lean's kernel accepted the
  recipe for the term, and the separate measuring program computed the numbers. Theorems of leancad cover that
  calculation and the printed interval, with no condition that no program tests
  (`LeanKernel.Solid.volumeWithinUntil_spec`, `volumeWithin_shown`; `cadview/CadView/Cad/Report.lean`
  `boundsLabel`). It is a claim about the recipe as it is written down, so more words follow where the
  recipe is marked rounded or approximate, or can hold rounded numbers (`boundsWords`). It still rests on
  Lean, on the compiler and the libraries that made the program, on the code that writes and carries the
  numbers, and on the machine that ran it. Where the recipe or the program is not
  confirmed, the label is "computed bounds, not confirmed".
  The volume of a loft by itself has the word too where leancad's theorem `LeanKernel.Loft.stated_spec` is about
  the loft (`LeanKernel.Loft.standing`). It is then a claim about the solid between the outlines as they are written down,
  not about triangles, a STEP file or a solid that the loft is a part of. "Guaranteed for the corners as rounded" says that
  numbers of the outlines were rounded. "Guaranteed for the places joined as computed" says that
  the matching asks for places that leancad computes only nearly, as those in a direction from the centre of an
  outline: the claim is about the loft that joins the places as they were computed. Both can hold at once.
- **computed bounds, not proved.** The same beside the volume of a loft that the theorem is not about, with the
  reason in the message.
- **approximate.** Everything else: every decimal (also the one beside an exact closed form), the
  values of a solid that fails either test, and every picture or mesh, a whole scene included. The
  warnings of `#cad` say why at the part of the term that made it so. Where it appears: the messages
  of `#cad`, the label byte `approximate` of the scene format and the CAD view.

No label comes from the absence of an error: a refused solid, a failed boundary and a solid still
being computed have no values and no label.

A recipe that holds a number for which leancad's exact arithmetic is not right, as `Surd.ext 2 1 (-1)`
for 2 + √-1, has no values and no label either: `#cad` looks at each number of the recipe before
anything is measured (`cadview/CadView/Cad/NumberForm.lean` `badNumber?`) and shows an error at the
term, and one at the smallest part with that surface, that names the number and what is wrong with
it. The CAD view shows the same words instead of a scene or a picture.

A term that rests on `sorry` or on an axiom other than the three standard ones (an axiom of the
file, a proof by compiled code such as `native_decide`), through a proof that it or a definition
outside leancad and Lean's own library holds, or a `@[csimp]` lemma declared there that can act on
its code, is not evaluated: compiled code relies on proofs, and the compiler on such lemmas,
without checking them, so its values need not be the values of the term, and it can crash. `#cad`
shows an error at each part that brings such a proof in, naming the constant and its axioms
(`cadview/CadView/Cad/Weaker.lean` `unprovedProofs`), and no value: the solid has no label. A term
whose scan stopped at its budget (`cad.scanBudget`) is not evaluated either, with an error at the
whole term, since the scan has not seen every proof. Judging a proof by its axioms takes for granted
that Lean's kernel checked it, which a file can turn off (`debug.skipKernelTC`, item 1 above) or a
metaprogram can skip; so before it evaluates a term, `#cad` has Lean's kernel check again every
declaration that the term relies on outside leancad and Lean's own library
(`cadview/CadView/Cad/Recheck.lean` `recheck`), and a term whose reach holds one that the kernel
does not accept now, unsafe code (which the kernel checks without the rules that keep a proof
true), or more declarations than `cad.kernelBudget`, is not evaluated either, with an error at the
whole term that names the declaration or the count. "Exact, not proved" so rests on proofs that the
kernel accepted for this `#cad` and a new check of the proposed inputs. A metaprogram
that replaces the command, alters its state or writes its own messages can bypass the command
(`docs/design/cad-command.md`, "What is not detected"). A term is not evaluated either while the environment holds a declaration outside leancad and Lean's own
library under a name of the form that Lean's compiler gives to the code it makes for a definition
(`compilerNamedDecls`): compiled code is found by name, so `#cad` cannot tell which code runs. The
CAD view draws none of these: the CAD worker gives the words of the error instead of a scene or a
picture.

A term that gives a part of its recipe a box by hand (`LeanKernel.Solid.prim` with a box not written
`none`, `LeanKernel.Solid.mapped`, in the term or in a definition it reaches;
`cadview/CadView/Cad/Weaker.lean` `handBoxUses`) has the label approximate: leancad measures a part
by its box and does not check that the box holds the part. The warning says so at the part. A
`match` on `LeanKernel.Solid.prim`, with any shape of pattern, gives no box: the definitions that
Lean makes for it, which the scan does not look into (`madeForMatch`), only hand on the solid it
takes apart, its fields, the solid rebuilt from them, or, for a family indexed by a solid, the
index that the type of a constructor fixes, which is the solid taken apart unless a proof is false
(a term that rests on a false proof is judged by its axioms); a box that an alternative of the
match gives counts.

A term that gives its recipe a surface by hand (a constructor of `LeanKernel.Surf`, or a function of
leancad that makes a surface of what it is given, in the term or in a definition it reaches;
`cadview/CadView/Cad/Weaker.lean` `surfaceKinds`, `givesSurface`) keeps its label for a plane, a
sphere, a cylinder, a cone, a torus and a quadric. For every other kind the label is approximate:
leancad does not check all the numbers of such a surface, or is not known to measure every part of
one right. The warning says which, at the part. A solid that leancad's own constructors make of such
surfaces keeps its label.

What compiled code erases does not change a label: the scan of `#cad` reads the term, and the
definitions it reaches outside leancad and Lean's own library, without their proofs and types
(`keptParts`). A box given by hand, floating point or a function of the weakening list named only
in a proof, in the type of a bound variable or in the predicate of a subtype builds no part and
runs no code, so it does not make the label approximate, and the same term with another proof gets
the same label.

Where a recipe has no bounds from `LeanKernel.Solid.volumeWithin`, or `cad.bounds` is false, the
command compares the reported volume with other bounds that leancad computes for the recipe
(`LeanKernel.Solid.volumeBetween`, at the depth `cad.boundsDepth`;
`cadview/CadView/Cad/Report.lean` `compareWithBounds`). The comparison never makes a label
stronger, and no word of it says that a value is proved, checked or exact:

- **A contradiction.** A volume outside the bounds, or a negative volume or area: an error at the
  term, "leancad's reported volume of this solid, about V, lies outside the bounds that leancad
  computes for this recipe at depth N, from LO to HI. This is a defect of leancad (…), unless a box
  given by hand in the recipe does not hold its part.", or "leancad measured a negative volume for
  this solid, about V, which is wrong for every recipe.", and no value of the solid: it has no label.
  Where the term gives a part a box by hand, either error adds "This recipe gives a part a box by
  hand (NAMES): check first that the box holds the part."; where it gives a surface by hand, "This
  recipe gives a surface by hand (NAMES): check first that its numbers are those of a surface of its
  kind." The numbers are decimals (the bounds rounded outward). The bounds are never called proved:
  they are computed by compiled code, and leancad's theorem that makes them bounds
  (`Solid.volumeBetween_spec`) holds for recipes whose numbers are well formed (`Fit`, which `#cad`
  checks) and whose boxes hold their parts (`Boxed`, which it does not). A depth above 16 is refused
  with an error at the term, and no value.
- **Not compared.** A comparison that does not decide at its depth or does not finish in time, and a recipe for which leancad
  has no box that holds the whole of it (a part of a union, both parts of an intersection, or the
  first part of a difference gives none), or one that holds no point (a box given by hand whose
  lower corner lies above its upper one): the values with their labels, and a warning that begins
  "The volume of this solid was not compared with bounds". It is not a check passed.
- **Within the bounds.** The values with their labels, and no further line: the bounds go by the
  recipe's boxes, so a volume within them is not shown to be right.

**Tests.** `tests/engine/run.sh` lane `cad` (each label, leancad's mark, each sign of the boundary,
each entry of the weakening list, the angles of `degrees` that leancad marks exact and rounded,
floating point in the file's own code, the link check, the same messages in the matching private
`lean`; in `tests/fixtures/cad/VolumeBounds.lean`, a volume above and below its bounds, negative
volumes and a negative area, a comparison not decided, a recipe with no box, boxes given by hand on
each road, patterns on `prim` of every shape, and the largest depth); faults planted by hand (every
result labelled exact, the label without leancad's mark, every angle taken as exact, a link check
that accepts every theorem, an entry taken off the list, a check of the boundary taken out; the
comparison taken out, in `Float`, without the lower bound or the rule for a negative volume or area,
the depth out of the memo's key, the check of a box given by hand taken out, looking into types or
into the definitions that Lean makes for a `match`, its warning put at every part that names `prim`)
fail it (`docs/design/cad-command.md`, "Tests").

## Which build

Every report above is about one build: one Lean toolchain and one set of dependency revisions. A site made
from a port (another Lean version, another Mathlib) reports on the port. The Project Stats page says so:
"This page reports on one build, made with Lean v4.36.0 and the package revisions above. No other toolchain
or revision was checked." (`fork:src/VersoBlueprint/Commands/Stats.lean`).

## The engine routes

Which of the checks above exist depends on how a file is checked. IDEiL picks the route from the project's
`lean-toolchain` (`Ideil/Project/Engines.lean` `routeOf`, `route`): IDEiL's own toolchain (Lean 4.36.0, or none
named) uses IDEiL's engines; any other installed toolchain uses that toolchain's Lean server; a named toolchain
that is not installed (or a `lean-toolchain` that is empty, malformed or unreadable) uses IDEiL's own `lean`
outside the project.

| Route | When | No errors (1) | Kernel inline (2) | Second checker (3) | Declaration marks in the gutter | Imports watched | Strongest tab mark |
|---|---|---|---|---|---|---|---|
| Supervised engine, shared-runtime worker (`ideil-engine-rt`; the default) | project on 4.36.0, the toolchain's runtime libraries match the ones IDEiL was built with (`Ideil/Engine/SharedRuntime.lean` `verify`) | yes | yes, no word | the re-check on save | yes | yes: the worker lists the files its import read outside the toolchain's own folder and the native libraries it loaded (`Engine.inputs`); a check it cannot list in full shows `·` | `✓✓` |
| Supervised engine, built-in worker (`ideil-engine` as the worker process) | the same, when the runtime libraries differ (an automatic fallback, with a message) or `IDEIL_WORKER_RUNTIME=builtin` | yes | as above | as above | yes | yes | `✓✓` |
| Embedded engine (Lean inside IDEiL's own process; `IDEIL_ENGINE=embedded`) | on request; refuses a file whose imports bring precompiled code it cannot load (`Ideil/UI/EngineBridge/Config.lean` `createEngine`) | yes | as above | as above | yes | yes (`Ideil/Engine/Embedded.lean` `inputs`) | `✓✓` |
| External engine, plain `lean --server` (route `plain`) | project on another installed toolchain (for example 4.35.0 or 4.34.1) | yes | the project toolchain's own kernel, no word | none: `check: n/a (Lean v4.34.1)` (`Ideil/Engine/External/Limits.lean` `checkLabel`; `CheckRun.unavailable`) | no (`Ideil/UI/EngineBridge/Poll.lean`: no declaration statuses on the external engine) | **no** (`InputsState.untracked`): its files are checked again only when a build IDEiL started ends | the dash `–`, "no second checker on this route (v4.34.1)" |
| External engine on IDEiL's own toolchain (`lean --server` of Lean 4.36.0) | project on 4.36.0 when the file has more than 10,000 lines (`IDEIL_EMBEDDED_MAX_LINES`), has an `#eval` or a `#cad` under `IDEIL_EVAL_GUARD=external`, the embedded engine is past its import cap, or `IDEIL_ENGINE=external` (`Ideil/UI/EngineBridge/Config.lean` `guardEngine`) | yes | Lean's own kernel, no word | none: `check: n/a (external)` (`checkLabel`; `CheckRun.unavailable`) | no (`Ideil/UI/EngineBridge/Poll.lean`: no declaration statuses on the external engine) | **no** (`InputsState.untracked`): its files are checked again only when a build IDEiL started ends | the dash `–`, "no second checker on this route (external)" |
| External engine, lean-beam (route `beam`: `lean --server` with Beam's plugin) | project on Lean 4.36.0 or later whose toolchain carries the plugin (`Ideil/Engine/Beam.lean` `beamFrom`) | yes | as the plain server | none | no | no | the dash `–` |
| External engine on IDEiL's own `lean` (route `missing`) | the project names a toolchain that is not installed, or its `lean-toolchain` cannot be read | yes, **with IDEiL's 4.36.0 Lean, outside the project** (run in `/`, so imports from the project are not found and Lake does not run) | inline | none | no | no | `L?`: the route's warning (`Ideil/Project/Engines.lean` `missingWarning`, `createExternal`) is the engine's `ProjectInfo.warning?`, so a clean finished check is `noProject` (the qualifier above); with errors, the errors |

The same holds on routes `plain` and `beam` while the project's dependencies are not downloaded: IDEiL's warning
makes a finished check `noProject`. The lean-beam row, the `missing` row and the row of the external engine on IDEiL's own toolchain do not
appear in `MATRIX.md`'s pictures; these rows are read from the code named.
