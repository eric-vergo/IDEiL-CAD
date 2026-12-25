# The second checker: con-leche after a save, axioms and the Comparator audit

Elaborating a Lean file already runs Lean's kernel on every declaration, in the elaborating process, as the
language server does. IDEiL keeps that kernel on and claims nothing from it: no mark, no status item. It adds
one check that does not take that process's word, the **re-check on save**: the file's declarations are
exported with everything they use, and **con-leche**, a checker of the Lean toolchain, checks the export in a
process of its own. Its acceptance is the only source of a positive mark in the editor (the double tick `✓✓`,
the tick beside a declaration, `check: con-leche ✓ N`). Beside it IDEiL shows the **axioms per declaration**,
read from the environment, and offers the **Comparator audit**, a drafting aid that compares a challenge file
with a solution file. This note describes what each checks, by which program, from what input, and what stays
trusted.

The code:

- `Ideil/Kernel/Types.lean`: the data (`ElabResult`, `Verify.Checker`, `Verify.Outcome`, `Verify.Verdict`),
  kept apart from the functions so that the engine interface and the worker protocol can name and serialise
  them.
- `Ideil/Kernel/Verify.lean`: the export, the census of the export read back, the staged checker program, the
  rule of the verdict (`judge`) and the labels.
- `Ideil/Kernel/CheckerPins.lean`: the size and SHA-256 of con-leche, recorded when IDEiL is built.
- `Ideil/Engine/Types.lean` (`Engine.elabResult`, `Engine.verify`, `Engine.declStatus`, `Engine.auditDecls`)
  and `Ideil/Engine/Embedded/Status.lean`: what the engines hand the checks.
- `Ideil/UI/EngineBridge/Kernel.lean`: the background task and the merge of its verdict into the declaration
  marks.
- `Ideil/UI/Diff.lean`, `Ideil/UI/RunDiff.lean`, `Ideil/Edit/Diff.lean`: the diff view and the audit.

The manual's chapter `manual/Manual/Architecture/Kernel.lean` documents the modules; what the re-check
establishes and trusts, for a reader of the marks, is `docs/proved/VOCABULARY.md` §3 and §5. How its verdict
becomes marks, and how it is tied to one version of the text, is `proved-and-marks.md`.

## The problem

Lean's kernel inside the elaborating process is the first check, and it is not independent of what it checks:
the same process runs the project's macros, tactics and `initialize` blocks, and a file can keep a declaration
from the kernel altogether (`set_option debug.skipKernelTC true` with `Lean.addDecl`). A user who wants more
than that process's word needs a check that:

1. runs a different checker, in a different process, on a description of the declarations that does not
   depend on the elaborator's in-memory state being honest;
2. covers what the declarations rest on, not only the declarations themselves, without re-checking a whole
   Mathlib import closure on every save;
3. cannot be redirected to another program by the environment IDEiL runs in;
4. says plainly when it did not run, declined, gave no answer or ran out of time, and never turns any of those,
   or an answer about less than the file, into an acceptance.

## Why con-leche

con-leche is a checker for Lean exports written in Lean and shipped in the toolchain's `bin/`; IDEiL runs the
one of its own toolchain, Lean 4.36.0. Its `--help` states the theorem its verified mode (`--verified`, the
default, the mode IDEiL runs) is about: "the environment env holds no constant whose type is False" for a
stream the declaration fold accepts (`checkDecls .verified ds = .ok env`, `ConLeche.no_proof_of_False`,
`ConLeche/MainTheorem.lean`). The help names the model the proof goes through (`ConLeche.model_exists`, about
the fold `checkDecls`; "the graded model"), and says that a run with `--jobs` or `--progress` is covered as a
run without them. Its unverified mode (`--trusted`) is outside the theorem, and IDEiL never runs it.

What the theorem does not cover, and IDEiL therefore trusts when it shows an acceptance:

- **the build of con-leche**: the theorem is about its Lean definitions; what runs is their compiled code, with
  the Lean compiler, its runtime and the arbitrary-precision arithmetic library it links;
- **the exporter**: `LeanExport` writes the export in the engine's process, on the environment the elaborator
  built, beside the project's metaprograms; that the exported terms are what the source text means is the
  elaborator's work;
- **its prelude and pins**: every run installs con-leche's own prelude first (the help: "the six pinned basis
  blocks (Eq, Nat, PUnit, Empty, False, Quot) and the toolchain's Bool block"; its `--progress` lists `And` too,
  eight prelude records in all); a stream's copy that is the same declaration is dropped, one that differs is
  declined or rejected, as the help says. Mutual and nested inductive blocks are installed through models
  con-leche generates in its own process ("inductive blocks modelled in-process"), which it checks as ordinary
  declarations and does not count as records of the file.

What it declines (exit 2, with its words): a **use** of `sorryAx`, an axiom it tolerates: it checks every other
declaration, skips those that rest on `sorryAx`, and ends "declined (295 declarations checked, 1 skipped for
tolerated axioms) (--verified): 1 via sorryAx; first skipped: bad" (a stream that only declares `sorryAx` is
accepted, and its record is not counted); any other axiom it does not take ("not implemented yet: non-standard
axiom (evil) [at axiom evil, …]", among them the one `native_decide` adds for each use and an `axiom` a file
declares; when such a file also uses `sorry`, a second line "declined: skipped 1 declarations that use a
tolerated axiom (…)" follows); a prelude declaration that differs from its own; and an inductive block no
install route takes.

What it gives no answer to (exit 3): a usage error, an export it cannot parse (a file cut inside a line), and a
proof its fuel cannot follow. Measured on both toolchains' programs: `theorem deep : build 100000 = 100000 :=
by decide +kernel` (with `build` a structural recursion; `tests/fixtures/deep_decide.lean`), which Lean's
kernel accepts, ends with "internal error: fuel exhausted: whnfCore [at theorem deep._proof_1_1, …] t=4.3s"
and exit 3 (con-ron: "error: fuel exhausted: whnfCore", exit 3). IDEiL says
"con-leche gave no answer: fuel exhausted: whnfCore": no rejection, no acceptance.

What stays with Lean's kernel only: the imported modules a project builds with `lake build` (their own
declarations are checked when they are compiled; the re-check checks of them only what the open file uses), and
every file of a project on another toolchain (the external engine: Lean's own server of that toolchain, which
offers no in-process environment to export; the status bar says `check: n/a (Lean v4.34.1)`).

## The design

### What the engines hand the check

`Engine.elabResult` gives, once a version is fully elaborated, an `Ideil.Kernel.ElabResult`: the environment
after the imports and the environment after each command. The embedded engine reads it from its snapshot
chain; the supervised engine runs the re-check inside its worker process, so the environments never cross a
process boundary (`Engine.verify`). The external engine offers no re-check (`check: n/a (external)` on IDEiL's
own toolchain, `check: n/a (Lean v4.34.1)` for a project on that toolchain;
`Ideil/Engine/External/Limits.lean`).

### Which run the re-check judges: a fresh elaboration of the saved text

The re-check is what the double tick says of the saved file, so it must judge an elaboration of exactly the
saved text. An engine handed a changed text elaborates it incrementally (Lean's language processor): the
results of the commands before the first change are taken from the run before. That is sound for a command
whose result depends only on the text before it, and not for one that reads further: a `run_cmd` that reads
the file map (`getFileMap`), a macro or elaborator that looks at the source, a tactic that does. Such a
command keeps the result it had for the text before the edit. Found with a file whose `run_cmd` fails unless
a marker follows it: the marker deleted and the file saved, the incremental run kept "no error", the re-check
accepted the environment of that run, and the tab showed the double tick while `lean` rejected the saved file.

The design: **the fresh elaboration runs beside the incremental run**, in the same process (the embedded
engine; the supervised engine's worker runs the embedded engine).

- **The engine is handed the saved text.** `Engine.verify text` is the re-check of `text`: the bridge hands
  the text of the tab, which has no unsaved changes and whose text the engine holds (`recheckStep`).
- **A fresh elaboration of exactly that text, sharing the import.** `Embedded.sideRun` runs Lean's processor
  of the current document from the current run's snapshot cut back to its header
  (`Language.Lean.truncateToHeader`). This is the mechanism of `lean --incr-header-load`: the processor takes
  the header's processed snapshot (the imported environment, which is immutable and shared) when the header
  is unchanged, and elaborates every command afresh, taking nothing from an earlier run of a command (the cut
  snapshot holds no command). A changed header imports again. The run is judged once every one of its tasks
  finished (`judgeDoc`: export, con-leche, what the export leaves out).
- **The current run is judged as it is when it is already such an elaboration**: an open, a restart or a
  refresh of exactly that text, finished, with no text handed since (`freshGen`). That is the check after an
  open, and a save of an unedited file: no second elaboration. The bridge asks once even if the run has
  errors. A declaration can be independent of the errors. It gets a tick only for its own acceptance with
  its dependencies, while the tab continues to show the errors. If the run is no longer fresh but the
  saved text is current, the re-check elaborates it from the start. This can execute commands in the
  file again, under the same trust rules as the first run.
- **A separate export requires an explicit placeholder decline.** On exit 2 the checker must
  report the use of the `sorryAx` axiom or its skipped count via that axiom. A declaration name
  containing those letters is insufficient. The local exported types and bodies identify synthetic
  placeholders from error recovery, non-synthetic holes, or both. Unknown origins, other declines,
  rejections and failures do not lead to another export.
  `independentRoots` starts with elaborated, unambiguous, axiom-free declarations with constants and
  no omitted parts. Its ambiguity check compares the qualified names of actual constants
  after removing Lean's private prefix. A failed declaration can only exclude a name, using
  the conflict recorded by Lean or the original identifier in its command namespace, respecting
  `_root_` and macro scopes. Display strings, diagnostic text and opened namespaces play no role.
  The checker receives the original constant names, including private prefixes.
  It removes local users of every excluded constant by following reverse edges
  from both types and bodies. All constants of one declaration stand or fall together. It excludes local
  helpers outside eligible declarations. The separate export uses the same final environment,
  census, dependency closure, checker identity check and remaining checker timeout. A partial label
  requires an actual acceptance of that export. The file stays declined and the original full result
  and separate verdict travel together under the same version, worker and input checks.
- **The incremental run is not touched.** It goes on serving goals, diagnostics, the gutter and the
  declaration statuses while the fresh elaboration runs; nothing is cleared or held. A tab without errors or warnings
  shows `K⟳` until the re-check answers, and the double tick comes only from that answer.
- **The fresh elaboration's diagnostics are the engine's diagnostics of that text**, once it has finished and
  while the engine's current version is that text (`Engine.diagnostics`): so an error that only the fresh
  elaboration finds is shown, and the tab's own conditions (no errors, no warnings) are of the fresh run. An
  edit makes the incremental run's diagnostics the ones shown again; an open, a restart or a refresh forgets
  them.
- **What a re-check finds counts for one text over one import** (`sideEra` in `Embedded.create`). A run that
  starts every command afresh, or gives the document another text or another import, raises a number. A
  re-check takes that number when it starts, and its diagnostics count only while it is the present one. A
  re-check can go on for a long time after a restart: it waits for the import before, or for a slow command.
  Its messages are then those of the import before, such as a volume of `#cad` with the old height.
- **The re-check answers with the declaration table it judged.** The verdict and the complete table
  arrive together. The bridge takes both at the same operation epoch. No later incremental reply
  can replace the table under that verdict. Matching by name or line number would let a command
  that reads later text introduce another constant of that name, even one of another type. Taking
  the entire fresh table keeps the ranges and nested declarations with their own constants. It
  also leaves a valid declaration its tick when another command has an error.
- **A later save supersedes the re-check in progress**: the bridge starts the new one in its place
  (`RecheckStep.supersede`), the engine cancels the earlier elaboration (`supersede`, a ticket), and the
  earlier `verify` answers an error that says so (`supersededReason`), never an acceptance. An update of
  another text supersedes it too, and so do an open, a restart, a refresh and another import, also while the
  re-check still waits for the import (its answer would be dropped: the bridge takes an answer only at the
  epoch it was asked at). The bridge also takes an answer only from the re-check in flight
  (`Shared.checkOwner`).
- **A file reloaded from the disk is elaborated afresh** (`Engine.refresh`): the active tab's reload
  (`Hooks.onDocReloaded`), a hidden tab's new text sent to its kept engine (`sendHidden`), and a hidden tab
  shown again with a text its engine does not hold (`switchOp` with `clean`) go out as a refresh (a run of
  the processor from the snapshot cut back to its header), and the check after an open runs again on that
  run. So no mark of a reloaded clean tab comes from
  an incremental run that took results from the text before.
- **The Comparator audit reads a fresh elaboration of the saved text too** (`Engine.auditDecls (some text)`),
  and refuses a file with unsaved changes (`auditUnsavedText`).
- **Each queued run takes the processor when it is queued** (`startRun`): a run that read the processor when
  it started, behind an import, put the snapshots of the text queued before an open or a restart into the new
  processor, and the run of the new text was then labelled fresh while it had taken another text's results.
  The fresh elaboration uses the processor of the run it is cut from (`DocState.proc`).

The worker protocol changed with it (`Ideil/Engine/Protocol.lean`): `Req.verify` carries the text,
`Req.auditDecls` an optional text, and the mutation `Req.refresh` is new; `EngineStatus` no longer carries a
statement of a fresh run.

The cost of the fresh elaboration is the elaboration of the file's commands once more after each save that
follows an edit, beside the incremental run; the import is shared. Measured: the double tick about as long
after a save as the file's commands take to elaborate, a few MB more of the worker's memory, and no delay of
the marks of an edit made meanwhile (Measurements).

Alternatives considered:

- **A restart of the engine for each owed re-check** (a new processor, as an open): correct, and the design
  before this one. Rejected: the import is done again, and the restart clears the gutter, the goals and the
  diagnostics until the whole file is elaborated again, so every save of a long file shows nothing for that
  time (about 8 s after a save of a file of 30 commands of 200 ms, against 0.6 s for an incremental re-check).
- **A second worker process for the fresh elaboration**: it isolates the elaboration, and imports again in
  that process (twice the import's memory and time). Rejected for the shared import.
- **`Elab.IO.processCommands` from the header's command state**: it shares the import too, but it is not
  Lean's language processor: no snapshot tree, no info trees for what the export leaves out, other message
  handling. Rejected for the processor that `lean --incr-header-load` itself uses.
- **Re-elaborating only the commands that read the file**: which commands depend on later text is not
  decidable from outside (any elaborator, macro, tactic or plugin can read the source). Rejected.
- **A separate `ideil-engine --check FILE` on the saved bytes**: it reads exactly the bytes on disk, but needs
  the project's options from Lake for each save, imports again, and its findings would differ from the
  diagnostics of the tab's own engine. Rejected.

The other ways a mark of the saved file could rest on state that a fresh elaboration of the saved bytes would
not give, and why each gives none:

- **Open, restart, refresh, a worker replaced** (a crash, the watchdog, a new worker for the pool): the run
  takes nothing from an earlier run of a command; the supervised replay hands the same text again.
- **Queued runs**: each takes the processor it was queued with (above); the engine units `queuedSwitchTests`
  and `queuedRestartTests` hold an update queued behind an import, then an open of another file or a
  restart.
- **A tab switch** (`switchOp`): a verdict kept across the switch is of the same text version, and every
  verdict comes from a fresh elaboration of the text it names; a clean tab whose text its engine does not hold
  is refreshed.
- **A hidden tab** edited or reloaded from the disk: its re-check runs when it is shown, through the same step.
- **Session restore and a recovery copy**: the file is opened (a fresh run); a restored copy is an edit of
  the tab, so no re-check runs until it is saved.
- **Cached verdicts**: a verdict counts only at the text version (`editGen`) it was taken at and while the
  tab has no unsaved changes (`recheckAccepted`).
- **Imports rebuilt after the load**: the rule of the confirmed inputs (`docs/proved/MARKS.md`) takes the mark
  back and the engine opens the file again.
- **The external engine** has no re-check, so its tabs show no double tick; **`ideil-engine --check`** opens
  the file (a fresh run, judged as it is); **the generated sites** take their marks from a build of the
  project, not from an editor's engine.

### The re-check

`Ideil.Kernel.Verify.check` takes the environment after the last command and:

1. names the constants to judge (`judgedConstants`): every constant added after the imports, auxiliary ones
   such as `match_1` and equation lemmas included, without the unsafe ones and the `partial` definitions
   (`notJudged`), which Lean's kernel lets no safe declaration use (what this leaves out is the next
   subsection). A file with no constant left to judge (`example`s alone add none; so do `unsafe` declarations
   alone) is not re-checked: `check: n/a (the file declares no constant for the re-check to check)`;
2. exports them as NDJSON with the toolchain's own exporter (`LeanExport`, the code of `leanexport`):
   `dumpConstant` writes each constant together with every constant its type and value depend on, recursively,
   so the export holds the file's declarations **and their whole dependency closure**, imported constants of
   Mathlib and of Lean's own library included, and nothing else. `dumpConstants` runs the same
   steps as `LeanExport.dumpEnv` but starts from small hash maps;
3. writes the export into a fresh folder of mode 0700 (`Ideil.Rt.IO.createTempDir (mode := 0o700)`) while the
   exporter makes it, 1 MiB at a time (`exportTo`), and gives up at 1 GiB (`exportMax`, "Large exports",
   below); reads the file back, also 1 MiB at a time, and takes its census (`censusOf`): the declaration records it holds (`def`, `thm`, `opaque`, `axiom`,
   `inductive`, `quot` lines, con-leche's unit of count), the constants they name (an inductive record names its
   types, constructors and recursors), and whether the file ends with a newline after a whole JSON line. It goes
   on only when as many bytes were read as written, and the export holds a record of every judged constant and
   is complete (`coverageProblem?`);
   otherwise the verdict is an error, and no checker runs;
4. stages the checker (below) and runs `con-leche --verified --jobs=N FILE` with every `DYLD_` variable of the
   process unset, `N` half the machine's hardware threads, at most 8 and at least 2 (`jobsFor`), killed after
   30 s (`Config.checkTimeoutMs`) and one more millisecond for each 4 KiB of the export (`checkerTime`);
5. judges the run (`judge`), by the exit code first and the wording second:
   - **0** is an acceptance only when the output has con-leche's verdict line `con-leche: accepted N
     declarations` with `N` at least the declarations IDEiL wrote, counted as con-leche counts them
     (`Census.declarations`; "The count", below). Measured on both programs: con-leche exits 0 on an empty
     file, on a file of only the metadata line ("accepted 0 declarations") and on a file cut at a line
     boundary (a smaller count). Exit 0 without the line, with a smaller count, or with a rejection or decline
     line beside it, is an error, never a tick;
   - **1** is a rejection only with con-leche's rejection wording (`con-leche: invalid: …`; the declaration it
     names is read from its `[at theorem bad, …]` tag, `parseFailingDecl?`). Exit 1 with anything else, such
     as "uncaught exception: no such file or directory", is an error;
   - **2** is a decline. A placeholder decline identifies the local cause if known (the reason
     of the summary line is its detail and its counts, "1 via sorryAx; first skipped: bad (295 declarations
     checked, 1 skipped for tolerated axioms)", and the declaration named is the first one it lists as
     skipped), else `check: declined: REASON`;
   - **3** is no answer: `check: no answer: REASON`;
   - anything else (for instance 134 when the runtime cannot create a thread) is an error, and the kill at the
     time limit is a timeout.

   The reason is the first line that carries the wording the code calls for, else the first line that is not
   one of con-leche's progress lines (`parseReason`, `informational`).

`check` never throws: every outcome, an exception while exporting included, is a `Verdict` with the outcome,
the exit code, the count accepted, the records written, the constants judged, a one-line reason and the times.
`ideil-engine --check FILE` prints the verdict line and exits 0 accepted, 1 rejected, 2 declined, 3 no answer,
an error, an export over the limit or no checker, 4 a timeout (`Verdict.exitCode`); `--export FILE` prints the NDJSON; `--check-export
EXPORT NAMES` judges an export another program wrote by the same rule (`checkExport`; the proofs gate's, below).

### Large exports

A file that uses much of Mathlib has an export of hundreds of megabytes, because the export holds everything
that the file's declarations rest on. So:

- **The limit is 1 GiB** (`exportMax`). The exporter stops at the byte after it, no checker runs, and the bar
  says `check: too large: the file with all that it uses is more than 1073 MB, the limit of the second check`.
  That is no verdict and gives no tick.
- **IDEiL holds 1 MiB of the text at a time**, when it writes and when it reads back. Beside that it keeps the
  exporter's tables (which name, level and expression has which number) while it writes, and the names while
  it reads.
- **con-leche gets one millisecond more for each 4 KiB** (`checkerTime`): 30 s for a small file, 176 s for
  600 MB and 292 s at the limit.
- **The bar says what it waits for** (`Stage.label`): `check: running: writing the declarations for con-leche`,
  then `check: running: con-leche checks 597 MB`. The engine reports the stage in its status
  (`EngineStatus.checking?`). The supervised engine receives it as a push, like its other states.
- **An edit ends it.** The verdict of a text that is no longer on the screen is of no use, so the export stops
  at its next piece and con-leche is killed (`Watch.over`). The re-check runs beside the elaboration, so typing
  does not wait for it.

Measured with `ideil-engine --engine embedded --check` in `space/` (December 2026, an Apple M2 Ultra shared with
other builds, load above 60; one run each). *Own memory* is the peak of the process without the shared, mapped
library files (`peak memory footprint` of `/usr/bin/time -l`); it holds the import and the elaboration too, which
take about 1.0 GB.

| File | Export | Write it | Whole re-check | Own memory of the engine | con-leche |
|---|---|---|---|---|---|
| `Gallery/SketchedRing.lean` | 284 MB, 42,535 declarations | 15 s | 32 s | 1.2 GB | 0.8 GB |
| `Gallery/ORing.lean` | 596 MB, 67,178 declarations | 44 s | 92 s | 1.5 GB | 1.1 GB |

So the re-check adds about 0.3 GB for the first and 0.5 GB for the second to the engine, and con-leche about
1 GB for the time that it runs. Both grow with the export. At the limit of 1 GiB that would be about 1 GB in the
engine and 2 GB in con-leche: a calculation, no measurement. The numbers are for one file. Each open file has an
engine of its own, so the re-checks of two files can run at the same time.

### The count

The count is there so that an acceptance covers everything IDEiL wrote: a checker that read less than the file
must not be taken as having checked it. con-leche's `--help` defines its unit: "the stream's accepted
declaration records: one per def/theorem/opaque/axiom/inductive record the stream declared and the fold
consumed", a record dropped as an identical copy of a prelude record counted, the prelude's own records and the
records it generates for a modelled block not. Measured on the con-leche and con-ron of Lean 4.36.0 (both count
alike), on exports with and without each record, that unit differs from the plain number of declaration
records in exactly three ways, and `Census.declarations` follows them:

- the `quot` records (the exporter writes four: `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`) count as one, the
  copy of the prelude's quotient block, when the record of `Quot` itself is among them, and as none without it
  (an export of `Quot.mk 3` with ten records is "accepted 7"; with two, four or five `quot` records, 7; with
  the others but not `Quot`'s, 6);
- the axiom record of `Quot.sound`, part of that block, is not counted;
- the axiom record of `sorryAx`, which con-leche tolerates and builds in, is not counted (an export of one
  theorem with `sorryAx` beside it: 25 records, "accepted 24").

Records of modelled blocks are counted like any other (a file with a mutual and a nested inductive: 72 records,
"accepted 72", three blocks modelled). With these the count is exact on every export measured: the fixtures of
the kernel suite, a recursive definition whose closure holds the quotient block and `Quot.sound` (1,370 records,
"accepted 1366"), and the whole of Lean's `Init` and `Lean` (58,550 records, "accepted 58545"). An export whose
count the checker gives as smaller for any other reason is an error, never a tick.

### What the export leaves out

con-leche judges what the export holds, and the export holds neither of two kinds of constant, while a third
kind of command adds no constant at all. So an acceptance says nothing of them, and only Lean's own kernel can
have checked them:

- **`unsafe` constants** (`ConstantInfo.isUnsafe`): an `unsafe def`, an `unsafe instance`, a member of a
  `mutual` block that is `unsafe`;
- **`partial` definitions' bodies**: a `partial def X` adds an opaque constant `X`, which is exported and
  judged, and a helper `X._unsafe_rec` of `partial` safety that holds the body, which is left out;
- **`example`s**, which add no constant.

The compiler's copy `X._unsafe_rec` of a *safe* definition `X` (structural or well-founded recursion adds one) is
left out too, but its equations are those of `X`, which is judged, so it is no item (`compilerCopy`;
`unjudgedKind?` returns `none` for it).

**Detection** (`Ideil/Engine/Embedded/Status.lean`). `computeCmd` lists every constant a command added, internal
ones too. `Kernel.Verify.unjudgedOf` gives each left-out one to the declaration whose user-facing constant is the
longest prefix of its name. `statusesOf` attaches them to the command's declarations (`ownerIn`: the one whose
selection range holds the position, else whose range does, else the only declaration that can own one; among
several at one range, the one the constant's name ends in; an `example` owns none) and marks an `example`
declaration `exampleCmd`; the result is `DeclStatus.unjudged`, shown as `ideil-engine --decl-status` lines ending
` unjudged=unsafe|partial|example|discarded|unseen`. What no declaration owns gets an entry of its own at the
command (kind `other`), so the gutter shows `∅` there too. `scopeOf` walks the whole fully elaborated document and
gives `(judgedDecls, unjudged)`: every entry with an unjudged kind is an item (the most severe kind named,
`worstUnjudged`). `judgedDecls` counts the declarations written in the file (and the members of a `mutual`
block) every constant of which went into the export; a declaration a macro or a command elaborator made is not
counted there, but its constants are in the export and judged. The embedded engine's `verify` fills
`Verdict.judgedDecls` and `Verdict.unjudged` from the same document version as the export and gives an `error`
verdict, never an acceptance, when that scope cannot be read (a command not finished). The supervised engine runs
the same code in its worker.

**Examples are read from what Lean elaborated, not from what was written** (`foundOf`). Lean 4.35's
`Lean.Elab.Term.elabMutualDef` elaborates a set of def-like views inside `withoutModifyingEnv` exactly when one of
them has kind `.example`, and `Lean.Elab.Command.mkDefView` gives that kind to exactly the syntax
`Lean.Parser.Command.example`; that syntax reaches `elabMutualDef` only through the elaborators of `declaration`
and `mutual`. `Lean.Elab.Command.elabCommand` runs every command elaborator, and every macro step, inside
`withInfoTreeContext` with a `CommandInfo` node holding the syntax it was given (`elabCommandUsing`, and the macro
branch of `elabCommand`), and the language processor stores a command's complete tree, the parts elaborated in
tasks substituted, in `CommandElaboratingSnapshot.infoTreeSnap`. So every `CommandInfo` node of a declaration
holding an `example` (or of a `mutual` block holding one) is an example Lean elaborated: under `#guard_msgs in`
(which runs `elabCommandTopLevel` on its command and keeps the tree), under a command combinator (`open … in`,
`set_option … in`, `variable … in`), from a macro or `macro_rules` expansion, from `elabCommand` in `run_cmd`, an
`elab` command or a tactic (`liftCommandElabM` appends the trees of the command it runs). The command's own
examples (`declsOfStx`) are the root of its tree and are not counted twice.

Two more kinds come from the same tree. **A declaration's constant that was not kept** (`discardedDecl`):
`Lean.Elab.addPreDefInfo` records a binder `TermInfo` of a definition's constant after `addDecl`; one under a
declaration node (not an example) whose constant is not in the command's resulting environment was elaborated and
put back: `recall` (it elaborates a `noncomputable def _recall_…` inside `withoutModifyingEnv`), a command
elaborator that does the same. **A command not seen** (`unseenCmd`): its tree is missing, its root is not the
`CommandInfo` of the command itself (information trees switched off by an earlier command, which leaves the trees
empty; `set_option internal.cmdlineSnapshots true`, which drops the command's syntax from the snapshot), or
information trees are off when it ends. Each makes the file `K∅`, never `✓✓`. The root is the command itself
when its syntax has the command's kind and the same first token with a position (`firstTokenPos?`): a parser may
open a command with an atom it made up, which has none (Verso's lists begin with one, so a document's list block
is such a command), and such a command is told by its first token that has one; a command no token of which has a
position is never the root of a tree. Comparing the whole syntax was set aside: it costs as much as the command is
long, and the first placed token already tells two commands of one file apart. The end of the input elaborates
nothing and is never one; a hole of a tree (information Lean never filled in, as for a `decreasing_by` proof) holds
nothing to read and is not one either.

**What the tree cannot show, and stays a limit.** Code of a command elaborator (or of a tactic) that elaborates an
`example` and then removes the record of it: switching information trees off around it (`withEnableInfoTree
false`, or `enabled := false` set and put back by hand), emptying, replacing or putting back the information
state (`modifyInfoState`, `setInfoState`), putting its whole saved state back (`set s` after `get`), calling
`elabCommandTopLevel` after it (which empties the trees gathered so far in that command, and so also lowers the
count of examples found when a second one follows), or adding a declaration with `addDecl` and no declaration
syntax inside `withoutModifyingEnv`. The information state is the elaborator's own, open to any code a command
runs, and nothing outside it records an `example`. Nothing Lean keeps tells such a file from one without the example, so it
can show `✓✓`; what the tick covers then is exactly what it says, every declaration that stayed in the file's
environment, not what such code checked and threw away. The alternative of a hook in the elaborator (an entry of
IDEiL's in Lean's table of command elaborators for `declaration`, recording every example in a reference that no
state restore reaches) was set aside: it changes how every file is elaborated, it would have to keep Lean's
incremental reuse of declarations working, and it still misses `addDecl` called directly. Treating every command
whose elaborator is not Lean's own as not seen was set aside too: Mathlib's commands (`assert_not_exists`,
`alias`, `irreducible_def`, `notation3`) would put `K∅` on most files that use Mathlib.

**What is not an item.** Commands that are not declarations (`notation`, `macro`, `syntax`, `elab`,
`initialize`, `run_cmd`, `#eval`) are not declarations: the safe constants they add are exported and judged
(`#eval`'s own `_eval` definition, which it puts back, is no declaration of the file). Queries that elaborate a
term and keep nothing (`#check`, `#reduce`, `#synth`, `#eval`) make no claim and are no item. An anonymous
`instance` is a constant and judged; so are `private` declarations, a `theorem` inside `mutual` and an `opaque`.
An `axiom` makes con-leche decline the file. `@[implemented_by f] def g` is judged as `g` by its definition (what
con-leche sees is `g`'s kernel value); `f` is a separate declaration, `unsafe` when written so, and then an item.
A declaration under a command combinator (`open … in`, `set_option … in`, `variable … in`) gets no gutter mark of
its own (`declsOfStx` lists no declaration there); its left-out constants become an entry at the command, and an
`example` there is found in the tree and gets `∅` at its line. A name with macro scopes (a macro's `unsafe def
hidden`) is shown with them erased.

**What the displays say.** An acceptance with items is `CheckRun.acceptedExcept decls items`
(`Ideil/UI/EngineReport.lean`), not `accepted`: `DocVerdict.checkAccepts` (the rule of the tick) is false for it
and `DocVerdict.judgedAccepts` / `judgedAccepted` (the rule of the judged part) is true for both. The bar says
"check: partly judged: con-leche accepted N, M not judged (T ms)" with no tick; the gutter shows `∅`
(`UIKernelState.notJudged`, the codicon `eye-closed`, dim) beside a declaration that holds an item, and the tick
beside one all of whose constants were judged; the tab shows `K∅` (`TabCheck.partlyJudged`, decided in
`State.partlyJudgedTab`, dim, never the success colour) with "con-leche accepted N declarations of this saved
version; M items were not judged (…): not in the export, so only Lean's own kernel can have checked them". The
double tick `✓✓` needs the whole file judged. The words of the press avoid "is checked by Lean's own kernel
only", which `set_option debug.skipKernelTC` would make false; "can have checked" claims no more than the export's
absence (`docs/proved/OPEN-CHOICES.md`, item 12).

**Alternatives for the tab.**

- *Filter the gutter only* and leave the tab's double tick: the tab would then say "re-checked by con-leche,
  which accepted it" of a file part of which con-leche never saw, and a reader who looks at the tab alone would
  take the whole file as judged. Rejected.
- *Tick the tab regardless, with a note in the hover*: the tick is the one mark that means "both checkers"; a
  note in a hover is read less often than a mark, and a tick that sometimes covers less than the file would
  weaken it in every other file. Rejected.
- *No tick for a file with any unjudged item* (chosen for the tab), *with the judged declarations keeping their
  gutter ticks*: the tab says what holds of the whole file and the gutter says what holds of each declaration, so
  nothing the checker judged is hidden and nothing it did not judge is ticked. The cost is that a file with an
  recorded `example` or a `partial def` never shows the double tick. An acceptance of the judged part
  gives the tab `K∅` with the counts (`State.partlyJudgedTab`). With no constant to export, as in a file
  containing only `example : 1 = 1 := rfl`, there is no acceptance and the error-free, warning-free
  terminal tab shows `–` (`Verify.nothingToCheck`).

### Which checker program runs

Which toolchain folder is IDEiL's own is decided at run time (`Ideil.Rt.sysroot`, which `LEAN_SYSROOT` can
point elsewhere), so the folder could hold another program under con-leche's name. IDEiL therefore records,
while its own build compiles `Ideil/Kernel/CheckerPins.lean`, the size and SHA-256 of the `con-leche` beside the
`lean` that compiles it (the term elaborator `build_checker_pins%`, which hashes with `/usr/bin/shasum`), as a
constant of the program (`Ideil.Kernel.checkerPins`). Before each run `stageChecker` reads the program once
(the bounded reader, one more byte than the pin's size at most), compares the bytes it read with the pin, writes
those same bytes into the run's private folder, makes them executable for the user only, and runs that copy.
A program that differs, a missing one and a build that recorded no pin give `unavailable` with the reason, which
the editor shows as "no second checker" and never as a tick. In the test build only, the hook
`IDEIL_TOOLCHAIN` names a folder of stand-in checkers, which are run where they are and not compared
(`product-build.md`).

The run's private folder is `ideil-check-<process>-<time>-<count>` in the folder of temporary files, and holds
the export and the copy of the checker. The run removes it. A process that is killed during a run cannot, so
the app removes the folders of its own processes when it quits, after it has killed them, and each run
first removes the folders whose process is gone (`Verify.removeCheckDirs`; never through a link, and a
folder whose process cannot be probed stays).

What remains open: between the write of the copy and its start, a process running as the same user could replace
the file in the folder (mode 0700 keeps other users out, not the user's own processes, which `docs/SECURITY.md`
does not defend against). Nothing between the comparison and the start reads the toolchain's file again.

The cost, measured on this machine (Apple M2 Ultra): the first start of a copy the system has not seen takes
0.24 to 0.28 s, a second start of the same copy 0.00 to 0.01 s; the re-check of `tests/fixtures/ok.lean` (26
records) takes about 0.3 s in all, most of it that first start.

### Axioms per declaration

In the editor, each declaration's axioms come from `Lean.collectAxioms` on its constants, computed once per
finished command (`Embedded.computeCmd`), carried in `UIDeclStatus.axioms` and used by the declaration's
`sorry` status (`classify`) and by the audit. On Lean 4.35 `collectAxioms` answers for an imported declaration
from the axiom table its module records when it is compiled, so the answer trusts the imported `.olean` files.
The class of an axiom is read from its name (`Ideil.Project.AutoBlueprintCore.axiomClass`: standard, sorry,
compiler-trusted, other), which is also what IDEiL hands the site generator for each declaration of a site from
code (`docs/proved/VOCABULARY.md` §5). On a generated site, the axioms behind a "proved" are walked from the
terms of the loaded environment instead (`site-kernel-replay.md`).

con-leche declines any axiom outside its own pinned basis, so an export holding `axiom evil : False` is
declined, not accepted (`tests/kernel/run.sh`, `axiom-not-acc`); the axioms are shown separately all the same.

### The Comparator audit and the diff view

A Comparator challenge is a pair of modules: a *challenge* that states theorems with `sorry`, and a *solution*
that states the same theorems and proves them. The editor's audit is a drafting aid for such a pair while it is
being written; it is not the generated site's headline (`site-kernel-replay.md`) and not `lake comparator`.

- **Pairing** (`RunDiff`, `comparatorAudit`): the active file's sibling when it is `Challenge.lean` or
  `Solution.lean`, else the first `Challenge.lean` of the workspace scan with a `Solution.lean` beside it.
- **What is compared** (`Ideil.UI.Comparator.compare`, pure): each file is made active in turn and its engine
  asked for `Engine.auditDecls` (the final environment's user constants with declaration ranges, each with its
  kind, its type pretty-printed in the root namespace, whether it depends on `sorryAx`, and its axioms). Every
  challenge declaration must be in the solution under the same name (`Comparator.key` cuts the file-specific
  suffix of generated instance names) with an equal **printed** type (`typeText`, compared verbatim); no
  solution declaration may use `sorry`; none may use an axiom beyond `propext`, `Classical.choice` and
  `Quot.sound` (`Comparator.stdAxioms`). Solution-only declarations are listed as helpers and checked for
  `sorry` and extra axioms. Both answers must come from this audit. A tab identity, text generation, final
  newline and end-of-line sequence identify each input from request to comparison. A hash of the
  buffer lines alone misses a change of final newline or a reload of the same lines. An edit, a
  reload or a different worker can invalidate an outstanding answer. The error count comes from
  the same elaboration as the declarations. Before returning that answer the bridge asks the
  engine about its imports and checks its run number and the settings of its project.
- **The verdict**: "✓ Printed statements match: N declarations, 0 sorry, axioms of T: …" or "✗ Solution
  differs: …", one row per declaration in the Audit tab (Enter jumps to the solution's line). The word is
  "printed" because two different terms can print alike. The `✓` is shown only while an engine watches the
  imports of each of the two files, and those and the settings of the project are the ones of the audit
  (`State.auditUnheld?`). In every other state the rows say that the statements
  matched when the audit ran and why that is not confirmed now. An older toast never has a pass
  (`PxDialog.noteMessage`). The messages in "Notifications: Show Recent Messages" are records of the past.
- **The diff view**: a read-only diff tab (`DocKind.diff`) with the challenge on the left, the solution on the
  right. The alignment (`Ideil.Edit.Diff.diffWith`) strips the common prefix and suffix and aligns the middle by
  a longest common subsequence when the product of the two lengths is at most 4,000,000, else line by line, with
  the tab saying "too large to align, compared line by line". The same tab serves "Git: Diff with HEAD" and
  "Compare: Active File with…". A diff tab has no engine.

The audit needs IDEiL's own engines (embedded or supervised); on the external engine, with the engine off or on
a read-only file it says so and still opens the diff.

### The proofs gate

`scripts/proofs-check.sh` holds the theorems about IDEiL's code (`proofs/`) to the same checker: the constants
the package's modules declare (`lake exe ideil-proofs-check --names`, without unsafe and `partial` ones) are
exported with everything they use by the toolchain's `leanexport` (run by full path with `LEAN_SYSROOT` set, or
it would start a `lean` from `PATH`; a panic of the exporter fails the step), and `ideil-engine --check-export`
judges the export by the rule above. Its self-test requires the planted `ProofsPlanted.SkipKernel` (a theorem
added with the kernel switched off) to be rejected and `ProofsPlanted.Clean` accepted. Measured on this
machine: 1,855 constants judged, 12,972 records, a 111 MB export, accepted in 9.4 s at 8 workers.

### Stronger checks IDEiL does not run

`lake comparator` builds challenge and solution from source in a sandbox, compares their exports, checks the
axioms and replays the solution; it needs Linux (`bwrap`). IDEiL does not run it; the manual names it as the
stronger check.

## Alternatives considered

- **A Lean-written replay of the file's own declarations in the editor's process**, as a second route beside
  Lean's kernel. It takes the constants of imported modules as given, so a theorem proved from a forged
  constant of an import passes it; the export to con-leche covers that constant, and a single checker gives one
  meaning to the one tick. Rejected for con-leche alone.
- **Lean's own `leanchecker` on the export as a choice of checker.** Its acceptance carries no count that could
  be held against the records written, and it rests on the same C++ kernel as the elaborating process. Rejected:
  con-leche is the one checker, with a theorem about its verified mode.
- **Switching Lean's kernel off while editing** so that only the second checker checks. The language server
  checks with it, the declaration marks and errors of a file come from it, and a file that sets
  `debug.skipKernelTC` itself is still caught by the re-check. Rejected: the kernel stays on, and IDEiL shows
  nothing of its own for it.
- **Taking exit 0 as acceptance.** con-leche exits 0 on an empty export, on one of only the metadata line and on
  one cut at a line boundary. Rejected for the count and the census.
- **Running the checker by its path after comparing it** (a cache by path, size and modification time). A
  program replaced after the comparison, or one that keeps its size and time, would be run. Rejected for the
  staged copy of the compared bytes.
- **A copy staged once per process and kept.** It saves the first start's 0.25 s per save, but leaves a 10 MB
  copy in the temporary folder of every process that ran a re-check (each supervised worker), and needs a check
  of the kept copy before every run. Rejected for a copy per run, removed with the run's folder.
- **Exporting the whole import closure** for the re-check. Measured, it is a library-sized export per save (see
  Measurements). Rejected for the file's constants with their dependency closure.
- **For the audit, comparing source text or terms.** Equal source text can mean different things; comparing
  terms needs both modules in one environment, which they cannot share (they declare the same names). The audit
  compares what the engines print and says so; the site's headline compares terms and replays them
  (`site-kernel-replay.md`).

## Measurements

Where a figure below names no machine, it was not recorded.

- The size of an export, measured on the 4.35.0 toolchain in a Linux container with 4 cores, for a small test
  file: the whole import closure including `Init` was 57,921 declarations, 345 MB, checked by
  `con-leche --verified --jobs=2` in 52 s; the file's own constants with their dependency closure were 26
  declarations, 40 KB, checked in 0.02 s.
- con-leche's answers to exports that hold nothing of a file, on this machine with both toolchains' programs:
  an empty file and a file of only the metadata line, exit 0 and "accepted 0 declarations"; the first half of
  the lines of an export of `tests/fixtures/ok.lean`, exit 0 and "accepted 10 declarations" of its 26; the first
  half of its bytes, exit 3 and a parse error; a missing file, exit 1 and "uncaught exception: no such file or
  directory" (`tests/kernel/run.sh`).
- The staged copy and the proofs gate: above.
- **The fresh elaboration beside the incremental run** (December 2026, an Apple M2 Ultra shared with other
  builds, one-minute load 13.8 to 15.9; the test build, the supervised engine; one run of each; times from the
  key to the tab's mark, memory the worker's resident size from `ps`, sampled every 100 ms). A file of 30
  commands that each sleep 200 ms (about 6 s to elaborate): a save of an edit to the double tick 6.7 s (the
  design that restarted the engine for the fresh run took 8.1 s, and showed nothing of the file meanwhile;
  with an incremental re-check only, 0.6 s); the worker's memory 1298 MB at rest and 1303 MB at most during
  the re-check; an error typed 0.3 s after a save showed after 0.4 s, as with no save before it (0.4 s; with
  the restart, 8.1 s). A file that imports all of Mathlib (Mathlib `fc4f59e5`, its build on disk) and proves
  one theorem: a save of an edit to the double tick 0.9 s (the restart: 6.4 s to 9.8 s, its import again);
  the worker's memory 5551 MB at rest and 5555 MB at most during the re-check (the import is shared); an
  error typed after a save showed after 0.7 s, as with no save before it. The probe is the terminal test
  `test_edit_feedback_during_the_recheck` (it prints the same times for the 30-command file) and a scratch
  probe with the memory samples.

## What is tested

- `tests/kernel/run.sh`: `ideil-engine --check` with con-leche on fixtures (a correct file accepted with its
  count of records; files with `sorry` and with an axiom declined with their reasons; `deep_decide.lean` with no
  answer, exit 3), through the embedded and the supervised engine; `--checker off`; an unknown checker refused;
  a hand-corrupted export (a theorem retyped as `False`) fed to con-leche directly, which must not accept it;
  con-leche's own answers to an empty, a metadata-only, a cut and a missing export; and `ideil-kernel-test`.
- `LeanTests/Kernel.lean` (`ideil-kernel-test`): the rule on every answer above, the census of whole, empty and
  cut exports, the worker count, the comparison with the pin, the staged copy (in the private folder, with the
  pinned bytes; a program that is not the pinned one is not staged), and the real con-leche on hand-built
  declarations: a theorem added without any check whose proof does not prove it is rejected, well-typed ones
  are accepted with every record counted, a file that declares nothing is not re-checked. Large exports: the
  census of an export read in pieces of any size is that of the whole; the export written in pieces has the
  bytes of the exporter's text; at a limit one byte below, the re-check gives `tooLarge` and runs no checker;
  a re-check that nobody waits for stops in the export, and in con-leche, whose process ends; the stages come
  in their order.
- `LeanTests/EngineItemSwitch.lean`: the bar says each stage as the engine reports it, then the answer.
- `tests/engine/run.sh`: the shipped engine gives no verdict from a checker that is not the build's (a stand-in
  of another size, a copy with one byte changed); the Comparator fixtures audited.
- `tests/pty/test_kernel.py`: the check badge after open and after a save, `sorry`, no kernel item in the bar,
  `IDEIL_KERNEL` without effect and `--kernel` refused as an unknown argument, con-leche's no answer, the external engine.
- `tests/pty/test_verdict_currency.py`: a saved forgery is rejected; a theorem proved from a forged constant of
  an import is rejected by the re-check (`K✗`), with no tick anywhere.
- `LeanTests/VerdictOracle.lean`: the stand-in engines' re-check answers as con-leche does (an acceptance, a
  rejection, accepted 0, a short count, exit 3, exit 1 with an exception), judged by `judge`; none but the first
  gives a tick. Its stand-ins also run incrementally after an update (a command `R` keeps the result of the last
  fresh run), and their re-check elaborates the text it is handed afresh; the double tick is held to a fresh
  elaboration of the text, in every random run and in the directed cases `incremental`, a save with unsaved
  changes and a superseded re-check.
- The fresh elaboration behind the re-check: `LeanTests/Engine.lean` `freshCheckTests` (the re-check and the
  audit of an edited text judge a fresh elaboration, which finds the `sorry` the incremental run hid; the
  diagnostics are then the fresh elaboration's; a refresh), `supersededCheckTests` (a superseded re-check is
  an error that says so) and `queuedSwitchTests`, `queuedRestartTests` (runs queued behind an import, then an
  open of another file or a restart: six rounds each); `tests/pty/test_verdict_ground.py`
  `test_saved_file_verdict_rests_on_a_fresh_elaboration`, `test_fresh_check_of_a_file_that_imports_a_library`,
  `test_file_reloaded_through_a_hard_link_is_elaborated_afresh`, `test_file_reloaded_through_a_hard_link_while_hidden`,
  `test_audit_judges_the_saved_files_afresh`,
  `test_embedded_engine_switch_after_a_restart`, `test_embedded_engine_switch_after_a_save` and
  `test_edit_feedback_during_the_recheck` (the real engine and Lake, with the times printed); the hidden GUI flow
  `saved-verdict` (`tests/gui/fresh_verdict.txt`); the plants `recheck-while-dirty`, `verify-current-run`,
  `side-run-keeps-commands`, `superseded-counts`, `processor-read-late`, `reload-incremental` and
  `audit-current-run` of `scripts/verdict-plants.py`; the theorems of
  `proofs/IdeilProofs/UI/EngineBridge/Kernel.lean` about `recheckStep`.
- A re-check that goes on over an earlier import: `LeanTests/FreshImports.lean` `outlived` (a restart), `undone`
  (an edit of the header and its undo) and `beside` (a re-check that would import the CAD library again);
  `tests/pty/test_verdict_ground.py` `test_save_and_then_a_rebuilt_import_*` and
  `test_rebuilt_import_and_then_a_save_*` (a module built again in a terminal, in both engines).
- `LeanTests/Unit.lean`, `LeanTests/CheckedWords.lean`, `LeanTests/TabCheckStates.lean`: the diff, the audit,
  the merge of the verdict into the declarations, the labels and the words of every state.
- `scripts/verdict-plants.py`: the plants `accept-without-count`, `short-count`, `no-answer-rejects` and
  `no-answer-accepts` put each wrong reading of con-leche's answer into a scratch copy, and a stub check must
  fail on each; `unjudged-gutter`, `unjudged-tab` and `unjudged-dropped` do the same for the not-judged rule (35
  plants in all).
- The not-judged rule: `tests/kernel/run.sh` on `tests/fixtures/unjudged/` (`Unsafe`, `Example`, `Partial`,
  `Mixed` with namespaces, sections, a mutual `partial`, an `unsafe instance`, `@[implemented_by]`, `open … in`
  and `set_option … in`; `Recursion`, whose compiler copies are no item), under both engines;
  `tests/engine/fixtures/unjudged.lean` with `unjudged.status.expected` (the `--decl-status` lines);
  `LeanTests/CheckedWords.lean` section 6 (the words of each kind, the tab state, the bar's label);
  `LeanTests/TabCheckStates.lean` (the table of 1188 combinations includes `acceptedExcept`);
  `LeanTests/VerdictOracle.lean` (a stand-in text with `J`: its one declaration is `unsafe` and the stand-in
  checker accepts; the directed case `unjudged`; its property fails any tick over an unjudged declaration);
  `tests/pty/test_verdict_ground.py` (`test_unsafe_declaration_gets_no_tick`,
  `test_example_takes_the_tick_from_the_tab`, `test_partial_definition_gets_no_tick`,
  `test_file_with_only_judged_declarations_keeps_its_tick`); the pictures of the not-judged row of part 2 of `docs/proved/MATRIX.md`.

The theorems of `proofs/IdeilProofs/UI/EngineBridge/Kernel.lean` are about the bridge's step of an owed re-check
(`recheckStep`) as a rule over four Booleans; none is about the export, the fresh elaboration or the checker's
run, which the tests above hold. What is trusted when it accepts is listed above.

## Known limits

1. **The exporter is trusted** (above).
2. **The re-check covers the file's constants and what they use.** Imported declarations the file does not use
   are not checked by it; they are as the `.olean` files give them, checked by Lean's kernel when they were
   built.
3. **con-leche's build is trusted**: its compiler, runtime and arithmetic library are outside its theorem.
4. **con-leche declines a use of `sorryAx`** and any axiom outside its basis. The file remains
   declined even if a separate export of independent declarations succeeds.
5. **Deep computations may get no answer**: a `decide +kernel` proof Lean's kernel accepts can exhaust
   con-leche's fuel; the file then shows "con-leche gave no answer: fuel exhausted: …" and no tick.
6. **Unsafe constants, `partial` definitions' bodies and `example`s are not judged** (the subsection "What the
   export leaves out"). No safe declaration can use the first two, but the declarations themselves are only as
   checked as Lean's own kernel checked them, and the editor says so: `K∅`, `∅`, no tick of the whole file. A
   command that is not a declaration and adds a constant IDEiL cannot attribute to a declaration gets an entry of
   its own at the command; examples are found in Lean's information trees, and a command without one is not seen
   (`K∅`). An example elaborated by code that removes the record of it (the limits above) is not found, and a
   kind of constant that neither the export nor the scope names would be shown as judged: the first things to try
   to break (the questions on the not-judged rule in `docs/proved/QUESTIONS.md`).
7. **`parseFailingDecl?` reads the name the checker reports with `String.toName`**, so a name with `«»` escapes
   is split at its dots and may not match the declaration it names; the file is still rejected.
8. **The staged copy's window**: a process of the same user can replace the copy between its write and its
   start (above).
9. **The checker pin is taken from the toolchain IDEiL is compiled with**; a build on a toolchain without
   con-leche records no pin and then takes no verdict at all.
10. **The audit compares printed types**, so different terms that print alike pass; definition bodies are not
    compared; one challenge/solution pair per directory is found.
