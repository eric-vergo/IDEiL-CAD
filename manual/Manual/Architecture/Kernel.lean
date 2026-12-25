/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import Manual.Meta
import Ideil.Kernel.Types
import Ideil.Kernel.Verify
import Ideil.Kernel.BuildHash
import Ideil.Engine.Types
import Ideil.Engine.Embedded
import Ideil.Engine.Embedded.Status
import Ideil.UI.EngineBridge.Kernel

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open IdeilManual

#doc (Manual) "Kernel Checks" =>
%%%
tag := "arch-kernel"
htmlSplit := .never
%%%

When Lean elaborates a file, it already runs the kernel of Lean on each declaration, in the process
that elaborates, as the language server does. IDEiL keeps that kernel on, and claims nothing from
it: no mark and no status item. `Ideil.Kernel` adds one check that does not take the word of that
process: the *re-check on save*. IDEiL exports the declarations of the file with all that they use.
Then `con-leche`, a checker of the Lean toolchain, checks the export in its own process.

The acceptance of con-leche is the only source of a positive mark in the editor. For users,
{ref "marks"}[What IDEiL's Marks Mean and Do Not Mean] tells what the re-check establishes and what
it takes on trust.

The re-check does not cover the full import closure. For a Mathlib file, this closure is hundreds
of thousands of declarations. The re-check exports the constants of the file itself, together with
all that they use, directly or indirectly. Thus the checker also sees those declarations of the
imports, a few thousand for a typical Mathlib file. It does not see the remaining part of the
imports.

# The Re-Check
%%%
tag := "arch-kernel-verify"
%%%

{name}`Ideil.Kernel.Verify.check` takes the environment after the last command. It works in a new
private folder (mode 0700), and does these steps:

1. It names the constants to judge ({name}`Ideil.Kernel.Verify.judgedConstants`). These are each
   constant that the file added, auxiliary constants included. It does not name the unsafe
   constants and the `partial` definitions ({name}`Ideil.Kernel.Verify.notJudged`), which no safe
   declaration can use.
2. It exports them, with all that they depend on, as NDJSON with the exporter of the toolchain.
   The exporter writes to a private file while it works
   ({name}`Ideil.Kernel.Verify.exportTo`). IDEiL never holds the text of the export. It gives up at
   1 GiB ({name}`Ideil.Kernel.Verify.exportMax`): then no checker runs, and the check item says so.
3. It reads the file back in pieces and takes its census
   ({name}`Ideil.Kernel.Verify.censusOf`). It continues
   only when the export holds a record of each judged constant and ends in a complete last line
   ({name}`Ideil.Kernel.Verify.coverageProblem?`). The reason is that con-leche accepts an empty
   export, and an export cut at a line boundary, with exit status 0 and a smaller count. Thus the
   count alone proves nothing.
4. It stages the checker program (below). It runs `con-leche --verified --jobs=N` on the export,
   with `N` from {name}`Ideil.Kernel.Verify.jobsFor`. The time limit is 30 seconds, and more for
   a large export ({name}`Ideil.Kernel.Verify.checkerTime`).
5. It judges the run ({name}`Ideil.Kernel.Verify.judge`), by the exit status first and the wording
   second.

The rule of the verdict:

: Exit 0

  An acceptance only with the line "accepted N declarations" of con-leche, and `N` at least the
  number of declarations written, counted as con-leche counts them. Without this line, an error.

: Exit 1

  A rejection only with the wording `invalid:`. An uncaught exception, such as a missing file, is
  an error.

: Exit 2

  A decline can come from `sorryAx` or an unsupported axiom.
  {name}`Ideil.Kernel.Verify.Verdict.sorryCause` distinguishes a hole from a placeholder inserted
  by error recovery. A checker diagnostic alone leaves the origin unknown.

: Exit 3

  No answer: its fuel ran out, or a usage or parse error.
  {name}`Ideil.Kernel.Verify.noAnswerWords` gives the words. It is never a rejection.

: All other cases

  An error. A run killed at the time limit is a timeout.

The rule is a pure function, so this page evaluates it:

```lean (name := judgeEx)
open Ideil.Kernel.Verify in
#eval do
  let ok := "con-leche: accepted 24 declarations\n"
  let fuel := "con-leche: fuel exhausted: whnfCore"
  let dec := "con-leche: not implemented yet: " ++
    "use of the sorryAx axiom in value of bad"
  IO.println (judge 24 2 (some 0) ok "").label
  IO.println (judge 24 2 (some 0) "" "").label
  IO.println (judge 24 2 (some 3) "" fuel).label
  IO.println (judge 24 2 (some 2) "" dec).label
```

```leanOutput judgeEx
check: con-leche ✓ 24 (0 ms)
check: error: con-leche exited 0 without its verdict line
check: no answer: fuel exhausted: whnfCore
check: skipped: sorryAx in the export
```

Small parsers read the output of the checker, and you can test each one separately
({name}`Ideil.Kernel.Verify.parseAccepted?`, {name}`Ideil.Kernel.Verify.parseReason`,
{name}`Ideil.Kernel.Verify.parseFailingDecl?`):

```lean (name := kernelParseEx)
open Ideil.Kernel.Verify in
#eval
  let out := "con-leche: invalid: type mismatch " ++
    "[at theorem Foo.bad, fold position 302] (--verified)"
  (parseReason 1 out "", parseFailingDecl? out)
```

```leanOutput kernelParseEx
("type mismatch", some `Foo.bad)
```

{name}`Ideil.Kernel.Verify.check` never throws. Each outcome, also a timeout or an exception during
the export, is a {name}`Ideil.Kernel.Verify.Verdict`. The verdict holds these items:

* the exit code
* the number of declarations accepted, the records written and the constants judged
* a one-line reason
* the declaration that the checker names, when it names one
* the time used for the export and for the check.

The editor runs the re-check on a background task after each save. It also runs it one time after
you open a file or restart its engine. {name}`Ideil.UI.EngineBridge.checkedResult` gives the check
item of the status bar. The engine gives the re-check what it elaborated through
{name}`Ideil.Engine.Engine.elabResult`, and runs it through {name}`Ideil.Engine.Engine.verify`.
Only an engine that holds the environment can do this: the embedded engine, and the worker of the
supervised engine. The external engine gives no second check.

The re-check examines only a *fresh elaboration* of exactly the saved text: one that uses no
result of an earlier elaboration of a command. After an edit, the engine elaborates
incrementally: it keeps the results of the commands before the first change. A command whose
result depends on text after it (a command that reads the whole file) then keeps a result that
the saved text does not give. Thus the bridge gives the engine the saved text
({name}`Ideil.Engine.Engine.verify`), and the engine elaborates that text again beside its own
run ({name}`Ideil.Engine.Embedded.sideRun`). It starts from the snapshot of its run cut back to
the header, so the import is shared and each command is elaborated again. If the current run is
already such an elaboration of that text, the engine examines that run. The own run of the engine
continues to give the goals, the diagnostics and the marks of the gutter. When the fresh
elaboration is complete, its diagnostics are the diagnostics of the engine while the engine holds
that text. The verdict comes with the complete list of declarations of the fresh elaboration.
The bridge uses the ranges and constants of that list for the marks in the gutter. A command
can read text later in the file and introduce a different constant of the same name.
A later save, or a version of a different text, supersedes a re-check in progress: its
verdict is then an error, with the reason {name}`Ideil.Engine.Embedded.supersededReason`, never
an acceptance. The bridge starts an owed re-check only for a tab without unsaved changes, when the
engine can be asked ({name}`Ideil.UI.EngineBridge.recheckStep`). Until the re-check answers, the
check of the tab is `pending`. The theorems of
{file}`proofs/IdeilProofs/UI/EngineBridge/Kernel.lean` state this rule of the bridge as a rule over
four Boolean values. The engine units of {file}`LeanTests/Engine.lean` test the fresh elaboration.

IDEiL names what the export leaves out next to an acceptance
({name}`Ideil.Kernel.Verify.Verdict.unjudged`). A file with any such item has no double tick. The
engine lists the items from the same document version ({name}`Ideil.Engine.Embedded.scopeOf`):

* an `unsafe` constant or the body of a `partial` definition, read from the constants that each
  command added
* an `example`, read from the information tree of Lean for each command
  ({name}`Ideil.Engine.Embedded.foundOf`). The tree records each command that Lean elaborated,
  with its syntax. Thus the engine finds an `example` written in the file. It also finds an
  `example` under
  `#guard_msgs in`, from a macro, or from `elabCommand` in `run_cmd` or in an `elab` command.
* a declaration that Lean elaborated whose constant did not stay in the environment
* a command whose tree is missing, which is not seen.

When con-leche declines the file for a local placeholder, the engine can also check a separate
export of {name}`Ideil.Engine.Embedded.independentRoots`. It excludes declarations with errors,
holes, axioms, ambiguous ownership or omitted parts, and removes their local users transitively.
Two declarations written as `p` in different namespaces can both be checked. An attempt to
redeclare `One.p` as `p` inside `namespace One` excludes that declaration and its users from
the separate check. The checker receives the original qualified names, including private prefixes.
The exporter includes the full dependency closure. Both results and the fresh status table
travel in one {name}`Ideil.Engine.Checked`. {name}`Ideil.Engine.recoveryVerified` decides which
rows the separate acceptance covers. The original file verdict remains a decline.

The engine does not find code that elaborates an `example` and then removes the record of it.
{file}`docs/design/second-checker.md` lists those routes.

{name}`Ideil.Kernel.Verify.checkExport` runs the same rule on an export that a different program
wrote. The proofs gate uses it (through `ideil-engine --check-export`) on the export of the
constants of the {file}`proofs/` package that `leanexport` makes.

# Which Program Runs
%%%
tag := "arch-kernel-pins"
%%%

The folder that holds the checker is the `bin` of the toolchain. {name}`Ideil.Rt.sysroot` finds it,
`LEAN_SYSROOT` can name a different one, and in the test build {env}`IDEIL_TOOLCHAIN` can. IDEiL
takes a verdict only from the program with which it was built. {api}`Ideil.Kernel.CheckerPins`
records the size and SHA-256 of `con-leche` while IDEiL is compiled
({name}`Ideil.Kernel.checkerPins`).

{name}`Ideil.Kernel.Verify.stageChecker` reads the program one time and compares those bytes with
the record ({name}`Ideil.Kernel.Verify.pinMismatch?`). It writes the same bytes into the private
folder of the run, and runs that copy. Thus what runs is what was compared. These cases give the
verdict `unavailable` with the reason, never an acceptance:

* a missing program
* a program that is different
* a build that recorded no pin.

One gap remains. Between the write of the copy and its start, a process of the same user can
replace the copy.

# Design Notes
%%%
tag := "arch-kernel-design"
%%%

The data types are in {api}`Ideil.Kernel.Types`, separate from the functions. Thus the engine
interface can name them, and the worker protocol can send them as JSON, without an import of the
checker. The exporter prints to standard output, so IDEiL runs it in `IO.FS.withIsolatedStreams`.
This function captures that output on the calling thread only. This is one of the few uses of
`IO.FS` of the toolchain that the purity ledger permits. The reason is that only the runtime can
redirect its own output streams.

# Testing
%%%
tag := "arch-kernel-tests"
%%%

{file}`tests/kernel/run.sh` runs `ideil-engine --check` with con-leche on fixtures:

* A correct file is accepted.
* Files with `sorry` and with an axiom are declined, with their reasons.
* A `decide` proof that uses all the fuel of con-leche gets no answer, never a rejection.

The script also gives a hand-corrupted export to the checker directly: a theorem with its type
changed to `False`. The checker must not accept it. The script also checks what con-leche answers
for exports that hold nothing of the file.

`ideil-kernel-test` ({file}`LeanTests/Kernel.lean`) holds these tests:

* the rule on each such answer
* the census
* the comparison with the pin
* the real con-leche on declarations built by hand against `Init`.

The suite is not part of {file}`scripts/qa.sh`, because the checker must be in the toolchain.

# Modules
%%%
tag := "arch-kernel-modules"
%%%

: {api}`Ideil.Kernel.Types`

  `Checker`, `Outcome` and `Verdict` of the re-check, `ElabResult`, and their JSON instances.

: {api}`Ideil.Kernel.Verify`

  * the export, its census and the staged checker program
  * the rule of the verdict and the parsers of the output of the checker
  * the badge and verdict lines.

: {api}`Ideil.Kernel.CheckerPins`

  The size and SHA-256 of the checker program, recorded when IDEiL is built.

: {api}`Ideil.Kernel.BuildHash`

  The SHA-256 of the files of the toolchain while IDEiL compiles
  ({name}`Ideil.Kernel.BuildHash.sha256Files`). The build-time pins of the checker programs and of
  the libraries of the shared runtime use it.
