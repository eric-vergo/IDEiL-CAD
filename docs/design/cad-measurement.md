# CAD measurement data

The `cad-measure` program reads one recipe from a pipe. Its only inputs are data. It takes no
command-line options, loads no project and has no command elaborator. Build it at the root
with `lake build cadview/cad-measure`. The source is `cadview/MeasureMain.lean`. The codec,
kernel check and selection policy are in `cadview/CadView/Cad/`.

## What a check establishes

`CadView.Cad.Measure.capture` receives one ordinary result. It saves the outcome and, for
a measurement, a bounded copy of its recipe. An ordinary refusal, failed boundary or contradiction
ends the calculation. No other computation can replace it with a measurement.

`MeasureBind.lean` reads the outgoing bytes with the same reader as the program. It constructs
expressions with fixed Lean constructors, including the result wrapper, every box corner, surface
orientation and radical. For a closed term `e` and the expression `q` from the bytes, the kernel
must accept a proof of `Eq e q` in the current environment. The first attempt uses
`Eq.refl q`. A mismatch can come from an opaque value whose type fixes it. The
command can use the projection's equality proof with `congrArg`. A list iterator
uses an opaque conversion inside the standard library. For a step on a list constructor
the corresponding library theorem gives its value. The command considers one layer of
named definitions and up to eight such rewrites. It never opens an opaque definition.
In a direct call of `degrees`, a nested square root can reach well-founded
recursion in the addition and multiplication of radicals. Its termination proof is opaque
to reduction. On a type mismatch the command can try another proof. It expands only
dependencies of `degrees` in `LeanKernel`, exposing at most 32 steps of the same
well-founded relation. Proof irrelevance makes that evidence interchangeable with the
original proof. A part can also compute with such a root outside the call, as a cylinder
whose radius is the cosine of 22.5° does. For that the command tries a third time and expands
in the same way every definition of `LeanKernel` that the term names. The kernel still has to
check the original term against the entire quoted recipe. All attempts use the same remaining budget. The temporary declaration and
the resulting environment are discarded. Each eligible closed angle has its own check at type
`Rat`. A part used for localization requires the same check against that part. All these checks
share a budget of 120,000,000 raw heartbeats on one task, with a recursion limit of 4,000 per
kernel call. Lean's kernel has a count of its own for the thread, over all its calls, of only some of the allocations.
So the checks run on a thread of their own (`onThread`), and each call gets the same limit, 2/5 of the budget. In the checks that were measured it stopped at 2.7 to 5.3 times its limit, that is at about the budget to
about twice the budget; with 3 to 5 GB for the whole program where it was measured. All
of them end at the deadline of the command (`Budget.within`): a task sets the token that the
kernel asks, at the deadline or when the command is cancelled. A check that is cut short confirms
nothing.

That equality concerns the inputs. It gives no theorem about volume, area or the meaning of a
solid. It also cannot identify a running program. The caller must establish the origin of the
command and the measuring program, keep permission current and suppress stale results.

The program measures a recipe with the function that `#cad` uses (`measureSolid`). Thus it looks at
every number of the recipe first. A number that leancad's exact arithmetic does not cover gives a
failed boundary with the reason, and no measurement (section "The numbers of a recipe" of
`cad-command.md`).

## Wire format

`MeasureData.lean` specifies the field and constructor order. All unsigned fields have the
least significant byte first. Both frames start with the size in bytes of the remaining data
(four bytes), then an attempt number, a document generation and a monotonic deadline in
milliseconds (eight bytes each). The payload excludes those 28 bytes.

* Each payload starts with ASCII `CADM`, version byte 3, the 40 ASCII characters of the pinned
  kernel revision, a 32-byte build identity, depth (one byte, 255 for
  no comparison), result kind (one byte) and number
  of angles (two bytes). The program echoes the build identity. Authentication is independent.
* Angle rows give the zero-based index (two bytes) and the rational value. The reply adds the
  angle mark to each row. Rows are consecutive. Distinct expressions may have equal values.
* Each constructor of a sum has a one-byte tag. Booleans use 0 and 1. An option starts with
  a presence bit in one byte. A list is a sequence of 1 and an element, terminated by 0.
  A natural number has a two-byte length and a minimal sequence of magnitude bytes, one for
  zero. A signed integer has a leading negative bit in one byte. Negative zero is invalid.
  A rational has a signed numerator and a positive denominator in lowest terms. Text has a
  two-byte length and strict UTF-8 with the single-line character rules of the CAD scene.
* The input after the angle table is an operation result. A plain solid uses the success
  branch. A note has constructor byte 5, the exactness mark, the ordered list of names
  (including duplicates) and one child. Each field participates in the kernel equality check.
  Solids and radicals have a preorder encoding with no references. The response
  after its rows is a refusal, a failed boundary, a contradiction or a complete measurement.
  The latter includes the exact value trees, enclosures, display forms, optional decimals,
  optional area, counts, marks, signs of floating point and comparison with bounds. A
  repeated value in an enclosure and its report must have identical constructor bytes and
  is transmitted once. A reader checks the structure and consistency of the fields. It
  writes the closed form of each value again from the exact value tree and compares the
  texts. A value with an arc cosine is the exception, because the choice between that
  function and its hyperbolic form can need the sign of a nested radical. The trusted
  program computes the values, and a reader does not repeat that computation.

A frame is limited to 4 MiB for input or 1 MiB for output, including the frame header. Each
read and write permits 65,536 nodes, counting each solid, radical, surface, list element and
integer magnitude. The combined depth of solid and radical trees is at most 256, each integer
has at most 4,096 bits, and each request has at most 256 angles. leancad's bounds on a volume can
be longer: the comparison uses them as they are, and the response holds them rounded outward
(`outward` and `outsideRounded` in `Report.lean`). The depth for the volume comparison is at most
16. These caps limit the data. They give no hard limit on process memory.

## The text and the import of a result

**The property.** No result of an older text or of an older import is shown as a result of the
present one. And each result that the present text gives is shown: an edit below a command does
not take its result away.

**What the editor shows.** A result is a message of a command, and an engine reports the messages
of the tree of its present run only (`Embedded.reportTree`). Lean's processor decides which commands
of the run before stand in that tree. It keeps the header when both headers read without an error
and are the same syntax at the same place. It keeps a command when the header and all commands
before it are kept, and the command is the same syntax at the same place, with the blanks and
comments after it. Each kept command thus has the present text up to its end and the present
import. A run with another header, an open and a restart make a new import, and `refresh` elaborates
every command afresh. Then no command is kept.

**To which text a kept command belongs.** It goes on in the run that started it. That run also
reads and elaborates the commands after it, with its own text, until the present run finds the
change. So three texts can have a part in one tree: a file is opened, a line is typed at its
end while the imports load, one more follows, and the run of the first text elaborates every
command. Such a command belongs to the present document, not to the text of its run: it has the
same document, the same import and the same text up to its end.

**What the host asks** (`Embedded.CadHost`). Each measurement gets a lease, and its result is
published only while the lease holds. The lease follows the same rule, so a kept command has one,
and it does not rest on what is shown:

- *The import.* A document is the file of one engine over one import. Each import that leads to the
  CAD library has the number of its document in its options (`internal.ideil.cadDocument`), and so
  has each command over it. A command of an older import has the number of a document that is no
  longer there.
- *The text.* When the measurement starts, the text of the command's run and the present text have
  to be the same up to the end of the command (`Embedded.changedFrom?`). When they are not, the
  label is the ordinary one. From then on each later text says at which byte it can first differ
  (`CadHost.Texts`). A byte before the end of the command ends the lease for good, also when the
  edit is undone.
- *The rest.* Another import, a run of every command afresh, the end of the engine, the end of
  trust, and a file of the import that changed while it was read end the lease, whatever the text
  is.

The command also asks the token that Lean sets for each command that it drops
(`Measure.Session.commit`). It says nothing when the lease ended or the token is set. Lean also sets
the token of the last command that it keeps, when the command right below that one changes. By then
the elaboration of the kept command has ended, so this stops only what it left behind, such as a
computation that takes longer than the command waits. For this reason the memo does not ask the
token when a computation ends (`cad-command.md`, "Cost").

The text and Lean's syntax differ in three places. Lean compares the header without the comments
and blanks after it, so a change there that leaves the first command at its place keeps every
command, and it ends no lease. (Those at the start of the file belong to the header, and to the
first command of a file without a header.) Text that the parser skips after an error is in no command. A change
of the same length there keeps the commands below, but not their leases: a measurement that was
under way gives no result, and one that starts later in the run before gets the ordinary label,
until the command is elaborated again. A command at the very end of its text can go on in what is
typed there: `#cad s` becomes `#cad s2`. Its lease holds, because each byte of it is still there,
but Lean drops the command and sets its token, so its result is not shown.

`LeanTests/TypedBelow.lean` compares `changedFrom?` with Lean's own processor for random edits, asks
the leases one by one, and types in files while both engines and the worker check them.

The worker of the CAD view has no lease, because its `#cad` measures nothing. A scene and a
picture have the version of the text that they show (`cad-worker.md`, "The supervisor").

A request for bounds on the volume is the four bytes `CADB` and then the request for a report. The
deadline of the attempt is the limit of the work, and the program writes what it has found shortly
before it. The answer is `CADB`, the header of the request, and either two rational numbers, whether they
are as close together as wanted and the number of cells looked at, or a sentence that says why there are
no bounds (`boundsReplyFrame?`). Numbers too long for the format are rounded outward.

A request about a loft is `CADL`, the build and the arguments of the call of `LeanKernel.Loft.through`
(`LoftRecipe`). The answer is `CADL`, the build, and the bounds or a sentence. This calculation cannot be
asked to end early, so the program is stopped at the deadline.

## Lifetime and use of results

A verified host installs the command through `installCadBridge` in `Dispatch.lean` during
startup, before reading the project. In a process with the compiled code of the library,
`Dispatch.lean` offers that function to the small module `Start.lean` when it is initialized, and
the host imports `Start.lean` alone and calls `start`. `offer` takes one function in the life of the
process. If another function was offered first, the initialization of `Dispatch.lean` fails. If none
was offered, `start` fails. In both cases the host has no verified command, and a measurement has
the weaker label. No program of the engine contains a module of the library, so the engine writes
out the type of its callback itself (`Bridge` in `Ideil/Engine/Embedded/CadHost.lean`). When it takes
`start`, Lean compares only the name of the type. The module `LeanTests.CadBridge` compares the
two types, and does not build when they differ.

For each command the host identifies the document (the generation
of a request) and supplies a guard, the lease, against edits and revocation (the section
"The text and the import of a result"). The guard covers publication of the final messages. A
command whose lease ended says nothing. Loss of verification allows only
an ordinary diagnostic. Importing `Command.lean` on its own supplies no authorization.

`MeasureParent.lean` starts the program by its absolute path with a fresh environment and
a private working directory. One calculation at a time can hold the process slot, and two of bounds have places of their own. The
command checks for cancellation while waiting for the slot and while using the pipes.
The supervising task reaps the program and joins the pipe tasks before releasing the slot.
`MeasureMemo.lean` shares 128 MiB per import among the keys and data of ordinary evaluations,
angle results and verified replies. Each kind has at most 64 entries. The first two kinds go in when
their computation ends, whatever became of the command that asked. A verified reply goes in only while
its command can show it.

The sender must retain its write handle until it has drained the response to EOF and seen a
successful exit. The program watches for loss of the pipe or an extra byte while measuring.
A separate watchdog limits the whole process after entry to 600,000 milliseconds. The
attempt deadline applies as soon as the program reads the attempt information. The program
flushes one frame and exits without waiting for the monitoring reader.

`MeasurePolicy.lean` accepts a completed response only for a checked payload. A cached response
requires a fresh binding of the full key. No permission or label goes in the cache. A clean
error suppresses ordinary values. When the two reports differ, the policy selects the complete
clean report, indicates the difference and preserves independent reasons for a weaker label.
Only two exact angle marks at the same checked row can clear the corresponding scan hit.
Both boundaries must allow an exact result, and the current scan must complete with no hits.
If confirmation is unavailable, an ordinary measurement can have only the approximate label
and must have a warning that explains why.

`tests/fixtures/cad/MeasureCache.lean` tries the memo with a made-up host: each order in which two
commands ask for one solid, lose their leases and see the computation end, and what a host hears of a
command that stopped waiting. `LeanTests/LeftRunning.lean`
types around a solid that is computed, in both engines, and `tests/pty/test_crash.py` does so in the
terminal editor.
