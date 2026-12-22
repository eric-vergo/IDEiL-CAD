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
share a budget of 200,000,000 raw heartbeats on one task, with a recursion limit of 4,000 per
kernel call. Cancellation propagates.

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

* Each payload starts with ASCII `CADM`, version byte 1, the 40 ASCII characters of the pinned
  kernel revision, a 32-byte build identity, depth (one byte), result kind (one byte) and number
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
  branch. Solids and radicals have a preorder encoding with no references. The response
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

## Lifetime and use of results

A verified host installs the command through `installCadBridge` in `Dispatch.lean` during
startup, before reading the project. For each command it identifies the current import and
generation and supplies a guard against edits and revocation. The guard covers publication
of the final messages. A stale generation gets no result. Loss of verification allows only
an ordinary diagnostic. Importing `Command.lean` on its own supplies no authorization.

`MeasureParent.lean` starts the program by its absolute path with a fresh environment and
a private working directory. One calculation at a time can hold the process slot. The
command checks for cancellation while waiting for the slot and while using the pipes.
The supervising task reaps the program and joins the pipe tasks before releasing the slot.
`MeasureMemo.lean` shares 32 MiB per import among the keys and data of ordinary evaluations,
angle results and verified replies. Each kind has at most 64 entries.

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
