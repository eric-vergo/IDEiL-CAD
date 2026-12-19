# The `#cad` command and its labels

A Lean file that imports `CadView` (the library of the package `cadview/`, which comes with the app:
`docs/design/bundled-libraries.md`) can write `#cad t` for a solid `t` of leancad. While the file is
elaborated, the command evaluates the solid and reports what leancad computes for it as ordinary
messages at places in the source, so that every editor shows them, IDEiL and plain `lean` alike. Each
value carries one of two labels, "exact, not proved" or "approximate"; the word "proved" belongs to a
Lean theorem that IDEiL's re-check accepted, and `#cad` never says it.

The code is in `cadview/CadView/Cad/`:

- `Command.lean`: the command, the option `cad.timeout`, the memo, the search for the refused part,
  the warnings;
- `Exactness.lean`: leancad's word on the exactness of a boundary (`kernelWord`);
- `Weaker.lean`: the functions whose use makes the label weaker than leancad's word (`weakerList`)
  and the scan of a term (`scan`);
- `Report.lean`: what leancad gives for a solid and its words (`reportText`);
- `Record.lean`: the record that each `#cad` leaves in the environment;
- `Link.lean`: the attribute `cad_proves` and its link check.

The package depends on leancad and imports nothing of IDEiL, so it builds alone (`lake build` in
`cadview/`) and works with plain Lean. The layer table (`scripts/layers.txt`) puts these modules
and the root module `CadView` in the layer `Cad`, which no layer of IDEiL may import; IDEiL's own
modules import the scene format (`CadView.Scene`, `docs/design/cad-scene-format.md`) alone.

## What the command shows

`#cad t` takes a closed term of type `LeanKernel.Solid` or `LeanKernel.Res LeanKernel.Solid` (the
result of an operation, which is a solid or the reason leancad refused it). Any other term is an
error at the term that names its type.

- **Values.** One information message at the term:

  ```
  leancad measured this solid:
  volume 4 - 1/16·π: exact, not proved (about 3.803650: approximate)
  area 22 + 1/4·π: exact, not proved (about 22.785398: approximate)
  boundary 6 plane faces, 2 cylinder faces, 16 edges, 8 vertices: exact, not proved
  Exact, not proved: closed forms from leancad's exact arithmetic. No proof checks them.
  ```

  Every value says what was computed and carries its label; no number stands alone. A decimal is
  always "approximate", also beside an exact closed form. When the label is approximate, the closed
  form is left out and only the decimal is shown ("volume about 19.739209: approximate").
- **A refusal.** An error at the smallest part of the term whose own value leancad refuses:
  "leancad refused this part: a cylinder with no radius or no length". The parts are the subterms
  that the elaborator gave a place in the source (its information trees) and that are closed solids.
  They are searched from the outside in: the first refused part directly inside a refused part is
  searched again, until no part inside is refused. A refused part that is a use of a definition
  outside leancad and Lean's library is looked at one level down: the definition's body is unfolded
  once and searched in the same way by its terms, and the message names the refused part of it and
  the definition's line: "leancad refused a part of badPart (line 27), ball (vec 0 0 0) 0: a ball
  with no radius". Each part's own refusal (`LeanKernel.Solid.no`, or the error of an operation) is
  cheap: it does not build a boundary.
- **A failure of the boundary.** When leancad accepts the recipe but cannot build or measure its
  boundary, the failure belongs to no single part: an error at the whole term with leancad's reason,
  which names the surfaces in words ("leancad did not build or measure the boundary of this solid: a
  crossing with no round cylinder in it is not measured").
- **Why the values are approximate.** A warning for each reason, at the smallest part of the term
  whose surfaces include the surfaces that the reason is about (`LeanKernel.Surf.same`), else at the
  whole term; and a warning at the smallest part that uses a function of the weakening list, naming
  it and, when it is reached through a definition, that definition ("turnedPart uses
  LeanKernel.degrees, which rounds an angle …"). The words say plainly why the label is weaker.
- **Linked theorems.** When theorems are linked to the term (below), the information message names
  them and adds what their axioms rule out: "it uses sorry, so it is not proved", "it rests on
  compiled code, so it is never shown as proved", "it rests on the axiom X, so it is never shown as
  proved". It says that whether each is proved is the mark beside it, and that the message is not
  that verdict.

The messages do not depend on the time a computation took, so the same file gives the same
messages in every engine and in plain `lean`.

## The labels

The three labels of the CAD work are defined in `docs/proved/VOCABULARY.md` ("The labels of a CAD
value"); this section says how the command decides them.

**exact, not proved** needs both of these, and anything that cannot be decided counts against it:

1. leancad's word on the boundary is exact (`kernelWord`). leancad's report does not say whether
   floating point was used, so `Exactness.lean` reads the boundary for every sign of it that it can
   see: an edge on a traced curve, an edge whose ends are known only approximately, a pair of
   surfaces of the recipe that meet in no curve that leancad writes exactly (leancad's tracer
   decides what is kept there even when no traced edge remains), and a vertex on fewer than three
   surfaces of the recipe (leancad places such a vertex at a nearby rational point). This is the one
   place that turns the checks into a word; when leancad marks its reports itself, its mark replaces
   the test there.
2. The term uses no function of the weakening list (`weakerList`), as far as the scan sees, and
   the scan is complete. The scan follows the term and, transitively, the values of the definitions
   it uses (the bodies of `partial` definitions and the functions that `implemented_by` names too),
   down into leancad's own, and stops at a budget of 200,000 constants. The list, with each reason:
   - functions that round their input: `degrees` (an angle whose cosine and sine are not square
     roots becomes a nearby rational rotation) and `acosDeg` (an angle to about thirty places). A
     `degrees` with a closed argument whose rotation is exact could be told apart once leancad
     offers a check of it; until then every use weakens the label;
   - operations that read the boundary of the solid they are given and take it as exact even when
     leancad found it in floating point: the chamfers (`bevelled`, `bevelledEach`, `bevelledTo`),
     the rounds (`blended`, `filleted`, `eased`, `rounded`, `opened`, `filled`), drafts
     (`drafted`), the edits of single faces (`edited`), shells (`shell`, `hollowed`, `wrapped`),
     the offsets (`sharply`, `grown`, `grownRod`, `shrunk`, `Sheet.thickened`), and `boxed` and
     `unite`, which decide from a boundary.

   `uncoveredReaders` lists the functions of leancad that return a solid, reach the construction of
   a boundary and are covered by no entry; the tests require that list to be empty, so a new reader
   in a later leancad cannot go unnoticed.

**approximate** is everything else: every decimal, every value of a solid that fails either test,
and every picture or mesh (the scene format has no other label for a whole scene).

No label comes from the absence of an error. A refused or failed solid has no label, and a solid
that is still being computed has none either.

## Linked theorems

`@[cad_proves s] theorem t : …` links the theorem `t` to the solid `s`. The link check refuses the
attribute when the declaration is not a theorem, when `s` is not a closed solid, or when the
statement does not mention `s` (the elaborated `s` does not occur in it): "cad_proves: the
statement of t does not mention plate, so it is not about that solid". A `#cad` whose term is the
same as `s` names the linked theorems.

A link is not a verdict. Whether a theorem is proved is what IDEiL's re-check says, shown by the
mark beside the theorem with the rules of `docs/proved/MARKS.md`, and it goes stale with the text as
every mark does. `#cad` reads no mark and shows none; its notes on the axioms only rule a theorem
out.

## The record for other tools

Each `#cad` adds a definition that holds its term and a record of it (`CadView.Cad.records env`, in
the order of the file): the definition's name, the term's range as UTF-8 byte offsets of the file's
text, and whether the term is a `Res`. A tool that has the environment after the file, such as
IDEiL's CAD worker, lists the solids of a file from the records and evaluates one with
`evalConst` on its definition. The interface is described in the module docstring of
`CadView.Cad.Command`.

## Cost

leancad runs in a task of its own (dedicated thread) while the command waits for at most
`cad.timeout` milliseconds (default 15,000). leancad's code cannot be stopped. A solid that takes
longer gets a warning at the term, "leancad has not finished this solid after N ms, so no value is
shown", which says that the computation goes on, that the command shows the result when it is
elaborated again after the computation ended, and how to wait longer (`set_option cad.timeout`).

The results are kept in a memo of the process, keyed by the elaborated term and by every definition
outside leancad and Lean's library that the term reaches, with its value. So an edit of such a
definition makes a new key, and an unchanged command elaborated again (after an edit above it, say)
costs no computation of leancad. The memo keeps the newest 64 results. A term whose scan stopped at
its budget is computed afresh each time, since its key would not hold every definition. The memo
does not outlive the process: a new worker computes again.

Measured on the sample parts (this machine: Apple M2 Ultra; the whole run of plain `lean` on a file
with one `#cad`, less the same run on a unit cube; the run with the plugins is how IDEiL's default
worker runs the library, the interpreted run is how the built-in worker and the embedded engine run
it):

| Part | with the plugins | interpreted |
| --- | --- | --- |
| plate with two holes | below 0.1 s | below 0.1 s |
| unit cube with a ball | below 0.1 s | below 0.1 s |
| sponge, one step | below 0.1 s | below 0.1 s |
| sponge, one step, in a ball | below 0.1 s | 0.2 s |
| sponge, two steps | 1.0 s | 5.3 s |
| sponge, two steps, in a ball (the README's example) | 1.6 s | 6.5 s |
| two linked rings (traced) | 0.1 s | 3.3 s |
| a pyramid with every edge filleted | 1.5 s | 3.2 s |

The filleted pyramid stays under the default wait on this machine in both runs. A slower part (a
third step of the sponge, say) gets the warning, and its value appears at the next elaboration after
it is done. The parts that the search for a refused part or for the place of a warning evaluates are
cheap (a refusal does not build a boundary; the surfaces of a part are read from its recipe) and are
not kept in the memo.

The command-line run of the embedded engine (`ideil-engine --engine embedded --diags`) waits, as it
exits, for the computations still running, so a file that leaves one running ends that run only when
the computation ends; the tests run such a file in the worker and in plain `lean`.

## What is not detected

1. Floating point inside leancad that leaves no sign in the boundary and is not reached through a
   function of the list. The exactness test reads what the boundary shows; it replaces nothing that
   leancad would have to say itself.
2. Rounding in the user's own code (a coordinate made from a `Float`, say): leancad then computes
   exactly for the solid as given, which is not the solid that was meant, and the label is about the
   solid as given.
3. The link check is about the text of the statement: a statement that mentions the solid inside a
   larger term (a theorem about `plate ∪ ball`) is linked to `plate` too. The link only points at
   the theorem; its mark is what says whether it is proved.

## Tests

- `tests/engine/run.sh`, lane `cad` (fixtures `tests/fixtures/cad/`, each run from a folder of its
  own outside the repository as a loose file):
  - `Labels.lean`: an exact closed form; approximate values with the reason at the part that made
    them so (two rings); a refusal at the refused part in a term over two lines after text that is
    not ASCII (line and column checked); a refusal inside a definition, one level down; a failure of
    the boundary at the whole term; an operation's result; a term that is not a solid; linked
    theorems with their notes (`sorry`, `native_decide`); the link check refusing a theorem about
    a number, a theorem about another solid and a definition; the records;
  - `Weaker.lean`: one `#cad` for each entry of the weakening list, each giving the approximate
    label and a warning that names the function (an entry taken off the list changes the expected
    output, so the test fails), a rounding function reached through a definition, and
    `uncoveredReaders` empty;
  - `Memo.lean`: a result shown again at once from the memo with no time to wait, and a solid not
    computed in time;
  - each fixture in the embedded engine (interpreted) and the shared-runtime worker (the plugins
    loaded, which its record says) against the same expected messages, and in plain `lean` (with the
    app's libraries as its search path) against the worker's messages;
  - the samples in `cadview/samples/`: the plate with holes and its linked theorem, the README's
    sponge, a refused part, two rings whose meeting leancad traces.

  Planted faults, each made by hand in the code and run against the lane: every result labelled
  exact (the rings, the filleted and rounded parts, the traced sample fail), the link check
  accepting every theorem (`Labels.lean` fails), `degrees` or `filleted` taken off the list
  (`Weaker.lean` fails).

## Alternatives not taken

- **Evaluating in the elaborator's thread.** Simpler, but a slow solid would hold the file's
  elaboration for as long as it takes, with no message, and could not be left behind.
- **A memo keyed by the file's text or by the command's text.** An edit of a definition that the
  term uses would show the old values.
- **A label from the absence of trouble** (no error, no warning from leancad). The decision rule of
  the labels forbids it; the exact label needs a positive answer to every check.
- **"Proved" for a value whose linked theorem is accepted.** A theorem is about what its statement
  says, which a link does not check; the value keeps its own label and the theorem its own mark.
