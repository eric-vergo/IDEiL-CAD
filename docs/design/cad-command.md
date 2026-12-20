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
- `Exactness.lean`: leancad's word on the exactness of a boundary (`kernelWord`): its mark, and the
  signs of floating point that say where;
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
  with no radius". A part's own refusal (`LeanKernel.Solid.no`) builds no boundary, but a part that
  is the result of an operation (a round, a chamfer) runs that operation, which can build one (see
  "Cost").
- **A failure of the boundary.** When leancad accepts the recipe but cannot build or measure its
  boundary, the failure belongs to no single part: an error at the whole term with leancad's
  sentence. leancad's reason (`LeanKernel.Refusal`) also names the surfaces it is about, where
  leancad has them at hand, and the message names them in words ("leancad did not build or measure
  the boundary of this solid: a crossing with no round cylinder in it is not measured. It is about a
  cone (…) and a cone (…)."). When a part smaller than the whole term holds all those surfaces
  (`LeanKernel.Surf.same`), a second error marks the smallest such part: "leancad did not build or
  measure the boundary of the whole term at surfaces of this part: a torus (…)". The sentence is
  always leancad's own; a refusal is read by its fields (`why`, `kind`, `operands`) and never
  compared with a sentence.
- **Why the values are approximate.** A warning for each reason, at the smallest part of the term
  whose surfaces include the surfaces that the reason is about (`LeanKernel.Surf.same`), else at the
  whole term; and a warning at each smallest part that uses a function of the weakening list or
  something that works in floating point (a function used in two places has a warning at each),
  naming it and, when it is reached through a definition, that definition ("turnedPart uses
  LeanKernel.degrees, which rounds an angle …"). The words say plainly why the label is weaker. One
  warning gives at most four reasons in full and then their number ("and 9 more reasons of these
  kinds", "and 1 more reason of these kinds"). A use reached through a name bound in a `do` block
  (`do let t ← turnedPart; …`) has no part of its own in the elaborated term, so its warning is at
  the whole term.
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

1. leancad's word on the boundary is exact (`kernelWord`). leancad marks each boundary with how it
   was found (`LeanKernel.Brep.exactness`, repeated in its report): `exact` where exact arithmetic
   alone decided it, `approximate` where floating point decided any part of it (a curve traced,
   whether or not it became an edge; a vertex placed at a nearby rational off one of its surfaces;
   vertices moved to others by their distance). The label follows that mark. `Exactness.lean` also
   reads the boundary for the signs of floating point that it can see, with the surfaces involved:
   an edge on a traced curve, an edge whose ends are known only approximately, a pair of surfaces of
   the recipe whose crossing is no curve that leancad writes exactly, and an end of an edge on fewer
   than three surfaces of the recipe. These signs place the warnings; they never make a value exact.
   Two of them are certain (a traced edge, ends known approximately), and a boundary that shows one
   is taken as approximate whatever its mark says, so that no label is stronger than the boundary
   shows. The other two can also show where leancad worked exactly: a curve split at exact points on
   two surfaces, as where a ball meets a cylinder, is exact by leancad's mark, and so are its values.
   This is the one place that turns the mark into a word. At the pinned leancad, a solid with an edge
   on a traced curve is not measured (its edges lie on a ring), so that sign shows on the boundary
   only.
2. The term uses no function of the weakening list (`weakerList`) and nothing that works in
   floating point, as far as the scan sees, and the scan is complete. The scan follows the term
   and, transitively, the values of the definitions and opaque constants it uses (the bodies of
   `partial` definitions, also of those whose names carry macro scopes, the functions that
   `implemented_by` names, the code that the compiler puts in place of a function,
   `@[macro_inline]` and matchers, and the functions that a `@[csimp]` lemma puts in a function's
   place in compiled code too), down into leancad's own.
   Compiled code can differ from the value it stands for, and the code is what `#cad` runs. A
   `@[csimp]` lemma acts on the code compiled while it is in force, and that code keeps it:
   leancad and Lean's own library were compiled without the lemmas of the user's file, the term of
   `#cad` is compiled with the lemmas in force, and a definition of the file (or of another module
   outside leancad and Lean's library) may have been compiled while a lemma that is no longer in
   force was, inside a section or before an edit. So the scan looks, for each constant named by the
   term, at the `@[csimp]` lemma in force for it, and for each constant named by such a definition
   also at every theorem of the form `@f = @g` declared outside leancad and Lean's library
   (`csimpForms`, collected once for each import of the file's modules); it scans the function that
   each puts in place, so a replacement that works in floating point weakens the label, and the
   memo's key holds those lemmas. A replacement in exact arithmetic can be wrong as well, so each
   such lemma that rests on an axiom other than `propext`, `Classical.choice` and `Quot.sound`
   weakens the label, with a warning that names it (`unprovedHits`). A definition outside leancad
   and Lean's own library with `implemented_by` or `extern`, and a constant there that an
   initialization gives its compiled value when its module is imported (`@[init]`, `initialize`,
   `builtin_initialize`: Lean runs the initialization at import and takes what it gives as the
   compiled value, while the value of the constant stays the one it was given), weaken the label as
   well (`compiledOther?`), whatever their proofs: their compiled code is other code than their
   value. This counts the constructor index (`ctorIdx`) that Lean makes, with `implemented_by`,
   for an inductive type of the file with several constructors, and that an equality, an order or
   a `BEq` derived for the type uses: such a comparison of an enumeration of the file is
   approximate, though Lean's logic gives its value and `decide` shows it, while the same index of
   a type of leancad is leancad's word and stays exact. Lean refuses `implemented_by` and `extern`
   on an imported constant, so the functions of leancad keep the code they were compiled with, and
   leancad has no constant with either or with an initialization (a test checks it); Lean refuses
   `implemented_by`, `extern`, `init`, `inline` and `macro_inline` as `local` or `scoped`
   attributes and refuses to erase the first two, so `@[csimp]` is the one attribute that can act
   on compiled code and be out of force later. The scan does not look inside a function of the
   list, whose entry already says why, nor into the definitions of Lean's own library, which is
   trusted to compute their values. An opaque constant of that library has no value that Lean's
   logic can unfold (`opaqueCode`). One that compiled code runs as other code (`extern`,
   `implemented_by`, an initialization) gives whatever its code gives: the word size of the
   platform, whether it is a Mac, the hash of a string, the references of `ST`. A `partial`
   definition (`partialDef`) gets only some value of its type from Lean's logic, while its
   compiled code runs its body, the unsafe definition that the compiler names
   `Compiler.mkUnsafeRecName c` (`c._unsafe_rec`, after the macro scopes of a name that has them).
   Any other runs the value it was declared with, which Lean's logic does not give it: nothing
   proves `Lean.opaqueId 3 = 3`. Two kinds are not counted, each for its reason: an opaque type of
   types (its type a universe or `NonemptyType` under its parameters, `typeOfTypes`), which
   compiled code erases, so no code runs it, and one whose type fixes its value (`{f // f = v}`,
   `fixesValue`), to which its own proof gives that value in Lean's logic: `Std.Internal.idOpaque`
   of the iterator library, of type `{f // f = id}`. A test checks that no other opaque constant
   of the library is left out, and that every `partial` definition of the library is counted. So
   a constant of Lean's library that code outside leancad and that library names (the term, a
   definition of the user's) weakens the label when its value rests on such a constant through the
   values of the library (`opaqueBelow`): `USize.size`, `hash` of a string (through its
   instance), `runST` with a reference, `Std.HashMap`, whose places rest on the word size,
   `Lean.opaqueId`, `Nat.toSuperscriptString`, `String.toNat?` and `WellFounded.extrinsicFix`,
   which rest on partial definitions, every `while` or `repeat` loop (`Lean.Loop.forIn`,
   `repeatM`), and every loop through the iterator library (`Std.Iter`), which rests on
   `extrinsicFix`: a `for` loop over a range written `a...<b`, `Std.Iter.toList`. Lean's logic
   does give the value of such a loop in `Id` that ends, and of a loop over an iterator that the
   library proves finite, so that label is weaker than it could be: the scan does not check that a
   loop ends. A `for` loop over a range written `[a:b]`, a list or an array stays exact, and so
   does one step of an iterator. The message of a panic is not part of its value
   (`messageOnly`), so `xs[i]!` and `head!` stay exact. leancad's own use of Lean's library is
   part of leancad's word and is not counted (its hash maps and its `while` loops among them).
   leancad's own constants with such code are two partial definitions of its pictures, which work
   in floating point, so a term that reaches them is approximate by floating point (a test lists
   them). leancad and Lean's own library are the modules that this package was built with, listed
   when it is built (`kernelModules`, `leanLibraryModules`), not every module under their first
   components: a module of a project named `LeanKernel.X` or `Lean.X` is looked into like any
   other. Any constant it meets whose type mentions `Float` or `Float32` (an operation of Lean's
   library, a value of the user's code, a function of leancad) weakens the label as working in
   floating point; across leancad's functions that return a solid, exactly the entries of the list
   below and two helpers of entries (`Solid.drafted.go`, `Solid.edited.editedBy`) reach such a
   constant, and none of the others. The scan stops at a budget of constants, 200,000 by default
   (`set_option cad.scanBudget`).

   What the scan finds depends only on the set of constants that the term names, never on the
   order in which it meets them: it walks the constants with the kind of code that names each (the
   term's code, compiled now, or a definition's, compiled before), so a constant met first inside a
   definition is looked at again where the term names it, and each finding (a function of the list,
   floating point, a replacement, a definition with other code) is given to every constant of the
   term that reaches it. The order of the warnings is fixed by the list, then by name.

   The rule for the list: it holds the functions whose result stands for an exact quantity that they
   only approximate without saying so in the result (an angle in degrees, a sine, a number in
   floating point), and the operations whose result leancad calls exact although it rests on such a
   quantity or on a boundary found in floating point. The list, with each reason:
   - functions that round their input: `degrees` (an angle whose cosine and sine are not square
     roots becomes a nearby rational rotation), `acosDeg` (an angle to about thirty places),
     `sinCos` (a sine and a cosine from a series cut at forty places) and `floatRat` (a
     floating-point number made a rational). leancad says itself whether `degrees` rounds an
     angle (`LeanKernel.degreesExactness`: exact for the multiples of 3° and their halves, any
     number of times, rounded for every other angle). A call `degrees a` written in the term
     itself, whose angle `a` is closed and reaches nothing outside leancad and Lean's own library
     (`degreesArgs`, `angleAskable`), is asked about once leancad has measured the solid: the
     command evaluates `degreesExactness a` for every such angle in tasks of their own, started
     together and waited for together for at most `cad.timeout`, and kept in a memo of the import
     keyed like the solid's (the angle and the lemmas in force), so that an unchanged angle costs
     nothing at the next elaboration. A call whose angle leancad marks exact is not counted
     (`clearDegrees`, `anglesOf`). A call inside a definition, or an angle that uses one, is not
     asked about: the definition's compiled code was made before and need not compute its value
     (`implemented_by`, a lemma in force then). The mark and the cosine and sine of a call in the
     term come from the code compiled for the command, in which a `@[csimp]` lemma in force can put
     other code in the place of a constant that it names, a proved lemma too: it can put a
     definition of the file there whose compiled code is other code. So no angle is asked about
     while a `@[csimp]` lemma declared outside leancad and Lean's own library, whatever its proof,
     replaces `degreesExactness` or a constant that the code compiled for the term names, `degrees`
     among them (`angleBlockers`): every use of `degrees` then weakens the label, and its warning
     names the lemma. A lemma on a function that this code does not name changes nothing there; so
     the lemmas that Mathlib puts on Lean's own functions (its compiled recursors) stop no angle
     unless the term names such a function. A call whose angle leancad marks rounded keeps the
     weaker label and gets a warning with leancad's mark ("leancad marks the angle 20 of
     LeanKernel.degrees rounded (LeanKernel.degreesExactness): …"); so does a call whose mark was not
     computed in time. Every other use of `degrees` (a variable angle, a call in a definition, the
     function passed on) weakens the label;
   - operations that read the boundary of the solid they are given and take it as exact even when
     leancad found it in floating point: the chamfers (`bevelled`, `bevelledEach`, `bevelledTo`),
     the rounds (`blended`, `filleted`, `eased`, `rounded`, `opened`, `filled`), drafts
     (`drafted`), the edits of single faces (`edited`), shells (`shell`, `hollowed`, `wrapped`),
     the offsets (`sharply`, `grown`, `grownRod`, `shrunk`, `Sheet.thickened`), and `boxed` and
     `unite`, which decide from a boundary;
   - functions that are given a boundary or a part of one and compute the solid they make from it
     in floating point: `filletedOnce`, `near`, `slab` (with `slab.turned` and `slab.limit`),
     `flatLoop`, and `Corner.apply`, `Corner.run` and `Corner.between`; and `Brep.make`, which
     builds such a boundary. A term that builds a boundary and rounds it,
     `do let b ← Brep.make valley; valley.filletedOnce b corner 1`, is reported exact by leancad
     with a closed form that differs from the same round made from solids.

   `uncoveredReaders` lists the functions of leancad that return a solid, are covered by no entry,
   and either work in floating point at any depth or take a boundary, a face, an edge, a coedge or
   a corner as a parameter; the tests require that list to be empty, so a new such function in a
   later leancad cannot go unnoticed. A function that rounds in exact arithmetic, as `sinCos`
   does, is found by reading leancad, by the rule above, not by this check.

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
the order of the file): the definition's name, the term's range as UTF-8 byte offsets of the text
that Lean reads (the file's text with its line endings made LF, so with CRLF line endings they are
not offsets of the file's bytes), and whether the term is a `Res`. A tool that has the environment
after the file, such as IDEiL's CAD worker, lists the solids of a file from the records and evaluates
one with `evalConst` on its definition. The interface is described in the module docstring of
`CadView.Cad.Command`; the entry points that IDEiL's CAD worker evaluates are in
`CadView.Cad.View` (`docs/design/cad-worker.md`).

With the option `cad.evaluate` false, `#cad` adds the definition and the record and evaluates
nothing (no message). IDEiL's CAD worker elaborates with it, so that a solid is computed only when a
viewport asks for it, in a process that its supervisor can end.

## Cost

leancad runs in a task of its own (dedicated thread) while the command waits for at most
`cad.timeout` milliseconds (default 15,000). leancad's code cannot be stopped. A solid that takes
longer gets a warning at the term, "leancad has not finished this solid after N ms, so no value is
shown", which says that the computation goes on, that the command shows the result when it is
elaborated again after the computation ended, and how to wait longer (`set_option cad.timeout`).

The results are kept in a memo of the import, keyed by the elaborated term, by every constant
outside leancad and Lean's library that the term reaches, with its type and, for a definition or an
opaque constant, its value and what gives its compiled code (`implemented_by`, `extern`, an
initialization), and by the lemmas that can put other code in the place of a constant in the code
that computes it: the `@[csimp]` lemmas in force that are declared outside leancad and Lean's
library and the lemmas of the scan's replacements, each with its statement (`memoKey`). So a result computed while such a
lemma was in force (inside a section, before an edit that deleted it) is not served once it is out
of force, and an edit of such a constant makes a new key (a test elaborates one `#cad` after four
texts of a definition and an opaque constant in one process), and an unchanged command elaborated
again (after an edit above it, say) costs no computation of leancad. The memo keeps the newest 64
results. A term whose scan stopped at its budget is computed afresh each time, since its key would
not hold every definition. leancad's marks for the angles of `degrees` have a memo of the same
kind, and they are computed only for a solid that leancad measured: `degreesExactness` takes long
for an angle halved many times (in plain `lean`, interpreted: 89 ms for 3/2^12 of a degree, 2.4 s
for 3/2^18, 12.5 s for 3/2^20), and the same work then serves every later elaboration. A file with
three `#cad` of a block beside `degrees (3 / 2 ^ 18)` took 8.0 s in plain `lean` when each
elaboration asked again, one angle after another, and 3.1 s with the memo. Both memos belong to one
import of the file's modules and are dropped with it (the next section): a new worker, a restart, or
another document in the embedded engine computes again.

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

These are single runs on an idle machine. The filleted pyramid took 4.6 to 5.3 s in other runs of
plain `lean`, and under heavy load it passed the default wait once; a slower part (a third step of
the sponge, say) gets the warning, and its value appears at the next elaboration after it is done.
The parts that the search for a refused part or for the place of a warning evaluates are not kept in
the memo. Most are cheap (a refusal of a recipe builds no boundary, and the surfaces of a part are
read from its recipe), but a part that is the result of a round or a chamfer runs that operation,
which builds a boundary. Each such evaluation waits at most `cad.timeout`, so one `#cad` waits at
most (1 + the number of parts it evaluates) × `cad.timeout`; the computations that the waits leave
behind go on, as above.

In the embedded engine these computations run in the editor's own process. The editor's engine
guard (`Ideil.UI.EngineBridge.guardEngine`, `docs/design/engine-worker.md`) treats a file with
`#cad` as one with `#eval`, wherever the word stands in a line's code (also after `set_option … in`,
the form that the timeout warning suggests): with `IDEIL_EVAL_GUARD=external` the file goes to the
external engine, and by default the editor says once that a slow `#cad` cannot be stopped there.
The embedded engine's Scratchpad refuses `#cad` as it refuses `#eval`
(`Ideil.Engine.scratchRunsCode`). The default
supervised engine runs them in its worker, which Restart Engine replaces.

The command-line run of the embedded engine (`ideil-engine --engine embedded --diags`) waits, as it
exits, for the computations still running, so a file that leaves one running ends that run only when
the computation ends; the tests run such a file in the worker and in plain `lean`.

## State kept between commands

Everything that `#cad` keeps from one elaboration of a command to the next, and why an entry that
no longer fits cannot give a stronger label. An import is one import of a file's modules: the
worker of one document, or each document and each restart of the embedded engine, which imports
again in the same process. The state of an import lives in an environment extension whose initial
state is a new reference for each import (`registerImportRef`); Lean makes that state once for
every import, also when a process imports again after a module was rebuilt.

| State | Key | Emptied | Why a stale entry gives no stronger label |
| --- | --- | --- | --- |
| results (`memo`) | `memoKey`: the term, each constant it reaches outside leancad and Lean's library with its type, value and compiled code, the lemmas that can replace code, with their statements | with the import; the newest 64 kept | within an import the imported modules do not change, and the key holds everything of the file that the result rests on; a rebuilt module is a new import |
| angle marks (`angleMemo`) | the angle and the lemmas in force (`memoKey`) | as the results | as the results; the mark is leancad's, whose code is fixed within an import |
| imported lemmas of the form of a `@[csimp]` lemma (`importedFormsRef`) | none: one value for each import | with the import | computed from that import's own modules; the file's own lemmas are read at each command |
| trusted modules (`kernelModules`, `leanLibraryModules`) and the list (`weakerList`) | none | never: fixed when this package is built | part of its code; a module outside the lists is scanned |
| the records and links (`records`, `cad_proves`) | in the environment | with the environment | no label is read from them |
| computations still running | the memo entry that holds them | with the import | their result is served only from the memo of the import that started them |

## What is not detected

1. Floating point inside leancad that its mark does not record and that is not reached through a
   function of the list or a constant whose type mentions `Float`. The label rests on leancad's own
   mark there; the signs that `Exactness.lean` reads only weaken it.
2. Rounding in exact arithmetic in the user's own code (a series cut short, a rational chosen near
   an irrational number), in a function of Lean's own library whose type mentions no `Float`, in
   code that `extern` names, or through leancad's functions whose names and contracts say that they
   give a bound or an approximation as a rational (`Iv.sqrtLo`, `Iv.sqrtHi`, `Iv.pi`, `Iv.piTo` and
   the other ends of enclosures, `Alg.rat`, `simplest`, `amid`): leancad then computes exactly for
   the solid as given, which is not the solid that was meant, and the label is about the solid as
   given (a block sized by `Iv.pi.lo` is "exact, not proved"). Floating point in the user's
   code is detected (above).
3. The link check is about the text of the statement: a statement that mentions the solid inside a
   larger term (a theorem about `plate ∪ ball`) is linked to `plate` too. The link only points at
   the theorem; its mark is what says whether it is proved.
4. Code that a file runs while it is elaborated (a macro, an elaborator, `#eval`, the
   initializations of the modules it imports) can change the compiled code of the environment, or
   log a message that reads like one of `#cad`'s. The label is about the code that the compiler made
   from the file's declarations and attributes; the trust rules of the editor, not `#cad`, cover a
   file whose own code runs.
5. A project that ships a module under the exact name of a module of leancad or of Lean's own
   library that this package was built with: `#cad` trusts modules by name, and such a module
   takes the place of the one it names. A module under a new name, even with the same first
   component, is scanned (above).
6. The compiled code that a process has already loaded for leancad and for this package: a process
   that loads their plugins, or runs their `initialize` declarations, keeps the first that it
   loaded, also when they are rebuilt. IDEiL's engines load the libraries that come with the app
   and never a project's own copy (`docs/design/bundled-libraries.md`); in plain `lean` the
   plugins are the ones named on its command line.
7. A module whose compiled code is older than a module it imports. The compiled code of a module
   holds code of the modules it imports (definitions inlined into it, instances, specializations).
   When an imported module is built again and the module that imports it is not, the code that
   runs is that of the old version while the scan reads the declarations of the new one, and the
   label is about the declarations: with `@[inline] def k : Rat := 1` in `B` and `def a : Rat := k`
   in `A`, then `k` changed to 2 and only `B` built again (`lake build B`, then `lean` on a file
   that imports `A`), `#cad` of a block of length `a` shows "volume 1: exact, not proved" while
   `a = 2`. `lake build` builds such a module again before what imports it. IDEiL's engines ask Lake
   about the imports of a file with `lake --no-build setup-file` (`Ideil.Project.Setup`), which
   reports such a module as not built: the editor shows the warning "imports not built", and the
   engine imports the files on disk as they are. An answer without a warning is kept for the file
   while the settings of the project are unchanged, so a module built again after that answer is
   not asked about. The scan reads declarations, not compiled code, so it cannot see the old
   code, and the times of the files do not tell either: Lake's caches unpack modules in no order of
   their imports (in a copy of Mathlib fetched that way, 6054 of 8712 modules are older than one of
   the modules they import), so a check of the times would weaken correct labels everywhere.

## Tests

- `tests/engine/run.sh`, lane `cad` (fixtures `tests/fixtures/cad/`, each run from a folder of its
  own outside the repository as a loose file):
  - `Labels.lean`: an exact closed form; approximate values with the reason at the part that made
    them so (two rings); a refusal at the refused part in a term over two lines after text that is
    not ASCII (line and column checked); a refusal inside a definition, one level down; a failure of
    the boundary at the whole term, with the surfaces of leancad's reason in words; an operation's
    result; a term that is not a solid; linked
    theorems with their notes (`sorry`, `native_decide`); the link check refusing a theorem about
    a number, a theorem about another solid and a definition; the records; then each check of the
    boundary on its own (ends known approximately, with one warning on a part of the term and one on
    the whole; a traced pair on the part that holds it; traced edges, read from the boundary with
    `kernelWord`); a curve split at points on two surfaces only, exact by leancad's mark; a failed
    boundary inside a larger term, with an error at the part that makes the surface; a scan
    stopped by `cad.scanBudget`; and a boundary made by hand that leancad's mark calls exact but
    that has an edge whose ends are known only approximately, which `kernelWord` calls inexact;
  - `Weaker.lean`: one `#cad` for each entry of the weakening list, each giving the approximate
    label and a warning that names the function (an entry taken off the list changes the expected
    output, so the test fails), a rounding function reached through a definition, the solids that
    leancad reports exact although they are not (the valley rounded from a boundary that the term
    builds, a size from `floatRat`, a size from `sinCos`, a size computed in floating point by the
    file's own code, a function of the list used in two places with a warning at each, a size whose
    definition a `@[csimp]` lemma that rests on `sorry` replaces by `floatRat`), the text of a
    warning with one reason more than it gives in full, and `uncoveredReaders` empty; then the angles
    of `degrees`: 47.25°, a quarter of 189°, exact by leancad's mark in the term (volume
    `1 - tan 42.75° / 2`, about 0.537805) and approximate through a definition, and 20°, rounded by
    leancad's mark, approximate with the mark in its warning; then three `@[csimp]` lemmas that rest
    on `sorry`, each local to a section: one that makes every angle's mark exact (19° stays
    approximate), one that puts the cosine and sine of another angle in the place of `degrees` and
    one that computes them in floating point (47.25° is approximate with each, with the lemma named
    in the warning), 47.25° exact again after the sections, and the term of a section, exact with
    leancad's own values after it (not the memo's result from inside it); two proved lemmas, local
    to sections, that put a definition with `implemented_by` in the place of leancad's mark (22°
    approximate inside, approximate with leancad's mark after) and of `degrees` (47.25°
    approximate); an angle given by a definition with `implemented_by`, an angle, a cosine and
    sine and a size computed by definitions compiled while a lemma that rests on `sorry` was in
    force, a size given by a definition with `implemented_by`, and one compiled while a proved
    lemma put such a definition in place, each approximate; one `#cad` elaborated twice in one
    process, with a lemma and after an edit that deleted it, and one after a definition lost its
    `implemented_by` in an edit (leancad's own values the second time, each); one solid with the
    parts of its height in both orders, a definition of the file and the function it uses, which a
    proved lemma in force replaces (approximate both times, with the lemma named), and the scans
    of three pairs of terms that differ only in order, compared finding by finding; then sizes
    that rest on opaque constants of Lean's own library run as external code (whether the platform
    is a Mac, the hash of a string, references of `ST` in `runST`, the word size), each one and
    each approximate with the function named, a size read with `[i]!` and `head!`, exact, sizes
    that rest on `partial` definitions of Lean's library (`Nat.toSuperscriptString`,
    `extrinsicFix` with a relation that is not well-founded, a `while` loop) and on an option that
    an initialization of the library sets, each approximate, and the two `partial` definitions of
    leancad's pictures, listed, each a
    constant of leancad whose compiled code is other code;
  - `Memo.lean`: a result shown again at once from the memo with no time to wait, a solid not
    computed in time, and one `#cad` elaborated in one process after a definition and an opaque
    constant were given new texts (the new value each time);
  - `reimport/`: two documents of one project in one embedded engine, with the project's module
    rebuilt between them (the first document puts the rebuilt module in place): the second document's
    sponge, with no time to wait, is still being computed (the first's memo is not its own), and
    two sizes of the rebuilt module, compiled while a lemma that rests on `sorry` was in force, are
    approximate with the lemma named;
  - `BorrowedRoots.lean` with `borrowed/`: in plain `lean`, modules of a project named
    `LeanKernel.Borrowed` and `Lean.Borrowed`, each with a size compiled under a lemma that rests
    on `sorry`, both approximate;
  - `initialized/`: a project whose module has a definition with `@[init]` and a constant made by
    `initialize`, each set to two at import, and a definition that uses the first; a file that
    imports it, in the embedded engine, the shared-runtime worker and plain `lean`: all three
    sizes approximate, each with the constant named;
  - `Weaker.lean`, after leancad's list: `Lean.opaqueId`, approximate, a size under the type of
    the world of `IO` and one through `Std.Internal.idOpaque`, both exact, with a check that every
    `partial` definition and every other opaque constant of Lean's library but those two kinds is
    counted; a `partial` definition that a macro makes, whose name carries macro scopes and whose
    body uses `acosDeg`, approximate; and an equality derived for an enumeration of the file and a
    `for` loop over a range written `a...<b`, both approximate though Lean's logic gives their
    values;
  - each fixture in the embedded engine (interpreted) and the shared-runtime worker (the plugins
    loaded, which its record says) against the same expected messages, and in plain `lean` (with the
    app's libraries as its search path) against the worker's messages;
  - the samples in `samples/`: the plate with holes and its linked theorem, the README's
    sponge, a refused part, two rings whose crossing leancad traces, a ring cut by a plane, whose
    traced edges leancad does not measure (with the surface of leancad's reason), and leancad's
    refusals of degenerate shapes, each at the refused shape: a block of no thickness, a ring whose
    disc does not reach its axis, an outline of three points on a line. They are files a user
    writes, outside the folder `cadview/`: the proofs check reads that folder's name as the module
    root `CadView` in any letter case, and a source file there that the library does not build is
    one that a search path over the checkout could find.

  Planted faults, each made by hand in the code and run against the lane: every result labelled
  exact (the rings, the filleted and rounded parts, the traced sample fail), the link check
  accepting every theorem (`Labels.lean` fails), `degrees`, `filleted`, `filletedOnce`, `sinCos`
  or `floatRat` taken off the list, or no weakening for floating point (`Weaker.lean` fails), the
  label taken from the signs of the boundary without leancad's mark, the check of approximate ends
  taken out, every angle of `degrees` taken as exact or none cleared, the `@[csimp]` lemmas
  that rest on `sorry` not looked for, the calls in definitions cleared too, no angle blocked by a
  lemma in force, the memo keyed without the lemmas, the theorems of the form of a `@[csimp]`
  lemma not looked at, `implemented_by` not counted or left out of the memo's key, the opaque
  constants of Lean's library that run the value they were declared with not counted, the types of
  types or `Std.Internal.idOpaque` counted, the body of a `partial` definition looked up by a name
  that misses its macro scopes (`Weaker.lean`
  fails), the certain signs not taken into
  account when leancad marks a boundary exact (`Labels.lean` fails), an incomplete scan taken as
  complete,
  every warning put at the whole term (`Labels.lean` fails), the memo keyed by the term alone or
  without the values of opaque constants (`Memo.lean` fails), the memos and the imported lemmas
  kept for the whole process (`reimport/` fails), leancad and Lean's library taken by their first
  components (`BorrowedRoots.lean` fails), the scan that marks a constant seen with the first
  kind of code that meets it and keeps the first part of the term that reaches a finding
  (`Weaker.lean`'s order cases fail), an initialization not counted (`initialized/` fails), the
  constants of Lean's library not checked for opaque constants under them, and the message of a
  panic counted as part of its value (`Weaker.lean` fails).
- `tests/pty/test_crash.py`: `test_cad_guard_uses_external` (with `#cad` after `set_option … in`)
  and `test_cad_guard_default_warns`, the engine guard for a file with `#cad` (a guard that ignores
  `#cad` fails both); `tests/pty/test_scratchpad.py`: `test_cad_refused_embedded`, the embedded
  engine's Scratchpad refusing `#cad`.

## Alternatives not taken

- **Evaluating in the elaborator's thread.** Simpler, but a slow solid would hold the file's
  elaboration for as long as it takes, with no message, and could not be left behind.
- **A memo keyed by the file's text or by the command's text.** An edit of a definition that the
  term uses would show the old values.
- **A label from the absence of trouble** (no error, no warning from leancad). The decision rule of
  the labels forbids it; the exact label needs a positive answer to every check.
- **The label from the signs of the boundary alone.** The signs cannot tell an exact point where
  leancad splits a curve from a vertex placed near a root, so they call exact solids approximate,
  and they miss floating point that leaves no sign; leancad's mark is set where floating point is
  used. The signs stay for the places of the warnings, and the two certain ones as a check on the
  mark.
- **Every use of `degrees` weakening the label.** Correct but needlessly weak where leancad says
  which angles it rounds; the check applies only to calls whose angle can be evaluated alone, so a
  variable angle stays weak.
- **"Proved" for a value whose linked theorem is accepted.** A theorem is about what its statement
  says, which a link does not check; the value keeps its own label and the theorem its own mark.
