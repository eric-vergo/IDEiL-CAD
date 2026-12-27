# The `#cad` command and its labels

A Lean file that imports `CadView` (the library of the package `cadview/`, which comes with the app:
`docs/design/bundled-libraries.md`) can write `#cad t` for a solid `t` of leancad. While the file is
elaborated, the command evaluates the solid and reports what leancad computes for it as ordinary
messages at places in the source, so that every editor shows them, IDEiL and plain `lean` alike. Each
value carries one of two labels, "exact, not proved" or "approximate". The volume also has bounds
from the recipe alone, with a label of their own, "guaranteed" (the volume of the recipe). The word
"proved" belongs to a Lean theorem that IDEiL's re-check accepted, and `#cad` never says it of a value.
It says it of one kind of statement, that a set of Mathlib is the solid shown, and only after a check
of its own ("Terms that are no solid", below).

The code is in `cadview/CadView/Cad/`:

- `Command.lean` registers the ordinary command when the host has installed no callback.
  `Dispatch.lean` defines the command, its options, the search for the refused part and the
  warnings. `Start.lean` is the small module that a host imports to install its callback when it has
  the compiled code of the library. `MeasureMemo.lean` keeps the data of one import.
  `MeasureParent.lean` supervises the measuring program, `MeasureData.lean` has the bytes that go to
  it and come back, `MeasureBind.lean` has Lean's kernel compare the recipe with the term, and
  `MeasurePolicy.lean` selects the report (see [CAD measurement data](cad-measurement.md)).
- `Exactness.lean`: leancad's word on the exactness of a boundary (`kernelWord`): its mark, and the
  signs of floating point that say where;
- `Weaker.lean`: the functions whose use makes the label weaker than leancad's word (`weakerList`),
  the boxes and the surfaces given by hand (`handBoxUses`, `surfaceKinds`) and the scan of a term
  (`scan`);
- `Allowed.lean`: the functions beside which a term keeps the trust in leancad's marks of splits and
  copies (`allowed`);
- `Recheck.lean`: Lean's kernel checks again the declarations that a term relies on (`recheck`);
- `ClosedForm.lean`: the closed form of an exact value, as text (`closedForm`), with the theorem that
  the tree of the formula stands for the value (the test `ClosedForms.lean` holds the text to the
  tree);
- `NumberForm.lean`: the form of a number that leancad's exact arithmetic covers (`formFault?`), and
  the refusal of a recipe that has a number of another form (`badNumber?`, `boundary?`);
- `Report.lean`: what leancad gives for a solid, its comparison with the bounds on the volume
  (`compareWithBounds`) and its words (`reportText`, `contradictionText`);
- `Record.lean`: the record that each `#cad` leaves in the environment;
- `Link.lean`: the attribute `cad_proves` and its link check;
- `Shown.lean`: terms of another type that a library shows by a solid (`cad_shows`), and when the claim
  of the library is called proved (`judge`);
- `LoftKind.lean`: the kinds of a loft, as code actions and as the choices of the CAD view;
- `Step.lean`: the STEP file of a solid, for the export of the CAD view;
- `Print.lean` and `Print/`: STL and 3MF files (see [the files for 3D printing](cad-print.md));
- `Write.lean`: the edits of the text that change the features of a part;
- `View.lean`, `Source.lean`, `Cast.lean`, `Mesh.lean` and `Mesh/`: what the CAD worker evaluates (see
  [the CAD worker](cad-worker.md), [the view](cad-view.md) and [the triangles](cad-mesh.md)). The
  command does not use them.

The package depends on leancad and imports nothing of IDEiL, so it builds alone (`lake build` in
`cadview/`) and works with plain Lean. The layer table (`scripts/layers.txt`) puts these modules
and the root module `CadView` in the layer `Cad`, which no layer of IDEiL may import; IDEiL's own
modules import the scene format (`CadView.Scene`, `docs/design/cad-scene-format.md`) alone.

## What the command shows

`#cad t` takes a closed term of type `LeanKernel.Solid` or `LeanKernel.Res LeanKernel.Solid` (the
result of an operation, which is a solid or the reason leancad refused it), a loft (section "Lofts")
or several bodies (section "Several bodies"). Any other term is an
error at the term that names its type.

- **Values.** One information message at the term:

  ```
  volume 4 - 1/16·π, exact, not proved (≈ 3.803650)
         (guaranteed: 3.80364 ± 0.00002)
  area 22 + 1/4·π, exact, not proved (≈ 22.785398)
  boundary 6 plane faces, 2 cylinder faces, 16 edges, 8 vertices: exact, not proved
  Exact, not proved: closed forms from leancad's exact arithmetic, each with a decimal rounded to 6 places. No proof checks them.
  Guaranteed: Lean has checked a proof that the volume of the recipe, as it is written down, lies in the printed interval.
  ```

  A volume that is only approximate gives way to its bounds, and a solid without a boundary has them
  too: "volume 4.935 ± 0.002, guaranteed" (section "The bounds on the volume").

  The counts are those of the boundary as leancad holds it, so what two pieces of a solid that
  touches itself share is counted once for each: two blocks that share only an edge have 24 edges
  and 16 vertices.

  Every value says what was computed and carries its label; no number stands alone. A rounded decimal
  follows the label with ≈. Equality requires a point enclosure representable at six places.
  `formText_scaled` relates the integer passed to `Tight.Answer.decimal` to both ends of that
  enclosure. The formatter itself is checked by reading the text back in the fixtures.
  A whole number has no decimal. When the label is approximate, the closed
  form is left out and only the decimal is shown ("volume about 19.739209, approximate").

  `CadView.Cad.closedForm` writes every closed form that has a label. It turns leancad's value into a
  tree with the grammar of the text and writes the text from that tree alone, where a sum inside a
  product is always in brackets. The theorem `CadView.Cad.ClosedForm.Reading.sum_ofVal` says that the
  tree stands for the value, whatever its roots, arc cosines and integrals are. Only a rational
  number, the root of a natural number and their product stand before `π` without brackets, with
  their minus sign as the sign of the term. A coefficient with a nested root keeps its brackets and
  its signs inside them: `27 + ((-1/2)·√(2 + √2))·π`. leancad's own text of a value
  (`LeanKernel.Val.toString`) never stands beside a label: it takes the sign of such a coefficient
  out and leaves out the brackets, so it can stand for another number. leancad's sentences about a
  surface or a refused part hold single exact numbers, whose text (`LeanKernel.Surd.toString`)
  stands for the number.
- **A refusal.** An error at the smallest part of the term whose own value leancad refuses:
  "leancad refused this part: a cylinder with no radius or no length: its radius is 1, and it runs
  from (0, 0, 0) to (0, 0, 0)". The parts are the subterms
  that the elaborator gave a place in the source (its information trees) and that are closed solids.
  They are searched from the outside in: the first refused part directly inside a refused part is
  searched again, until no part inside is refused. A refused part that is a use of a definition
  outside leancad and Lean's library is looked at one level down: the definition's body is unfolded
  once and searched in the same way by its terms, and the message names the refused part of it and
  the definition's line: "leancad refused a part of badPart (line 27), ball (vec 0 0 0) 0: a ball
  with no radius: its radius is 0, and has to be above 0". A part's own refusal (`LeanKernel.Solid.no`) builds no boundary, but a part that
  is the result of an operation (a round, a chamfer) runs that operation, which can build one (see
  "Cost").
- **A term that rests on `sorry` or an axiom.** An error at each part that brings such a proof
  in, "#cad does not evaluate this solid: pickedSize uses sorry. Compiled code relies on proofs
  without checking them: …", and nothing evaluated (section "Proofs that compiled code relies
  on").
- **A failure of the boundary.** When leancad accepts the recipe but cannot build or measure its
  boundary, the failure belongs to no single part: an error at the whole term with leancad's
  sentence. leancad's reason (`LeanKernel.Refusal`) also names the surfaces it is about, where
  leancad has them at hand, and the message names them in words ("leancad did not build or measure
  the boundary of this solid: a crossing with no round cylinder in it is not measured. It is about a
  cone (…) and a cone (…)."). When a part smaller than the whole term holds all those surfaces
  (`LeanKernel.Surf.same`), a second error marks the smallest such part: "leancad did not build or
  measure the boundary of the whole term at surfaces of this part: a torus (…)". The sentence is
  leancad's own, except for a number that its arithmetic does not cover; a refusal is read by its
  fields (`why`, `kind`, `operands`) and never compared with a sentence.
- **A number that leancad's arithmetic does not cover.** A term can write a number that is not one,
  as `Surd.ext 2 1 (-1)` for 2 + √-1. Its recipe is not measured and not drawn. The errors are those
  of a failure of the boundary, and the reason names the number: "leancad did not build or measure
  the boundary of this solid: the recipe has the number 3 + (4)·√(-1), which leancad's exact
  arithmetic does not cover because it takes the root of -1, which is not above zero (it covers the
  roots that Surd.sqrt?, Surd.root? and Surd.sqrtRat? give). It is about a cylinder (…)." (section
  "The numbers of a recipe").
- **A report that contradicts its bounds.** Where a recipe has no bounds from
  `LeanKernel.Solid.volumeWithin`, leancad computes, from the recipe alone, two other numbers
  that the volume of the solid lies between (`LeanKernel.Solid.volumeBetween`, at the depth
  `cad.boundsDepth`; section "The volume against its bounds"). When the reported volume lies outside
  them, or the reported volume or area is negative, the command shows an error at the term and none
  of the report's values, since they all come from the same boundary: "leancad's reported volume of
  this solid, about 4.188790, lies outside the bounds that leancad computes for this recipe at
  depth 12, from 0.517011 to 0.537069. This is a defect of leancad (a wrong volume, or a box
  that leancad computed that does not hold its part), unless a box given by hand in the recipe does
  not hold its part. No value of this solid is shown: …"; where the term gives a part a box by hand,
  the error adds "This recipe gives a part a box by hand (NAMES): check first that the box holds the
  part."; where it gives a surface by hand, "This recipe gives a surface by hand (NAMES): check
  first that its numbers are those of a surface of its kind." A negative value gets its own error,
  which blames no box of leancad: "leancad measured a negative volume for this solid, about
  -4.188790, which is wrong for every recipe.", with the bounds where the recipe has them, and the
  same advice to check a box given by hand where the term gives one, since leancad measures a part
  by such a box and computes the bounds by it. Every number in these errors is a decimal; the
  reported value is never called exact there, and the bounds are never called proved.
- **A volume not compared.** When the comparison does not decide at its depth, the values are shown
  with their labels and a warning at the term: "The volume of this solid was not compared with
  bounds: at depth 12, the comparison with the bounds that leancad computes for this recipe, from LO
  to HI, did not decide whether the volume lies between them. To compare at a greater depth:
  set_option cad.boundsDepth <depth> in #cad …"; at the largest depth, 16, it ends "#cad accepts no
  greater depth than 16." instead. A recipe for which leancad has no box of its whole, or one that
  holds no point, has no bounds:
  "The volume of this solid was not compared with bounds: leancad computes bounds on the volume only
  from a box that holds the whole recipe, and it has none for this recipe, or the one it has holds
  no point (a box given by hand whose lower corner lies above its upper one). leancad has such a box
  where the parts of the recipe give one: both parts of a union, either part of an intersection, the
  first part of a difference." A volume within its bounds adds no line.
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
- **Linked theorems.** The information message shows each theorem's name and statement and
  adds what its axioms rule out. The notes are "it uses sorry, so it is not proved", "it rests
  on compiled code, so it is never shown as proved" and "it rests on the axiom X, so it is
  never shown as proved". The message directs the reader to the mark beside the theorem for
  IDEiL's verdict.

For a completed calculation with the same imports, options and permissions, the embedded
engine, the supervised worker and the matching verified private `lean` give the same messages.
Stock Lean with the same libraries reports an approximate value and an origin warning when
it cannot confirm an otherwise exact measurement.

## The labels

The three labels of the CAD work are defined in `docs/proved/VOCABULARY.md` ("The labels of a CAD
value"); this section says how the command decides them. The editor shows a result with words before
it, such as "from the last check", unless the engine says now that it finished this text
(`proved-and-marks.md`, "A result of `#cad`").

**Exact, not proved** requires a verified host and a separate measurement. On an ordinary
import without that startup the command reports only approximate values and explains that
the compiler could not confirm the origin of the command. Trusting the workspace permits the
ordinary evaluation. It cannot authorize the label.

The command checks the proposed recipe against the term in the current Lean kernel environment.
A separate program measures the checked data. Its complete report supplies the values. When
the reports disagree the command says so, keeps independent warnings and uses all the values
of the separate report together. A refusal, boundary failure or contradiction from either
calculation suppresses values. If the command cannot confirm the result it gives an ordinary
completed measurement only as approximate, with the reason. A command that is not in the present
text any more gives no measurement, and typing below a command does not end it. See
[CAD measurement data](cad-measurement.md) for the contract and for the text and the import to which
a result belongs.

Two further conditions apply to the label. Both reports must pass the first one.

1. leancad's word on the boundary is exact (`kernelWord`). leancad marks each boundary with how it
   was found (`LeanKernel.Brep.exactness`, repeated in its report): `exact` where exact arithmetic
   alone decided it, `approximate` where floating point decided any part of it (a curve traced,
   whether or not it became an edge; a vertex placed at a nearby rational off one of its surfaces;
   vertices moved to others by their distance). The label follows that mark. `Exactness.lean` also
   reads the boundary for the signs of floating point that it can see, with the surfaces involved:
   an edge on a traced curve, an edge whose ends are known only approximately, a pair of surfaces of
   the recipe whose crossing leancad traces, and an end of an edge on fewer
   than three surfaces of the recipe. These signs place the warnings; they never make a value exact.
   Two of them are certain (a traced edge, ends known approximately), and a boundary that shows one
   is taken as approximate whatever its mark says, so that no label is stronger than the boundary
   shows. The other two can also show where leancad worked exactly: a curve split at exact points on
   two surfaces, as where a ball meets a cylinder, is exact by leancad's mark, and so are its values.
   Two further pair checks exclude an exact label. A pair that requires the kernel’s torus tube
   parameterization stays approximate even if the intersection leaves no edge. A saddle and a
   circular cylinder stay approximate because a circular cut can count separate patches as one.
   These checks are conservative even for disjoint pairs. A recipe marked rounded or approximate
   carries that restriction into the report.
   This is the one place that turns the mark into a word. A cylinder crossing a ring obliquely
   still needs the tracer. The boundary records those edges even where measurement fails.
2. The term uses no function of the weakening list (`weakerList`) and nothing that works in
   floating point, as far as the scan sees, and the scan is complete. The scan follows the term
   and, transitively, the values of the definitions and opaque constants it uses (the bodies of
   `partial` definitions, also of those whose names carry macro scopes, and the other twins that
   the compiler runs in a constant's place, with the constant that each twin belongs to, the
   functions that `implemented_by` names, the code that the compiler puts in place of a function,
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
   memo's key holds those lemmas. A replacement in exact arithmetic can be wrong as well, and the
   compiler relies on the lemma's equation as compiled code relies on a proof, so a term whose code
   such a lemma acts on, where the lemma rests on an axiom other than `propext`,
   `Classical.choice` and `Quot.sound`, is not evaluated at all (section "Proofs that compiled
   code relies on"); a proved lemma whose replacement has other compiled code weakens the label
   through that replacement, and `unprovedHits` keeps a warning for each unproved lemma behind
   the refusal. A definition outside leancad and Lean's own library with `implemented_by`, `extern`
   or `export`, and a constant there that an initialization gives its compiled value when its module
   is imported (`@[init]`, `initialize`, `builtin_initialize`: Lean runs the initialization at
   import and takes what it gives as the compiled value, while the value of the constant stays the
   one it was given), weaken the label as well (`compiledOther?`), whatever their proofs: their
   compiled code is other code than their value. A declaration with `export` is compiled under the
   symbol that the attribute names, and compiled code runs whatever code the process holds under
   that symbol: under a symbol of Lean's own library, that library's function ("oneMore is exported
   under the symbol l_Nat_nextPowerOfTwo (export), …"). Two more forms of that road weaken the
   label: a constant of any module under whose symbol (`getSymbolStem`, its boxed form or its
   initialization) a declaration outside leancad and Lean's own library is exported (`exportedOver`:
   "plainNine is compiled under the symbol l_plainNine, under which otherNinety is exported
   (export), …"); and a constant outside them whose name a scan of the same process saw compiled
   under a symbol of other code (`otherCodeNames`). Lean's interpreter keeps, until the process
   ends, the code that it found under a symbol for a constant, by the constant's name, and runs it
   for every later constant of that name, also after an edit removed the attribute and in another
   document of the same process ("oneLess … was reached by a #cad command of this process while a
   declaration of that name was compiled under a symbol of other code (export, or code that the
   process can hold under that symbol), …"). The record lasts as long as the process, so after such
   an edit the weaker label stays until the engine is started again.
   A process also holds code that no attribute of the file names: the compiled code of the programs
   that run `#cad` and of the libraries that they load. Lean's interpreter asks the process for a
   constant's code under the constant's symbol (its plain form, then its boxed form, and its
   initialization), and Lean makes that symbol from the name and the package of the module that
   declares it (`getSymbolStem`: `l_` and the mangled name without a package, `lp_<package>_`
   with one). A file declares names that a module it does not import declares too, and then the
   code of that module runs in the place of the file's (`def Lake.zpad` whose value Lean's logic
   gives as 2 runs Lake's `zpad` in a process that holds Lake, and gives 3; a project named
   `ideil` with a definition `String.displayWidth` runs the app's own). `heldUnder?` answers the
   interpreter's question by the symbol, for a constant outside leancad and Lean's library: a
   symbol of a package that begins with the prefix of a package of the app's programs or of the
   libraries that they load (`appPackages`: `ideil`, `leantex`, `pilean`, `cadview`,
   `leancad`; the prefix of `cadview` is `lp_cadview_`), or a symbol without a package of a name
   whose first component (also that of the module in a private name, and those of the macro scopes)
   is a part of Lean's toolchain outside its library (`toolchainRoots`: `Lake`, `LakeMain`,
   `LeanExport`, `LeanIR`, `LeanChecker`, `Leanc`), it is approximate ("padSize uses Lake.zpad,
   which is compiled under the symbol l_Lake_zpad, under which a process can hold the code of Lake,
   a part of Lean's toolchain that the file need not import, …"), and the value is still shown. The
   package is read as the compiler reads it for the symbol, from Lean's table of the modules of
   constants, which can give a constant of the file the module of another constant's compiled code
   (`moduleOf?` reads the module that declares it; the symbol does not). A symbol of a package is
   judged by its text, as it does not show where the package's name ends: Lean writes it as `lp_`,
   the package's name mangled (`_` doubled, other characters than letters and digits as `_x`,
   `_u` or `_U` and their code), `_` and the name mangled, so `_foo` in the package `cadview`
   and `foo` in a package `cadview_` share `lp_cadview___foo`. A symbol that a constant of any
   package shares with one of a package of the list begins with that package's prefix, so the
   rule reaches every such constant; a project in a package whose symbols can be such ones
   (`cadview_`, `cadview-tools`) gets the weaker label for all its constants. A mangled name begins
   with a letter, a digit, `__`, `_x`, `_u` or `_U` (`beginsName`), so a symbol that goes on
   otherwise after the prefix is none of that package's: those of the packages `cadview_extra` and
   `leancad_proofs` (`lp_leancad__proofs_…`) are free. A symbol
   without a package names one name only (Lean's mangling of a name has an inverse,
   `Name.demangle`). A test reads every symbol of compiled Lean code in the programs and
   libraries (below), and fails on a symbol of a package that begins with no prefix of the list,
   on a symbol without a package that does not read back as a name, and on a name that a file can
   declare under one of them and that the rule leaves exact.
   leancad's own constants are trusted as the code that this library was built with. A project can
   bring a copy of leancad's modules under the same names, compiled in the package `leancad` as a
   project that requires leancad compiles them; a process that loads the app's leancad then runs
   the app's code under the same symbols, and one that does not runs the copy's. So the declarations
   of each module of leancad, and the code that runs in their place (`implemented_by`, `extern`,
   `export`, an initialization, `@[csimp]`), are compared with those this library was built with
   (`kernelDiffers?`, by a digest of each module); a module that differs makes every label
   approximate, with the module named ("LeanKernel.Draw is a module of leancad that differs here
   from the one that this library was built with, …").
   The rule holds where `#cad` runs, as one rule of this library: in the embedded engine (the
   engine's and the editor's programs, which link IDEiL's packages), in the shared-runtime worker
   and the CAD worker (an engine worker started for `#cad`'s geometry; the worker's program, its
   library and the plugins of `CadView` and leancad), in the built-in worker, and in plain `lean`
   (the toolchain's libraries, and the plugins named on its command line). Lean's toolchain offers
   a way to ask a library for a symbol (`Lean.Dynlib.load`, `Lean.Dynlib.get?`), and it was tried:
   it opens a library by its path, refuses an empty path (so it gives no handle on the whole
   process), answers for the program's own file and the libraries it was linked with but not for
   plugins loaded later, and loads a library that is not loaded yet. `#cad` therefore does not ask
   the process; the test asks the built programs, and the rule covers what they hold. One pair is excepted
   (`ctorIdxKind`): the constructor index `T.ctorIdx` that Lean generates for an inductive type with
   several constructors, which an equality, an order or a `BEq` derived for the type uses, with the
   code `T.ctorIdx._impl` that `implemented_by` names, which reads the tag of the value's object
   (`getObjTagNat`). The compiler gives each constructor of such a type its index as its tag, so
   that code computes the index's value. The pair is recognized by its content, not its name: `#cad`
   builds the index's type and value and the code's value as Lean's generator does
   (`generatedCtorIdx?`) and compares them with the declarations term for term. The two values
   decide; the compares of their safety, universe parameters and types are a second guard. The
   recognition looks at that content and at the index's `implemented_by`, and at nothing else: every
   other attribute of either declaration is judged as for any constant, so an `export` on the code
   weakens the label by itself. The pair is trusted only when the index is declared in the file and
   its `implemented_by` was set once, to that code. The scan does not read the value of that code,
   and `getObjTagNat` is accepted there only: reached by any other road, it weakens the label. What
   is trusted: the comparisons, `compare`, `==` and `.ctorIdx` of an enumeration of the file, of a
   type with indices or a universe parameter, of a `mutual` block, of a type that a macro declares,
   of a nested or private type, and a pair that the file writes with that content. What keeps the
   weaker label, each with its reason, or is not evaluated at all where it makes compiled code run
   unsafe code that Lean did not make (section "Declarations that Lean's kernel checks again"): an
   index whose `implemented_by` names other code (also put on a generated index afterwards, and a
   definition named `T.ctorIdx` beside Lean's code under Lean's name); an index whose value or code
   differs from Lean's (a hand-written pair with `OfNat` literals, a value shifted by five, code
   that adds to the tag); the index of a type with one constructor, which Lean does not compile that
   way (a structure); an index whose `implemented_by` was set more than once, which may have named
   other code while a definition was compiled and Lean's code again afterwards ("is the constructor
   index that Lean generates for its type, but its implemented_by was set more than once in the
   file, …"); every index of an imported module, for the same reason, since a module keeps only the
   last value of that attribute (a project's enumeration, and the sketcher's); and everything around
   the pair that is judged as for any constant (an attribute or a twin of either declaration,
   `extern` or `export`, `implemented_by` on a constructor, `getObjTagNat` reached through code of
   the file, a `@[csimp]` lemma on the index). The index of a type of leancad is leancad's word and
   stays exact. A `partial` definition outside leancad and Lean's own library weakens the label as
   well (`partialDef`: an opaque constant with the twin that the compiler runs beside it,
   `Compiler.mkUnsafeRecName c`, which is `c._unsafe_rec` for a plain name and keeps the macro
   scopes of a name that a macro made), also the helper of a `where` clause, the definitions of a
   `mutual` block, one reached through an instance and one that a macro declares: Lean's logic gives
   it an arbitrary value of its type, and its compiled code runs its body, which no theorem says
   computes that value ("grow is a partial definition, whose compiled code runs its body, and that
   body is not its value in Lean's logic, …"). A definition by well-founded recursion keeps its
   label: its value is its body, which Lean has shown to end, and its compiled code is that body
   (Lean compiles it through a twin of its own, `partial` and recorded with the definition's
   equations, `ownTwin`, which the scan follows). The value of a definition by recursion names a
   recursor or a function made of one (`List.rec`, `List.brecOn`, `WellFounded.fix`), and the code
   generator does not read that value: it reads the twin. So no `@[csimp]` lemma on a constant that
   only the value names acts on anything that runs, and the scan does not follow one there
   (`uncompiled`); it still looks at every constant of the value for all its other rules, and it
   follows the lemmas for every constant that the twin names. The value of a `casesOn` and of a
   sparse `casesOn` (what a match with a rest is written with) names a recursor in the same way: the
   code generator makes no code of that value, and a branch of each use
   (`Lean.Compiler.LCNF.shouldGenerateCode`, `Lean.Meta.getCasesInfo?`). The scan knows both by the
   tag that the code generator asks (`Lean.isCasesOnLike`), which no attribute sets, so a function
   that a file names `f._sparseCasesOn_1` is code like any other. A recursor that a body itself
   names, or the term, or a definition without a twin of Lean's own, is in compiled code. Every other
   twin weakens the label: a constant outside
   leancad and Lean's own library beside which the file declares `Compiler.mkUnsafeRecName c` is
   compiled from that declaration, not from its value ("twinnedSize is compiled from
   twinnedSize._unsafe_rec, …"), and the scan follows the twin as code that runs. An `opaque`
   constant outside leancad and Lean's own library weakens the label too ("fixedFive is an opaque
   constant, …"): Lean's logic gives it its type and no value, while its compiled code runs the
   value it was declared with, so a proof about the term need not be about what the code computes.
   An opaque constant whose type is a universe or `NonemptyType` (`typeOfTypes`: it stands for a
   type, which compiled code erases), or whose type is `{x // x = v}` (`fixesValue`: its own proof
   fixes its value in Lean's logic), passes this filter. The separate kernel check must
   still confirm the full recipe. It can use the equality from the subtype, or the standard
   step theorem for a list iterator. A partial or opaque size without a usable equality can
   thus give both the specific reason above and a warning that the recipe was unconfirmed.
   Each has a recipe in the tests. Lean refuses
   `implemented_by`, `extern` and `export` on an imported constant, so the functions of leancad keep
   the code they were compiled with, and leancad has no constant with `implemented_by` or `extern`
   or with an initialization (a test checks it) and none with `export`; Lean refuses
   `implemented_by`, `extern`, `init`, `inline` and `macro_inline` as `local` or `scoped` attributes
   and refuses to erase the first two, so `@[csimp]` is the one attribute that can act on compiled
   code and be out of force later.

   A `@[csimp]` lemma on a function of Lean's own library acts only where the code being compiled
   names that function. The term and the file's definitions name it when they write it out
   (`Rat.div a b`), and then the scan finds the lemma as for any constant. Behind an operator, a
   numeral or a decimal literal on rationals (`/`, `*`, `+`, `OfNat.ofNat`,
   `OfScientific.ofScientific`) the compiler takes in the code of the instance, which was compiled
   with Lean's library and calls its own compiled `Rat.div` (`Rat.mul`, `Rat.add`,
   `Rat.ofScientific`, `Rat.ofInt`): at Lean 4.36.0 a lemma that rests on `sorry` and puts a
   function with another exact value in their place, local to a section or global, leaves the
   values of the term and of definitions compiled while it is in force as they are (`#eval`
   beside each shows it), so the label stays "exact, not proved" and the scan has no rule for
   them. The tests hold these recipes, so a later Lean that applies such a lemma to the code it
   takes in from an instance changes their values and fails the lane. An operation of leancad's
   numbers behind an operator is different: the instance is leancad's (`Surd.instAdd` for `+`),
   which the scan reads, so it finds a lemma on `Surd.add` (a recipe in the tests: one that rests on
   `sorry`, so the term is not evaluated). The
   comparison with the bounds runs in this package's compiled code, which no lemma of the file
   changes (a lemma that puts other bounds in the place of `volumeBetween` leaves it as it is; a
   recipe in the tests).

   The scan does not look inside a function of the list, whose entry already says why, nor into the
   definitions of Lean's own library, which is trusted to compute their values. An opaque constant
   of that library has no value that Lean's logic can unfold (`opaqueCode`). One that compiled code
   runs as other code (`extern`, `implemented_by`, an initialization) gives whatever its code gives:
   the word size of the platform, whether it is a Mac, the hash of a string, the references of `ST`.
   A `partial` definition (`partialDef`) gets only some value of its type from Lean's logic, while
   its compiled code runs its body, the unsafe definition that the compiler names
   `Compiler.mkUnsafeRecName c` (`c._unsafe_rec`, after the macro scopes of a name that has them).
   Any other runs the value it was declared with, which Lean's logic does not give it: nothing
   proves `Lean.opaqueId 3 = 3`. Two kinds are not counted, each for its reason: an opaque type of
   types (its type a universe or `NonemptyType` under its parameters, `typeOfTypes`), which compiled
   code erases, so no code runs it, and one whose type fixes its value (`{f // f = v}`,
   `fixesValue`), to which its own proof gives that value in Lean's logic: `Std.Internal.idOpaque`
   of the iterator library, of type `{f // f = id}`. A test checks that no other opaque constant of
   the library is left out, and that every `partial` definition of the library is counted. So a
   constant of Lean's library that code outside leancad and that library names (the term, a
   definition of the user's) weakens the label when its value rests on such a constant through the
   values of the library (`opaqueBelow`): `USize.size`, `hash` of a string (through its instance),
   `runST` with a reference, `Std.HashMap`, whose places rest on the word size, `Lean.opaqueId`,
   `Nat.toSuperscriptString`, `String.toNat?` and `WellFounded.extrinsicFix`, which rest on partial
   definitions, every `while` or `repeat` loop (`Lean.Loop.forIn`, `repeatM`), and every loop
   through the iterator library (`Std.Iter`), which rests on `extrinsicFix`: a `for` loop over a
   range written `a...<b`, `Std.Iter.toList`. Lean's logic does give the value of such a loop in
   `Id` that ends, and of a loop over an iterator that the library proves finite, so that label is
   weaker than it could be: the scan does not check that a loop ends. A `for` loop over a range
   written `[a:b]`, a list or an array stays exact, and so does one step of an iterator. The message
   of a panic is not part of its value
   (`messageOnly`), so `xs[i]!` and `head!` stay exact. leancad's own use of Lean's library is
   part of leancad's word and is not counted (its hash maps and its `while` loops among them).
   leancad's own constants with such code are two partial definitions of its pictures, which work
   in floating point, so a term that reaches them is approximate by floating point (a test lists
   them). leancad and Lean's own library are the modules that this package was built with, listed
   when it is built (`kernelModules`, `leanLibraryModules`), not every module under their first
   components: a module of a project named `LeanKernel.X` or `Lean.X` is looked into like any
   other. A constant belongs to them only when one of those modules declares it (`moduleOf?`):
   Lean's table of the modules of constants also gives, at import, a module to each name of that
   module's compiled code that is not a constant (`d._boxed`, `d._closed_N`, …), and a module of
   the project that does not import it, or the file, can declare a constant under such a name. Such
   a constant is the project's or the file's: the scan reads it, the kernel checks it again, and its
   axioms are searched (`displacedConsts`, read once for each import). Any constant it meets whose type mentions `Float` or `Float32` (an operation of Lean's
   library, a value of the user's code, a function of leancad) weakens the label as working in
   floating point; across leancad's functions that return a solid, exactly the entries of the list
   below and two helpers of entries (`Solid.drafted.go`, `Solid.edited.editedBy`) reach such a
   constant, and none of the others. The scan stops at a budget of constants, 200,000 by default
   (`set_option cad.scanBudget`). A term whose scan stopped there is not evaluated at all (section
   "Proofs that compiled code relies on"): the scan has not seen every proof that its compiled code
   relies on.

   The scan reads the term, and the value of each constant outside leancad and Lean's own library
   that it reaches, as compiled code keeps them (`keptParts`): it does not read their proofs, their
   types and the functions in them that make types (`erased`: a term whose type is a proposition,
   or whose type is a sort or a function into one), which Lean's compiler erases. A constant named
   only there runs no code, so it is neither followed nor judged: floating point, a function of
   the list, a box given by hand or a replacement in the type of a bound variable, in the predicate
   of a subtype, in the implicit arguments of `rfl` or anywhere in a proof does not weaken the
   label, and the same term with another proof, or with a proof written in place of a theorem,
   gets the same label. The values of leancad's own constants are read whole, which can only make
   a label weaker. What a proof rests on is another matter: compiled code relies on what its proofs
   say, so a term that rests on a false proof is judged by its axioms, not by this scan. The
   warnings follow the same reading: a part of the term inside a proof or a type gets none, an
   angle of `degrees` named only there is not asked about, and the error of a refused solid does
   not look there for the refused part.

   A box given by hand weakens the label too. leancad trusts a box it is given: the constructor
   `LeanKernel.Solid.prim sides (some box)` and `LeanKernel.Solid.mapped f g` (`g : Box → Box`) take
   a box from their caller, leancad measures the part by it and does not check that it holds the
   part, and the bounds of the comparison below go by the same box. The unit block given the box
   [100, 101]³ reports the volume 0, marked exact, within the bounds [0, 0]. So the label is
   approximate where the term itself, or the value of a constant outside leancad and Lean's own
   library that the scan reaches, uses a function of leancad that takes a box from its caller
   (`takesBox`: a parameter whose type mentions `LeanKernel.Box` and a result that mentions
   `LeanKernel.Solid`; at the pinned leancad `prim`, `mapped` and the helpers of `mapped`), except
   `prim` applied to the box written `none` (`handBoxUses`). A box given through a name, a `let`, a
   parameter or an instance counts; so does `prim` passed on as a function. It is decided from each
   value's own terms, not by an entry of the list: every constructor of leancad reaches `prim`, and
   leancad's own calls of `prim` and `mapped` pass a box that it computed (`block`, `ball`,
   `cylinder`, `moved`) or that the part already had, so a solid made of leancad's constructors
   keeps its label, as does `prim sides none`. What compiled code erases is not looked into (the
   proofs and types of the term and of each value, above): a `prim` with a box there builds no
   part. Nor are the definitions that Lean makes to take a value apart, the matcher of a `match`, a
   `casesOn` and a sparse `casesOn` (`madeForMatch`, known by the tags Lean gives them): their
   values name `prim` where a pattern names a constructor in a field or the whole solid, but they
   only hand their alternatives the solids they take apart, the fields of those, those solids
   rebuilt from their own fields, or, for a family indexed by a solid, the index that the type of a
   constructor fixes, which is the solid taken apart unless a proof is false (a term that rests on
   a false proof is judged by its axioms), so they give no part a box that it did not have. A new
   box can come only through an alternative, which is code of the definition that uses the match
   and is looked into there: a
   `match` that gives a part a new box, or passes on its box with `| .prim s b => .prim s b`,
   weakens the label, and a `match` on `prim` with any shape of pattern keeps it. The warning is at
   each smallest part that gives the box, or that uses the definition that does:
   "LeanKernel.Solid.prim gives a part of the recipe a box by hand, and leancad measures that part
   by its box without checking that the box holds it", "plate uses handBall, which gives a part of
   the recipe a box by hand (LeanKernel.Solid.prim), …". The command also keeps `Solid.boxed` on
   the list. It can build its box from an approximate boundary. An open cylinder made with
   `boxed` receives no box of its own.

   A surface given by hand weakens the label for most kinds of surface. leancad refuses a surface
   whose numbers are not those of its kind (`LeanKernel.Surf.proper`), but for some kinds that check
   leaves out what its measures take for granted, and some kinds it measures by a rule that does not
   hold for every part of such a surface. The slope round an ellipse `.eave (vec 0 0 0) (vec 1 0 0)
   (vec 1 1 0) (vec 0 0 1)`, whose semi-axes are not perpendicular to each other, is accepted, and
   the volume of a part between two planes is reported as 0, marked exact. Of a cone on both sides
   of its apex, the area of one side is taken from that of the other. So `surfaceKinds` names every
   constructor of `LeanKernel.Surf`, with the reason for which a surface of that kind loses the
   label when a term gives it by hand. A plane, a sphere, a cylinder, a cone, a torus and a quadric
   have none and keep the label: leancad checks all their numbers, and its own constructors make the
   same surfaces from the same numbers. So a wrong measure of such a surface has the label whoever
   wrote the surface: two caps of one quadric beside other material are measured wrong and marked
   exact. Every other kind has one. When the module is built it compares the list with the
   constructors of `LeanKernel.Surf`, so it does not build with a leancad that has another kind of
   surface.

   Where a term gives a surface is read from the same values as for a box: the term itself, and the
   value of each constant outside leancad and Lean's own library that the scan reaches, without what
   compiled code erases and without the definitions that Lean makes for a `match`. The label is
   approximate where one names the constructor of a kind with a reason, or a function of leancad
   that gives its caller such a surface, as `Surf.placed`, `Surf.turned`, `Solid.cubicWall` and
   `Solid.turnedCubic` do, or that puts the numbers it is given into a surface of a kind that is
   marked for it, as `Solid.slidEgg` does (`SurfaceKind.carried`, `makesSurface`, decided from the
   types and the values of leancad's functions). The solids that leancad's own constructors make
   keep the label (`ellipticCylinder`, `quadric`, `revolvePath`), and so does a term that only takes
   a surface apart (for one that puts it into a part of its own see "What is not detected", item 9).
   The warning is at each smallest part that gives the surface, or that uses the definition that
   does: "LeanKernel.Surf.eave gives the recipe a surface by hand, and leancad does not check the
   axes of a slope round an ellipse", "handPlate gives the recipe a surface by hand
   (LeanKernel.Surf.plate), and leancad is not known to measure …".

   What the scan finds depends only on the set of constants that the term names, never on the
   order in which it meets them: it walks the constants with the kind of code that names each (the
   term's code, compiled now, or a definition's, compiled before), so a constant met first inside a
   definition is looked at again where the term names it, and each finding (a function of the list,
   floating point, a replacement, a definition with other code) is given to every constant of the
   term that reaches it. The order of the warnings is fixed by the list, then by name.

   The rule for the list: it holds the functions whose result stands for an exact quantity that they
   only approximate without saying so in the result (an angle in degrees, a sine, a number in
   floating point), and operations that can depend on such a quantity or on a boundary
   found in floating point. The list, with each reason:
   - functions that round their input: `degrees` (an angle whose cosine and sine are not square
     roots becomes a nearby rational rotation), `acosDeg` (an angle to about thirty places),
     `sinCos` (a sine and a cosine from a series cut at forty places) and `floatRat` (a
     floating-point number made a rational). leancad says itself whether `degrees` rounds an
     angle (`LeanKernel.degreesExactness`: exact for the multiples of 3° and their halves, any
     number of times, rounded for every other angle). A call `degrees a` written in the term
     itself, whose angle `a` is closed and reaches nothing outside leancad and Lean's own library
     (`degreesArgs`, `angleAskable`), is asked about once leancad has measured the solid: the
     command collects up to 256 distinct eligible arguments and evaluates them one at a time.
     It retains each rational and its mark in the memo of the import. The kernel checks each
     rational against its argument. A call can leave the scan only when both computations
     mark that checked angle exact (`keptParts`, `anglesOf`, `finalScan`). A call inside a
     definition, or an angle that uses one, is not asked about: the definition's compiled code was made before and need not compute its value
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
     computed in time. A call that leancad marks exact in a recipe that was not confirmed has the
     warning that this mark could not be confirmed, and none that `degrees` rounds. Every other use
     of `degrees` (a variable angle, a call in a definition, the function passed on) weakens the
     label;
   - operations that read the boundary of the solid they are given, even when leancad records an
     exact mark for that operation: the chamfers (`bevelled`, `bevelledEach`, `bevelledTo`),
     the rounds (`blended`, `filleted`, `eased`, `rounded`, `opened`, `filled`), drafts
     (`drafted`), the edits of single faces (`edited`), shells (`shell`, `hollowed`, `wrapped`),
     the offsets (`sharply`, `grown`, `grownRod`, `shrunk`, `Sheet.thickened`), and `boxed` and
     `unite`, which decide from a boundary;
   - functions that are given a boundary or a part of one and compute the solid they make from it
     in floating point: `filletedOnce`, `near`, `slab` (with `slab.turned` and `slab.limit`),
     `flatLoop`, and `Corner.piece`, `Corner.put`, `Corner.run` and `Corner.between`; and
     `Brep.make`, which builds such a boundary. A term that builds a boundary and rounds it,
     `do let b ← Brep.make valley; valley.filletedOnce b corner 1`, receives the
     approximate label even if the report has a closed form;
   - what takes the boundary out of a body of a part of several (`Body.boundary`, `Body.measures`,
     the functions that take a body apart), and with it what decides by that boundary without a
     mark (`bodiesList`).

   Making a body counts nothing: `Body.of` puts the boundary of a solid beside the solid, to be
   worked out when it is asked for, and the solid does not depend on it. `ownMark` names this
   function and the constants that the scan leaves out below it. Another function belongs there only
   when it lowers the mark of each solid that it gives by the exactness of the boundary by which it
   decided; then leancad's own mark says what the entry said. So `Bodies.split`, and the
   operations with copies, stand in `ownMark` with their reasons.

   That mark is a note in the recipe, and a file can lose it: `(← holes).bare`, a function that takes
   the recipe apart and builds it again, or a block with the size of the marked part. Lean's kernel
   still confirms such a recipe, since the rounded number is a rational like any other. So these
   entries count only in a term whose own code names nothing but the functions of `allowed`
   (`Allowed.lean`): the term, and every definition outside leancad and Lean's library that it
   reaches. The list has the shapes made of numbers, the operations that keep every note, splits,
   copies, and what a `feature` needs. Copies round an axis are allowed where the call has a numeral
   for the number of copies and no angle, and leancad says that each turn is exact: 2, 3, 4, 6, 8 and
   12 copies are, 7 are not. Anything else in the file, also a harmless function that nobody has
   judged, gives the label that the term would have without `ownMark`. `AllowedList.lean` among the
   fixtures holds each function of the list that takes a solid or a body to a test that the mark
   stays.

   `uncoveredReaders` lists the functions of leancad that return a solid, are covered by no entry,
   and either work in floating point at any depth or take a boundary, a face, an edge, a coedge or
   a corner as a parameter; the tests require that list to be empty, so a new such function in a
   later leancad cannot go unnoticed. A function that rounds in exact arithmetic, as `sinCos`
   does, is found by reading leancad, by the rule above, not by this check.

**approximate** is everything else: every decimal, every value of a solid that fails either test,
and every picture or mesh (the scene format has no other label for a whole scene).

No label comes from the absence of an error. A refused or failed solid has no label, and a solid
that is still being computed has none either.

## Proofs that compiled code relies on

Compiled code takes the proofs that a term holds as given and does not check them: a proof that an
index lies within an array (`xs[3]'h`, a `Fin` value) lets the code read without a bounds check,
and a proof that a case cannot happen lets it leave that case out. With a false proof the code can
read outside an array, take a case that cannot happen, compute what is not the value of the term,
or crash the process: a size given by `sizes[3]'sorry` on a list of three made plain `lean`
end by a segmentation fault, and `pick 5 sorry` on a `match` with three cases gave a volume
labelled "exact, not proved".

So `#cad` evaluates nothing for a term that rests on `sorry` or on an axiom other than
`propext`, `Classical.choice` and `Quot.sound` (an axiom of the file, or the axiom that
`native_decide` adds, whose truth only compiled code decided). The scan records, for each
constant that it meets outside leancad and Lean's own library, the parts of the term that reach it,
and `unprovedProofs` asks for the axioms of each (`axiomsOf`: one search for all of them, which
reads the table of each imported module's axioms that Lean keeps through `collectAxioms`, and
follows the file's own constants, each once); an axiom that the term reaches anywhere counts too.
The scan follows the code that runs, not only the values that Lean's logic sees: the body of a
`partial` definition and any other twin that the compiler runs in a constant's place
(`Compiler.mkUnsafeRecName c`; the other names of the compiler's own code are the subject of the
section "What `#cad` evaluates in the file's environment"), the function that `implemented_by` names and the function that a
`@[csimp]` lemma puts in a function's place are constants it meets, and their proofs are judged
like any other. The `@[csimp]` lemma itself is judged as a proof too: the compiler puts the
replacement in place because the lemma says the two are equal, without checking it, so a lemma
that rests on `sorry` lets compiled code compute what is not the value of the term, as a false
proof does ("wrappedSize uses the lemma wrapIdx_eq_farIdx (it puts farIdx in the place of wrapIdx
in compiled code), which rests on sorry"); a theorem of that form declared outside leancad and
Lean's library counts for the definitions there that the term reaches also when it is not in force,
since their code may have been compiled while it was. Each part of the term that brings such a constant in gets an error, "#cad does not
evaluate this solid: pickedSize uses sorry. Compiled code relies on proofs without checking them:
…", which names the constant and its axioms ("the axiom five_lt_two", "a proof by compiled code
(native_decide)"), and nothing else is shown: no value, no label. A constant that Lean made is named
by what it was made for: "a proof in this part" for a proof that Lean made from one written in the
term, "a proof in size2" for one written in the definition `size2`, "the body of search" for the
body of the `partial` definition `search` (also when a macro made `search`, whose name then has
macro scopes, which the message leaves out). When the scan sees none but the term's own definition
rests on such an axiom by Lean's `collectAxioms`, the error is at the whole term. The proof can be in
the term, in a definition or a theorem used as a proof, a `Fin` value, a `Decidable` instance, a
termination proof (`decreasing_by sorry`), the body of a `partial` definition (also one that a
macro declares), a twin that the file declares, the function that `implemented_by` names or a
`@[csimp]` lemma; each has a recipe in the tests, and the same terms with real proofs keep
"exact, not proved".

A `@[csimp]` lemma in force is looked up for the code of leancad and of Lean's library too, although
it cannot act there, so that its axioms are judged. The lemmas of Mathlib are left out of that one
look-up: Mathlib has such lemmas for the recursors of Lean's own types (`List.rec.eq`), whose
other function is a `partial` definition, which the re-check refuses, and no code of leancad runs
by them. On the code of the term and of the file's definitions they are looked up like any other.
A definition by recursion on a list has the recursor in its value and not in its code (`ownTwin`), and
so has a match with a rest (`Lean.isCasesOnLike`), so both are evaluated in such a file. A definition
that applies `List.rec` or `List.recOn` itself runs Mathlib's code for it, and the re-check refuses
that: Mathlib registers the replacement with an equation that is no proof, so there is nothing for
the kernel of Lean to check. `space/SetCases.lean` evaluates solids in a file that imports Mathlib.

A scan that stopped at its budget (`cad.scanBudget`) has not seen every constant that the code of
the term runs, so it cannot rule out such a proof: `collectAxioms` of the term follows the values
that Lean's logic sees, not the body of a `partial` definition or the function that
`implemented_by` names, where a proof by `sorry` gave a value from a case that does not exist or
ended plain `lean` by a segmentation fault. So `#cad` evaluates no term whose scan stopped: the
error at the whole term says that the term reaches more definitions than `#cad` looks through and
how to raise the budget. No option evaluates such a term anyway.

The refusal is decided at each elaboration before the memo is asked: no result is kept for such a
term, and a term whose proof is completed is computed then. The CAD worker, which records solids
without evaluating them (`cad.evaluate`), decides it as well and keeps the error's words in the
record (`Record.refused?`): it lists such a solid, and for its scene and its picture it gives
those words instead (`CadView.Cad.View.shapeOf`), so a term that `#cad` refuses in the editor is
neither drawn nor run in the worker.

## Declarations that Lean's kernel checks again

Judging a proof by its axioms takes for granted that Lean's kernel checked it. A theorem admitted
while `debug.skipKernelTC` is set, or a declaration that a metaprogram adds without the kernel's
check (`Environment.addDeclCore` with `doCheck := false`, `addDeclWithoutChecking`), rests on the
three standard axioms and can be false: from `theorem bad : (1 : Nat) = 2` admitted that way, a
`@[csimp]` lemma `@f = @g` puts `g` in the place of `f` with nothing for the search of axioms to
find, and a bound `5 < sizes.size` lets compiled code read past the end of an array. So `#cad`
relies on a proof only when Lean's kernel accepts it now: before the term is evaluated, and before
the memo is asked, `recheck` (`Recheck.lean`) has the kernel check again every declaration in the
reach of the term outside leancad and Lean's own library, and the term is not evaluated unless the
kernel accepts all of them.

- **The reach** (`reachOf`) starts at the term's own definition (`_cad_i`, whose value holds the
  term with its proofs), at every constant that the scan met (also those that compiled code runs in
  the place of others: a body of a `partial` definition, a function that `implemented_by` names,
  the replacement of a `@[csimp]` lemma), and at the lemma of every replacement of the scan. From
  there it takes every constant that the kernel reads when it checks a declaration (the constants of
  its type and of its value, theorems and proofs included) and stops at leancad and Lean's own
  library, whose modules were checked when they were built (leancad's gate holds every declaration
  of leancad to the three axioms). A module of the project, of Lake, the `sketch` package or
  Mathlib is in the reach like the file's own declarations.
- **The check** is the kernel's own (`Lean.Kernel.Environment.addDeclCore`, which no option turns
  off; not the elaborator's `Meta.check`, and not a reading of how a declaration was made): each
  declaration of the reach is added again, with its universe parameters, type and value, under a
  name that the environment does not hold (`_cadKernelCheck_i`), to the kernel's environment of the
  command, and the result is dropped; nothing is compiled or evaluated. Each check reads the other
  declarations as the environment holds them, and each of those is checked in its turn, so the
  whole reach is checked once it holds no declaration defined through itself: the walk reports a
  chain of declarations that leads back to where it began, and a name that the environment does
  not hold, which the kernel accepts neither of but a declaration added without its check can have.
  The checks stop at the command's `maxHeartbeats` and `maxRecDepth`. Toolchain sources read for
  this: `Lean/Environment.lean` (`Kernel.Environment.addDeclCore`, `addDeclWithoutChecking`,
  `Environment.replay`) and `Lean/AddDecl.lean` (`debug.skipKernelTC` chooses between the two);
  `Environment.replay` was not taken, as it adds every declaration of a module again and needs an
  environment of the trusted modules alone, while the check in place costs one declaration at a time
  and keeps what it learned.
- **By kind of declaration**: a definition (also one by structural or well-founded recursion, whose
  value is a term of a recursor or of `WellFounded.fix`), a theorem, an axiom and an `opaque`
  constant are checked as they are; the definitions of a `mutual` block one by one, each reading
  the others as the environment holds them; a `partial` definition as its opaque constant (whose
  value is an inhabitant of its type) and its body, the `unsafe` definition that compiled code
  runs in its place (`Compiler.mkUnsafeRecName`), as a safe definition of the same value in which
  each call of such a body is a call of the constant whose place it takes (`untwin`), so with the
  rules that keep a proof true; the body that Lean adds for the compiled code of a definition by
  recursion (safety `partial`) the same. A body counts as such (`twinOf?`) only with the universe
  parameters and the type of the constant whose place it takes. The code that Lean makes for the
  constructor index of an inductive type (`T.ctorIdx._impl`, `ctorIdxCode`: an unsafe definition of
  the type of `T.ctorIdx` whose value only reads the tag of its argument with `getObjTagNat`, and
  holds no proof) is checked as it is, with the rules of unsafe code. An inductive type, with its constructors and recursors, is not added again: Lean's kernel checks
  every inductive type when it is added, also while `debug.skipKernelTC` is set and through
  `addDeclWithoutChecking` (a type that is not positive is refused either way), and makes its
  constructors and recursors itself; the constants that their types name are in the reach.
- **Unsafe code** (`unsafeCode`): any other `unsafe` declaration, or definition with the safety
  `partial`, in the reach is not checked, and the term is not evaluated: "#cad does not evaluate
  this solid: readImpl is unsafe code, which Lean's kernel checks without the rules that keep a
  proof true, so a proof in it can be false without sorry or an axiom", named at each declaration
  through which the reach enters it. The kernel checks unsafe code without those rules: `unsafe def
  bogus : 5 < sizes.size := bogus`, or an unsafe type that is not positive, proves a false bound
  with the three standard axioms, and compiled code that reads `sizes[5]'bogus` reads past the
  end of the array. Only `implemented_by` makes compiled code run such code (a safe declaration
  cannot name it), and the label of such a term is approximate already; without this rule plain
  `lean` ends by a segmentation fault there. The rule is for a proof that is not one: code that is
  not unsafe and runs in a constant's place is evaluated, with the label approximate, and it can
  still end the process when it does not compute the constant's value (item 10 of "What is not
  detected"). A computed field of the file's own types (`@[computed_field]`) is read through unsafe
  code that Lean makes for it and that uses the axiom `lcProof`, so a term that reads one is not
  evaluated, and the error names that code as "code that Lean made for" the field.
- **Two declarations of one name** (`sameDecl`): each declaration of the reach, also one kept as
  accepted, is compared with the elaborator's declaration of its name (kind, universe parameters,
  type, value and safety) before anything kept is asked, and a difference refuses the term ("the
  environment holds two declarations of size: the one that Lean's kernel holds is not the one that
  Lean elaborated and compiled, …"). A metaprogram makes such a difference (item 13 of "What is
  not detected"), which is outside what the label answers for, and so does a declaration that the
  kernel refused while its error was not shown (`#guard_msgs (drop error)`): Lean keeps the
  elaborator's declaration and puts an axiom of its name into the kernel's environment, so the term
  rests on that axiom too. The comparison is cheap, and it keeps the entries of `recheckedHere`
  true to the declarations they were made for.
- **What the term gets**: when the kernel does not accept a declaration, "#cad does not evaluate this
  solid: Lean's kernel does not accept a proof in oneIsTwo: a part of it does not have the type that
  it is used at", at the whole term, and no value; a check not finished within the limits, a cycle
  and a missing name the same, each in its words. A reach of more declarations than
  `cad.kernelBudget` (default 5000, counted over the whole reach, checked before or not) is not
  checked at all, and the term is not evaluated either: the error says how many declarations the
  reach holds and that `set_option cad.kernelBudget <declarations> in #cad …` raises the budget. A
  proof that was not checked can be false, so neither case is "approximate": no value is shown.
- **What is kept** (section "State kept between commands"): each declaration that the kernel
  accepted with its whole reach, by the limits it was checked under and by a hash of the
  declaration and of every declaration of the reach below it (`reachHashes`), so that an entry
  holds only for the declaration as it was checked, with everything below it as it was: for an
  imported declaration, for the import (`recheckedImports`); for one of the file, in the
  environment (`recheckedHere`), which holds it for the commands after it and for no environment
  that does not grow from it. A declaration checked for one `#cad` is not checked again for the next
  while nothing below it changed; what the reach holds, and so the budget, does not depend on what
  is kept.

## What `#cad` evaluates in the file's environment

`#cad` adds definitions to the file's environment, compiles them there, so that the
`@[csimp]` lemmas in force act on them, and evaluates them (`evalConst`). It gives each a name
that neither the environment nor a twin holds (`freshName`): a declaration of the file named
`Compiler.mkUnsafeRecName n` for the name `n` that `#cad` would take next would be compiled in
the place of the definition's own code (recipes in the tests: the twin of the next `_cad_i`, and of
the next `_cadAngle_i` with an exact mark). These are all:

| Definition | Its value | Constants it names | Where the scan covers them |
| --- | --- | --- | --- |
| `_cad_i` (`addSolidDecl`) | the term | the term's | the scan of the term; the recipes of the tests above |
| `_cadPart_i` (`evalPart`, for the place of a refusal, of a failure's surfaces and of each warning) | a part of the term | a subset of the term's | as the term: a part reaches nothing that the term does not |
| `_cadAngle_i` (`spawnMark`) | `(a, LeanKernel.degreesExactness a)` for an angle `a` written in the term | the angle's and `degreesExactness` | the angle as a part of the term; `degreesExactness` by `angleBlockers`, with the recipes `degreesExactness_eq_every` (a lemma that rests on `sorry`) and `degreesExactness_eq_routed` (a proved lemma that puts a definition with `implemented_by` in its place) |

Lean's compiler names the code that it makes for a definition `d` after `d` or after another
function (a closed term `d._closed_N`, a lifted function `d._lam_N` or `d._elam_N`, a copy with
fewer parameters `d._redArg`, a boxed wrapper `d._boxed`, a specialisation `f._at_.d.spec_N`, and
the forms of the compiler of earlier versions), and compiled code is found by name, also for
definitions that the term does not name: a closed term that `#cad`'s own definition shares with a
definition of the file is taken from that definition's code. So `#cad` evaluates no term while the
environment holds a declaration outside leancad and Lean's own library with a name of that form
(`compilerNamed`, `compilerNamedDecls`: a component of the name, also of its private prefix or
its macro scopes, that begins as one of `compilerParts`); no declaration of Lean's own library, of
Lake, of leancad or of this package has one, and Lean makes none in a file. The error at the whole
term names them ("the environment holds tallBlock._closed_3, whose name has the form that Lean's
compiler gives to the code that it makes for a definition; …"), for a term made of leancad's
constructors alone too, and no value is computed, so the memo keeps nothing of such an
environment. The twin `Compiler.mkUnsafeRecName c` is the scan's matter (above), since Lean makes
it for every `partial` definition and every definition by well-founded recursion.

Everything else runs in this package's compiled code, which the file's lemmas, twins and
declarations do not change:
leancad's report of the solid, the enclosures of the decimals, and the comparison of the volume
with `LeanKernel.Solid.volumeBetween` (the recipe `volumeBetween_eq_noRoom`: a false lemma that
puts bounds that hold no volume in its place leaves block 1 exact). The axioms of each definition
evaluated are those of the term's constants and of `degreesExactness`, so the refusal above,
decided on the term before anything is evaluated, covers the parts and the angles.

## The numbers of a recipe

leancad's exact numbers (`LeanKernel.Surd`) are sums `a + b√r` whose parts can have roots
themselves. Its proofs show that their signs, equality, sums, products, reciprocals and roots agree
with the real numbers for numbers of one form (`Surd.Fit` in leancad's `proofs/`): no root of 0 in a
flat sum, and in each `a + b√r` a number `r` of this form and above zero, whose root comes after the
roots in `a` and `b` in leancad's order. leancad's operations give numbers of this form for numbers
of this form. The type does not ask for it, so a term can write `Surd.ext 2 1 (-1)`. leancad's
arithmetic does not agree with its own reading of such a number (`Surd.val`), in which the root of a
negative number is 0. This one reads as 2, so the volume of `cylinder (vec 0 0 0) (vec 0 0 1)` with
this radius is 4·π; the arithmetic makes 3 + 4√-1 of its square and gives 9.424778.

So every number of a recipe is looked at before leancad builds the boundary (`boundary?`) or traces
the picture (`Cast.make`), and a recipe with a number of another form is refused (`badNumber?`). The
command's own evaluation, the measuring program, the scene and the picture all go through this check.
It asks what `Surd.Fit` asks, of each number that `Solid.Fit` asks it of. `numbersOf` and
`badNumber?` name each constructor of `Surf` and `Solid` with all its fields, so that a kind of
surface or a field of a later leancad does not compile until its numbers are looked at.

The check is about the recipe, not about the term. Arithmetic on such a number can end in a number of
the right form before a recipe is made: `Surd.ext 0 1 (-1) * Surd.ext 0 1 (-1)` is -1 for leancad.
The recipe then holds -1, and the values are those of this recipe.

## The bounds on the volume

`LeanKernel.Solid.volumeWithin` computes two numbers from the recipe alone, close together. It looks at
no boundary, so a lost edge or a face that does not close cannot make them wrong. It first shows that the
solid ends inside the box of its recipe, made a sixteenth larger, and gives no bounds where it does not.

    volume 12.5664 ± 0.0005, guaranteed
    volume 4·π, exact, not proved (≈ 12.566371)
           (guaranteed: 12.5664 ± 0.0005)

- **What is printed** covers the whole interval: the middle is rounded, and the number after ± is rounded
  up after that (`LeanKernel.Tight.Answer.told`). A wide ± is shown as it is.
- **The label** is `CadView.Cad.boundsLabel`, the one place of the word, with `boundsMeaning` for the last
  line of the message. It rests on theorems in leancad's package `proofs/`:
  `LeanKernel.Solid.volumeWithinUntil_spec` (the two numbers hold the volume of the recipe, with no
  condition that no program tests) and `LeanKernel.Solid.volumeWithin_shown` (the printed interval holds
  them). It is for that function alone, never for the exact report or an area. The bounds have it only when Lean's kernel accepted the recipe for
  the term, the verified measuring program computed them, and the host confirms the command when
  the message is published. All others are "computed bounds, not confirmed", also in stock Lean, or "being confirmed" while the check goes on (section "Cost"). They
  stand in brackets under the value and never take its place.
- **What they are bounds of.** The recipe. Where an operation rounded an angle or put a surface near
  another one, that is the recipe with the rounding, and the label never stands alone (`boundsWords`):
  "guaranteed, for a recipe marked rounded" (or "approximate") with leancad's mark on the recipe or
  on an angle of the term, and "guaranteed, for a recipe that can hold rounded numbers" where a function that
  rounds without a mark is left in the scan of the term (`Weaker.unmarked`: `degrees`, and `tanDeg`
  through it, `acosDeg`, `sinCos`, `floatRat`, floating point), or an angle has no mark that was computed and
  confirmed. While the angles are not measured yet, each call of `degrees` counts so. One more line
  of the message says what this means (`markMeaning`).
- **That the recipe is the term's.** Lean's kernel checks that the recipe, written as a term from the
  bytes of the request, equals the term after `#cad` (`Measure.bindRequest`). The measuring program gets
  those bytes and no others and decodes them with the same function as the check. The host takes only an
  answer that names this attempt and this build. An answer that is kept is kept under these bytes, and
  each command has its own check of them. The label needs all of this and the host's confirmation of the
  command. What is not proved: the
  functions that write and read the bytes, and that `#cad` prints the numbers of that answer.
- **An exact value outside its bounds** is an error, "The two volumes that leancad computes for this
  solid disagree: …", and no value is shown. An approximate one that is not shown
  to lie within them is not written, and the area and the counts of the same boundary are not either; the
  bounds stand alone (`Enclosed.beside`). Without bounds the approximate value has its weak label, and
  the reason why there are none stands under it.
- **No boundary.** Where leancad does not build or measure the boundary, the bounds are the message, and the
  reason is a warning. Without bounds it stays an error, which says why there are none.
- **No measure.** leancad can find a boundary and have no measure for one of its faces, as for a ring cut
  along its tube (`LeanKernel.Brep.account`). Then the message has the numbers of faces, edges and vertices
  as well (`Outcome.counted`). They are marked approximate always, since nothing confirms them, and where
  leancad does not tell the number of faces the message says so.
- **A shell with no hollow.** leancad measures a shell whose wall fills the solid, and says so when it is
  asked (`LeanKernel.Solid.shellFills`, `hollowedFills`). `#cad` asks for each call of `shell` or
  `hollowed` in the term, in the steps of a `do` block and in the definitions of the file (`wallCalls`), four at
  most, and warns at the call, or at the term with the name of the definition. The answer has two seconds.
  No warning means "not shown": a call in a branch or in a function that is an argument is not looked at.
- **When.** The bounds need the recipe alone. The command starts them when it has the recipe, beside the
  measurement (`startBounds`). With an engine that elaborates a command again, it waits half a second
  for them beside a value, and then says that they are being computed; they come by themselves as a late
  value does (section "Cost"). After two seconds without the exact value it shows the bounds
  alone, and the exact value comes later. Plain `lean` waits for them.
- **What they cost.** The work ends when the two numbers are within a hundred-thousandth of the volume, at
  the limit `cad.timeout`, or at a limit of memory (about 200 MB of numbers), and gives what it has then.
  At most two of these computations run at a time. `set_option cad.bounds false` turns them off.
- **The memo** has the answer under the bytes of the recipe, also when there are no bounds. Bounds that a
  time limit cut off are computed again for a longer limit.

`boundsWarning?` (next section) is not shown when the tight bounds hold the value.

## Lofts

`#cad` takes a loft too: a term of type `LeanKernel.Res LeanKernel.Loft` or `LeanKernel.Loft`.

    volume 37333.33333333 ± 0.00000003, guaranteed
    leancad gives no exact volume and no area for a loft.

The same checks of the term come first (`sorry`, axioms, declarations that Lean's kernel checks again). Then
the command unfolds the term to its call of `LeanKernel.Loft.through` and evaluates the arguments of that
call (`loftRecipe?`). Lean's kernel must accept that the term is that call, and that the arguments of the call
are these (`Measure.bindLoft`). The second check is needed: two calls can be equal by definition although the marks of their
outlines differ, since the loft does not depend on those. The verified measuring program computes the bounds from the arguments. A term that is no such call by definition is evaluated in the process of
the file, and its bounds are "computed bounds, not confirmed". A refusal is an error at the smallest call of
`Loft.through` in the source of the term, else at the term. Late bounds come by themselves.

The kinds of a loft are the arguments `skin`, `matching`, `below` and `above` of the call. With the cursor on
the call, the CAD library offers each choice as a code action (`CadView.Cad.LoftKind`), so they are in Quick
Fix, and "CAD: Change the Loft's Kind…" opens a list with only them. In a CAD view that
shows a loft, the choices are those of the loft shown (`docs/design/cad-view.md`). A choice rewrites its one argument, by its name or in its place, and its default
takes a named argument away. The choice now in force, also when it is a default, is unavailable with that
reason. With a straight skin the directions at the ends are unavailable. When a direction is given, the straight skin is
unavailable, and a second entry changes both. Angles, holds and corner numbers are written with a first value, to
be changed in the text. What does not fit is refused by leancad at the call.

A loft joined to solids, cut by them or intersected with them (`LeanKernel.Loft.Built`, `loft.built ∪ flange`) is
taken too. Its bounds and its triangles (`Loft.Built.volumeWithin`, `Loft.Built.mesh`) are computed on a thread of
their own, the bounds always in the process of the file. No recipe of it goes to the measuring program, so
its label is "computed bounds, not confirmed". That computation has no limit of memory and goes on after the
time limit.

### Threads, pipes and smooth outlines

`LeanKernel.Approx.thread`, `Approx.pipe`, `Approx.extruded` and `Approx.revolved` give a `Loft.Built` too, in a `Res`. leancad
computes these shapes in floating point and has no interval for them. So a recipe that holds one
(`Loft.Built.approximations`) has no bounds and no exact value, and its only label is "approximate":

    volume about 1302.8, approximate

leancad computes the volume in two ways, and tells it only when the two agree within a stated part of it
(`Loft.Built.approximateVolume`); else the message says why there is none, as a warning. The text goes through the channel that
has the reasons why there are no bounds (`Measure.approximateText`), so no code that reads bounds can take it for one. A refusal always begins
with the words of a refusal (`Measure.builtRefused`), so no text of the user's file can pass for a volume.

A face of the scene has the names that leancad gives it (`Loft.Built.faces`): "bolt.crest", "pipe.start". In a part of several bodies
such a shape is a body with a recipe of its own (`LeanKernel.Body.shown`). It has its own line with the word, and its
volume is not added to those of the others. The scan is of the whole term and finds the floating point in it, so the
values of the exact bodies in the same part have the word "approximate" too. Their recipes and boundaries stay exact:
`#cad` of such a body alone says "exact". The STEP file of the part does not hold a shape in floating point: it is
written alone. leancad refuses to round, shell, draft or split such a shape, with a sentence.

What the bounds are about is a part of them (`VolumeBounds.about`), and the label follows from it
(`boundsLabel`). For a loft by itself leancad says what the bounds rest on (`Loft.standing`), and CadView keeps no list
of the kinds: "guaranteed" and "guaranteed for the corners as rounded" where the theorem `Loft.stated_spec` is about
the loft, else "computed bounds, not proved" with the reason. Only the answer of the measuring program for an accepted recipe gets this word
(`Measure.loftReplyOf?`). A loft with solids never has it. The numbers of a recipe are written by
leancad's `Tight.Answer.told` and in no other way, because the theorem `Solid.volumeWithin_shown` is about the numbers
that it writes. So are those of a loft that a theorem is about. For any other loft, bounds more than a hundredth of the volume apart are two numbers, "volume between 79000
and 139000".

The words for rounded numbers stand beside the label of a loft as beside that of a recipe.

The record of the command says that the term is a loft (`Record.loft`). The CAD view gets a scene from
leancad's triangles (`View.loftScene`): a face for each wall between matched corners, the two ends, and as
edges the outlines and the ways of the matched corners. It states no bound. There is no ray-cast picture
of a loft.

## The volume against its bounds

leancad computes bounds on the volume of a recipe with a box: `LeanKernel.Solid.volumeBetween s n`
halves the recipe's box until each piece leaves at most 2⁻ⁿ of the whole undecided, and gives two
rationals. leancad proves that the volume of the solid lies between them for a recipe whose numbers
are of the form above (`Fit`) and whose boxes hold their parts (`Boxed`;
`Solid.volumeBetween_spec` in leancad's `proofs/`). `#cad` checks the numbers and not the boxes, and
the bounds are computed by compiled code, so it never calls the bounds proved. It compares the
reported volume with them because leancad reports volumes that lie outside them, and negative
volumes, some of them marked exact.

The comparison is made only where there are no bounds from `LeanKernel.Solid.volumeWithin`, or none that
came as close as was asked (`Bounds.reached`): with `cad.bounds false`, for a recipe that has none, and
where the time or the memory ended before, since such bounds can be so wide that they hold a wrong volume.
Those bounds are
closer, and the reported volume is held against them (`Enclosed.beside`: an exact volume outside them
is an error, and an approximate one that is not shown to lie within them is not written). Until they
are there, the message says "bounds on it are being computed" under the volume. So the solid is
measured first at the depth `noComparison`, which computes no bounds and still finds a negative volume
or area. When there turn out to be none, the report that is there is compared at `cad.boundsDepth`
(`Dispatch.lean`, `comparedAt`), with five seconds at least, and the measuring program confirms the
report with its comparison. A comparison that does not end in time gives the warning "The volume of
this solid was not compared with bounds: the comparison did not finish within the time limit.", and in
the editor its result comes by itself.

The comparison (`CadView.Cad.compareWithBounds`, one function, which a kernel function of leancad
can replace) runs in a task of its own or, with `cad.bounds false`, inside the task that measures the
solid, after the report. The memo keeps its result. It tells four cases apart, and the type of the outcome
keeps them apart (`Outcome.contradicted` holds no report):

- **contradicts**: the reported volume or area is shown to be negative (no bounds needed), or the
  volume is shown to lie below the lower bound or above the upper one: the error of the section
  "What the command shows", and no value;
- **within**: the volume is shown to lie within the bounds: the values as they are, with no line
  added. The label keeps its rule; the comparison never makes a label stronger;
- **not decided**: neither is shown at this depth: the values, and a warning;
- **not compared**: leancad has no box that holds the whole recipe (`LeanKernel.Solid.extent` has
  one only where both parts of a union, either part of an intersection, or the first part of a
  difference give one), or the one it has holds no point (its lower corner lies above its upper one
  on some axis, which only a box given by hand makes: leancad's constructors make their boxes from
  their corners), so it computes no bounds, and nothing is negative: the values, and a warning.

Every comparison is exact: the sign of the volume, of the area and of the volume's difference from
each bound is read from the enclosure of the value (`LeanKernel.Val.enclose`) where it lies wholly
on one side, and from `LeanKernel.Val.sign?` of the exact difference where it does not. Floating
point is never used: it cannot tell the unit block's volume raised by 10⁻³⁰ from its upper bound 1,
or lowered by 10⁻³⁰ from its lower bound, which the exact comparison does. The enclosures, the
decimals and the closed forms of the values are computed once, in the task, with the report
(`CadView.Cad.Enclosed`); a contradiction holds them too, and a message only reads them, so an
elaboration served from the memo computes nothing from a value. The outcome depends only on the
recipe and the depth, never on the time or the machine.

leancad's bounds on a part that lies aslant, as `cylinder (vec 0 0 0) (vec 1 2 3) 1`, are fractions
of thousands of digits, more than a report of the measuring program holds
(`docs/design/cad-measurement.md`, "Wire format"). They are compared as they are; the outcome names
them rounded outward to 64 binary places, the lower one down and the upper one up (`outward`). A
volume that lies outside leancad's bounds and within the rounded ones is a contradiction all the
same: they are then rounded to more places, until the volume lies outside the bounds that the
outcome names too (`outsideRounded`).

The depth is an option (`cad.boundsDepth`, default 12), not a time budget, and it is part of the
memo's key. A depth above 16 (`CadView.Cad.maxBoundsDepth`) is refused with an error at the term
before anything is computed (section "Cost").

Who is wrong. A contradiction is a defect of leancad when every box of the recipe was made by
leancad: its constructors compute their boxes, and leancad proves those of `block`, `ball`,
`cylinder` and `ring`. A box given by hand can miss its part, and then a right volume lies
outside wrong bounds (the unit ball given the box [0, 1]³ reports 4π/3 against the bounds about 0.52
and 0.54 at depth 12). So the error says that the reported volume lies outside the bounds that
leancad computes, and that this is a defect of leancad unless a box given by hand does not hold its
part; where the term gives a box or a surface by hand (the checks of the section "The labels"), it
says to check that first.

What the comparison shows, and what it does not:

- it bounds the volume; of the area it checks only the sign, and nothing of the faces, the counts or
  the shape;
- it sees an error only when it is larger than the gap between the bounds at the depth used: of ten
  solids whose reported volume was raised by a tenth for a test, it told eight at depth 12 and two
  at depth 8; a volume twice too large, zero or negative was told each time at both;
- it rests on a theorem whose conditions `#cad` does not check: where a box of the recipe misses its
  part, the report and the bounds both go by that box, and a wrong volume can lie within the bounds.
  A box given by hand gets the weaker label. A cylinder with one end made with `boxed` and
  capped by a block reports about 31.415927 for 10π, approximate through the list.
- Without a box, only a negative volume or area triggers a contradiction. A bare half-space
  fails earlier, when the kernel checks that the part has an end.

## Linked theorems

`@[cad_proves s] theorem t : …` links the theorem `t` to the solid `s`. The link check refuses the
attribute when the declaration is not a theorem, when `s` is not a closed solid, or when the
statement does not mention `s` (the elaborated `s` does not occur in it): "cad_proves: the
statement of t does not mention plate, so it is not about that solid". Occurrences in an equality
`s = s` do not count. For example, `other.holds p = true ∧ s = s` cannot link to `s`.

The link check tests only for an occurrence. For example,
`s.holds p = true ∨ True` qualifies, although it tells the reader nothing about `s`. A `#cad` whose
term is the same as `s` shows each theorem's name and statement so the reader can judge it. For a
statement longer than 256 characters as Lean prints it, the command shows the first 256 and
marks the cut with "… (first 256 characters)". The limit does not apply to the axiom notes.

A link is not a verdict. Whether a theorem is proved is what IDEiL's re-check says, shown by the
mark beside the theorem with the rules of `docs/proved/MARKS.md`, and it goes stale with the text as
every mark does. `#cad` reads no mark and shows none; its notes on the axioms only rule a theorem
out.

## Several bodies

`#cad` takes a part of several bodies: a term of type `LeanKernel.Bodies` or `LeanKernel.Res
LeanKernel.Bodies`. The first line adds the bodies up, and each body has a line of its own:

    4 bodies, volume 64, exact, not proved
      cube.x1.inside.y1.inside: 16, exact, not proved
      …

The message has each name on one line. A name that is empty, or that has a colon, a comma, a quote or
a character that is not seen, stands in quotes with such characters written out
(`CadView.Cad.nameText`), so no name can pass for a line of the message.

A body goes through all that a single solid goes through: the checks of the term, the numbers of its
recipe, the scan of its code, the measuring program and the proposals of angles. Its label is the
one that it would have alone, or a weaker one: the scan and the term are those of the whole part.
The sum is exact only when each volume is and its closed form is at most 120 characters; its bounds
are the sum of all bounds and are confirmed only when all are, for a recipe marked as the worst of
them (`totalValue`, `totalBounds`). For more than one body the first line never says "guaranteed":
Lean checks the interval of each body, and that the bodies are apart is leancad's word. So its label
is "computed bounds, not proved" where each body has "guaranteed" (`BodyRow.added`). Without a volume of each body there is no sum, and the line says
how many have none. Bounds wider than a tenth of the volume say nothing beside a value, so the line
has the value with its label alone (`BodyRow.told`).

Nor is there one where two bodies are not shown to be apart, since a volume that is in both would
count twice (`Meets`). `LeanKernel.Bodies.meetings` checks the finished solid recipes.
It skips bodies stored as floating-point recipes (`Body.shown`). The report names these bodies
and withholds the sum. It still warns about overlaps found between the other bodies.
It names the solid recipes in undecided pairs. A running or timed-out check lists the solid
recipes awaiting a result separately from those left out. Quoted body names on a line without
a sum supply no label to the row.
For two solids, one can lie in a solid that the other was cut by, as
after a split (`Spec.partsApart_holds`), or boxes, cells or an exact boundary show that they have no
volume in common. Where the part has a box that is given by hand (`Scan.byHand`), only the first
counts. Bodies that are shown to overlap get a warning with their names, others a line that says
that it is not known. What boxes and boundaries tell is no more exact than the two bodies: with
recipes that are not exact the sum has that mark, the message says that no overlap was found and
that this is no proof, and two bodies only “seem to overlap”. They also only seem to where the scan
of the term calls it approximate. It is worked out in a task of its own
that the memo keeps with the bodies (`PartBodies.overlaps`). The lines, marks and files of the
single bodies stay as they are.

Lean's kernel looks at the names and recipes of all bodies at once (`Measure.bindBodies`), so the
splits and copies before them are worked out once. It works out a split where boxes tell on which
side of the tool each body is. Where a boundary has to tell, the bodies are not confirmed, and their
values are approximate. The same holds where the check needs more than `Measure.maxFuel`: one body
asked about one plane takes about a tenth of that, so a cube cut by three planes in turn, which asks
seven times, is just past the limit. The checks of a command also end after 30 seconds
of the kernel's time (`Measure.maxTime`), whatever `cad.timeout` is, and when the process has grown by
4 GB (`Measure.maxGrowth`): a part whose features decide by boundaries, such as `Bodies.keptIn`, takes
more memory for each step than others. The warning then says that Lean could not confirm the numbers
within its limits of time and memory and that nothing in the file has to be changed.

leancad looks at boxes, and where they do not tell at the boundary, to see which bodies a tool goes
through. `Bodies.split` marks what it makes of a body as no more exact than the boundaries that it
read, so a split of a cube by planes is exact, and one that a traced boundary decided is approximate.
Where boxes tell that a body is wholly on one side of a tool, the body is no more exact than the tool,
unless the tool is only rounded and far away. `Bodies.splitEach` splits by each of its tools with
`split`, and `Bodies.keep` and `Bodies.without` choose whole bodies by their names, so the same marks
hold for them. All of this counts only beside the functions of `allowed` (above).
`LeanKernel.Bodies.splitAs`, which is told the bodies, reads no boundary: its bodies keep the label
that their recipes have.

    #cad cube where "corner" := "red", "core" := "#808080"

gives bodies colors, as a name (`Color.named`) or six hexadecimal digits. A color for a name that
the part does not have, or for a single solid, is an error at that name. The record of the command
holds the colors (`Record.colors`) and says that the term is a part of several bodies
(`Record.bodies`).

`CadView.Cad.SeveralStep.files` writes the bodies, or chosen ones, as one STEP file, each as a solid
with the name of its body. leancad's comparison of the file with the solids does not read the names.

## Terms that are no solid

A library can have `#cad` show the terms of a type that is no type of solids. It gives a function the
attribute `cad_shows` (`Shown.lean`, `Shower`). For a term of its type the function gives a claim: a
recipe with a proof that the term is its solid, or two recipes with a proof that the term lies between
their solids. The package `space/` does this for the sets of Mathlib
([Solids and the sets of Euclidean space](space-package.md)). `cadview/` imports nothing of Mathlib.

`#cad` prints the claim as a message of its own, before the values. It then evaluates each recipe as it
evaluates every solid, with the same record and the same labels: a claim changes none of them. For two
recipes the values come after the words "The inner solid:" and "The outer solid:".

The claim begins with "Proved:" only when the relation is the one of leancad's proofs, by its digest
(`knownMeanings`), leancad's kernel is the one of this library, the theorem rests on Lean's three
standard axioms alone, and Lean's kernel accepts it again with everything that it uses outside Lean's
library, leancad's kernel and Mathlib (`judge`). The theorem is about the recipe in Lean's logic, and
the solid that is shown comes from compiled code. So the scan of each recipe must also find no code
that need not compute the value of a constant (`otherSolid?`: `implemented_by`, `extern`, `export`, an
initialization, a `partial` or opaque definition, a lemma of a replacement that is not proved), and it
must not stop at `cad.scanBudget`. Else it begins with "Claimed, not proved:" and says why.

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
nothing (no message); it still decides whether the term may be evaluated at all and keeps the
answer in the record (section "Proofs that compiled code relies on"). IDEiL's CAD worker elaborates with it, so that a solid is computed only when a
viewport asks for it, in a process that its supervisor can end.

## Cost

`cad.timeout` (default 30,000 milliseconds) is the limit of the whole command: Lean's check of the
recipe, the measuring program and the bounds end there, and a check that is cut short gives the
weaker label. An option in a file changes it for the rest of the file. The check of a value that is
there gets five seconds at least. In an engine that elaborates the command again later, Lean's check
that the recipe is the value of the term holds back no number (`Measure.checkingTask?`). After two
seconds the message comes with approximate values and "computed bounds, being confirmed". The check goes
on for the time of `cad.timeout`, one of them at a time, and an edit that ends the lease of the command ends
it too, after two seconds when another check needs the place, else after fifteen (the same command, elaborated
again by the engine, needs seconds to come to its check). After it the engine elaborates the command again, and the message says "guaranteed", or "computed
bounds, not confirmed" with the reason. That run takes the answer only for the same environment object,
term and bytes. With `cad.timeout` above its default the command waits for the check. A term that has a
constant which only its own command declares is checked in the command, for five seconds at most. A recipe
from `filleted` or `chamfered` can need longer than all of this. The measuring program is also
stopped when it holds more than 4 GB. leancad's own computation in the process of the file runs in a task
of its own (dedicated thread). The command waits for it to the same limit, but at most 15 seconds
in an engine that elaborates it again later, unless `cad.timeout` is above its default. That code cannot be stopped. A solid that takes
longer gets a message at the term, "leancad has not finished this solid after N ms". In IDEiL's
engines it is information: the solid is still being measured, and its number appears by itself (next
section). Plain `lean` and the external engine do not elaborate a command again by themselves. There
it is a warning, which says how to wait longer (`set_option cad.timeout`), and that no value is shown
until the command is elaborated again after the end of the computation.

The wait bounds the command, not the computation. Lean checks the rest of the file, and leancad goes
on in the process of the engine, also when an edit has removed the command. The engine counts the
commands of which a computation still runs (`Session.computing` of
`Ideil.Engine.Embedded.CadHost`): those of the present text, and those that no document has any
more. When the file is checked and one of them runs, the engine item of the status bar says
`[leancad computing]`.

- The default supervised engine keeps its worker as long as leancad computes for the present text
  only: a new worker would start the same solids again from the start, after each edit below them.
  When an edit takes the command away, the worker has work that nobody waits for, and the
  supervisor replaces it (`docs/design/engine-worker.md`, "A worker that does not stop"). Restart
  Engine and closing the file end it at once.
- In the embedded engine nothing ends it but the end of the editor, which does not wait for it. The
  editor says so when it opens such a file and at Restart Engine, and names the engine that helps
  (`cadWarnMessage`, `cadRestartMessage`).

A computation belongs to one command (`CadView.Cad.MeasureMemo`): the first one that asked for the
solid. Another command that asks for the same solid while it is computed joins the computation. It
takes the computation over when the lease of the command before has ended (`cad-measurement.md`, "The
text and the import of a result") and its own holds.

- An edit above a solid ends its command, and so does a comment in the empty line below it, which
  belongs to the command. The new command joins, and the same computation goes on for it. Lean
  elaborates the commands above it first. For that time no command of the present text has the
  computation.
- The same solid two times in a file is one computation, and it belongs to the upper command. When the
  lower one is deleted, nothing changes. When an edit ends the lease of the upper one, it ends the lease
  of the lower one too, because a lease goes from the start of the text to the end of its command. Both
  are elaborated again, from the top, and the first one that asks takes the computation over.
- A command that no document has (one of the scratchpad, or of a run whose text changed before the
  command started) starts a computation or joins one, but it takes none over. The first command of the
  text that asks takes over what such a command started.

**The number comes by itself.** A command that stops waiting says so to its host with a task that ends
when the computation has ended (`Measure.leave`, `Lease.late?`). When that time has come, the engine
elaborates the same text again over the same import, from the highest such command on
(`resumeAfter` in `Ideil.Engine.Embedded.create`, `cutFrom?`). The commands above it keep their results.

- *No old number can come this way.* The engine takes no value from the computation. It only starts a run
  of the present text, in which the command makes its key, asks the memo and gets a lease of its own
  as after an edit at that place. For the document the run is such an edit (`Session.beginRun`):
  each lease from that command on ends. When the text above the end of the command, the import, the
  file or the trust changed before, the lease of the command that waited is gone, and the engine
  does nothing.
- *When.* The engine waits for the end of the check of the file, so that it takes no work from a slow
  command below the solid, and for the end of a re-check of the saved text, whose verdict stays. When the
  messages are those of a fresh elaboration for a re-check, every command is elaborated afresh.
- *What is shown until then.* The messages of the run before stay until the new run has ended. They are of
  the same text over the same import.
- *A bound.* The engine does it at most four times for each command of a text (`CadHost.resumesMax`),
  so a computation that starts anew each time does not go on for ever. A part with many bodies therefore
  asks for a run once when the first bodies are measured, and then when all the others are
  (`Measure.leaveSome`). The memo keeps the reason when a
  computation that a command left gave no value to keep (an evaluation that throws, a result over the
  limit of a reply). The command then shows this reason as its error. A command with a longer wait than
  the computation took starts it again.
- *The label.* The run that has the value from the memo has the whole of `cad.timeout`, and five seconds
  at least, for the independent measurement, after Lean's check of the recipe (section "Cost"). A solid
  that needs longer than that is shown as approximate, with the reason. A longer `cad.timeout` gives it
  the time.
- *The cost.* The commands below the solid are elaborated one time more.

Rejected: a number that the command's own task adds to the messages after its end (`Core.logSnapshotTask`).
The file is then not checked as long as leancad computes, and the message before the number cannot be
taken back.

The count sees a command by the function that the host gives it for its answer: the computation has
that of the command to which it belongs, and Lean releases it when the computation ends (`whileHeld`).
It does not see the parts of a solid that `#cad` measures one by one after a refusal, to find the
smallest part that is refused (`evalPart`). When such a part takes longer than the wait, the
supervisor replaces the worker as for any other work that did not stop.

The results are kept in a memo of the import, keyed by the elaborated term, by every constant
outside leancad and Lean's library that the term reaches, with its type and, for a definition or an
opaque constant, its value and what gives its compiled code (`implemented_by`, `extern`, an
initialization), and by the lemmas that can put other code in the place of a constant in the code
that computes it: the `@[csimp]` lemmas in force that are declared outside leancad and Lean's
library and the lemmas of the scan's replacements, each with its statement (`memoKey`). So a result computed while such a
lemma was in force (inside a section, before an edit that deleted it) is not served once it is out
of force, and an edit of such a constant makes a new key (a test elaborates one `#cad` after four
texts of a definition and an opaque constant in one process), and an unchanged command elaborated
again can reuse both measurements after the current checks. When a computation ends, its result goes
into the memo without a question to any command: it is what the code of its key gives, in its own
import, also when the command is gone. A computation that failed leaves nothing, or its reason when a command
stopped waiting for it. Only a command whose
own lease holds shows a result. The memo keeps at most 64
results of each kind. It declines entries that exceed the shared data budget. A term whose scan stopped
at its budget is not computed (above). leancad's marks for the angles of `degrees` have a memo of the same
kind, and they are computed only for a solid that leancad measured: `degreesExactness` takes long
for an angle halved many times (in plain `lean`, interpreted: 89 ms for 3/2^12 of a degree, 2.4 s
for 3/2^18, 12.5 s for 3/2^20), and the same work then serves every later elaboration. A file with
three `#cad` of a block beside `degrees (3 / 2 ^ 18)` took 8.0 s in plain `lean` when each
elaboration asked again, one angle after another, and 3.1 s with the memo. Both memos belong to one
import of the file's modules and are dropped with it (the next section): a new worker, a restart, or
another document in the embedded engine computes again.
A constant that the term, or a definition it reaches, names only in a proof or a type is not in the
key: compiled code erases it, so it runs no code, and the term itself, with its proofs, is.

**The kernel's check again** (section "Declarations that Lean's kernel checks again") runs at each
elaboration of a `#cad`, before the memo is asked: the walk of the reach and its hashes each time,
the kernel's check only for the declarations that are not kept as accepted. Measured in plain
`lean`, interpreted, on this machine: for a term whose reach holds 601 declarations of the file
(300 definitions, each reading an array on the strength of a theorem of its own, and those 300
theorems), the check took 129 ms the first time and 36 ms when every declaration was kept, and the
whole `#cad` of that term 0.41 to 0.51 s against 0.27 s without the check (three runs each, the
machine under load); the samples reach 2 to 8 declarations, 2 to 4 ms. A term that reaches far into a library outside
leancad and Lean's own (Mathlib, say) can pass `cad.kernelBudget` and is then not evaluated until
the budget is raised.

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
the sponge, say) gets the warning, and its value appears by itself when it is done.
The parts that the search for a refused part or for the place of a warning evaluates are not kept in
the memo. Most are cheap (a refusal of a recipe builds no boundary, and the surfaces of a part are
read from its recipe), but a part that is the result of a round or a chamfer runs that operation,
which builds a boundary. The solid, angles, additional measurement and diagnostic parts share
one wait deadline. The additional work has a wait limit of 600,000 ms even when the option
allows more. Kernel checks have their own limits. The command waits through cleanup of its
child process. These limits do not bound total elapsed time.

**The comparison with the bounds** is made only for a solid without bounds from `volumeWithin`
(section "The volume against its bounds"). Its cost is the bounds (`volumeBetween` at the depth, below) and the enclosures
of the volume and the area, which the decimals of the messages read: all of it counts inside the
wait, and an elaboration served from the memo computes none of it. Measured on this machine, single
runs of a program that computes each part's report, then the enclosures, then the bounds at depths
4, 8 and 12 (in ms; "plugin" with leancad's compiled library loaded, "interp." interpreted; the
bounds cost about the same both ways, as they are rational arithmetic):

| Part | report, plugin / interp. | enclosures, plugin / interp. | bounds at 4 / 8 / 12, plugin | interp. |
| --- | --- | --- | --- | --- |
| plate with two holes | 11 / 34 | below 1 | 27 / 91 / 309 | 33 / 113 / 375 |
| sponge, one step | 38 / 231 | below 1 | 43 / 132 / 354 | 48 / 160 / 415 |
| sponge, one step, in a ball | 45 / 195 | below 1 | 50 / 172 / 564 | 55 / 194 / 645 |
| sponge, two steps | 842 / 5294 | below 1 | 233 / 837 / 2169 | 263 / 968 / 2500 |
| sponge, two steps, in a ball | 1355 / 5118 | 12 / 15 | 235 / 928 / 2442 | 270 / 1075 / 2744 |
| two linked rings | 116 / 2407 | below 1 | 14 / 270 / 1881 | 21 / 380 / 2727 |
| the roof less the post, `roundedRoof` of the tests | 3594 / 6784 | 1716 / 2631, the volume | 37 / 147 / 493 | 69 / 259 / 985 |
| `roof ∩ corner` | 3445 / 6819 | 1665 / 2561, the volume | 38 / 149 / 534 | 65 / 288 / 915 |
| a cylinder cut by two balls (`Labels.lean`) | 8117 / 15487 | 4757 / 7966 | 17 / 108 / not run | 20 / 129 / not run |

The default depth is 12. On 19 solids of leancad's own collection of parts, the bounds lie 14 % of
the volume apart at depth 12 and 49 % at depth 8, and they take 0.82 s and 0.21 s (medians, on a
busy machine). The slowest, a milled profile whose report takes 21 s, has bounds in 17 s at depth 12
and in 3.5 s at depth 8. A greater depth gives closer bounds at a cost that multiplies with each
step (by a third to nearly twice on the parts of the table), and a solid whose bounds take too long
can have a smaller one; `set_option cad.boundsDepth` sets it, up to 16
(`CadView.Cad.maxBoundsDepth`). leancad's computation cannot be stopped, so a depth above that is
refused with an error at the term, before anything is computed: at depth 16 the bounds of
`roundedRoof` took 2.1 s, those of the unit ball 0.85 s and those of the sponge of two steps in a
ball 7.6 s, interpreted (0.67 s, 0.23 s and 2.7 s at depth 12), and each further step multiplies
them again. A volume with integrals (where a ball meets a cylinder) has enclosures that cost about
as much as its report, and they count inside `cad.timeout`: such a part, interpreted, can need a
longer wait than the default (the cylinder cut by two balls of `Labels.lean` needs about 24 s).

**The search for proofs that compiled code relies on** (section "Proofs that compiled code relies
on") adds to the scan a lookup of the axioms of each constant that the scan meets outside leancad
and Lean's own library, and of the whole term. Lean keeps a table of the axioms of each imported
module's constants, so a lookup of an imported constant reads that table, and only the file's own
constants are followed. Measured on this machine, the scan of every `#cad` in the fixtures and the
samples of the tests as they were before this search (the time from the start of the scan to its
end, summed over the commands of a file, single runs of plain `lean`; "after" with the search and
the lookup of the term's constants):

| File (number of `#cad`) | interpreted, before / after (ms) | with the plugins, before / after (ms) |
| --- | --- | --- |
| `Weaker.lean` (66) | 1364 / 1370 | 125 / 127 to 131 |
| `Labels.lean` (14) | 297 / 302 to 305 | 33 / 34 to 35 |
| `VolumeBounds.lean` (19) | 254 / 259 to 263 | 26 / 31 to 34 |
| `Memo.lean` (3) | 75 / 76 to 79 | 11 / 12 to 13 |
| the five samples (10) | 250 / 263 to 277 | 33 / 35 |

The search adds at most a few milliseconds to these commands, within the spread of single runs;
most of a command's scan is the walk itself. One search serves all the constants of a command and
looks at each of the file's own constants once, so a term that reaches a long chain of the file's
own definitions costs a walk of the chain, not one for each of its links: a `#cad` of a block
sized by the last of 2,000 definitions, each made from the one before it, adds 0.4 s to the file
in plain `lean`, leancad's run included. No state is kept from one command to the next: a refusal is decided at each
elaboration and never kept in the memo.

In the embedded engine these computations run in the editor's own process. The editor's engine guard
(`Ideil.UI.EngineBridge.guardEngine`, `docs/design/engine-worker.md`) treats a file with `#cad` as
one with `#eval`, wherever the word stands in a line's code (also after `set_option … in`, the form
that the timeout warning suggests, and glued to the words around it): with
`IDEIL_EVAL_GUARD=external` the file goes to the external engine, and by default the editor says
once that a slow `#cad` cannot be stopped there, and that the supervised engine can end it. The
embedded engine's Scratchpad refuses `#cad` as it refuses `#eval`
(`Ideil.Engine.scratchRunsCode`). The default supervised engine runs them in its worker, which
Restart Engine replaces.

The engine program (`ideil-engine`) gives its answer and then ends its own process (`engineMain`). A
return from `main` would wait for each task that still runs, and a program that waits for leancad
has its answer and does not give it.

## State kept between commands

Everything that `#cad` keeps from one elaboration of a command to the next, and why an entry that
no longer fits cannot give a stronger label. An import is one import of a file's modules: the
worker of one document, or each document and each restart of the embedded engine, which imports
again in the same process. The state of an import lives in an environment extension whose initial
state is a new reference for each import (`registerImportRef`); Lean makes that state once for
every import, also when a process imports again after a module was rebuilt.

| State | Key | Emptied | Why a stale entry gives no stronger label |
| --- | --- | --- | --- |
| ordinary outcomes and proposals (`candidateTask`) | `memoKey`: the term, the depth of the bounds (`cad.boundsDepth`), each constant it reaches outside leancad and Lean's library, outside proofs and types, with its type, value, the attributes that give it other compiled code (`implemented_by`, `extern`, `export`, an initialization) and whether it is the constructor index that Lean generates with its code set once (`Dep.ownIndex`), the compiled code (Lean's IR) of those that the file declares and of the file's code that this code calls (`moduleCode`: a definition compiled while an `implemented_by` named other code keeps that code after the attribute is set back to the same final value), the symbol of each (`Dep.symbol`, which names its package), the constants reached under whose symbol a declaration is exported (`Scan.exportedUnder`), the lemmas that can replace code, with their statements | with the import, at most 64 kept | within an import the imported modules do not change, and the key holds everything of the file that the result rests on, its compiled code included (a constant named only in a proof or a type runs no code, and the term itself, with its proofs, is in the key); a rebuilt module is a new import |
| angle proposals (`angleTask?`) | the angle and the lemmas in force (`memoKey`, with the depth 0) | as the results | a new check of the rational and two exact marks are required |
| completed separate reports | canonical payload bytes including build, result kind, depth, full recipe and ordered angle rows | as the results | a new binding of the whole and each angle, current scan and permission are required |
| measuring and angle slots, attempt and job counters | per process | slots released after cleanup, counters live until exit | these serialize work and identify jobs, never authorize a result |
| registered callback and retirement flag | per process | never | a duplicate invalidates authorization, and the callback obtains a lease for the current command |
| the documents of the engines of a process (`CadHost.Control`) | the number of the document, which its import carries in its options; for each its path, its present text, and the first changed byte of each later text (`CadHost.Texts`) | a new document at each new import; removed when the engine ends | a command gets a lease only with the number of its import, its path and the same text up to its end; a later change before that end, a new import, the end of the engine and the end of trust end the lease for good |
| imported lemmas of the form of a `@[csimp]` lemma (`importedFormsRef`) | none: one value for each import | with the import | computed from that import's own modules; the file's own lemmas are read at each command |
| trusted modules (`kernelModules`, `leanLibraryModules`), the digests of leancad's modules (`builtKernelDigests`) and the list (`weakerList`) | none | never: fixed when this package is built | part of its code; a module outside the lists is scanned, and a module of leancad whose digest differs makes the label approximate |
| declarations that Lean's kernel accepted again (`recheckedImports`) | the limits of the check (`maxHeartbeats`, `maxRecDepth`), each imported declaration with the hash of it and of its reach (`reachHashes`) | with the import | an imported declaration does not change within an import, and an entry with another hash or other limits does not count; a rebuilt module is a new import |
| declarations of the file that Lean's kernel accepted again (`recheckedHere`) | the same, for the file's own declarations | with the environment: it holds for the environments that grow from the one it was kept in | in the environments that grow from one environment, the kernel's declaration of a name changes only when a declaration is added without the kernel's check under that name, and then it differs from the elaborator's, which `recheck` refuses before it asks what is kept (`sameDecl`); an edit above the entry, or a command elaborated without keeping what it added, makes an environment that does not see it; the hash of the declaration and of its reach is in the key besides |
| imported declarations under names of the compiler's own code (`importedCompilerNamedRef`) | none: one value for each import | with the import | computed from that import's own modules; the file's own declarations are read at each command |
| imported declarations exported under a symbol (`importedExportsRef`) | none: one value for each import | with the import | computed from that import's own modules; the file's own declarations are read at each command |
| names that a scan saw exported, under a symbol that another declaration is exported under, or under a symbol under which the process can hold other code (`otherCodeNames`) | the name | never: it lasts as long as the process (an `initialize` runs once in a process, also when it imports again) | it only weakens: Lean's interpreter keeps the code that it found under a symbol for a name until the process ends, so a name in the set may run that code in any later state of the process |
| the constants of an import, and those that a module outside leancad and Lean's library declares under a name that Lean's table gives to one of their modules (`importedOwnersExt`, `displacedConsts`) | none: one value for each import | with the import | made from the environment of that import when its modules are imported, and nothing of a module's data is read later; a constant of the file is never among the imported ones, so it is never trusted |
| the records and links (`records`, `cad_proves`) | in the environment | with the environment | no label is read from them |
| computations still running | the memo entry that holds them | with the import | their result is served only from the memo of the import that started them |
| the count of the computations that run (`CadHost.running`) | one entry for each command that got an answer from the host, with its lease | the entry when the computation of the command has ended | no label is read from it: the engine item and the supervisor read it |

## What is not detected

1. Floating point inside leancad that its mark does not record and that is not reached through a
   function of the list or a constant whose type mentions `Float`. The label rests on leancad's own
   mark there; the signs that `Exactness.lean` reads only weaken it.
2. Rounding in exact arithmetic in the user's own code (a series cut short, a rational chosen near
   an irrational number), in a function of Lean's own library whose type mentions no `Float`, in
   code that `extern` names, or through leancad's functions whose names and contracts say that they
   give a bound or an approximation as a rational (`Iv.sqrtLo`, `Iv.sqrtHi`, `Iv.pi`, `Iv.piTo` and
   the other ends of enclosures, `Alg.rat`, `simplest`, `amid`, `up`): leancad then computes exactly for
   the solid as given, which is not the solid that was meant, and the label is about the solid as
   given (a block sized by `Iv.pi.lo` is "exact, not proved"). Floating point in the user's
   code is detected (above).
3. The link check is about the text of the statement: a statement that mentions the solid inside a
   larger term (a theorem about `plate ∪ ball`) is linked to `plate` too. The link only points at
   the theorem; its mark is what says whether it is proved.
4. A file or an imported module can deliberately replace the elaborator, change its private
   state or write a diagnostic of its own. The command can speak only for its own messages.
   Ordinary execution of compiled definitions, including those of a project library, stays
   subject to the checks above.
5. The command relies on the host to verify the compiler, runtime, callback and protected
   modules before admitting the project. A module name cannot establish this. An ordinary
   startup has no such guarantee and cannot give an exact label.
6. A scan cannot inventory all compiled helpers and retained libraries. `exportedOver` checks
   the stem, boxed and initialization symbols in the supplied export table. `heldUnder?` checks
   known toolchain and app symbols. The command treats every candidate as untrusted, including
   one affected by code that the process retains. The separate measurement takes data only.
7. A module whose compiled code is older than a module it imports. The compiled code of a module
   holds code of the modules it imports (definitions inlined into it, instances, specializations).
   When an imported module is built again and the module that imports it is not, the code that
   runs is that of the old version while the scan reads the declarations of the new one, and the
   declarations alone cannot diagnose an inconsistent build. The binding still checks the
   proposal against the declarations that the kernel actually has. `lean FILE` and
   `lake env lean FILE` give the compiler whatever compiled imports are on the path, so every
   result of such a run, theorems included, is about those files; `lake lean FILE` checks the
   imports first and is the one to use. The editor asks Lake too, each time before it imports the
   library: in a project it shows no measurement over imports that Lake does not take as up to
   date, and it discards an answer when an imported module changed in the meantime
   (`docs/design/project-settings.md`, "The question before an import of `CadView`"). An edit
   below the header imports nothing, so its measurement is about the modules as they were at the
   import. The scan
   reads declarations, not compiled code, so it cannot see the old code, and the times of the
   files do not tell either: Lake's caches unpack modules in no order of their imports (in a copy
   of Mathlib fetched that way, 6054 of 8712 modules are older than one of the modules they
   import), so a check of the times would weaken correct labels everywhere.
8. A wrong volume that the comparison with the bounds does not see (section "The volume against
   its bounds"): one within the bounds at the depth used, one of a recipe whose box misses its part
   (a box given by hand weakens the label; one that `Solid.boxed` computes does through the list),
   one that is not negative in a recipe without a box; any wrong area that is not negative; and
   any wrong count of faces, edges or vertices, which nothing compares.
9. A box or a surface given by hand that `#cad` cannot see: one made by code that runs while the
   file is elaborated (item 4), or one inside leancad or Lean's own library, which `#cad` trusts.
   A surface that a term takes out of a solid that leancad made, with a `match` or with a function
   of leancad that lists them (`Solid.surfsOf`), and puts into a part of its own (`prim [s] none`)
   keeps the label whatever its kind: the scan looks for the surfaces that a term writes, so there
   the label is right only as far as leancad measures that kind of surface right in its new place.
10. A proof inside leancad or Lean's own library that Lean's kernel did not check: `#cad` has the
    kernel check again every declaration that the term relies on outside them (section
    "Declarations that Lean's kernel checks again"), and trusts their modules as they were built
    (leancad's gate holds its declarations to the three axioms), also a module that takes the place
    of one of theirs (item 5). A false statement that the kernel accepts would be a fault of the
    kernel. Code of the file or its project that runs in a constant's place makes the label
    approximate, and the term is still evaluated: the function that `implemented_by` names, a
    declaration under the compiler's name for the constant's body (`Compiler.mkUnsafeRecName`) that
    Lean did not make from that body, the action of an `@[init]` or `initialize`, and code that
    `extern` names. Such code can compute another value than the one that Lean's logic gives the
    constant, and a proof that compiled code erased and relies on (an index within an array, proved
    by `decide` of the constant's value in Lean's logic) is then not true of what runs: a read
    outside an array ends plain `lean` and the embedded engine by a segmentation fault and a
    supervised worker with exit 139, as `#eval` of the same term does. Lean's contract for these
    attributes is that the code agrees with the declaration; `#cad` refuses a term only for a proof
    that is not one (`sorry`, another axiom, a declaration that the kernel does not accept, unsafe
    code).
11. A `partial` definition inside leancad, whose body the label trusts to compute its value as it
    trusts the rest of leancad's code (leancad's two are in floating point, which weakens the label
    by itself; a test lists them); and a twin of Lean's own kind (a definition with the safety
    `partial`, beside a definition with Lean's equation information) that code run while the file
    is elaborated declares in the place of the one that Lean would make (item 4).
12. A `@[csimp]` lemma on a function of Lean's own library that a later Lean applies to the code
    that it takes in from an instance (section "The labels", the operators and literals of
    rationals): at Lean 4.36.0 it changes no value, and the tests' recipes would fail if it did.
13. Compiled code that is not compiled from the declarations because a metaprogram of the file or
    of a module of its project replaced a declaration after Lean compiled it: a declaration added
    without the kernel's check under a name that is taken (`Environment.addDeclCore` with
    `doCheck := false`, `addDeclWithoutChecking`) takes the old one's place in the kernel's
    environment, while compiled code stays the old declaration's. The kernel's check again accepts
    the new declaration, and a value of the old code can show "exact, not proved" where a theorem
    that the kernel checked says otherwise, or a read past the end of an array can end the process.
    Lean's own sign: it prints the panic "duplicate normalized declaration name" where that happens.
    In the file being elaborated the elaborator keeps the old declaration, and `#cad` refuses a term
    that relies on it when it compares the two (`sameDecl`); in an imported module the module's
    declarations are the new ones, and only compiling them again would show that its compiled code
    differs, which `#cad` does not do. This is code of the file or its project that runs while Lean
    elaborates (item 4), as is compiled code that a metaprogram writes into the compiler's tables
    itself: the trust in the folder covers it, not the label.
14. The loader can choose code from another package or an exported symbol. This can
    affect an imported definition, a helper that the compiler makes, the generated
    definition of the solid or the ordinary mark of an angle. The scan cannot identify
    every such choice. The label requires a binding of the candidate data against the
    original expression and each eligible angle, even for an ordinary project dependency.
    A separate program recomputes the report and angle marks without loading any project
    code. The engine's workspace trust decision controls permission to run the project.

## Tests

The engine suite also has focused commands. `ENGINE_LANE=cadvalues bash tests/engine/run.sh`
runs the ordinary diagnostics, samples, sketch and data checks of `cad` independently. The
embedded engine, both supervised workers and the matching private compiler read the same
examples. The compiler reports JSON, so the comparison checks its status, parses that output
and compares each diagnostic at its start. `ENGINE_LANE=cadhosts bash tests/engine/run.sh`
also checks the warning with stock Lean, the private compiler and Lake, repeated imports,
updates and permission changes in the workers. The complete `cad` lane includes additional
checks of how the compiler handles declarations. `ENGINE_LANE=cadgeometry bash tests/engine/run.sh`
runs the ordinary scenes, pictures, edits and trust checks from `cadworker`.
`ENGINE_LANE=cadscan bash tests/engine/run.sh`, which every gate runs as its step
`engine-cadscan`, asks the scan and the memo's key by data alone (`ScanRules.lean`,
`MoreRules.lean`, `Recursors.lean`, `MemoKeys.lean`): each entry puts a declaration or an attribute into a copy of the
environment, or takes a small term that needs none, asks for the reasons, the refusal or the key,
and throws the copy away, so no `#cad` command runs and no term is evaluated. An entry fails when
its rule of the scan, or its field of the key, is gone. `NumberForms.lean` puts a number that
leancad's exact arithmetic does not cover at each place of a recipe and asks for the refusal.
`Recursors.lean` gives the recursor of lists other code by a proved `@[csimp]` lemma, as Mathlib does,
and holds each answer of the scan against the constants that the compiled code reaches.
`KernelFunctions.lean` walks what leancad's public functions with a solid, an angle or a number as
result can run, where the scan finds nothing. It fails with the name of each function there that takes
a number out of an enclosure, rounds one, or is given a boundary, and has neither an entry in
`cadview/CadView/Cad/Weaker.lean` nor a reason in the file. That the command puts a reason at
the right part of the term, and what code that runs in the place of a constant computes, are the
matter of the lane `cad`.

- `tests/engine/run.sh`, lane `cad` (fixtures `tests/fixtures/cad/`, each run from a folder of its
  own outside the repository as a loose file):
  - `Labels.lean`: an exact closed form; two with a nested root whose coefficient is negative, as the
    last term and as the first; two from rational numbers alone, one with such coefficients before
    integrals and one with a logarithm; approximate values with the reason at the part that made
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
    stopped by `cad.scanBudget`, not evaluated; and a boundary made by hand that leancad's mark calls exact but
    that has an edge whose ends are known only approximately, which `kernelWord` calls inexact; then
    recipes with a number that leancad's arithmetic does not cover, each refused with the errors at
    the term and at the part: the root of -1 written in the term, by a definition in a part of a
    union and in a moved ball, the root of 1 - √2 in a definition, the root of 0 in a flat sum, and
    two roots out of order; a radius written in the same way that is of the form, exact, not proved;
    the check on sines, cosines, roots and what sums, products and quotients of them give, all of the
    form; and one surface of each kind, whose numbers must all be among those looked at;
  - `Approximate.lean`: threads, pipes and smooth outlines: the word "approximate" in every line, the names of their faces, beside an exact
    body, and the refusals.
  - `Bodies.lean`: a part of several bodies: the sum and each body with its label, an exact body
    beside an approximate one, a box given by hand in one body, a missing proof, colors, refusals; one
    `#cad` for each entry of `bodiesList`; an exact body that a traced boundary found untouched by the
    tool, a split made of leancad's parts without the marks, a body taken apart, a field of one read
    by its place, and a function of the file that has the name of leancad's `split`, all approximate;
  - `Patterns.lean`: copies round an axis at angles with square roots, exact; at others, rounded or
    approximate; places of copies taken without their mark, or with a mark that the file wrote,
    and what a file makes of the numbers of rounded copies, approximate;
  - `Pieces.lean`: a cube split from two sides in one feature, and some of its bodies kept, exact; with
    a rounded number, a rounded axis, a mark taken off, or a rounded tool that only touches a body,
    nowhere exact; 27 bodies of a profile whose pieces hold each other, by the marks of their recipes;
  - `AllowedList.lean`: each function of `allowed` that takes a solid or a body keeps its mark; parts
    that keep the trust and parts that lose it; no frame or axis read from a boundary is trusted;
  - `Weaker.lean`: one `#cad` for each other entry of the weakening list, each giving the
    approximate
    label and a warning that names the function (an entry taken off the list changes the expected
    output, so the test fails), a rounding function reached through a definition, the solids that
    leancad reports exact although they are not (the valley rounded from a boundary that the term
    builds, a size from `floatRat`, a size from `sinCos`, a size computed in floating point by the
    file's own code, a function of the list used in two places with a warning at each), a size whose
    definition a `@[csimp]` lemma that rests on `sorry` replaces by `floatRat` and one it replaces
    by another exact number, each not evaluated with the lemma named, the text of a
    warning with one reason more than it gives in full, and `uncoveredReaders` empty; then the angles
    of `degrees`: 47.25°, a quarter of 189°, exact by leancad's mark in the term (volume
    `1 - tan 42.75° / 2`, about 0.537805) and approximate through a definition, and 20°, rounded by
    leancad's mark, approximate with the mark in its warning; then two proved lemmas, local to
    sections, that put a definition with `implemented_by` in the place of leancad's mark (22°
    approximate inside, approximate with leancad's mark after) and of `degrees` (47.25°
    approximate, and the term of the section's last line exact with leancad's own values after it,
    not the memo's result from inside it); then four `@[csimp]` lemmas that rest on `sorry`,
    each local to a section: one that makes every angle's mark exact (19° stays approximate), and
    three that put the cosine and sine of another angle in the place of `degrees`, compute them in
    floating point, and put `Rat.inv` in the place of the file's `half` (each term not evaluated,
    with the lemma named), 47.25° exact again after the sections, and each term of a section with
    leancad's own values after it; an angle given by a definition with `implemented_by`, a size
    given by a definition with `implemented_by`, and one compiled while a proved lemma put such a
    definition in place, each approximate, and an angle, a cosine and sine and a size computed by
    definitions compiled while a lemma that rests on `sorry` was in force, each not evaluated; one
    `#cad` elaborated twice in one process, with a lemma that rests on `sorry` (not evaluated) and
    after an edit that deleted it, and one after a definition lost its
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
    constant of leancad whose compiled code is other code; then a function
    of the list that the term reaches through two definitions (`tiltA`, `tiltB`), with a warning
    at each; `partial` definitions (one alone, the helper of a `where` clause, a `mutual` block,
    one behind an instance, one that a macro declares), approximate with the reason, a definition
    by well-founded recursion, exact, an `opaque` constant, approximate with the reason, and one
    whose type fixes its value, exact; a false lemma on `volumeBetween` (block 1 exact); a lemma
    that rests on `sorry` on `Surd.add` (not evaluated in a definition and in the term); lemmas
    that rest on `sorry` on `Rat.div`, `Rat.mul`, `Rat.add`, `Rat.ofScientific` and
    `Rat.ofInt`, local to a section and then global, with `#eval` of each size beside `#cad` (the
    values as written, exact); private names; and twins that the file declares: one beside a
    definition (approximate, with the twin named), one for the name of the next `_cad_i` (block 1
    exact) and one for the next `_cadAngle_i` that calls every angle exact (23° approximate with
    leancad's mark);
  - `ErasedProofs.lean`: terms that rest on `sorry` or an axiom of the file through a proof
    that compiled code relies on, in the term (a case of a `match` that cannot happen), in a
    definition and a definition of it, an axiom and a theorem proved by `sorry` used as proofs,
    an index of a list, a `Fin` value, a `Decidable` instance, a termination proof,
    `native_decide`, a proof that Lean puts in a lemma of a definition ("a proof in pastEnd"), the
    body of a `partial` definition ("the body of search"), also one that a macro declares ("the body
    of helper"), a twin that the file declares ("the body of twinPicked"), the function that
    `implemented_by` names and a `@[csimp]` lemma whose replacement reads an array where the term
    does not ("the lemma wrapIdx_eq_farIdx"): each an error at the part that brings the proof in,
    naming the constant and its axioms,
    and no value; the last three, and a body that reads far past the end of an array, under
    `cad.scanBudget` 1: an error at the whole term that the scan stopped, and no value (without
    the refusal, plain `lean` ends by a segmentation fault there); the same terms with real proofs,
    exact, not proved;
  - `KernelRecheck.lean`: theorems admitted while `debug.skipKernelTC` is set and a theorem that a
    metaprogram adds without the kernel's check: a false `@[csimp]` lemma from one (local, acting on
    a definition compiled under it), the same lemma from a theorem two theorems above the false one,
    a false lemma on leancad's `block` that the term names, a bound that reads past the end of an
    array, in a definition and written in the term: each an error at the whole term that names the
    declaration that the kernel does not accept, and no value (without the check: "volume 2: exact,
    not proved" for the lemma, the other values wrong, a read past the end that ends plain `lean`
    by a segmentation fault); the same recipes with true proofs, admitted the same way, exact, not
    proved; an opaque constant of Lake (`Lake.DSL.dummyDir`), a module of the toolchain outside the
    list of Lean's own library, approximate with its reason; unsafe code that `implemented_by` names,
    a definition defined through itself and a type that is not positive, each proving a false bound,
    and the same in a body that the file declares under the compiler's name for another constant's
    code: an error that names the unsafe code, and no value (without the rule, plain `lean` ends by
    a segmentation fault); the body of a `partial` definition, checked as a safe definition,
    approximate with its values; theorems that a metaprogram adds without the kernel's check, two
    defined through each other, one through itself and one that names what is not declared: each an
    error in its words; a reach over `cad.kernelBudget` (2, and 0 for the term's own definition
    alone, "1 declaration"), an error with the count, and the same term within the budget, exact,
    not proved; last, a declaration that the kernel refused while `#guard_msgs (drop error)` hid its
    error, used as the proof of a read past the end: an error that names the axiom that Lean put in
    its place and the two declarations of its name;
  - `CompilerNames.lean`: a block before any declaration under a name of the compiler's own code,
    exact; a definition, a declaration under the name of its closed term and a `#cad` of the same
    term, elaborated and dropped again (the environment set back), which leaves nothing in the
    memo, so the same term after it has its own volume, 4 (without the rule, 8 from the memo);
    then `tallBlock._closed_3` beside `tallBlock`, `third._redArg`,
    `List.foldl._at_.thirds.spec_0` and a private `zeroSize._closed_0` declared before `zeroSize`,
    each followed by a `#cad` that is not evaluated, with an error that names it, also for a term
    made of leancad's constructors alone (without the rule: "volume 8" for the block of volume 3,
    "volume 7" for a third and for 1);
  - `ConstructorIndex.lean`: the constructor index that Lean generates, exact, not proved, with
    `decide` beside: an enumeration with a derived equality, order and `BEq` (`=`, `compare`, `==`,
    `.ctorIdx`, an `if` in the term), a type with indices, one with a universe parameter, a `mutual`
    block, a type that a macro declares, a nested type, a private type, and a pair that the file
    writes with Lean's content; then the forgeries, each approximate with its reason (and the value
    its compiled code gives, which is not the value of Lean's logic) or, where it makes compiled
    code run unsafe code that Lean did not make, not evaluated: a pair of the file whose code adds
    to the tag, an index with a value shifted by five, one written with `OfNat` literals, a
    definition named `T.ctorIdx` with other code beside Lean's code under Lean's name,
    `implemented_by` put on a generated index afterwards and one set to other code and back, a
    structure, a one-field structure with a pair by hand, a type with indices, a `mutual` block and
    a type that a macro declares with other code, twins of the index and of its code, `extern` on
    the index, `implemented_by` on the code and on a constructor, and the tag read by code of the
    file; a `@[csimp]` lemma on an index that rests on `sorry`, not evaluated; one `#cad` in one
    process after a definition compiled while the index ran other code, and again after an edit that
    leaves the index as Lean made it (the second exact, not the memo's first); and two states in one
    process that end with the index's `implemented_by` set to Lean's code, the first after other
    code was in force while the size was compiled, the second after Lean's code (the second about 3,
    not the memo's 51);
  - `Exported.lean`: declarations exported under a symbol, each approximate with its reason and
    with the value that the code computes, with `decide` beside for the value in Lean's logic: a
    definition exported under the symbol of a function of Lean's own library (8 where Lean's logic
    gives 6), also named in the term itself; one exported under a symbol that no code of the process
    holds; the compiled code of a constructor index that the file writes with Lean's content,
    exported under such a symbol and never inlined (5 where the logic gives 4); the compiled code of
    a generated index with the attribute put on afterwards; a definition under whose symbol another
    declaration of the file is exported; and two states in one process, the definition exported and
    then not, the second approximate because the name was exported when an earlier `#cad` reached it
    (without the rule: "volume 8, exact, not proved" where the logic gives 4);
  - `HeldCode.lean`: definitions of the file named under Lake, under the exporter of declarations
    and under another part of Lean's toolchain, each approximate with the symbol named; a definition
    of a module set to the package `sketch` (exact) and to `pilean` (approximate), then the same
    name with no package, approximate because the earlier `#cad` saw it under the package's
    symbol; a private name and a name with macro scopes of a module under `Lake`, approximate;
  - `held/`: `LakeName.lean` (`def Lake.zpad`: 2 in Lean's logic by `decide`, 3 from Lake's code
    without the rule), `ExporterName.lean` (`LeanExport.M.run`: 6 by `decide`, 5 without the
    rule) and a project named `ideil` whose module defines `String.displayWidth` (3 by `decide`, 2
    without the rule), each in the embedded engine, the shared-runtime worker, the built-in worker
    and the private `lean`: approximate, with the reason; two copies of leancad's modules compiled
    in the package `leancad`, one whose `LeanKernel.Draw.four` writes five bytes and one whose
    `LeanKernel.Draw.adler` runs `crc` (`implemented_by`, the declarations as the app's), in stock
    `lean` with and without the app's leancad library loaded: approximate, with the module named
    (stock `lean` gives the weaker label in any case, so it is the warning that names the module
    that shows the rule acting); a project in the package `cadview_` whose module gives a
    definition, by a metaprogram, the name of CadView's private `le32` without its first `_`, so the
    symbol of that function (3 by `decide`, 2 in the shared-runtime worker and in the private `lean`
    with the app's libraries loaded without the rule), in both engines, the built-in worker and the
    private `lean` with and without those libraries: approximate, with the symbol named; and the
    census (`Census.lean`, the engine suite's lane `census`, which every gate runs as its step
    `engine-census` with all the programs below required), which reads every symbol of compiled Lean
    code (`l_`,
    `lp_<package>_`, their boxed and initialization forms) in the engine's programs, the worker's
    program and library, the plugins of `CadView` and leancad, the toolchain's libraries, and the
    editor's, the terminal's and the shipped programs, and fails on a symbol of a package that
    begins with the prefix of no package of `appPackages`, on a symbol without a package that does
    not read back as a name, and on a name that a file can declare under one of them (a constant
    that `import CadView` does not hold, the compiler's own parts cut off) that `heldUnder?`
    leaves exact; it first reads planted symbols (`_foo` of `cadview`, the private `le32` of
    CadView, a package `ideil-tools`, Lake's `zpad`: passed; packages `ideil_extra`,
    `cadviewx` and `mathlib`, a symbol that does not read back, a free name: reported);
  - `imported/`: modules of a project built by stock `lean`, with files that import them, in the
    verified private `lean`: a bound admitted without the kernel's check, which the kernel checks
    again, so the term that reads past the end on its strength is not evaluated while a true bound
    of the same module keeps "exact, not proved"; a declaration under a name of the compiler's own
    code, which stops every `#cad`; a false bound admitted without the kernel's check under a name
    of the compiled code of Lean's library (`Std.DTreeMap.Raw.maxEntry?._boxed`, in a module that
    does not import the library's module), which the kernel checks again, so the error names the
    kernel's refusal
    beside the compiler's name (trusted as the library's, the bound would give "volume 44: exact,
    not proved" for a block of length 300, once the refusal of compiler names were narrowed); a
    declaration that the kernel refused while its error was hidden, whose axiom the term rests on;
    an enumeration with a derived equality and one whose index the module runs as
    other code while it compiles a size and sets back to Lean's code: both sizes and the equality
    written in the term approximate; a definition exported under the symbol of a function of Lean's
    own library, approximate in a size of the module, and a constant exported under the symbol of a
    definition of the importing file, which makes that definition approximate;
  - `sketched/SketchedSlot.lean`: the slot of the sketcher's samples, solved and extruded, in the
    verified private `lean` with the sketcher's modules, which Lake must call up to date first:
    volume 600 + 50·π, exact, not proved. Stock `lean` with the same modules reports approximate
    values with the warning about the origin of the command;
  - `ClosedForms.lean`: a program that reads closed forms back by the rules of a formula alone and
    compares what they stand for with the value. It writes a family of values with every kind of
    coefficient (a rational number, one root, sums, nested roots two and three deep), each with every
    sign, before `π`, its powers, arc cosines, logarithms and integrals, alone and as the first, the
    last and a middle term, and compares with leancad's enclosures. It does the same for the volume
    and the area of round parts whose numbers are all rational, and reads leancad's text of each
    coefficient. Then it reads each closed form in the messages of the same run and compares it with
    the decimal beside it. No term may be a 0 that says nothing. Texts that are wrong for their value
    (`27 - 0 + (1/2)·√(2 + √2)·π`) must be told from it;
  - `Walls.lean`: a ring cut through its tube and through its hole, with the counts of the boundary and no
    volume; shells and hollowed blocks with a wall that fills them, in the term, in a step and in a
    definition with an argument, with the warning, and with a thinner wall, or in a branch, with none;
  - `VolumeBounds.lean`: a block cut by a cone, less a post with a round notch, with its values at
    the default depth and at depth 4, and the part of that post under the cone, whose volume and the
    first add up to that of the block cut by the cone; the outside of a ball, refused; the ball whose
    box, given by hand, misses most of it, with the error for a volume outside its bounds and the
    advice to check that box; the outside of a ball given a box by hand, with the error for a negative
    volume, the bounds made from that box and the same advice; the plate; the unit ball with no box,
    `prim … none`, with its warning; a moved ball and the roof (`prim … none` in a definition), with
    their labels; `#eval`s of `compareWithBounds` on the unit block's report with its volume raised
    by 10⁻³⁰ (outside), as it is (within), 10⁻³⁰ below its lower bound (outside), equal to that
    bound (within), with a negative area (a contradiction), and plus a zero that no sign decides
    (not decided, with its warning), and the warning of a comparison that did not decide at the
    largest depth, which advises no greater depth; the errors and a value's text written from a
    value whose stored texts are not its own, which shows that a message reads the texts computed in
    the task; then boxes given by hand, each approximate with the warning at the part: the unit
    block given the box [100, 101]³, the cylinder with one end given its flat box and cut with a
    block, the unit block mapped to a far box, a box in a definition, an abbreviation, a `let`, a
    function of the file, `prim` passed on and an instance; the unit block `prim … none`, exact;
    terms that take a solid apart with a `match` on `prim`, exact, with every shape of pattern (each
    field a variable, a constructor in a field, `none` in a field, the whole solid named, two
    solids, a name for the equation); a union of `prim … none` and a `prim` given a box, with the
    warning at the second part only and the warning of a recipe with no box of its whole; a block
    beside a ball with no box, with that warning; a box given by hand whose lower corner lies above
    its upper one, with the same warning; the largest depth, 16, with the values, and 17,
    refused with an error; and surfaces given by hand: one of each kind that loses the label,
    approximate with its reason at the part, one given in a definition, through a function of
    leancad and beside a box given by hand, the two errors of a contradiction with the advice to
    check the surface, and, with the label exact, a cone, a cylinder, a sphere, a torus and a
    quadric given by hand, the elliptic cylinder of leancad's own constructor and a term
    that takes a surface apart; the refusals of a skew ellipsoid, of other surfaces whose numbers
    are not those of their kind and of turned conics that reach their axis; surfaces taken out of a
    solid that leancad made and put into a part of their own, exact; and bounds longer than a
    report holds: a slanted cylinder, a slanted frustum and a cylinder turned by 45°, exact, with
    `#eval`s that a volume 2⁻¹⁰⁰ outside leancad's own bounds lies outside the ones that the outcome
    names, and a block turned by 22.5°, whose warnings do not say that `degrees` rounds that angle;
  - `ProofsAndTypes.lean`: the unit block with four proofs of `True` (one plain, one with a box
    given by hand, one with floating point and one with a function of the list in the types of its
    proof), a box given by hand only in the type of a bound variable, a proof that splits a match
    on `prim` written as a theorem and in place, a box given by hand in the predicate of a subtype
    (in the term and in a definition), and floating point only in a proof inside a definition, each
    exact, not proved; a box given by hand that builds the part beside one in a type, approximate
    with the warning at the part only; a floating-point number that the code computes,
    approximate; an angle of `degrees` that leancad rounds named only in a type, beside an angle
    that it marks exact in the solid (exact, not proved) and beside one that it rounds (the
    warning of that angle only); and a refused block given a proposition about another refused
    block, whose error names the first;
  - `Memo.lean`: a result shown again at once from the memo with no time to wait, a solid not
    computed in time, and one `#cad` elaborated in one process after a definition and an opaque
    constant were given new texts (the new value each time, approximate for the opaque constant);
  - `reimport/`: two documents of one project in one embedded engine, with the project's module
    rebuilt between them (the first document puts the rebuilt module in place): the second document's
    sponge, with no time to wait, is still being computed (the first's memo is not its own), and
    two sizes of the rebuilt module, compiled while a lemma that rests on `sorry` was in force, are
    not evaluated, with the lemma named;
  - `BorrowedRoots.lean` with `borrowed/`: in plain `lean`, modules of a project named
    `LeanKernel.Borrowed` and `Lean.Borrowed`, each with a size compiled under a lemma that rests
    on `sorry`, neither evaluated, with the lemma named;
  - `initialized/`: a project whose module has a definition with `@[init]` and a constant made by
    `initialize`, each set to two at import, and a definition that uses the first; a file that
    imports it, in the embedded engine, the shared-runtime worker and private `lean`: all three
    sizes approximate, each with the constant named;
  - `Weaker.lean`, after leancad's list: `Lean.opaqueId`, approximate, a size under the type of
    the world of `IO` and one through `Std.Internal.idOpaque`, both exact, with a check that every
    `partial` definition and every other opaque constant of Lean's library but those two kinds is
    counted; a `partial` definition that a macro makes, whose name carries macro scopes and whose
    body uses `acosDeg`, approximate; an equality derived for an enumeration of the file, exact,
    not proved; a `for` loop over a range written `a...<b`, approximate though Lean's logic
    gives its value; and an element of an array at an index that `implemented_by` runs as four
    while Lean's logic gives three, with the bound proved by `decide`, approximate with the
    constant named and evaluated (the element that compiled code reads, five);
  - each fixture in the embedded engine (interpreted) and the shared-runtime worker (the plugins
    loaded, which its record says) against the same expected messages, and in the matching
    verified private `lean` against the worker's messages. A separate stock compiler control
    checks the weaker label and the reason;
  - the samples in `samples/`: the plate with holes and its linked theorem, the README's
    sponge, a refused part, two rings whose crossing leancad traces, a ring cut by a plane, whose
    traced edges leancad does not measure (with the surface of leancad's reason), and leancad's
    refusals of degenerate shapes, each at the refused shape: a block of no thickness, a ring whose
    disc does not reach its axis, an outline of three points on a line; and the refusals of open
    solids and invalid outlines beside the quarter of a cone that a flat triangle turns to, with a
    recipe that has a mark and the terms that take the mark off or write one (`Solid.bare`,
    `Solid.peeled`, a `match` on the note, an `Angle` with a mark of its own), approximate all the
    same. They are files a user writes, outside the folder
    `cadview/`: the proofs check reads that folder's name as the module root `CadView` in any letter
    case, and a source file there that the library does not build is one that a search path over the
    checkout could find.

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
  fails), the constructor index trusted without each part of its recognition in turn (its
  `implemented_by` naming Lean's code, set once, in the file, its value, the value of its code,
  more than one constructor) or with the recognition or the compiled code left out of the memo's
  key (`ConstructorIndex.lean` or the imported module fails), `export` not counted, a declaration
  exported under another constant's symbol not counted, the names that a scan saw exported not
  kept, or the attribute left out of the memo's key (`Exported.lean` fails), `Lake` taken off the
  toolchain's parts (`HeldCode.lean`, `held/LakeName.lean` and the census fail), `ideil`,
  `pilean`, `cadview` and `leancad` taken off the app's packages (`HeldCode.lean`, the project
  named `ideil` and the census fail), a package's symbol read as ending where the package's name
  ends (`HeldCode.lean`, the project in the package `cadview_` and the census's planted symbols
  fail), the module of a private name or the macro scopes not read
  (`HeldCode.lean` fails), the names seen under code that a process holds not kept for the process (`HeldCode.lean`
  fails), every copy of leancad taken as the app's, or the digest made without the code that
  runs in a constant's place (`held/OtherKernel*.lean` fail), the certain signs
  not taken into account when leancad marks a boundary exact (`Labels.lean` fails), an incomplete
  scan taken as complete,
  every warning put at the whole term (`Labels.lean` fails), the memo keyed by the term alone or
  without the values of opaque constants (`Memo.lean` fails), the memos and the imported lemmas
  kept for the whole process (`reimport/` fails), leancad and Lean's library taken by their first
  components (`BorrowedRoots.lean` fails), the scan that marks a constant seen with the first
  kind of code that meets it and keeps the first part of the term that reaches a finding
  (`Weaker.lean`'s order cases fail), an initialization not counted (`initialized/` fails), the
  constants of Lean's library not checked for opaque constants under them, and the message of a
  panic counted as part of its value (`Weaker.lean` fails), the comparison with the bounds taken
  out, done in `Float`, without the lower bound, with the depth left out of the memo's key, or
  without the rule for a negative volume or for a negative area, the check of a box given by hand
  taken out, looking into types or into the definitions that Lean makes for a `match`, its warning
  put at every part that names `prim`, the advice left out of the error for a negative volume, the
  texts of a message computed from the value, no largest depth, and the advice of a greater depth
  given at the largest (`VolumeBounds.lean` fails), the proofs and types of the term and of the
  values read again by the scan, the values of the definitions of the file read whole, the parts
  of the term inside a proof or a type given warnings, the angles of `degrees` in a type asked
  about, and the refused part searched in a type (`ProofsAndTypes.lean` fails), the rule for
  `partial` definitions taken out, the twin of a definition looked for by appending `_unsafe_rec`
  to its name instead of by the compiler's own function (the definitions that a macro declares fail
  in `Weaker.lean` and `ErasedProofs.lean`), the rule for `opaque` constants of the file taken
  out or its exception for a type that fixes the value dropped, the rule for twins taken out or
  every twin taken as Lean's own, the names of `#cad`'s own definitions chosen without regard to
  twins, and a finding given only to the first constant of the term that reaches it (`Weaker.lean`
  fails), and the search for proofs that rest on `sorry` or an axiom taken out, or the lemmas of
  the `@[csimp]` replacements left out of it (`ErasedProofs.lean` and `Weaker.lean` fail).
- `tests/pty/test_crash.py`: `test_cad_guard_uses_external` (with `#cad` after `set_option … in`)
  and `test_cad_guard_default_warns`, the engine guard for a file with `#cad` (a guard that ignores
  `#cad` fails both), and `test_cad_glued_guard_uses_external`, with `#cad` glued to the `in`
  before it; `tests/pty/test_scratchpad.py`: `test_cad_refused_embedded` and
  `test_cad_glued_refused_embedded`, the embedded engine's Scratchpad refusing `#cad`, also glued
  to the word before it (a test of whole words fails both glued tests).

## Alternatives not taken

- **The comparison in floating point.** Simpler, but it agrees where an error is smaller than the
  rounding of a `Float`; the comparison is exact (section "The volume against its bounds").
- **A time budget for the bounds instead of a depth.** The messages would depend on the machine and
  its load; the depth gives the same messages everywhere.
- **A line that says that the volume lies within its bounds.** Left out: it is no check of the value
  (the bounds go by the recipe's boxes), and a line that reads like a check passed is what the
  labels rule forbids.
- **Comparing the boundary's own box with the recipe's.** It cannot tell a box given by hand that
  misses its part from a wrong boundary of leancad, which can reach outside a right box.
- **`LeanKernel.Solid.prim` on the weakening list.** Every constructor of leancad reaches `prim`,
  so every term would be approximate; a box given by hand is decided from the terms that give it.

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
