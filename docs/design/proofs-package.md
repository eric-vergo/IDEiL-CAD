# The proofs package: theorems about IDEiL's own code

IDEiL carries theorems about its own definitions: properties of the functions the app calls, stated and proved
in Lean about those definitions as IDEiL's source defines them. They live in a separate Lake package,
`proofs/`, which requires IDEiL by path and which IDEiL never imports, so the app is built without them. A gate
builds them, has the second checker judge an export of every constant they declare, checks every declaration's axioms against Lean's three standard
axioms, scans the sources for what the package's rule bans, and generates the manual's chapter "Proved
Properties" from the same modules, so the chapter and the gate cannot disagree about which theorems exist.

The parts:

- `proofs/lakefile.lean`: the package (`require ideil from ".."`), the library `IdeilProofs` (every module under
  `proofs/IdeilProofs/`, found by a glob), the checker executable `ideil-proofs-check` and the planted-fault
  library `ProofsPlanted` (`tests/fixtures/proofs/`).
- `proofs/IdeilProofs/`: the theorems, one module per IDEiL module they are about, at the same path
  (`proofs/IdeilProofs/Core/Undo.lean` is about `Ideil.Core.Undo`; `Gui/` for the GUI shell's `IdeilGui`
  modules), and `proofs/IdeilProofs/Support.lean`, the lemmas several modules share.
- `proofs/ProofsCheck.lean`: the axiom, docstring and source check, and the generator of the chapter and of
  its index; `proofs/ProofsCheck/Digest.lean` (SHA-256 and the digest of a declaration) and
  `proofs/ProofsCheck/Pins.lean` (the closed lists of C bindings, `unsafe` declarations, pinned digests and
  the source files pinned whole) and `proofs/ProofsCheck/Parse.lean` (the scan's reading of a source with the
  toolchain's parser, and its closed lists of node kinds, attributes and names), the library
  `ProofsCheckParts`. The checker imports only Lean's own modules.
- `scripts/proofs-check.sh`: the gate, the `proofs` stage of `scripts/qa.sh`; `scripts/sealed-build.sh`: the
  sealed build it runs in, which also makes the binaries the release bundles ("The sealed build");
  `scripts/dependency-pins.txt`: the digests of the dependencies' lakefiles and manifests, which the sealed
  build checks before Lake runs.
- `manual/Manual/ProvedProperties.lean` (generated): the chapter; `manual/proved.tsv` (generated): the index
  from which `scripts/api-coverage.sh` adds a line to each API page naming the theorems about its module.
- `docs/STYLE.md`, "Pure code" and "Proofs (`proofs/`)": the rules for writing code that can be proved about and
  for writing the theorems.

## The problem

A theorem about an IDEiL function is worth something to a reader only if:

1. it is about the function the app runs, not a copy, a simplified model of it, or a function the app does not
   call;
2. the kernel has checked its proof, and the proof rests on nothing beyond Lean's three standard axioms:
   no `sorry`, no axiom of the package, no `native_decide` (which trusts compiled code), no option that skips
   the kernel or hides a `sorry`;
3. it says, in a docstring a reader can follow, what it proves and where the property stops;
4. the list a reader sees is exactly the list the gate checked.

## The design

### What the theorems are about

The package imports IDEiL's modules unchanged and states properties of their definitions. The groups cover the
text buffer and its undo history, line diffs and text helpers, indentation, the GUI's packed key and mouse
words, the terminal's character filter and colour queries, layout (rectangles, cells, split views, scrolling,
the wheel), the theme recipe, rules and slots, trust and web policy, and the project layer's security-relevant
functions (the file-tree walk, the site server's path handling, recovery, IDEiL's own source links, blueprint
anchors, git argument guards, ignore rules, theme files, workspaces), the colour contrast solver, the
bidirectional and invisible characters, the recovery copy reader, the Library page's actions and the page-script
string escaper. The chapter's opening states the count
and the groups; the generated chapter is the list.

Which definitions a theorem may be about is constrained in four ways:

- **What the product calls.** A theorem states a property of the definition the app's code path calls. Where
  the app called one function and the tests another, the product is changed so that both call the same pure
  function (for example, `Recovery.dir` makes its choice through `Recovery.dirFrom`, which the unit tests check,
  and `root_some` in `proofs/IdeilProofs/Project/Recovery.lean` states the property of `root` itself).
  A pure function that a command such as `#cad` shares with the app is in a module that imports no part of the
  command (`cadview/CadView/Cad/BodyFilter.lean`, `cadview/CadView/Cad/Print/File.lean`): the command and the
  theorems import that module, so the command's build-time code is not among the theorems' imports, which the
  verdict judges.
- **The allowed rewrites.** `allowedRewrites` lists the six `csimp` lemmas of leancad's module
  `LeanKernel.Quick`: `intLe`, `ratLe` and `ratEq` (compiled code runs `decide` with Lean's own instance:
  `intLeBig`, `ratLeBig`, `ratEqBig`), `nabs` (`Int.natAbs`), `rmul` (`Rat.mul`) and `radd` (`Rat.add`). Lean's
  kernel computes these functions in few steps, which is what `#cad` needs to have it confirm a solid with a
  chamfer; compiled code would copy a large integer in them, and runs Lean's own operation instead. They are
  harmless because each is a theorem that the two functions are equal, so compiled code gives the value that
  the function has for the kernel, and because none changes a function that other code declares. The program
  checks all of this (`rewriteFault?`): the lemma is on the list for exactly these two functions; it is a
  theorem of the form `@f = @g` whose axioms are among the three allowed ones; the lemma and the function
  replaced are declared in `LeanKernel.Quick`; and the digests of the lemma and of both functions are the
  pinned ones. The second checker judges `LeanKernel.Quick` with the theorems. An entry that no program has is a fault
  (`staleRewrites`), so the list holds these lemmas and no other. A theorem of `IdeilProofs` whose statement
  reaches one of the six functions is refused as before (`replacedBy?`). IDEiL's own modules declare no
  `csimp` lemma.
- **No compiled replacement.** No theorem's statement may reach, through the definitions of any module the
  toolchain does not ship (IDEiL's and those of the packages it requires), a constant that compiled code
  replaces (`replacedBy?` in `proofs/ProofsCheck.lean`): an `implemented_by` on a constant of any kind, an
  `opaque` included (the kernel knows one value of it, and an `unsafe` implementation need not give one value
  at all); an `extern` on a constant with a body; a `csimp` rewrite; or the `_unsafe_rec` of a `partial`
  definition, which is an `opaque` to the kernel. The theorem would be about a value the app never computes,
  and the checker refuses it. An `extern` on an `opaque` is a C binding: the kernel knows nothing of its value,
  so a statement over it holds for any function the C code computes (the trust in C code, below).
  Beyond what the theorems reach, the modules outside the toolchain, in the imports of the theorems and of
  every program root (`programRoots`: the terminal editor, the engine and the GUI, each in its product and its
  test build), may replace compiled code only in the forms below (`compiledFaults`, the planted cases
  `ProofsPlanted.CompiledRewrite`, `ForeignAttr`, `CtorIdxForged`, `TableEntries`, `UnsafeRec`, `ExternForms`,
  `OpaqueImpl`):
  - a `csimp` rewrite (read from the extension's entries of each module, global and scoped), and anything of the
    form of a `csimp` lemma (`@f = @g`, both constants: a local attribute leaves no entry, so the form is what
    can be read), only on the closed list `allowedRewrites` (`rewriteFault?`), described below; and no
    `@[export]` (a symbol of its own choosing could stand for a function of the toolchain at link time);
  - an `implemented_by` only as the compiler's constructor index (below) or on `allowedReplacements`, each with
    its reason, its target of the declaration's own type, and both declarations pinned by their digests
    (`Digest.declDigest`: SHA-256 over the kind, safety, level parameters, type and value, every node of the
    expression tagged; `Pins.digests`), so that a change of either body (the attack that rewrote
    `samePtrImpl`) needs a deliberate edit of the pins: `Ideil.Core.sameOrEq` (`decide (a = b)` to the
    kernel; run, a pointer comparison first and then `decide (a = b)`, the same value for a type whose values
    hold no types, the condition its docstring sets; no test compares its two forms, the suites run it through
    its callers, and nothing proves the runtime's pointer comparison), `Ideil.Core.samePtr` (`false` to the
    kernel; run, a pointer comparison; its callers are caches that give back what a new calculation gives,
    whatever it says, and `LeanTests/MathCost.lean` and `LeanTests/PaneMath.lean` test that they hit), and
    five `unsafe` blocks, which Lean elaborates to an `opaque` implemented by an unsafe definition:
    `Lean.enableInitializersExecution` before the engine imports a project (`Ideil.Engine.Embedded`, twice, and `autoBlueprintHandler` in
    `EngineMain.lean`) and the blueprint extraction (`AutoBlueprintCore.extract`, from
    `autoBlueprintHandler`), and `Embedded.moduleImports` releasing a compacted module after copying its
    import names. The list includes `Ideil.Engine.CadAnswer.evalEntry`, an `opaque` to the kernel that runs as
    `evalEntryUnsafe`: `Lean.Environment.evalConst` of an entry point of the CAD view library, or of the sketcher's, in the CAD
    worker, after `entryRefusal` found it declared in the module its name starts with, one of
    `CadAnswer.entryModules` (`CadView.Cad.View`, `CadView.Cad.Source`, `SketchView.View`), with exactly
    the type the caller states. The separate compiler plugins evaluate the candidate
    solid, result or loft and its eligible angle marks (`CadView.Cad.evalWith`, `CadView.Cad.evalLoft`,
    `CadView.Cad.evalBuilt`, `CadView.Cad.evalRecipe` and `CadView.Cad.evalMark`), and note which source
    text made a solid (`CadView.Cad.Source.noteOne`, an `opaque` to the kernel that puts an entry on a list
    and gives the solid with a note). The engine installs the callback with
    `Ideil.Engine.Embedded.CadHost.install` before loading project plugins.
    No theorem may reach any of them (`replacedBy?`). `samePtr` keeps its deliberately different compiled
    value: nothing a theorem reaches may use it, and its pointer comparison is pinned;
  - every `unsafe` declaration other than the compiler's constructor index and a pinned replacement's
    compiled code on the closed list `Pins.unsafeDecls` with its digest: `AutoBlueprintCore.extract` and
    `scriptMain` (`unsafeFault?`). Safe code reaches unsafe code only through an unsafe declaration, an
    `implemented_by` or a `_unsafe_rec`, so the unsafe code of the walked modules is exactly the pinned
    bodies;
  - an `extern` only on an `opaque` whose type takes no type and no universe (so the C code cannot give a value
    of a type of the caller's choosing), with no inline C code, on the closed list `Pins.externs` (its
    declaration, its C symbol, its digest), and bound to a symbol that an object built from `c/` defines (the
    `D` lines of `scripts/c-symbols.txt`, which the reach gate holds to the built objects) and that is not
    the toolchain runtime's (named `lean_`, `l_`, `lp_` or `initialize_`, or exported by `libleanshared`,
    whose symbols the script lists with `nm`) (`externFault?`). So no binding can name `lean_st_ref_put`,
    `memcpy` or another function of the runtime or the system, and all C code that Lean code outside the
    toolchain calls is under `c/`. The reach check reports the number of bindings in `Pins.externs`;
  - a constant `p._unsafe_rec`, which the compiler compiles in place of `p` whenever it exists, only in the
    elaborator's form (`Lean.Elab.addAndCompilePartialRec`): a definition of safety `partial`, never `unsafe`,
    of the module and type of `p`, whose value names no unsafe constant (the kernel's rule for a `partial`
    declaration, read again on the declaration, since a metaprogram can add one past the kernel) and names a
    `_unsafe_rec` of its module (the elaborator makes one only for a recursive clique), beside a `partial`
    definition (an `opaque`) or a recursive definition of that module (`isRecursiveDef`: its value names a
    recursor, `brecOn`, `binductionOn` or `WellFounded.fix`, directly or through its `_unary` form). A planted
    `pick._unsafe_rec` that compares pointers beside a `pick` that names `Nat.rec` on a literal is refused
    by its safety;
  - every `initialize` (a regular initializer, which runs when a program starts and also in every `lean`
    process that builds a module importing its module) only as `initialize r : IO.Ref T ← IO.mkRef e`
    (`isMkRefInit`), except for the separate compiler plugins. Each regular initializer there
    must match its module, name and body digest in `Pins.cadInitializers`. A
    `builtin_initialize` runs only when a program starts (`initFault?`);
  - no declaration that names a constant through which code writes an environment, its extensions or the
    compiler's tables (`envWriters`: `addDecl`, `modifyEnv`, the extensions' `modifyState` and `addEntry`, the
    LCNF and IR tables, `elabCommand`, and others), unless it is on `Pins.envWriterUsers`
    or matches a module, name and body digest on `Pins.cadWriters` in a compiler plugin;
  - no entry of the tables by which the compiler compiles a call from something other than the callee's value
    that is not the elaborator's (`tableFaults`, the planted case `ProofsPlanted.TableEntries`): the
    auxiliary-recursor tag (a `casesOn` becomes a case split) and the `noConfusion` table only on machinery of
    an inductive type of the same module, and the projection table (a call becomes a field read) only on a
    declaration of the same module whose value is exactly that field read;
  - no attribute entry (`implemented_by`, `extern`, `export`, `init`, `builtin_init`, the tables above) that a
    module holds for a declaration of another module. Lean refuses `attribute [implemented_by f] g` when `g` is imported, but a
    metaprogram can write the entry, and the module's own compiled code then follows it; the attributes are
    read from each module's own entries, where its compiled code read them.

  The compiled code a theorem's subject runs is then the toolchain's compilation of the definitions the
  theorem reaches, with the toolchain's own replacements. One `implemented_by` is not such a replacement: the
  constructor index `T.ctorIdx` Lean generates for every inductive type with more than one constructor, which
  Lean 4.36 compiles as `T.ctorIdx._impl`, an unsafe definition reading the tag of the value's object
  (`getObjTagNat`). That is the compiler's own representation of constructors, trusted as its compilation of
  `T.casesOn` is, and every derived `DecidableEq` or `BEq` of an enumeration reaches it. The check recognises
  it from the declarations alone (`compilerCtorIdx`): `T`, `T.ctorIdx` and `T.ctorIdx._impl` in one module,
  the implementation unsafe and of the index's type, and its value exactly `fun xs x => getObjTagNat (T xs) x`
  (the planted case `ProofsPlanted.CtorIdx`). Refusing it was set aside: it would refuse every theorem about a
  value of an enumeration.
- **Code in C** is stated as a Lean model of the C expression over the same bits (the packed mouse and key
  words of `c/ideil_native_queue.c`, `c/ideil_native_pointer.c` and `c/ideil_gui_words.c`, in
  `proofs/IdeilProofs/Gui/Mouse.lean` and `proofs/IdeilProofs/Gui/Keys.lean`), and the theorem proves that the
  product's Lean decoder gives every field back. That the C computes what the model states is read off the
  source, not proved; the docstrings say so.
- **Code in `IO`** is stated in one of two ways. Short `IO` definitions without loops are stated directly, for
  whatever their system calls return: the action is run from a world (`IdeilProofs.Support.runIO`, with lemmas
  for bind, `pure`, `tryCatch` and map) and the statement says what must have happened for a given result
  (`Tree.walkEntry_descend` in `proofs/IdeilProofs/Project/Tree.lean`, `Recovery.root_some`). Code whose effects
  are passed in as a record of functions is stated over a model of them: `respond_reads_inside` in
  `proofs/IdeilProofs/Project/Serve.lean` runs the site server's `respond` over `traceFS`, a file system whose
  link resolution, kinds and contents are arbitrary functions and whose reads are logged, and proves that every
  logged read is inside one of the roots the site serves. The system calls are trusted, not modelled.

A private product definition is reached through an equation proved by `rfl` that states what the public
definition computes (`moveUp_eq` and `moveDown_eq` in `proofs/IdeilProofs/Core/Buffer.lean` unfold
`Buffer.moveUp` and `Buffer.moveDown` past the private `setLineKeepGoal`), not by making it public. Where a
public definition cuts a line with `Text.splitAtCol`, its equation (`insertInline_def`, `insertNewline_def`,
`backspace_def`, `delete_def`, `deleteRange_def`) is proved from `IdeilProofs.Core.Text.splitAtCol_eq`.
IDEiL's own modules hold no `theorem` declaration; a proof a product definition needs is written inside that
definition.

**Non-vacuity.** Most main statements have beside them a proved `example` (`decide`, `simp`, `rfl`) or, where
the kernel cannot reduce the definition, a `#guard` that evaluates it, showing that the hypotheses can be met
and that the statement does not hold only because a definition is constant. The statements about `IO`
definitions in `Project/Tree.lean` and `Project/OwnSource.lean`, and `UI/Library.lean`, have none.

### What a theorem is "about"

A theorem is *about* the IDEiL modules of the definitions its statement mentions. Types, constructors and
structure projections count only when the statement mentions no definition; otherwise every theorem about the
undo history would be listed on the buffer's page because its statement mentions `Buffer × Pos`. That set gives
the chapter's *About* links and the rows of `manual/proved.tsv`.

### The gate

`bash scripts/proofs-check.sh` runs the check in a sealed build (`scripts/sealed-build.sh build`, next
section): a new private directory per run, holding the tracked sources of the walked libraries as
they are on disk, the dependencies at their pinned revisions from their git objects, and nothing
built; every program in it runs with a clean environment and the toolchain that `lean-toolchain`
pins, named by absolute path (nothing is downloaded; elan's proxies are never called; the toolchain
`scripts/env.sh` finds for the suites must be installed, or the gate stops at once, and must be the
sealed build's). The
checkout's own `.lake`, where the tests, the drawing code, the manual and the generator build, is
never what the check reads.

For a change that is not yet built, `bash scripts/sealed-build.sh scan [--commit REV]` runs the first part
alone (the dependencies' configuration, the checker, the source scan), prints every fault of the scan and
removes its directory. It builds nothing of IDEiL and says nothing about compiled code. It is the check to
run on a branch before it is handed over, and the gate's first step (`source-scan`), which ends the gate at
once when it finds a fault: the gate's `proofs` step does the same first, but only after every build. That
step shows every fault of its scan and of its verdict.

The steps run in this order (the process layout): inside the sealed directory, the dependencies'
configuration checked, the checker built and copied out of the build folders, the source files Lake
builds each walked module from, the source scan, the build of the theorems, the program roots and
the product's executables, the check of their link inputs, the verdict, the seal manifest, the
directory made read-only; then, outside it, the comparison of the generated files, the self-test in
a copy of the sealed directory, and the second check. Each step that runs the checker first compares
the copy's SHA-256 with the one recorded when it was built. Both scripts are one function called at
their end, so bash has read all of each before any step runs.

1. **Dependencies, checker, scan, build.** Before any `lake` run, the lakefile and manifest of every
   package in the sealed directory's `.lake/packages` are compared with `scripts/dependency-pins.txt`
   (the exported copy). The checker (`lake -R build --wfail ideil-proofs-check`, the lakefiles
   elaborated) imports only Lean's own modules, so its build compiles and runs nothing of IDEiL's; it
   is built before anything of IDEiL is, copied to the sealed directory's `bin/` (mode `500`) and its
   SHA-256 recorded. The toolchain runtime's symbols are listed (`nm -gjU` of `libleanshared.dylib`).
   Lake then names the walked modules (`lake query +R:transImports` of every program root and every
   theorem module) and each one's source file (`lake query +M:lean`, the file the owning library's
   source directory gives), and every other `.lean` file under a walked top-level name in the source
   root Lake builds that name from. Then the **source scan before the build** (`--scan --lake-files
   --source-roots`, below) reads exactly those files. Only then are the library (warnings as errors),
   the roots of every program (`+IdeilGui.ProductMain +IdeilGui.Main +ProductMain +Main
   +EngineProductMain +EngineTestMain +CadEntry +MeasureMain +CadView +CadStartup`) and the product's executables (`ideil-gui-product`,
   `ideil-product`, `ideil-engine`, `ideil-engine-lib`, `ideil-engine-rt`) built there, LeAnTeX, PILean
   and the C objects of `c/` compiled from source: the build is where code of the walked modules first
   runs. The plants are not built there.
2. **Second check** (run last, after step 5: the engine is IDEiL's own program, so it runs only after the
   verdict and the comparison are done; it is the sealed build's `ideil-engine`, run with a scratch HOME):
   every constant the package declares (the names come from `ideil-proofs-check --names`) is exported
   from the sealed `.olean` files with the toolchain's `leanexport` (`LEAN_SYSROOT` set) and the export is
   judged by `ideil-engine --check-export EXPORT NAMES`, which applies the rule of
   `Ideil.Kernel.Verify.judge`: con-leche must accept every named constant. The IDEiL modules the package
   imports are taken as checked (they were compiled by the same toolchain).
3. **Self-test** (not with `--update`; `scripts/sealed-build.sh selftest`): in a copy of the sealed
   directory (`plants.XXXXXX` beside it, an APFS clone made after the sealed one is read-only, so the
   plants' metaprograms never run in or write the sealed build) the tracked `tests/fixtures/proofs` is
   added and `ProofsPlanted` built; the toolchain's compiler panics (and goes on, as a panic does not stop
   `lean`) when it writes `ProofsPlanted.UnsafeRec` and `ProofsPlanted.UnsafeRecForms`, whose metaprograms
   add a `_unsafe_rec` past the elaborator so the compiler's tables lack its entries (`getImpureDeclIndices`);
   a panic while any other plant is written fails the step. The second check must accept
   `ProofsPlanted.Clean` and reject `ProofsPlanted.SkipKernel` (a declaration Lean's kernel never checked),
   and `ideil-proofs-check --selftest` must refuse each planted fault of
   `tests/fixtures/proofs/ProofsPlanted/` with the expected reason (a `sorry`, a `sorry` hidden by
   `warn.sorry`, an axiom, `native_decide` in a theorem and in an `example`, `bv_decide`, a missing docstring,
   a missing module title, a theorem reaching a definition with a compiled replacement (`Replaced`) and one
   reaching an `opaque` with one (`OpaqueImpl`, which also plants two replacements that are not on the list),
   and compiled code replaced outside the toolchain: a `csimp` theorem, a `csimp` definition with a local
   attribute, a `csimp` attribute on a lemma of the toolchain and an `export` (`CompiledRewrite`); `csimp`
   lemmas outside `LeanKernel.Quick`, about a function of Lean's library and resting on an axiom
   (`RewritePins`), each refused also when a list names it; the real `LeanKernel.Quick` with a list that lacks an entry,
   names another replacement, has another digest or has an entry too many (`rewriteSelftest`); a theorem about
   `LeanKernel.Quick.ratLe` (`RewriteReached`); attribute
   entries a metaprogram writes for another module's declarations and compiled code of another type
   (`ForeignAttr`); a constructor index given compiled code of its own (`CtorIdxForged`); a projection, a
   `noConfusion` and an auxiliary-recursor entry on declarations that are none of these (`TableEntries`); a
   `_unsafe_rec` beside a
   function that is not recursive (`UnsafeRec`); an `extern` whose type takes a type, one with inline C code
   and one on a definition with a body (`ExternForms`)) and must pass
   `Generated` (lemmas Lean generates under reserved names) and `PropInstance` (an instance of a `Prop` class)
   and refuse `EqName` (an undocumented theorem named like an internal form), listing exactly the expected
   theorems of all three. For the guarded state it uses a state of its own in the caches' form (`Cell`, with
   its operations as data, its interpreters and their theorems, and `CellRef`, a reference written in the three
   allowed forms, also inside an `if`, a loop and a hook's initializer): it must pass both, and refuse a set, a
   swap, writes with any function other than `run op` or `runGet op` (an operation called directly, `run`
   expanded into a lambda, a local function named `run`), a read that is not bound and a read whose state
   escapes, the reference passed to a function and named in a declaration's type (`RefForms`); a namesake
   private to another module beside a reference that is read whole into a second reference and set back
   (`RefSaved`, `RefNamesake`); a public reference of an unfolded type (`RefDeclared`); a constant with the
   reference's exact private name declared in another module by a metaprogram (`RefMoved`); a read through an
   `unsafe` `Bind` that keeps what it binds, and a cast back to a state (`RefLeak`); an initializer that hands
   the fresh reference out through a hook and a call (`RefInit`) or starts from another value
   (`RefInitStart`); the reference, an operation of the state, the private constructor and the starting value
   named outside their modules, through a metaprogram that names private constants, the starting value named
   in a `Prop`-valued instance and in a theorem's proof, and a state whose compiled code is a cast of `()`
   (`RefElsewhere`); declarations that can hold a state outside its module: a function that gives a
   reference, an array of references, an optional state, a structure field, a class instance and an alias
   (`Holders`); uses that a macro, an `unsafe` definition that is the compiled code of a harmless one, and a
   hook's initializer write (`RefMeta`); a state that holds its predecessor, written back by a `match`
   (`RecState`); operations whose fields hold a state, a function into one, a state behind an alias or inside
   a wrapper, and one that gives a state as its value (`OpFields`); and a public constructor, a starting value
   and an interpreter with compiled code of their own, an interpreter of an unfolded type, a theorem about one
   operation only and a missing theorem (`OwnerForms`); a state's module with declarations that are not on
   its closed list (a second reference and a rollback named like internal declarations, `_other` and
   `_rollback`), an `unsafe` declaration and a compiled replacement there, a listed type changed and a stale
   name, with a reference compiled as that second reference, a harmless function compiled as the rollback,
   a declaration whose initializer is the rollback and a C binding in the reference's module (`HomeExtras`,
   `HomeExtrasRef`); a second reference tagged as
   an auxiliary recursor by a metaprogram, a cell forged by a cast whose type arguments are variables and
   `unsafe` declarations in the reference's module (`TaggedHolder`); a generic cast used at the state and an
   `unsafe` instance used implicitly (`GenericCast`); writes in the allowed forms through a lift of the
   module's own (`WriteLift`); an `extern` whose type names the state (`ExternForms`). It also checks the C
   scan on two inline sources, the test-module rule on a planted import, and the rules of where a walked
   source comes from on planted layouts of source roots (`resolveSelftest`, below).
4. **Check** (`ideil-proofs-check --out DIR`, the verdict; the script takes the stage's exit status and the
   fault count from this process alone). The process imports the modules' `.olean` data only:
   `importModules` without `loadExts`, initializers not enabled for any of its imports (`main` refuses to
   start if they are), no `evalConst`, no plugin, so no initializer, elaborator, attribute handler or other
   code of the walked modules runs in it; the one import with initializers enabled is the printing step's,
   of the toolchain's `Init` alone, after every check passed ("The manual's proved pages and the verdict"). What the extensions would compute is read from each module's own entries: the
   instances (`instanceNames`), the docstrings, the declaration ranges. The axioms are walked through the
   definitions (`axiomsOf`), not read from the axiom lists each module records (which a metaprogram could
   write). Its output is the same as the extension-loading import's, byte for byte, on the product:
   - every declaration of the modules, auxiliary ones included, has its axioms collected as `#print axioms`
     does (`axiomsOf`, through the definitions) and compared with `allowedAxioms` (`propext`, `Classical.choice`,
     `Quot.sound`); `sorryAx` is refused even if it were put on the list (`axiomAllowed`);
   - every source file is scanned (`scanSource`, comments, docstrings, strings and character and name literals
     skipped, interpolation holes scanned) for what the rule bans (`refusal?`): `sorry`, `native_decide` and
     `decide +native`, `bv_decide`, `ofReduceBool` and `trustCompiler`, `warn.sorry`, any `debug.` option,
     `addDecl` and its relatives, `run_cmd`, `run_elab`, `run_meta` and `#eval`. The scan is what sees an
     `example`, which is elaborated and then dropped, so its axioms never reach the built environment. IDEiL's
     own modules are scanned for `theorem` declarations (`productRefusal?`);
   - no theorem reaches a constant with a compiled replacement (`replacedBy?`), through the definitions of any
     module the toolchain does not ship (`toolchainModules`: the modules whose `.olean` the search path finds
     under the toolchain's `lib/lean`);
   - in the modules the toolchain does not ship, in the theorems' imports or in the imports of any program root
     (`programRoots`), compiled code is replaced only in the forms above (`compiledFaults`); no program root
     imports a test module (`LeanTests`, `testModuleFaults`);
   - the state of the texture caches is guarded by construction (`guarded`, `guardFaults`). Every change of it
     is a value of one of two closed types of operations, `IdeilGui.CacheState.Op` (the operations that give no
     value) and `IdeilGui.CacheState.OpGet α` (those that give a value of type `α`), carried out by the
     interpreters `run : Op → State → State` and `runGet : OpGet α → State → α × State`, which are defined
     in the module that owns the state's private constructor. The checker imports each of the GUI's two roots
     (`guiRoots`: `IdeilGui.ProductMain`, which `IDEiL.app` ships, and `IdeilGui.Main`, the test build the
     goldens and the GUI suites run; no initializer run) with the theorems, applies the same rules to both
     with no exemption, and decides them exactly, on the elaborated declarations, with nothing reduced. The
     walked code is every module of the root's imports that the toolchain does not ship, other than the
     theorems' own: IDEiL's and those of the packages it requires (LeAnTeX, PILean), whatever their root. No
     rule trusts what a metaprogram of the walked code can set beside the declarations: no tag (an auxiliary
     recursor's, `noConfusion`'s, a matcher's), no name shape, no side table other than the attributes the
     compiler itself reads, which count as edges and are read from each module's own entries:
     1. *what a declaration names* (`namesOf`) is every constant in its type and its value (an `opaque`'s
        included; a projection `.proj` names its structure), the constructors of an inductive type, and every
        constant the compiler can run for it: the target of its `implemented_by`, its initializer
        (`initialize`, `builtin_initialize`, `@[init]`) and its `_unsafe_rec`. `extern` and `export` name C
        code, not a constant (rule 10 refuses them near the state); `@[inline]`, `@[macro_inline]` and
        `@[specialize]` compile the value, which is named already; a matcher and `casesOn` are compiled from
        the values and types named; `@[unbox]` changes no value. Rules 3, 4, 7, 10 and 11 use this set;
     2. the state's constructor is private. The reference is exactly the private name of
        `IdeilGui.Caches.state` in the module `IdeilGui.Caches` (`Lean.mkPrivateNameCore`), declared in that
        module, of type exactly `IO.Ref State`, and no other constant of the environment has
        `IdeilGui.Caches.state` as its user name: a namesake private to another module, which could sort
        first in a search by user name, is refused, and so is that exact private name declared elsewhere. Its
        initializer, found from the module's own `init` entry, is a declaration of that module whose value is
        exactly `IO.mkRef {}` as it elaborates (`IO.mkRef` of the `EmptyCollection` instance, lifted by the
        standard instances): a `do` block, a hook, a call that could keep the fresh reference, or another
        starting value is refused;
     3. every declaration of the walked code that names the reference (unsafe, partial and private ones, the
        target of an `implemented_by`, the initializer of another reference, what a macro, a metaprogram or a
        name past the privacy made) is in the reference's module, names it only in its value (not in its type,
        nor through an attribute), and uses it only in one of three forms: `ST.Ref.modify state (run op)`,
        `ST.Ref.modifyGet state (runGet op)`, or `bind (ST.Ref.get state) (fun s => b)` where `s` occurs in
        `b` only as the one argument of the projections `State.view`, `State.atlas` and `State.masks`, so a
        read gives out only what they project. In each form the world, the monad, the instances and the
        state's type are exactly those of `IO` as `do` elaborates them (`refArgs`: `IO.RealWorld`, `IO`, the
        lift of `ST IO.RealWorld` through `BaseIO` by the standard instances, `State`; `bindArgs`: `IO`,
        `Monad.toBind IO (instMonadEIO IO.Error)`, `State`), so an instance of the code's own (a `Bind` that
        keeps what it binds, a lift that runs a write twice) cannot come between. `op` is any term: the
        operation is data, and the theorem holds for every one;
     4. no declaration of the walked code outside the state's module, of any kind (theorems and `Prop`-valued
        instances included), names a declaration of that module that names the state, directly or through
        another one (the least set closed under rule 1: the constructor, the operations of `State`, an alias,
        a family, an instance, a second reference there), except the type, `run`, `runGet` and the three
        projections; the starting value only in the reference's initializer. The one exception is the proof
        Lean generates that the reference's type is inhabited (`state._proof_1`, of type exactly `Nonempty
        (ST.Ref IO.RealWorld State)`), which compiled code erases. A harmless function whose
        `implemented_by` is a declaration of the state's module is refused here too;
     5. the operations are plain data: `Op` is a `Type` and `OpGet` a `Type → Type`, without parameters, and
        the type of every field of every constructor, and the value type every `OpGet` constructor gives, is
        built from a short list of data types (`Nat`, `Bool`, `String`, `ByteArray`, the fixed-width numbers,
        `Float32`, applied by `Array`, `List`, `Option`, `Prod`) and inductive types of IDEiL's own code
        without parameters whose fields are again such data. The state itself, a function type, a variable,
        a sort, an alias, an opaque type or another library's type is refused, so no operation can carry a
        state or a function into one back into the caches; `run` and `runGet` have exactly the types above;
     6. the theorems `IdeilProofs.Gui.Caches.run_view` and `runGet_view` exist and their statements are exactly
        `∀ op s, (run op s).view = s.view ∨ s.view.gen < (run op s).view.gen` and the same of
        `(runGet op s).2`, compared with an expression the checker builds;
     7. compiled code replaces nothing (`replacedBy?`) that `run`, `runGet` or the starting value reach outside
        the toolchain through rule 1, nor `ST.Ref.get`, `modify` or `modifyGet`;
     8. outside the state's module, no declaration of the walked code has a type that names the state or a
        type that holds one, and no such type is defined there (`holdingTypes`: the least set with the state
        and every alias, structure, class or family outside its module whose type, value or constructors name
        a member), whatever its kind and whatever tag a metaprogram gave it, except the reference, its
        initializer and the proof that its type is inhabited. A second reference, a function that gives a
        reference or a state, an array or an option of them, a structure field, a class instance and a
        `Prop`-valued instance such as `Nonempty State` are each refused. (A declaration whose type names only
        holding types that are faults themselves, such as their recursors, is reported with them.);
     9. no declaration of the walked code applies `unsafeCast`, the compiler's `lcCast` or `lcUnreachable`, or
        `sorryAx` with a type argument that names the state or a type that holds one;
     10. nothing near the state has compiled code of its own (`replacedBy?`, an `extern` of any kind, an
         `export`): not the reference, its initializer, any declaration of `IdeilGui.CacheState` or of
         `IdeilGui.Caches`, nor any declaration that names (rule 1) the state, a type that holds one, the
         reference or the interpreters. The compiler's constructor index is not such code. The state's module
         holds no initializer;
     11. `IdeilGui.CacheState` and `IdeilGui.Caches` hold no `unsafe` declaration (the compiler's constructor
         index aside), and no `unsafe` declaration of the walked code names the state, a type that holds one,
         the reference, the interpreters or any declaration of `IdeilGui.CacheState`. Safe code reaches unsafe
         code only through an unsafe declaration (the kernel's rule; an `unsafe` block and a `partial`
         definition elaborate to one) or a compiled replacement (`compiledFaults`), so a generic cast
         (`unsafe def coerce {α β} (a : α) : β := unsafeCast a`) used at the state is refused where it is used,
         and so is an `unsafe` instance used implicitly. The product holds 8 `unsafe` declarations of its own
         outside the compiler's forms, none near the state;
     12. the declarations of `IdeilGui.CacheState` and of `IdeilGui.Caches` are exactly two closed lists in the
         check (`ProofsCheck.Closed`): every declaration other than theorems (the kernel checks that a
         theorem's type is a proposition, and compiled code erases it), constructors and recursors (the kernel
         makes those only with their inductive type, which is listed) is on the list, by its name without the
         private prefix, and every listed name is declared there. The state's list (174 names) holds each
         type's fingerprint (`typePrint`: its structural hash mixed with the 64-bit hash of its printed form),
         so a changed type is a fault as well; the reference's list (33 names) holds names only, because every
         declaration there is held by rules 3, 4, 8, 10 and 11, and the reference's initializer is found from
         its attribute and pinned by rule 2. Generated declarations (`casesOn`, `noConfusion`, `match_1`,
         `_proof_1`) are listed like the others, so a declaration named like one of them is no escape.
         `lake exe ideil-proofs-check --closed` prints both lists as they are, for a deliberate edit.
     13. no declaration of the walked code with compiled code of its own (an `extern`, an `export`, an
         `implemented_by` on either side, `unsafe` code other than the compiler's constructor index) names a
         type of the state's content (`contentTypes`: the least set of the walked code's types named by the
         fields of `State`, of their constructors and of their aliases, to any depth: `View`, `Atlas.Cache`,
         `Atlas.Glyph`, `MaskStore.Store`, `Mono` and the others). The readers hand out values of these
         types; an `extern` that takes a `View` could write the live state's object in place (the attack
         `viewGlyphsSet`, bound to `lean_st_ref_put`). Built-in containers that are also content
         (`ByteArray`, `String`, `Array`, `Std.TreeMap`) cannot be refused by name: no reader-derived value of
         them reaches a binding today (the binding calls in `IdeilGui.Caches` and `IdeilGui.Native` pass fresh
         values: the texture commands an operation gives, the requests built for the call, the bytes the
         shell read, the lowered frame), every binding takes its objects borrowed (`@&`), and the C functions
         of `c/` treat a borrowed object as read-only, which is part of the review of C code (the trusted
         base, below).

     The C sources under `c/` are scanned for the reference's compiled symbol (its user name mangled, which
     every form of the symbol contains: `lp_ideil___private_IdeilGui_Caches_0__IdeilGui_Caches_state`); no
     `extern` may carry inline C code or name a symbol that `c/` does not define, so all C code that Lean
     code outside the toolchain calls is under `c/`. The C functions the caches call are in
     their own module, `IdeilGui.CacheNative`, because rule 10 refuses an `extern` in the reference's module.
     Together these give the property by construction: the reference starts as the empty state and every
     change of it is one application of `run op` or `runGet op` to the state it holds, so each change keeps
     the view or makes a larger generation, whatever the operation. In a frame, `IdeilGui.Native.sendFrame`
     writes the caches once between its read of the view (`Caches.view`) and its hand-off (`rlFrameSet`):
     `Caches.touchDrawn u`, which is `run (.touchAll u)`, and `run_touchAll_view` proves that this write keeps
     the view. `run` returns no texture commands (its type is `Op → State → State`), and `touchDrawn` hands
     none to the native side, so no texture is freed between the read and the hand-off; that `sendFrame` calls
     nothing else in between is read off its source, not proved;
   - every theorem written in the source has a docstring and every module a module docstring opening with a
     `# Title`. Which declarations are such theorems is decided by kind and origin (`isPublicTheorem`: a theorem
     with declaration ranges of its own, which the elaborator records only for a declaration written in the
     source; not private, not an instance, not a projection of a `Prop` field), with Lean's exact internal forms
     (`eq_1`, `proof_2`) and reserved names (`f.induct`, `g.congr_simp`) as a second filter; their axioms are
     still checked.
5. **Compare** the generated `ProvedProperties.lean`, `proved.tsv` and `proved-subjects.tsv` (written by the
   verdict into the sealed directory) with the committed ones, right after the sealed build; a difference
   fails the gate. `--update` writes them instead (and skips the self-test and the second check).

### The sealed build

`scripts/sealed-build.sh build [--root DIR] [--commit REV] [--packages-from DIR]` is the one step whose
output both the check and the release read, so that the verified build and the shipped build are the
same bytes.

- **The directory.** `mktemp -d <root>/seal.XXXXXX` (mode 0700): a new directory each run, never one
  that exists already, outside every tree that other code builds in. The root defaults to
  `$(getconf DARWIN_USER_TEMP_DIR)ideil-sealed`, the account's own temporary folder (not the shared
  `/tmp`); it must be a folder owned by the account, not a symbolic link and not writable by its group
  or by others, and it may not lie inside the checkout. The directory holds `src/` (the workspace),
  `plants/` (the tracked plants, built only in a copy), `home/` and `tmp/` (the HOME and TMPDIR of every
  program run there), `bin/` (the checker's copy), `scan/`, `out/`, `logs/`, `SEAL` and the marker
  `.sealed-build` (its name, the process that made it and that process's start time).
- **The result and the removal.** The caller makes an empty result file in a private folder of its own
  (`rl_result_new` of `scripts/release-lib.sh`, outside the root and the checkout) and names it with
  `--result`; the sealed build writes it once, when the build has ended: the directory, `result PASS` or
  `FAIL`, the seal's digest, the commit, the export and the toolchain. No caller reads control data from
  the output, and every line of a log that the script shows is prefixed with `   | `, so a line that
  built code prints (a `#guard dbgTrace` is allowed code) cannot pass for one of the script's own. A
  directory is removed only by `rl_bounded_remove`: it must lie directly under the root the script made
  or was given, be named `seal.XXXXXX`, `plants.XXXXXX` or `recheck.XXXXXX`, hold the marker written for
  that name, and neither it nor the marker may be a symbolic link; `find -P` and `rm -rf` follow no link.
  A folder of the root that a killed run left (no `SEAL`, its maker gone) is removed at the start of the
  next run by the same rule. The other removals of a computed path in the scripts the release runs: the
  release's own work folder (`release-build.sh` `finish`: directly under the account's temporary
  folder, its `ideil-release.XXXXXX` name and marker, no link followed), a result file's private folder
  (`rl_result_drop`: only the `ideil-seal-result.XXXXXX/result` shape), the disk image's scratch
  (`dmg-build.sh` `cleanup`: the folder its own `mktemp -d` made under `/tmp`, after the detach), the
  self-test's scratch folders (each a `mktemp -d` of the same process) and the bundle's copies inside
  the output folder (`rm -rf "$app"`, a fixed name under the output folder).
- **What goes in.** `src/` gets the tracked files of the root's lakefile, manifest, toolchain and
  licence, the root modules, `Ideil/`, `IdeilGui/`, `c/`, `generator/lake-manifest.json` (which
  `Ideil/Project/Scaffold.lean` embeds), `proofs/`, `scripts/c-symbols.txt`,
  `scripts/dependency-pins.txt` and `scripts/toolchain-pins.txt`, written by `scripts/tree-export.py`.
  With `--commit`, each file comes from its blob (`git ls-tree -r -z` and `git cat-file --batch`): no
  attribute, filter (`clean`, `smudge`, `process`), end-of-line conversion, `export-ignore`,
  `export-subst` or `ident` applies, because nothing but the object's bytes is read, so the checkout's
  configuration and `info/attributes` change nothing. Without it, the files the index lists, read from
  the disk as they are, so a gate before a commit checks the edits it will commit; each file's blob id is
  computed from its bytes and compared with the index's and with `HEAD`'s, so an `assume-unchanged` or
  `skip-worktree` bit hides nothing, and the export is labelled `committed`, `staged-modified` or
  `worktree-modified`. In both modes an attribute that would make a checkout differ from the blobs
  (`export-ignore`, `export-subst`, `filter`, `eol`, `text`, `working-tree-encoding`, `ident`) on an
  exported path is a fault: the `.gitattributes` files are copied into a new, empty repository and
  `git check-attr` there decides (no global, system or `info/attributes` file). The published tree
  (`scripts/release-tree.sh`) is written the same way, so the release commit holds the blobs.
  An untracked `.lean` file (ignored ones included) at the checkout's top level, or under a walked
  top-level name at the top level or in `proofs/`, is then a fault: it is not copied, and it is a file
  a search path over the checkout could read (the bundle's own copy of the sources under `dist/` is no
  such place). So is a tracked `.lean` file under
  a walked top-level name (in any letter case) that the sealed build does not copy, such as a
  root-level `IdeilProofs/` beside `proofs/IdeilProofs/`. The seal records the mode and the label
  (`exported commit committed`, `exported worktree staged-modified`, ...).
  Each git package of the root's manifest goes to `src/.lake/packages/<p>` at its manifest revision from
  the git objects of the package folder in `--packages-from` (default the checkout): only the object
  files (packs and loose objects; never `objects/info`, so no alternates; a `.git` file or an alternates
  file refuses the package), checked by `git fsck --strict` (every object's hash) and the revision
  checked out, with `origin` set to the manifest's URL; nothing else of that folder is read, and no git
  command runs in it. So a working-copy edit, an untracked file and a build product of a package folder
  cannot enter, and Lake finds each package at its revision without fetching (it needs a git repository
  at the revision). Every package checkout here held its pinned revision's objects locally.
  Every exported path also passes the build-input rule ("The build inputs", below), and the seal's
  tree digest covers every exported file.
- **The build folders.** Before the first `lake` run (`build_folders_fresh`): no `.lake` in any
  letter case exists under `src/` or `plants/` but `src/.lake/packages`, which holds only the
  packages; each package checkout passes the build-input rule's refusals (`tree-export.py
  inputs-check`); then the script makes `src/.lake/build`, `src/proofs/.lake/build` and each
  package's `.lake/build` itself and requires each to be empty. So every compiled file the build
  reads was compiled in this directory, and no saved Lake configuration (`.lake/lakefile.olean`)
  exists before Lake elaborates the lakefiles.
- **The toolchain's roots.** Lean takes a module from the first entry of its search path that holds
  the module's root (a folder `Init` or a file `Init.olean`: `SearchPath.findWithExt`), and Lake
  puts the packages' build folders before the toolchain's `lib/lean` (`Workspace.augmentedLeanPath`);
  a stand-in `Init` in a package's build folder would therefore run its initializers in every `lean`
  process of the build, before the scan. The order cannot be changed from outside Lake, so the
  sealed build checks it instead (`searchpath_ok`), before the checker is built, after it is built,
  after the product is built, and in the self-test's copy and the second check: every entry of the
  `LEAN_PATH` that Lake gives (both workspaces, `lake env printenv LEAN_PATH`) is the toolchain's
  `lib/lean` or a folder under `src/`, and no entry but the toolchain's holds an entry named like a
  root the toolchain ships, in any letter case (the roots are read from the toolchain's `lib/lean`:
  `Init`, `Lake`, `LakeMain`, `Lean`, `LeanChecker`, `LeanExport`, `LeanIR`, `Leanc`, `Std`). The
  resolve step refuses a source at the top of any source root, walked or not, named like such a
  root (`root_named_sources`: `Init/`, `init.lean`, `Std.lean`); no pinned package provides one
  (LeAnTeX's and PILean's roots are `LeAnTeX` and `PILean`). The verdict process checks
  the same for the modules it reads (`toolchainRootFaults`).
- **The toolchain.** Before any of its programs runs, every file of the toolchain's folder is compared
  with `scripts/toolchain-pins.txt` (the exported copy): each listed file must have its SHA-256 and no
  other file may be there (18 224 files, about 3 s with eight `shasum` processes); a difference names
  the file. The seal records the pin file's digest. So a toolchain that repository code changed in an
  earlier, unrelated run is found before the sealed build uses it.
- **The clean environment.** The script itself starts again under `env -i` with the system's
  `/bin/bash` (the dynamic loader's variables do not reach a system program's start), keeping only
  `LEAN_NUM_THREADS`; the toolchain is `<home>/.elan/toolchains/<lean-toolchain>` with the account's home
  from the user database (`dscl`), never from `HOME`, `ELAN_HOME` or another variable of the caller.
  Every program it runs runs under `env -i` with `HOME` and `TMPDIR` inside the directory, `PATH=/usr/bin:/bin:/usr/sbin:/sbin` (so the C compiler is `/usr/bin/cc`, which xcrun
  resolves to the clang of the selected developer directory, the Command Line Tools' or Xcode's, with
  that directory's SDK headers; the GUI's link SDK is the lakefile's choice among the installed SDKs, the
  same for either selection: `mac-bundle.md`, "The SDK"), `LANG=C`, git without global or
  system configuration and with local transports only, `LAKE_NO_CACHE=true`, `LAKE_ARTIFACT_CACHE=false`
  and `LEAN_NUM_THREADS`; the toolchain is `$ELAN_HOME/toolchains/<lean-toolchain>` by absolute path
  (`proofs/lean-toolchain` must name the same: an account whose elan folder is elsewhere gets a refusal,
  not another toolchain), and the checker gets `LEAN_SYSROOT`, `LEAN_PATH` and
  `LEAN_SRC_PATH` from that Lake. `LEAN_PATH`, `LEAN_SRC_PATH`, `LAKE_HOME`, `LEAN_SYSROOT`,
  `ELAN_TOOLCHAIN`, `LEAN_CC`, `LAKE_ARTIFACT_CACHE`, `LAKE_CONFIG`, `DYLD_*` and the caller's `PATH` do
  not reach it. Nothing else runs there: no test library, no `IdeilArt`, no manual or generator build,
  no default target (only named targets are built; the root lakefile and the packages have no
  `extraDepTargets`), no suite.
- **The order** is the gate's step 1 above, then: the link inputs of each product executable and of
  the engine library (every path its `.rsp` names: the objects, archives, `-L` and `-F` folders, the
  sysroot) must be under `src/`, the toolchain or the one SDK that the GUI's link names, which must be a
  folder directly in an SDK folder of the system (the Command Line Tools', or Xcode's in the Applications
  folder: the two the lakefile searches; no variable and no `xcrun` adds one). The response file is parsed as Lake
  writes it (one argument a line, in double quotes, `\` and `"` escaped), so a quoted path with a blank
  is one path; a line of another form, a relative path, a path with a `.` or `..` component (it starts
  in an accepted folder and names another: `-L<sdk>/../../evil`), an option the check does not know and a `-Wl,`
  argument outside its short list (`-dead_strip`, `-e,<symbol>`, `-install_name,@rpath/<name>`,
  `-undefined,dynamic_lookup`, `-no_fixup_chains`, `-export_dynamic`) are faults; the verdict (`--out out/`) on the sealed `.olean` files; the **seal
  manifest** `SEAL`: the commit, the export's kind and the digest of the exported files, the toolchain
  and the SHA-256 of its `lean`, the C compiler's path and version, its SDK (`sdk`) and the SDK of the GUI's link
  (`link-sdk`), each with its resolved folder, the `Version` of its `SDKSettings.json` and that file's SHA-256, the checker's SHA-256, the
  scan's and the verdict's lines, `result PASS` or `result FAIL`, and the SHA-256 of every `.olean`,
  `.ilean`, `.ir`, `.c`, `.o`, archive and library under the three build folders and of each product
  executable and library, each product file's normalised SHA-256 (`normal`: below), the pin file's
  digest and the system tools' versions; then `chmod -R a-w`.
- **Time.** The whole sealed build takes 227 s on this machine (M2 Ultra, `LEAN_NUM_THREADS=8`): the
  checker, Lake's answers and the scan about 25 s, the build of the theorems, the roots and the product
  from nothing 169 s, the verdict 17 s; the self-test in its copy 54 s and the second check 25 s more.
  No dependency of the product is large (LeAnTeX's 306 and PILean's 12 compiled modules are in the
  169 s). A cache of sealed builds was not made: it would add the file system it lives in to the trust,
  and the time does not need it.
- **What the release takes from it.** `scripts/sealed-build.sh verify SEALED --commit SHA --digest D
  FILE…` passes only when `SEAL` has the digest `D` (the one the caller read from the result file and
  kept in memory), says PASS for that commit (and was exported from the commit's files, label
  `committed`, unless `--allow-modified`), and each `FILE` and every file its link response file names
  under `src/` has its sealed digest. The release's phases are below.

### The build inputs

A file of the commit that a build tool picks up by itself is a build input that the scan never
reads. A force-added `proofs/.lake/build/lib/lean/Init.olean` with the toolchain's other `Init`
files beside it, plus one module whose `meta initialize` writes a file, would land on the search
path before the toolchain's `lib/lean` and run in every `lean` process of the sealed build: the
file would be written while the checker is built, before the scan (the scan refuses the commit,
because Lake names no source for `Init`, but only after code of the commit has run with the
build's rights). The export refuses such inputs by construction (`tree-export.py export
--build-inputs`, `input_fault`):

- refused anywhere in the exported trees (the root's files, `Ideil/`, `IdeilGui/`, `c/`,
  `proofs/`, the plants): a path component that is, in any letter case, `.lake`, `build` or
  `lake-packages` (a build folder, or a `.lake` file), or that starts with `.` (a hidden
  configuration file such as `.clangd` or `.gitmodules`, a hidden folder); a name ending, in any
  letter case, in `.olean`, `.olean.server`, `.olean.private`, `.ilean`, `.ir`, `.ir.sig`, `.c.o`,
  `.o`, `.a`, `.dylib`, `.so`, `.hash`, `.trace`, `.rsp`, `.pch`, `.gch`, `.hmap`, `.tbd`, `.exp` or
  `.pyc` (a `lakefile.olean` included);
- accepted, and nothing else: a Lean source (`*.lean`; `lakefile.lean` only at the root and in
  `proofs/`), a source directly in `c/` (`c/<name>.c`, `.h`, `.m`), and the listed files
  `lake-manifest.json`, `proofs/lake-manifest.json`, `generator/lake-manifest.json`,
  `lean-toolchain`, `proofs/lean-toolchain`, `sketch/lakefile.toml`,
  `sketch/lake-manifest.json`, `sketch/lean-toolchain`, `cadview/lakefile.toml`,
  `cadview/lake-manifest.json`, `cadview/lean-toolchain`, `LICENSE`, `scripts/c-symbols.txt`,
  `scripts/dependency-pins.txt` and `scripts/toolchain-pins.txt`. The root requires the sketch
  and cadview packages by path, so Lake reads their configuration in every run; that
  configuration is TOML, which Lake reads as data and does not elaborate. The sketch package's
  manifest pins the same leancad as the root's, and so does the cadview package's. The sealed build
  also exports the sources of the cadview package's library (`cadview/CadView.lean`,
  `cadview/CadView/`) and of the sketch package (`sketch/`), Lean sources like the others: the app
  carries these libraries among those that come with it.

The honest export holds exactly these kinds: 581 Lean files (with the plants and the cadview
package's sources), 49 `.c`, 6 `.h` and 43 `.m` files in `c/`, the five manifests, the four toolchain files, the sketch and cadview packages'
`lakefile.toml` files, `LICENSE` and the three lists. So no other `lakefile.toml`, manifest or
toolchain override, no module map, header map, precompiled header,
header named like a system header outside `c/`, linker stub, response file or Makefile can enter.
Files at the top of the checkout other than the selected ones (a `lakefile.toml`, a `Makefile`, a
`.gitmodules`) are not exported at all. The pinned packages, taken from their git objects, pass
the refusals without the allow-list (`inputs-check`: they have READMEs, scripts and hidden git
files, and no build folder or compiled file at their pins). The rule's self-test (`tree-export.py
selftest`) plants each refused kind and each accepted one; the build folders, the toolchain's
roots on the search path and the root-named sources have their plants in `sealed-build.sh
rules-selftest`.

The trusted Python scripts run as `/usr/bin/python3 -I -S` (Python 3.9.6 on macOS 26.6): `-I`
leaves the script's folder, the current folder, the user's site folder and every `PYTHON*` variable
off the search path, and `-S` skips `site`, so `.pth` files, `sitecustomize` and `usercustomize` are
not read. A repository file beside a trusted script (a `plistlib.py` or a `json.py` in `scripts/`) is
therefore never imported; `release-data.py selftest` runs a copy of itself among stand-ins for
`json`, `plistlib`, `hashlib`, `os`, `sitecustomize` and a `.pth` file, with `PYTHONPATH` set, and
requires that none was imported, and the tool lint refuses a `python3` start in phases B and C
without both flags.

### The release in three phases

`scripts/release-build.sh` cuts a release from one commit, and with `--bundle` it is the assembly of
`scripts/bundle-app.sh` on the checkout's tracked files. Before any other trusted script runs, the
entry script itself (inline code, no copy of another script) compares every file of
`scripts/trusted-base.txt` in the invoking checkout with HEAD's blob (release mode: any difference
stops it) and prints the **trusted-base digest**: the SHA-256 over the list (as HEAD has it) and,
in its order, each listed file's path, size and bytes. It prints the digest again at the end,
records it in `SEAL` (`sealed-build.sh build --trusted-digest`) and in `BUILD-INPUTS.json`
(`trusted_base_sha256`), and checks after the commit that the release commit gives the same.
`release-build.sh --trusted-digest <commit>` prints it for any commit without building; the operator
compares the release's value with the reviewed commit's. Its order is enforced by the script; the
adversary is hostile repository content (product, tests, manual, tools, dependency working copies,
build-time code, file names and strings in the tree), including what the release itself starts, and
the building account, its home, its toolchain installation and the operating system are trusted, with
the condition that no other process of that account writes the sealed directory, the toolchain or the
release's output while a release runs. Every trusted script treats what comes from the repository or
from phase A as hostile bytes: no file name, file content, string read from a source, count, size or
path reaches a shell's word splitting, the program text of `sed`, `perl` or `awk`, an `xargs` without
`-0`, a path join without a containment check, or an option position ("Hostile bytes in the trusted
scripts", below).

- **Phase A, untrusted, before any sealed build exists.** Every step that builds or runs repository code
  the check does not scan: the release check (`scripts/release-check.sh`, `release_check.py`), the art
  tool (`ideil-art`: the icon set, `logo.png`, `file-icons.bin`, the disk image's two pictures), the
  manual (`scripts/docs-build.sh` and its fingerprint), the Reference (`scripts/books-build.sh`), the
  generator (`scripts/generator-build.sh`: `libideil_vbp.dylib` and its fonts), and for the test flavour
  the test programs. Each runs under `/usr/bin/sandbox-exec -f scripts/phase-a.sb` with a clean
  environment, a scratch HOME and TMPDIR, and the phase's random token in its environment. The profile:
  - denies every write except in phase A's own tree (a release works in an APFS copy of the release
    checkout, a bundle in its own copy of the checkout: below), the terminal devices and `/dev/null`;
    writes to the sealed
    root, the toolchain, phase C's folder and the trusted scripts are denied again after those rules
    (the later rule wins);
  - denies reads of the account's home (from the user database, not `HOME`), of `/private/tmp`, of
    `/Volumes` and of the account's folder under `/private/var/folders` (its temporary and cache
    folders, where the release's work folder and the sealed root are), except the Lean toolchains
    (`~/.elan`), phase A's own tree, the build trees and the folders the caller names. A release names
    none: phase A works in an APFS copy of the exported commit, the generator's package sources are
    copied into its tree first, and the books too, so a step reads only that tree, the toolchains and
    the system, and cannot read the operator's checkout (its ignored files included) or any other file
    of the account. A bundle of a checkout (`--bundle`) names none either: phase A works in its own
    copy (`pa_bundle_tree`: the checkout's tracked files as they are on disk, the files the bundle's
    sealed build exports too, a git index of them, and APFS clones of the checkout's `.lake`,
    `manual/.lake`, `manual/_out`, `proofs/.lake` and `generator/.lake`, so the steps build on what
    the checkout built; a site found built is not built again, and the manual's check of the
    figures' statements then imports modules of the packages `manual/lakefile.lean` requires by path
    from their build folders, so each of those folders is in the copy (`release-build.sh --selftest`
    reads the requires and checks the copy; a folder the checkout lacks is named). The check builds
    the modules it imports first (`docs-build.sh`, `figure_statements`), so an absent or older
    `proofs/.lake` is built in the copy, inside phase A's tree, before it is read. The other way,
    the proofs' sources in the manual's fingerprint, was not taken: every change of `proofs/` would
    then build the whole site again, and a build folder that is absent or was built from other
    sources would still pass unseen), with the generator's sources and the books copied in, so its steps neither write nor read
    the checkout (its ignored files included), and the checkout's own build folders are not updated by
    a bundle. A copy, not the checkout with writes for a here-document: bash 3.2 writes a
    here-document into the first of `/var/tmp`, `/tmp` and `/usr/tmp` it can write and else into its
    current folder, which under this profile is the current folder, and the steps change into their
    tree's top folder themselves; opening `/var/tmp` or the checkout's top folder to writes would let
    a step leave files outside its tree. In a git worktree the copy also has its own git index, where
    the checkout's points outside the readable folders. A path's metadata stays readable, its contents
    and listings do not;
  - denies every mach service except three kinds, each with its reason in the profile: user, group and
    membership lookups (`com.apple.system.opendirectoryd.libinfo` and `.membership`, without which
    `clang` refuses its temporary folder), the temporary folder's path (`com.apple.bsd.dirhelper`, which
    the tool shims ask for) and the system log. `notify(3)` (`com.apple.system.notification_center`) is
    denied: the honest steps pass without it, and with it a step could post a Darwin notification that
    processes outside see. So no step reaches the preferences daemon
    (`com.apple.cfprefsd.agent` and `.daemon`: with every service allowed, `defaults write` under the
    sandbox wrote the real `~/Library/Preferences` through it, whatever `HOME` and
    `CFFIXED_USER_HOME` said), launchd, LaunchServices, the quarantine resolver, the pasteboard, the
    keychain (`securityd`, `secd`), TCC, login items, the window server or the distributed notification
    centre;
  - denies the network, Apple events, signals and process information outside the sandbox, launchd
    jobs, sysctl and NVRAM writes, system sockets, IOKit, and the start of the system's setuid and
    setgid programs (the profile lists each by path; the self-test walks `/bin`, `/sbin`, `/usr/bin`,
    `/usr/sbin`, `/usr/libexec` and `/System/Library` and fails on one the profile does not list, such
    as `ARDAgent`) and of the programs that reach the services above (`defaults`, `pbpaste`,
    `security`, `launchctl`, `osascript`, `open`). The profile language has no rule for "any setuid
    program"; `(with no-sandbox)` is not one.

  On macOS 26.6 the honest steps (Lake, `lean`, `clang`, the linker, Python, git, Verso, the generator,
  `ideil-art`) run under it; each refusal shows "Operation not permitted" in the step's log, and the
  kernel logs the denial (`log show --predicate 'sender == "Sandbox"'`). `release-build.sh --selftest`
  asks the sandbox for each refused service and requires a refusal, and requires the refusal of a
  signal to the release, of a listing of the home, of the invoking checkout's `docs/`, of
  `/private/tmp`, of the account's temporary folder and of `/Volumes`, of a read of a private file
  beside phase A's tree, and of the start of each refused program.
  `iconutil` cannot run inside it (it needs the LaunchServices database), so the icon set is joined in
  phase C, where `iconutil` and `tiffutil` are system tools reading data. Processes of phase A may
  outlive it: the sandbox, not their exit, confines them. When the steps have ended, the release
  reports and refuses a process that it still sees (one that carries the token in its environment, by
  `ps -E`, which reads the environment of every program but Apple's own, or has its current folder or
  program under phase A's trees, by `lsof -d cwd,txt`); this exit check is a best-effort report, and a
  daemon that runs an Apple program, drops the token and leaves the trees is not seen. Then
  `scripts/release-data.py take` copies phase A's output into phase C's private folder (its
  `data` folder, which phase A cannot write): it walks the tree through folder descriptors (`openat` with
  `O_NOFOLLOW`, so a link swapped in during the walk is not followed) and accepts only regular files
  and folders (no link, FIFO, socket or device, no setuid, setgid or sticky bit, one hard link), names
  of ASCII letters, digits, `.`, `_`, `-`, `@` and `,` (the honest manual, the Reference, the icon set
  and the fonts use no other; a leading `-` is allowed because the manual's `-verso-data` has one, and
  no path from this tree reaches an option position), no `.` or `..`, at most 200 bytes a name, 1024 a
  path and 32 folders deep, at most 100 000 entries and 4 GiB; it hashes each file's bytes as it copies
  them (no extended attribute is copied), writes the phase-A manifest (JSON: each folder, each file's
  SHA-256, size, execute bit and a Mach-O file's normalised SHA-256) and keeps its digest, then walks
  phase A's tree again and fails when it changed during the copy. `take` bounds what it copies (4
  GiB); phase A's own disk use while it runs is not bounded: a step can fill the disk (a file that it
  unlinks while it holds it open is not even seen), which makes the release fail, a denial of service
  and no break. Phase A's tree, the private copy and the self-check's copy are removed at the end by
  `release-data.py remove`, through folder descriptors only (`O_NOFOLLOW | O_DIRECTORY`, each folder
  checked to be the entry looked at and on the tree's device, its user flags and mode changed by its
  own descriptor with `fchflags` and `fchmod`, entries unlinked relative to their folder), so a
  process of phase A that still runs and swaps a folder for a link cannot turn the clean-up into a
  change outside the work folder; a tree that cannot be removed is named and left, never retried
  with another tool. Phase A's output is data, copied
  into the bundle by name, except one library of code, the generator `libideil_vbp.dylib`, which only
  the engine's launcher loads, in a process of its own ("What the release bundles").
- **Phase B, the sealed build.** The toolchain against its pins, then the sealed build of the commit
  (above); its directory and digest come from the result file. Nothing else runs. The verdict
  process also writes the version the sealed build compiled (`out/version.txt`: the value of
  `Ideil.version`, read from the sealed `.olean` as a string literal, never run); the release
  requires it to equal the literal it read from `Ideil/Core/Version.lean` before phase A
  (`release-data.py sealed-version`) and uses it for `Info.plist`, the identity and the image's name,
  so a decoy `def version` line elsewhere in the file is refused.
- **Phase C, trusted scripts and system tools only.** No `lake` and no repository program runs but the
  sealed product's own self-check; every system tool is named by its absolute path and listed in
  `scripts/trusted-base.txt` (its `#tool` lines; the self-test fails on a script of phases B and C that
  names a tool otherwise, `release-data.py tools`). In order: the private copy checked against the
  manifest; the proofs stage on the sealed directory (`rl_proofs_stage` of `scripts/release-lib.sh`,
  the function the gate runs too: the generated files of `out/` against the committed ones, the
  self-test, con-leche's check), so a module the release never checked cannot be listed in its manual;
  `verify`; the bundle assembled from the sealed programs by an explicit list (each copy's SHA-256
  against `SEAL`) and from the private copy's data;
  the identity (`scripts/identity.sh`), checked for its form; `Info.plist` written by
  `release-data.py plist` from a fixed key set, with the checked version and identity (the committed
  `mac/Info.plist` must hold exactly that key set, so no launch setting such as `LSEnvironment`, no
  URL scheme and no other document type can come from the commit); the manual's Proved Properties
  chapter: phase A's chapter folder removed from the bundle's copy and every page written from the
  verdict (`proved-pages.py install`: "The manual's proved pages and the verdict", below); the identity
  and the manual's Source links put only into the pages the phase-A manifest lists outside the
  chapter, addressed by their manifest path, by exact byte replacement (`release-data.py
  identity-html`, `srclinks`); `scripts/product-check.sh static` (the test objects'
  symbols from `scripts/c-symbols.txt`); the output manifest (`scripts/build-manifest.py`, run as
  `/usr/bin/python3 -I -S`); the signature: the product's executables (`IDEiL`, `ideil-engine`,
  `ideil-engine-rt`, `ideil`) with the hardened runtime, the libraries plainly, each with exactly the
  entitlements `release-data.py` states (`SIGNING`, below). Then `ideil --verify-build` on a copy of
  the bundle in a scratch folder, in the same sandbox, so it cannot write the artifacts. Then the
  **final verification**, the last step that touches the artifacts: `verify` against the digest kept
  in memory; the private copy and phase A's own tree against the manifest (a process of phase A that
  still writes its tree fails the release here); `release-data.py final`: every Mach-O file of the
  bundle and the editor beside it against `SEAL`'s normalised digest of its sealed file (the generator
  against the phase-A manifest's; any other Mach-O file, such as a data file named like a program, is
  a fault), each one's signature flags and entitlements against `SIGNING`, the files copied unchanged
  from phase A against the manifest, no symbolic link in the bundle; the bundle against
  `BUILD-OUTPUTS.json`; every file of the chapter against the pages the verdict gives
  (`proved-pages.py same`: none missing, extra, different or a link, and no other entry with the
  chapter's name in another letter case); the disk image built (`scripts/dmg-build.sh --background` with the
  checked picture), attached read-only and checked the same way; only then the image's SHA-256 is
  printed. In release mode the chapter is also checked with the reader's own command, as the
  chapter's first page gives it (`proved-pages.py same … manual/proved-chapter.json --origin release
  --tree <tree>`, from the release checkout). `--final-check` repeats the final verification on a
  bundle or an image afterwards, from the release checkout while the sealed directory exists, with
  the phase-A manifest the release keeps in its logs folder; the release prints the command and,
  after its clean-up, runs it once itself on the image and on the bundle. It refuses a checkout whose
  HEAD is not the commit, or whose trusted files or `manual/proved-chapter.json` differ from the
  commit's (compared byte for byte, so no git setting or index mark hides a change), because the
  reader's check reads those files from the working tree. `--log FILE`, given first, copies the run's
  whole output into a new file while the exit status stays the run's own (the copy runs outside the
  clean environment, beside the run, not after it); the self-test runs a failing and a passing run
  through it and requires both statuses, and refuses a `--log` path that exists in any form (a
  file, a symbolic link, dangling or not, a FIFO, a folder): the file is made with `O_EXCL` and
  `O_NOFOLLOW`. The self-test runs `final_check` on a stand-in bundle whose chapter the verdict
  gives, with a release checkout whose `proved-pages.py` fails, and requires the final check to
  fail (a behavioural check of the reader's check block). The order of the final verification's
  steps and the final check run again after the clean-up are checked as text: that check detects
  the removal of a step, not its neutralisation.
- **The comparison across signing.** A program in the bundle is stamped (the identity slot) and signed;
  its sealed file is linker-signed. `scripts/build-manifest.py normal` hashes the bytes before the code
  signature, the load commands included, with the fields that describe the signature zeroed
  (`LC_CODE_SIGNATURE`'s offset and size, `__LINKEDIT`'s sizes) and the identity slot reset; the seal
  records that hash for each product file and the release compares it. It refuses a universal (fat),
  32-bit or big-endian Mach-O file, load commands that do not fill the header's `sizeofcmds` exactly,
  two signature commands, and a signature that does not end exactly at the end of the file (so no
  byte can follow the signature and no offset can point past the end). What the normalised hash leaves
  out, the signature itself, is compared with a fixed policy: the code directory's flags and the
  entitlements (`SIGNING` in `release-data.py`). A re-signature alone keeps the hash; a changed byte of
  code changes it; a program re-signed with an extra entitlement, without the hardened runtime or with
  bytes appended fails the final verification (`release-build.sh --selftest` checks each on a compiled
  program). The alternative, signing inside the sealed build, was rejected: the identity is stamped
  after the build, so the signature must come last.
- **The signature policy (`SIGNING`).** The GUI: the hardened runtime, no entitlement. The engine
  (`ideil-engine`), its shared-runtime launcher (`ideil-engine-rt`) and the terminal editor (`ideil`,
  which holds the engine): the hardened runtime and `com.apple.security.cs.disable-library-validation`,
  because they load the Lean toolchain's shared runtime, IDEiL's engine library, the generator library
  and Lake's plugins, none signed by a team of IDEiL's: with library validation on, an ad hoc signed
  process with the hardened runtime refuses every such library ("mapping process and mapped file
  (non-platform) have different Team IDs", measured on macOS 26.6 with the toolchain's
  `libleanshared.dylib`). The two libraries: an ad hoc signature without flags. An ad hoc signature
  adds the `adhoc` flag; no program may carry `get-task-allow`, take `DYLD_*` variables
  (`allow-dyld-environment-variables`) or map writable code (`allow-jit`,
  `allow-unsigned-executable-memory`). With the hardened runtime the dynamic loader ignores every
  `DYLD_*` variable of a program's environment, so an `LSEnvironment` entry could not inject a library
  even if `Info.plist` had one; the launcher also refuses to run when one is set. The web view's
  JavaScript compiler runs in WebKit's own processes, which Apple signs, so the GUI needs no JIT
  entitlement. The test flavour is signed as before (no hardened runtime): its suites load the Apple
  Event guard into a test instance through `DYLD_INSERT_LIBRARIES`.
- **The test flavour** (`--bundle --flavour test`) takes its programs from phase A's output, built in
  phase A's own copy of the checkout (the checkout's build folder is not written): it is not covered
  by the claim, writes no disk image, and is never written into `dist/`
  itself.
- **Reproducibility.** Two releases of the same commit from clean scratch roots on one machine (the same
  pinned toolchain, the same system C compiler and the same installed SDKs, which the seal and
  `BUILD-INPUTS.json` record) give the same commit and the same sealed product files. The system compiler
  and the SDKs are not pinned, so a machine with others can give other executables; the verdict and the
  chapter's pages do not depend on them. The disk image is not byte-reproducible (`scripts/dmg-build.sh`: its
  HFS+ dates).

### The manual's proved pages and the verdict

The Proved Properties chapter of the bundled manual is written by the release's trusted phase from
the verdict of its own sealed build; no byte of phase A is in it.

- **What the verdict emits.** The verdict process (`ideil-proofs-check --out`, in the sealed build)
  writes `out/proved-chapter.json` (JSON written by Lean, fully escaped): the chapter's title and
  introduction (the same text the Verso chapter has), per module its name, title, source path and
  the rest of its module docstring, and per theorem its full name, kind (`theorem`), source line,
  **its signature as Lean printed it in that process** (`PrettyPrinter.ppSignature`, field notation
  off, lines of 100 columns), its docstring (Markdown, as the source has it), the axioms its proof
  rests on, the IDEiL modules it is about and the definitions its statement mentions. The statements
  are printed in an environment of the theorems' modules as data, to which the checker adds only the
  pretty printer's tables that the toolchain's `Init` fills (delaborators, unexpanders, formatters,
  parenthesizers, parser tables and coercions): no code of a walked module runs while a statement
  is printed, and the walked modules' own notation (and a `match`) is printed as the application it
  is. The order is explicit (`verdictOut`): first every check (with the version and where the
  toolchain's modules were read from), then the decision, and only on PASS the printing: with any
  fault the process prints the faults and the summary and does nothing else (no file written, no
  initializer enabled, `printEnv` not called). The printing step sets the search path to the
  toolchain's own `lib/lean` (of the sysroot the sealed build names) and nothing else, requires every
  `Init` module that `scripts/toolchain-pins.txt` lists to be found there, imports `Init` once
  without initializers and requires its modules to be exactly the pinned `Init` modules (668 in Lean
  4.36.0, the closure of `import Init`), and only then enables initializers and imports `Init` with
  its extensions (`printEnvWith`, the last import of the process). Loading extensions needs
  initializers enabled: `importModules (loadExts := true)` runs the `[init]` declarations
  (`runInitAttrs`) and refuses to run when they are not enabled. For a module whose compiled code is
  in the process, as all of `Init` is (the checker is linked with it), that step calls the module's
  compiled initialization function (`runInitAttrForMod` in the toolchain's
  `Lean/Compiler/InitAttr.lean`), which already ran when the process started, and runs no `[init]`
  declaration through the interpreter. So the only initializers of the verdict process are those of
  the toolchain's `Init`, which every `lean` process of the build runs too and which the
  toolchain's pins fix: within the trusted base (item 1). The flag `isInitializerExecutionEnabled`
  cannot show this afterwards: `enableInitializersExecution` sets it, and every `importModules`
  clears it again at its end (`withImporting` in `Lean/ImportingFlag.lean` sets it to `false` in its
  `finally`), so it reads `false` after the import whatever the import did. The self-test therefore
  observes initializers directly: two planted modules (`ProofsPlanted.InitMark`,
  `ProofsPlanted.InitMarkEarly`) have an initializer that writes a marker file into the self-test's
  own folder, and the self-test runs the printing step with such a module in place of `Init`
  (`printEnvWith`). A verdict with faults runs no initializer and writes no file; a verdict whose
  only fault is a stand-in `Init` on the search path does the same (the verdict calls
  `toolchainRootFaults` itself); the printing step's own check of the set of modules stops it
  before any initializer runs; a walked module with an initializer that writes a file
  (`ProofsPlanted.InitForms`, as data) never runs it; and, last, a clean verdict runs the printing
  step, whose import does run the planted module's initializer, and writes its files. The printed
  statements keep `pp.universes` off: with it on, Lean 4.36 prints every constant with its levels
  and no notation (`Ne.{1} (HAnd.hAnd.{0, 0, 0} N …)`), which no reader can check. Lean's printer
  also leaves out a trailing argument equal to its default value (`Array.extract a (Array.size a -
  s)` for a call whose stop argument is the default `a.size`); no option of the printer shows such
  an argument except `pp.explicit`, which also shows every implicit argument and makes the
  statements unreadable. So the pages say instead that Lean can leave out implicit arguments,
  arguments that have their default value, and universe levels. The same file is committed as
  `manual/proved-chapter.json`, one of the generated files the proofs stage compares.
- **What the pages show.** `scripts/proved-pages.py` (`/usr/bin/python3 -I -S`) writes the chapter's
  first page (who wrote the pages and what they cover, the introduction, and per group its module
  name, its title and each theorem linked to its block) and one page per group (its module name and
  source path, its title and module docstring, and per theorem the label `theorem` and its name,
  the statement, the docstring, its axioms, what it is about, and its source path and line as
  text). What the verdict states and what the authors wrote are apart by construction: each
  statement stands in its own box (solid border) under the fixed caption "Statement, as Lean
  printed it", which only the script writes, with the fixed sentence "Lean can leave out implicit
  arguments, arguments that have their default value, and universe levels when it prints a
  statement." and the source line under it; every
  text of the authors (a theorem's docstring, a module's title and docstring) stands in a separate
  box (dashed border) under the fixed caption "Description by the authors. Not checked.", where a
  heading becomes bold run-in text (no heading element), a code block gets its own style and the
  fixed tag "authors' text", and any of the script's captions is shown after the visible prefix
  "[authors' text]". Headings, page titles and the links between groups name modules by their
  names, never by the authors' titles. A docstring with a `# Statement` heading and a code fence (the
  form that made a block in the statement's style on a release-written page) is a plant of the
  self-test, which requires exactly one statement caption per theorem, all the script's. Source paths and the modules a theorem is
  about are text, not links: the pages link only to each other and to the manual's root page, never
  into a page of phase A. A group's folder is the module's name with `-` between its parts, the name
  the Verso chapter gives the section (`file :=`), and every anchor is the one Verso gives the same
  block in the manual's own chapter (`anchors_of`): a group's tag `proved-<module>`, slugged, and a
  theorem's name, slugged, followed by `-next` as often as Verso's `externalTag` appends it while
  the slug is taken (the honest chapter has `go₂_ascii` and `go₁_ascii`, whose slugs are one), in
  the order of the chapter, which is the order of the Verso chapter. So a link of the rest of the
  manual into a group page reaches the block it names on the release's page; `proved-pages.py
  anchors` checks every anchor (one for each theorem and one for each group) against the manual
  Verso built, in `scripts/docs-build.sh`. Every value is HTML-escaped; control, format and private-use characters (bidi
  controls among them) are shown as `⟨U+XXXX⟩`; a docstring's Markdown is rendered by a small subset
  written in the script (paragraphs, headings, lists, code blocks, code spans, emphasis, strong text)
  and every other character is text, so no markup of a docstring reaches the page. Each page holds no
  script and no inline style, loads only the chapter's own style sheet `chapter.css`, which the script
  writes too (not phase A's style sheets or fonts), and declares `default-src 'none'; style-src 'self'; base-uri 'none'; form-action
  'none'`. The script refuses a chapter file of another form: a theorem twice, a kind other than
  `theorem`, an axiom other than the three, an empty statement, a wrong count, two groups whose
  folders differ only in letter case, two groups with one anchor (Verso refuses them too). The
  anchors of the theorems are all different by construction (`anchors_of`, above), so each link
  reaches the block it names.
- **How the bundle gets them.** Phase C removes from the bundle's copy of the manual every top-level
  entry named `Proved-Properties` in any ASCII letter case (whatever phase A put there: a folder with
  any files, a file, a read-only folder), through folder descriptors without following a link, and
  writes the pages into a new folder (`proved-pages.py install`). The renderer adds a footer after the
  chapter content with the build identity, origin and, for releases and the published site, source
  tree. The app's Info.plist supplies the expected identity for the reader's comparison. The
  ordinary identity and Source link rewrites skip this folder. The final verification re-renders the pages and compares
  every file of the chapter with them, in the bundle and inside the disk image (`proved-pages.py
  same`), and prints the result. The test bundle writes the pages from the committed
  `manual/proved-chapter.json` (no sealed build; the first page says that a test bundle is not a
  release and makes no claim); a bundle of a checkout (`--bundle`, product) from its sealed build's
  verdict (the first page says that a bundle is not a release).
- **How the app opens them.** Help ▸ Proved Properties (`Command.helpProved`) opens the chapter's
  first page directly (`RunHelp.provedPage`), with no other page of the manual on the way, on the
  manual's own server, as an ordinary page of the documentation, in every build. **The app makes no
  claim of its own about the chapter**: the web tab draws no mark and no words about it, and the
  toolbar has the same buttons on it as on every other page of the manual. The manual's server
  serves below the chapter's folder only `index.html`, `<folder>/index.html` and `chapter.css`, with the policy
  `default-src 'none'; style-src 'self'; base-uri 'none'; form-action 'none';
  frame-ancestors 'none'`, and refuses every other file there; the folder is compared by its real
  path, so another letter case or a link that reaches it gets the same answer. The hidden flow
  `proved` checks the command with `IDEIL_DOCS` (the chapter's first page, a group page, ◀ and ▶
  between a page of the manual and the chapter, a look-alike that writes the chapter's address into
  the tab, a hand-forged chapter page: no toolbar mark or words on any of them), and `bundle-proved`
  checks it in a bundle's own app without `IDEIL_DOCS`.
- **Why the app shows no mark.** The app's behaviour is product source. Product source is hostile
  repository content in this design (the adversary above), and the proofs check judges the theorems
  about it, not what the app draws: a hostile commit can change the code that would decide or draw a
  mark, and its release still ends DONE. So nothing the app shows can say that a chapter is the
  release's. What a release guarantees about the chapter rests only on what no app code affects: the
  pages phase C wrote from the verdict, and the final verification the release printed, which
  compares every page in the bundle and in the image with the verdict's. The release's first page
  says so in its fixed first sentence (`proved-pages.py`, `ORIGINS["release"]`): the app makes no
  claim of its own about these pages; the release's final verification compared them with the
  verdict's; the release was built from the source tree it names (`--tree`, the git tree id of the
  release commit), whose commit the release notes name, with the trusted-base digest (also
  `trusted_base_sha256` in the bundle's `Contents/Resources/BUILD-INPUTS.json`); a reader first
  runs `release-build.sh --trusted-digest <commit>` and compares it with that digest, then checks
  the pages with `proved-pages.py same <app's html-multi> manual/proved-chapter.json --origin release --tree
  <tree>` in a checkout of that commit, and checks that file with `proofs-check.sh` against a new
  sealed build; and, except for the build footer, the group pages are byte for byte the published chapter's for the same source
  tree, while the first page differs in its first paragraph. The release's final verification runs
  that reader's command itself, from the release checkout, on the bundle and on the image, and the
  self-test of `proved-pages.py` runs it on a fixture and compares the release's and the site's
  pages. The footer identifies the build commit. The tree identifies the published source because the release commit is made
  by the release and pushed by hand afterwards, so no page written during the build can know where
  it will be published; the tree id is fixed by the exported files alone. Rejected: a mark drawn by the app on the release's chapter pages, at an origin of the
  chapter's own, from pages whose digest the release stamped into the GUI program (the code that
  reads the stamp and draws the mark is product source, outside the trusted base: a hostile commit
  can draw the mark on anything, and no script of the release can tell); a mark on the URL of the
  manual's own origin (a page of the manual can rewrite its own address into the chapter's).
- **What it does not cover.** A page of phase A can still link the words "Proved Properties" to a
  page of its own elsewhere in the manual (`Proved-Properties2/`), put misleading text around a
  link to the chapter, or paint a look-alike check mark inside its own content. It cannot show the
  chapter in a frame (the server's policy forbids frames on every page, `frame-src 'none'`, and the
  chapter's adds `frame-ancestors 'none'`). The chapter's first page says that only the pages in
  the folder `Proved-Properties/` of the manual come from the verdict (it names the folder, not the
  menu command: what the command opens is product source, and the published site has no menu). In a
  bundle that a hostile commit built, the app's own code can show anything in place of the chapter;
  only the release's checks (its printed verification, and the reader's command from the release's
  source) say what the release's pages are. The
  manual's own chapter of figures is "Figures of Proved Statements"
  (`Figures-of-Proved-Statements/`), a name that cannot be taken for it. The authors' texts are
  shown as theirs, not checked: a docstring can still say something the statement does not.
- **The published site.** `scripts/docs-publish.sh` (outside any release) replaces the built
  manual's chapter with the pages the same script writes from the verdict of a sealed proofs run of
  the published commit (`scripts/proofs-check.sh --render`); the published chapter holds nothing of
  the manual's build, and the site carries no claim of a release (the first page says so).
- **The development build.** The Verso chapter (`manual/Manual/ProvedProperties.lean`, generated
  from the same verdict) stays in the sources, so `docs-build.sh`, `docs-coverage.sh`, the ratchet
  and the gate's manual stage build and check it as before; only the bundled and the published
  chapters are the written ones.

### Hostile bytes in the trusted scripts

Every place where a trusted script of phases B and C reads bytes from the repository or from phase A,
and how it reads them:

| Where | What | How it is read |
|---|---|---|
| phase A's output tree | names, types, modes, links, sizes, contents | `release-data.py take`: the walk and the copy above; every later step reads the private copy or the manifest, never a path a tool printed |
| the identity and the Source links | pages of the manual | only the manifest's files, at their manifest path under the bundle, by exact byte replacement in Python (no `perl`, no `xargs`) |
| `Ideil/Core/Version.lean` | the version | `release-data.py version`: exactly one `def version` line, `^[0-9]+(\.[0-9]+){1,3}(-[0-9A-Za-z.]+)?$`, at most 40 bytes, before any use (the commit's message, phase A's environment); after phase B, `sealed-version` requires the verdict's `version.txt` (the compiled `Ideil.version`) to equal it, and `Info.plist`, the identity and the image's name use that |
| `lean-toolchain` | the toolchain's name | `release-data.py toolchain`: `leanprover/lean4:v<x.y.z>[-rc<n>]` before it becomes a path or the identity's Lean version |
| `mac/Info.plist` | the bundle's description | parsed by `plistlib` and required to equal the fixed key set; the bundle's file is written from that set, never copied |
| the identity | the one line every program and page carries | `release-data.py identity`: the release's exact form, with the checked version |
| `docs-fingerprint` (phase A) | the manual's fingerprint | 64 hexadecimal digits before it reaches `BUILD-INPUTS.json` |
| the manual's `ideil-source-url` | the Source address | `https://github.com/<account>/<repository>/blob/main` exactly, else refused |
| the shipped source (`identity.sh`) | tracked and untracked names | `git ls-files -z` into Python: a name with a blank, a control character, a backslash or a `.`, `..` or `.git` part is refused; files opened with `O_NOFOLLOW` |
| `SEAL` | the sealed files' digests | a path listed twice for one kind is refused (`release-data.py final`) |
| the proofs modules (`rl_proof_modules`) | file names under `proofs/IdeilProofs` | `find -print0` into a bash array: one element a name, no splitting or expansion |
| the exported trees (`tree-export.py`) | git's tree entries | each path refused when a part is empty, `.`, `..` or `.git` in any letter case, holds a NUL, a backslash or a control character, or the path starts with `/`; two paths equal after case folding and NFD normalisation refused; files written only under the destination through checked folders, `O_EXCL \| O_NOFOLLOW` |
| the exported trees (`tree-export.py --build-inputs`) | which kinds of files enter | the build-input rule: no build folder, hidden name or compiled file anywhere; only Lean sources, the sources directly in `c/` and the listed files ("The build inputs") |
| the pinned packages' checkouts (`inputs-check`) | their files | no build folder or compiled file; the build folders made empty by the script |
| the search path Lake gives (`searchpath_ok`) | folder names | every entry the toolchain's `lib/lean` or under `src/`; no entry but the toolchain's named like a toolchain root, in any letter case |
| the verdict's chapter data (`proved-pages.py`) | JSON from the sealed process | `json` of the standard library, at most 64 MiB, its form checked; every string HTML-escaped with invisible characters shown, a docstring through the script's own Markdown subset; every text of the authors in its own box under the fixed caption, its headings demoted, its code tagged and the script's captions prefixed; anchors Verso's |
| the manual's chapter folder (phase A) | any entry named `Proved-Properties` | never read: removed through folder descriptors, whatever it is |
| the object store of the checkout (`tree-export.py`) | the blobs `git cat-file --batch` gives | each blob hashed again in the repository's hash format and refused when it is not the object its id names |
| `vendor/katex`, `vendor/licenses`, `vendor/codicons/codicon.ttf`, `mac/library/catalogue.txt`, `mac/Credits.html` | files of the commit | copied as bytes; nothing reads a value from them into a command |

The step of the figures' audit (`docs/design/release-figure-audit.md`) reads hostile bytes with two commands
of `release-data.py`:

| Where | What | How it is read |
|---|---|---|
| the output of PILean's audit (`figures`) | lines that a process printed after it read phase A's compiled files | at most 64 MiB, UTF-8, a last line feed; every line by the audit's grammar (its tags, its quoted fields), a line of another form refused; names only inside their quotation marks, plain Lean names only; the summary's counts recomputed; the first line with the pinned layout of records (`AUDIT_LAYOUT`) |
| the manual's pages, its other files and its manifest of figures (`figures`) | hostile HTML, JSON and bytes | the tree by the take's walk, every file at most 32 MiB; a page UTF-8 without NUL; the three forms in which the renderer shows a label (a figure block's source line, a figure's own page, an entry of the list of figures) each required whole, with a block's free part held to plain tags of a short list of elements; the renderer's label classes and attributes refused anywhere else in any file, in any letter case and behind character references; patterns with bounded parts, so the time grows with the size; `json` of the standard library for the manifest, its form checked and no key twice |
| the manual's style sheets, scripts, fonts and the data files of its scripts (`figures`, `site-assets`) | hostile CSS, JavaScript, JSON and bytes that decide what a reader sees of a page | never evaluated: each file by its SHA-256 against the record `scripts/site-assets.txt` of the trusted base; each page as a sequence of plain tags (small letters, values in double quotation marks, at most 40 attributes of 8,000 characters), with the elements and attributes of a fixed list, the reading stopped at the first fault; the addresses of scripts, style sheets and pictures as paths of plain names inside the site, a link's scheme after its character references are read; no inline script or style; the data of the scripts as JSON of a fixed form, the hovers' data string by string as markup, every address of the cross-references and of the search index as a path of plain names that is a page of the site; a picture by its suffix and its first bytes, an SVG file as tags of eight elements (`docs/design/release-site-assets.md`) |
| the take of phase A's copies of compiled files (`audit-libs`) | names, types, links, sizes, contents | the take's walk again, each file against the take's manifest as it is read; only `f<i>/lib/lean` folders of compiled files; no module under a root of the toolchain's, PILean's or LeAnTeX's library, no name that differs only in letter case from a sealed one, no module in two folders; a module under a sealed root that the sealed build did not compile counted and named |
| the sealed build's compiled files (`audit-libs`) | the paths that `SEAL` lists | each path of the take's name form, opened part by part without following a link, one name, the bytes compared with `SEAL`'s digest as they are copied |

### What the release bundles

The bundle's programs and libraries (`Contents/MacOS/IDEiL`, `ideil-engine`, `ideil-engine-rt`,
`Contents/Frameworks/libideil_engine.dylib`, and `ideil` beside it) are the sealed build's, then stamped
with the build identity (a fixed slot, `scripts/identity.sh stamp`) and signed; the final verification
compares each, with the slot reset and the signature cut off, with the normalised digest the seal
lists for its sealed file, and its signature with `SIGNING`, in the bundle and inside the disk image.
Everything else is phase A's output or a tracked file of the commit, added as files: data (the icon
set, `logo.png` and `file-icons.bin` drawn by `ideil-art`, the manual's site, the Language Reference,
the fonts; the catalogue, the licences, `Credits.html`, `src/` and the two build manifests from the
commit and the trusted scripts; `Info.plist` and every page of the Proved Properties chapter from the
trusted scripts) and one library of code, `Contents/Frameworks/libideil_vbp.dylib`, the blueprint site
generator, built by `scripts/generator-build.sh` in phase A from its own pinned packages. Only
`ideil-engine-rt` loads it, in a process of its own; library validation is off there (above), and the
engine keeps the ability to load it. The release checks that these are the bytes phase A wrote (the
phase-A manifest), not what they say or do: none of them is covered by what the check establishes
about the GUI's caches. The GUI reads `file-icons.bin` and the fonts as data, and the generator never
shares the GUI's process.

### The source scan before the build

A metaprogram of a walked module runs while the modules are built, with the rights of the build,
before any check of the built declarations: it could rewrite the checker, its inputs or the
script, or the `.olean` files the verdict reads (the reviews planted `run_cmd` blocks that added
a `_unsafe_rec` past the elaborator and that patched the compiler's LCNF table, an initializer
that forged the verdict, and an `#eval` after `open Lean in`). A verdict that reads declarations
cannot see compiled code that such a metaprogram patched. So the design rests on one property,
which only the scan before the build gives: **no code of a walked module that is not pinned runs
while the modules are built**.

**What is walked.** The modules the program roots and the theorems import, found from the
sources' headers by Lake's own header reader (`Lean.parseImports'`, whose imports Lake hands to
`lean`), without the toolchain's: IDEiL's own modules and the modules of the packages it requires
(LeAnTeX, PILean and leancad), in the sealed directory. The `proofs scan` line in the sealed
build's `logs/scan.log` gives the number of sources walked and the number pinned whole.
The proofs package shares the root's package folders (`packagesDir :=
"../.lake/packages"` in `proofs/lakefile.lean`), so the scan, the build, the verdict and the
product's link read one tree of sources and build outputs.

**The scan reads the file Lake builds.** Each module's source is the file Lake names for it (`lake
query +M:lean`: the source directory of the library or executable that owns the module, as Lake
resolves it to build it), handed to the checker as `module<TAB>path` lines; the checker walks no
search path (an earlier scan took the first folder of the source search path that held the
module's top-level name, and a copy of an unchanged `ProductMain.lean` under LeAnTeX's folder was
read while Lake built the real one). On top (`resolutionFaults`, with the source roots of `lake env
printenv LEAN_SRC_PATH`): a walked file outside every source root or not at `<root>/A/B.lean` for
`A.B`; a symbolic link or a letter case other than the module name's on the way to it (its real
path differs); a walked top-level name, spelled as the module, under another source root, or spelled
otherwise in its own; a walked module's file under another source root in any letter case; and a
`.lean` file under a walked top-level name in its source root that Lake builds for no module or
from another file, are faults. A folder of a walked name in another letter case that holds no
walked module's file is allowed: PILean's `leantex/` is one. In the sealed build only tracked files
and pinned package revisions exist, so these rules hold for what is committed; the planted layouts
of `resolveSelftest` (the two shadows the reviews made, a copy of `IdeilGui/Caches.lean` in a
dependency, a folder in another letter case, a symbolic link to a file and to a folder, a stray
file, a file at another place, a file outside every root) and its four mutations test them.

**How a source is read** (`ideil-proofs-check --scan`, `proofs/ProofsCheck/Parse.lean`). Each
source is parsed with the toolchain's own parser, header and commands, as `lean` parses it when
Lake builds the module, and the syntax trees are judged, not the text:

- *The parser's tables.* `lean` parses a file's commands with the parser tables of the modules it
  imported. The scan imports the toolchain modules the walked files import (`importModules`
  without extensions: no initializer and no extension of any module runs) and, for each file,
  builds exactly the toolchain's part of those tables: the parser entries of every toolchain
  module in the file's import closure, added with the toolchain's own import function
  (`ScopedEnvExtension.addImportedFn`). For an ordinary source the scan follows imports in
  header order through walked and toolchain modules alike. It adds each module's entries once,
  after the entries of its imports. A walked module contributes only the atom syntax described
  below. The cache key preserves the order of contributing modules and the atom declarations.
  No walked module is imported during the scan. What else `lean` would have can differ only in
  ways the scan proves harmless, or refuses:
  - the scoped syntax of the toolchain, which an `open` or a `namespace` makes active (which
    namespace an `open` reaches depends on the walked namespaces, which the scan does not know):
    the entries of every toolchain namespace the file may make active (`mayActivate`: one of its
    opened names is a suffix of the namespace) must be inert for it (`inertFor`): each parser
    among them is indexed by first tokens that are words (a first token that stands for a token
    class, `ident`, `num`, `str`, `name`, `char`, `scientific` and the others of
    `Parse.tokenClasses`, is taken as present, since the parser is tried at every token of its
    class) none of which occurs in the file's text, and each token
    they add is in the file's token table already or occurs nowhere in its text. Lean's parser
    tries an indexed parser only at one of its first tokens, and a token changes how text is split
    only where it occurs, so the file parses the same whether `lean` activates them or not;
  - the options and the open namespaces: the parser reads them only in quotations and in the
    resolution of parser names there (Lean 4.36's `Lean.Parser`), and quotations are not allowed;
  - Lake's header reader and the frontend must find the same imports. A `#lang` line is refused.
    The only supported module-system source is `CadEntry.Driver` at `CadEntry/Driver.lean`.
    The driver needs `import all Lake.CLI.Main` to use the pinned toolchain's private option
    parser. It exports its interface with `public`. The scan requires a unique whole-file hash
    in `Pins.metaFiles` and checks the graph against `Parse.driverImports`. Both header readers
    and the parsed header must agree with that ordered list, including the two implicit `Init`
    imports, meta status, visibility and `import all`. Lean selects the visible parser entries
    for those imports at the frontend's non-server level (`.exported`). Every module must
    resolve in the toolchain library. The checker loads no extensions and builds the parser
    tables from those entries in import order. It walks the body as usual. The `public`
    modifier requires a pin and leaves parser tables unchanged. Syntax declarations or any
    uncertainty about the driver's effect on parser tables cause refusal. The driver names
    Lake declarations explicitly so opening the namespace does not activate scoped syntax.
    The compiled checks and the sealed source resolution checks apply unchanged.
- *Syntax from walked files.* No allowed form adds a parser entry, so only a pinned file can.
  A pinned file whose only build-time forms are global `syntax` declarations of atoms
  (`syntax (name := k) "a%" : term`) and elaborator attributes for those kinds is read exactly:
  its parser is `leadingNode k maxPrec` of the atoms, as `Lean.Elab.Command.elabSyntax` builds it,
  and the scan adds it to the file's own parse and to every importer's (`addAtomSyntax`). A use
  of such syntax in a file that is not pinned is a node of kind `k`, which is not allowed. Any
  other pinned file with a build-time form may change the parser's tables (a `macro_rules` on a
  toolchain kind, a `notation`, a metaprogram), and every walked file that imports it must be
  pinned too (`Read.openSyntax`).
- *What is allowed.* Every node of every command's tree has a kind on the closed list
  `Parse.allowedKinds` (the 345 kinds the walked code uses today, each reviewed: declarations,
  terms, tactics, `open`, `namespace`, `section`, `variable`, `set_option`, `export`, `mutual`,
  `#guard`, the `in` combinators, which the walk reads like every other node, `@[simp]`,
  `@[instance]`, `universe`, `protected`). On top of that: every attribute name (`@[n]`) is on
  `allowedAttrs` (`inline`, `noinline`, `macro_inline`, `always_inline`, `match_pattern`,
  `reducible`, `irreducible`, `semireducible`); every `deriving` class on `allowedDeriving` (the
  toolchain's handlers of `Inhabited`, `Nonempty`, `Repr`, `BEq`, `DecidableEq`, `Hashable`,
  `Ord`, `ToJson`, `FromJson`); every tactic configuration item on `allowedConfig` (`+kernel`;
  not `+native`, and no configuration term, which the toolchain evaluates); every option on
  `allowedOptions` (`maxRecDepth`, `maxHeartbeats`); no identifier names a kernel's evaluation
  of compiled code (`reduceBool`, `reduceNat`, `ofReduceBool`, `ofReduceNat`, `trustCompiler`,
  which Lean 4.36 does not declare); every `initialize` is `initialize r : T ← IO.mkRef e` with no
  `do` and no `←` in `e`, and no walked name, field, constructor or alias ends in `mkRef` other
  than the written `IO.mkRef` (`mkRefName?`), so that name is the toolchain's (a `def mkRef` in a
  walked namespace `X.IO` would take its place inside `namespace X`, and its action would run while
  every importer is built); every
  `extern` names a symbol that an object built from `c/` defines and that is not the runtime's.
  Not allowed, among others: `#eval`, `#exit`, `run_cmd`, `run_elab`, `run_meta`, `elab`,
  `elab_rules`, `macro`, `macro_rules`, `syntax`, `declare_syntax_cat`, `notation`, the `infix`,
  `prefix` and `postfix` forms, `simproc`, `register_option` and the other `register_` and
  `declare_` commands, `attribute`, `deriving instance`, `#guard_msgs`, quotations,
  `native_decide`, `run_tac`, `by_elab`, `unsafe`, `@[implemented_by]`, `@[init]`, `@[export]`,
  `@[command_elab]` and every attribute not listed, whatever the name's quoting.
- *Pins.* A source with a form outside these lists, or with text the toolchain's parser does not
  read, must be pinned whole: its text's SHA-256 is on `Pins.metaFiles`. When the form may run
  code while modules are built (`Parse.Need.build`: everything but the next case), the walked
  files it imports are pinned too, since that code can call theirs. When the form only gives the
  file compiled code of its own (`Parse.Need.own`: `unsafe`, `implemented_by`), the file alone is
  pinned. Pinned for their own forms today: `Ideil/Kernel/CheckerPins.lean`,
  `Ideil/Engine/RuntimePins.lean` and `Ideil/Engine/CadPins.lean` (term elaborators that read files
  at build time, each an atom-only `syntax` with its `@[term_elab]`), with
  `Ideil/Kernel/BuildHash.lean`, which they import; `Ideil/Core/LineDiff.lean`,
  `Ideil/Project/AutoBlueprintCore.lean`, `Ideil/Engine/Embedded.lean`,
  `Ideil/Engine/Embedded/CadHost.lean`, `Ideil/Engine/CadAnswer.lean` and `EngineMain.lean` (`unsafe`,
  `implemented_by`); `CadEntry/Driver.lean` (the module system); and the CAD view library, whose
  command and startup plugin run while modules are built, with every walked file that they import:
  files of `cadview/` and of the dependency leancad. No file of LeAnTeX or PILean is pinned: their
  modules in the closure hold no form outside the lists.
  A source without such a form that imports a file whose code may change the parser's tables is
  refused too, since Lean may parse it in another way than the scan. It passes when a person has
  read its text and the digest is on `Pins.metaFiles`, and each such file that it imports, directly
  or not, is pinned with the digest of its text. The rules on counts, initializers and C symbols
  hold for it as for the other sources. The scan lists it as "read whole", apart from the files
  pinned for their own forms.
- *Counts.* In the other sources, `initialize`, `builtin_initialize` and `extern` are counted per
  file (`Pins.metaSites`), as the parse finds them; a new one needs a deliberate edit.

`lake exe ideil-proofs-check --scan --print ROOT…` (the roots of `scripts/proofs-check.sh`'s scan
step) prints both lists as the sources have them, each pinned file with why; a change of a pinned
file, a new pin and a dependency's move (below) are made by replacing the lists with that output
after reading the diff of the files concerned.

**Why an allowed file runs no walked code at build time.** Assumptions: the toolchain (its
parser, elaborator, kernel, compiler and interpreter, and Lake) behaves as its source says; Lake
runs `lean` on each module with the imports of its own header reader and with the options,
plugins and libraries that the lakefiles name, and the lakefiles are pinned (the trusted base,
below); the build folders are those of the sealed directory, new for the run and written only by
the build of the walked modules there (no other program runs in it). Then, for a walked file `F`
that is not pinned:

1. The file the scan judges is the file Lake hands to `lean` (Lake's own answer for the module,
   in the directory Lake builds in), and the tree the scan judges is the tree `lean` parses (the
   reading above).
2. While `F` is built, `lean` runs code of a walked module only through: an elaborator, macro,
   attribute handler, deriving handler, simproc or tactic of a walked module; an initializer of a
   walked module that `F` imports, which `lean` runs when it imports the module; the
   interpreter's evaluation of a walked term; or the kernel's evaluation of compiled code. The
   compiler compiles walked definitions and runs none.
3. A walked elaborator, macro, handler, simproc or tactic is registered only by a form that is
   not allowed (a syntax command, an `elab`, `macro`, `simproc`, `register_` command, an
   elaborator or parser attribute) or by an initializer that is not `IO.mkRef e`: so it is in a
   pinned file, and is used either through its own syntax kind (not allowed in `F`) or, when it
   rewires a toolchain kind, only by files that must be pinned (`Read.openSyntax`). The
   toolchain's deriving handlers are the only ones `F` can name.
4. The CAD plugin sources and their importers are pinned. Their regular initializers
   install the command, the import state and its permission checks. Each other walked
   initializer that `F` imports is `IO.mkRef e` (or a `builtin_initialize`, which runs
   only when a program starts, not in `lean`), and `IO.mkRef` there is the toolchain's (no walked
   name ends in `mkRef`): it allocates a reference and evaluates the pure term `e`.
5. The interpreter evaluates walked terms for `#guard` and for those `e`; the toolchain's
   elaborators of the allowed kinds evaluate no other walked term (configuration terms, `+native`,
   `native_decide` and `bv_decide`, which compile and run a term in the elaborator, are not
   allowed). Lean 4.36's kernel evaluates no compiled code (it declares no `Lean.reduceBool`; the
   names of such constants are refused anyway).
6. Evaluating a pure term performs no action: a safe declaration cannot name an unsafe one (the
   kernel's rule), so a pure term reaches unsafe code only through an `implemented_by` (pinned),
   an `extern` (a symbol of `c/`, which no `lean` process has: the interpreter fails), or the
   toolchain's own; and in Lean 4.36 `IO.RealWorld` is opaque, so no pure term can run an `IO`
   action (applying one to a world does not type-check, and `Void.mk` needs a world). The pinned
   unsafe code is `IO`-typed (the two `extract`/`scriptMain`, `enableInitializersExecution` in
   `IO` blocks), a pointer comparison (`samePtrImpl`, `sameOrEqImpl`), or `evalEntryUnsafe`, which
   evaluates a constant only when the environment it is given has imported it from one of the modules
   of `CadAnswer.entryModules`, the one its name starts with, with exactly the stated type, and a pure term holds no such environment (the
   constructors of `Environment` and `Kernel.Environment` are private, and the import,
   `importModules`, is an `IO` action); so a pure term reaches no action through it either. What
   remains is the toolchain's pure functions that write diagnostics (`dbgTrace`, `panic!`).

So in a build only the pinned files' code runs (the two term elaborators, where their syntax is
used, which is only in their own files) besides the toolchain's, together with the `IO.mkRef`
allocations and the evaluation of pure walked terms that perform no action. After the build the
verdict holds the same surface on the declarations (`compiledFaults`: the initializer form, the
closed lists, the digests, the environment writers).

**Residual risk: the pinned syntax and elaborators.** A file that is not pinned cannot use a
pinned file's syntax (its kind is not allowed), and a pinned file whose build-time code may write
the parser's tables or rewire a toolchain kind forces every importer to be pinned. So a hostile
file that is not pinned cannot combine the fixed pinned syntax into a build-time effect. The
pinned elaborators themselves read files and run `/usr/bin/shasum` while their own module is
built (reviewed: they return a literal and write nothing); no pinned or dependency file defines
an `elab` that evaluates its argument or a macro that expands to a command.

**Dependency configuration.** Lake runs a package's lakefile when it loads the workspace, before
any check. The sealed build therefore compares the lakefile and the manifest of every package in
its `.lake/packages` (each at its manifest revision, from git objects) with the exported
`scripts/dependency-pins.txt` (SHA-256) before its first `lake` run, and fails on a file that
differs or is not listed; no saved configuration exists in the new directory. On a deliberate move
of a dependency's pin, `bash scripts/proofs-check.sh --dependency-pins` prints the new lines for
the checkout's package folders, and `--scan --print` the new source pins if a dependency file needs
one; both are reviewed as a change of the trusted base.

`IdeilProofs.Support` sits inside the library's glob, so it is exported, axiom-checked and scanned
like every module; it is not listed in the chapter. A library outside the glob would escape the
second check and the scan, and a theorem there could carry an unchecked declaration into a listed
one.

### The chapter

`ideil-proofs-check` writes the chapter's Verso source: one section per module (its title, its page's folder
`file := "<module with - between its parts>"`, its source location, the rest of its module docstring), then
per theorem its source location, Verso's `{docstring}` block (the statement as the API reference shows
declarations, with hovers and links, and the docstring rendered as Markdown) and *About* links to the API
pages of the modules it is about. It also writes the same chapter as data (`proved-chapter.json`, with the
statements as Lean printed them), from which a release, a bundle, a test bundle and the published site write
the chapter's pages ("The manual's proved pages and the verdict"); the Verso chapter is what the manual's own
build shows. The manual requires `proofs/` by path
for that block. A hash of the statements and docstrings shown is written into the chapter's header, so a
docstring edit changes a file under `manual/` and with it the docs build's fingerprint, which hashes
`manual/**/*.lean` and not `proofs/`.

The proofs package also ships in the app's `Contents/Resources/src` (its Lean files, lakefile, toolchain and
manifest; `scripts/identity.sh`), so the chapter's source links resolve in the app.

### Pins

`proofs/` (like `manual/`) has its own `lean-toolchain` and `lake-manifest.json`, because Lake and the manual's
build read each package's own files. `scripts/toolchain-suites-check.py` (rule H) requires them to name the
root's toolchain and the git packages they share with the root's manifest to be at its revisions.

`scripts/toolchain-pins.txt` holds the SHA-256 of every file of the pinned toolchain's folder (`bin/`,
`lib/` with the core libraries' `.olean`, `.ir` and archive files and the shared runtime, `include/`,
`share/`, `src/`, the licence files): every file, because the sealed build runs, links or imports from
most of them and a list of exceptions would have to be reviewed whenever Lean changes its layout. The
first pin was taken from the installation on the build machine and trusts it. A deliberate update
(a new Lean version, or a check of the installation): download the official release archive
(`lean-<version>-darwin_aarch64.tar.zst` from the `leanprover/lean4` release of that tag) into an empty
folder, compare its SHA-256 with the one the release page publishes, unpack it, and compare its files
with the installation's (`diff -r`); then run `bash scripts/sealed-build.sh toolchain-pins --print
>scripts/toolchain-pins.txt` and review the change like code. `toolchain-pins --check` compares the
installation with the committed pins.

## Alternatives considered

- **A root module `IdeilProofs.lean` importing every file**, with a check that none is missing. Every new group
  would edit the root, and two at once conflict. Rejected for the glob and a checker that walks the directory
  as Lake does.
- **`#print axioms` lines in a Lean file**, compared with expected output by a script. Every theorem is listed
  twice, and a missed line is a theorem unchecked. Rejected for a Lean program over the built environment that
  covers every declaration with nothing to list, and that also writes the chapter.
- **Statements pretty-printed into the chapter as text.** No hovers or links, and a second rendering of
  signatures beside the API reference's. Rejected for Verso's `{docstring}` block.
- **A replay by the toolchain's `leanchecker`.** It re-runs Lean's own kernel, so a flaw shared with the
  kernel passes both. Rejected for an export judged by the project's one second checker, which is the rule the
  editor applies and which rejects the planted declaration and accepts the real modules.
- **The axiom check alone** is blind to `example`s and to `bv_decide`; **a linter every file imports** depends on
  an import convention a file can leave out or switch off. Rejected for the source scan beside the axiom check
  and the second check.
- **Checking theorems where they are, in product modules.** It needs the whole product imported into the
  checker. Rejected: theorems live in `proofs/` and the scan refuses one in `Ideil/` or `IdeilGui/`.
- **Restating `IO` code over a capability record** to prove it. It changes product code for a proof. Taken only
  where the product already passes its effects in (`Serve.FS`); elsewhere the statement is about the `IO`
  definition itself.
- **`decide` over every packed key and mouse word.** The key word has 2¹⁶ codes times 16 modifier sets and the
  kernel does not finish. **`bv_decide`** is refused by the package's rule (below). Rejected for proofs by hand:
  the word as a number with disjoint bit fields, masks as `%`, shifts as `/`, one-bit masks through
  `Nat.testBit`, and `omega`.
- **A check that follows each write of the caches' reference to the operations**, by reduction: a theorem for
  each operation of the state, every declaration whose result type can hold a state found by reducing its
  type as the kernel would, and each function given to `modify` followed through projections, `match`es, `if`s
  and folds back to the state it gets. Not taken: whether a type can hold a state is not decidable by its
  syntax (an alias, a definition's value, an instance's type field, a dependent type), so the check needed a
  search with bounds and an answer for what it could not decide, and its rules left escapes that are hard
  to rule out (an initializer that hands the fresh reference out, a state taken from under its own
  constructor and written back, a type beyond the search's reach). The closed types of operations make every rule
  syntactic: the reference is used in three exact forms, the operations are plain data read from their
  constructors' types, and one theorem per interpreter covers every operation and every state, so nothing
  about other values of the state needs to be decided.
- **A theorem per operation, with the operations found in the built environment**, without an interpreter.
  The writers then pass functions made of the operations to `modify`, and holding a write to "made of the
  operations" is the reduction-based check above. Not taken for the same reason; the per-operation lemmas
  remain as the cases of the two theorems.
- **The operations as one indexed type**, `OpGet Unit` for the operations that give no value. It would leave
  one interpreter and one theorem, but every write that gives no value would go through `modifyGet` and
  discard a `Unit`. Two types keep `state.modify (run op)` for those writes; the check holds both.
- **A `run_cmd` in the proofs module** that does the check's walk is refused by the source scan (no
  metaprogram runs in a proofs file), and **the reach gate** (`LeanTests/Reach/Theorems.lean`) has the
  product's environment but not the theorems' statements, only the names in `manual/proved-subjects.tsv`;
  the checker has both and a self-test with planted modules.
- **The reference found by its user name**, the first constant with that name taken. Any module can declare
  a private constant with the same user name (its private prefix names its own module), and the one that sorts
  first was checked while the real reference went unchecked. Rejected for the exact private name in the fixed
  module and a fault for every other constant with that user name.
- **A list of the reference types to refuse** (`IO.Ref State`, `ST.Ref _ State`) beside the reference. A state
  can be kept in many other shapes (an option, an array, a structure field, a class instance, a function, an
  alias). Rejected for rule 8: outside the state's module no type may name the state or a type that holds one,
  read syntactically, so the set of refused shapes needs no list.
- **Skipping theorems and `Prop`-valued instances in rule 4**, since a proof is erased from compiled code. A
  `Nonempty State` instance then fed `Classical.ofNonempty` in a definition whose compiled code was a cast, and
  the reference started from it. Rejected: every declaration counts, whatever its kind, and the generated proof
  that the reference's type is inhabited is named exactly.
- **Use forms that leave their instance arguments free.** `@Bind.bind IO b …` with an `unsafe` `b` that stores
  what it binds kept a whole state from a read in the allowed form. Rejected for forms whose monad, instances
  and state type are compared with the expressions of `IO` the checker builds, as the initializer is.
- **Refusing only the `csimp` lemmas that a theorem reaches**, as `implemented_by` is refused. A `csimp` rewrite
  is keyed by the function it replaces, often a core one that no IDEiL definition declares, and a local
  attribute leaves no entry at all. Rejected for refusing every rewrite, every declaration of its form and every
  export outside the toolchain but the closed list `allowedRewrites`.
- **Checking only the product GUI's imports.** The test build (`ideil-gui`), which the goldens and the GUI
  suites run, imports the test hooks besides; its code would go unchecked. Rejected: the rules are syntactic
  and an import costs seconds, so both roots are checked with the same rules, and no program root may import a
  test module.
- **Allowing `bv_decide`.** On Lean 4.35 its SAT certificate is checked by reflection and its proofs use the
  standard axioms, but the rule asks for proofs by hand or by `decide`; widening it is a design decision, as
  widening the allow-list is.

- **Skipping the declarations Lean generates by their tag or name shape** (an auxiliary recursor's or
  `noConfusion`'s tag, a name with a component that starts with `_`). A metaprogram can set the tag on any
  declaration (`markAuxRecursor`), and any module can name a declaration `_other`; both hid a second reference
  of the state. Rejected: no rule skips a declaration by a tag or a name shape. The state's and the reference's
  modules list their generated declarations like the others, and outside them a generated declaration is
  judged as any declaration is (a recursor of a holding type is reported with the type).
- **A list of the functions that return a state** (`returners`) instead of a closed list of the module. A
  declaration of another type there (a second reference, a function that writes it) was not on any list.
  Rejected for the closed lists of rule 12, which hold every declaration of the two modules.
- **Reconstructing the generated declarations of the state's module** (running Lean's generators on the
  inductive types again and comparing). Exact, but it needs the elaborator's generators in the checker and an
  environment without them. Not taken: listing them is as exact, and a change to an inductive type there is
  rare and deliberate.
- **Names with the exact type** on the state's list. A type cannot be written into the check's source; its
  fingerprint can. **Names only** for the reference's module: every declaration there is held by rules 3, 4, 8,
  10 and 11, so a changed type there is judged anyway.
- **Rules that read only a declaration's type and value.** The compiler also runs the target of an
  `implemented_by`, an initializer and a `_unsafe_rec` for a declaration, so a harmless function compiled as a
  rollback passed every rule. Rejected for `namesOf`, which counts what the compiler can run.
- **Refusing `extern` only where it names the state**, keeping the caches' C functions in the reference's
  module. A C function there can reach the reference by its symbol. Taken instead: no `extern` in that module,
  and the C functions in `IdeilGui.CacheNative`.
- **A rule for each cast form** (`unsafeCast` with a type argument that names the state). A generic cast whose
  type arguments are variables escaped it. Kept, and closed by rule 11: every use of unsafe code is inside an
  unsafe declaration, and that declaration names the state where the cast is used.
- **Comparing the `_unsafe_rec` copy of a recursive definition with its equations.** Lean makes the equation
  lemmas on demand, and only with the elaborator's extensions loaded. Not taken: the copy is held to the
  elaborator's form and, near the state, to rule 11; that its body is the equations is a stated limit.
- **Running the imported modules' initializers, or loading the extensions, in the checker.** The theorems'
  docstrings and instances were read with the extensions loaded, which ran the walked modules' initializers
  in the checker's process; a product initializer detected the checker, wrote the generated files, printed
  "0 faults" and exited 0. Rejected: the verdict process loads no extension and runs no initializer, and
  reads instances, docstrings and axioms from the modules' own data. A second process with the extensions
  loaded was not needed: the chapter is the same, byte for byte.
- **Comparing compiled code with a fresh compilation** (the strongest defence against code handed to the
  compiler by a metaprogram). Tried on `IdeilGui.Caches` with Lean 4.36's own `leanir` path: the module's
  kernel declarations compiled again in source order from the imported data, with the module's stored LCNF
  and IR emptied, and the C emitted (`Lean.Compiler.LCNF.emitC`) compared with `.lake/build/ir/IdeilGui/Caches.c`.
  A line diff of the two (about 158 KB each) has 5831 changed lines: the stored code reuses specializations from other
  modules' caches (`specCacheExt`, filled only by the extensions' import functions), names and orders its
  auxiliary declarations by the order the elaborator compiled them (not recorded for a module outside the
  module system), and the emitter needs that order (it panicked without it). Not taken: a comparison needs the
  compiler's imported caches and the original order of compilation, which Lean 4.36 records only for modules
  that postpone their compilation to `leanir`. The source scan and the declaration rules refuse the code that
  could hand the compiler anything instead.
- **Checking each `_unsafe_rec` against its definition's equations.** Without the elaborator's extensions
  Lean 4.36 made the unfolding lemma of 5 of the product's 67 recursive definitions. Not taken; the copy is
  held to the elaborator's form, and it can hold no unsafe code.
- **Tracing each argument of each C binding call back to a reader.** Exact only with a data-flow analysis of
  every caller. Rejected for the closed list of bindings to functions of `c/` and rule 13, which refuses
  every binding that takes a type of the state's content.
- **Running the build in a sandbox** (`sandbox-exec`, writes only into the build folders). A metaprogram could
  still rewrite another module's `.olean` inside the build folder. Not taken; the source scan keeps such code
  out before the build, and the sealed build keeps every other program's code out of the build folders.

- **Finding build-time commands in the text** (a tokenizer that skips comments and strings, and a command
  word at the start of a line after attributes and modifiers). An `#eval` after `open Lean in`, after
  `set_option … in` or on the line of a declaration passed with no fault and ran in the build, and the
  tokenizer lost its place in some files (it did not see three `builtin_initialize` of
  `Ideil/Project/Setup.lean` and four `initialize` of `Ideil/UI/App/Files.lean`). Rejected for the
  toolchain's parser and a closed list of node kinds, which judges every node wherever it stands.
- **Parsing with the builtin parsers only** (an empty environment). Most of Lean's own notation (`+`,
  `::`, `×`, `if`, `[…]`) is defined by `syntax` and `notation` in `Init` and is not builtin, so every
  file failed to parse. Taken instead: the toolchain's parser tables of the modules each file imports,
  added from the modules' data with the toolchain's import function, without loading any extension.
- **One environment for all files** (the union of the toolchain modules the walked files import).
  A file would see entries it does not import. Even filtering this union by membership can put
  parsers with the same priority in the wrong order. The scan caches tables by the sequence
  of modules that supply entries and the syntax declarations it reads from source.
- **Loading the toolchain's extensions with `importModules (loadExts := true)`**. Lean 4.36 requires
  initializers to be enabled for it, and the checker refuses to run with them. Not needed: the parser's
  entries are read from the modules' data and added with the toolchain's own `addImportedFn`.
- **Loading the pinned files' parser tables from their `.olean`**. The scan runs before the build, when
  those files may not exist or may be stale. Taken instead: the one form of syntax the walked code declares
  (a global `syntax` of atoms) is rebuilt from the parsed declaration, as `elabSyntax` builds it; any other
  syntax forces its importers to be pinned.
- **Emulating `open` and `namespace` for the toolchain's scoped syntax.** Which namespace an `open`
  reaches depends on the walked namespaces, which are not known before the build. Rejected for the
  inertness rule, which holds whether `lean` activates a namespace or not.
- **Pinning every importer of a file with `unsafe`** (the rule for build-time code). `EngineMain.lean` and
  `Ideil/Engine/Embedded.lean` import most of the engine, which would then all be pinned. Not needed:
  `unsafe` and `implemented_by` code runs only in the programs, or where a pure term reaches it, and the
  pinned unsafe code performs no action from a pure term; the file alone is pinned.
- **Allowing `#guard`, `initialize` terms and configuration terms by argument alone.** Configuration terms
  are refused (the toolchain evaluates them and they can name any walked function); `#guard` and the
  `IO.mkRef` term are allowed because a pure term performs no action in Lean 4.36 (`IO.RealWorld` is opaque;
  an experiment that applied `IO.FS.writeFile` to a world did not type-check) and all unsafe code is pinned.
- **Two dependency trees** (`proofs/.lake/packages` for the check, the root's for the app). The check
  judged other copies than the app links, both editable. Rejected for `packagesDir := "../.lake/packages"`
  in `proofs/lakefile.lean`, which Lake 4.36 honours without moving any pin.
- **The check in the developer's tree, its build folders trusted.** A test module's `#eval` (legal test
  code, run when the gate built the tests) recompiled the C that Lake generated for `IdeilGui.Caches`, with a start-up function, into
  the object Lake links, leaving the `.olean`, `.trace` and `.hash` alone; the check read the honest
  `.olean` and passed, and the product then linked the forged object. A copy of `ProductMain.lean`
  under LeAnTeX's folder was what the scan read while Lake built the real one. Rejected for the sealed
  build, where nothing but the walked modules' build runs and the scan reads Lake's own answer.
- **The sealed directory from the checkout's files with `cp`** instead of `git ls-files` or `git
  archive`. Untracked files would enter. Taken: the tracked files as on disk for a gate before a
  commit, each file's blob for a release, an untracked `.lean` file a fault.
- **`git archive` of the commit.** It applies the `export-ignore` and `export-subst` attributes, the
  checkout's filters (`smudge`) and its end-of-line conversion, read from the commit's `.gitattributes`,
  from `info/attributes` and from the checkout's configuration: a module could be left out of the
  release (and the manual still list its theorems), or a filter command could run. Taken: the blobs by
  `git cat-file --batch`, with those attributes refused on an exported path.
- **The release's untrusted steps after the sealed build** (the art tool, the manual, the books, the
  generator and the release check run where the bundle is assembled, as they did). Their code is not
  scanned, and a payload in the art tool rewrote the sealed GUI and the bundle's copy with the release
  reporting success. Taken: they run first, in a sandbox that cannot write the sealed root, and give
  data only; the assembly runs no repository program and ends with the final verification.
- **Comparing a bundled program with the sealed file on disk** (the provenance check). The file on disk
  is only as good as the directory it lies in. Taken: the comparison against the seal's normalised
  digests, whose seal digest the release kept in memory.
- **The packages by `git fetch` from the package folder, or by `git archive` there.** Both run git in
  that folder, which reads its configuration (an edited working copy is in the threat model), and a
  plain export leaves no repository, so Lake would fetch the package. Taken: the object files copied,
  checked by `git fsck`, the revision checked out.
- **A cache of sealed builds** (keyed by the digest of every input, made only by the sealed step,
  read-only, checked again before use). It would add the folder it lives in to the trust. Not made: the
  whole sealed build takes 227 s.
- **Re-implementing Lake's choice of a module's file** (the libraries' source directories and globs,
  read from the lakefile). A second resolution can differ from Lake's. Taken: Lake's own answer
  (`lake query +M:lean`), with the faults of `resolutionFaults` for what a search path could find
  besides.

- **A deny-list of build artefacts alone**, instead of the build-input rule's allow-list. Rejected: a
  build tool reads more kinds of files than any list of artefacts names (module maps, header maps,
  `-include` files, a `lakefile.toml`, a toolchain override); the allow-list admits exactly the kinds
  the honest export holds, and the deny-list stays for the pinned packages, whose trees hold other
  files and are pinned by digest.
- **Lake's search path reordered** so that the toolchain's `lib/lean` comes first. Not possible from
  outside Lake (`Workspace.augmentedLeanPath` puts the packages' folders first and `lean` appends
  the sysroot last); the sealed build checks the search path before and after the build instead,
  and the verdict process sets its own path for the printing step.
- **`pp.universes` on** for the printed statements. Rejected after a measurement: every constant
  printed with its levels and no notation (`Ne.{1} (HAnd.hAnd.{0, 0, 0} N (HPow.hPow.{0, 0, 0} 2 i))
  0`), which no reader checks; the pages state instead that Lean can leave out implicit arguments
  and universe levels.
- **Refusing two theorems whose anchors would be one.** Rejected: the honest chapter has two
  (`go₁_ascii`, `go₂_ascii`), so the release would stop; the anchors are made different instead,
  which is what a link needs.
- **A bundle's phase A with writes allowed for a here-document** (`/var/tmp`, or the checkout's top
  folder). Rejected: either lets a step leave files outside its tree; phase A works in a copy of
  the checkout instead, as a release does.

- **The reader's package folders prepared by `proofs-check.sh --fetch-packages`.** It would put code
  that fetches from the network into the proofs check itself. Rejected for a separate script,
  `scripts/fetch-packages.sh`, which the sealed build does not trust: it copies only the folders'
  objects and runs `git fsck --strict` at the pinned revision on them. The script is still in the
  trusted base, because the reader runs it before the check, in the reader's own account: a
  changed copy could do anything there. So its digest is part of the trusted-base digest a reader
  compares first, and the tool check holds it as the one script that fetches (`git fetch` and `git
  config --get` from it alone, `GIT_FETCH_SCRIPTS` in `release-data.py`; any other script with them
  is refused). Keeping it outside the trusted base was rejected: a reader would run an unreviewed
  script before the reviewed ones. A loosening of the lint for every script was rejected for the
  same reason. Its git runs with an empty environment but for its fixed settings, with every
  setting that names a program for a fetch turned off (`credential.helper=`, `core.askPass=`,
  `core.sshCommand=`, `core.alternateRefsCommand=`, no submodule recursion, no automatic
  maintenance), and it refuses a linked `.lake` or `.lake/packages` and any manifest text outside
  printable ASCII (it prints an escaped form, never the text). A manifest with no git package
  passes with a line that says so; a package of a type other than git or path is refused, so a
  misspelled type is not a silent pass. A partial
  clone that Lake made for the same URL and revision is completed (`git fetch --refetch
  --no-filter`, which fetches the revision's objects as a new clone does) rather than refused,
  because a reader who ran `lake build` first has exactly such folders; any other folder is refused
  and left as it is.
- **`set -o pipefail` in the documented publishing command** instead of `--log`. It works only when
  the operator types it into the same shell. Rejected for the option, whose status is the run's
  whatever the shell.

- **Dropping the printing step's initializers.** Printing the statements from an import of `Init`
  without its extensions would run no initializer at all, but the tables the printing step copies
  (delaborators, unexpanders, formatters, parenthesizers, the parser tables, coercions) are states of
  extensions, which only an import that loads the extensions fills: the step exists to get `Init`'s
  entries of them, the notation the pages show. A byte-for-byte comparison of a chapter printed
  without them was not made (a small program that printed from an import without extensions
  crashed in the printer). Kept: the import with initializers enabled, of the toolchain's `Init`
  alone, after every check, observed by the self-test's planted markers.

## What is tested and what is proved

- The scan's self-test (`scanSelftest`): 23 forms that run code at build time or define syntax (`#eval`,
  `run_cmd`, `run_elab`, `run_meta`, `elab`, `macro`, `syntax`, `declare_syntax_cat`, `notation`, `infixl`,
  `prefix`, `macro_rules`, `elab_rules`, `simproc`, `register_option`, an `initialize` that runs an action,
  `@[init]`, `@[command_elab]` plain and «quoted», `#exit`, `#guard_msgs in #eval`, `deriving instance`,
  `attribute`), each in 13 positions (the start of a line, after `open … in`, `set_option … in`,
  `variable … in` and two combinators, inside a `namespace`, after a docstring, after an attribute and
  modifiers, on a declaration's line, on a continuation line, after a Unicode space, after a byte-order mark,
  inside `mutual`), must each be refused; so must `native_decide` deep in a proof, `run_tac`,
  `decide +native`, the name `Lean.ofReduceBool`, a configuration term, an unknown attribute, a `deriving` class of the
  file's, initializers with `do` and `←`, an `extern` of the runtime and one with inline C, a quotation, an
  `unsafe` term, a use of a pinned file's syntax in an importer, an importer of a pinned file with a
  `macro_rules`, the toolchain's scoped syntax used after its `open`, a module of the module system and a
  `#lang` line, a walked `mkRef` that an initializer's `IO.mkRef` would name, a `def IO.mkRef` in a
  namespace, a declared name ending in `mkRef` whose body names no `mkRef` (the rule of declared names
  alone: the identifier rule judges only names that are used), a refused option (`set_option
  autoImplicit`), and a use of a pinned file's syntax that also parses without it (`zz% 2`, which
  parses as `zz % 2` without the pinned syntax); a scoped parser indexed by a token class (an
  identifier, a number) is not inert for a text without the class's name; and a file of allowed forms, an importer of a pinned file that does not use its syntax and an
  `open` of scoped syntax that the file does not use must pass. Each mutation (the command after `in` not
  read, every command kind allowed, every attribute allowed, terms and tactics not read, identifiers not
  judged, scoped syntax not checked, the pinned files' syntax not added to their importers, declared
  names not judged) must let one of the refused plants pass. The rules of where a walked source comes
  from have their own planted layouts and four mutations (`resolveSelftest`). The change that broke the
  textual scan (an `#eval` after `open Lean in` in `IdeilGui/Native.lean`) is applied to a copy of the file's
  text in memory and scanned with its real imports: it must be refused.
- The build inputs: `tree-export.py selftest` plants each refused kind (a `.lake` folder and file, a
  `build` folder in another letter case, `lake-packages`, hidden names, each compiled suffix, a
  `lakefile.olean`, a lakefile outside the package roots, a `lakefile.toml`, a manifest and a
  toolchain file in a subfolder, a module map, headers outside `c/`, a Makefile) and each accepted
  one, and an export of a force-added `.lake` folder that writes nothing; `sealed-build.sh
  rules-selftest` plants a stand-in `init.olean` and a folder `LEAN` on the search path, an entry
  outside, a source `std.lean` and a folder `Init` at a source root, an exported `proofs/.lake` and a
  package holding a compiled file, and requires `build` and `resolve` to call each rule at its place
  (the search path before the build, the root-named sources, the build folders made new). The
  verdict's order and its initializers, observed by planted marker files (the verdict and
  `printEnvWith` above): a verdict with faults, a verdict whose only fault is a stand-in `Init` on the
  search path, a printing step given another set of modules (none runs an initializer or writes a
  file), a walked module's initializer (never run), and a clean verdict (its printing step runs the
  planted initializer and writes the files). The pages: `proved-pages.py selftest` plants a
  docstring with a `# Statement` heading, a code fence and the script's own captions, a module title
  and docstring that try the same, theorems with one slug, the release's first sentence (how a
  reader tells its pages) and the other writers' (no claim of a release). The tool lint: `release-data.py
  selftest` plants each refused form (with every closed form: launchers, shells, Python, `sed`,
  `awk`, a command inside arithmetic, `source`) and a Python here-document, and runs a copy of a
  trusted script among stand-ins for the standard library. The command: `LeanTests/HelpMenuDocsServer.lean`
  (the chapter's first page opened directly, with and without the books; the toolbar's own buttons
  only, no mark, on the chapter's pages and the manual's) and the hidden flows `proved` (◀ and ▶
  between the manual and the chapter, no toolbar mark or words on the chapter, a look-alike or a
  hand-forged page) and `bundle-proved` (a bundle's own app without `IDEIL_DOCS`).
- The gate's self-test: the planted faults of `tests/fixtures/proofs/ProofsPlanted/` (`Sorry.lean`,
  `QuietSorry.lean`, `Axiom.lean`, `NativeDecide.lean`, `NativeExample.lean`, `BvDecide.lean`,
  `Undocumented.lean`, `Untitled.lean`, `Replaced.lean`, `EqName.lean`, `CompiledRewrite.lean`, the rules of
  the guarded state in `RefForms.lean`, `RefSaved.lean` (with `RefNamesake.lean`), `RefDeclared.lean`,
  `RefMoved.lean`, `RefLeak.lean`, `RefInit.lean`, `RefInitStart.lean`, `RefElsewhere.lean`, `Holders.lean`,
  `RefMeta.lean`, `RecState.lean`, `OpFields.lean`, `OwnerForms.lean`, `HomeExtras.lean` with
  `HomeExtrasRef.lean`, `TaggedHolder.lean`, `GenericCast.lean` and `WriteLift.lean`, the compiled-code rules
  in `ForeignAttr.lean`, `CtorIdxForged.lean`, `TableEntries.lean`, `UnsafeRec.lean`, `ExternForms.lean` and
  `OpaqueImpl.lean`, and
  `SkipKernel.lean` for
  the second check) must each be refused with the expected reason; `Clean.lean`, `Generated.lean`, `PropInstance.lean`, `CtorIdx.lean`, `Cell.lean` and
  `CellRef.lean` must pass, and `Generated.lean`, `EqName.lean` and `PropInstance.lean` must list exactly the
  expected theorems.
- The caches' interpreters against the operations: `LeanTests/TextureCaches.lean` (`interpreterChecks`) runs a
  scripted sequence through `run` and `runGet` and through the operations of `State` called directly, and
  compares the states, the texture commands and the values.
- What each theorem is about against what the app runs: `scripts/proofs-check.sh` writes each theorem's IDEiL
  definitions (`manual/proved-subjects.tsv`), and `lake exe ideil-reach check` (`LeanTests/Reach/Theorems.lean`)
  imports each shipped program's root and requires every theorem to mention a definition that program can run,
  any other IDEiL definition it mentions being one written to state the property (`specificationDefs`), unless
  the theorem is named with why in `theoremsNotRun` (`LeanTests/Reach/Allow.lean`: the plain buffer's newline,
  which only the tests run, and two split-view operations); stale entries fail, and its self-test plants each
  case.
- `scripts/toolchain-suites-check.py`: the nested pins (rule H), with its own planted cases.
- `LeanTests/EditDiff.lean`: the differential editor test that drives the editor through the compiled string
  operations and compares every step with a list-of-characters model, the check on the path the theorems cannot
  reach (below).
- The theorems themselves, by file: `manual/Manual/ProvedProperties.lean` lists them with their statements;
  `docs/SECURITY.md` names, per security row, the theorems that state part of it.

## The trusted base

**What the check establishes for the shipped binary.** Under the condition that no other process of
the building account writes the sealed directory, the toolchain or the release's output while a
release runs: the programs and the engine library that `IDEiL.app` ships, and the terminal editor
beside it, are the sealed build's `ideil-gui-product`, `ideil-engine`, `ideil-engine-rt`,
`libideil_engine.dylib` and `ideil-product`, byte for byte outside the code signature and the identity
slot, each a thin 64-bit Mach-O file whose signature ends the file and carries exactly the flags and
entitlements of the release's signature policy (the hardened runtime on each program; library
validation off only for the engine, its launcher and the editor); the release's last step compares
each with the seal's normalised digest and with that policy, in the bundle and again inside the disk
image, against a seal whose digest the release kept in memory from the sealed build. They were linked
only from objects compiled in the sealed directory from the release commit's blobs and the pinned
packages, by a toolchain each of whose files had its pinned digest; the check judged those sources and
the `.olean` files of that same build; in it, the caches' state changes only by `run` or `runGet` of
an operation of the closed types, each of which keeps the view or raises its generation, and compiled
code computes what the theorems are about. The build read no build folder, compiled file or hidden
file of the commit (the export refuses them, and the script made the build folders empty), and
every module named like a root of the toolchain (`Init`, `Std`, `Lean`, `Lake`, ...) came from the
pinned toolchain (no other folder of Lean's search path held such a name, before and after the
build). The verdict process ran no code of a walked module, and ran the initializers of the
toolchain's `Init` only after every check had passed, to print the statements. Every page under the
bundled manual's `Proved-Properties/` was written by the release from that build's verdict: each
theorem of the verdict, its statement as Lean printed it in the verdict's process, in a box under a
caption only the release writes, its docstring and its module's text in a separate box marked as
the authors' and not checked, and its axioms, and nothing else (no byte of phase A; no script;
nothing loaded); the final verification compared every file there with the pages the verdict gives,
in the bundle and inside the image, and the release printed that result. The app opens that chapter
(Help ▸ Proved Properties) as an ordinary page of its manual and makes no claim of its own about it:
the app's behaviour is product source, outside the trusted base, and this claim does not rest on it.
The bundle's
`Info.plist` holds only the release's fixed keys, with the version the sealed build compiled and the
checked identity. The release printed the digest of its trusted base (the files of
`scripts/trusted-base.txt` at the release commit) before phase A and at the end, after it had checked
that the scripts it runs are those files. Repository code that the check does not scan ran only in
phase A's sandbox, which began before the sealed build; processes of phase A may outlive it, and the
sandbox confines them: they cannot write the sealed root, the toolchain, phase C's folder, the bundle,
the trusted scripts, the account's home or its preferences, cannot read the account's home, the shared
temporary folder, other volumes or the account's temporary and cache folders outside phase A's own
tree and the toolchains, cannot reach the notification centres and cannot signal the release; the
release reports a process of phase A that it still sees, a best-effort check, and removes phase A's
tree without following a link. Phase C took phase A's output only as a tree of regular files and
folders with plain names, copied by the trusted script while it hashed them, and the final
verification found phase A's tree unchanged since. From phase B to the image's digest the release
started only the trusted scripts, the system tools they name by absolute path, the pinned toolchain's
programs (`lake`, `lean`, `leanexport` in the sealed build and the proofs stage; `lean`, `clang` and
`ld64.lld --version` for `BUILD-INPUTS.json`), the sealed build's own checker and engine, and the
sealed terminal editor's own check (`ideil --verify-build`) in the sandbox: the `#tool` lines of
`scripts/trusted-base.txt`. This rests on the trusted base below, and on nothing in the checkout's
build folders.

**What it does not cover.** The generator library: phase-A code that `ideil-engine-rt` loads when the
user generates a site, running with the user's rights in a process of its own. The bundled data:
the pictures, the rest of the manual, the Reference and the fonts from phase A, and from the commit,
copied as bytes, `vendor/katex`, `vendor/licenses`, `vendor/codicons/codicon.ttf`,
`mac/library/catalogue.txt` (which names the download sources of the Library's books) and
`mac/Credits.html`: the release checks that they are the bytes its sandboxed phase wrote or the commit
holds, not what they contain. The manual outside `Proved-Properties/` is phase-A data shown as active
content in the app's web view, under the app's own link gate: its pages are documentation, not
checked claims, and one of them can show a link named "Proved Properties" that goes to a page of its
own, or put misleading text around a link to the chapter; only the pages in the folder
`Proved-Properties/` come from the verdict. What the app shows: its behaviour is product source, which
this check does not judge, so a bundle built from a hostile commit can show anything in place of the
chapter; a reader tells the release's chapter only by the release's checks: its printed verification,
and the reader's command from the release's source that the chapter's first page gives. The authors' texts in the chapter
(docstrings, module titles and docstrings) are shown as the authors', not checked: one can say more
or less than its statement. The engine processes' behaviour on project code: they run the user's
toolchain on the user's files. Phase A's disk use: a step can fill the disk while it runs, a denial
of service. The gate: only the release carries this claim; the gate's proofs stage runs in the
developer's account beside unsandboxed tests, so its PASS is a development check, and the tests the
gate runs run on the developer's build, not on the sealed one. The published site carries no claim
of a release.

The guarantee rests on these, and on nothing else the check could read:

1. **The Lean toolchain** (`lean-toolchain`, each of its files at the digest `scripts/toolchain-pins.txt`
   lists; the first pin trusts the installation it was taken from: its kernel, elaborator, compiler, interpreter, runtime and
   libraries, its parser and the parser tables of its modules, which the scan reads as `lean` does, Lake
   and its answer for each module's source file, and the `.olean` format it writes), and con-leche for
   the second check. The scan's argument also takes from the toolchain that its pure functions perform no
   action beyond writing diagnostics (`dbgTrace`, `panic!`), that `IO.RealWorld` stays opaque, and that
   its parser reads the options and the open namespaces only for quotations (Lean 4.36's `Lean.Parser`).
   With it, outside the repository: the system's C compiler (`/usr/bin/cc`, the clang of the selected
   developer directory) and SDKs (xcrun's for the compiles; for the GUI's link the installed SDK that the
   lakefile chooses), which compile `c/` and link the programs; `/usr/bin/git`, which exports the
   sources and checks the packages' objects (`fsck`); `/usr/bin/python3` (the export, the response
   files, the manifests, the phase-A copy and its removal, the chapter's pages), `/usr/bin/sandbox-exec`,
   `/usr/bin/codesign`, `/usr/bin/hdiutil`, `/usr/bin/iconutil`, `/usr/bin/tiffutil` and every other
   system tool that phases B and C run, each named by its absolute path, and the toolchain's programs,
   the sealed checker and engine and the self-check by their place: the `#tool` lines of
   `scripts/trusted-base.txt` list them. `release-build.sh --selftest` runs a lint over the scripts
   of phases B and C and over `scripts/fetch-packages.sh` (`release-data.py tools`); the scripts it reads are trusted-base files, so what
   the lint accepted is fixed by the trusted-base digest, and a reviewer reads the scripts, not only
   the lint's result. It refuses a start of a program otherwise or of one not listed (no program
   from a variable but a command array assigned once from absolute literals in the same file, a
   toolchain or sealed place, or the program named at the listed argument of a wrapper function),
   and every form outside a closed set. Every command word is read after quote removal (`\eval`,
   `"eval"` and `e\val` are `eval`), at the start of a line, after a separator or keyword, inside
   `$(...)`, after a launcher, and after the pattern of each `case` arm (also on the line of `case`
   and after `;;`). Refused in any quoting: `eval`, `let`, `enable`, `mapfile`, `readarray`, `alias`,
   `hash`, `coproc`, `compgen`, `complete`, `fc`, `bind`, the attributes `-i`, `-n` and `-f` of
   `declare`, `local`, `typeset`, `readonly` and `export`, a `trap` that does not run a function of
   the scripts, `((...))`, `$[...]` and the arithmetic comparisons of `[[`. An assignment in front of
   a command, and each `NAME=` argument of `env`, sets only a name of a closed set
   (`release-data.py` `PREFIX_NAMES`), and no name whose value a shell or a started program runs or
   searches (`BASH_ENV`, `ENV`, `PROMPT_COMMAND`, `SHELLOPTS`, `DYLD_*`, `PYTHON*`, git's own
   variables but a closed few, ...) is set anywhere. In `$((...))`, a command substitution is one
   of a closed set of commands that print digits, and each variable is set only by a decimal
   literal, another arithmetic expansion or such a command, never by `read`, `for` or the
   environment; an array subscript is `@`, `*` or digits. Each tool of the list must be classified
   (a leaf tool, a launcher whose operand is judged as a command of its own by every rule: `env`,
   `sandbox-exec`, `xargs`, `nohup`, ...; or an interpreter). `git` takes only the `-c` values, the
   subcommands and the options the scripts use (`GIT_CONFIG_OK`, `GIT_SUBCOMMANDS`), with `-C` and
   `--version` the only other global options, also through a wrapper function that ends in `"$@"`
   and in a Python list literal (a subcommand that a Python wrapper takes as a starred argument is
   read in review). A shell runs only a trusted script named in the one allowed way
   (`"$here/<name>"`, `scripts/<name>`, `"$root/scripts/<name>"`, `"$sc/<name>"` and the release's
   own checkouts, `<name>` a script the trusted base lists), with no option word (the phase-A
   runner's `-c "$script"` the one exception, every call passing one single-quoted literal to the
   sandbox); every variable such a path starts from (`here`, `root`, `ck`, `dest`, `sc`) is set only
   by assignments of a fixed set (`ANCHOR_FORMS`; `here` and `root` once), never by `read`, `for`,
   `printf -v` or a nameref, and a function given the scripts' folder is given one of its fixed
   words. `python3` runs only with `-I` and `-S` (and `-B`) a trusted script or a here-document
   quoted as `<<'PY'` (not piped into it), whose program is read from its syntax tree. An `awk`
   program is a literal with no `system`, `getline`, `close`, `fflush`, `function`, pipe or output
   redirection, and calls only functions of a closed list; a `sed` program is a literal of a closed
   grammar (addresses, `s` with the flags `g`, `p`, `I` or a number, `d`, `p`, `q`, `=`; no `w`,
   `r`, `e` or `w` flag) with the options `-n`, `-E`, `-e` only; a `.` or `source` names only a
   trusted script. Also refused: a here-document whose tag is not quoted and whose body holds `$(` or
   a backquote, `set -a` and `set -o allexport`, `unset -f` and an `unset` of a function name, a
   function name that only a here-document, quoted text or a self-test defines, a compiler option
   other than `-c`, `-o` and `--version`, `xcrun` starting a program the forms refuse, and the command
   a wrapper function starts held to the same forms; in Python, a shell or `python3` with `-c` and an
   `env` program off the list in a process's list, another name for `os`, `subprocess` or `pty` (an
   alias, a name imported from them), `getattr` on them, and `exec`, `eval`, `compile` and
   `__import__`. The lint refuses the forms it knows. It is a pattern check over the scripts' own
   forms, not a parser of bash or Python: a form it does not know can pass it (for example a variable
   set by `read` or `printf -v` and then exported by a form the lint does not read, a function defined
   after its call or in a branch that never runs, a Python call through `importlib`, `ctypes`,
   `pickle` or `asyncio`, a tool that loads code through its environment or a file, such as git with
   `HOME` in front of it). What a release runs is fixed by the trusted-base digest and by review; the
   lint helps the review. "What the tool check reads", below, lists the forms known to pass it. A
   Python script's process starts are read
   from its syntax tree; the self-tests' bodies and the launch mode
   of `product-check.sh` are not release code and are not read. The seal records the versions of git,
   shasum, Python and xcrun.
2. **The check's own sources and scripts**: `proofs/ProofsCheck.lean`, `proofs/ProofsCheck/` (with the
   closed lists of the scan in `Parse.lean` and the pins in `Pins.lean`), `proofs/lakefile.lean`,
   `proofs/lake-manifest.json`, `proofs/lean-toolchain`, `scripts/proofs-check.sh`,
   `scripts/sealed-build.sh`, `scripts/release-lib.sh`, `scripts/tree-export.py` (the attribute-free
   export), the release scripts that take the sealed binaries (`scripts/release-build.sh`,
   `scripts/bundle-app.sh`, `scripts/identity.sh`, which stamps the identity slot, `scripts/build-manifest.py`,
   `scripts/product-check.sh` (its static mode), `scripts/release-tree.sh`, `scripts/dmg-build.sh` with
   `scripts/dmg-layout.py` and `scripts/dmg-layout-read.py`, `scripts/release-data.py`, which takes
   phase A's output, checks the strings the release reads from the repository, writes `Info.plist` and
   holds the signature policy, and `scripts/proved-pages.py`, which writes the manual's Proved
   Properties chapter from the verdict), `mac/Info.plist` (which must hold exactly the fixed key set of
   `release-data.py`), the sandbox profile `scripts/phase-a.sb`,
   the pin files `scripts/toolchain-pins.txt` and `scripts/dependency-pins.txt`, the record
   `scripts/site-assets.txt` of the manual's style sheets and scripts (read by `release-data.py figures`,
   which no release runs: `docs/design/release-site-assets.md`), `.gitattributes` (the
   export refuses the attributes that would change a file), the root `lakefile.lean` and `lake-manifest.json`
   (Lake runs them to build anything; the root lakefile's libraries decide which file Lake builds each
   module from, and its link arguments are checked by the sealed build), the dependencies' lakefiles and
   manifests as pinned in `scripts/dependency-pins.txt` (Lake runs them too; the sealed build checks them
   before its first `lake` run), and the plants under `tests/fixtures/proofs/` (their metaprograms run
   when the plants are built, in a copy of the sealed directory). `scripts/trusted-base.txt` lists these
   files and, in its header, the untrusted inputs that trusted checks read and what each can weaken;
   `scripts/release-check.sh` prints the ones a branch changed; the release refuses to run when one of
   them in the invoking checkout differs from HEAD's blob, and prints their digest for comparison
   with the reviewed commit's. A reader compares the same digest first (`--trusted-digest <commit>`,
   which also requires the work tree's trusted files to be the commit's when the commit is checked
   out) with the one the release notes give and the bundle's `BUILD-INPUTS.json` holds, before any
   other script of the checkout runs. Equal digests tie the judging scripts to the reviewed list;
   they say nothing of the scripts' correctness or of files outside the list. `--trusted-digest`
   is itself a script of the checkout, so a reader who does not trust the checkout reads
   `trusted_base` first or computes the digest by the plain algorithm (`docs/MAC-APP.md`, "Check
   the proved chapter yourself"). The digest is computed from the commit's objects with no replace
   objects and no grafts; every git call of the release path runs that way, because a replace ref
   (`refs/replace/`) makes another commit, tree or blob stand for the commit's in every command
   that does not turn replace objects off. con-leche runs in the release's proofs
   stage, so it stays in the release's trusted base. Untrusted and confined: phase A's sources
   (`IdeilArt/`, `manual/`, `generator/`, `scripts/release-check.sh`, `scripts/release_check.py`,
   `scripts/docs-build.sh`, `scripts/books-build.sh`, `scripts/generator-build.sh` and what they run):
   they produce data and the generator library, and cannot write the sealed directory, the toolchain
   or the bundle. Outside it too: the product's own source (the walked code, which the check judges
   only by its theorems), and so everything the app does at run time; the app draws no mark and no
   words about the chapter, and the release's claim rests on nothing it shows. Neither
   `scripts/crashpad-off.sh` nor `scripts/home-isolate.sh` runs in or around
   phases B and C: `scripts/bundle-app.sh` sources them only after its assembly, and re-executes
   under `crashpad-off.sh` only on its test paths.
3. **The pinned dependency revisions**: LeAnTeX and PILean at the revisions of the root manifest, taken
   from their git objects (checked by hash), so their working copies, untracked files and build folders
   in the checkout are not read; their sources at those revisions are walked code like IDEiL's.
4. **The building account and its machine**: the account, its home, its toolchain installation and the
   operating system, with the condition that no other process of the account writes the sealed
   directory, the toolchain or the release's output while a release runs. Repository code that ran in
   an earlier, unrelated run and changed the toolchain is found by its pins; repository code of the
   release itself runs before the sealed build, in the sandbox, and cannot write those places; the
   seal's digest is handed from the sealed build to the release in memory (the result file is written
   once, by the sealed build, after its builds have ended), so a manifest changed after the sealed build
   is refused, and the directory is read-only after it.
5. **C code under `c/`** for the bindings on `Pins.externs`, as recorded in `scripts/c-symbols.txt`: what each
   C function computes, that it treats borrowed objects as read-only, and that no C file reaches the state by
   another way (a pasted symbol, a load-time constructor). Reviewed like code, as every C file is; compiled
   in the sealed directory from the tracked sources by the lakefile's rules with the system compiler.
   The product's link names nothing else: the objects and archives of the sealed directory, the
   toolchain's libraries and folders, and the SDK's frameworks and `usr/lib` (`-F`, `-L`, the frameworks
   AppKit, Metal, QuartzCore, IOSurface, ImageIO, CoreGraphics, CoreText, CoreServices, Foundation,
   UniformTypeIdentifiers, WebKit and Cocoa, and `-lobjc`); the sealed build checks every path of each
   product executable's link response file.
6. **The pinned files** include the CAD plugin and the kernel modules in its import graph.
   Each program and plugin has its own import environment. The measurement program sees no
   editor or project code. The command and startup plugin register compiler extensions.
   Their initializers and declarations that modify an environment have separate pins.
   The host pins the installed files and the measuring program. The checker trusts these
   build inputs and the five replacements for evaluating candidates in the compiler,
   `CadView.Cad.evalWith`, `CadView.Cad.evalLoft`, `CadView.Cad.evalBuilt`, `CadView.Cad.evalRecipe` and
   `CadView.Cad.evalMark`. It checks no geometric theorem.
   The rest of the list covers the files on `Pins.metaFiles`, reviewed as code whose text is fixed by its digest:
   `Ideil/Kernel/CheckerPins.lean` and `Ideil/Engine/RuntimePins.lean`, whose term elaborators run while their
   own modules are built (they read the toolchain's libraries and run `/usr/bin/shasum`, and write nothing to
   the environment), with `Ideil/Kernel/BuildHash.lean`, which they import; `Ideil/Core/LineDiff.lean`,
   `Ideil/Project/AutoBlueprintCore.lean`, `Ideil/Engine/Embedded.lean`, `Ideil/Engine/CadAnswer.lean` and
   `EngineMain.lean`, whose unsafe code and replacements run only in the programs (pointer comparisons, `IO`
   code, and the CAD worker's evaluation of an entry point of the CAD view library in an environment that
   only `IO` code makes, so no pure term reaches an action through them); and the bodies of the pinned
   replacements and unsafe declarations (`Pins.digests`). A change of one is a deliberate edit of the pins.
7. **What could not be closed in Lean 4.36**: the `_unsafe_rec` copy of a recursive definition computes that
   definition (the equation lemmas need the elaborator's extensions, which the verdict process does not
   load), and compiled code is the toolchain's compilation of the declarations the check reads (a fresh
   compilation in Lean 4.36 does not give back the stored code: below).

### What the tool check reads

The lint of `release-data.py tools` names each form of its refused plants (`evasions` in its
self-test, among them each form below that is marked refused). The forms below were written as
evasions of it, each a script whose payload ran code under bash 3.2. The ones marked *passes* are
forms it does not know: its self-test keeps each of them in `known_pass` and requires that it pass,
so this table and the lint agree. What a release runs is held by the trusted-base digest and by
review, not by the lint.

| Form | The lint |
|---|---|
| A command substitution (or a backquote) in an unquoted here-document | refused: the here-document is not quoted and holds a command substitution |
| Two here-documents on the line of `python3 -` | refused: not a here-document quoted as `<<'PY'` |
| `BASH_ENV` set by `read`, `printf -v`, `for` or `${BASH_ENV:=…}` under `set -a` | refused: `set -a` |
| `GIT_EXTERNAL_DIFF` set by `read` under `set -a` | refused: `set -a` |
| A function name that only a here-document defines | refused: the program is run without an absolute path |
| A function defined only inside a self-test | refused: the program is run without an absolute path |
| `unset -f` of a function, then a program of its name | refused: `unset` of a function |
| `cc -fplugin=…` | refused: a compiler option the check does not take |
| `xcrun python3 -c …` | refused: `python3 -c` |
| `run` or `sealed_env` starting `bash -c`, `python3 -c`, an awk `system` or a sed `e` | refused: the started command is held to the forms |
| Python: `bash -c` in a process's list; `env` starting a program off the list | refused |
| Python: `__import__`, `exec`, `eval(compile(…))`, `getattr(os, …)` | refused |
| Python: `from subprocess import run`, `from os import execv`, `import subprocess as …`, `import os as …` | refused |
| A relative `scripts/<name>` after a `cd` elsewhere | passes |
| A trusted script appended to through `exec 3>>` and then run | passes |
| A function defined after its call, or in a branch that never runs | passes |
| `HOME=…` in front of git (git reads its configuration file there) | passes |
| Python: `asyncio.create_subprocess_shell`, `ctypes.CDLL(None).system`, `ctypes.CDLL(<library>)` | passes |
| Python: git's options in a starred list (`[git, *a, …]`) | passes |
| Python: `importlib.import_module("subprocess")`, `pickle.loads`, `sys.path` changed, then an import | passes |
| Python: `open(<trusted script>, "a")`, then the script run | passes |

## Known limits

1. **A theorem is about the logical value of a definition.** The app runs it compiled. The compiled-code trust
   that remains:
   - the toolchain as shipped: the compiler, the runtime, and core Lean's own replacements (native
     implementations of strings and arrays, its `csimp` lemmas, its `implemented_by` and `extern`
     declarations). That they agree with the definitions is Lean's promise, not a theorem of this package;
     `LeanTests/EditDiff.lean` tests the editor's path through them;
   - the compiler's own forms in the walked code: the constructor index (`compilerCtorIdx`, recognised exactly)
     and the `_unsafe_rec` copy of a recursive definition, which the elaborator makes from the definition's
     equations and the compiler compiles in its place. The check holds the copy to the elaborator's form (a
     `partial` definition of the module and type that names no unsafe constant and recurses, beside a
     recursive or `partial` definition), not to the equations: the equation lemmas (`f.eq_def`) are made on
     demand by the elaborator, which needs the elaborator's extensions loaded, and the verdict process loads
     none (without them Lean 4.36 made 5 of the product's 67 unfolding lemmas). A copy that computes another
     safe function than its definition is refused nowhere; it can hold no unsafe code;
   - the listed replacements (`allowedReplacements`, each with its reason above, both sides pinned by
     digest) and the two listed unsafe declarations (`Pins.unsafeDecls`); no theorem reaches one;
   - C code bound by `extern` to an `opaque` (limit 2): every binding is on `Pins.externs` and names a function
     defined under `c/`; a statement over it holds for any function the C code computes, and that it computes
     one, and treats its borrowed objects as read-only, is the trust in C;
   - code handed to the compiler without a kernel declaration: an IR or LCNF declaration (the compiled form a
     module keeps for inlining), or an attribute entry that a metaprogram sets while its module compiles and
     removes before the module is written. Writing one needs code that runs while the module is built: the
     source scan refuses such code outside the pinned files, and the verdict refuses a declaration that names
     the compiler's tables or an environment writer. The compiled code itself is not compared with a fresh
     compilation (see "Alternatives considered"), so the pinned files' build-time code is trusted;
   - the build itself: code of the walked modules runs while they are built only as the source scan allows (the
     pinned files; `IO.mkRef` initializers and `#guard`, which evaluate pure terms that perform no action:
     "Why an allowed file runs no walked code at build time"), the checker is built before any of it and run
     from a copy outside the build folders, checked by digest, and the verdict process runs none of it. A
     pinned file's code (the two term elaborators and what they import) runs with the rights of the build and
     is trusted as reviewed code. No other code runs in the sealed directory, so the objects the product links
     are the compilation of the declarations the check read;
   - `@[inline]`, `@[macro_inline]` and `@[specialize]`, which change how a definition is compiled, not what a
     terminating pure definition computes, and are not refused.
2. **C code is a model read off the source.** The theorems about the packed words prove the decoder against the
   model, not the C.
3. **`IO` statements trust the system calls.** They hold for whatever the calls return; a disk that changes
   between a check and a read (a link swapped in) is not modelled, and the docstrings say so.
4. **The second check takes the imported IDEiL modules as checked.** They are compiled by the same toolchain
   and their constants are not exported by the gate.
5. **Not everything is provable as written.** Code with `while` loops or `partial` definitions is opaque or
   costly to proofs (`Ideil.Core.Url.percentDecode` is a `while` loop; `IO` code that loops over directory
   listings or a path's ancestors is not stated). `docs/STYLE.md` "Pure code" asks new code to avoid them; old
   code is changed when a proof needs it.
6. **A theorem's docstring says where the property stops**, and some stop early: the split views' path
   independence is proved only for a proportional split view with every proportion saved and one not 0
   (`layout_layout_proportional`), and sash drags and the rule that a window resize changes only the High view
   are tested by property tests (`LeanTests/SplitView.lean`), not proved; the
   colour module's gamut mapping, a statement about `Float` comparisons, is not proved.
7. **The caches' rules read the elaborated declarations.** Every declaration of the environments of the GUI's
   two builds is read, whatever made it: a macro, an `elab`, a metaprogram, a name past `private` (a
   metaprogram's `mkConst` of the private name; Lean 4 has no `open private`), `unsafe` and `partial` code, the
   target of an `implemented_by`, a declaration tagged as generated. Each is planted (`RefElsewhere`,
   `RefMeta`, `TaggedHolder`, `HomeExtras`). The side tables the check reads, and what it does about a
   metaprogram that writes them:
   - the attributes the compiler reads (`implemented_by`, `extern`, `export`, `init`, `builtin_init`, `csimp`):
     read from each module's own entries; an entry for another module's declaration is a fault
     (`compiledFaults`), and each is either refused or an edge of rule 1;
   - each module's list of the constants it declares (the `.olean` module data): written by Lean when the
     module is written, and the only source of "the declarations of a module"; a constant a metaprogram
     declares under another module's private prefix belongs to the module that declared it (`RefMoved`);
   - the `_unsafe_rec` name, which the compiler itself reads: the check follows the compiler's rule;
   - the compiler's tables of auxiliary recursors, `noConfusion` and projections: an entry is the
     elaborator's form or a fault (`tableFaults`). The arity a `noConfusion` entry gives is not recomputed;
     the sparse `casesOn` table is private to Lean and is not read (its entries are on the matchers Lean
     makes, which the closed lists name in the two guarded modules); the matcher table only decides how a
     matcher's value is inlined, so it changes no value;
   - nothing else: no rule skips a declaration for a tag or an entry of these tables (the chapter's docstring
     checks read instances and declaration ranges, which decide what is listed, not what is allowed).

   What the rules do not read:
   - C code, except a text scan of `c/` for the reference's compiled symbol: C code that reached the
     reference another way (a symbol whose name is pasted from pieces by the preprocessor, an address
     computed at run time, a constructor function that runs at load without any binding) is not found. Every
     `extern` binds a function defined under `c/` (`Pins.externs`, `scripts/c-symbols.txt`), so the C code that
     Lean code outside the toolchain calls is all under `c/`, read in review like code;
   - the compiler's tables (limit 1): an IR or LCNF declaration a metaprogram writes, and an attribute entry
     set and removed while a module compiles, are refused only through the code that would write them (the
     source scan, the environment writers);
   - values forged by unsafe code far from the state: rule 9 and rule 11 refuse a cast that names the state or
     a type that holds one, and any unsafe code that names them, but an operation whose number or string is
     cast from another object (`unsafeCast () : Nat`) far from the state is not refused. The theorems hold for
     every operation, and the rules hold for values that are what their types say;
   - test code: `LeanTests` builds states directly and calls the operations of `State`; no program root may
     import it, it is not walked, and it is never built in the sealed directory;
   - a module in the build that no program root imports: it is not in any program, so it changes no compiled
     code that runs;
   - what reads the reference's view beyond the frame's one write. `IdeilProofs.Gui.Lower.frame_bytes` and
     `valid_of_gen_lt` hold for whatever view is passed to the store, and `run_touchAll_view` proves that the
     write between the read and the hand-off keeps the view. Nothing proves that `Native.sendFrame` reads the
     view once and writes only that between, that no other thread writes the caches, or that the view names
     only live textures. The GUI suites and the goldens test these.

   A read's continuation is read syntactically, so a read that renames the state (`let t := s`) or passes it
   to a helper of its own is refused even when the helper only projects the view; such a reader is written
   with the projections in place.
