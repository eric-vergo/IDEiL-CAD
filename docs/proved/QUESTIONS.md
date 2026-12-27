# Questions for a reviewer

Each question is meant to be acted on: a sequence to find, a function to read, a site to build. Where a
starting point is known it is given. Answers that say "no, and here is why" are as useful as counterexamples.
Questions 25 to 27 are about these documents themselves.

## The editor's marks

**Q1.** Find a sequence of user actions after which a tab shows the double tick `✓✓` for text that the second
checker never saw. Starting points: an engine report is stamped with the generation the bridge *last handed to
the engine* (`EngineUpdate.gen` = `Local.sentGen`), which moves when an operation starts; the operation epoch
moves when it ends (`runOp` in `Ideil/UI/EngineBridge/Ops.lean`); a re-check's answer is taken as a verdict only
when the epoch is the one it started at, no operation is in flight, and the generation is the one recorded when
the re-check started (`Local.checkRunGen?`; `Ideil/UI/EngineBridge/Poll.lean`, the `checkAnswer` branch). No tab
keeps a verdict: the tab compares the row the board holds for its path and identity with its own generation
(`State.verdictOf`), and the board is made from the engines' records (`Guard.lean`, `publish`). Is there
another answer that is matched by the epoch alone and can lead to a positive mark (the inputs' answer,
`takeInputs`; the declaration statuses merged with the checker's verdict, `mergeKernel`, whose dashes the UI
keeps for the declarations above the first changed line, never its tick)? Try: an edit and a save
landing between the export and the verdict; two tabs of one file, in one editor group or in both (the engine
holds the text of one of them; `State.mapAllDocs` only maps tabs, and the second tab should say `?`); Save As;
a reload from disk with the same bytes; Restart Engine while a re-check runs; a hidden tab returning to its
kept engine (`restoreDoc`).

**Q2.** Find a sequence after which a tab shows any positive mark (the double tick, or the dash that says only
"no errors or warnings reported") while the engine's last stated finish was of a different text, or while its
worker is dead. The supervised engine keeps its own `finished` field (`Ideil/Engine/Supervised.lean`, the supervisor's
`State.finished`) only when the worker's push names the version this side *last gave it* (`handleMsg`): is
`current` always updated before the mutation is sent, and is a push for version `v` that arrives after
`update v+1` was queued but before `mutate` ran possible? (Only the followed tab can show a positive mark at
all, `State.follows`; the question is about that tab.)

**Q2b.** The bridge learns that a text is finished from the end of "busy", and reads the diagnostics then;
between such moments it reads them every 500 ms (`Config.idlePollMs`). A poll that is not busy at another
operation epoch than the last such poll counts as an end of "busy" too (`Local.idleEpoch?`). Is there another
way for the engine item to say `ready` at a generation whose diagnostics were not read: a worker replaced by
its watchdog (`staleUntilIdle`, the engine's run number), a restart, a return to a kept engine whose text was
handed to it while the tab was hidden (`sendHidden`; its record is emptied and the tab shows `Δ`, `unread`,
until the engine says something of the text)?

**Q2c.** The gutter withholds the tick and the dash unless the shown tab is the followed one and its
engine item is `ready` for the current generation, and unless the engine confirmed the tab's present visit
(`DocVerdict.confirmsStatuses`); a document for which no engine item was reported at all shows none of them
(`Ideil/UI/Chrome.lean` `declMark`, the `none` case of the engine item; `LeanTests/VerdictCurrency.lean`
`gutter`, `LeanTests/VerdictOracle.lean` `noEngineItem`). Can a document carry declaration statuses with an
`accomplished` state while it has no engine item (a restore, a tab moved between editor groups, a recovery
copy), and does any mark then stand beside its text? Is there a state in which the dash that a declaration above
an edit keeps (`EditorDoc.declFresh`) says more than "the engine elaborated this declaration in this run and the
text up to it is the same"?

**Q3.** Does `Engine.EngineStatus.finished` have any producer other than a live worker for the current version
(supervised), the reporter of the current generation (embedded) and the live server's answer for the current
version (external)? Search every construction of `EngineStatus` and every write of `finished`, including test
hooks and stand-ins reachable from the product build.

**Q4.** The re-check exports the environment from the engine's own process, where the project's macros,
elaborators and `run_cmd`s run. Can a file arrange for the export to differ from what it elaborated (for
example a `run_cmd` that replaces a constant after the forged one was added, or an `initialize` in an
imported module that changes what `LeanExport` writes), so that con-leche accepts and the tab shows `✓✓`?
Would a fresh `lake build` of the same module produce a different environment from the one the engine exported?

**Q5.** Find a state in which the status bar's check item (`check: con-leche ✓ N`,
`Ideil/UI/View/StatusBar.lean` `checkShown`), the tick beside a declaration (`Ideil/UI/Chrome.lean`
`declMark`) and the tab's mark disagree about a second checker's acceptance. The tab's double tick and the bar's `✓` read one
function (`EditorDoc.recheckAccepted`; `MARKS.md`, "The rule of the tick"), the tick beside a declaration its weaker
form for the judged part (`EditorDoc.judgedAccepted`), and `LeanTests/VerdictCurrency.lean`
holds them to agree over a list of states (the status bar and the gutter are of the followed tab; every
other tab shows `·`): is a state missing from that list in which one of them shows the acceptance and
another does not? (A tab with a warning elsewhere in the file shows the warning count while a clean
declaration keeps its tick: the acceptance is of the file, and the tab reports the warning first.)

**Q6.** The state without a second checker says "Lean's elaborator reported no errors or warnings for this
text; not checked by a second checker: WHY" and is drawn as a dash. Is that true in every state that produces
`TabCheck.elaborated` on every engine route (`VOCABULARY.md`, the route table)? Does the dash read as neutral to you, or as "nothing happened"?

**Q7.** con-leche's exit status 3 means "no answer" (its fuel ran out, a usage or parse error) and is shown as
`K-` with "con-leche gave no answer: WHY", never as `K✗` (`Ideil/Kernel/Verify.lean` `judge`, `noAnswerWords`;
`MATRIX.md` row X11); a rejection needs exit status 1 and a line starting `invalid:`, and an acceptance needs
exit status 0, "accepted N declarations" with N at least the declarations written, counted as con-leche counts them, and an export read back
complete. Find an output of the checker, or a file whose export, that turns one of the three into another: a
no-answer read as a rejection (a wrong red mark), a rejection read as no answer, or a partial run read as an
acceptance (a wrong tick). Is the line `invalid:` possible in a declaration's own name or message in a way that
changes the reading?

**Q7b.** con-leche's export leaves out `unsafe` constants, `partial` definitions' bodies and `example`s, and
IDEiL shows what it left out as `∅` beside the declaration and `K∅` on the tab, never a tick (`MARKS.md`, "The
rule of the judged part"; `Ideil/Engine/Embedded/Status.lean` `unjudgedOf`, `scopeOf`). Find a file in which a
constant of the environment that Lean's kernel checked, or that no one checked, is neither in the export nor
counted as an item, so that the double tick stands over it. Try the commands that add constants without being
declarations (`notation`, `macro`, `elab`, `initialize`, `run_cmd`, `#eval`), `open … in` and `set_option … in`
around a declaration or an `example`, `mutual` blocks with a `partial` member, an `instance` without a name, a
structural or well-founded definition whose compiler copy `X._unsafe_rec` is left out (judged through `X`, not
counted), and `@[implemented_by f] def g`. Examples are found in Lean's information trees, not in the text
(`foundOf`), so the routes known to hide one remove the record: information trees switched off around it,
the information state or the elaborator's saved state emptied, replaced or put back, `elabCommandTopLevel`
after it, `addDecl` with the environment put back. Is there a route that elaborates an `example` and leaves its constant out of the environment while
keeping every record the tree would show, or one that uses none of the four?

**Q7c.** Two judgements of the not-judged rule are open. A `partial def`'s opaque constant is judged (it is in
the export) while its body is not: should the declaration still be marked `∅`, as it is now, or is the
constant's acceptance worth a tick? And `@[implemented_by f] def g` is judged through `g`'s own definition, while
`f` is a separate declaration that may be `unsafe` and so not judged: should `g` lose its tick because the code
that runs is `f`? Which reading would a reader of the tick expect (`OPEN-CHOICES.md`, item 12)?

**Q8.** Imports are identified by modification time and size (`Engine.inputs`). Rebuild an import so that its
`.olean` changes but keeps both (same size; `touch -r`; a rebuild within the file system's time resolution).
Does any tab keep `✓✓`? Is the rule "a file written while or after the import ran counts as changed" correct
at the clock's resolution?

**Q9.** A hidden tab shows no positive mark, only the dim dot `·` (`State.verdictOf`). Its kept engine is asked
about its imports only after a build IDEiL ran (`askInputs`), never in the periodic 2 s round, and its record is
read again at the first poll one second after the last such reading (`hiddenHoldMs`). After an import it uses
was rebuilt in a terminal, how long can a hidden tab keep saying `·`, and can anything be drawn for it, or for
the tab at the moment it is shown, before its engine has answered about its imports at that visit? Is the bound
stated (`MARKS.md`, the bounds table) or tested anywhere?

**Q10.** On the external engine (a project on 4.34.1, plain `lean --server`), rebuild an import in a terminal.
How long does the tab keep its dash (`–`), and does anything on screen tell the user that imports are not watched
on this route?

**Q11.** On route `missing` (a project whose toolchain is not installed) IDEiL checks the file with its own Lean
outside the project, and a clean result shows `L?` (`VOCABULARY.md`, the route table). Is there a project on
that route, or on `plain` or `beam` with its dependencies missing, where the warning that makes the check
`noProject` is absent, so that a file checked by IDEiL's own Lean outside its project shows the dash?

**Q12.** The checker program is read once, its bytes are compared with the size and SHA-256 IDEiL's build
recorded (`Ideil/Kernel/Verify.lean` `pinMismatch?`), and those same bytes are run from a private folder of mode
0700 (`stageChecker`). Can a different program get a verdict counted: a program replaced between the read and
the write of the copy (a process of the same user can replace the copy between its write and its start; that
window is stated in `docs/SECURITY.md`), a replacement that keeps the size, a `LEAN_SYSROOT` that points at
another folder?

## The trust gate

**Q13.** Can a trust decision obtained for folder A be used to start a process in folder B? `Permit e` carries a
`subject` string, but `Permit.spawn` and `Permit.run` (`Ideil/Rt/Permit.lean`) do not compare it with the
`SpawnArgs` they are given (`cwd`, arguments, environment). Check every `Permit.ask` call site: is the path asked
about always the folder whose code the process will run, and is a permit ever kept and reused for a later start?

**Q14.** Can code outside `Ideil.Rt.Permit` obtain a `Permit` without `Permit.ask`: through
`Permit.ofInvocation` outside the engine program's root module, `unsafeCast`, an instance that provides a
default value, anonymous-constructor or structure-instance syntax against the private constructor, or a
`Permit` stored and returned by a helper? For each, does the reach gate (`lake exe ideil-reach check`, its
`mint` class in `LeanTests/Reach/Rules.lean`) or the compiler refuse it? `lake exe ideil-reach try F.lean`
reports what the gate says of a file compiled against the built tree.

**Q15.** Is the trust decision always installed before the first start site can run, in every executable
(`ideil`, `ideil-gui`, `ideil-engine`, the test mains)? It is installed by an `initialize` in
`Ideil/Project/Trust.lean`; what does a process that never imports that module do, and is that fail-closed
(`Permit.notInstalled`)?

## The generated site

**Q16.** Build a project whose site says "Lean statement proved" where `lake comparator` would reject it, other
than by the kernel-off forgery of `MATRIX.md` rows M10, M12 and M13 (in the solution, in a dependency, behind a
second file of the solution module's name), which the site's kernel replay rejects or refuses. The replay loads
the `.olean` files the project's build wrote, in a worker process, exports the judged theorem and the nodes'
declarations with every constant they depend on, and has `con-leche` and `con-ron` each check the export from
their own built-in prelude, both having to accept; an export identical, byte for byte, to one both accepted is not checked again
(`SITES.md`, "The kernel replay"). Can you get "proved" past it: through the export (the generator writes it
and nothing reads it back), through the record, through a constant the theorem does not depend on but its
meaning does, through the worker, through the checker programs (`SITES.md`: the project toolchain's, not
pinned), through a declaration in the file that generates the site? Other starting points in
`fork:src/VersoBlueprint/Stats/Comparator.lean`: a compiled challenge older than its source with an edit inside a
statement (`matchesSource` compares only name ranges); a challenge import compiled against another version of a
module; `definition_names` holes; private names; `env.header.isModule` choosing `exported` over `complete`; a
solution whose module is in the import closure under another name.

**Q17.** "Lean complete" counts a node resting on a project axiom or on compiled code (`SITES.md`, counts),
while its mark is `⚠` and the counts are grey with the reason (`MATRIX.md` row M5). Would a reader of "Lean
complete: 32 of 32 theorems" be misled on such a project? Build one and read the Stats page as a newcomer would.

**Q18.** Without `theorem_names`, the judged theorems are the challenge's *authored* theorems (`isAuthored`: has a
declaration range, not an internal name). Can a challenge state a theorem that is not judged at all, so that the
headline shows "Lean statement proved" for the others and says nothing about it?

**Q19.** Can a node get `✓` on a site while its Lean code depends on `sorry` or an extra axiom through something
the inspection could not read (`fork:src/VersoBlueprint/SorryAnalysis.lean` `inspectSorryDependencies` is
meant to say "needs a look" then), given that the replay also walks the terms for axioms
(`fork:src/VersoBlueprint/Stats/RunReplay.lean` `restingAxioms`)?

**Q20.** Is there a display a careful mathematician could read as claiming that the Lean statement equals the
paper's theorem? Look in particular at the headline card of a project with an author's claim ("Author's claim",
"Theorem 2.2 … of [title]", next to "Lean statement proved"; `m6-fc-headline.png`), the node view, the front
page, and the site's title and description.

**Q21.** Can `informal-claims.json` make the page show more than text: markup, a link other than a web address,
a claim shown under a different declaration than the one it names, an attestation rendered as anything but a
person's statement? The renderer is `fork:src/VersoBlueprint/ClaimView.lean`; the fixture with a hostile
statement is matrix row M9.

## Figures

**Q22.** `figure_proves sineFigure thm` accepts any proved, axiom-clean theorem whose statement names the
constant `sineFigure` (`pilean:PILean/Trust/Attr.lean` `figureTheoremProblem?`, `statementNamesFigure`). Its own
docstring says a statement such as `sineFigure = sineFigure` passes. Is a theorem line under a figure on a site
then an overclaim, and what would a better tie check?

**Q23.** Is the sine figure's theorem true to its title ("The sine from 97 exact samples") and its docstring?
Read `sineFigure_spec` (`FIGURES.md`): the samples are of the Taylor polynomial; the bound is on the exact
polyline, not on the drawn pixels. Is the figure, as drawn, within what a reader of the title would assume?

**Q24.** The rule reduces `let`s, `have`s and beta-redexes before it looks for the figure's name, and unfolds
nothing (`ruleStatement`). Can a statement name the figure only in a part the proof never needs (an unused
hypothesis, a disjunct, a binder that is discarded after reduction is not applied), so that it passes while
saying nothing about the figure?

## These documents

**Q25.** Which claims in these documents are read from code and were not run? (Several are marked; find the
ones that are not.) Pick three and run them.

**Q26.** The rows of `MATRIX.md` list sentences present and a short list of forbidden ones absent. Find a
sentence on any page of the generated sites (front page, chapter pages, graph legend, Blueprint Summary, Stats)
that says more than is true and is on no list.

**Q27.** The editor pictures come from the test build (the product honours no test hook; `README.md`) and the
site pictures from sites generated by the test build's engine program with the generator library IDEiL ships.
Is any mark different in the product bundle? Is there anything the limits in `MARKS.md` leave out that you
would have wanted checked before relying on these documents?
