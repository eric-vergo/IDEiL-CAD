# What "proved" means, and the marks that say it

Every display in IDEiL that says or implies "checked", "accepted" or "proved" follows one rule: **a mark says
what was looked at, by what, and nothing more; a positive mark is a positive statement from a running checker
about the exact text and inputs it is shown for, never an inference from the absence of bad news.** This note
describes how the editor keeps that rule: the vocabulary of checks, which statement of which checker each mark
needs, how a verdict is tied to one version of a file's text and one set of build products, and how the marks
are drawn on tabs, in the gutter and in the status bar.

The code lives in:

- `Ideil/UI/EngineReport.lean`: the engine and re-check items as data (`EngineRun`, `CheckRun`), the per-document record of them (`DocVerdict`) and the rule of the tick
  (`DocVerdict.recheckAccepted`).
- `Ideil/UI/State/TabCheck.lean`: a tab's check state (`TabCheck`) and the function that decides it
  (`State.tabCheck?`, `State.kernelOf`, `State.checkOf`).
- `Ideil/UI/EngineBridge/Poll.lean`, `Ideil/UI/EngineBridge/Kernel.lean`: the bridge that turns engine answers
  into those items and decides when an answer is a verdict on the current text.
- `Ideil/Engine/Embedded/Status.lean`, `Ideil/UI/DeclStatus.lean`: the per-declaration status and its kernel
  verdict.
- `Ideil/UI/Chrome.lean`, `Ideil/UI/PxGutter.lean`, `Ideil/UI/PxTabs.lean`, `Ideil/UI/View/StatusBar.lean`,
  `Ideil/UI/RunMouse.lean`: the glyphs, colours and words.

The user's version is the manual page `manual/Manual/Guide/Marks.lean` ("What IDEiL's Marks Mean and Do Not
Mean"); the words beside a number of `#cad` are in `manual/Manual/Guide/Cad.lean` ("The Words Beside a Number").
The review packet `docs/proved/VOCABULARY.md` (the kinds of check, route by route) and
`docs/proved/MARKS.md` (every editor mark with its exact condition) give the full tables; this note gives the
design and the reasons, and points to them rather than repeating every row. The second checker itself is
described in `second-checker.md`, the generated site's replay in `site-kernel-replay.md`.

## The problem

IDEiL is read by people who use proof assistants to judge mathematics, some of it produced by machines. A mark
that overstates what was established is the worst defect the product can have. Three kinds of overstatement
have to be excluded by construction:

1. **A stronger word for a weaker check.** Lean's elaborator reporting no errors is not a kernel's acceptance;
   a checker's exit status without its statement of what it accepted is not an acceptance; equal printed types
   are not equal terms. Each needs its own word.
2. **A verdict about another text.** The engine's answers arrive asynchronously. An answer about the text
   before an edit, an Undo, a reload from disk or a restart must never be shown as a verdict on the text the tab
   holds now.
3. **A verdict inferred from silence.** An engine that is merely not busy (a worker whose output ended, one
   just started) has stated nothing. A build product that changed on disk after the check makes the check
   describe other inputs. Neither may keep or produce a positive mark.

## The vocabulary

Seven things can be established about a Lean declaration or a project, plus one fact that qualifies all of
them (which build). Each has one word in the product, and no display uses the word of a stronger one.

| # | Claim | Established by (in IDEiL) | Word |
|---|---|---|---|
| 1 | Elaborated without errors | the engine's diagnostics for the current text | "no errors", the engine item's `idle`, the dash `–` |
| 2 | Accepted by Lean's kernel while elaborated | Lean's kernel inside the elaborating process; not a per-declaration fact IDEiL knows | no word: IDEiL shows nothing of its own for it |
| 3 | Accepted by a second checker | the re-check on save (con-leche on an export of the file and everything it uses, `Ideil.Kernel.Verify.judge`) | `✓✓`, "accepted by a second checker", `check: con-leche ✓ N` |
| 4 | Free of `sorry` | `Lean.collectAxioms` with the `sorry` warning | "contains sorry", "no sorry" |
| 5 | Which axioms | `Lean.collectAxioms`, classed by name | the axioms by name and class |
| 6 | Same Lean statement as a Comparator challenge | the generated site's headline with a kernel replay; the editor's audit compares printed types only | "Lean statement proved" (site), "Printed statements match" (editor) |
| 7 | The Lean statement says what the informal one says | nothing in IDEiL | the sentence "No tool has checked …" |

What each claim trusts and how it can be wrong is set out row by row in `docs/proved/VOCABULARY.md`. Two
points shape the editor's design:

- **Lean's kernel is on, and claims nothing.** A file can keep a declaration from the kernel
  (`set_option debug.skipKernelTC true`, then `Lean.addDecl`); IDEiL does not know, per declaration, whether
  the kernel saw it. So no mark, no status item and no hover says "accepted by Lean's kernel". Only con-leche's
  acceptance after the fact (row 3) gives a positive mark.
- **An acceptance is con-leche's statement, read whole.** Exit 0 counts only with con-leche's line "accepted N
  declarations" and N at least the declarations IDEiL wrote and read back, counted as con-leche counts them, all of the file's own judged
  constants among them; exit 1 is a rejection only with its rejection wording; exit 3 is "no answer"
  (`second-checker.md`, "The re-check").

Which build: every report is about one toolchain and one set of dependency revisions. A site generated from a
port reports on the port, and the Project Stats page says so (`docs/proved/SITES.md`, "Counts").

The axiom classes are read from the axiom's name (`Ideil.Project.AutoBlueprintCore.axiomClass` for the data
IDEiL hands the site generator): *standard* (`propext`, `Classical.choice`, `Quot.sound`), *sorry*
(`sorryAx`), *compiler-trusted* (a name with a `_native` component, the axiom that `native_decide` and
`bv_decide` add on Lean 4.35 for each use), and *other*. A project axiom whose name has a `_native` component is
mislabelled as compiled code; it is still flagged.

## Which mark needs which statement

| Mark | Needs, all of |
|---|---|
| `✓✓` on a tab (the only tick; success colour) | the engine **stated finished** this tab's current text generation; the build products it imported **confirmed** unchanged at this operation epoch; the file was elaborated with the **project's settings**; no errors and no warnings; nothing pending; the buffer **saved**; and the re-check's verdict **for this generation** is `accepted` |
| `–` on a tab (a dash, dim) | as `✓✓` up to the re-check; no acceptance by con-leche of this text (unsaved, re-check off, no checker on this route, not run yet, text changed since) |
| `K-` on a tab (warning colour) | as `✓✓` up to the re-check, and the re-check gave no verdict: con-leche declined, gave no answer, or the run ended without one |
| `✓✓` (or `✓` in a narrow column) beside a declaration | the rule of the tick below holds of the document, the declaration statuses are those of the engine's present run on this generation, and the declaration has constants |
| `–` beside a declaration (dim) | Lean's "goals accomplished" message and no second checker's acceptance |
| `check: con-leche ✓ N` (status bar) | the rule of the tick below holds of the document and the file has no errors (else `check: - (unsaved)`, `check: - (text changed)`, `check: - (not confirmed)` or `partial`) |

### The rule of the tick

One function decides whether a second checker's acceptance may be shown for a document,
`DocVerdict.recheckAccepted` (`EditorDoc.recheckAccepted` for a tab), and every display of the acceptance
reads it: the tab's double tick (`State.tabCheck?` through `DocVerdict.checkAccepts`), the tick beside a
declaration and the words of a press on it (`EditorDoc.declKernel`, `Chrome.declShown`), and the status
bar's check item with the hovers and menus that quote it (`checkShown`). It holds exactly when all of
these do:

1. the engine item kept with the document is `ready` **for the text's current generation**: a running
   engine stated that it finished this text, with its inputs confirmed and the project's settings;
2. no line of a check in progress is set for the document;
3. the buffer is saved;
4. the re-check item kept with the document is `accepted` **for that same generation**. The item is one
   value: a re-check that is asked for or runs makes it `pending` or `running`, so an acceptance here is
   one that no re-check of this text is pending or in flight behind.

The tick beside a declaration needs two more things, both about the declaration statuses it is drawn
from: they are those of the engine run the finished check was reported in and of this generation
(`EditorDoc.declCurrent`), and the declaration has constants. The bridge numbers the engine's runs
(`EngineUpdate.run`: the operation epoch plus the workers the engine replaced by itself; a restart, an edit
handed over, a tab switch and a replaced worker each begin another run). Every report carries the number;
the document keeps the one its engine item came with (`DocVerdict.run`), and statuses carry the run they
were asked in (`UIDeclStatuses.run?`) with the generation the engine then held, stamped only for an
answer the bridge took with no operation ended or in flight since the question. Statuses of a run before
stay on screen (errors, `sorry`, the dash), and nothing positive is drawn from them. The bridge's own
merge of the re-check into the statuses (`UIKernelState.verified`) is not an acceptance by itself: a
rejection and a run in flight are shown as merged, an acceptance only under the rule. A worker the
engine replaces by itself imports again, so the bridge forgets the re-check's verdict and the
statuses of the worker before, as after a restart ("An engine that is gone says nothing", below).

Why the statuses need a run of their own: a document's statuses are replaced only when the next ones
arrive, and they arrive on their own schedule. An engine that starts again on changed imports can report
its finished check before its statuses; a gutter that read the merged state behind the engine item alone
would then show the acceptance of the run before beside a declaration the new run found an error in. The
order (the answer about the inputs before the answer about the statuses) is rare on an idle machine and
common on a loaded one. `forcedRestart` in the oracle forces it.

`State.checkOf` decides the tab's state from the diagnostics and what the re-check says (`KernelSays`), first
match wins: errors, the re-check's rejection, warnings, a verdict still to come, no verdict (declined, no
answer, ended without one), `passed`, `elaborated`. `State.kernelOf` builds `KernelSays` from the document's
kept re-check item: a verdict of another generation is never an acceptance, and its rejection, decline or
failure says "(of an earlier version; it runs again after a save or an engine restart)"; an unsaved buffer has
no acceptance at all. The complete table of tab states, with every hover text, is `docs/proved/MARKS.md`, "Tab
marks".

A file elaborated without its project's settings (Lake gave no answer for it) is `L?` and shows no dash and no
tick anywhere, also when a second checker accepted it; its errors are still shown (`TabCheck.noProject`).

## How a verdict stays current

A positive mark is a statement about one version of the text and one set of inputs, made by an engine that
still serves the tab. It is derived from that engine's own record each time it is drawn ("The verdict lives
with the engine"); the other mechanisms decide when a statement is made and when it is taken back.

### The engine says "finished"

`Ideil.Engine.EngineStatus.finished : Option Nat` is the document version the engine states as finished. It is
said by the running engine about the version it was last given, never inferred from `busy = false`:

- the embedded engine sets it when the reporter of the current generation walked the whole tree of that
  version without failure (`Ideil/Engine/Embedded.lean`);
- the supervised engine keeps what its live worker pushed for the version it was last given, and clears it on
  every edit sent, every start, kill and end of the worker (`Ideil/Engine/Supervised.lean`);
- the external engine derives it from the server's progress or answer for the current version
  (`Ideil/Engine/External.lean`).

The bridge reports `EngineRun.ready` only on it, with the inputs confirmed, no op in flight, nothing waiting to
be sent, not stalled, and no replaced worker's diagnostics on screen (`Local.staleUntilIdle`). A silent engine is
`busy`. The automatic restart of a dead worker is armed again only by a stated finish (`Local.armed`), so a
worker that dies on every start is restarted once and then shown stopped.

### The report names the text

Every open tab carries a generation counter, `EditorDoc.editGen`, moved by the one function that changes a
tab's lines, `EditorDoc.withText` (`Ideil/UI/State/Doc.lean`): an edit, Undo, Redo, a reload from disk, a
restored recovery copy and Replace in Files all go through it. A generation only grows within a tab's life; a
tab closed and opened again is a new tab at generation 0 with no kept verdict.

The bridge stamps each report with the generation it last handed the engine (`EngineUpdate.gen`).
`DocVerdict.record` keeps an item that asserts something of one version (`ready`, a re-check's verdict) only
with the generation the report names; without one it is dropped, never stamped with whatever the
text is when the report arrives. Items that assert nothing of a version (busy, stopped, pending, off) take the
current generation.

The generation the bridge reports (`Local.sentGen`) moves when an op starts; the op epoch moves when it ends,
and when the engine is found in another run of its own (below).
The epoch counts the ops on the shown document and its engine (an edit sent, a restart, a tab switch): the op
that hands the kept engine of a hidden tab its text of a new generation (`sendHidden`) leaves it, so the shown
document's re-check verdict stays in its gutter as it stays on its tab. So
an answer that asserts something of a version is accepted only when the epoch is the one it started at, no op
is in flight, no edit waits to be sent, no tab switch is under way, and the generation is the one recorded when
the question started (`Local.checkRunGen?`). Otherwise the check item says `pending` when
a save owes another re-check and `check: -` when none was made of this version. A poll that finds the engine
not busy at another epoch than the last such poll, with no busy poll between, is treated as the end of a busy
stretch and reads the diagnostics in the same poll (`Local.idleEpoch?`), so an edit handed over and finished
between two reads of the status is never reported as checked with the diagnostics of the text before it.

### The inputs are confirmed

The engine lists the files its header's import read, outside the toolchain's own library, with
modification time and size as they were when imported (`Engine.inputs`, one `stat` per file in the engine's
process; `Engine.InputsState`). For each module these are the parts Lean 4.36's `importModules` reads
(`Embedded.importParts`, from `readModuleDataPartsOfMod` and `readIRPartsOfMod` of `Lean.Environment`): the
`.olean`; for a `module` file the `.olean.server` and `.olean.private` (`Lean.OLeanLevel.adjustFileName`),
which an import reads whenever the module is one (the `.olean` records whether it is: for any other file
`readModuleDataPartsOfMod` reads the `.olean` alone, so its other levels are not listed, and a rebuild as a
`module` file rewrites the `.olean` itself); and the compiled code, `.ir.sig` and `.ir` (read when
`.ir.sig` is there, for any file, which a plain file's import at the private level always asks for; `.ir`
is listed only when `.ir.sig` is there). A part that is not there is listed as absent, and its arrival is a
change. The private part matters: under the module system a
definition's body and a proof are in `.olean.private`, and a rebuild that changes only them writes an
`.olean` with the same bytes, so a build that leaves an identical output file alone (or a copy that keeps
times) keeps the `.olean`'s time and size while the check's result changes (measured: `public def f : Nat
:= 1` changed to `2` gives a byte-identical `A.olean` and `A.olean.server`; Lake itself rewrites them with a
new time, also with its artifact cache on). The native libraries of the project that the engine's process
loaded (Lake's plugins and the `dynlibs`) are inputs too: their stamps are taken before the load
(`Embedded.loadedLibs`), and one that changed after it makes the answer `incomplete` ("L changed after its
engine loaded it"), not `changed`: a process loads a library one time, so a restart of the embedded engine in
the same process would run the old code again, and `changed` would restart it for ever. A file is the
toolchain's by the folder it is in (the `lib/lean` folder of the engine's sysroot, by whole path components:
`Embedded.inToolchainLib`, so `lib/lean-x` is not it), both as the search path spells it and as its real
path (links and `..` resolved; the library's real path is resolved once per list, a file's only when its
spelling is under the library, so a project's files cost no system call; a path whose real path cannot be
found is not the toolchain's; the cost is one system call per file of the library and depends on the
machine's load: the real paths of all 2591 `.olean` files of Lean 4.36's library took about 42 ms in all,
16 µs each, run in the interpreter at a load of 15 on 24 cores, and about 54 µs each in another measurement
at a load of 12 to 14, against 2 ms for the spelling test alone; this is paid once per import, on the
engine's thread; resolving the real path once per folder of the library instead of once per file is not
done), never by its module's name: a project may name its own
modules under `Lean.` or `Std.`, and `LeanSearchClient` is an ordinary package Mathlib depends on, built
under `.lake/packages`. Weighed and not taken: keeping a list of toolchain roots as a shortcut before the
path test (it skipped exactly those project modules, and a change of them kept the double tick; the path test
alone costs one search-path lookup per imported module, once per import, and `Lean.findOLean` caches the root
of each package); the spelling alone (a path dependency written as `<sysroot>/lib/lean/../../../x` is
spelled under the library, and its build products would drop out of the inputs); refusing
a spelling with `..` components instead of resolving it (a link in the library to a folder outside would
still count as the toolchain's); a hard-coded list of extensions found by looking at a build folder (the parts are taken
from what the import reads, so a file Lake writes and Lean does not read, `.ilean` or `.trace`, is not an
input). The cost: a file that imports all of Mathlib lists 45 585 files for its 9 135 modules (Mathlib
and its packages are `module` files: 5 parts each), and one round of a `stat` of each took 135 to 164 ms
(`ideil-engine-test --inputs-cost`, supervised and embedded, load average 7 to 8.5), against about 30 ms
for the `.olean` files alone. All five parts are needed: the `.ir` parts carry the code that the macros,
tactics, `#eval` and `native_decide` of a dependent file run.

**Lake's artifact cache.** With the cache on, a module Lake takes from the cache has its build products
only there, each named by its content, and `lake setup-file` names them in `importArts`; the build
folder holds the `.ilean` and Lake's record of the build (`M.trace`). The engines import such a module from
those files, as Lean's server does (`Lean.Language.Lean.SetupImportsResult.importArts`, which
`Lean.importModules` reads as `arts`): `Project.parseSetupFile` keeps the modules whose `.olean` is not at
the module's path under a search path root (`SetupResult.importArts`), the embedded engine takes them in
`Embedded.create`, and the worker reads them from its standard input before any request (`--import-arts
N`: for Mathlib, 9 117 modules of five files each, far over a command line's limit). Every other module is
imported by the search path, which leads to the files Lake names, so a project without the cache imports
as before. The inputs of a module of the cache are the files Lake named and its record: a new build names
other files and leaves the old ones as they were, so only the record's change shows it, and a restart of an
engine with such imports asks Lake again (a restart with the setup kept would import the old files and
find the record unchanged). For the same reason no answer that names such files is kept for the next
opening of a file (`project-settings.md`). A build can also come between Lake's answer and an import, and
an edit of the header imports again with the answer the engine was created with. So the engine reads the
record when it makes its list: the record names the files of the last build (`outputs`), and when they are
not the ones the engine imported, the list says `changed` from the start (`Embedded.recordNames?`); a
record that cannot be read, or names no files, makes it `incomplete` (`badTraceWhy`). The records are
read one time for each import: about 30 ms more for 400 modules in the cache (`ideil-engine-test
--inputs-cost`, its line `listed`), nothing for a project without it. Lake leaves the record of a module
that moved to another package, so several build folders can hold one, and the order of the search path
does not tell which is the module's. The folder of the module's source does (`SrcPath.ownFolder?`): that
record is read, and all of them are watched. When the source does not tell (it is in two packages, or in
none that builds in the default folder), the list is `incomplete` (`twoTracesWhy`). Lake can also put files of the cache back into the build folder (it
does so when the project does not turn the cache on and a build in a terminal did). It puts them back
with the modification time of their first build, so their own time does not show that they came after the
import; Lake writes the record at that moment, and a record as new as the import counts as a change for
every module. The record of each module of the part `own` is also one of the inputs: Lake writes it after
the files of the module, so an engine that imports between the two, and is told that the module is not
built, imports again when the build of the module is over. A late setup whose `importArts` differ from the started one restarts the engine
(`lateVerdict`). Weighed and not taken: stamping only the cache files (a new build is never found);
watching the cache's folder (every build of any project writes there); `restoreAllArtifacts`, which makes
Lake copy every module into the build folder (it is the project's choice, and the engines must follow
what Lake names); passing the whole `importArts` (for a project without the cache it names the files the
search path leads to, and it would send megabytes to every worker for nothing).

**A module with two compiled files.** Lake leaves the compiled file of a module that moves to another
package, or that is taken away. The import by a search path reads the first folder that holds the package
of the module, so it can read the old file, whatever the order of the path is. Three rules hold instead:

- A module that Lake names is imported from the file Lake names. When another build folder comes first for
  its package, or holds an `.olean` of it too, it goes to the engine with its files, as a module of the
  cache does (`SetupResult.exact`). The answer that says so is not kept, and no later file of the project
  starts from the project record. An engine that started from the record is restarted when its search path
  leads to another file than Lake names (`Setup.judge`, `SetupResult.ledBy`).
- An edit of the header imports modules that Lake was not asked about. The bridge asks it then
  (`project-settings.md`, "The answer that the marks rest on"), and no mark comes before the answer. Until then, and for a
  caller that has no bridge, the engine tells what it sees itself. When two folders hold a compiled
  file of such a module, the inputs are `incomplete` (`Embedded.twoFilesWhy`). They are too when
  no source folder of the project holds its source (`Embedded.noSourceWhy`; only when Lake gave the source
  folders, and not for a library that comes with the app). Lake's answer then
  names the right file, and the engine starts again with it, or says that the import is not built.
- A kept answer is for the header Lake was asked about (`Setup.kept?`).

**An import that is edited and not built.** Lean imports the build that is there, so no input changes and
no message shows it. Lake says it: the bridge asks it after each import that an
engine makes, and holds the marks back until the answer is there (`project-settings.md`, "The answer that the
marks rest on"). A tab that is checked already keeps its mark until then.

**Imports that do not settle.** When an engine names a changed import, it imports again. A file whose
modification time is in the future, for example, looks changed after each import. So the restarts for one
import, with no check between them that confirms the inputs, are counted: after `maxRebuilt` (3), each later
than the one before (`rebuiltDelayMs`), the file is `uncovered` with the reason (`stillRebuiltWhy`), and is
not checked again until the user restarts the engine, IDEiL builds, or another import changes. Two restarts
can be necessary when Lake writes the files of one module during the import.

**How often the inputs are asked about.** The bridge asks about every input before it reports `ready`
(once per operation epoch: this question makes the engine's list), every engine when a build IDEiL started
ends, and about every input of the followed document at once when the window comes back to the front
(the GUI's window focus, the terminal's focus report), after a save, and when the settings of a project
change (the 2 s comparison of the settings: a changed manifest is how `lake update` shows). Between those
it asks about two parts of the list on two intervals (`Engine.InputsScope`): the part `own` (the build
products of the workspace's own modules and of its dependencies outside `.lake/packages`: everything not
under the workspace's `.lake/packages`, and everything when the document itself is under that folder in the
spelling it was opened by or in its real path, `Embedded.packagesTest`) and the part `packages` (under
`.lake/packages`). A periodic round of a part starts `inputsIntervalMs` after the start of the last one of
that part, the larger of `Config.inputsPollMs` (2 s) and `Config.inputsCoreShare` (100) times T, and at
most `Config.inputsCeilingMs` (30 s). T is the shortest time the front engine took to answer one of the
last four periodic rounds of that part alone (`Shared.ownCosts`, `Shared.pkgCosts`, `leastCost`,
`Config.inputsCostWindow`), 0 until four were measured. Nothing else is measured: the listing
(400 to 530 ms for all of Mathlib: counted, it would give intervals of 40 to 53 s), the rounds of
every input, and the settings readings are left out. The times are kept for the followed document they
were measured for (`PartCosts`): a document that becomes the followed one starts at 2 s. One window for
the whole bridge would make a small file followed after a file that imports all of Mathlib wait as long
as that file (about 13 s) for its first periodic round. A window per pool key was the other choice,
rejected because the window of a document that comes back is about an engine that may have
been replaced and imports that may have changed, and four rounds at 2 s measure it again in 8 s. A round
that the engine answers after the round stopped waiting (1.5 s) counts with its whole time when its
answer comes: left out, such rounds would keep T at 0, and the part would be asked again as soon as each
question returned. So each part takes at most 1 % of one core while 100 T is at most 30 s, once four rounds were
measured and while they take the same time (the first four come every 2 s; rounds that vary take more by
the difference); past it a round of R in 30 s (5 % for 1.5 s, more for a longer round, and a round longer
than 30 s followed at once by the next); and a file of a part is looked at again within
`min(30 s, max(2 s, 100 T)) + T` plus a round of the other part in flight.
For a file that imports all of Mathlib the part `own` is a handful of files (a round of 0 to 1 ms, so
2 s) and the packages are 45,585 files (146 to 186 ms a round, so 14.6 to 18.6 s, measured at a load
average of 6 to 12 on 24 cores; more load, a longer interval). A module of the workspace rebuilt in a
terminal, the common case, is found within 2 s and a round (1.57 s in `tests/pty/test_import_watch.py`);
a package rebuilt in a terminal is found when the window comes back to the front. The soundness of the
slow interval rests on how a package changes: by a build (IDEiL's own asks every engine, one in a terminal
is followed by the window coming back; another IDEiL window or another editor's Lean server that builds
the workspace), by `lake update` (the manifest changes), by a cache fetch, `lake clean`, a removal by hand
or by `git clean`, a restore or a file sync (the interval, or the focus). The focus trigger needs the GUI's
pixel chrome (`IDEIL_PX_CHROME=off` turns it off) or, in the terminal UI, mouse support (`IDEIL_NO_MOUSE=1`
turns it off) and a terminal that sends focus reports (tmux with `focus-events on`); without it, and for
any change made while IDEiL stays in front and nothing is saved, the interval is the bound: at most 30 s
and a round. The answer keeps its meaning for either part (`unchanged` covers the part looked
at now and the other part as it was last looked at; a change found in either part stays a change for that
import). Weighed and not taken: one interval for all the inputs measured from every round (a workspace module rebuilt in a
terminal then kept the tick 26 to 57 s, measured on Mathlib: the listing round sets T, and load stretches
it); a share split between the parts (the part `own` is small in every workspace seen, and splitting would
only slow the packages); the engine reporting its own stat time (the bridge's wall time of a round of one
part is that cost plus the reply, which is what the core budget counts); watching folders for events (no
portable watcher in the toolchain, and a watcher on `.lake/packages` of Mathlib is a large standing cost).
A workspace whose own part is large (over about 6,000 files; a Mathlib file opened inside the Mathlib
project lists all 45,600 files as its own) stretches the part `own` the same way, so its bound is
`min(30 s, max(2 s, 100 T₁)) + T₁`. **The window and the ceiling.** The window of four rounds (T the
shortest of them) lets a passing load stretch nothing and a sustained one stretch the part within four
rounds (8 s for the part `own`); its cost is that a part whose rounds vary takes more than the 1 % by the
difference. The ceiling of 30 s, twice the packages' interval for Mathlib at a moderate load, keeps the
stated worst case at 30 s and a round whatever the load; past it the part takes up to 5 % of one core.
Weighed and not taken: T from the last round alone with no ceiling (one round slowed by a busy moment
sets the next interval, and only the 1.5 s answer deadline caps it, at 150 s: with a Mathlib file opened
inside Mathlib the mark changed 11.8 to 30.8 s after a rebuild; with the window and the ceiling,
0.38 to 13.8 s after a touched import over eleven touches of both engines at a load average of 4.5 to
14.8 on 24 cores); the mean of the window (one slow round
still stretches by a quarter of its time); the largest of the window (the opposite of the aim); a ceiling
of 10 s (Mathlib's packages at a moderate load would pass the 1 % share). The rounds run on tasks of their own (the worker's reader runs queries on
tasks of their own too), and a hover asked during a round was answered in the time it takes alone (1 to
4 ms). Weighed and not taken before: spreading one pass over several ticks (the same bound needs a cursor
kept across rounds and gives no smaller worst case); a share of 5 % (the poll alone would exceed the idle
budget for Mathlib); watching only the `.olean` (a private part rebuilt alone goes unseen); the toolchain's
library is not listed at all. The kept engines of
the other tabs are asked at no other time: such a tab shows no positive mark ("The verdict lives with the
engine", point 4), and its engine is asked when the tab is shown
(`askInputs`, `takeInputs`). A changed file restarts the shown document's engine with the message "Checking
again: P.A was rebuilt since this file was checked" (`inputsChangedMessage`) and takes back what a hidden
one's engine said (`Guard.qualify`: `unconfirmed`, `?`). The project's settings are inputs too: every round
compares, for every project an engine was created for, a hash of the text, the modification time and the
size of each settings file with what they were when the engine was created (`settingsToken`). The settings
are the `lean-toolchain`, the lakefiles and the manifest of the workspace's own folder and of every package
Lake has on local disk for it, and the workspace's package overrides (`Project.settingsScan`, "The settings reach into the packages" below); a
difference opens the shown document anew with its project looked up again and takes back what the project's
other engines said. Each engine is asked on a task of its own and a round waits 1.5 s for the answers
(`Config.inputsAnswerMs`): an engine of IDEiL's own that stays silent (a stopped or hanging worker,
which still "states" the finished check it stated before) has what it said taken back in its record,
in front or not, and its tab says `?`, "its engine does not answer". The engine is kept as silent
under its own key, so the engine of the tab shown next is asked at once; an answer that comes after
the wait is read by nobody, and the engine is asked again when its question has returned. A file
written while or after the import ran counts as changed. A header whose imports could not be loaded
(a build was writing them when the file was checked) lists what it looked for instead
(`Embedded.listLookedFor`): the `.olean` of each module the header names along the search path, and
the files the header's messages name as missing, each as an absent file whose appearance is a
change; so the first question after the build has written them restarts the check, without Restart
Engine. Weighed and not taken: watching the build folders' directories (their times move for every
module built, and a module in a subfolder needs its own); and restarting a failed header on every
round (a build still running would make each round import again). Every restart of the shown
document's engine forgets the kernel and re-check verdicts and the declaration statuses of the run
before (`forgetCheck`; the tab's statuses are emptied); a hidden document's are forgotten when its
tab is shown and its engine restarts.

**A tick needs every input watched.** When IDEiL cannot enumerate or resolve every input of a finished
check, the check is `uncovered why` (`EngineRun.uncovered`): the tab shows the neutral dot of a tab that is
not in front, `·`, with the reason in its hover, and the engine item says `[not confirmed: WHY]` in the
warning slot. The causes: the engine did not read the header, a native library changed after its process
loaded it, or (a defence that Lean 4.36 does not reach, since `Lean.findOLean` answers from the cached
package folder without a look at the file) it could not resolve a module its header imported to a build
product (`InputsState.incomplete`); one of IDEiL's own engines listed nothing for a check it states finished
(`InputsState.untracked`, read as "its engine listed no imports"); or the scan of the project's settings
was not complete (below), including a settings file the reader could not open (its reason names the cause,
"permission denied" for a file without read permission). The gap is decided
from the same answer that confirms the inputs (`Local.inputsGap?`, set with `Local.inputsEpoch?`) and, for
the settings, kept with the engine's record from its creation (`Guard.settingsGapOf`): a change that makes a
complete scan incomplete changes a file's size or the manifest, so the settings' number differs and the
document is opened anew with a new scan. Weighed and not taken: the question mark of "not confirmed"
(`unconfirmed`, `?`), which says that what an engine said was taken back and is checked again when the tab is
shown, neither of which is true here; and keeping the double tick with a qualifier in the hover, which a
tick read at a glance does not carry.

The external engine (a project on another toolchain) does not list its inputs (`InputsState.untracked`): its
documents are checked again when a build IDEiL started ends. Its server is asked nothing about a file whose
tab is hidden, so the end of one file's worker inside the server, or a server stopped without ending, is
found when the tab is shown (`docs/proved/MARKS.md`, "What is not detected", item 14).

**The settings reach into the packages.** What Lake gives a file depends on the lakefile, manifest and
toolchain file of every package of the workspace, not only on the four files in its root: a package
required by path sets its own libraries' options. `Project.settingsScan` lists the four files of the root,
its package overrides (`.lake/package-overrides.json`, which move a package to another folder), and the
four files of each package the manifest and the overrides place on disk (a path package's `dir`, a clone
under `.lake/packages`) and of each folder a lakefile requires by path, followed through those packages'
lakefiles, so a dependency of a dependency counts without a manifest. It is bounded (64 folders, 1 MiB of a
file, 8 MiB in all), reads through the bounded control-file reader (no link, no FIFO), runs no Lake and
fetches nothing. **A scan that reaches a bound says so** (`SettingsScan.gap?`: a folder past the 64th, a
file over 1 MiB, past 8 MiB in all, a link or another kind of file the reader refuses), and every finished
check of an engine created with such settings is `uncovered`, never `ready`: the file whose text was not
read is compared by its time and size alone, which a copy that keeps times defeats. Weighed and not taken:
raising the bounds (a bound is still a bound, and the files are read on every round); hashing a bounded
head and tail of a large file (an option can be changed in the middle); a SHA-256 or a full read of every
file however large (a hostile project could make each round read gigabytes). Both
the number an engine is created for (`settingsToken`) and the key Lake's cached answers are kept under
(`Project.stampOf`) are made from that one list. **Restart Engine** forgets the kept answers of the file's
workspace and creates a new engine, so it always asks Lake again. Weighed and not taken: asking Lake for the
package list (`lake` would run on every round, and may fetch); watching only the root's manifest (a path
dependency's lakefile changes without the manifest changing, the case this must catch); comparing
the texts themselves or a SHA-256 of them in place of the 64-bit hash (the comparison is against an earlier
state of the user's own files, where a chance collision is about one in 2⁶⁴ and nobody gains by forging
one; the hash is said to be one wherever the comparison is described).

### The file behind the tab

Every open tab, shown or not, is compared with its file every two seconds (`Ideil/UI/RunDisk.lean`,
`pollMs`, `decide`; one `stat` per tab), and at once when the window comes to the front, the active tab
changes, on Refresh and before a diff or an audit. An unmodified tab whose file changed is reloaded (a new
generation: `Δ` while hidden, checked when shown); a modified one keeps its text and is told once; a tab whose
file is gone keeps its text as unsaved changes ("NAME: file deleted on disk (Save writes it again)"), so
nothing says of it that a saved version was checked; one whose file changed and can no longer be read (not
UTF-8, too large, no longer a regular file) keeps its text as unsaved changes at a new generation and says so
once ("NAME: the file on disk can no longer be read (WHY); the tab keeps its text", `RunDisk.failedDoc`,
`RunDisk.failedText`), and its next save asks before overwriting. An active reload asks for a fresh check, as does the return to a reloaded
hidden tab. A generation is a
version in time, not a content: a hidden tab reloaded with the very text its engine holds is handed to the
engine like any other new text (`sendHidden`), and its tick returns only after a new re-check.

### The re-check is asked for

The re-check (`check`, `Config.checker`, default `con-leche`) is asked for by Ctrl-S, once after a file
opens, and again after each new run of its engine. Restarting, rebuilding an import or replacing a worker
clears `Local.openCheckDone` with the verdicts of the previous run. Errors stay on the tab while the
checker examines the other declarations. The bridge
starts the check when the engine holds the saved text and can answer (`checkWanted`, `startCheck`).
It judges a fresh elaboration of that text. A check lost to a replaced supervised worker is not a verdict: it runs
again on the new worker, twice at most (`Shared.checkLost`). The
declaration statuses of a finished text stay wanted while another request for statuses is in flight
(`Local.declWanted`: a request of the tab shown before, a progressive one), and an answer dropped because
an operation was in flight is asked for again, so a finished text always gets its statuses.

### The bridge says when it is at rest

`EngineBridge.unrest?` names what the bridge still owes the marks (an op in flight or wanted, a busy
engine, unconfirmed inputs, a re-check or status request wanted or running, an answer not taken,
Lake's answer to come, a hidden tab's text not handed over, a document to be opened anew, a record that
changed since the board was last made), and `quiescent` is its absence;
`Shared.inputsRounds` counts the rounds of the periodic question about the inputs, which goes on at rest.
The oracle waits on these and on nothing else: no clock and no count of polls decides what a mark must be
or when the product is at rest. One bound exists, a cap of 20,000 loop steps per wait; a wait that reaches it
is reported as a failure of its own ("the bridge never came to rest", with what was still owed) and never
passes. What is still wanted of an engine that is stopped or failed (a re-check, the statuses) is not owed
until it restarts, since nothing is asked of such an engine: counting it kept a loaded run from ever coming
to rest. The oracle was run beside other load with varied seeds to check this
(`IDEIL_ORACLE_SEEDS`, `IDEIL_ORACLE_STEPS`).

### The verdict lives with the engine

The mechanisms above decide when an engine's statement is made and when it is taken back. They do not by
themselves tie a mark on a tab to an engine that still exists and still holds that tab's text. An earlier
design kept the last statement with each tab and removed it when its engine went away: first at each place
that closed an engine, then through one function every engine left by and a periodic audit of the tabs
against the kept engines. Each round of independent review found another way for a tab to keep a statement
without its engine: a rename in the Explorer, trust taken back, a worker the engine replaced by itself, and
then a second tab of the same file under another spelling of its path, which the audit skipped because the
file's engine was the followed one. A stored copy has to be cleared by whoever knows it went stale, and the
list of those who must know was never complete.

So nothing is stored with a tab. The design has three parts:

1. **The record travels with the engine** (`Ideil/UI/EngineBridge/Guard.lean`). `Guard.wrap` returns an
   engine whose `openDoc`, `update`, `restart`, `closeDoc` and `shutdown` first drop what the record says of
   the documents they touch; the bridge keeps and uses only that engine (`openOp` is the one place an engine
   is created, and the reach gate lists `Guard.wrap`'s callers). A statement (`Said`) names the tab it is
   of, the generation and **the lines** of the text the engine was handed, the engine's run number and the
   version it stated finished. `Guard.say` refuses a statement when anything was handed to the engine since
   its status was read, or when the engine is pointed at another file than the tab's path leads to now.
2. **The board is made from the records, and from the engines** (`publish`, `liveVerdict`,
   `Ideil/UI/EngineBridge/Poll.lean`). For every tab but the followed one: the identity of its file is read
   from the disk (`docIdentity`), the engine kept under that identity is asked for its statement of it, and
   the statement stands only if the tab's lines are the statement's lines and the engine itself, read then,
   is in the same run, without error, and states the same version finished. Made again when any record
   changed (`Shared.rev`), and at the first poll one second after the last such reading (`hiddenHoldMs`)
   for what the world changes without telling anyone: a worker that died, a link given another target.
   The work is linear in the open tabs: the first tab of each path, the refused folders and the kept engine
   of each file are hash-table look-ups (`hiddenTabs`, `memberIndex`), so a window of thousands of tabs
   adds no scan per tab (`LeanTests/HiddenTabsPublish.lean`, a timing unit).
3. **The tab derives** (`State.verdictOf`): the board's row under its own path, if it is of this very tab
   (`EditorDoc.uid`); then the rule of the tick.
4. **Only the followed tab can be positive.** The bridge reads one engine on every poll: that of the
   followed tab, the active tab of the focused editor group. The engine item `ready`, from which the tick
   and the dash start, exists for that tab alone: `publish` writes every other tab's row with
   `seen` in its place, and `State.verdictOf` reads `ready` as `seen` for every tab but the followed one
   (`State.follows`). A tab that is not followed shows its error and warning counts, the states that are not
   positive (`?`, `⊘`, `Δ`, `✗`, `L?`, `⟳`), and where it was clean when last followed one dim dot, `·`:
   "No errors or warnings when this tab was last in front. A tab that is not in front is not confirmed: it
   is checked again when it is shown". The tab shown in the other editor group is not followed, so it shows
   the dot and no positive mark beside its declarations.

**One number for a run** (`Shared.opEpoch`) is as before. The engine states which run it is in
(`Engine.EngineStatus.run`, `Engine.runs`: for the supervised engine the workers it has started; a finished
check is stated only by the worker of that number). The bridge keeps the number it last read for the shown
document (`Local.runSeen`, kept beside a hidden tab's engine as `DocMember.run`); another number at the next
read means the engine started a process by itself, and the bridge then does what the end of an op on the
engine does: it moves the op epoch and forgets the verdicts and statuses of the run before. Every answer of a
background task was already taken only at the epoch it was asked at, so every answer of the old process is
out of date by the same comparison.

**Identity is read, not remembered.** A document's identity is its real path (`docIdentity`). It is read
again for every open tab on each round the board is made from the engines, at every hand-over of a text, and
at a save, a restart and a tab switch; an earlier design computed it once per tab path and kept it for the
life of the tab, which made a link given another target invisible. When the followed tab's path leads to
another file than its engine opened, the tab is opened anew and its project looked up again.

**One file, one tab.** A file named under a second spelling at launch, by a session, or by an open from the
editor focuses the tab it has (`Ideil/UI/App.lean`, `sameOpenFile`); the first spelling names the tab. VS
Code's behaviour for two spellings of one file is in none of the records this repository pins, so the safe
default was taken. Two tabs that come to name one file after both are open do not share a buffer: the
engine's statement names the tab whose text it holds, and the other tab says so; while one of them is the
followed tab the other never reads the file's record at all, so the moment in which a switch between
them is still handing the engine the other text shows no mark of the text before.

**Why no tab but the followed one shows a tick.** Three independent reviews in a row found a double tick on
a hidden tab that had gone stale (a renamed file, a second spelling of a path, a stopped worker), each
through another gap, while the followed tab's tick held every time: it is the one mark whose engine is read
on every poll and asked before anything is said. A hidden tab's tick was kept true by a second mechanism
(the kept engines asked in turn, their records held against their status four times a second), and every
defect was in that mechanism or in its seams with the first. So the claim was withdrawn where it could not
be made at the same strength: a tab that is not followed says only what was true when it was last followed,
in words and a shape that claim nothing about now. With that, the kept engines are no longer asked about
their imports in turn (only when a build IDEiL ran ends, which marks them for a restart when shown), and
their status is read once a second, which serves `?` and `⟳` only. When a tab is shown its row starts from
`seen`, and `ready` comes only from the status step's own reading with the inputs confirmed at the epoch of
that visit, so the tick of an earlier visit is never drawn on the way (the declaration statuses of the
earlier visit are emptied at the switch and asked for again once the inputs are confirmed, so the gutter
shows no dash of it either); when nothing changed the kept engine
still holds the elaborated file and only that one question is asked (about a quarter of a second in the terminal test), so the
tick is back without a new check. Weighed and not taken: keeping the hidden tick with tighter polling (the
design that failed three times); showing the hidden tab's last mark dimmed (a dimmed tick is still read as
a tick); showing nothing at all on a hidden tab (its error counts are worth seeing, and a clean file and a
never-checked file would look alike); following the shown tab of both editor groups (two engines read and
asked on every poll, and a second set of answers to keep apart: a larger change than this rule, and the
tab of the group without the focus is said to be unconfirmed instead).

**Hidden tabs.** A statement `busy` is published only while the engine says it is busy; a tab shown and left
before its finished check was confirmed again keeps the statement it had (the status step writes into the
record only what the engine itself stands behind), so quick tab switches change no mark. A second switch
before the first was carried out does not replace what the bridge kept of the tab passed over
(`onDocSwitched`), and a re-check that was asked for or running when a tab was left stays owed.

Alternatives weighed and not taken:

- **Keep the statement with the tab and audit the tabs** (the design before). Two reviews in a row found a
  tab the audit did not reach.
- **Keep a cached copy with the tab, invalidated by a version counter of the record.** The counter says
  that a record changed, not that the tab is still the tab or the path still the path; the comparison with
  the tab's own identity, path and lines is needed anyway, and with it the copy adds nothing. The board is
  that cache, held once for all tabs and replaced as a whole.
- **Key the board by the engine's identity of the file instead of the tab's path.** The reducer would need
  the real path of every tab, which only the disk gives. A tab's path is what a rename changes, so a row
  under the old path is no row of the renamed tab without anyone doing anything. The saved image of the tab stays only as
  the reference for unsaved changes (`SavedTab.renamed`): it acknowledges nothing at the new path. The disk
  check reads the file there when the tab is shown (`RunDisk.reread`). The same bytes acknowledge the image, so
  a new check can earn a mark; other bytes are a change on disk (a clean tab reloads, a modified tab keeps its
  text, says so, and its next save asks). Rejected: carrying the acknowledgment over the rename, because the
  bytes at the new path were not read.
- **Compare generations only.** A generation is a tab's own counter: two tabs of one file, or a tab opened
  again, reach the same number with other text. The statement names the tab and carries the lines.
- **Ask the hidden engines about their inputs** (every round, or in turn under a budget of tracked files,
  as an earlier design did). One `stat` per tracked build product per engine: with twenty tabs that import
  Mathlib about 150,000 a round, and in turn a hidden tick stood for several seconds. A tab that is not
  followed shows no positive mark, so its engine is asked when the tab is shown. Whether the engine runs is
  read from the bridge's own process once a second, and the settings of every project are compared every
  round: four `stat`s and up to four small reads for each package folder of the project, eleven folders for
  a project that requires Mathlib.
- **Let a later reader notice that an engine went silent** (leave the record as it is and hold it against
  the engine when the board is made). The engine's status is what its supervisor last heard, so a stopped
  worker still "states" its finished check: the followed tab's own row would say that it is being checked
  while the record behind it kept the statement, for whoever reads the record next. A record that the
  bridge corrects the moment it learns something has no
  such window: no answer, a changed import, changed settings, another run and a path that leads elsewhere
  each take the statement back where they are found, and the followed tab's row is read from that same
  record while its engine is not confirmed.
- **A second counter for replaced workers beside the op epoch** (the run as their sum, compared in each
  answer's branch). Every branch that takes an answer must then compare both, and one that compares the
  epoch alone takes the old worker's answer. With one number no branch can compare the wrong one.
- **Hide every dash while the tab says "checking".** After each edit the gutter would go blank until the
  file was elaborated again. A declaration that ends above the edit keeps its dash: the engine elaborated it
  in this run and the text up to it is the same.

Tests: `LeanTests/VerdictOracle.lean` (`renamed`, `trust`, `replaced`, `ground`, `silentText`, the operations
of the random runs; its engines are created by the bridge through `Config.spawn?`, and its invariant finds a
tab's engine by the file's real path as the oracle itself reads it), `LeanTests/VerdictCurrency.lean` (the
path and identity rules, the states of "one rule"), the reach gate's class `verdict` (who may write a record
or make a board), and the terminal cases with the real engine in `tests/pty/test_verdict_currency.py`
(renamed file, renamed folder, Stop Trusting, a replaced worker) and `tests/pty/test_verdict_ground.py` (one
file under two spellings, a session under another spelling, quick switches, a changed toolchain, a changed
lakefile, a link given another target, a killed hidden worker, the shown tab's worker stopped and another
tab shown, the lakefile of a package required by path); the oracle's stand-ins can fall silent, answer
late and answer across a restart (`noAnswer`), and `LeanTests/ProjectSettings.lean` checks the list of
settings files and its bounds. `scripts/verdict-plants.py` plants each fault one at a time into a
scratch copy and runs these checks on it.

## Declaration status

The gutter's marks come from the engine's per-declaration status (`Engine.declStatus`, embedded and
supervised; none on the external engine), merged with the kernel verdicts in the bridge.

- **Which declarations.** `Embedded.declStatus` walks the command chain of the current snapshot without
  blocking; a command counts as finished only when every task of its subtree has (`treeFinished`; the "goals
  accomplished" message comes from a child task that finishes after the main one). Declarations come from the
  command syntax (`declsOfStx`, which follows the declaration case of Lean's document symbols plus `mutual`).
- **Diagnostics per command.** A finished command's diagnostics come from that command's own snapshot subtree
  (`treeDiags`), not from the reporter's running list, which may not have reached it yet: a declaration with an
  error is never briefly shown clean.
- **Constants and axioms.** A command's new user constants (`newConstNames`, filtered by `isUserConst`:
  internal names, auxiliary recursors, `noConfusion` and recursors left out, private names judged by their user
  name) are attached to a declaration by selection containment, then by range containment (`where` helpers,
  derived instances), then as the only declaration of the command. Their axioms come from
  `Lean.collectAxioms`, their positions from `findDeclarationRanges?`, computed once per (generation, command
  index) and cached (`State.statusCache`).
- **Classification** (`classify`, worst first): `pending`, `error`, `sorry` (the "declaration uses 'sorry'"
  warning or `sorryAx` among the axioms), `warning`, `accomplished` (Lean's silent "goals accomplished"), `ok`.
  A declaration with an error reports no constants and no axioms. A declaration whose `sorry` comes from
  `sorryAx` alone while another declaration of the file has an error is shown `ok` (`demoteDependentSorry`):
  an error elaborates to `sorryAx`, so the dependant's `sorry` is most likely the errored one's.
- **The re-check's merge** (`kernelStateOf`, pure, in `Ideil/UI/DeclStatus.lean`;
  `EngineBridge.mergeKernel` builds its facts from the re-check of the current op epoch only, `kernelFacts`):
  `failed` when the checker names one of its constants; `fileRejected` when the re-check rejected the file
  without naming one of its constants (which declaration depends on the rejected one is not known);
  `verified` when it has constants and the re-check accepted the file; `pending` while a run of this epoch is
  in flight; else `notRun`. A declined re-check, or one that gave no answer, is not a rejection: the
  declaration's own status (`?` for a `sorry`) stays in charge.

## How the marks are drawn

### Tabs

With the status bar hidden (the default, `State.tabChecksShown`), each Lean tab carries its file's check state
after its name: the terminal mark (`TabCheck.mark`), the GUI codicon (`PxTabs.checkIcon?`), the colour
(`PxTabs.checkColor?`, `TabCheck.style?`) and the hover (`TabCheck.describe`). IDEiL follows VS Code's problem
decorations here (the label in the error or warning colour and the count after it) and adds one codicon for the
states VS Code has no decoration for. The shapes are chosen so that the states differ by shape and not only by
colour:

| State | Terminal | GUI codicon | Colour |
|---|---|---|---|
| accepted by con-leche (the followed tab only) | `✓✓` | `check-all` | success |
| elaborated, no acceptance by con-leche (the followed tab only) | `–` | `dash` | dim |
| not the followed tab; no errors or warnings when it last was | `·` | `circle-small-filled` (a dot) | dim |
| the re-check gave no verdict (declined, no answer, ended without one) | `K-` | `unverified` | warning |
| the re-check pending | `K⟳` | `clock` | dim |
| rejected by the re-check | `K✗` | `error` | error |
| changed since its last check | `Δ` | `diff-modified` | dim |
| no longer confirmed / without the project's settings | `?` / `L?` | `question` | dim |

The Problems tab, when it has no row, says how many open Lean files have no finished check of their current
text ("…; N open Lean files are not checked", `State.problemsEmptyText`), so an empty list is never read as
"checked and clean".

### Gutter

`Chrome.declGlyph` and `Chrome.declMark` decide one mark per declaration, drawn by `Ideil/UI/PxGutter.lean`; a
press shows `RunMouse.declStatusText` ("KIND NAME: …"). A tick is shown only under the rule of the tick, so
never for a document of which no engine item was reported; for a file without its project's settings neither
the tick nor the dash is shown. A declaration whose lines no longer match the lines its status was computed for has no mark
(`Chrome.declAt`), and one reaching below the first edited line has none until the next statuses
(`EditorDoc.declFresh`). The GUI draws `check-all` where the line-number column has room and `check` where it is
narrow; both are ticks, both mean "accepted by a second checker", both are in the success colour. The state
without a second checker is always the dash.

**A mark beside a declaration is the word of the engine that confirmed this visit.** The tab's verdict
carries the run in which its engine first stated a finished check the bridge confirmed since the tab was
shown (`DocVerdict.confirmed`), and `declMark` draws the tick or the dash only from statuses asked
for in that run or a later one (`DocVerdict.confirmsStatuses`), decided when the mark is drawn. `ready`
sets it, `busy` keeps it (an edit checked again: the dash above the edit stays), any other engine item, a
switch, a restart, a new run, Stop Trusting and a path that leads elsewhere clear it, and `notFollowed`
clears it for every other tab. Weighed and not taken: emptying the tab's statuses at the switch only (it is
done, but it waits for no op to be in flight, so a slow or hanging Lake lookup after a change of the
settings left the dash of the last visit standing for as long as the lookup ran); asking for statuses only
after the confirmation (it is done too, and leaves the statuses already on the tab); and requiring the
engine item `ready` for every dash (it takes away the dash above an edit while the edit is checked, which
the engine stands behind).

### Status bar

When shown, the bar's engine item says what the engine does (`supervised idle`; a word, not a tick:
`Poll.idleMark`) and the check item the re-check's last answer for this document in the current epoch
(`Verify.Verdict.label`). There is no item for Lean's kernel. A label with a `✓` is replaced while the buffer has
unsaved changes (`check: - (unsaved)`), while the text is not the one the re-check accepted (`check: - (text
changed)`), while no finished check of this text is on record (`check: - (not confirmed)`), while the file has
errors (`partial`), and while the file was elaborated without its project's settings
(`StatusBar.checkForm`, `checkNoProject`): the label keeps its `✓` only under the rule of the tick. The bar's labels and the tabs read the same facts:
the bridge sends each item as data with its label (`EngineUpdate.engineRun`, `checkRun`), and the
tab state and the bar's colours read the data, never the label's text.

### A check in progress

While the engine is busy the bridge keeps the diagnostics it has; after `Config.progressiveAfterMs` (1000 ms)
of busy it shows the partial set, so a slow file shows early errors; at the end of busy it always pushes the
engine's set; while idle it reads the set again every `Config.idlePollMs` (500 ms) and pushes it when it
changed. Between engine answers, edits move the old diagnostics with the text (`State.shiftDiags`). The engine
item shows the line the check has reached (`supervised ⟳ L42`, `Poll.progressTagOf`), and the editor draws a
progress bar `▎` in the gutter's marker cell of every row from that line down (`Ideil/UI/View/Editor.lean`),
unless the row has a diagnostic marker. The error lens draws the first line of the most severe diagnostic that
starts on a line two cells after the text, in the theme's lens colour for its severity (`View.drawLens`;
`IDEIL_ERROR_LENS=off` and "View: Toggle Error Lens" switch it). Neither says anything about a kernel.

### A result of `#cad`

A `#cad` command gives a message with a label of its own, "exact, not proved" or "approximate"
(`cad-command.md`). The label is about the check that gave it. So it stands alone only while the engine
says that it finished this text, by the same test as the tick (`DocVerdict.finishedAt`). In every other
state IDEiL shows words before the message (`State.resultLead?`): the reason of the tab's verdict
("Dimensions was rebuilt since this file was checked"), "not confirmed yet" while a check runs (a message
can be of the check before it), else "from the last check". A tab that is not the followed one always has
words. They stand before the volume, so a text that is cut on the right keeps them.

The words are made when a message is drawn (`State.shownDiags`), from the statements that the bridge
published, and no engine is asked. The Problems list, the error lens, the infoview, the message line, F8
and a press on the gutter take their texts from there. The message line keeps a text that a key or a press
wrote, but only for what it was written for (`State.quoteOf?`). When another tab is followed, when the text
or the messages of the tab are others, or when the result loses its confirmation, the text goes
(`State.settleQuote`, after each event and each update of the bridge), and an older toast never has such a
text. Records of the past stay as they are: the last messages of "Notifications: Show Recent Messages", the
transcript of the Scratchpad and the output of a build.

A message does not say which command gave it. IDEiL knows a result by its words: "volume" at the start of
an information message, and a label on its first line. A document that is not in front gets its new result
when it is shown.

### Colour on a generated site

A site's success colours follow its kernel replay in the same way: every success colour of the site's
stylesheets is a custom property whose default is a neutral grey, and it takes its green value only inside an
element the generator marks as covered by an accepted replay. A page or element without that mark shows no
green. The rule per node, per count and after a rejection is in `site-kernel-replay.md` and
`docs/proved/SITES.md`, "Colour".

### A message cut to its rows

A message whose meaning rests on a qualification says a positive thing and then what limits it ("both
checkers accepted the compiled build (N constants), not the sources: …"); a cut after the first half would
show the positive half alone. So the message line (`messageRows`, `Ideil/UI/View/StatusBar.lean`) and the toast (`PxDialog.toastFit`)
show a message whole only where it fits; otherwise the short form supplied with it
(`State.withMessageShort`, looked up by its text with `State.shortOf?`), which says the qualification first
("kernel replay: sources changed since the build — only the compiled build was accepted (N constants)"), and a
text that still does not fit ends with `…`. Any cut of a short form keeps the qualification in front of the
acceptance. The whole text stays reachable: the toast's hover whenever the toast does not show it whole
(`PxDialog.toastFull?`), and Notifications: Show Recent Messages (`State.recentMessages`), also for a message
the next one replaced at once (the terminal's viewer replaces Blueprint: Open's build message as it opens).
The messages that supply a short form: the generated site's build message and the replay lines shown while
it runs (`CodeSite.generatedMessage`, `SiteGenerator.replayShort?`), a declaration mark's press
(`State.declStatusShort?`); Verify This Build's short verdict says what was not checked first ("1 not
checked, the rest matches").

## Alternatives considered

- **"Saved" taken as "the tab has no edit of the user's".** The double tick says that the file on disk is the
  checked text, and Lean does not read every file as the editor shows it (a carriage return that no line feed
  follows is a line end in the editor, none for Lean). Rejected for "saved" as a statement about the file:
  a document that Lean reads differently has unsaved changes from its load on (`Document.leanDiffers`,
  `editor-buffer.md`, where the other designs for such a file are weighed), so the rule of the tick needs no
  second condition and no reader of the unsaved state can present such a file as checked.

- **Reading the status bar's label text to decide a tab's mark.** The labels are prose for people; every new
  wording would change what a tab shows. Rejected for sending the facts as data beside each label
  (`EngineRun`, `CheckRun`), which both the tabs and the bar's colours read.
- **A dimmed tick for "elaborated, no second checker".** A tick is read as "this is right", whatever its colour
  or hover; the state establishes only the absence of bad news from one program that also runs the file's own
  code. Rejected for the dash. A ring was rejected because the engine item uses `○` for an engine that is not up;
  a dot because the tab's unsaved mark is a dot; no mark at all because "finished without a report" and "not
  looked at yet" must stay distinguishable.
- **A mark of its own for Lean's kernel, or for a replay of the file's own declarations.** Lean's kernel is not
  known to have seen a given declaration (a file can keep one from it), and a replay that takes imported
  constants as given passes a theorem proved from a forged import. Rejected: con-leche's acceptance of the
  export is the one positive mark.
- **Detecting changed imports** by a counter bumped when IDEiL's own build ends (blind to a build in a terminal),
  by a hash of the import closure's contents (exact, but reads gigabytes for a Mathlib file) or by a file-system
  watcher on the build folders (events can be lost, and a build writes thousands of files). Rejected for the
  modification time and size of exactly the files Lean loaded, which is what Lake's own traces rest on.
- **Deciding the gutter's tick in the bridge alone** (the merged `verified` state, with a rule there that
  mirrors the tab's). Two computations of one fact drift: the bridge keys its merge on the operation epoch,
  the tab on the generation, and the statuses arrive on their own schedule. Rejected for one function in
  the UI core that both read.
- **Clearing a document's declaration statuses when its engine starts again.** It would also take the
  errors' and the `sorry` marks away while the diagnostics of the run before stay on screen. Rejected for
  the stamp: the statuses stay, and nothing positive is drawn from them.
- **Marking the statuses stale in the reducer whenever a busy engine item arrives.** It rests on the order
  of two reports: statuses sent again in the same report as the busy item, or a restart of an engine
  that was already busy (no new item), would keep them current. Rejected for the run number, which the
  bridge alone moves.
- **Holding back `ready` until the statuses of the finished text arrived.** It ties the tab's mark to a
  request that the external engine does not answer at all. Rejected for the same stamp.
- **Carrying the generation in each item of an engine report**, so an answer is recorded at its own generation
  whatever the text is by then. Equivalent for what is shown (a generation never comes back), but it changes
  `EngineUpdate` and every producer of it; the window check on the bridge side is enough.
- **Reusing an earlier acceptance of identical text** (after an Undo the text may be byte for byte one the
  checker accepted). Rejected: a generation is a version in time, not a content; reuse would need the accepted
  texts kept with the inputs each was checked against and a confirmation that those are unchanged, a second
  route to the strongest mark. After such an Undo the tab shows the dash until the next save.
- **Counting one poll after every op as busy** to catch an edit finished between two polls. It delays every
  answer that waits for "not busy" by one poll; the epoch rule (`idleEpoch?`) catches the same case without it.
- **Looking at one hidden tab's file per round**, as the engines' inputs are asked: a checkout of thirty open
  files would take a minute to show; a `stat` costs far less than an engine question. A file-system watcher was
  rejected as above. A deleted file's tab getting a mark of its own was rejected: "unsaved" already says the
  true thing, as VS Code does.
- **Keeping a warning mark whenever Lean's kernel is switched off**, whatever the re-check says. Rejected: the
  mark follows what was checked, and the hover names what was skipped.

- **For a message cut to its rows: words picked out of the message when it is drawn.** A view that finds the
  qualification inside any message by its words would act on text it does not own (the generator's line,
  a message composed from several clauses). Rejected for a short form supplied by the code that composes the
  message, which knows what qualifies it. **Reordering every such message so the qualification comes first**
  was rejected as the only measure: the generator writes its own line, which IDEiL quotes as written, and the
  short form also keeps the outcome visible where the whole message would be cut before it.

## What is tested and what is proved

- `LeanTests/MessageCut.lean`: the generated site's build message, in IDEiL's wording and the generator's, at
  widths from 20 to 200 columns and heights from one row to three, and as a toast in windows from 1440 × 900
  down to 240 × 100: wherever "accep" is visible the qualification is too, a cut ends with `…`, and the
  toast's hover gives the whole message exactly when the toast does not show it whole (also where the breaks
  of an over-long word make the shown text longer than the message). `tests/pty/test_replay_message.py`: the
  same in the real terminal at 80, 60 and 40 columns with the real generator, and the whole message in
  Notifications: Show Recent Messages.
- `LeanTests/VerdictOracle.lean`: the property itself, against an oracle that shares none of the product's
  bookkeeping. The real application loop and engine bridge run over a stub window with stand-in engines that
  keep the ground truth; random operations (typing, Undo, Redo, Save, tab switches, files changed or deleted on
  disk, Replace in Files, recovery, Restart Engine, a worker that dies silently, an import that changes, a build
  that ends, Lake's answer arriving late or not at all). After every step a positive mark must imply that a
  running engine finished exactly the tab's text against current inputs with the project's settings and found
  it clean; the double tick, on a tab or beside a declaration, also that the independent check accepted that
  text and those inputs, and that the buffer is saved. After every operation the loop runs until the bridge
  reports that it is at rest and every engine was asked about its inputs again; the marks are then held to
  the property in full, whatever the load; at rest a tab that is not shown may say "checking" only while
  its stand-in is busy. The stand-ins are created by the bridge itself (`Config.spawn?`), and the oracle
  finds a tab's stand-in by the real path of the tab's file as it reads it from the disk, so two tabs of one
  file, a link given another target and a renamed file are judged without anything the bridge keeps. Its
  operations include the project's `lean-toolchain` and lakefile rewritten, a link given the other of two
  checkouts, and several tab switches with no rest between them. Planted runs (the disk check switched off)
  must be caught; forced orders of events cover the answer-against-an-edit, finished-between-polls and
  restarted-before-its-statuses cases; a tab's lines replaced without its generation moving must lose its
  mark (`silentText`).
- `lake exe ideil-reach check`, the class `verdict`: on the built programs, `Guard.wrap`, `Guard.say`,
  `Guard.qualify` and `Board.ofRows` are referred to by the listed declarations only.
- `tests/pty/test_verdict_ground.py`: with the real engine, one file under two spellings (a linked folder,
  `/tmp` and `/private/tmp`, two letter cases) and a session saved under another spelling get one tab and
  no tick once the import broke; quick tab switches leave every mark as it was; a rewritten
  `lean-toolchain`, a lakefile option that turns an accepted file into an error, and a link given another
  target take the tick away without any action; a hidden tab among six loses its tick within 1.5 s of its
  worker being killed.
- `LeanTests/TabCheckStates.lean`: each tab state and its words, and the table of combinations of the engine
  and check items.
- `LeanTests/VerdictCurrency.lean`: reports of another generation, another document, the bridge's restore on a
  tab switch; the tab, the gutter, the words of a press and the bar's check item showing the acceptance in
  exactly the same states.
- `LeanTests/CheckedWords.lean`: the wording of every display that says something was checked, pinned to the
  state behind it.
- `LeanTests/StatusBarHidden.lean`: the tab marks while the bar is hidden.
- `tests/pty/test_verdict_currency.py`: the end-to-end cases in the terminal UI with the real supervised engine
  and the real checker: a changed import rebuilt outside the editor, a worker that dies, a worker that stops
  again, an unsaved forgery (a theorem of `False` put into the environment with the kernel switched off), the
  re-check switched off, a theorem resting on a forged import rejected by the re-check, files changed, deleted, replaced or checked out on disk, and a re-check's answer before, with and after an
  Undo.
- `tests/pty/test_project_settings.py`: the `L?` state with the real terminal UI (an import edited and not
  rebuilt, a slow lookup, trust given or taken back during the lookup).
- `tests/engine/run.sh`: the declaration statuses on fixtures (lanes for the status, transitive `sorry`,
  unused variables, "goals accomplished", `mutual` members) under the embedded and supervised engines.
- `LeanTests/Unit.lean`, `LeanTests/GuiFeatures.lean`, `tests/scenarios/65_progress_lens.txt`: the progress bar
  and the error lens.
- `LeanTests/VerdictCurrency.lean` (`cad`: every state of a verdict, the drawn screen, the other half of a
  split, the message line) and `tests/pty/test_verdict_ground.py` (a module built again in a terminal and with
  F7 while its drawing is in a hidden tab or in the other half of a split): the words before a result of
  `#cad`.

The theorems of `proofs/` hold each tick to its rule, about the functions the views call: the tab's
double tick (`tabCheck?_passed`), the gutter's (`declMark_proved`) and the bar's check item
(`checkForm_asIs_tick`, `checkForm_asIs_partlyJudged`) each imply the followed tab and the engine item
`ready` for the current generation of its text, with the rule of the tick or of the judged part
(`docs/proved/MARKS.md`, "What is proved of the ticks"). That the engine item `ready` is true of the
world is the construction's, and it is tested, not proved.

## Known limits

1. **A forged declaration is not detected until the file is saved with the re-check on.** Unsaved, or saved
   with `IDEIL_CHECKER=off`, or on the external engine (no second checker), such a file shows the dash, which
   claims only that the elaborator reported no errors or warnings.
2. **An imported source edited but not rebuilt** changes no mark of a tab already checked: Lean itself would
   still import the old `.olean`. A file whose engine starts in that state gets no answer from Lake and is `L?`.
   A file whose imports lead to `CadView` is refused at its next import in that state, also in the same
   engine (`project-settings.md`, "The question before an import of `CadView`").
3. **Imports are identified by modification time and size** of the files their import read (every part of
   the build product), not by contents. A rebuilt import whose files all keep both is not noticed; until the
   next answer of its part (2 s and a round for the workspace's own modules; `max(2 s, 100 T) + T` for the
   packages, 15 to 19 s for all of Mathlib on a machine at a load average of 6 to 12, longer under more load,
   at once when the window comes back to the front or a file is saved) the followed tab's mark is the one
   from before. The other tabs show no positive mark.
4. **The toolchain's own library** is assumed not to change under a running IDEiL; it is not listed.
5. **On the external engine** the imports are not listed: a build made outside IDEiL is not noticed, and the
   strongest mark is the dash.
6. **A file is identified by its modification time** (seconds and nanoseconds); one replaced by another with
   the same time to the nanosecond is not noticed, and for up to two seconds after a change on disk a tab shows
   the mark from before.
7. **The re-check covers the saved file and what it uses**, exported from the engine's process, which also runs
   the project's metaprograms; imported declarations the file does not use are not checked
   (`second-checker.md`).
8. **A tab with warnings and the gutter**: the re-check's acceptance is of the file, so a declaration of a
   file with a warning elsewhere keeps its tick while the tab shows the warning count.
9. **A declaration's sorry after an error** is shown `ok` (no mark) by `demoteDependentSorry`, a heuristic; the
   tab shows the file's errors either way.
10. **The verdict oracle uses stand-in engines**; the real engines' production of "finished" is tested end to
    end only by the pty cases and the scripted GUI flows.
11. **What the world changes without telling the editor is found by asking**, so a mark can stand for a
    bounded time after it, on the followed tab, the only one with a positive mark: a link on its path given
    another target (the first poll 250 ms after the path was last resolved), a settings file of the project
    or of a package it has on disk changed (2 s), an import rebuilt outside (`max(2 s, 100 T) + T`, T the
    duration of a round of the question about the inputs), its worker stopping to
    answer without ending while it states a finished check (its next question plus 1.5 s: 3.5 s at the 2 s interval, longer with the interval). A worker
    that stops answering while it is busy with a text reads as busy. A tab that is not followed says `·`
    for up to a second after its worker died. Any change of a settings file turns every other tab of the
    project to `?` until it is shown, also a change that would not alter the file's result.
    `docs/proved/MARKS.md`, "The construction", has the table, with how often a poll comes in the terminal
    and in the GUI.
12. **Two tabs that come to name one file after both are open** do not share a buffer; one of them can show
    marks, the other says why not.
13. **The manual and some tab hovers call the feature "the verified re-check"** ("Rejected by the re-check: the
    verified re-check: …"); elsewhere "verified" alone is not used, since the word does not say by what.
14. **What a check reads while it elaborates is not an input**: a file `include_str` or an elaborator of the
    project reads, what an `#eval`, `run_cmd` or `initialize` block (of the file or of an imported module)
    reads when it runs, and the environment variables of the engine's process. A change of them gives no
    new check until the file, an import or the settings change, or the engine starts again
    (`docs/proved/MARKS.md`, "What is not detected", item 18).
