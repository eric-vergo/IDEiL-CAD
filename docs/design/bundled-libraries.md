# Libraries that come with the app

IDEiL carries some Lean libraries, compiled, so that any file can import them with no project set-up
and no network. The first is the CAD kernel: a loose file that says `import LeanKernel` elaborates
against leancad's `LeanKernel` library as the app holds it. The second is the CAD view's library
`CadView` (package `cadview/`, which needs leancad): a file that says `import CadView` gets the
command `#cad` (`docs/design/cad-command.md`). The third is the sketcher (package `sketch/`): a file
that says `import SketchView` gets `Sketch`, `SketchNumeric` and the command `#sketch`
(`docs/design/sketcher.md`). This note covers the list
(`lakefile.lean`), the build and the bundle (target `lean-libs`, `scripts/release-build.sh`), the
rules that decide which file gets a library (`Ideil/Project/Bundled.lean`), the native code
(`Ideil/Engine/Embedded/Plugins.lean`), and what trust and the release checks say about them.

## The list

`bundledLibs` in `lakefile.lean` names each library by its `lean_lib`, one line each:

```lean
def bundledLibs : Array Lean.Name := #[
  `LeanKernel,
  `CadView,
  `SketchView
]
```

`bundledInterpreted` names those of them that come without a plugin, now the sketcher alone. In the
process that evaluates `#cad`, Lean's interpreter looks for the compiled code of a constant by its
symbol, whichever package declared it. A plugin of the sketcher would put the symbols of a package named
`sketch` there, and `#cad` would have to give each constant under such a symbol the weaker label
(`CadView.Cad.appPackages`), also those of the sketcher itself. Without a plugin a solid made from a
sketch has the same label with the app's sketcher as with a project's. The price is time: the numbers
of a drag are worked out by the interpreter (`docs/design/sketcher.md`, "Numeric fits and dragging").

The package that holds a library must be a `require` of the lakefile. Everything else is derived
from Lake: the package, the modules, the plugin's file name and the other listed libraries that a
library needs (those whose package is among its package's transitive dependencies). The delivery verifier
in `scripts/cad-delivery.py` also has an independent list of allowed modules and native objects.
A change to either list requires a review of both.

## The build and the files

`lake build lean-libs` (not a default target) writes, for each listed library:

- its compiled modules (`.olean` only), copied into `.lake/build/lean-libs/<package>/`, so that the
  folder holds the modules of the listed libraries and nothing else of the package (an `.olean`
  that an earlier build copied and this one does not is removed);
- its plugin, unless it comes without one, `.lake/build/lib/lib<package>_<library>.dylib`, linked from the same objects as Lake's
  `shared` facet but with the install name `@rpath/<file>`, so that no path of the builder is in it;
- one line of `.lake/build/lean-libs/libraries.txt`:
  `<package> <plugin or -> <roots> <needed packages or ->`, the roots being the first components of
  the library's modules.

Lean's `.ilean` files and the sources are not shipped: an import reads only `.olean` files, and
go-to-definition into the library has no source to show.

The app carries 77 kernel, 36 command and 19 sketcher modules in `Contents/Resources/lean-libs`,
the plugins in `Contents/Frameworks`, and `cad-measure` and `cad-entry` in `Contents/MacOS`.
The CAD plugin also links the startup object, which has no module in the installed set.

## Where the app finds them

`Bundled.locate` looks only beside the program that runs (`IO.appPath`): never in a folder that a
project, a setting or the environment names. It takes the first of these folders that holds the
list, read as a control file (a regular file, not a link, with a size cap):

1. for a program in `MacOS`: `../Resources/lean-libs` (the app);
2. for a program in `bin`: `../lean-libs` (Lake's build folder, `.lake/build/bin`);
3. `lean-libs` beside the program: the terminal editor beside the app, which has a relative link
   into the app there (`scripts/build-manifest.py beside`), as it has for the worker.

The real path of that folder decides where the plugins are: `Contents/Frameworks` for a folder in
`Contents/Resources`, else `lib` beside it.

## Which file gets a library

`Bundled.offerFor` decides, when an engine is made for a file (`Ideil/Project/Engines.lean`). A
library is offered when all of these hold:

- **IDEiL's own engine, on IDEiL's toolchain.** Compiled modules belong to one Lean version. A
  project whose toolchain differs from IDEiL's in any way (another release, a release candidate of
  the same version, a nightly) gets none (`Refusal.toolchain`): the embedded and supervised engines
  run IDEiL's Lean, and a project on another toolchain is sent to the external engine, which runs the
  project's own `lean --server` and is given nothing (`Refusal.external`). A loose file is
  elaborated with IDEiL's Lean, so it gets them.
- **The project does not provide the library itself** (`Bundled.provides`). A project provides it
  when its package, a package of its manifest or a package that its lakefile requires has the
  library's package name (the lakefile counts for a project whose manifest Lake has not written yet),
  when a folder of the search path that Lake gives the file (or of the build folders of the project
  and its packages) leads to one of the library's roots as Lean resolves a root (`<root>/` or
  `<root>.olean`), or when the project, a source folder that its lakefile names (`srcDir`) or one of
  its packages holds the source of a root (`<root>.lean`, or a folder `<root>/` with something in it
  other than a `.DS_Store`), built or not. The project's copy is then the one that the file imports
  (`Refusal.ownCopy`); if it is not built yet the import fails as it would without IDEiL's copy. The
  lakefile is read as text, as the other project lookups of IDEiL read it (`Bundled.lakefileDecls`):
  a `lakefile.toml` through IDEiL's TOML reader, a `lakefile.lean` line by line, so a `require` or
  `srcDir` that a `lakefile.lean` computes is not seen. The source folders of the project's packages
  are not read.
- **Every library that it needs is offered** (`Refusal.needs`). A library compiled against IDEiL's
  copy of another library cannot be imported beside the project's copy of that library: the two
  would be two environments' worth of the same declarations, and the dependent's compiled code would
  call into the wrong one. So when a project provides leancad, a library that needs leancad is
  withheld too, and the note says to add it to the project's lakefile.

An offered library's folder goes on the search path after the project's own entries (Lake's answer,
then IDEiL's offer, then the toolchain's library; `Offer.searchPathAfter`, which both engines use),
so a module of the project is never replaced by one of the app. The offer is not part of the
project's setup record (`ProjectInfo.setup?`, Lake's answer), so a late answer of Lake does not
restart the engine for it, and the embedded engine's refusal of precompiled imports does not apply
to it: the library runs interpreted there. It is part of where the setup holds
(`Engine.SetupScope`): an engine that has the CAD library does not import it for a project that has
a copy of its own by then, and the document gets a new engine (`project-settings.md`).

When the import of a withheld library fails, `Bundled.withNotes` adds one information diagnostic at
the failed import with the reason and what to do: build the project (own copy), add the library to
the project's lakefile (another toolchain, a needed library withheld), or open the file with the
supervised engine (external engine).

## Native code

Each offered library's plugin is given to the engine apart from Lake's plugins, with the roots whose
import needs it (`Embedded.RootedPlugin`: the library's own roots and those of every offered library
that needs it). An import gets it when the header reaches one of those roots directly or through
a compiled library (`Embedded.pluginsFor`). Before initializing the header, the engine follows
the import names in the public `.olean` files selected by Lake or Lean's search path. It skips
the toolchain's own files by real path. It copies the names and frees each mapping without
running initializers. A verified CAD import starts the kernel and command before the
project's plugins. Other imports keep the project order. A file that does not import the library does not load its native code, and a plugin that
cannot be loaded affects only the files that import its library. Only a process that can host plugins
loads them (`Embedded.takePlugins`: the shared-runtime worker `ideil-engine-rt`); the built-in worker
and the embedded engine leave them out and run the library interpreted, which gives the same results
for a library written in Lean (leancad has no `@[extern]` or `implemented_by`). Not loading a plugin
is always sound: the library then runs interpreted.

To prepare a private compiler from an independently verified application, run
`Contents/MacOS/cad-entry --prepare NEW_DIRECTORY TOOLCHAIN` with two absolute paths.
Choose a new directory outside the application, the project and the pinned toolchain.
Its parent must exist. Use the resulting `bin/lean` and `bin/lake` directly. Preparation
checks the application inventory against the compiled records and copies the matching
compiler, plugins, measuring program, modules and notices. It links the shared runtime
and companion tools from the existing toolchain. Neither installation changes.
`scripts/cad-distribution.sh` uses the same entry on a development build.

The launcher and engines assume independently trusted, stable installations. A broken
alias, compiler link or required runtime stops the launcher. A failure confined to CAD
leaves ordinary compilation available. Without confirmation, the command can report
at most approximate values and gives the reason. Unrecognized compiler options and
incremental snapshots use the ordinary compiler without a CAD authorization.

`CadPins` identifies these inputs and the measurement executable. Each managed invocation
gets its own locked launch record under `cad-compiler/launch` in the private directory.
The launcher removes the record and the private working files when the child exits.
The first plugin installs a single built-in elaborator before the shell imports project
modules. A setup file is read from the checked snapshot.

The private Lake entry links the pinned Lake library. It uses the toolchain parser,
including options before and after the command. `lake env lean` and `lake env lake`
use the absolute private entry points. Explicit paths and other delegated commands
retain the stock toolchain environment. A program invoked by path has its own
policy for reusing old output. In particular, running the stock Lake executable
by absolute path with `--old` can replay an earlier exact report after the
library search order changes. That report describes the earlier compilation.
The private driver sets `weak.cad.compilation` on compiler jobs. It qualifies
the volume, area and boundary with “at compilation” and explains replay in
the same saved message. This flag affects wording only and cannot authorize a
calculation. A saved line cannot say who will print it later. Stock and private
Lake can both print “Replayed”. A log saved before the qualification was added
still has its original wording.
Use the private entry to check the current project. It requires content traces even if
`--old` asks Lake to rely on timestamps. Build jobs keep the verified toolchain
record for the sysroot, sources, archive tool and linker, replacing only the Lean
frontend. The launcher preserves program arguments.

`CadEntry.Driver` loads the workspace for `build`, `query`, `query-kind`, `setup-file`,
`exe`, `exec`, `test`, `lint`, `lean`, `shake` and `samply`. It wraps the workspace's
module setup job. The other commands use the stock handlers, including the
sandboxed checker. Version-specific adaptations live in the driver alone.

A module or file can measure when its imports lead to a module of `CadView`,
directly or through any number of other modules. Without that import the command
does not exist. The job of such a module examines the source that Lake selected,
up to eight MiB. When the editor lexer finds a possible `#cad` command outside a
comment or string, the job mixes one extra input into this module's trace. Lake
tracks all the usual inputs and dependencies. A private build of one target leaves
the modules that lead to no bundled module compatible with each other, with pinned
Lake and with editor setup when the imports have corresponding Lake jobs or use the
verified libraries. A module whose imports lead to a bundled module also carries the
identity of the installed library (below), so pinned Lake finds it out of date and the
editor's lookup asks the private driver. Verified libraries stay on the module path
for ordinary wrappers importing `CadView`. A private weak option in each module setup withdraws
startup for ordinary jobs. If a macro generates a command the scan missed, or the
source is unavailable to the scan, the command can give at most an approximate
report with the reason. The scan cannot authorize a result, and the checks of the
imports below do not use it. Setting `IDEIL_CAD_STOCK` also withdraws startup.

A private trace key can replay a diagnostic only with evidence from the compilers
that produced the build. The launcher claims a record in its private directory.
The record identifies the installation, command, compiler, inherited search path
and workspace. Each selected compiler starts an incomplete entry and completes it
only on success after the startup plugin confirms installation of the command.
The entry records the effective search path and a digest of the setup snapshot.
Before reusing the trace key the launcher verifies the helper, repeats the protected
root lookups on those paths and requires the original setup bytes. Lake still
checks the build inputs. A compiler marks its startup record before the first
CAD command uses the host. A missing or incomplete record, concurrent claim or
failed check gets a fresh trace. A CAD target may need to rebuild. No-build jobs
inspect the same record without claiming it or allocating a compiler directory.
Lake can exit directly when it would need to rebuild a dependency.

A trace covers the imports that the workspace declares. The verified toolchain and
installation supply others. Any other import is untracked. A manually compiled
module in the project library directory can change without changing Lake's inputs,
and a wrapper's compiled definitions may depend on what its tactics read there at
elaboration. Compiling only the client again would measure an old definition.

`CadEntry.Imports` places an import without a Lake job by the file that the
effective search path gives, with links resolved. That path holds the library
folders of the workspace, for a file also the folders of `LEAN_PATH`, then the
bundled modules and the toolchain's library. A file in the toolchain's library
belongs to the toolchain. A file in the folders of the bundled modules, or a copy
with their recorded contents, belongs to the installation. Names decide nothing: a
project's own module `Lake` in an earlier folder is a module of the project. When
the project can supply a name of the toolchain or of the bundled modules, the check
also follows the imports that their compiled files record.

The setup job of each module combines the state of its imports, whose jobs are
complete by then. A module compiled from an untracked import gets a fresh input in
its trace when it can measure, or when something requested can measure with it, so
the build compiles it again, wrappers included. The driver finds these modules from
the headers under the requested targets when it meets the first untracked import.
The order of the targets does not matter. Other modules keep their ordinary traces
and their saved outputs. For `lean` and `setup-file` the client can be a file
outside the named targets. The driver checks the header of that file against the
same jobs before the compiler starts or the setup is printed. With `--no-build` the
command names the untracked import and the remedy, prints no measurement, compiles
nothing and exits with status 3. Declare the import in Lake and rebuild to restore
ordinary checks and reuse.

A build takes the untracked file as supplied, unless a build of Lake made it: a trace
of Lake then stands beside it or beside one of its parts, or beside the file that it
links to. Lake names the trace of a file that a target builds after the whole file
(`.olean.trace`), and those of a module after the module (`.trace`, `.ir.trace`). Lake
made the file from a source, and no job of the command checks it against that source,
so it can be out of date. It is so for the root of an executable, which Lake does not
build for an import; for an import that the file system matched although it is spelled
differently from a module of a library; for a module whose library has left the
lakefile, or whose source is gone; for a module that a custom target compiled; and for
a module that another project built, found through `LEAN_PATH`. A requested module or
file that can measure stops and names the import with its remedy, in a build too, also
when the file happens to be current.

A file that was compiled by hand has no trace and stays as supplied: every build that
measures with it compiles the measuring module again from the file as it is, and a run
that may not build refuses. No source is known for it, so its numbers are about the
file alone. A target that writes a compiled file and no trace at all cannot be told
from this, and its file is not checked against its source.

If that file was itself compiled against another module of the project, tracked or
not, nothing shows that the two agree, and Lake cannot compile it again. The command
then names both and stops, in a build too. The same holds for a module of the
workspace that a bundled module reads under a name of the installation, unless the
client imports it as well. A client also stops if a module below it kept its ordinary
trace over an untracked import.
No record of these checks outlives the command.

A module of the project that was compiled without a trace record of the installation
can have values of an earlier library built into it. Lake records nothing of the
bundled modules, so the driver does: the trace of every module whose imports lead to
one takes the identity of the installed files (`CadInstall.identity`). After the
installation changes, a build repeats these modules and a run that may not build
refuses them, the editor's lookup included. A project none of whose imports lead to a
bundled module keeps its traces, and so does the part of a project that uses only its
own copy of leancad. An untracked module that was compiled against a bundled module
cannot be repeated: a requested module or file that can measure stops and names it, in
a build too.

Lake's trace of a module of the module system does not always hold the compiled code
that runs while the module is compiled. A wrapper can then pick a number through such
code and keep the old one after the code changes. Lake drops compiled code only
behind an `import all`: for an importer of such a module it traces the public file
alone of each plain import below. Code runs through what an `import all` reaches only
where some statement is `meta import all`, in the module itself or below it. With
`compiler.postponeCompile` a second step compiles after elaboration, under a trace of
its own that lacks compiled code behind any `import all`. So a module below a
requested measurement also takes the complete trace of its direct imports, which
holds the compiled code of every module below them, in two cases:

- its header or its imports lead to a `meta import all`;
- its own options postpone compilation, and its header or its imports lead to an
  `import all`.

The first case rests on a comparison of what Lean loads with what Lake traces over all
import graphs of two to four modules, without the option. The second rests on the case
that the tests build. A module whose row the command does not have counts as leading
to both kinds of statement. Other modules keep the trace of Lake, byte for byte, so a
fetched package without these statements keeps its cached build. Pinned Lake, and a
build that measures nothing with such a module, expect the trace of Lake: they compile
the module again after a build that measured with it, and after a change of that code
they can keep it as it was. A later build or run that measures compares the complete
trace again, and so does a lookup of the private driver.

`lean FILE` and `lake env lean FILE` give the private compiler whatever compiled
imports are on the path, so every result of such a run, theorems included, is about
those files; `lake lean FILE` checks the imports first and is the one to use. Plugins,
`needs`, custom targets and files that a module reads at elaboration (`include_str`)
keep Lake's own rules, since they are not imports.

Only a successful standalone TOML build without dependencies, overrides or
bootstrap can keep a record after a compiler used the CAD host. For dynamic
configurations, the launcher cannot predict the next search path without
executing project code. A key survives only if every recorded compiler completed
without consulting the host.

Editor setup runs `lake --no-build setup-file`. For a file whose header names
`CadView`, and before each import that leads to it (`project-settings.md`, "The
question before an import of `CadView`"), the answer comes from the matching
application's driver alone: it knows the traces described above, and Lake of the
toolchain can take a module as current that ran old code while it was compiled. For
every other file the editor runs Lake of the toolchain first. An import that itself
measures a solid can need its extra input even several layers down the import chain,
so on a stale-build exit the editor can retry inside the driver, within the same
lookup and deadline. The pinned toolchain is checked before the driver runs. The
driver also handles private `lake --no-build setup-file`. Both make the checks of the
imports described above.
It asks Lake for each module's actual trace path, including in a custom build
directory. A trace within the workspace can supply a random salt. The driver
reconstructs the expected label from its distribution record, pinned toolchain,
real workspace, configuration and salt. It accepts only a matching label.
The configuration limit is one MiB. An unreadable or larger configuration
cannot validate a private label. Ordinary modules still get the normal lookup.
This lookup runs without builds or diagnostic replay. The driver suppresses the
job monitor's output even on strict failures, preserving the failure level and
status. The label grants no authority to measure. Lake must accept the complete
inputs of every dependency.
The editor reads the resulting options and checks the document itself.

The answer before an import names each module that Lake checked for the file, with
its compiled file. The engine follows the project's compiled import graph from the
header and compares each module with these names and files. An untracked import
such as an undeclared dependency of a wrapper stops the check with the name
and a rebuild instruction. Lake's success alone cannot certify what that wrapper
read. The names come from this answer and not from the one that made the engine, so a
module that was declared and built since then is a tracked one. Other Lean files
retain their ordinary imports.

In a recognized project the CAD command, also behind a compiled wrapper, is thus
imported only with a setup that Lake confirms at that moment. Missing, invalid or
stale settings, and a source or build product that Lake takes as out of date, leave
the reason in the file and no measurement. The terminal editor
resolves the same application through the link to the bundled libraries. A project
change during a diagnostic query discards its answer. This includes a new
workspace for a loose file, a rebuild or removal of a module after import,
even with identical project settings. The CAD worker checks settings before
reuse. A pending edit can finish in its existing worker. The import baseline
is checked when that version finishes, before asking for geometry and again
before giving the answer. The worker records geometry without running
the evaluator, including when the project disables evaluation. Loose files use
their ordinary defaults.

The settings of an engine hold for the loose files, or for the files of one project
with the settings files as Lake read them. The option `weak.ideilCadSetup` carries this
to the engine, and each import of `CadView` compares it with the file that is open then
(`project-settings.md`, "Where a setup holds"). Every engine that the app starts for a
file has the option. An engine that somebody starts by hand without it
(`ideil-engine --serve`) asks nothing. It does not refuse `CadView`,
not even with an untracked import, and its measurements are about the compiled imports on
the search path of its command line, as with `lean FILE`.

Sixteen slots hold up to one MiB each with at most 128 setup records per build.
Exceeding a limit or replacing a slot costs a rebuild.

In the engine, `Embedded.CadHost` checks the effective imports and starts the same installer
on demand. The shared worker loads the verified command before any project code. A previous
unclassified native import retires eligibility. The built-in worker interprets the protected
modules and retires eligibility before any extra dynamic library load. A command can report
an exact measurement only while its lease on the document holds: the engine has its permit, the
import is the present one, and the text up to the end of the command is the present one
([CAD measurement data](cad-measurement.md), "The text and the import of a result"). The
supervisor checks the permit of the current worker while waiting and before returning
diagnostics for its current version. A revoked engine or worker cannot show cached
results again when trust returns. The app never retries elaboration on a different
runtime to obtain a measurement.

A plugin given to an import is in the process's record of loaded libraries with its stamp
(`Embedded.loadedLibs`): `Engine.inputs` reports a plugin replaced on disk, and
`Engine.loadedLibs` (`ideil-engine --loaded-libs`) lists the record. The record is made when the
import is given the plugin, so a plugin whose load failed stays in it; the header then has the error
of the load.

## Two copies in one process

The compiled code of Lean 4.36 has symbols scoped by package (`_lp_<package>_…`, and the module
initializers `_initialize_<package>_…`). The app's plugin has only `_lp_leancad_…` symbols and
`_initialize_leancad_…` initializers. So:

- A copy of the kernel's modules in **another package** (a project's own `LeanKernel` stand-in, say)
  does not meet the app's copy, even with the app's plugin loaded in the same process: each runs its
  own code.
- A copy in the **same package** (another version of leancad itself) would meet it: with the app's
  plugin loaded, the interpreter would run the app's native code for the project's declarations of
  the same names, and give wrong results without a message. What prevents this is `Bundled.provides`
  when the engine is made: a project whose package, manifest or lakefile names leancad, or whose
  folders hold a root of the library, is not offered the app's copy, so the app's plugin is never
  given to its files. A worker's search path and plugins are fixed when it starts, and `provides`
  reads the project again for each new engine, so a leancad that the project adds later is not on
  the search path of a worker that has the app's copy.
- **The scene format in the editor's process.** The editor's programs link the scene format's
  modules (`docs/design/cad-view.md`), with symbols scoped by the package `cadview`. That is safe
  because the admitted modules import only one another and Lean's core library (the rows
  `pure-layer UI Scene` and `isolated cadview` of `scripts/layers.txt`), declare no initializer, no
  option, no syntax category, no environment extension, no attribute and nothing exported or
  external (a check of `scripts/product-check.sh static` refuses a source that adds one), and no
  engine in the editor's process meets another copy of the package: the built-in engine refuses
  each text whose imports reach a project's own `cadview` (one that `Bundled.provides` finds),
  since its interpreter could run the editor's native code for the project's declarations of the
  same names. Every text it would elaborate is checked before it gets it: the open, a tab switch
  to another file of the project, an edit, a reload, the saved text of a re-check or an audit, and
  the last text again at a restart (`EngineBridge.guardEmbeddedCad`, `embeddedCadRefusal?`,
  `Ideil.Project.BundledReach.reaches`: the project's source headers read from the text's imports,
  at most 20 000 modules and 256 KiB of each header). Only an edit whose header is unchanged since
  the last text that passed is not checked again, because the engine imports nothing for it. A
  refused text is not elaborated, and the refusal is the error of that step; a text that reaches no
  module of the project's copy is elaborated as before. The engine's programs link no module of
  `cadview`.
- `Embedded.pluginClash?` covers one more case only: two plugins with one file name from two folders
  (two builds of one library) given to one process; the import fails with a header error that says
  so. leancad's lakefile does not precompile its modules, so a project that requires leancad builds
  no plugin of its own, and this check does not see that case: `provides` does.

## Trust

Nothing changes in the trust rules (`docs/design/workspace-trust.md`). The offer is made inside the
engine's creation, which runs only with a permit for the file's workspace (or the loose file), and
the plugin is loaded by the same import path as Lake's plugins, inside the engine's process. A
restricted folder starts no engine, so nothing of the app's libraries is read or loaded for it. The
folder and the plugins are found from the running program's own location only; the project
decides only whether IDEiL offers its copy, never where IDEiL's copy is read from.

## The private compiler and Lake

To use the command outside the editor, start with a trusted app, its matching toolchain
and a new directory in a private folder. Give absolute paths for all three. Keep the
installation and toolchain unchanged while they are in use. Then work in the folder of
a project. For a single file, a `lakefile.toml` that only gives a name is enough: the editor asks
Lake nothing about a file outside each project, so such a file gets no warning about its imports.

```sh
"$app/Contents/MacOS/cad-entry" --prepare "$new" "$toolchain"
cd "$project"
"$new/bin/lake" lean Example.lean
"$new/bin/lake" build
```

The launcher checks the files and prepares two private entry points outside the app.
The first Lake command measures one file and the second builds the project. Both check
the imports first. The installation supplies `CadView` and leancad. A project that
declares leancad itself imports `LeanKernel` beside `CadView`. Stock Lean remains
available. With an ordinary import it can report only approximate measurements.

The warning of the editor that imports are not built names a module that is out of date and
advises Build (F7) or `lake build <module>`. The toolchain's Lake cannot compile a module over a
bundled module, and writes no complete trace of the imports, so the settings lookup of the
private Lake says in a line of its own when either stands in the way
(`CadInstall.privateLakeHint`). In an installed app two things then run the private Lake:

- **Build (F7)**, for a module that a plain `lake build` compiles. Before a build starts, the
  editor reads in the sources of the project whether a module that this build compiles leads to
  a bundled library (`Ideil.Project.buildLake`, `Bundled.search`: from the default targets, or
  from every Lean file of the project when the lakefile does not show them all). If so, it runs
  `cad-entry --lake TOOLCHAIN build`, and the Build panel shows the module, the library and the
  command. Every other build runs the toolchain's Lake, so a project without the library never
  prepares the private one. Neither does a blueprint command (`lake exe vbp …`), which always
  runs the toolchain's Lake.
- **One command for a shell**, which the warning gives for each other module:
  `cad-entry --lake TOOLCHAIN lean FILE` in the folder of the project. The warning gives it too
  when the module is a default target and its import is out of date for the file alone
  (`CadInstall.privateFileHint`). That is a module which leads to no bundled library, below a
  file that can measure: only a check of that file asks for the complete trace, and a build of
  the default targets leaves the module as it is.

`cad-entry` is the launcher of the installation. Its option `--lake` prepares the
private compiler once for each installation and toolchain in `cad-lake/` of the app's cache
folder, puts it in place in one step, checks that the program there is the installation's own,
and gives it the remaining arguments. Only an installed app can prepare it, so the warning of a
development build gives no command.

A development build of the app runs the toolchain's Lake for every build of a project.

A private Lake is a folder of some hundred MB. Its name has the identity of the library, and one
hash of the launcher and of the toolchain's path (`CadPrepared.folderName`), so an app that was
updated prepares another one. It then removes the folders with such a name whose launcher is gone
or is another program now (`CadPrepared.clean`). These stay:

- the folder of an app that is still installed;
- one that is in use: each run of `--lake` holds a lock on its folder, and no folder goes while a
  program runs from it;
- everything else in the cache folder, every link, and what a link leads to.

A preparation works in a folder with its process id after the name. The next preparation removes
such a folder when that process is gone. The run says on its error output when it prepares a
private Lake and which folders it removes.

## The release and its checks

The product uses the sealed build. The test flavour uses the private sandbox of phase A.
Both run `scripts/cad-delivery.py` in dependency order with local ad hoc signing.

1. Choose the signing policy. Build the helper alone and check its exact module and object
   lists. Keep the link and sign a private copy. Its receipt supplies the input to
   `CadView.Cad.MeasurePin`. In development with no receipt the pin identifies the original link.
2. Build `lean-libs` with the helper pin. Check both link maps, the install names and the
   kernel dependency. Sign separate copies in `.lake/build/cad-final` and publish the plugin
   receipt. None of these three signed files is changed in assembly.
3. Build the hosts. `Ideil.Engine.CadPins` identifies the staged helper, modules, list,
   plugins and both tools. `Ideil.Engine.RuntimePins` adds the five runtime libraries.
   `scripts/CadInventory.lean` reads the compiled records. The verifier compares the entire
   ordered records with the actual files and checks the input objects of every host.
   The shared-runtime launcher contains only system code and loads the checked library.
4. The seal or the test manifest records the link evidence and the inventory. Assembly
   copies the inventory to `Contents/Resources/cad-inventory.json`. After signing the app,
   verification compares the protected bytes again, checks each host against its link
   with the signature and stamp removed, then checks the signature and stamp separately.
   It follows the terminal editor's relative links into the same installation.

- `scripts/product-check.sh static` checks the test hooks in every program and plugin and
  the exact initializer list of the helper and each plugin. Among the other programs only
  the editor's programs (the app's `IDEiL`, `ideil-gui-product`,
  `ideil-product`, and the terminal editor `ideil` that a release copies from `ideil-product`)
  link the modules of the CAD scene format, exactly those that `scripts/layers.txt` puts in the
  layer `Scene`, matched by whole components of the name (Lean writes a `_` inside a
  component as `__`, so `CadView.Scene_X` is not one of them). Every other module of `cadview`,
  every module of leancad, and every module of `cadview` in the engine's programs (`ideil-engine`,
  `ideil-engine-rt`, `libideil_engine.dylib`, which load the plugin) stay refused. The check also
  reads the sources of the admitted modules and refuses one that declares an `initialize` or
  `builtin_initialize`, an `@[init]` or `@[builtin_init]`, a `register_option` or
  `register_builtin_option`, a `declare_syntax_cat`, an environment extension, an attribute, or
  anything `@[export]` or `@[extern]`. Its self-test plants each case.
- `scripts/build-manifest.py`: the output manifest lists the files; `paths` finds no home path in the
  plugin; `beside` makes and checks the terminal editor's link to the folder.

## Tests

- `tests/engine/run.sh`, lane `bundled` (fixtures `tests/fixtures/bundled/`): a loose file's
  `#eval` of a volume gives the exact closed form in the embedded engine, the shared-runtime worker
  and the built-in worker; the shared-runtime worker's record names the plugin; a loose file that
  imports nothing of the app runs in the shared-runtime worker without the plugin; a project with its
  own `LeanKernel` gets its own copy (built) or a failed import with the note (not built); a project
  on a release candidate gets no library and a note that names both toolchains, in IDEiL's engine
  and in the external engine.
- `tests/engine/cad_hosts.py`, lane `cadhosts`: the private compiler, the private Lake and both
  workers. `python3 -I tests/engine/cad_hosts.py --only NAME` runs one of its groups on imports
  alone: `generated-wrapper` (a module between the command and an untracked import, changed and
  clean, by every route), `untracked-chains` (an untracked module compiled against another module),
  `outer-path` (untracked modules of a dependency and of `LEAN_PATH`), `setup-header` (a header
  given to `setup-file`), `toolchain-import` and `toolchain-names` (toolchain modules, and project
  modules in their names), `own-leancad`, `document-spellings` (one file, one project's settings),
  `plain-project` (a project without CAD as under stock Lake), `stale-names` (the module that an
  editor names, and the command or the build that it advises, run as it stands),
  `other-installation` (a module of another installation's library in both editors),
  `start-memory` (what a worker keeps of the import of its start), `start-order` (the command before
  the compiled code of a project), `start-files` (the small module `CadView.Cad.Start` of another
  build in an installation), `prepared-lakes` (which folders of private Lakes a new one replaces) and
  `running-engine` (the next file of an engine that runs, over a module that only the private Lake
  knows as old, also when the project gets a folder with the library's name meanwhile).
- `LeanTests/PrivateLake.lean` (`ideil-engine-test --lake-setup`): which builds need the private
  Lake, when the warning says Build (F7), and the rules of the folder of private Lakes on small
  stand-ins. `tests/pty/test_project_settings.py`, `InstalledAppTest`: F7 in the terminal editor
  beside an application folder, with a module over `CadView` and without one.
- `LeanTests/BundledLibs.lean` (stub suite): the list's form, where the app finds its libraries
  (the bundle, Lake's build folder, the terminal editor's link, a list that is a link), the rules of
  `decide` and `provides` (package name, manifest, a malformed manifest, the lakefile's requires and
  source folders, search path, sources), the order of the search path and of the plugins, which
  header gets a plugin, the worker's arguments for the plugins, the notes, and the refusal of two
  plugins with one file name.

## Alternatives not taken

- **Linking the kernel into the engine programs.** It would make every engine process carry the
  kernel, would put the app's native code beside a project's own copy of leancad in one process, and
  would give the external engine nothing; the plugin is loaded only for a file that is offered the
  library and imports it.
- **Loading the plugin for every file that is offered the library.** Simpler (the plugin goes with
  Lake's plugins), but every loose file would load the kernel's native code and run its initializers,
  and a plugin that cannot be loaded would break the header of every such file.
- **Offering the libraries before the project's path.** The app's copy would replace a project's own
  copy, or a project module of the same name, without a word.
- **Shipping the sources and building on first use.** It needs a writable folder, a build per
  toolchain change and time at first open; the compiled modules serve every file at once.
