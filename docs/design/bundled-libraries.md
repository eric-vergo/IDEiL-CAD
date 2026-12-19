# Libraries that come with the app

IDEiL carries some Lean libraries, compiled, so that any file can import them with no project set-up
and no network. The first is the CAD kernel: a loose file that says `import LeanKernel` elaborates
against leancad's `LeanKernel` library as the app holds it. This note covers the list
(`lakefile.lean`), the build and the bundle (target `lean-libs`, `scripts/release-build.sh`), the
rules that decide which file gets a library (`Ideil/Project/Bundled.lean`), the native code
(`Ideil/Engine/Embedded/Plugins.lean`), and what trust and the release checks say about them.

## The list

`bundledLibs` in `lakefile.lean` names each library by its `lean_lib`, one line each:

```lean
def bundledLibs : Array Lean.Name := #[
  `LeanKernel
]
```

The package that holds a library must be a `require` of the lakefile. Everything else is derived
from Lake: the package, the modules, the plugin's file name and the other listed libraries that a
library needs (those whose package is among its package's transitive dependencies). Adding a
library is one line in this list; no script, test list or check names a library.

## The build and the files

`lake build lean-libs` (not a default target) writes, for each listed library:

- its compiled modules (`.olean` only), copied into `.lake/build/lean-libs/<package>/`, so that the
  folder holds the modules of the listed libraries and nothing else of the package (an `.olean`
  that an earlier build copied and this one does not is removed);
- its plugin, `.lake/build/lib/lib<package>_<library>.dylib`, linked from the same objects as Lake's
  `shared` facet but with the install name `@rpath/<file>`, so that no path of the builder is in it;
- one line of `.lake/build/lean-libs/libraries.txt`:
  `<package> <plugin or -> <roots> <needed packages or ->`, the roots being the first components of
  the library's modules.

Lean's `.ilean` files and the sources are not shipped: an import reads only `.olean` files, and
go-to-definition into the library has no source to show.

In the app the folder is `Contents/Resources/lean-libs` and each plugin is in
`Contents/Frameworks`. For leancad this adds 128,269,688 bytes of compiled modules (46 files) and
13,942,032 bytes of plugin, uncompressed.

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
  when its package or a package of its manifest has the library's package name, when a folder of the
  search path that Lake gives the file (or of the build folders of the project and its packages)
  leads to one of the library's roots as Lean resolves a root (`<root>/` or `<root>.olean`), or when
  the project or one of its packages holds the source of a root (`<root>.lean` or `<root>/`), built
  or not. The project's copy is then the one that the file imports (`Refusal.ownCopy`); if it is not
  built yet the import fails as it would without IDEiL's copy.
- **Every library that it needs is offered** (`Refusal.needs`). A library compiled against IDEiL's
  copy of another library cannot be imported beside the project's copy of that library: the two
  would be two environments' worth of the same declarations, and the dependent's compiled code would
  call into the wrong one. So when a project provides leancad, a library that needs leancad is
  withheld too, and the note says to add it to the project's lakefile.

An offered library's folder goes on the search path after the project's own entries (Lake's answer,
then IDEiL's offer, then the toolchain's library), so a module of the project is never replaced by
one of the app. The offer is not part of the project's setup record (`ProjectInfo.setup?`, Lake's
answer), so a late answer of Lake does not restart the engine for it, and the embedded engine's
refusal of precompiled imports does not apply to it: the library runs interpreted there.

When the import of a withheld library fails, `Bundled.withNotes` adds one information diagnostic at
the failed import with the reason and what to do: build the project (own copy), add the library to
the project's lakefile (another toolchain, a needed library withheld), or open the file with the
supervised engine (external engine).

## Native code

Each offered library's plugin goes into the plugins of the engine's process, after those of the
project and after those of the libraries it needs. Only a process that can host plugins loads them
(`Embedded.takePlugins`: the shared-runtime worker `ideil-engine-rt`); the built-in worker and the
embedded engine leave them out and run the library interpreted, which gives the same results for a
library written in Lean. A loaded plugin is in the process's record of loaded libraries with its
stamp (`Embedded.loadedLibs`): `Engine.inputs` reports a plugin replaced on disk, and
`Engine.loadedLibs` (`ideil-engine --loaded-libs`) lists the record.

Two copies of one package in one process are refused: an import that would load a plugin whose file
name is that of a plugin the process loaded from another path (or two such plugins at once) fails
with a header error that says so (`Embedded.pluginClash?`). A project that requires leancad builds
`libleancad_LeanKernel.dylib` in its own folder; a process that loaded the app's copy does not load
it too. A process starts with one decided list of plugins, so the case arises only when one process
is given both.

## Trust

Nothing changes in the trust rules (`docs/design/workspace-trust.md`). The offer is made inside the
engine's creation, which runs only with a permit for the file's workspace (or the loose file), and
the plugin is loaded by the same import path as Lake's plugins, inside the engine's process. A
restricted folder starts no engine, so nothing of the app's libraries is read or loaded for it. The
folder and the plugins are found from the running program's own location only; the project
decides only whether IDEiL offers its copy, never where IDEiL's copy is read from.

## The release and its checks

- The sealed build builds `lean-libs` with the product programs; its seal lists the digest of every
  compiled module, of the list and of each plugin, and the normalised digest of each plugin
  (`scripts/sealed-build.sh`).
- The assembly copies the list, every compiled module and each plugin that the list names into the
  bundle, each compared with the seal as it is copied (`take_libs` in `scripts/release-build.sh`); a
  test bundle takes them from the test build of phase A.
- The final verification requires the list, compares each file of `Contents/Resources/lean-libs` with
  the seal, requires every sealed module and every plugin the list names to be there, and compares
  each plugin as a program, signed as a library (`scripts/release-data.py final`).
- `scripts/product-check.sh static` refuses a program of the app that links a listed library (a
  module initializer under a listed library's name): a library is offered as compiled modules and a
  plugin, never linked.
- `scripts/build-manifest.py`: the output manifest lists the files; `paths` finds no home path in the
  plugin; `beside` makes and checks the terminal editor's link to the folder.

## Tests

- `tests/engine/run.sh`, lane `bundled` (fixtures `tests/fixtures/bundled/`): a loose file's
  `#eval` of a volume gives the exact closed form in the embedded engine, the shared-runtime worker
  and the built-in worker; the shared-runtime worker's record names the plugin; a project with its
  own `LeanKernel` gets its own copy (built) or a failed import with the note (not built); a project
  on a release candidate gets no library and a note that names both toolchains, in IDEiL's engine
  and in the external engine.
- `LeanTests/BundledLibs.lean` (stub suite): the list's form, where the app finds its libraries
  (the bundle, Lake's build folder, the terminal editor's link, a list that is a link), the rules of
  `decide` and `provides`, the notes, and the refusal of a second copy of a plugin.

## Alternatives not taken

- **Linking the kernel into the engine programs.** It would make every engine process carry the
  kernel, would mix the app's copy with a project's own in one process, and would give the external
  engine nothing; the plugin is loaded only for a file that is offered the library.
- **Offering the libraries before the project's path.** The app's copy would replace a project's own
  copy, or a project module of the same name, without a word.
- **Shipping the sources and building on first use.** It needs a writable folder, a build per
  toolchain change and time at first open; the compiled modules serve every file at once.
