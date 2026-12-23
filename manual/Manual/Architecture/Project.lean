/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Manual.Figures.Arch
import Manual.Figures.Legend
import VersoManual
import Manual.Meta
import Ideil.Project.Workspace
import Ideil.Project.Setup
import Ideil.Project.DefaultTarget
import Ideil.Project.Engines
import Ideil.Project.Bundled
import Ideil.Project.Links
import Ideil.Project.Build
import Ideil.Project.Tree
import Ideil.Project.Ignore
import Ideil.Project.Search
import Ideil.Project.Git
import Ideil.Project.ConfigDir
import Ideil.Project.Config
import Ideil.Project.Session
import Ideil.Project.ThemeFile
import Ideil.Project.ScratchFile
import Ideil.Project.Recovery
import Ideil.Project.Ilean
import Ideil.Project.IleanRefs
import Ideil.Project.WorkspaceSymbols
import Ideil.Project.Trust
import Ideil.Project.CadWorker
import Ideil.UI.App
import Ideil.UI.EngineBridge

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open IdeilManual

#doc (Manual) "Project Services" =>
%%%
tag := "arch-project"
htmlSplit := .never
%%%

`Ideil.Project` is all that IDEiL knows about the folder in which it works:

* the Lake workspace and its toolchain, and the search path that a Lean file uses
* builds
* the file tree and quick open
* search and replace in the full project
* git
* the settings and session files.

Its modules are the side of the editor that touches the file system and runs programs. They do
this always through the runtime of IDEiL ({ref "arch-rt"}[The Runtime Layer]). A background job
always calls them, never the UI thread. The reducer of the editor asks for the work as a command,
and the answer comes back as an event ({ref "arch-overview-reducer"}[The Pure Reducer]).

The blueprint, the in-process web server, the manual and the web viewer are also project services.
They have their own chapter, {ref "arch-sites"}[Blueprints and Sites].

# Workspaces and Lake
%%%
tag := "arch-project-workspace"
%%%

IDEiL does not link Lake. All that is specific to Lake goes through the `lake` program. Thus IDEiL
runs the Lake of the toolchain of each project. A fault or a long operation in the `lake`
process never stops the editor.

: Finding the workspace

  {name}`Ideil.Project.find?` walks up from a file to the nearest directory with a
  {file}`lakefile.lean` or `lakefile.toml`, and reads its {file}`lean-toolchain`. Without that
  file, it uses the toolchain that elan selects for the folder ({api}`Ideil.Project.ElanToolchain`,
  {name}`Ideil.Project.ElanToolchain.forDir`). IDEiL reads the settings and toolchains of elan, and
  never changes them.

  {name}`Ideil.Project.engineWorkspace?` then goes up more while the enclosing workspace includes
  the found workspace as a package (a path dependency, or a package under `.lake/packages`). That
  is the workspace that Lake and the Lean server use from the root. Thus IDEiL never resolves the
  manifest of a nested package itself by mistake.

  The walk of `find?` uses the physical path of the folder. When this path goes through no
  workspace, the walk uses the path as it is spelled. `engineWorkspace?` looks on the spelled path
  first, and then on the physical path. Thus a folder of sources outside each project, or a package
  behind a symbolic link, gets the settings of the project that links to it. Workspace trust then
  asks about the two places. When an import fails behind a link that leads into a different project,
  {name}`Ideil.Project.withLinkNote` adds a note that names the link and the two projects.

: The toolchain

  {name}`Ideil.Project.toolchainBin?` resolves the {file}`lean-toolchain` of the project to the
  toolchain directory of elan. Thus `lake` and the external engine run the project's own
  toolchain by full path, and do not depend on the default of elan.

  The {file}`lean-toolchain` of the project goes through the same resolver as the default of elan
  ({name}`Ideil.Project.ElanToolchain.resolveName`). Thus the short forms of elan (`v4.34.1`) and
  its channels (`stable`: the newest installed release) work as in a terminal. IDEiL finds the
  overrides of elan and the {file}`lean-toolchain` files of parent folders along the real path.

  The directory is one path component under `toolchains/` ({name}`Ideil.Project.toolchainDir?`).
  IDEiL refuses a name that starts with `.`, such as `..`, with a message. It does not resolve such
  a name outside the folder. IDEiL flags a project on a Lean version other than its own 4.36
  ({name}`Ideil.Project.Workspace.foreignToolchain?`). Only the external engine can check such a
  project ({ref "arch-engine-external"}[The External Engine]).

  IDEiL reads these files before the folder is trusted, so it reads them as untrusted input. Each
  control file goes through {name}`Ideil.Rt.IO.readControl`. These files are {file}`lean-toolchain`,
  the probe of the lakefile, the probes of {file}`lake-manifest.json` and of the package overrides,
  and the `settings.toml` of elan.

  `readControl` reads only a regular file. It opens the file without following a link and without
  blocking. It reads up to a cap: {name}`Ideil.Rt.IO.controlFileMax` (4 KiB), or 64 KiB for the
  settings of elan ({name}`Ideil.Project.ElanToolchain.settingsMax`). Thus a FIFO, a device, a link
  or a very large file cannot stop the editor.

  A file that IDEiL cannot read gives
  {name Ideil.Project.ToolchainOrigin.unreadable}`ToolchainOrigin.unreadable` and the message
  "cannot resolve the toolchain of …: …". `find? (toolchain := false)` and
  `engineWorkspace? (toolchain := false)` find the workspace without a read of its toolchain
  ({name Ideil.Project.ToolchainOrigin.notRead}`ToolchainOrigin.notRead`). The trust check uses
  these forms.

: The search path

  {name}`Ideil.Project.searchPath` asks Lake in which `.olean` roots the imports of a file are:

  * `lake --no-build setup-file`. With `--no-build`, it fails immediately when an import is out of
    date. Thus a project that was never built reports "run build" and does not start a long build.
  * One `lake env printenv`. Its `LEAN_PATH` is the fallback when `setup-file` fails,
    and its `LEAN_SRC_PATH` is for go to definition.

  {name}`Ideil.Project.searchPathOf` makes the path from the two answers, in the order of Lake. Lake
  leaves the old compiled file of a module that moves to another package. Thus a module that the
  path can find in two folders is imported from the file that Lake names
  ({name}`Ideil.Project.SetupResult.exact`).

  The two commands can run in parallel when the workspace has a manifest. While one command
  creates the first {file}`lake-manifest.json`, other lookups and Build (F7) wait for it.
  You can cancel a build during this wait. On macOS the lock belongs to the directory even
  when you cannot list it, so replacing the lakefile keeps the same lock.

  IDEiL appends the library directories of the project itself. Thus a worker started for a file
  that imports only Mathlib can still open the next file of the project. The same lookup fills the
  record of the project. From this record, a later file of the project starts its engine
  immediately, while its own `setup-file` runs behind it
  ({ref "arch-engine-start"}[Starting in a Lake Project]).

  IDEiL keeps the results in a cache for each workspace and file, and the records for each
  workspace, only in the process of the app. It compares the times, sizes and text hashes
  of {file}`lakefile.lean`, `lakefile.toml`, {file}`lake-manifest.json` and {file}`lean-toolchain`
  in the root and local packages, and of the package overrides of the root
  ({name Ideil.Project.overridesFile}`.lake/package-overrides.json`), before and after the lookup.
  The overrides give a package another folder than the manifest does. IDEiL runs no Lake while it
  cannot read them ({name}`Ideil.Project.readOverrides`), and says why. Only the first publication
  of the root manifest can change during a successful lookup. The command line checks the same
  settings before giving a verdict or export. A changed configuration runs Lake again.
  Each call has a timeout. A workspace whose dependencies are not downloaded runs no Lake
  ({name}`Ideil.Project.missingDeps`). Lake starts a download in that case, and the download is
  the work of Build.

  Lookups beside each other make each other slower. {name}`Ideil.Project.LakeTurns.withTurn` gives a
  document one question at a time and the app two, the document in front first. A question that
  nobody waits for any more ends with all that it started
  ({name Ideil.Project.ProjectInfo.endCheck}`ProjectInfo.endCheck`,
  {name Ideil.Project.LakeTurns.endFor}`LakeTurns.endFor`).

: Imports that are not built

  When `setup-file` exits with the "out of date" code of Lake, the warning names the module and the
  command that builds it ({name}`Ideil.Project.notBuiltFor`). The module is the first direct import
  of the file without an `.olean` in the library directories of the project or of the toolchain.
  IDEiL reads the imports with the header parser of Lean, `Lean.parseImports'`. If there is no such
  import, the module is the first one that the `✖ … Building M` lines of Lake report.

  {api}`Ideil.Project.DefaultTarget` reads the lakefile, without a run of it, for what a plain
  `lake build` builds. This is the roots and globs of the default targets, and the modules of the
  root package that they import. IDEiL offers Build (F7) only for a module in that set, and
  `lake build <Module>` for any other module. When only the private Lake of the app brings the
  module up to date and Build does not run it, IDEiL gives its command
  ({name}`Ideil.Project.privateAdvice?`). The late answer of a file that started from the
  project record holds the same text.

  For a {file}`lakefile.lean`, the reader works on the tokens of the code
  ({name}`Ideil.Lang.LeanTokens.tokens?`). Thus a bracket or a `--` in a string literal or in a
  comment changes nothing. The reader gives no answer for a file that it cannot read with
  confidence: a comment or a string that does not close, a declaration in a layout that it does
  not know, a package with a `srcDir`. The answer is not complete
  ({name}`Ideil.Project.DefaultTarget.Defaults`) when the file can have default targets that the
  reader cannot follow: a default `target`, a default library in a `meta if`, a library with a
  `srcDir` or with roots that are not a literal, a command that runs code or defines syntax. It is
  also not complete when a default target has a field with which its build builds other targets
  (`needs`, `extraDepTargets`), in a {file}`lakefile.lean` and in a `lakefile.toml`. A
  `lakefile.toml` is read as Lake reads TOML ({name}`Ideil.Lang.Toml.read?`): strings with
  their escapes, quoted and dotted keys, multi-line strings, inline tables. A text that Lake
  refuses gives no answer, and so does a number or a name that the reader does not read as Lake
  does. Then
  a module that the read targets get to is still built by `lake build`, and IDEiL says so. But
  IDEiL says "outside the default target" only when it read all the default targets. In each other
  case the message gives the command `lake build <Module>` and no statement about the default
  target.

: Blueprint folders

  {name}`Ideil.Project.Workspace.blueprint?` finds a Verso blueprint by its generator file at the
  root (`BlueprintMain.lean`, `VbpMain.lean`), or by `VersoBlueprint` in the manifest
  ({name}`Ideil.Project.versoMarker?`). A `blueprint/` folder alone is not a blueprint.
  {name}`Ideil.Project.latexBlueprintAt?` recognizes the layout of leanblueprint in `blueprint/`.
  This is one of {name}`Ideil.Project.latexMarkers` in `src/`, or a TeX file with a `\lean{…}`
  macro.

  IDEiL never builds such a blueprint. {name}`Ideil.Project.LatexBlueprint.texFiles` lists its TeX
  for the LaTeX column of a generated site. The two functions only read files, so they also run in a
  restricted folder.

: Sources of other modules

  The {api}`Ideil.Engine.SrcPath` of the engine resolves a module name to its `.lean` file for go
  to definition. It uses roots that IDEiL selects ({name}`Ideil.Engine.SrcPath.roots`):
  `LEAN_SRC_PATH`, the source path of the workspace, the root and `.lake/packages/*`, and the
  sources of the toolchain. The lookup of the toolchain itself searches next to the running
  executable, which is IDEiL, and loses each toolchain target.

{api}`Ideil.Project.Engines` uses these parts to create an engine for a file
({ref "arch-engine-tool"}[The `ideil-engine` Tool]):

* The external engine runs in the workspace root. It uses the `lean` of the project on the route of
  the workspace, and the search paths of Lake. The route ({name}`Ideil.Project.route`) is the plugin
  of lean-beam on a toolchain of 4.36 or newer that has it, and the plain server on any other.
* The embedded and supervised engines get the search path, the dynamic libraries and the source
  roots as arguments. Thus the worker never runs Lake itself.
* {api}`Ideil.Project.Bundled` adds the libraries that come with the app (the CAD kernel) after
  the search path of the project. The import of a file loads the plugin of such a library only when
  the file imports the library. A project that has its own copy, a project on another toolchain and
  the external engine do not get them. A failed import then gets a note with the reason.
* {api}`Ideil.Project.Links` adds a note to a failed import of a file behind a symbolic link into a
  different project.

Each JSON text that IDEiL reads from a project or its build products goes through
{name}`Ideil.Project.JsonCap.parse` or {name}`Ideil.Project.JsonCap.parsePruned`. These texts are
{file}`lake-manifest.json`, the `setup-file` answer of Lake, the manifest and caches of a blueprint,
and the auto-blueprint data. IDEiL refuses a text nested deeper than
{name}`Ideil.Core.JsonDepth.maxDepth` (512 levels) before a parser runs, as it refuses a malformed
file. The message is "its arrays and objects are nested more than 512 levels deep (IDEiL reads at
most 512): not read".

# Builds
%%%
tag := "arch-project-build"
%%%

{name}`Ideil.Project.start` runs the `lake build` of the toolchain of the workspace in the root. In
an installed app it first finds out, in the background, if a module of the build imports a library
that comes with the app ({name}`Ideil.Project.buildLake`). The Lake of the toolchain cannot compile
such a module, so the build then runs the private Lake of the app, and the output starts with the
reason. The build returns immediately with a {name}`Ideil.Project.Run`. Two background tasks append
the lines of the output when they arrive, and a third task waits for the exit code. Each tick, the
editor reads a {name}`Ideil.Project.Snapshot`, which only reads references.

{name}`Ideil.Project.parseLocation` recognizes the two forms in which Lean reports a problem in
build output: `error: Path/File.lean:6:8: msg` from Lake and `Path/File.lean:6:8: error: msg` from
`lean`. Thus build errors come into view in the Problems list, and also in files that are not open.
A failed run whose output has no such line tells this honestly.
{name}`Ideil.Project.finishedSummary` quotes its last error line
({name}`Ideil.Project.lastErrorLine?`) instead of `0 errors`.

```lean (name := projectBuildEx)
open Ideil.Project in
#eval
  ["error: Foo/Bar.lean:6:8: unknown identifier 'x'",
   "Foo/Baz.lean:3:1: warning: unused variable",
   "✔ [12/40] Built Foo.Qux"].map fun l =>
    (parseLocation 0 l).map fun e =>
      (e.file, e.line, e.col, e.isError)
```

```leanOutput projectBuildEx (whitespace := Lean.Elab.Tactic.GuardMsgs.WhitespaceMode.lax)
[some ("Foo/Bar.lean", 6, 8, true), some ("Foo/Baz.lean", 3,
 1, false), none]
```

{name}`Ideil.Project.startWith` runs any `lake` subcommand in the same way. The blueprint builds
use it. {name}`Ideil.Project.Run.cancel` ends a run and each process below it:

1. It stops the child first, so that the child cannot start new processes while IDEiL lists its
   tree.
2. It sends `SIGTERM` to the full tree.
3. After 300 ms, it sends `SIGKILL` if a process stays.

The run then reports exit code 130 and a last line `cancelled`.

A build also ends with the editor, in all the ways that the editor can end. `startWith` and the
resident blueprint session start their child with
{name Ideil.Rt.IO.SpawnArgs.ownGroup}`SpawnArgs.ownGroup`. The child runs in a process group that a
stopped `/bin/sleep` placeholder leads. When the process of the editor ends in any way (a quit, a
crash, a kill), the group becomes an orphan. The system then sends it `SIGHUP` and `SIGCONT`, and
this ends Lake and the `lean` processes that it started ({ref "arch-rt-proc"}[Processes]).

# Files, Quick Open and Search
%%%
tag := "arch-project-files"
%%%

{name}`Ideil.Rt.IO.readUser` reads each file that the editor reads completely.
{name}`Ideil.Rt.IO.readBytes` and {name}`Ideil.Rt.IO.readFile` use it. Its rules are these:

* It follows symbolic links. A loop fails immediately.
* It opens the file without blocking.
* It reads the file only when the opened descriptor is a regular file.
* It reads at most {name}`Ideil.Rt.IO.userFileMax` bytes (256 MiB).

It refuses a FIFO, a device, a socket, a directory, a link loop or a larger file with its reason
({name}`Ideil.Rt.IO.UserRefusal`). {name}`Ideil.Core.Document.load` shows this reason as the load
error of the tab.

An image tab reads its file in a task. One time each tick, {name}`Ideil.UI.syncImageProbes` does
these steps:

* It starts {name}`Ideil.UI.readImage` for each tab that waits ({name}`Ideil.UI.ImageInfo` with
  `checking`). This function reads the file one time and gives its bytes to the GUI under their
  hash.
* It stops the task of a tab that closed.
* Through {name}`Ideil.UI.pollImages`, it compares the shown image files with the stamps that
  their reads saw.

{name}`Ideil.UI.State.imageProbedMsg` takes only the answer of the probe for which its tab waits.
The reach gate (`lake exe ideil-reach check`, the `reach` stage) names each other declaration that
opens a file, and fails on a new one.

{api}`Ideil.Project.Tree` does these tasks:

* It lists directories for the sidebar.
* It walks the workspace for quick open. It skips `.lake`, `.git`, `node_modules` and hidden
  suffixes, and has a cap on the number of files.
* It finds the tree root for a file.
* It keeps the lists of recent files and recent projects.
* It moves files to the Trash ({name}`Ideil.Project.Tree.trashWith`). It never deletes for good. A
  failed move throws, and the Explorer then asks the question of VS Code before a permanent delete.

{name}`Ideil.Project.Tree.walkWith` is the one recursive tree walk. Each recursive walk of the code
goes through it with its rules ({name}`Ideil.Project.Tree.WalkRules`). The rules give what to skip,
a file cap, and how to treat links ({name}`Ideil.Project.Tree.WalkLinks`). The link options are to
follow the links in the workspace, to list linked files only, or to follow no link. The reach gate
(the `reach` stage of `qa.sh`) names each other declaration that lists a folder, and fails on a new
one. The table of walks is in {file}`LeanTests/Reach/Allow.lean`.

The workspace walk follows a symbolic link only when its target, fully resolved at the time of the
walk, is in the workspace ({name}`Ideil.Project.Tree.walkEntryWith`,
{name}`Ideil.Project.Tree.insideReal`). The target must also not be in the `.git` of the
repository ({name}`Ideil.Project.Tree.underGit`). The walk follows links into `.lake`. It has these
rules:

* It walks the real directories first, and then the links to directories that it found, in that
  order.
* It keeps the set of real directories walked, so it walks each one time. A link cycle, a link to
  an ancestor, and two links to one folder all end.
* No file outside the workspace, or in its `.git`, is listed or searched, or has a replace in it.
* Its order is depth first by name ({name}`Ideil.Project.Tree.depthFirstLt`).

{name}`Ideil.Core.Path.within` is the one textual test for a path in a folder.
{name}`Ideil.Project.ConfigDir.canonicalPath` gives the canonical form of a path that can be missing
at that time. {name}`Ideil.Project.Search.replaceOnDiskReport` checks the real path of each file
against the real path of the workspace before it reads the file. It checks again immediately before
it writes. It writes through {name}`Ideil.Core.Document.saveImage` (the checked write), which it
tells not to create a file. Thus a file deleted after the search stays deleted, with the reason `no
longer there`. It gives back each file in which it did not replace all the matches
({name}`Ideil.UI.NotReplaced`: the count and the reason). The message of the replace names these
files ({name}`Ideil.UI.State.notChangedText`).

Each permanent delete is {name}`Ideil.Rt.IO.removeAll` ({file}`c/ideil_rmtree.c`). It works relative
to open directory descriptors, at most 100 levels deep, and refuses a deeper folder by name. It
decides by `lstat(2)`, and unlinks a link instead of following it. The other recursive walks (the
pages of the blueprint site, the `.ilean` index) go down only into real directories
({name}`Ideil.Rt.IO.isRealDir`). {file}`docs/design/workspace-and-files.md` has the audit of each
tree walk, with what each one does with a link.

{api}`Ideil.Project.Ignore` reads the {file}`.gitignore` and `.git/info/exclude` of the root. It
supports the common subset of the syntax of git:

* comments
* `!` to include again
* a trailing `/` for directories only
* patterns anchored by an inner `/`
* `*` and `?` in one name, and a leading `**/`.

The last line that matches wins. Quick open leaves out what these files ignore, as VS Code does.

The writer of the repository writes a {file}`.gitignore`, and IDEiL matches it against each name of
the scan. Thus {name}`Ideil.Project.Ignore.globName` follows the set of pattern positions that a
prefix of a name can get to. This takes at most (pattern length + 1) × (name length + 1) steps, for
any number of stars. {name}`Ideil.Project.Ignore.globNameRef` keeps the plain backtracking
definition, with fuel, as the reference with which the tests compare it. The rules are pure:

```lean (name := projectIgnoreEx)
open Ideil.Project in
#eval
  let rules := Ignore.parse
    "*.olean\nbuild/\n!keep.olean\n/docs/out"
  [("A.olean", false), ("keep.olean", false),
   ("build", true), ("src/build", true),
   ("docs/out", false), ("x/docs/out", false)].map
    fun (p, dir) => Ignore.ignored rules p dir
```

```leanOutput projectIgnoreEx
[true, false, true, true, true, false]
```

{api}`Ideil.Project.Search` is the file-system side of search and replace in the full project. It
walks the workspace and runs the find bar's own search over each text file. When the pattern is
a regular expression, this is the search of {ref "arch-regex"}[Regular Expressions], compiled one
time for all files. The search skips a file over the size limit and a file with a NUL byte in its
first 8 KiB. It also skips a file that is not valid UTF-8. The preview has a hit limit.
{name}`Ideil.Project.Search.searchReport` counts later matches and records these exclusions.
It reports incomplete coverage for a walk limit, a failed read or lookup, or an invalid pattern.
It also reports cancellation and lines that exhaust the regular expression step budget.

A replace loads each file with {name}`Ideil.Core.Document.load` and writes it with `saveImage`. Thus
each line end and the final newline stay after a replace in the full project. The same module
finds declarations by name for Go to Symbol, and finds the `sorry`s of a project for the sorry
tracker.

# Built Modules and Their References
%%%
tag := "arch-project-ilean"
%%%

Lake writes an `.ilean` file next to each `.olean` that it builds. The file holds the declarations
of the module with their ranges, and each identifier that the module mentions with its definition
and use sites. The language server of Lean answers Find All References across a project from these
files, without an elaboration, and IDEiL does the same.

{api}`Ideil.Project.Ilean` is the reader, in the format of Lean itself (`Lean.Server.Ilean`, parsed
by the code of the toolchain):

* {name}`Ideil.Project.Ilean.modules` lists the built modules of the workspace and of each package
  in `.lake/packages`.
* {name}`Ideil.Project.Ilean.decls` gives the declarations of a module.
* {name}`Ideil.Project.Ilean.usesOf` gives the uses of one identifier.

A search reads the bytes of each candidate file. It parses only the files whose text contains the
key of the identifier ({name}`Ideil.Project.Ilean.bytesContain`). Thus a search over the nine
thousand modules of Mathlib parses only a small number. IDEiL keeps the module lists of the packages
until their build directories change.

Positions stay as the file has them, with 0-based lines and UTF-16 columns, until a caller converts
them with the text of the line ({name}`Ideil.Project.Ilean.colOfUtf16`).
{name}`Ideil.Project.Ilean.isStale` tells a module whose source changed after its build.
{name}`Ideil.Project.Ilean.unbuilt` gives the modules of the workspace that have no `.ilean` yet.

{api}`Ideil.Project.IleanRefs` changes the Go to Definition answer of the engine at the cursor into
the `.ilean` identifier. This is the declaration of the defining module whose name starts on the
line of the definition. It returns the uses in other files as the rows of the References tab. The
engine bridge runs it after the answer of the engine for the open file. The bridge asks for that
answer only after the file is checked. Until then, the engine knows only the finished prefix, and an
empty answer can read as "no references".

# Workspace Symbols
%%%
tag := "arch-project-workspace-symbols"
%%%

Go to Symbol in Workspace searches each declaration of the workspace. VS Code does the same with
the language server of Lean, which answers from each `.ilean` file on its search path.
{api}`Ideil.Project.WorkspaceSymbols` builds the same index from the built modules of the workspace
and its packages ({name}`Ideil.Project.Ilean.modules`) and from those of the toolchain.

It reads only the `decls` object of each file, directly from the bytes
({name}`Ideil.Project.WorkspaceSymbols.declsOfBytes?`). Lean writes the file as compact JSON with
sorted keys. Thus the declarations come first and the format version last. The reader skips a file
of a different version, and does not read it incorrectly. On PrimeNumberTheoremAnd, this is 11,805
modules and 361,860 declarations in one to five seconds on background tasks.

{name}`Ideil.Project.WorkspaceSymbols.get` keeps the index for each process. When the picker opens
again, it reads only the files whose modification time changed. A query
({name}`Ideil.Project.WorkspaceSymbols.query`) scores each name with the fuzzy matcher of Lean. It
keeps the best thousand, as the server does, in tens of milliseconds.

The picker is the `#` mode of quick open ({api}`Ideil.UI.RunSymbols`). Each new query becomes a
request ({api}`Ideil.UI.WorkspaceSymbols`). The engine bridge answers it off the main thread
({api}`Ideil.UI.EngineBridge.Symbols`):

* On the lean-beam and plain `lean --server` routes, from the external engine's own
  `workspace/symbol`.
* If not, from the index, with the outlines of the open documents instead of the declarations of
  their files.

If you type many keys while a search runs, the bridge answers one time, for the newest query.

The picker then orders the rows as VS Code does: by the fuzzy score of VS Code, then by name. The
score is in {api}`Ideil.UI.FuzzyScore`, ported from Code-OSS and checked value for value against the
scorer of VS Code. A symbol query is prepared one time
({name Ideil.UI.FuzzyScore.symbolQuery}`FuzzyScore.symbolQuery`) and scored with `symbolScoreIn?`,
for at most `maxQueryLen` characters. The fuzzy matchers stop immediately on a query longer than the
candidate ({name Ideil.UI.Fuzzy.score}`Fuzzy.score`, `pathScore`).

A row from a file edited after its build (saved after it, or unsaved in a tab) has the mark
`(edited since its build)`. An open file reached through a link is listed one time. The search step
runs on each tick ({name Ideil.UI.EngineBridge.pollWsTick}`EngineBridge.pollWsTick`, not in
{name Ideil.UI.Hooks.poll}`Hooks.poll`). A finished search wakes the frame loop after it is marked
finished (`answerWake`). Thus the next frame draws the answer.

# Git
%%%
tag := "arch-project-git"
%%%

{api}`Ideil.Project.Git` runs `git` in the tree root with a timeout of five seconds, on a job
thread.
It has these calls:

* {name}`Ideil.Project.Git.status`: the branch and the marked paths, from
  `status --porcelain=v1 -z -b`
* {name}`Ideil.Project.Git.diffU0`: the hunks of the file against `HEAD`, for the gutter
* `show`: the committed text, for the diff view
* `run`: any other command, for commit and similar commands.

Each call, also the calls of the Library, runs with {name}`Ideil.Project.Git.callEnv`. It removes
the git variables that select a different repository, work tree, index or object store, add
configuration or start a different program ({name}`Ideil.Project.Git.envCleared`). The global
configuration of the user stays, so a commit keeps the name of the user. Four settings make git a
good citizen:

* `GIT_LITERAL_PATHSPECS=1`: a path is always a path, never a pattern.
* `GIT_OPTIONAL_LOCKS=0`: `status` never takes the index lock from a `git` that the user runs in
  the terminal panel.
* `LC_ALL=C`: IDEiL can parse the output.
* `GIT_TERMINAL_PROMPT=0`: git never waits for a password.

IDEiL gives paths relative to the root. Thus `/tmp` against `/private/tmp` on macOS is never a
problem. When `git` is missing, the editor sets the git features to off for the session one time.
It does not report an error on each refresh. The parse of the output is pure, and is part of the git
model of the user interface.

A folder can arrive with its own `.git/config`, and that file can name programs for git to run. The
calls that IDEiL makes on its own (`status`, `rev-parse`, `diff` and `show`) run none of these
programs. {name}`Ideil.Project.Git.guardedArgs` does these steps:

* It puts `-c core.fsmonitor=false` first.
* It adds `--no-textconv` to `diff` and `show`.
* It adds `--ignore-submodules=dirty` to `status`. Thus git starts no `status` in a submodule,
  whose configuration it does not read. In a folder that the user trusted, `fullSubmodules` leaves
  this option out, and the changes of a submodule itself are marked.
* It sets to off each filter driver that the configuration of the repository itself defines.
  {name}`Ideil.Project.Git.localFilters` finds those names in the output of
  `git config --show-scope`, which only reads configuration.

The drivers of the global configuration of the user continue to work. If `-c` cannot hold a
driver name, IDEiL does not make the call.

Each call that IDEiL makes on its own, also the fetches of the Library, goes through one rule,
{name}`Ideil.Project.Git.guardedArgv`. The rule reads the drivers first
({name}`Ideil.Project.Git.filterReadArgs`). It makes the call, with the drivers set to off, only
when that read succeeded ({name}`Ideil.Project.Git.filtersOf?`).

Exit 0 lists entries, 1 means none, and all other codes are a failure. The runner is a parameter, so
{name Ideil.Project.Git.git}`Git.git` and the `guardedGit` of the Library share the rule. The
commands of the user (`run`) get only the first option. The functions are pure, so the tests check
them directly. Workspace trust ({ref "arch-project-trust"}[Workspace Trust]) is the gate above them.

# Workspace Trust
%%%
tag := "arch-project-trust"
%%%

When you open a folder, IDEiL must not run the code of the folder without your consent:

* The lakefile runs when Lake elaborates it (`lake setup-file` before each elaboration,
  `lake build`, `lake exe vbp`).
* The `#eval` and `initialize` of a file run in the engine.
* git reads the configuration of the folder.

Workspace trust decides, for each folder, if any of that can start.

{api}`Ideil.UI.TrustPolicy` holds the decision, pure and small. The trust of a folder is
{name}`Ideil.UI.Trust`: `trusted`, `restricted`, or `unchecked` while trust is set to off. The types
of the prompt are in {api}`Ideil.UI.TrustState`. Each command that the reducer can give has an
{name}`Ideil.UI.Effect` ({name}`Ideil.UI.Cmd.effect`). This function works by cases with no
catch-all, so a new command must have a class before it compiles.

In restricted mode, {name}`Ideil.UI.allowed` refuses exactly the five effects that run the code of
the folder:

* git
* Lake
* the engine
* blueprint builds
* serving a site built in the folder. The scripts of its pages can run in the web view of IDEiL.
  IDEiL's own manual is not part of the folder, and IDEiL serves it in each mode.

The tree, the editor, highlighting, search, Markdown, images, the text outline and the terminal
stay.

:::drawn IdeilManual.Figures.Arch.trustPicture
The decision, drawn by calling it: {name}`Ideil.UI.TrustStore.decide` on three cases, and
{name}`Ideil.UI.Trust.permits` for every constructor of {name}`Ideil.UI.Effect`.
:::

{api}`Ideil.Project.Trust` is the store: one canonical real path on each line of the `trust` file
of the settings folder. In the test build, {env}`IDEIL_TRUST` names a different file or, with
`off`, sets trust to off. {name Ideil.UI.TrustMode.of}`TrustMode.of` permits `off` only when told
to, and only the test build tells it. The product reads only the file of the settings folder. A
record covers its path and all that is below it.

IDEiL records a path only when its line reads back as exactly its record
({name}`Ideil.UI.TrustStore.recordable`, {name}`Ideil.UI.TrustStore.lineOf`). The path must be
absolute, with no control character and no blank at an edge, and `/` is recorded as `/`. Thus a
record never names a folder to which the user did not agree. With no settings folder, IDEiL keeps a
trusted folder in memory for the run.

The subjects of a check are the directories whose code can run. All of them must be trusted:

* for the engine and builds ({name}`Ideil.Project.Trust.codeSubjects`), the root of the Lake
  workspace. When a symbolic link in the path leads out of the workspace, the place where the file
  really lies is a second subject
* for git, the top of the repository ({name}`Ideil.Project.Trust.gitSubject`, which walks the
  parents of the real path).

Trust is on by default ({name}`Ideil.Project.Trust.onByDefault`). The test suites name their own
store. The scratch home of each suite ({file}`scripts/home-isolate.sh`,
{file}`scripts/home_isolate.py`) holds a trust file that names the fixture roots (`/tmp`, `$TMPDIR`
and the checkout).

The suites export it as {env}`IDEIL_TRUST` to each launch. The Lean test mains set
{name}`Ideil.Project.Trust.override` to such a file. The tests of trust itself name an empty file.
{file}`scripts/trust-suites-check.py` (a `qa.sh` stage) fails when a script starts IDEiL without
that set-up.

A type holds the decision. A process that runs the code of a folder, and code loaded into a process
of IDEiL, start only through {api}`Ideil.Rt.Permit` ({name}`Ideil.Rt.Permit.spawn`,
{name}`Ideil.Rt.Permit.run`, {name}`Ideil.Rt.Permit.loadDynlib`,
{name}`Ideil.Rt.Permit.loadPlugin`).
Each takes a {name}`Ideil.Rt.Permit`. The constructor of this value is private to that module, and
only {name}`Ideil.Rt.Permit.ask` makes one. It asks the one trust decision of the process
({name}`Ideil.Project.Trust.decide`). The program installs this decision one time when it starts,
and a second installation throws.

The worker and the server of the engine ask for a new permit before each start
({name Ideil.Engine.Supervised.State.gate}`Supervised.State.gate`,
{name Ideil.Engine.External.Config.gate}`External.Config.gate`). The built-in engine, the lookups
and builds of Lake, git ({api}`Ideil.Project.Git`), the site generator and the extraction take
their permit as an argument. A start site whose trust check was removed has no permit to give, and
does not compile. Code that runs none of the code of a folder uses the ungated primitives
({name}`Ideil.Rt.IO.spawnUngated`, {name}`Ideil.Rt.IO.runUngated`). Examples are IDEiL's own tools
by full path and the shell of the user.

The reach gate checks on the built program that nothing else goes around a permit
(`lake exe ideil-reach check`, {ref "arch-testing"}[Testing]). Each declaration that can get to one
of these operations takes a permit, or is named with its reason:

* a process start
* a load of native code
* an import, an elaboration or an evaluation.

The same is true for each use of the engine program's own permit
({name}`Ideil.Rt.Permit.ofInvocation`). This permit is for a worker started by a supervisor that
held the permit, or for a file named on the command line of `ideil-engine`. It is also true for each
import of a start or load function in the C layer. Its `selftest` plants what the check must report,
and `plants` plants what the compiler must refuse.

A process that continues after its start asks its permit if it is still valid
({name}`Ideil.Rt.Permit.stillHeld`):

* A permit of the trust decision asks the decision again about the path for which it was given.
  Thus a Lake lookup ends when trust is taken back ({name}`Ideil.Project.runWithTimeout`, which
  tells how the child ended: {name}`Ideil.Project.RunEnd`).
* A permit of the invocation of the engine program itself is valid while the process runs, because
  the trust store was never what permitted it.

IDEiL asks the decision where processes start, in two places:

* The job interpreter, {name}`Ideil.UI.runJob`, checks each job whose effect runs the code of the
  folder before the job starts. It answers a refused job immediately
  ({name}`Ideil.UI.AppJob.refusedAnswer`).
* The start path of the engine bridge checks before an engine exists.
  {name}`Ideil.UI.EngineBridge.createEngine` throws {name}`Ideil.UI.Trust.refusal` in restricted
  mode, and `openOp` never falls back to a different engine on that refusal. The document hooks show
  the tab as having no engine (`engine: - (restricted)`). `onBuild` and `onBlueprint` put the
  refusal in the Build panel instead of a start of Lake.

The check is not made only one time for each folder. {name}`Ideil.UI.EngineBridge.engineGate` asks
again, by the real path of the folder at that time and by the place at which the text was read. It
asks at each start of an engine process (`createEngine`, the `gate` of the supervised engine and of
the external engine). It also asks at each restart and for each text that an engine gets to check.
Thus a trusted folder replaced by a link to an untrusted folder becomes restricted immediately. The
restart path of the bridge then closes the pool members whose documents trust refuses.

The user answers in a dialog that IDEiL draws itself, in the two front ends
({api}`Ideil.UI.TrustPrompt`, {api}`Ideil.UI.RunTrust`). With trust on ({name}`Ideil.UI.TrustView`,
set at start), an update hook asks the shell for subjects. It asks for the subjects of each new
workspace root and each new active Lean file ({name}`Ideil.UI.AppJob.checkTrust`,
{name}`Ideil.Project.Trust.subjectsOf`). A subject is the Lake root, the place behind a link that
leads out of it, the top of the repository, or else the loose file. When the engine bridge reports a
restricted document whose last answer was trusted, a link in its path has a new target, and the hook
asks again. It does the same when the document's text was read at a different place
({name}`Ideil.Core.Document.readAt`). In these two cases the banner names the place, and no prompt
opens by itself. In all other cases the hook opens the prompt for the restricted subjects that it
did not ask about in this session.

* *Trust* records exactly those subjects ({name}`Ideil.UI.AppJob.grantTrust`). Its answer sends
  `docSwitched`. Thus the start path of the engine bridge runs again for the active tab, and a git
  status runs with it.
* *Stay restricted* writes the subjects to `trust.restricted` next to the trust file
  ({name}`Ideil.UI.AppJob.rememberRestricted`, {name}`Ideil.Project.Trust.rememberRestricted`). It
  uses the rules of the trust file: canonical real paths,
  {name Ideil.UI.TrustStore.recordable}`TrustStore.recordable`, and the bounded reader.
  * IDEiL marks a subject whose exact path is there as {name}`Ideil.UI.TrustSubject.remembered`
    ({name}`Ideil.UI.TrustStore.remembers`, never a folder below it).
  * The prompt does not open automatically for such a subject ({name}`Ideil.UI.TrustView.toAsk`).
  * No trust decision reads that file.
* *Forget Choice* and *Trust* remove the subject from `trust.restricted`.

A project of the recent list, which has no record, asks on its next open. There is no migration.

The shell of the terminal panel ({name}`Ideil.UI.spawnTermPty`) reads the trust of its working
folder when it starts ({name}`Ideil.UI.termTrusted`: the folder and its Lake workspace):

* Trusted: its `PATH` is the `PATH` of the app without IDEiL's own toolchain directory
  ({name}`Ideil.UI.trustedPath`). Thus the shims of elan come first.
* Restricted: its `PATH` is the `PATH` of the app without change. The shell starts in the home
  folder of the user, with a line above its prompt that tells why and gives the `cd`
  ({name}`Ideil.UI.termStart`). The reason is that a prompt that shows the git branch runs git with
  the settings of the repository in the folder where it starts.

Nothing is run or read in the folder for this.

While a subject is restricted, a banner row is under the title bar
({name Ideil.UI.Layout.banner}`Layout.banner`). In pixels, it is {api}`Ideil.UI.PxTrust`, the banner
part of VS Code with a height of 26 points. It has *Trust…* and a close button.

The entry points of the blueprint (`openSite`, `buildAndServe`) refuse before anything is served,
and open the prompt. They keep the open for after *Trust*. The refusal of
{name}`Ideil.UI.AppJob.serveSite` by the shell causes the same prompt. The colors of the banner are
the colors of the list selection, which are the banner defaults of VS Code. A fallback keeps its
text at a contrast of 4.5:1 in each preset ({name Ideil.UI.PxTrust.colors}`PxTrust.colors`,
`PxTrust.minContrast`).

*Workspace: Manage Trust…* on a trusted subject shows the records that cover it
({name Ideil.UI.TrustSubject.records}`TrustSubject.records`, {name}`Ideil.Project.Trust.recordsFor`)
in {name Ideil.UI.TrustPrompt.manageDialog}`TrustPrompt.manageDialog`. The dialog has *Stop
Trusting* and *Close*, and *Close* is selected. IDEiL takes the subjects one for each path
({name Ideil.UI.TrustView.subjects}`TrustView.subjects`,
{name Ideil.UI.TrustView.onePerPath}`TrustView.onePerPath`). Thus a root and an active file in the
same Lake project are listed one time.

*Stop Trusting* is {name Ideil.UI.AppJob.revokeTrust}`AppJob.revokeTrust`. The shell removes the
records and answers {name Ideil.UI.AppMsg.trustRevoked}`AppMsg.trustRevoked`.
{name Ideil.UI.State.trustRevokedMsg}`State.trustRevokedMsg` then does these steps, without the
prompt:

* It stops each engine member of the subjects, also those of hidden tabs.
* It cancels a running build.
* It stops the served site.
* It ends the CAD worker of each document of the subjects
  ({name}`Ideil.Project.CadWorker.stopRefused`).
* It shows the banner.

A file of a toolchain's own sources is not a subject
({name}`Ideil.Project.Trust.subjectsOf` gives none for it). Such a file is in the `src/` folder of
an installed toolchain, by its real path ({name}`Ideil.Project.Trust.toolchainSource`). Thus Go to
Definition into the sources of Lean asks no question, and Back returns immediately.

# The CAD Worker and Its Supervisor
%%%
tag := "arch-project-cad-worker"
%%%

{api}`Ideil.Project.CadWorker` supervises the CAD worker of a document
({ref "arch-engine-cad-worker"}[The CAD Worker]). A {name}`Ideil.Project.CadWorker.Session` is the
supervisor of one document. When a session opens, no process starts. The first request starts the
worker ({name}`Ideil.Project.CadWorker.Session.ensure`), and
{name}`Ideil.Project.CadWorker.Session.close` ends it.

* The session asks the engine gate of the folder before each start, before each text that it gives
  to the worker, and before each answer. A folder that trust refuses gets no worker and no geometry.
* The supervisor ends the worker with `SIGKILL`. It does this when the document changes while the
  worker calculates a scene or a picture of an older version (the answer is stale). It does this
  when an answer does not come in its time limit: 30 s for a scene or a picture, 20 s for the list
  of solids, 300 s for the elaboration. It does this when the worker does not read a text in 10 s. A
  worker that stops by itself makes the request fail at once, with the reason. The next request
  starts a new worker, also after a worker stopped while it had no work. The main worker of the
  document does not change.
* {name}`Ideil.Project.CadWorker.Session.endWorker` sends the signal first. The remaining steps of
  the end run in a task of their own. Thus a close, *Stop Trusting* and the quit do not wait for the
  worker.
* Only the newest request of a session runs. Each answer names the version of the document that it
  describes. {name}`Ideil.Project.CadWorker.Session.isCurrent` tells a viewport if the answer still
  describes the document.
* A close and *Stop Trusting* also end a worker that is starting. The session reads its closed state
  again when it holds the worker.
* The worker writes its files into a folder of this instance in the cache folder (mode 0700), which
  the session holds open. The session takes only the hash from an answer. It reads the file relative
  to the held folder: a regular file, no link, with a size limit. It takes the bytes only when their
  SHA-256 is the hash. It checks the range of a solid and the frame of a picture, including its
  axes and pixel spacing. Visibility marks must match the requested scene hash and contain
  one binary digit per edge point, at most 1,048,576. It asks again
  for a file that does not come, three times at most.
* {name}`Ideil.Project.CadWorker.Session.solids`, {name}`Ideil.Project.CadWorker.Session.fetch` and
  {name}`Ideil.Project.CadWorker.Session.update` can wait for the worker. Thus a caller runs them on
  a thread that is not the UI thread.

{name}`Ideil.Project.CadWorker.stopRefused` closes the session of each folder that trust refuses,
and {name}`Ideil.Project.CadWorker.closeAll` closes every session when IDEiL quits.
{api}`Ideil.Project.CadScene` decodes a scene with the bounded decoder of the scene format. The
design is in {file}`docs/design/cad-worker.md`.

The CAD worker requests triangles and polylines from `CadView.Cad.Mesh`. The requested
deviation is the longest side of the recipe box divided by the resolution count. A positive
scene deviation bounds the distance between the mesh and the boundary in both directions.
The calculation uses floating point. Its derivation assumes one step at the edges of faces.
Zero means that the scene states no bound. The worker identifies omitted faces and
unsupported edges in the scene message. See {file}`docs/design/cad-scene-format.md` and
{file}`docs/design/cad-mesh.md`.

# Settings Files
%%%
tag := "arch-project-config"
%%%

IDEiL keeps some files under `~/.config/ideil-cad/`:

* `config`: the window layout and the settings of the editor
* `commands`: the ten most recently used commands of the command palette
* `scratch`: the history of the scratchpad
* `theme.conf`: a custom theme
* `sessions/`: one file for each workspace. It holds the open tabs and their cursors, the pane
  sizes in points and the ratio of the editor groups. {api}`Ideil.UI.SessionText` has the text
  format and its reader of the older form in cells.
* `recent` and `projects`: recently opened files and folders.

The blueprint freshness cache is in a different place. Each owning module keeps its own API
({name Ideil.Project.Config.load}`Config.load`, {name Ideil.Project.Session.save}`Session.save`,
{name Ideil.Project.ThemeFile.load}`ThemeFile.load`,
{name Ideil.Project.ScratchFile.load}`ScratchFile.load`, …). {api}`Ideil.Project.ConfigDir` holds
what they share.

*You can redirect each file or set it to off.* Each file has an `IDEIL_*` variable. A path uses a
different file, and `off` reads and writes nothing. Thus the test suites, which set `off` or a
temporary path, never touch the settings of the user. A gate checks that the test executables do
not change the home directory. {file}`scripts/home-leak-check.sh` runs them with a temporary home
directory, and fails when anything was written there.

The rules are a little different for each file, and stay separate on purpose
({name}`Ideil.Project.ConfigDir.resolve` takes them as parameters). For most files, an empty value
means the default path. For `recent`, it means off. {env}`IDEIL_THEME` also accepts the words
`light` and `dark`.

```lean (name := projectConfigEx)
open Ideil.Project in
#eval
  let home := some "/Users/a"
  let r (e : Option String) n (off := false) :=
    ConfigDir.resolve e home n (emptyIsOff := off)
  [r none "config", r (some "off") "config",
   r (some "") "recent" (off := true),
   r (some "/tmp/t.conf") "theme.conf"].map
    (·.map toString)
```

```leanOutput projectConfigEx (whitespace := Lean.Elab.Tactic.GuardMsgs.WhitespaceMode.lax)
[some "/Users/a/.config/ideil-cad/config", none, none,
 some "/tmp/t.conf"]
```

*Each read is bounded.* {name}`Ideil.Project.ConfigDir.read` resolves a link first. Then it reads
only a regular file, as UTF-8, through {name}`Ideil.Rt.IO.readControl`, in the cap of the file:

* {name}`Ideil.Project.ConfigDir.smallCap`, 1 MiB, for `config`, `commands`, `scratch`, `recent`,
  `projects` and the trust records
* {name}`Ideil.Project.ConfigDir.sessionCap` and {name}`Ideil.Project.ConfigDir.themeCap`, 4 MiB.

IDEiL notes a refused file one time for each path
({name Ideil.Project.ConfigDir.note}`ConfigDir.note`, shown on the message line through
`takeNotes`) as `<file> not read: <why>; <what is used>`, and the default applies.

*Each write is atomic and durable.* {name}`Ideil.Project.ConfigDir.writeText` writes the full file
to its own temporary name next to it. The name is `<file>.<pid>-<n>.tmp`, with mode 0600, and never
through a link. It flushes it to the disk ({name Ideil.Rt.IO.writeDurable}`Rt.IO.writeDurable`) and
renames it over the file. Thus no other reader and no crash ever sees half a file.

Writes are serialized in the process
({name Ideil.Project.ConfigDir.writeLock}`ConfigDir.writeLock`). IDEiL removes the temporary files
of processes that are gone ({name Ideil.Project.ConfigDir.sweepTemps}`ConfigDir.sweepTemps`). IDEiL
writes a settings file that is a symbolic link through the link, so that dotfile managers continue
to work. A file that IDEiL cannot read gives `none`, and the defaults apply. IDEiL moves a session
file that it cannot parse aside to `.bad`, and does not write over it.

*When they are read and written.* IDEiL reads the configuration, the theme and the session
synchronously when it starts, before the first frame. Background jobs that the reducer of the editor
asks for write them:

* the configuration, two seconds after the last change
* the session, on each important change, and synchronously immediately before a quit
* the history of the scratchpad, after each command.

Their owners fix the file names on disk (a hash of the real path of the workspace root names a
session file). The names must not change, because they name the files of existing users.

*Recovery copies* of unsaved buffers are also in the settings folder, in `recover/`, never next to
the file of the user. Each IDEiL instance writes its copies into a folder of its own,
`recover/inst-<host>-<pid>-<start>-<random>` ({name}`Ideil.Project.Recovery.Instance`,
{name}`Ideil.Project.Recovery.dir`), so two instances never write one file. The host part is the
id of the computer ({name}`Ideil.Project.Recovery.hostId`: a hash of the hardware UUID of the Mac,
or, when that cannot be read, a random id kept outside the settings folder,
{name}`Ideil.Project.Recovery.idFile`). A start reads the copies of the instances of this computer
that no longer run, never those of a live one, and the copies of another computer, which it never
removes ({name}`Ideil.Project.Recovery.restorableFolders`,
{name}`Ideil.Project.Recovery.foreignCopy`). Each removal, rename or write of a file under
`recover/` by its path takes a checked value ({name}`Ideil.Project.Recovery.Ours`, made only by
{name}`Ideil.Project.Recovery.ours?`), which another computer's copy never gets. The
instance's folder is opened one time ({name}`Ideil.Project.Recovery.hold`), and each copy is
written, read back and removed relative to its descriptor, never through a link; a folder that was
moved or replaced takes no copy ({name}`Ideil.Project.Recovery.heldCurrent`), and a folder that was
removed is made and held again. {name}`Ideil.Project.Recovery.path?` names the copy
of a file by the 64-bit
FNV-1a hash of its canonical path and its file name. This is a fixed function. Thus a later IDEiL
finds the copies of an earlier one, and the next open of the file finds its copy. Two copies have
the name of the workspace root and of the tab, never of the text. These are the copy of a tab that
was never saved, and the copy of the scratchpad ({name}`Ideil.Project.Recovery.untitledName`,
{name}`Ideil.Project.Recovery.scratchName`).

{name}`Ideil.Project.Recovery.write` creates the folder with mode 0700. It writes the copy durably
with mode 0600 ({name Ideil.Rt.IO.writeDurable}`Rt.IO.writeDurable`):

* to its own temporary name, created exclusively, so never through a link
* flushed to the disk itself with `fcntl(F_FULLFSYNC)`
* renamed into place, with the entry of the folder flushed.

Thus, after a write returns, the copy stays after a power cut.

A copy is a header and the text ({name}`Ideil.UI.Backup`). When IDEiL reads it back, it is
untrusted input:

* {name}`Ideil.Project.Recovery.scan` takes only regular files of bounded size.
* {name}`Ideil.UI.Backup.decode` refuses a damaged header, path or text.
  {name}`Ideil.Project.Recovery.loadFor` puts such a copy aside as `.bad`.
* {name}`Ideil.Project.Recovery.loadFor` reads the header of each copy first
  ({name}`Ideil.Project.Recovery.readCopy`, {name}`Ideil.Project.Recovery.readHead`,
  {name}`Ideil.UI.Backup.headerRoot`). It reads completely only the copies of the opened root.
* A backup whose numbers (times, tab, cursor) fit the digits of the header
  ({name}`Ideil.UI.Backup.fits`) encodes and decodes back without change.

The crash handler of the terminal editor writes `<copy>.crash.tmp` and renames it over the copy.
Thus a crash during the write leaves the last good copy. Without a settings folder
(`IDEIL_HOME=off`, no `HOME`), the folder is `ideil-cad-recover/` in the temporary folder of the
user ({name}`Ideil.Project.Recovery.tempDir`). When IDEiL starts without a folder,
{name}`Ideil.Project.Recovery.loadFor` with an empty root restores the copies whose folder no
longer exists ({name}`Ideil.Project.Recovery.orphan?`). The empty window of VS Code does the same.
Thus IDEiL does not keep these copies for ever.

For the temporary folder, {name}`Ideil.Project.Recovery.userTempDir` takes `$TMPDIR` when it is a
directory of this user that nobody else can write. If not, it takes the folder that `confstr`
names, and never the shared `/tmp`. {file}`c/ideil_errlog.c` finds the folder of the stderr logs in
the same way. {name}`Ideil.Project.Recovery.privateDir` checks that the folder is a directory
that this user owns and not a link, before IDEiL reads or writes a copy there. The open message
names the path of the copy.

The test executables set {name}`Ideil.Project.Recovery.dirOverride` to a scratch folder. The
terminal harness ({file}`tests/pty/harness_py.py`) and {file}`scripts/gui-drive.sh` give a launch
without a settings folder a `TMPDIR` that belongs to the run only. Thus no test sees the copies of a
different run.

The formats themselves (`key = value` lines) are the data types of the user interface (`UIConfig`,
`Session`, `ThemeSpec`). They use {ref "arch-core-helpers"}[the settings format of the core].

# Testing
%%%
tag := "arch-project-tests"
%%%

The tests of the project services are at three levels:

* The pure parts are unit tests ({file}`LeanTests/Unit.lean`, and
  {file}`LeanTests/SharedHelpers.lean` for the settings plumbing). These parts are the parse of
  build output, the ignore rules and the rules of each settings file. Others are the output of
  `setup-file`, and the parse of manifests and lakefiles.
* The parts that touch the disk run against temporary directories. These are search and replace
  in the project with CRLF files and files without a final newline. They are also the tree and its
  ignore rules, and the settings files with their overrides. Each test executable sets the
  `disabled` flags of
  the settings files, so that it never reads the files of the user.
* The pty suite tests the parts that run Lake and git from end to end, on fixture projects
  (`tests/fixtures/lakeproj`). With `IDEIL_MATHLIB_DIR`, it also tests them on a Mathlib project.

# Modules
%%%
tag := "arch-project-modules"
%%%

: {api}`Ideil.Project.Workspace`, {api}`Ideil.Project.Setup`

  The workspace and its toolchain, and its Verso or LaTeX blueprint. The search path from Lake,
  the source path that the {api}`Ideil.Engine.SrcPath` of the engine searches, and the "imports not
  built" warning.

: {api}`Ideil.Project.LakeTurns`

  How many questions to Lake run at a time, and which one is next.

: {api}`Ideil.Project.DefaultTarget`

  What a plain `lake build` builds, read from the lakefile.

: {api}`Ideil.Project.Engines`

  The creation of an engine for a file of a project.

: {api}`Ideil.Project.Bundled`, {api}`Ideil.Project.BundledReach`

  The libraries that come with the app: where the app has them, which file gets them, and the note
  on a failed import. Whether imports lead to the modules of a library, read from the headers of
  the project's sources.

: {api}`Ideil.Project.Links`

  The note on a failed import that names the symbolic link in the path of the file, the project
  whose settings are used, and the project whose settings are not used.

: {api}`Ideil.Project.CadWorker`, {api}`Ideil.Project.CadScene`

  The supervisor of the CAD worker of a document, the folder of its files, and the decoding of a
  scene.

: {api}`Ideil.Project.BuildLake`

  The Lake that runs a build: that of the toolchain, or the private one of the app.

: {api}`Ideil.Project.Build`

  `lake build` and other `lake` runs, their output and their cancellation. The resident blueprint
  session ({ref "arch-sites-build"}[Building a Blueprint]).

: {api}`Ideil.Project.Tree`, {api}`Ideil.Project.Ignore`, {api}`Ideil.Project.Search`

  Directory lists, quick open, recent lists, the Trash. {file}`.gitignore` rules. Search, replace,
  symbols and sorries in the full project.

: {api}`Ideil.Project.Ilean`, {api}`Ideil.Project.IleanRefs`

  The `.ilean` files of the built modules. Find All References across them.

: {api}`Ideil.Project.JsonCap`

  The JSON parser of Lean behind the nesting cap of {api}`Ideil.Core.JsonDepth`, for each JSON text
  read from a project or its build products. `parsePruned` also skips the members of an object
  that the reader did not ask for, without building them.

: {api}`Ideil.Project.Git`

  The `git` calls.

: {api}`Ideil.Project.ConfigDir`, {api}`Ideil.Project.Config`, {api}`Ideil.Project.Session`,
  {api}`Ideil.Project.ThemeFile`, {api}`Ideil.Project.ScratchFile`

  The shared plumbing of the settings files. The files of the configuration and command history,
  the session, the theme and the history of the scratchpad.

: {api}`Ideil.Project.Recovery`

  Where the recovery copies are, how IDEiL writes them durably, finds them and reads them back.
