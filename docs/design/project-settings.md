# Project settings and the no-project state

A Lean file of a Lake project is elaborated with what Lake says about it: the `.olean` roots of its
imports, the native libraries and plugins they need, and the options the lakefile sets for its
package and library (`leanOptions`, for example `autoImplicit = false`). This note covers how IDEiL
asks Lake for that (`Ideil/Project/Setup.lean`), how the answer is reused across the files of a
project (`Setup.ProjectRecord`, `Ideil/Project/Engines.lean`), whom a lookup that is still running
asks whether it may go on (`Ideil.Rt.Permit.stillHeld`), what a check made without the project's
settings may show (the `L?` state: `Ideil.UI.EngineRun.noProject`, `Ideil/UI/EngineBridge/Poll.lean`,
`Ideil/UI/State/TabCheck.lean`, `Ideil/UI/Chrome.lean`, `Ideil/UI/View/StatusBar.lean`,
`EngineMain.lean`), and how a file outside any Lake project is treated. The words for what each mark
means are defined in `docs/proved/VOCABULARY.md` and placed in `docs/proved/MARKS.md`; this note uses
them and does not redefine them.

## The problem

A file elaborated without its project's options can succeed where `lake build` fails: in a project
with `autoImplicit = false`, a file that only elaborates with it on would show no error. If the
editor then showed its ordinary marks, a reader would take the absence of errors, or a second
checker's acceptance of what was elaborated, for the project's verdict. Lake can fail to answer for
a file for several reasons: an import was edited and not rebuilt (`lake --no-build setup-file`
exits 3), the lookup ran over its time limit, it failed, it was stopped because trust was taken
back, or its output could not be read.

The requirements:

1. A check made without the project's settings is never a positive mark, anywhere: tab, gutter,
   status bar, command line.
2. What such a check found that is bad news (errors) is still shown: an error found without the
   options is a real problem far more often than not (a missing import).
3. The first file of a project pays Lake's lookup; later files of the same project start at once,
   and their own lookup runs behind them. A later file that turns out to need more than its quick
   start had is restarted once, with a message.
4. A lookup that is running asks whether it may go on, of the authority that allowed it, and of no
   other: the editor's trust decision for the editor's lookups, the command line for a file the user
   named on it.

## The design

### The lookup

After manifest preparation, `Setup.computeFull` runs two Lake processes in the workspace root,
with the workspace
toolchain's `lake` (`lakeFor`) and its toolchain environment:

1. `lake --no-build setup-file <file>` (`runSetupFile`): the `.olean` files of the file's imports
   (their `lib/lean` roots become the search path: each path minus as many trailing components as the
   module name has, `oleanRoot`; Lake 5's `importArts` shape and the older `paths.oleanPath` shape are
   both read, `parseSetupFile`; a module that the search path would find in another folder is imported from
   the file that Lake names, "A module with two compiled files" in `proved-and-marks.md`), the native libraries (`dynlibs`), the plugins
   (Lake 5 lists the shared libraries of precompiled modules under `plugins`) and the options
   (`SetupResult.options`, kept as a JSON object and handed to the engine, as Lean's server does).
   `--no-build` makes it exit at once (code 3) when an import is out of date, so a project that was
   never built reports "run build" instead of starting a long build; the warning names the first
   unbuilt module and the command that builds it (`notBuiltFor`, `Ideil.Project.DefaultTarget`).
   What a plain `lake build` builds is read from the lakefile, never by a run of it ("The default
   targets of a lakefile", below).
2. One `lake env printenv` (`lakeEnv`): Lake's `LEAN_PATH` (the project-wide roots) and
   `LEAN_SRC_PATH` (for go-to-definition), read from its output (`parseEnvDump`). The library of the
   toolchain is not among the roots. It is told by its physical path, which is what Lake names when a
   link leads to the toolchain (`Embedded.inToolchainLib` does the same for the files of an import). When `setup-file`
   fails, `LEAN_PATH` from this run stands in for its roots. The two can run side by side once the
   workspace has a manifest.

`Setup.searchPathOf` makes the search path from both, for each engine and for the project record: Lake's
`LEAN_PATH` in its order, then the roots of the file's answer, then the build folders of the packages and
the project that exist (`projectLibDirs`, in Lake's order: the project last).

Build (F7) or one `lake env printenv` can create the first manifest. IDEiL coordinates
these starts across processes with an advisory lock on the workspace directory
(`tryLakeStart`). On macOS an open with `O_SEARCH` needs no listing permission. The lock
stays on the directory through a lakefile save or a change of permissions. A queued build
waits on a background task and remains cancellable. While a writer holds the lock, another
build may proceed when the bounded reader sees a complete JSON object. A lookup that will
compare file contents also waits for the final newline that Lake writes. If a writer uses
a different format, its exit releases the lock. With no writer an empty or malformed file
goes directly to Lake and its error reaches the user.

Only a lookup that must create the manifest pays for a separate run of `lake env printenv`.
IDEiL discards that run's answer. The manifest on disk can already have changed since Lake
selected its environment. A check of the syntax alone cannot detect a different valid
configuration. After publication, the two commands that supply the answer run side by side.
They share one deadline with preparation, including any wait. A change during those commands
invalidates the answer. No new attempt starts. Each start checks for missing dependencies
and checks toolchain selection and permission. Every answer requires the same toolchain and
a live permit. A server that needs only the manifest skips the path lookup. The lock does
not control commands started outside IDEiL.

`setup-file` lists only the roots of this file's imports, so the workspace's library directories
are appended (`projectLibDirs`: the `.lake/build/lib/lean` of the root and of every package that Lake
uses, those that exist). No Lake runs while dependencies are missing (`missingDeps`: `setup-file` and
`lake env` would download them), while the toolchain cannot be used, or while the package overrides
cannot be read (below). The lookup has a time limit
(30 s). Each command runs through `runWithTimeout`, which says how it ended (`RunEnd.exited`, `timedOut`,
`stopped why`); each ending has its own warning text (`lookupTimeoutMessage`,
`lookupStoppedMessage`), never folded into one. The lookup's Lake runs get `LEAN_NUM_THREADS` =
`lookupThreads` (4) unless the user set that variable, so a background lookup does not occupy every
core. This section and the next are the one description of the lookup and the record; the engine
side (why Lake is a subprocess, what an engine does with the answer, the routes by toolchain) is in
`engine-pool-and-lake.md`.

Answers are cached per (workspace root, file) in the app's process only. A kept answer holds while the
two paths lead where they led when Lake was asked (their physical paths, `Ideil.Rt.IO.physicalPath`): a
symbolic link that leads to another project or file since then does not get it. It is also keyed on the
workspace's settings as `settingsScan` read them: for each file its stamp (modification time in seconds
and nanoseconds, and size) and a hash of its text, so a settings file rewritten with its size and time
kept is a change for the cache too. The files are `lakefile.lean`, `lakefile.toml`, `lake-manifest.json`
and `lean-toolchain` (`watchedFiles`) in the root and in the folder of every package Lake has on local
disk for the workspace (each package of the root's manifest and package overrides: a path package, a
clone under `.lake/packages`; and each folder a lakefile requires by path, followed through those
packages' lakefiles), and the package overrides of the root, each also when it is created or removed.
The scan is bounded (64 folders, 1 MiB of a file, 8
MiB in all), reads with the bounded control-file reader and runs no Lake; a scan that reaches a bound,
or meets a file the reader does not read (a link, another kind of file, one it cannot open), says so
with the reader's cause (`SettingsScan.gap?`, `unreadWhy`), and no check of an engine created with such
settings is shown as current (`proved-and-marks.md`, "A tick needs every input watched"). A changed
stamp or text runs Lake again; a finished build forgets the workspace, for each spelling of its folder
(`invalidate`), and so does **Restart Engine**, which therefore always asks Lake again. An answer with a
warning is not cached. Nor is one that names files of Lake's artifact cache (`SetupResult.keeps`): they
are the files of one build, named by their content, and the next build leaves them as they are, so an
engine that starts with a kept answer would read the earlier build and see no change. Lake is asked at each opening of such a file: one `setup-file` before its engine starts, 0.15
to 0.4 s for a file that imports 400 small modules (load average 25 to 60). A project without the cache
starts at once from the kept answer.

A kept answer is a quick start and never the last word on the imports of a file. The source of an import
can have changed since the answer without a build, and nothing that the engine imports shows that: only
Lake compares the sources with the builds. So Lake is asked behind such an engine as behind one that
started from the project record (below), and until it answers the file has no dash and no tick. An import
that was edited and not built then gives the no-project state ("imports not built"), as at the first
opening. A lookup (`Setup.searchPath`) and the judgement of a running engine (`ProjectInfo.recheck`) read
no kept answer. A kept answer is also not used when an `.olean` it leads to is gone
(`cached?`): a build in a terminal that has the cache on can take a module from the cache and remove its
files from the build folder, and Lake puts them back when it is asked. The number an engine is created for (`settingsToken`, `proved-and-marks.md`) reads the same list.

**Package overrides.** Lake reads one more file of the workspace itself, `.lake/package-overrides.json`
(`overridesFile`; that of a dependency is not read). Its entries have the form of the manifest's, and one
of them takes the place of the manifest's entry with the same name, whichever package requires it. The
overrides thus decide in which folder a package is, and `manifestEntries` gives the packages of the two
files together for every use: the folders of the settings and of the compiled modules, the missing
dependencies, a precompiled package, and the project of a file inside a package. The file is untrusted
input. IDEiL reads a regular file of at most 1 MiB that holds a JSON object (`readOverrides`), through a
link, as Lake does. With any other file it cannot know which folders Lake would use, or if Lake would
download a package, so it runs no Lake and gives the reason: "cannot use Lake's package overrides: …"
(`lakeRequestProblem?`). Errors inside the object, such as another version of the format, are for Lake to
report.

### The project record

A lookup reads these settings after any first write and compares them again after asking
Lake. All files must still agree. IDEiL stores the settings with the answer. A change during a full
lookup or a later file's own lookup prevents a stale result entering the cache.

The first full lookup in a workspace also fills its `ProjectRecord`, kept per root in the app's process
(never on disk) and valid while the root leads to the same folder and the workspace's settings keep
their stamps and texts: the project-wide roots (Lake's `LEAN_PATH` plus `projectLibDirs`),
`LEAN_SRC_PATH`, the options of the file whose lookup made it, and whether the project has precompiled
libraries. The record is made only from a successful `lake env`.

`Setup.startSetup` decides what an engine starts with: the file's own kept answer if there is one
that can be used (above); else the record, when it serves the file (`ProjectRecord.serves`: the same
root, unchanged stamps, the file inside the root, and not precompiled unless `servePrecompiled`), no
dependency is missing and no answer is kept for the file (a kept one that cannot be used leads to an
`.olean` that is gone, which an engine started from the record would not find either); else the full
lookup. When the record was used, the file's own `setup-file` runs behind the
engine on a dedicated task at utility class (`Setup.checkFile`, `ProjectInfo.check?`); its answer is
cached for the file and merged into the record (`ProjectRecord.merge`: roots added; shared libraries
or plugins in it mark the project as precompiled). The bridge reads the verdict once the task has
finished (`ProjectInfo.lateVerdict?`, `Setup.judge`, paths compared after `realpath`):

- `same`: no root, library or plugin the engine lacks and the same options; nothing visible happens;
- `warn w`: Lake gave no answer (imports not built, failed, over its limit); the file goes to the
  no-project state below, late;
- `restart why`: the engine is replaced once with the file's own setup, its old answers dropped as on
  a tab switch, and the message line says `project: engine restarted: this file needs N .olean
  folders, M precompiled libraries its quick start did not have` (or that its Lake options differ).

A tab switch inside one workspace keeps the running engine; the new file's own answer is judged the
same way (`ProjectInfo.recheck`).

**The answer that the marks rest on.** The question above finds early that an engine needs another setup.
No mark rests on its answer. A mark rests on an answer that Lake gave after the engine made its import,
for the header of that import. The bridge asks for it in the first poll that finds the check of the import
finished (`Local.lakeFor?`, `EngineBridge.recheckProject`), and the marks wait for it. The engine tells which
import that is (`EngineStatus.imported?`). It imports when it is created, when it starts again, and when it
gets a text with another header, typed or read from the disk. A header with the same modules at other places
is another one: a comment or an empty line above the imports makes the engine import again. Each import is a
new question. An edit below the header is none.

An answer from before the import does not do, whatever it was: a kept one, the project record, the one the
engine was created with, or the one for the header before an edit. The source of an import can have been
edited since then and not built, or the module can be in another package now, or gone. A build can also have
written the files between the answer and the import. What a build writes after the question is a change of
the inputs of the engine, which imports again. An engine that is created for a text with another header than
the file on disk has is created with Lake's answer for that header, which is not kept.

**The account of an import.** Lake answers for the modules that it names. It ends without an error and says
nothing about a module that no library of the project has, and it leaves the compiled file of a module whose
source was taken away or whose library was dropped. So an answer counts only when it accounts for every module
that the import loaded. The engine tells which modules these are and from which `.olean` each came
(`Engine.loadedModules`), with the number of the import. It leaves out those of the toolchain, by the real path
of the file. `SetupResult.unaccounted?` compares the rest with the answer: each must be named, with the same file
by its real path. Only a module from the app's own libraries (also by the real path) needs no name. The comparison goes the other
way too: a module that Lake names and that the import took from the toolchain, because the project's own module of
that name was not built yet, is a reason. Whatever is missing is the reason of a warning
(`Account.missing`), and the tab shows `L?`. An answer about another import than the engine has now is none
(`Account.void`): the new import gets its own question.

*What Lake names.* For a header without `module`, `lake setup-file` names every module behind it that a library
of the workspace has. For a header with `module`, it names those that `public`, `meta` and `import all` lead to.
Lean's server also loads the compiled code of the others, which are imported privately further down. Asked for
the same imports without `module`, Lake names them all. So a file with a `module` header has a second question
beside the first (`setupFileAt`), when an engine starts and when its marks wait. The two count only with the same
settings and the same file for each module that both name (`SetupResult.agrees`). The engine gets the files of
all modules, so it reads no older file for one that the first answer leaves out, and with Lake's artifact cache
it finds a module that is only there. A build after the question changes the files that the engine watches.

**When the files are looked at.** The embedded engine lists the files of an import, with their times and sizes,
when the import is over (`noteInputs`), and the marks compare with this list. A change during the import is
seen by the modification time and the change time of the file (a file with an older time that takes the place of
another has a new change time), and by the identity of each folder of the search path, before and after. A volume
that keeps whole seconds gives a time from before the write, so such a time counts for two seconds more
(`writtenSince`).

**Precompiled projects.** The set of plugins is per file and depends on its imports, so the record
cannot know it for a file it has not seen, and a file elaborated without the plugins it needs is a
different elaboration (an `extern` implemented only in the library cannot run interpreted). A
project counts as precompiled when a lakefile of the workspace (the root's or a manifest package's)
turns `precompileModules` on or declares an `extern_lib` (`lakefilePrecompiles`, a text check with
comments ignored), or when any file's answer listed `dynlibs` or `plugins`. Such a project starts
from the record only for an engine that cannot load Lake's plugins (`hostsPlugins` false: a process
that carries the Lean runtime statically, `Ideil.Engine.Embedded.Plugins`): for that engine the file
is elaborated the same way with or without its own answer, and a late answer's plugins do not count
for it. For an engine that loads plugins (the shared-runtime worker), its files take the full lookup:
a quick start would lack the plugins and, for a blueprint chapter, its library's own options, and
would show wrong diagnostics until the late answer restarted it (Measurements). The rule is
`servePrecompiled := !hostsPlugins` (`createSupervised`, `createEmbedded`).

### Where a setup holds

An engine keeps the options, the search path and the libraries of the app that it was created with,
and it can import again later: after an edit of the header, at a restart, or for another file. The
engine's options therefore say where its setup holds (`Engine.SetupScope`, the option
`weak.ideilCadSetup`):

- `loose`: for the files outside each project;
- `unconfirmed`: for no file. The lookup for the engine ended with a warning, which is the reason;
- `project`: for the files of one project, by the physical path of its folder, a hash of the
  toolchain and of the stamps and texts of the settings files, and whether the engine has the CAD
  library of the app.

Every engine that IDEiL starts for a file has the option. The import takes it away before any code
of the file or of the project runs. An engine that somebody starts by hand without it
(`ideil-engine --serve`) asks nothing before an import, and does not refuse `CadView`
(`bundled-libraries.md`).

### The question before an import of `CadView`

A number of the CAD library depends on every module behind the header, and each of them can go out
of date after the lookup that made the engine: a source is edited, one of two modules is built, a
module imports one more. The stamps of the compiled files do not show the first of these. So an
engine asks Lake before each import that leads to `CadView`, directly or through other modules
(`Ideil.Project.confirmImport`): before the first one, after an edit of the header, at a restart in
place, and in a worker that takes the place of another. The question goes out in the process that
imports, so the embedded engine, the supervised one and the worker of the CAD view (`cad-worker.md`)
all ask it. Other files are imported without a question, and an edit below the header or a check of
the same text again (`Engine.refresh`) imports nothing.

1. **The place.** The project of the document is found again, with its settings files and its
   toolchain. When they are not those of the engine's setup, or when the setup is `unconfirmed`, the
   engine cannot import `CadView`. The same holds for an engine with the app's library when the
   project has a copy of its own now, and for an engine without it when there is no such copy any
   more. This is looked at again after Lake's answer, whose search path can lead to a copy that the
   settings files do not show. The message starts with "CadView needs this file's confirmed Lake
   settings".
2. **The answer of Lake.** `lake --no-build setup-file` gets the header that is about to be
   imported, which need not be the one on disk. The app's private Lake answers when the engine has
   the app's library, and the project's own Lake when it does not. The engine as it was made decides
   this, not what the project would get now: the project's Lake can take a module as current that
   only the app's Lake knows as old (`bundled-libraries.md`). When Lake refuses, or gives no answer
   in 30 s, nothing is imported. The message starts with "CadView cannot measure over this file's
   imports" and gives Lake's reason. No answer is kept for the next import.
3. **The comparison.** The options, shared libraries and plugins that Lake gives are compared with
   those of the engine, and the compiled file of each module behind the header with the one that
   Lake names. A module that Lake does not name is an untracked import, which the message names.
4. **The files.** The engine lists the compiled files, and Lake's records of their builds, before it
   asks. After the import it compares them once more. When one changed meanwhile, the check ends
   without a number and names the module, which counts as a changed input.

The question has its own thread. It ends with the engine, with its trust, and when a newer header
replaces the one that it is about: other imports, the same imports at another place in the text, or a
header that does not read. Lean takes over the import of none of these. The Lake of the question runs
in a process group of its own, and ends with the process that asked, also when that is killed.

**Asking again.** The editor asks again by itself (`EngineBridge.importRetry`), but not twice about
one state:

- An engine whose setup does not fit (item 1, or another setup in item 3) is replaced: the document
  is opened again with a new lookup. This is done once for a state of the document, which is its
  header and the count of its saves and of the returns to the window. A project whose settings
  change at each lookup thus gets the reason, not a loop.
- After every other refusal the engine is started again when something changed: a compiled file that
  the import looked at, the header, a save (also the one that makes the file), a return to the
  window, or a build that ends.

A lookup when an engine is made gets the header of the text in the editor for a file that is not on
disk, or that imports `CadView`. When a lookup succeeds, the warning of the one before it leaves the
message line.

Limits: a source that is edited while the document stays open changes nothing until the next import,
as for each other file of Lean. A lakefile that writes one of its own settings files at each run
changes the state each time.

### The document

A document is its physical path. Each spelling of a file (relative, with `.` or `..`, in another letter
case, through `/tmp`, through a link to its folder) thus has the same settings, also before the first
save. The project is found in two steps, for the engine as for workspace trust (`engineWorkspace?`):

1. The nearest folder with a lakefile, from the physical path of the folder that holds the file
   (`find?`). Only when that path goes through no project is it the nearest one on the path as it is
   spelled. A folder of sources outside each project thus belongs to the project that links to it, as
   Lake serves it (`p/Shared -> ../shared`). Two projects that link to one folder each give it their own
   settings.
2. Each enclosing project that includes the package found there (`includesPackage`; the folders that a
   manifest or a lakefile names are compared by their physical paths). The nearest project on the path as
   it is spelled comes first, then the nearest one on the physical path. A package that a project
   reaches by a link (a shared `.lake/packages`, a path dependency elsewhere) thus has the settings of
   that project.

In both steps the settings can belong to another place than the text, so workspace trust asks about both
places (`workspace-trust.md`, "The subjects of a check").

Only the name of the file itself is not followed. A link to one file therefore belongs to the place
where the link is:

| Opened | What it is |
|---|---|
| a file through a link to a project's folder | that file of the project |
| a file through a link in project A to a folder of project B | a file of B, with B's settings and trust |
| a file through a link in project A to a folder outside each project | a document of A, with A's settings; it runs when A and that folder are trusted |
| that file by its own path | a loose file |
| a file through a link in project A to a package that A includes | a file of A, with A's settings; it runs when A and that package are trusted |
| `wt/.lake/packages -> main/.lake/packages`, a file of a package there | a file of `wt`; it runs when `wt` and `main` are trusted |
| a link to another file of the same project | the file that the link leads to |
| a link in project A to a file of project B | a document of A, with A's settings; it runs when A and B are trusted |
| a link outside each project to a file of a project | a loose file |
| `project/../Loose.lean` | the loose file beside the project |

A settings file written again with the same text and a new time counts as changed. A hard link is
another document than the file it shares.

A path can go through a project whose settings do not count. With a lakefile in `mono` and in `mono/p`,
the link `mono/p/Shared -> ../shared` leads to a folder of `mono`, so a file there does not find the
modules of `mono/p`, and Lean says only `unknown module prefix`. The engines add a note of severity
information beside the first import that is not found (`Ideil.Project.withLinkNote`). It names the link,
the folder that it leads to, the project whose settings are used and the project whose settings are not.

### Whom a running lookup asks

A Lake lookup outlives its start, so `runWithTimeout` asks its permit every `trustRecheckMs`
(250 ms) whether it still stands (`Permit.stillHeld`), and kills the child and everything it started
on a refusal or at the deadline (`Rt.IO.killTree`). A permit records how it was made
(`workspace-trust.md`):

- the editor's lookups hold permits of the trust decision (`Permit.ask`), so the question is the
  decision again, about the same path and effect: **Stop Trusting** ends the lookup within a quarter
  of a second, and the warning says the lookup "was stopped before it answered", with the refusal;
- a file named on `ideil-engine`'s command line holds a permit of its own invocation
  (`Permit.ofInvocation`, `cliPermit`), which stands while the process runs. The command line is the
  user's own order for that file, as `lean FILE` is, and nothing the editor's trust store says
  applies to it; the folder may never have been opened in the editor. The worker an editor starts
  holds such a permit too; its supervisor holds a permit of the decision, asks it before every
  start, and ends the worker when trust is taken back.

The folder commands of `ideil-engine` (`--auto-blueprint DIR`, `--code-site DIR`,
`--create-blueprint DIR`) keep asking the trust decision: they write into the project and generate a
site from it.

### How many lookups run

A lookup over an `import Mathlib` takes tens of seconds and much of a core on a busy machine, so lookups
beside each other make each other slower. Each one waits for its turn (`LakeTurns.withTurn`, inside
`withLookup`):

- a document has one question at a time, and the app has two (`LakeTurns.limit`). The document in front
  has the next turn, then the newest question. The wait does not count for the time limit;
- a question that nobody waits for any more ends with all that it started, also while it waits for its
  turn. That is so when the header is edited, the engine starts again or goes, or Lake is asked again for
  the same engine (`ProjectInfo.endCheck`), when the tab is closed (`EngineBridge.lakeUpkeep`,
  `LakeTurns.endFor`), and when trust is taken back (the permit). An ended question has no verdict: the
  file waits for the next one. A tab that is open again before its engine was closed has the same engine,
  and Lake is asked once more for it;
- to be slow is no reason to ask again. An engine can need longer to list the modules of its import than
  Lake to answer. It is then asked again for the list, and Lake is not (`loadedBy`). A header that Lean
  cannot read makes no import, and its empty list is the answer. A file whose import
  has another number than the question is about waits until its engine states that import, and Lake is
  asked once for it;
- after Lake's answer the engine is asked about its inputs once more. Only an input that changed makes it
  import again, at most `maxRebuilt` times for the same reason, and then the tab says so without a tick.

One question can be two Lakes for a while: the first lookup of a project reads its search path beside it,
and a file with a `module` header has a second `setup-file`. A question from the worker of an engine before
an import of `CadView` belongs to another process and is not counted.

### What a check without the project's settings may show

"The setup is the file's own" is carried as data beside the engine's statement that it finished a
version of the text: `ProjectInfo.warning?` (Lake gave no answer) and `ProjectInfo.check?` (the
file's own answer is still to come). While either holds, the bridge never reports the document as
`ready`; what the engine has finished is reported as `EngineRun.noProject why` or as
`EngineRun.awaitingLake` (Poll's step that builds the engine item):

- with a warning, the engine item shows `idle [no project settings]` (`noProjectTag`) in the warning
  slot, and `why` is Lake's reason;
- with the answer still to come, the engine item keeps its busy mark with ` [awaiting Lake]`
  (`awaitingLakeTag`). The file reads as in the check: its tab shows `⟳`, also when the engine found
  errors, because the answer can make the engine start again. The errors are in the list of problems. A
  tab that is hidden before the answer is not confirmed (`awaitingLakeWhy`).

In both cases the gutter has no dash and no tick, and the check item has no tick. With a warning, each
place shows:

| Place | Shown |
|---|---|
| Tab (`TabCheck.noProject`, `TabCheck.mark`) | `L?` in the terminal, the question-mark icon in the window, dimmed; with errors, the errors as errors (`⊗N`) instead; hover "Not checked with the project's settings: WHY (Lean: Restart Engine asks Lake again)" |
| Gutter (`Chrome.declMark`) | errors, `sorry` and warnings; no dash and no tick, a second checker's acceptance included |
| Engine item | `idle [no project settings]`, in the warning slot |
| Check item (`StatusBar.checkForm`, `checkNoProject`) | `check: - (no project settings)` where the label would hold a tick |
| Message line | Lake's reason, once (`project: …`) |
| `ideil-engine` queries | the answer, two `project:` lines on standard error (`noProjectNote`), exit status 3 (`noProjectCode`) |
| `ideil-engine --check`, `--export` | no verdict; `--check` exits 3, `--export` 2 |

After elaboration and before publishing a verdict or export, the command line verifies that
the file still belongs to the same project with the same usable toolchain. A complete settings
scan must match the one kept with the setup. A change or an incomplete scan withholds the
result and gives the same exit codes.

The state of a tab follows the text's generation: a progress line or another generation than the
engine finished shows as checking or as changed since, before the no-project state applies
(`TabCheck` for `noProject`). The gutter's tick, independently of this state, is shown only while
the document's engine item is `ready` for the text's current generation, so it does not survive a
restart (which a rebuilt import causes) or a stopped or no-longer-confirmed engine.

Restart Engine asks Lake again after any such answer; a build that IDEiL ran restarts the engine
as before.

`L?` is its own state, not the existing `?` ("no longer confirmed"): the words of `?` say the file is
checked again when its tab is shown, which is false here.

### A file with no project

A Lean file outside any Lake workspace has no project settings to miss. Its engine gets the plain
behaviour (`Engines.createExternal`, `createEmbedded`): the external engine runs IDEiL's own `lean`
by full path in the file's directory, never elan's default channel; IDEiL's own engines use the
toolchain's library only. Its `ProjectInfo` has no workspace, no warning and no pending check, so a
finished check is `ready` and takes the ordinary marks: the dimmed dash when only Lean's elaborator
reported no errors, and the double tick only when the re-check accepted the saved text, by the rules
of `docs/proved/VOCABULARY.md`. Its trust subject is the file itself (`workspace-trust.md`). Build
answers in the Build panel that the file "is not in a Lake project (no lakefile.lean/lakefile.toml
above it)".

### The external engine

On a project of another toolchain the external engine runs that toolchain's Lean server, whose file
workers make the Lake lookup themselves; IDEiL shows what that server reports. IDEiL's own
`ProjectInfo` for it carries only IDEiL's own warnings: a toolchain that is not installed (route
`missing`, IDEiL's own Lean checks the file outside the project), or dependencies not downloaded.
Such a warning, like Lake's, makes a finished check `noProject`.

## Alternatives considered

- **No elaboration at all when Lake gives no answer** (Lean's own server reports the failure at the
  import line and elaborates nothing). The cleaner rule and the larger change: IDEiL shows the errors
  of a file in a project that is only partly built, and the terminal scenarios, the manual's build
  passage and the first open of an unbuilt project rest on that. IDEiL elaborates and withholds every
  positive mark instead.
- **Reporting `unconfirmed` (`?`)**: its words are false here (above).
- **Hiding the diagnostics too**: errors found without the options are real problems far more often
  than not, and bad news is not a positive mark.
- **Who a lookup asks.** A flag at the call site that turns the re-check off for the engine program
  (the caller would decide what the permit means, which the type exists to prevent); making the
  engine program read the trust store for command-line files (a command line would stop working in
  every folder the editor was never opened in, and a script would have to write trust records to
  check a file); removing the re-check (Stop Trusting would not end a lookup that runs).
- **Precompiled projects start from the record too, relying on the late restart.** Cheaper for the
  files that import no precompiled package, but wrong for those that do as soon as plugins are
  loaded, and paid for by a full restart each time (a second import of the whole environment). A
  finer rule (start fast only when a file's imports cannot reach a precompiled package) needs the
  import graph, which is what `setup-file` computes.

## Measurements

The project record (Apple M2 Ultra, 24 cores, November 2026, shared with other builds and suites; the
one-minute load average was 18 to 60 during the runs, and the same Lake call took from 5 s to over
30 s from one run to the next). Probe: `ideil-engine-test --lake-reuse-probe FILE…`
(`LeanTests/LakeReuseProbe.lean`, identical on both sides): in one process, per file, a supervised
engine is created (the Lake lookup and the worker's spawn), the file is opened, and the probe records
the milliseconds from the open to the engine's start and to the first diagnostic; each engine is shut
down before the next file. The three files were small probe files, each a `#check` after one import
line: A imports a Mathlib module, B a module of the project, C another Mathlib module. "Full lookup"
is the build in which every file took the full lookup, "record" the build with the project record;
the two were interleaved, one run each. Every sample is one run at the load shown.

PrimeNumberTheoremAnd, seconds from the open to the engine's start / to the first diagnostic ("t/o":
the lookup's `setup-file` hit its 30 s limit, and the engine started from `LEAN_PATH` with a warning):

| Run (load) | | first file (A) | second file (B) | third file (C) |
|---|---|---|---|---|
| 1 (18-32) | full lookup | 4.6 / 19.5 | 10.8 / 21.3 | 15.5 / 25.1 |
| | record | 14.4 / 20.9 | 0.026 / 6.1 | 0.024 / 11.3 |
| 2 (32-33) | record | 25.5 / 64.7 | 0.043 / 22.0 | 0.024 / 14.0 |
| | full lookup | 59.9 / 112.9 (t/o) | 46.1 / 74.0 (t/o) | 60.3 / 108.3 (t/o) |
| 3 (44-60) | record | 30.2 / 35.0 (t/o) | 19.8 / 39.9 | 0.020 / 30.6 |
| | full lookup | 18.1 / 44.4 | 11.7 / 22.9 | 5.1 / 9.9 |

- A later file's engine started in 20 to 43 ms when the record existed, against 5 to 60 s when every
  file paid the full lookup. In run 3 the first file's lookup timed out and its `lake env` did not
  answer either, so no record was made and the second file took the full lookup (which made the
  record; the third file started in 20 ms).
- The time to the first diagnostic of a later file is the import of its header on a loaded machine;
  it moved with the load more than with the lookup (6 to 31 s with the record, 10 to 108 s without).
- The first file's only change is its second Lake run (`lake env printenv` with no argument instead
  of `lake env printenv LEAN_SRC_PATH`). Five interleaved pairs of just those two commands in the
  same copy (load 33-38): 6.0 / 13.2 / 13.8 / 9.8 / 11.9 s with the argument, 5.5 / 14.9 / 11.8 /
  12.9 / 9.4 s without; medians 11.9 s and 11.8 s. The reading these support is "not slower", not a
  measured gain.

**The start rule for precompiled projects** (Apple M2 Ultra, November 2026). `ideil-engine-test
--lake-reuse-probe --late --serve-precompiled false|true` on a Rokicki copy with its Verso blueprint, one
process opening a math file first (filling the record) and then a blueprint chapter, a math file and a
second chapter, acting on each late answer as the bridge does; milliseconds from the open until the file
is checked, three interleaved rounds:

| Round (load) | rule | `PartialSums` (chapter) | `Chi4` (math) | `Introduction` (chapter) |
|---|---|---|---|---|
| 1 (15–33) | full lookup | 15,812 | 41,650 | 27,237 |
| 1 | quick start + restart | 59,082 (restarted) | 30,103 | 20,612 (restarted) |
| 2 (26–39) | full lookup | 30,609 | 14,162 | 8,564 |
| 2 | quick start + restart | 13,419 (restarted) | 6,447 | 4,714 (restarted) |
| 3 (22–27) | full lookup | 10,709 | 5,749 | 3,661 |
| 3 | quick start + restart | 16,414 (restarted) | 4,779 | 5,705 (restarted) |

Every chapter's quick start was restarted (its late answer lists 14 plugins and its library's own
options), and before the restart a chapter's quick start showed 7 wrong errors (the math library's
options). On the quietest round the restart cost a chapter 1.5–2 s over the full lookup, while a math file
gained about 1 s.

## What is tested and what is proved

Tested:

- `tests/pty/test_loose_file_offline.py` exercises competing first opens, F7, the external
  server, partial writes, subsequent saves, launch counts, broken manifests, atomic saves,
  changes to directory permissions, toolchains
  and project options while a request is queued or running.
- the lookup and the record: `LeanTests/LakeReuse.lean` (the record's key and invalidation by each
  watched file, the late verdict, the restart, and the number of Lake's processes under edits, saves,
  restarts and tab changes over a Lake that does not answer), `LeanTests/LakeServerSetup.lean`,
  `LeanTests/NotBuiltImports.lean` (the warning names the module and the command),
  `LeanTests/PrivateLake.lean` (the builds that need the private Lake of the app, and the advice
  that names it),
  `LeanTests/EngineStartMessages.lean` (what the status line says while the lookup runs or runs
  over its limit);
- the document of a setup: `LeanTests/DocumentIdentity.lean` (with the real Lake, in both engines:
  each spelling of a path, links between projects, changed and removed settings, moved links, kept
  answers, the project of a package's file by each path to its folder), `LeanTests/LinkedFolders.lean`
  (folders of sources, packages and packages folders behind a link that leads out of a project: the
  project found, the exact sizes in both engines and in the worker of the CAD view, and the note beside
  an import that is not found), and in the lane `lookup` of
  `tests/engine/run.sh` a project whose file is named by each spelling of its path;
- the question before an import: `LeanTests/FreshImports.lean` (with the real Lake, in both engines,
  in the editor's rounds and in the worker of the CAD view: changed sources, half a build, a module
  that imports one more, each part of a compiled module written while Lake answers, native libraries,
  compiled code that only the app's Lake traces, a CAD library that appears in the project or goes
  while an engine runs, headers that are typed, the time limit, a close, an edit and **Stop
  Trusting** during the question, and what the editor asks again by itself), in
  `tests/engine/cad_hosts.py` its group `running-engine`, in the lane `lookup` an engine program that is
  killed during the question, and `tests/scenarios/new_cad_file_explorer.txt` and
  `new_cad_file_named.txt` (a new file in the terminal editor, without Restart Engine);
- the package overrides: `LeanTests/PackageOverrides.lean` (which folder each package has, the bounds of
  the file, and with the real Lake the overrides that appear, change and are removed while a file is
  open, in both engines and in the CAD view's worker), and `tests/pty/test_verdict_ground.py` in the
  terminal editor;
- the running lookup and its authority: `LeanTests/LookupPermit.lean` (a real child under a permit of
  the decision and one of the invocation); `tests/engine/run.sh` lane `lookup` (a project whose every
  Lake run takes over a second, in a folder no trust record covers, checked from the command line;
  and a project whose import is not rebuilt: no verdict, exit 3), which `scripts/gate.sh` runs
  as a step of its own;
- the marks: `LeanTests/TabCheckStates.lean` (every engine and check state of a tab against an
  independent statement of the rules), `LeanTests/VerdictOracle.lean` (a positive mark implies a
  running engine finished exactly the tab's text, with current inputs and the project's settings),
  `LeanTests/VerdictCurrency.lean`, `tests/pty/test_verdict_currency.py`;
- elaboration against Lean's own server: `scripts/elab-parity.sh --gate` fails when the engine says
  (a `project:` line) that Lake gave it no answer for a file, instead of reporting only that the
  diagnostics differ.

Proved: nothing specific to this note. The marks' vocabulary and where each word appears are
established by the tests above and documented in `docs/proved/VOCABULARY.md` and
`docs/proved/MARKS.md`.

## Known limits

- An open tab whose import is edited later keeps its mark until its engine starts again; Lean would
  still import the old compiled file, so the mark keeps saying what Lean would say.
- `ideil-engine … --then FILE2` resolves a new workspace before opening FILE2 in the
  embedded and supervised engines. Within one workspace they can reuse the engine
  when the settings apply. The external server keeps its initial workspace.
- A file that starts from a kept answer or from the project record shows the busy mark with ` [awaiting Lake]`, `⟳` on
  its tab, and no dash or tick, until its own answer arrives: in most projects a moment, at most the length of one
  Lake lookup.
- The record is made only from a successful `lake env`; when that run fails or times out, every file
  takes the full lookup until one succeeds.
- `lakefilePrecompiles` is a text check of the lakefiles; a lakefile that turns precompilation on in
  a way the check does not read is found only when a file's answer lists libraries or plugins.
- On the external engine the no-project state follows IDEiL's own warnings only (above); what the
  server's own lookup found is what the server reports.
- The record and the per-file answers live in the app's process; a new process pays the first
  lookup again.

## The default targets of a lakefile

The "imports not built" message says `run build (F7)` when a plain `lake build` builds the module,
and says that a module "is outside the default target" when it does not. Both are statements about
the project, so each needs a ground: IDEiL reads the lakefile (`Ideil.Project.DefaultTarget`) and
never runs it (a run of a lakefile is a run of the project's code, and a Lake run for each warning
is slow). Build reads the same default targets to find out which Lake it needs: a module over a
library that comes with the app is compiled by the app's private Lake
(`docs/design/bundled-libraries.md`, "The private compiler and Lake").

- **A `lakefile.lean` is read as tokens of code** (`Ideil.Lang.LeanTokens.tokens?`): string
  literals with escapes, raw strings, interpolated strings with the code of their holes, character
  literals, line comments, nested block comments and documentation comments are text, and brackets
  are counted in code only. A default target is a `lean_lib` or `lean_exe` after
  `@[default_target]` at the start of a line, with `roots`, `globs` and `root` as literals in its
  `where` block or structure instance.
- **No answer when the file cannot be read with confidence**: a comment or string that does not
  close, brackets that do not match, a string after an identifier that ends elsewhere when it is
  an interpolated string (only the elaborator knows which it is), a declaration whose layout is
  not one of the known forms, a package with a `srcDir`. The message is then the explicit command,
  `lake build <Module>`, which is right in every case.
- **A positive answer needs only what was read; a negative one needs everything.** A file can have
  default targets that the reader cannot follow: a default `target` (its build can build any
  module: IDEiL's own `ideil-art-logo` builds the art tool's modules), a default library inside a
  `meta if`, one with a `srcDir` or with roots that are not a literal, the command `attribute`, a
  command that runs code or defines syntax. The read targets are then a lower bound
  (`Defaults.complete` is false): a module they reach is built by `lake build`, and the message
  says Build (F7); for any other module the message gives the command and makes no statement about
  the default target. "Outside the default target" is said only when every default target was
  read.
- **A field that widens a build makes the answer incomplete**, in both forms of the lakefile: a default
  library or executable with `needs`, `extraDepTargets`, `defaultFacets` or any field outside a short list of
  plain ones (`plainFields`: options, arguments, names), and a package with `needs` or `extraDepTargets`. Lake
  then builds other targets with the default ones. A default target with a `srcDir` is not read (its modules
  are not below the package's root), and a package with a `srcDir` gives no answer.
- A `lakefile.toml` is read as Lake reads TOML (`Ideil.Lang.Toml.read?`, which follows the toolchain's
  `Lake.Toml.loadToml`: its grammar, its CRLF made LF, its rules for keys and tables defined twice): basic,
  literal and multi-line strings with their escapes, quoted and dotted keys, comments, arrays over lines,
  inline tables, `[a]` and `[[a]]` headers. `defaultTargets` and each table of the arrays `lean_lib` and
  `lean_exe` are read from the table that results, in whatever form the file gives them (array tables, an
  array of inline tables); of a library its `globs` when it has them, else its `roots` (Lake builds a
  library's `globs`, which are its `roots` by default), of an executable `root`, as Lake decodes them, and a
  key Lake does not read for that kind of target changes no module. The reader gives no answer for a text Lake
  refuses, and also for a number other than a plain decimal integer, a float, a date-time, arrays and inline
  tables nested more than 64 deep (a value inside 64 is read), a key of more than 64 simple keys, more than
  10,000 keys in the file (`maxDepth`, `maxKeyParts`, `maxKeys`), and a name that is not a plain identifier
  (`«…»`, a number component): Lake would read such a name its own way. The limits keep the reader's time
  proportional to the file's length (it runs on a trusted project's lakefile with no time limit of its
  own): a key's path is numbered once, a table being built finds a key by an index, and the scopes of array
  tables are persistent maps. Also rejected: keys as lists extended at their end and tables
  searched pair by pair, which took 11.2 s on a key of 32,000 parts and grew with the square of the number
  of keys. The rejected alternative: the line reader that cut each line at the first `#`
  outside a quote and took the text between `=` and the end as the value, removing quotes; it kept the quotes
  of a literal string (`name = 'A'` gave the library `'A'`, so its modules were called outside the default
  target), left escapes undecoded, missed quoted keys and an array of inline tables, and refused every file
  with a multi-line string.
- Identifiers are compared without their `«»`: `@[«default_target»]` marks a default target, and `«roots»` is
  the field `roots`. The attribute's name counts by its last component (`Lake.DSL.default_target`).
- A string that can be an argument (after an identifier, a literal or a closing bracket) and the string of a
  `name!"…"` other than `s!`, `m!`, `f!` (`panic!"{"`) are read only when their plain and their interpolated
  reading end at the same place; otherwise the file gives no answer.

Rejected: counting brackets line by line and cutting each line at `--` (a `"["` between two
default targets hides the second one, and its modules are then called outside the default target);
the highlighting lexer (`Ideil.Lang.Lex`), which colors every line and never refuses one, where
this reader must refuse what it cannot tell; treating an unreadable part as absent (a partial list
presented as the whole list is what makes the negative statement false).

Tests: `LeanTests.LakefileDefaults` (the forms, text that is not code, files not read, files read
in part, IDEiL's own lakefiles, TOML's strings, keys and tables as Lake reads them, the reader's
limits at and one past each, a library's `globs` over its `roots`, what the product says), the
extreme inputs of `LeanTests/Fuzz/Extreme.lean` (documents at and over the limits, each within
1 s of CPU time), the fuzz target `lakefile-noise` (comments and string literals with brackets and
`--` inserted at random never change the answer), the fuzz target `lakefile-toml` (on random and
mutated documents, the TOML reader's table is the one that Lake's own reader, run in the test
process, builds, the default targets read from the text are those read from Lake's table, and the
reader refuses only what Lake refuses or what it refuses on purpose; 1,111,000 inputs at random seeds and four times the length showed no difference), and
`tests/pty/test_default_target_note.py` (the message in the running editor).
