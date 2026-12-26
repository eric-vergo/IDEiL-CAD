# Workspace trust

Workspace trust decides whether IDEiL may run code that an opened folder chooses: its lakefile, its
Lean files' `#eval` and `initialize`, its native libraries and plugins, the programs its `.git/config`
names, the scripts of a site built inside it. A folder no trust record covers is in *restricted mode*:
IDEiL shows and edits it, and runs none of its code. This note covers the model and the store
(`Ideil/UI/TrustState.lean`, `Ideil/UI/TrustPolicy.lean`, `Ideil/Project/Trust.lean`), the prompt and
banner (`Ideil/UI/TrustPrompt.lean`, `Ideil/UI/RunTrust.lean`, `Ideil/UI/PxTrust.lean`), the type that
every start of a folder's code must hold (`Ideil/Rt/Permit.lean`), the check of the built programs that
backs the type (`lake exe ideil-reach`, `LeanTests/Reach.lean` and `LeanTests/Reach/`), and the rules
for git, toolchains, web pages, tree walks, child processes and files the user opens that sit beneath
or beside it. The per-row summary is `docs/SECURITY.md` (rows S-1, S-4, S-7, S-16 to S-21, S-26,
S-27, S-29 to S-31, S-33).

## The problem

IDEiL runs a folder's code without a sandbox. Opening a Lean file of a Lake project runs
`lake setup-file`, which elaborates the lakefile, and then elaborates the file, which runs whatever
its commands and its imports' initializers do; git, started in the folder, reads the folder's own
configuration, which can name programs. A folder that arrives from elsewhere (an archive, a clone,
a shared drive) therefore has to be treated as hostile code until the user says otherwise.

The requirements:

1. Opening a folder or a loose Lean file runs none of its code until the user trusts it. A file that
   the user makes in IDEiL is the user's own text and needs no question, as long as it is that text.
2. What restricted mode keeps: the file tree, the editor, IDEiL's own highlighting, search, the
   Markdown preview, images, the text outline and the terminal panel (the user's own shell).
3. The check is made where the code would run, not where the user clicked: the Lake workspace's
   root and the place where the file really lies for the engine and builds, the repository's top for
   git.
4. A start of a folder's code that skips the check must not compile; the remaining ways around the
   type (an ungated primitive, Lean's own process start, unsafe code) must be found on the built
   program, not by reading source text.
5. A trust decision that is taken back (Stop Trusting) ends what is running for that folder.
6. A mistyped setting never trusts everything; the product build reads no variable that names a
   trust file or switches trust off.

## The design

### The model

`Ideil.UI.Trust` has three values. `trusted`: a record in the trust store covers the subject.
`restricted`: trust is on and no record covers it. `unchecked`: trust is switched off, which only
the test build allows (`IDEIL_TRUST=off`); everything then runs. The third value exists so that
switching trust off changes nothing else: in particular `Trust.fullSubmodules` (git looks inside
submodules) holds for `trusted` only, never for `unchecked`.

Every command the reducer can emit is classified by the most a run of it can start
(`Ideil.UI.Effect`, `Cmd.effect`, `AppJob.effect`, `BlueprintOp.effect`). Five effects run code the
folder chooses (`Effect.runsFolderCode`): `git`, `lake` (`lake build`), `engine` (`lake setup-file`,
then the file's own code and native libraries), `blueprint` (`lake exe vbp` and the site
generators) and `site` (serving or showing a site built inside the folder, whose pages' scripts would
run in IDEiL's web view). The others run none: `inProcess` (work in IDEiL's own process), `tool` (a
system program IDEiL chooses on the user's action and gives none of the folder's code: the browser
for a link, the Trash, the terminal's viewer window, the Library's git in IDEiL's own folder,
`codesign` of IDEiL's own app) and `terminal` (the user's shell). The classification has no
catch-all case, so a new command or job does not compile until it is classified.

The decision is `Trust.permits`: restricted mode refuses exactly the five effects that run folder
code; `trusted` and `unchecked` allow everything. `allowed t c := t.permits c.effect`. A refused job
answers at once (`AppJob.refusedAnswer`), so the reducer never waits: `git status` as "not read",
the gutter's diff empty, a user's git command failed with the restricted-mode message, a site serve
or a generation refused with `Trust.refusal`.

A command that only hands a document to the engine bridge (open, switch, edit, save) is
`inProcess`; whether an engine starts is decided by the bridge's start path, whatever led there.

### The subjects of a check

A *subject* is a directory whose code would run (`Ideil.Project.Trust.codeSubjects`, `gitSubject`,
`Ideil.UI.TrustSubject`). An effect is allowed when every subject of it is trusted:

- for the engine and builds, first the Lake workspace's root (`lake setup-file` and `lake build`
  elaborate that lakefile), found by `engineWorkspace?` without reading the toolchain
  (`project-settings.md`, "The document of a setup"); for a Lean file outside any Lake workspace, the
  file itself;
- for the engine and builds, second the place where the file really lies, when a symbolic link leads
  there from the workspace: the text there runs. The whole physical path is compared, so a link to the
  file, to its folder or anywhere above counts, and it is read from the disk at each check;
- for git, the nearest directory at or above the folder's real path that holds a `.git` (a
  directory, or a file for a worktree or submodule), because git finds the repository from the
  physical folder. Through a symbolic link the subject is the target's repository.

The second place is named by the widest folder that one answer can sensibly cover, so a folder is asked
about once and not for each file in it:

| The file really lies in | The second subject |
|---|---|
| the workspace itself (no link, or one that stays inside or lies above it) | none |
| another Lake project | that project's root |
| a folder in no project | the folder that the link leads to; for a link to one file, the folder of that file |
| a package of the workspace's packages folder, which is itself behind a link | that packages folder |
| a folder that also holds the workspace | the file itself, never that folder |

Neither place lends its trust to the other. A document behind a link in a trusted project runs no text
of an untrusted folder, and a trusted file does not run with the lakefile of an untrusted project. The prompt names only
the places that are not trusted, each with its kind ("Lake project behind a link", "Folder behind a
link"), and each folder by its full path: for a link to one file it is the folder in which the file
really lies, since trust is given to folders and not to single files of them. Taking back the trust of
either place ends the document's processes. When a link on the path of an open document gets another
target, the next start or text is refused, and the banner names the new place. The prompt does not open by itself then (`TrustView.quiet`): it would take the keys of a user who
types in the document, and one of them could answer it. The banner's **Trust…**, `Workspace: Manage
Trust…` and Restart Engine open it.

The subject is found for one path. `lake build` of a trusted project compiles whatever its lakefile
selects, also a source folder that a link in the project leads to: the lakefile could name that folder
without a link.

A symbolic link has a target that the check can read. A hard link has none: it is one more name of the
same file, as much a file of the project as any other, and no check can tell where its text came from.

**The place of a text.** An engine gets the text that the tab holds, and that can be older than the
answer of the path: a link is removed or gets another target, and the tab keeps its text (always when it
has unsaved changes). So a document records the physical path at which its text was read
(`Document.readAt`), and a text runs only when the path as it leads now and that place are both trusted
(`Trust.forText`, `Trust.textSubject?`). The rules:

- A reading of the file sets the place (`Document.loadExact`, `readPlaced`): the physical path is found,
  the file is read by that path, and the path must lead there still; else the place is `Document.nowhere`,
  which is never trusted. A save sets it to where the text went (`placeOfSaved`). Nothing else changes it,
  also not an edit, Undo or a removed link.
- The place goes with the text: into each engine with its text (`Engine.textFrom`), into the CAD worker's
  session (`CadWorker.DocVersion`), and into the recovery copy (`recovery-and-hot-exit.md`), so a session
  that comes back asks the same question.
- When the path leads elsewhere, the look at the disk reads a clean tab again, which sets the new place. A
  tab with unsaved changes keeps its text and its place until it is saved or reverted.
- The question about the place looks at the records for that path alone (`levelAt`). When a link stands
  there by now, the trust of its target says nothing about the text.
- **Trust** and **Stop Trusting** record exactly the path that was shown (`grantNamed`, `revokeNamed`). A
  link that takes the place of the folder while the question is open changes nothing in the answer.
- A path that the system cannot give a physical path for (too long, no permission for a folder on the
  way) is restricted (`exactPath?`).

A record on a folder below the subject does not cover it: trusting a subfolder of a project does not
let the project's lakefile run. A file of an installed toolchain's own sources (`toolchainSource`:
under elan's `toolchains/<name>/src/` or IDEiL's own toolchain's `src/`) is no subject at all; such
files open read-only with no engine.

### The store

The records are the `trust` file of the settings folder (`IDEIL_HOME`, else `IDEIL_CONFIG`'s folder,
else `~/.config/ideil-cad`; `Ideil.Project.ConfigDir`). One canonical real path per line
(`Ideil.UI.TrustStore`); a record covers its path and everything below it (`TrustStore.coversOne`:
`p == e` or `p` starts with `e ++ "/"`), so a folder record covers its files and its subfolders, as
trusting a parent folder does in VS Code, and a file record covers that file alone. Paths are made
canonical with `realpath(3)` before every comparison (`Trust.canonical`); a path that does not exist
yet is its nearest existing ancestor's canonical spelling followed by the rest.

A path that cannot be recorded as itself is never written (`TrustStore.recordable`): one holding a
C0, DEL or C1 control (a line break would make two records), or a blank at an edge (which the
reader trims, which would record a sibling). **Trust** then fails with a message instead of
recording another folder.

The store is read on every check, by the bounded reader (`ConfigDir.readText?`, `ConfigDir.smallCap`:
a regular file, never through a link). A record written by another window counts at once. A store
that cannot be read counts as no record, said once on the message line.

`TrustMode.of` computes where the records are. In the product it ignores every variable but the
settings folder's: the mode is `store (<settings folder>/trust)`. In the test build `IDEIL_TRUST`
may be `off` (trust off), an absolute path (another store file, for the suites' fixtures), or empty
or unset (the default). Any other value, a typo or a relative path, is trust on with no records at
all: a mistyped setting fails closed. With no settings folder (`IDEIL_HOME=off`, no `HOME`) and no
`IDEIL_TRUST`, **Trust** records in memory for this run only (`sessionGrants`), and the editor says
so once.

The variables that move the whole settings folder (`IDEIL_HOME`, `IDEIL_CONFIG`, `HOME`) move the
trust file with it. So a process that can set the environment of a launch can hand IDEiL a settings
folder whose trust file trusts every folder. That process runs as the same user, which
`docs/SECURITY.md` names as no boundary; what holds against it is that no variable names a trust file
by itself and none switches trust off in the product. A store at a fixed place regardless of the
environment was considered and not taken: it would have to ignore `HOME` as well to mean anything,
and every isolated run of the product under a scratch home would read, and on **Trust** write, the
user's real trust file. The other things the environment cannot do to the product (run a stand-in
for one of IDEiL's programs, switch trust off, inject faults) are the test hooks, which only the test
build reads (`product-build.md`); and whatever folder the environment names as IDEiL's toolchain, a
second-checker verdict comes only from the checker program the build recorded (`second-checker.md`).

**A remembered Stay restricted.** The prompt's **Stay restricted** writes the subjects it named to
`trust.restricted` beside the trust file, in the same line format and under the same rules
(canonical paths, recordable paths only, the bounded reader, never through a link, never the trust
file itself under another name: `sameAsTrustFile`). A record there matches exactly its own path
(`TrustStore.remembers`), never a folder inside it, and no trust decision reads the file (`levelOf`
reads the trust file alone). A tampered file can therefore at most make IDEiL ask again or not ask;
it never trusts or runs anything (`docs/SECURITY.md` S-27). **Trust** and **Stop Trusting** forget
the remembered choice for what they record or remove.

**The files that the user made here.** New Part, New File with its save, and New File of the Explorer
write a file that was not there, with the text that is in the editor. The question "trust this file?"
would ask the user about the user's own words. `trust.own` beside the trust file records such files
(`Ideil.UI.OwnFiles`): a line has the SHA-256 of the text as it was written and the file's canonical
path. The rules:

- A record is no trust in a path. It says something about one file with one text. A Lean file in no
  Lake project (`TrustSubjectKind.file`) counts as trusted while all of this holds
  (`Trust.ownHeld`): there is a record for its real path with the digest of the bytes that are there
  now; neither the path as it is spelled nor the real path lies in a Lake project; no remembered
  **Stay restricted** names it; and no import of its text names a `.lean` or `.olean` file beside it
  (beside its real place or beside a link to it). Whatever cannot be read or decided counts as no.
- The text of the tab counts too, and not only that of the disk. Each text has an origin
  (`Ideil.Core.TextOrigin`): the place where it was read or saved, and the SHA-256 of the file's text
  then. The own-file rule wants that digest among the records as well. Otherwise a tab with a text of
  another program (one that stayed open, or that took a recovery copy) would run as soon as the disk
  had the recorded text again. An edit does not change the origin, and neither do Undo and Redo.
  A recovery copy keeps it in its header. An origin without a digest does not count as own: a copy of an earlier IDEiL, or a tab whose
  undo history holds texts of two origins (`TextOrigin.taken`).
- A tab has the digest of an own text only when each text of its undo history comes from own texts. A
  save gives the digest of the new text only when the text before it was own or fresh (`Trust.writingOwn`). A tab
  that had a text of somebody else stays without one after a save, whatever the user typed. IDEiL asks
  about it until the user trusts the file, or until the file has a recorded text and is read again
  with a new history (opened anew, or Revert File).
- A save removes the record of the text before, while an engine, a view or a second window can still
  hold a text of that origin. Each process keeps the records that it saw (`Trust.ownSeen`), and they
  count as long as the file has any record. Stop Trusting forgets them.
- So the question comes for a file below a lakefile, for a file that another program changed or
  replaced while IDEiL was closed, for a copy under another name, and after a rename.
- Every save goes through `Trust.writingOwn`. A save under a new name adds the record. A save of an
  open file renews the record only when the origin of the tab's text is own, whatever the disk has: the save of
  a text that came from somewhere else does not make it the user's own. The record of the new text is
  written before the file, and that of the old text is removed after it, so that a crash between them
  leaves a file with a record.
- The decision is asked at each start and for each text, as that of the trust file is. When the file
  changes on the disk while it is open, nothing more runs, and the banner shows.
- **Stop Trusting** of the file, or of a folder above it, removes its records. `Workspace: Manage
  Trust…` names the file. When the file of the records cannot be read, the command says that it failed,
  and that file gets the ending `.bad`, so that it does not count again later. IDEiL then asks about
  every file that the user made here.
- The file has the bounded reader and the recordable paths of the trust file. A link in its place is
  not followed, neither to read nor to write. It keeps the newest `OwnFiles.maxLines` records. A line that is not exactly a digest and a path
  counts for nothing.

What a record cannot tell: who wrote a file whose bytes are the recorded ones. Such a file is the same
text, so it runs what the user wrote. It also says nothing about anything outside the file: Lean, the
libraries of IDEiL that it imports, and files that its code reads when it runs. A text that the user
pastes into a new file is the user's own text for this rule. An import that is typed and not saved
gives no question: Lean does not find a file beside a loose file, and the question comes with the save.
A remembered **Stay restricted** of a folder is about that folder and not about a file in it, so a
file that the user makes there runs.

### The permit

The pure decision says what may run; the type `Ideil.Rt.Permit` makes sure nothing that runs a
folder's code starts without asking it.

```lean
inductive Permit.For where | engine | lake | git | blueprint

structure Permit (e : Permit.For) where
  private mk ::
  subject : String
  private asked? : Option System.FilePath
```

The process's starts of folder code go through four functions only: `Permit.spawn`, `Permit.run`
(a process), `Permit.loadDynlib` and `Permit.loadPlugin` (native code into IDEiL's own process). Each
takes a `Permit e`. The constructor is private to `Ideil/Rt/Permit.lean`, and safe Lean code obtains a
permit from two functions only:

- `Permit.ask e path` asks the process's one trust decision. The decision is installed once, as the
  program starts, by `Ideil.Project.Trust` (`initialize Permit.installTrustDecision decide`); a second
  installation throws and changes nothing. `Trust.decide` uses `forGit` for `git` and
  `forWorkspace` for the rest, then `Trust.permits` on the effect; it throws the refusal otherwise.
  Without an installed decision `ask` throws `notInstalled`: nothing of any folder runs.
- `Permit.ofInvocation` makes the permit of a process whose own start is the authority: the engine
  worker (started by a supervisor that held a permit for the folder) and a file named on
  `ideil-engine`'s command line (the user's own order for that file, as `lean FILE` is).

`Permit.withEnd` takes a permit and gives the same one with a second question, which can only end it
earlier.

A start site that calls one of the four functions and whose trust check was removed has no permit to
pass and does not compile. `lake exe ideil-reach plants` checks this: it removes the check from each
start site in turn and requires the compiler to refuse each planted module.

**A permit is not consumed and carries no time.** A start site asks for a new one before every start.
The engines take their gate as a function (`Supervised.State.gate`, `External.Config.gate`;
`Embedded.create` takes the permit), and the bridge's `EngineBridge.engineGate` asks about the path as
it leads at that moment and about the place of the text, before every worker or server start, every
restart and every text handed to an engine (`openDoc`, `update`, `refresh`, a check of the scratchpad, a
re-check). A trusted folder replaced by a link is therefore restricted from the next such moment on. A
server that has several documents asks about each of them (`EngineBridge.HeldTexts`): one refused text
gives no start and no restart for all of them, and the refused document is closed there.

**A permit is about the folder in which the process runs.** A build, the blueprint and the site
generators run in the project that was found for a file. `Trust.permitFor` asks about that project's
root, and also about the file or folder for which the run is, with the place of its text
(`EngineBridge.Asked`). Both are asked again while the permit is used. So a link that gets another target
between the two moments gives no permission for the project found before. A tab that no engine runs (a
licence, a Markdown file) does not count: a build from it asks about the project alone.

**A process that outlives its start** (a Lake lookup) asks `Permit.stillHeld` every
`trustRecheckMs` (250 ms) while it runs (`Ideil.Project.runWithTimeout`). The question goes to the
authority that made the permit and to no other: a permit of the trust decision asks the decision
again about the same path and effect, so **Stop Trusting** ends the lookup within a quarter of a
second; a permit of the invocation stands while the process runs, because the trust store was never
what allowed it. The lookup's end is reported as one of `RunEnd.exited`, `timedOut` or
`stopped why`, never folded together: a stopped lookup says "was stopped before it answered" with
the refusal, never the time limit. How such an answer is shown is in `project-settings.md`.
An engine asks Lake before it imports the CAD library (`project-settings.md`, "The question before an
import of `CadView`"). That lookup has the permit of its engine with an end of its own
(`Permit.withEnd`): it also ends when the engine closes, and when a newer header takes the place of
the one that it is about. In a worker the permit is the one of its invocation. The supervisor kills
the worker when trust is taken back, and the lookup's process group ends with the worker.

What the type holds, exactly: a call of the four gated functions needs a permit, and one is made only
by `ask` and `ofInvocation`. It does not stop a declaration from calling the ungated primitives
(`Ideil.Rt.IO.spawnUngated`, `runUngated`, `Ideil.Rt.Pty.spawnUngated`, which exist for IDEiL's own
tools by full path and the user's shell), Lean's own `IO.Process.spawn` or `Lean.loadDynlib`
instead. That is the reach gate's work.

### The reach gate

`lake exe ideil-reach` (`LeanTests/Reach.lean`; rules in `LeanTests/Reach/Rules.lean`, the C side in
`LeanTests/Reach/CObjects.lean`, the lists in `LeanTests/Reach/Allow.lean`, the plants in
`LeanTests/Reach/Plants.lean`) checks the rule on what `lake build` produced, after elaboration.

**What it reads.** The environment of every module under `Ideil/` and `IdeilGui/` with `Ideil.lean`,
`IdeilGui.lean` and each program root (`*Main.lean`), imported without running an initializer; the
packages linked into the programs (LeAnTeX, PILean) are checked with them. Each program
root declares `main`, so each is imported in an environment of its own, in a child process
(`--group`). In the environment a reference is a reference whatever its spelling: an `open`, a
namespace, guillemets, a second binding of the same C symbol and a chain through helpers all reach
the same constant. It also reads the objects built from `c/`.

**Classes and primitives.** For each class of effect a set of *primitives* is fixed: constants of
the toolchain or of IDEiL through which the effect happens, by name, or by the C symbol an
`@[extern]` binds (every constant bound to that symbol is a primitive too). The classes are `start`
(a process start: `IO.Process.spawn`, `lean_io_process_spawn`, IDEiL's `ideil_sys_spawn` and
`ideil_pty_spawn`), `load` (native code), `import` (compiled modules, initializers), `elab` (the
entry points of elaboration, named one by one), `eval` (the evaluator), `read` (file opens: the
bounded readers are sealed, the toolchain's writers are cut), `list` (folder listings: the one walk
is sealed, a listing named as flat may not be recursive), `mint` (the makers of a permit: the
constructor, `ofInvocation`, `installTrustDecision`, the trust mode's override, `unsafeCast`,
`sorryAx`, `lcProof`, `lcAny`, `lcUnreachable`; direct references only) and `hole` (the test build's
one-gate-open switch).

**Reaching.** A declaration reaches a primitive when a chain of references leads from it to one;
the references followed are those of a constant's value and type, the function an
`@[implemented_by]` names, a `@[csimp]` replacement and the unsafe twin the compiler takes for a
`partial def`. A declaration is the outermost one whose source range holds the constant, so a
`where` helper belongs to its parent.

**The rule.** Every declaration outside the toolchain's library that reaches a primitive must be

- a **gate**: a declaration with a parameter whose type is headed by `Ideil.Rt.Permit`, of any
  effect, used or not (for the classes that run a folder's code). Nothing is followed beyond a
  gate: its caller must hand it a permit; or
- **listed** in `Allow.lean` with a kind and a reason. *Sealed* kinds (IDEiL's own tool by full
  path, the user's own action, a bounded reader, the one walk, a flat listing, a build-time step, a
  test hook, a worker entry, and others in `Kind`) say the declaration is safe to call from
  anywhere, so its callers are not examined. *Open* kinds (`primitive`, `inner`) allow only the
  declaration itself, and whatever refers to it is checked in turn. A declaration that takes the
  program to run, or the folder to run in, from its caller is listed as open, and the callers that
  fix the argument are the sealed ones.

So "every start goes through a permit" means exactly: on every chain of references from a
declaration of IDEiL to a start primitive there is a gate or a sealed declaration, or every
declaration on the chain is listed. Beside the classes: every `@[extern]` must bind a symbol an
object of `c/` defines; every `@[export]` and every axiom is listed; and every declaration that
returns a permit and is unsafe, opaque, bound to C or replaced when compiled is reported.

**C and Objective-C.** The symbols each object imports and defines (`nm`) are recorded in
`scripts/c-symbols.txt` and compared at every run; an import the record lacks fails, whatever its
name. An Objective-C message is sent through a stub named after its selector, so the selectors are
in the record too. An import that starts a process, looks a function or class up by name, opens a
file or lists a folder needs an entry with its reason; string constants are scanned for a short list
of names such a lookup would be given; an object's code must lie in its text section alone, and that
section may hold no system-call instruction.

**Commands.** `check` (exit 0 when nothing is unlisted or stale), `list` (every finding with one
chain of references), `selftest`, `plants`, `try F.lean` (what the gate reports for a file compiled
against the built tree), `c-record` (rewrite the C record).

**Plants and self-test.** `selftest` compiles a module of ways around the rule (`ReachPlants`)
against the built tree as part of the product and requires every one to be reported and every
control to stay unreported. Among the Lean plants: a second binding of the C start under another
name, a namespace in guillemets, the runtime's C symbols bound directly, C text inlined into
compiled code, an ungated run, a start behind `open … in`, a start kept as a value in a table, a
harmless body replaced by a start through `@[implemented_by]`, a start through three helpers, an
import with initializers on, a read behind an `open`, and a declaration named like a listed one's
helper. The C plants are appended to a copy of `c/ideil_pty.c` (`forkpty`, `execvP`, `wordexp`, a
raw `syscall`), the Objective-C ones read under the name of an existing object (a class found by
name). `plants` holds the plants of the other kind, described under "The permit".

**What the gate does not establish** (stated in `Permit.lean`, `Rules.lean`, `CObjects.lean` and
`docs/SECURITY.md` S-33): that a function which takes a permit uses it, and for the folder and the
effect it was asked for (that is read in its code); that a declaration listed as sealed is safe for
every argument (the reading recorded as its reason); an effect reached through a constant on none of
the lists of primitives; what a function value does after it is handed on (the declaration that
mentions the primitive is the one checked, not the one that later calls the value); calls inside
the toolchain that go through tables, which is why elaboration's entry points are named one by one
and the list can miss one; in C, which function of an object uses an import, a name built at run
time (or a literal not among the scanned names) handed to an import the object is already allowed,
instruction bytes kept as data, and code not built from `c/` (the toolchain's runtime, the system
frameworks).

### The prompt and the banner

**When it asks.** One update hook (`trustKick`, `Ideil/UI/RunTrust.lean`) asks the shell for the
subjects of every new workspace root and every new active Lean file (`AppJob.checkTrust`,
`Trust.subjectsOf`). This one place covers the start, Open Folder, Open Recent, the Welcome page, the
tree's Open as Workspace and a tab switch to a file of another project. The prompt opens as soon as a
restricted subject has not been put to the user in this session and no other dialog or overlay is
up. There is no migration: a project on the recent list has no record until the user answers. With
trust off the hook does nothing.

**What it names.** The subjects, not the opened folder (`subjectsOf`): for a folder, its Lake root
and its repository's top when it has them; for a Lean file, its Lake root, else the file itself; one
per canonical path (a Lake root that is also the repository's top is named once, as the Lake
project). A folder with neither a lakefile nor a `.git` at or above it runs nothing of its own, so
opening it asks nothing; a loose Lean file in it asks for itself when it becomes active. The prompt
(`trustDialog`, titled "Trust this folder?") says the folder can run code when IDEiL checks it, names
each subject with its kind ("Lake project", "Git repository", "Lean file", "Lake project behind a
link", "Folder behind a link") and its full path, says "Trusting a folder
also trusts every folder inside it.", and what restricted mode keeps. IDEiL follows the subject rule
rather than VS Code's (which records the opened folder) because the answer must be exactly what the
checks read: trusting the opened subfolder of a project would not let the lakefile run, and the
prompt would come back.

**The answers.** **Trust** (`Command.trustGrant`) records exactly the named subjects
(`AppJob.grantTrust`, `Trust.grant`), checks the root and the file again, sends `Cmd.docSwitched`
(the bridge's start path runs again for the active tab and starts the engine) and a git status, and
runs a blueprint open or an extraction that the refusal kept (`SiteState.afterTrust?`).
**Stay restricted** remembers the choice on disk for the subjects named; the prompt does not open by
itself for them again, the banner stays. Esc closes the prompt for this session only. The selection
starts on **Stay restricted**, so Enter alone never trusts. When a choice is remembered the prompt
says so and offers **Forget Choice**.

**The banner** (`Ideil.UI.Banner`, pixels in `Ideil.UI.PxTrust`) is a row across the window under the
command bar while a subject of the root or of the active Lean file is restricted
(`TrustView.bannerShown`), with **Trust…** (opens the prompt) and `×` (hides it for those subjects
for the session). The cells and the pixel row share one mouse rule (`Banner.hitAt`). Its colours are
the theme's `banner` and `bannerIcon` slots (`banner.background`, `banner.foreground`,
`banner.iconForeground`), whose defaults follow the list's active selection, as VS Code's do.

**Manage Trust and Stop Trusting.** `Workspace: Manage Trust…` (palette) opens the prompt for the
restricted subjects; when everything is trusted it shows the folder's state and the records that
cover it (`TrustSubject.records`, `manageDialog`) with **Stop Trusting** and **Close**, Close
selected. **Stop Trusting** (`AppJob.revokeTrust`) removes every record that covers the folder, a
parent folder's included, which the dialog lists first (so a parent's record also stops covering its
other folders). The folder goes to restricted mode at once with its banner (no prompt opens by
itself), the served site stops, a running build is cancelled, and the engine restarts, so its start
path refuses and the kept engines whose documents trust refuses now stop.

### Where a refusal leads

Serving a site built inside the folder is the effect `site`. It is refused in two places: by the pure
model at the shell's job interpreter (`runJob` refuses `serveSite`), and earlier at the blueprint's
entry points, which refuse and open the prompt, keeping the open for after **Trust**. Every way to a
site goes through `openSite` (Open, Open in Web View, Open in Browser, Reveal in Blueprint, Ready to
Prove, the terminal's viewer) or `buildAndServe`. Sessions keep text tabs only, so no web tab of a
site is restored. IDEiL's own manual (`serveDocs`) is not the folder's and is served in any mode.
Blueprint Build in restricted mode asks the trust question as the other site entry points do.

### What runs for a project, and what its files can do before trust

Lake never runs under a toolchain other than the project's, whichever path starts it
(`Ideil/Project/Engines.lean`):

- How a project's toolchain is chosen and what each route runs is described once, in
  `engine-pool-and-lake.md` ("Toolchains and routes"): the language server runs in the project root
  only on the project's own toolchain and only when no dependency is missing, every server, Lake lookup
  and build gets its toolchain's environment (`Workspace.toolchainEnv`), a toolchain that cannot be used
  is refused (`Setup.lakeFor`), and nothing on the engine path is looked up on `PATH`.
- A `lean-toolchain` naming a toolchain that is not installed is route `missing`: IDEiL's own Lean
  checks the file outside the project (in `/`) with a warning that says the toolchain is not
  installed and how to install it. IDEiL never installs a toolchain and never runs `elan` to resolve
  one; no file lookup and no engine start lets Lake fetch missing packages (neither runs Lake while they
  are missing; the blueprint extraction's question about the build, `BuildState.judge`, is held to the same
  check), and a build the user starts in a trusted folder fetches them (`docs/SECURITY.md` S-7). An
  empty, malformed or unread
  `lean-toolchain` is route `missing` too. No `lean-toolchain` and no usable elan default is route
  `unresolved`: nothing starts.

The control files are read before trust and are untrusted input (`Rt.IO.readControl`): a regular file
only, decided by `lstat` and checked again on the opened descriptor, never through a link, opened
without blocking, with a size cap (`lean-toolchain` 4 KiB, elan's `settings.toml` 64 KiB, a lakefile
up to 64 KiB for the package name, `lake-manifest.json` and `.lake/package-overrides.json` 1 MiB each
for the path-package check). The
package name of a `lakefile.toml` is the `name` of the table that the TOML reader reads
(`parsePackageName`, `Ideil.Lang.Toml.read?`, whose time is linear in the text within its limits),
none when the reader refuses the text; a file longer than the cap is read up to the last line break
of its first 64 KiB. A linked
`lean-toolchain` is route `missing` with "… is a symbolic link". A toolchain name that starts with
`.` or is not a single path component is refused (`parseToolchain`, `toolchainDir?`). The trust check
itself needs only the root (`find? (toolchain := false)`, which returns `ToolchainOrigin.notRead`, and
every use of the toolchain refuses that).

At start-up the app runs no program in the opened folder and never asks which toolchain a folder
names: it puts IDEiL's own toolchain directory on `PATH` when it is installed, nothing else. The
terminal panel's shell in a restricted folder starts in the user's home folder with a line that says
why and gives the `cd`, with IDEiL's toolchain first on `PATH` and nothing of the folder on it; in a
trusted folder (the shell's folder and its Lake workspace both trusted) elan's shims lead, so `lean`
and `lake` follow the project, resolved only when the user runs a command (`Ideil/UI/App/Terminal.lean`,
`docs/SECURITY.md` S-26). A prompt that shows the git branch would run git with the repository's
settings before the user types anything, which is why the restricted shell does not start in the
folder. The line goes to the terminal's emulator before the shell's first prompt, and the folder's
name in it is written as a cell shows it (`Screen.safeChar`: a control as its picture, such as `␛`,
a C1 control as U+FFFD, a bidirectional or invisible character as its marker), so a name cannot
clear the screen, write a line of its own or make the emulator answer a query to the shell; the `cd`
it shows then holds the markers too, and is for reading. Weighed and not taken: the notice outside
the emulator (a message in the status line goes as soon as another one comes, and the place above
the prompt is where the user who opens the panel looks).

### What git may run

Git runs only in a trusted folder (effect `git`). Beneath that, as defence in depth
(`Ideil/Project/Git.lean`):

- every call starts with `-c core.fsmonitor=false` (no file system monitor);
- the calls IDEiL makes on its own (`status`, `rev-parse`, `diff`, `show`) add `--no-textconv` (and
  `diff` keeps `--no-ext-diff`), and `status` adds `--ignore-submodules=dirty` except in a trusted
  folder (`fullSubmodules`), so git starts no `status` inside a submodule whose own configuration
  IDEiL has not looked at;
- every filter driver the repository's own configuration defines (scope `local` or `worktree`) is
  switched off for the call (`-c filter.<name>.clean=` and the same for `smudge`, `process`, with
  `required=false`). The names come from `git config -z --show-scope --name-only --get-regexp
  ^filter\.`, which only reads configuration (`localFilters`). A name that `-c` cannot carry (`=` or
  a control character) means the call is not made (`guardedArgs` returns `none`), and so does a
  configuration that cannot be read (exit other than 0 or 1);
- paths are literal (`GIT_LITERAL_PATHSPECS=1`), output is parsed with `-z`,
  `GIT_OPTIONAL_LOCKS=0` keeps `status` from writing the index, and the variables of IDEiL's own
  environment that would choose another repository, work tree, index, object store, configuration
  or diff program are removed for every call (`envCleared`).

The user's global and system drivers are left alone: switching off every driver would break a
large-file extension's checkout in the gutter's diff, and the system file belongs to the machine's
administrator, not to the folder. The user's own commit, stash, add and reset from Source Control get
the first item only and run the repository's hooks, as `git` in a terminal does; they are refused, with
a message naming the drivers, in a repository whose own configuration defines a filter driver,
because running them with the drivers off would store other contents than the repository means and
running the drivers would run a program the repository names on every file.

### What a page may make IDEiL do

A web tab's page is untrusted. What its links may do depends on where the page comes from
(`Ideil.UI.WebSource`): `lean:scratch/` (which fills the Scratchpad) only from a book IDEiL bundles,
served by its documentation server; `lean:decl`, `lean:source` and `ideil:source` (which open a file
in the editor) from any page IDEiL's own servers serve; nothing from an internet page or a file. A
page whose navigation is under way counts as both pages until the load ends (`WebTab.navTo`), so a
page cannot send a link in the moment it is replaced. Every such link also needs a recorded pointer
press (`site-server.md`).

A page cannot make IDEiL run code. A fill of the Scratchpad moves no focus and raises no window; the
code is shown from its start, with a line naming where it came from; Enter does not run a page's
code, only the Scratchpad's Run button (or Scratchpad: Run) does, and an edit by the user makes it
the user's (`ScratchState.edited`; cursor moves are not edits). With two groups and the book active,
Run runs in the other group's Lean file and focuses it. No recovery copy keeps a page's code; the
history file gets it only once Run ran it. A Lean file opened from a page is elaborated only if its
folder is trusted, like any file.

### The one tree walk

Every recursive walk of the product goes through `Ideil.Project.Tree.walkWith` (`docs/SECURITY.md`
S-21); the reach gate's `list` class fails on a declaration that lists a folder and is not named in
its lists, and holds a listing named as flat to being non-recursive. `WalkRules` gives the walk's
name filters, ignore rules, file cap (20 000 by default), depth cap (12 by default) and link rule
(`WalkLinks`): `inside` (the workspace scan: follow a link whose target, fully resolved, lies inside
the root), `files` (list a linked file inside, never descend a linked folder) and `none` (`lstat`
only). Whatever the rules say, an entry named `.git` is never entered, a link whose real target lies
in a `.git` below the root is never followed (`underGit`), nothing outside the root is listed, each
real directory is walked once (so link cycles end) and the walk is bounded. The walk's order and its
users are described in `workspace-and-files.md`.

Three walks keep rules of their own and are named in the reach gate's lists: the permanent delete
(`Rt.IO.removeAll`, in C relative to descriptors, which must see every link to unlink it), the
Library's size of a book (which counts its `.git`) and Verify This Build (which reports every link
and odd entry).

### Opening a file the user names

A path the user opens (an argument, the session, a recent file, Quick Open, a link) may name
anything. Every whole-file read goes through `Ideil.Rt.IO.readUser` (`docs/SECURITY.md` S-29), on
which `readBytes` and `readFile` are built: `stat` first, a regular file only, opened without
blocking, the kind decided again on the opened descriptor, at most `userFileMax` (256 MiB) unless
the caller asks for a truncated read. A directory, a FIFO, a device, a socket, a link loop or a link
to nothing returns at once with its reason, and the tab loads with that reason as its load error
(saving is then refused). Links are followed for files the user opens, as VS Code does (a project's
sources may be links); the descriptor check makes a link to a device or a FIFO as safe as the thing
itself. Control files read before trust (`readControl`) still refuse links. An image tab opens at
once in a "checking…" state; its header probe, manifest lookup and hash run in a task
(`probeImage`), which a flag stops when the tab closes; an answer for another probe number is
dropped. The texture load has its own cap of 64 MiB (`c/ideil_gui_image.c`).

### What children inherit

A child gets only the descriptors 0, 1 and 2 its start names (`POSIX_SPAWN_CLOEXEC_DEFAULT`; a stream
handed on as itself is kept with `posix_spawn_file_actions_addinherit_np`, `c/ideil_spawn.c`), and
every signal at its default action and none blocked. A build (`SpawnArgs.ownGroup`, used by
`Build.startWith` and the resident blueprint session) runs in a process group of its own led by a
stopped placeholder (`startGuard`: `/bin/sleep 86400` in a new group). On macOS the placeholder is created
stopped (`POSIX_SPAWN_START_SUSPENDED`, `c/ideil_spawn.c`): with only the stop that `startGuard` sends
after the start, an editor or a worker killed between the two would leave it running, in a group with no
stopped member. The build is
spawned into that group. When the editor ends, however it ends, its children are reparented to a
process of another session, the group becomes orphaned while it holds a stopped member, and POSIX
requires the kernel to send SIGHUP and SIGCONT to every member; Lake and Lean take SIGHUP's default
action. When the build is reaped normally the placeholder is killed and reaped with it. Other spawns
(git, the generators, the setup calls) keep the editor's group.

## Alternatives considered

- **Everything in one module.** The reducer (UI core) cannot import the Project layer, so the pure
  model lives in `Ideil/UI/TrustPolicy.lean` and the store in `Ideil/Project/Trust.lean`: `State` can
  hold a `Trust`, and the proofs are about a module without IO.
- **Two levels (trusted / restricted).** With the switch off every folder would count as trusted, which
  would also turn on full submodule status; the third level `unchecked` keeps "off" a pure no-op.
- **One session-wide flag set when a folder opens.** Wrong for a command acting elsewhere (a git job in
  another root, a file of another project) and stale when another window records trust. The trust of
  the command's subject is read from the store at each check instead.
- **The check in the command runner only.** An engine start is not a command (it follows open,
  switch, edit and restart), so the bridge needs its own check; the decision is consulted where each
  process starts.
- **A record in the trust file for a file made here.** The record would hold for the path, whatever
  another program puts there later. The digest ties it to the text.
- **Trust for the folder in which the user makes a file.** The folder can hold files of others.
- **Asking at each place that opens a folder or file.** Many places, and a new one would be missed;
  one update hook covers them all.
- **The prompt names the opened folder (VS Code).** See "What it names" above.
- **Only the shell refuses a site.** The user would see a failure, not the way to the site; the entry
  points refuse first and lead to the prompt.
- **A Stop-Trusting check by a flag at the call site for the engine program**, or the engine program
  reading the trust store for command-line files, or no re-check at all. The first lets the caller
  decide what the permit means, which the type exists to prevent; the second stops a command line
  from working in every folder the editor never opened; the third would let a running lookup outlive
  **Stop Trusting**. The permit records its authority instead (`asked?`).
- **Text scripts over the source** for "nothing starts around a permit". Each spelling closed opens
  another; the gate reads the environment after elaboration instead. A linter run while each module
  elaborates would see the same references, but only in modules that import it, and a module that
  does not is the case to catch. Requiring the trust decision inside each primitive (no list at all)
  would need a second, ungated primitive for IDEiL's own tools, and the question returns for it.
  Reading the compiled objects of the Lean modules was not built: the compiler turns an `@[extern]`
  into a call of its symbol, so the environment's bindings say the same. One list of harmless C
  symbols and a short list of sensitive ones was rejected for a per-object record, because an
  object's whole import list is what a reader wants to see change.
- **A permit consumed by one start.** Linearity is not expressible in Lean's type system, and a start
  site asks for a new permit before every start anyway.
- **Git filter drivers.** Doing nothing beneath trust; switching off every driver (breaks the user's
  own large-file extension); `GIT_CONFIG_GLOBAL` / `GIT_CONFIG_NOSYSTEM` (shut out the user's settings
  and do nothing about the folder's). Submodules: reading every submodule's configuration (a process
  per submodule, nested ones again) or `--ignore-submodules=all` (submodules vanish from the marks).
- **The `.gitignore` glob.** A two-pointer matcher with one remembered star (fast, but its agreement
  with the recursive definition rests on a greedy-star argument), memoised recursion (a table in a
  state monad, with termination and the table's invariant to prove), and the chosen set of reachable
  pattern positions, one character at a time (`globStart`, `globStep`, a `foldl`: structural
  recursion only, so agreement with the reference is an induction on the name). Its cost is
  `(p + 1)·(s + 1)` cells for pattern length `p` and name length `s`, linear in each for the other
  fixed, not `O(p + s)`. Two refusals in front keep ordinary patterns fast: a pattern without `*` is
  compared place by place (`globFixed`), and a pattern whose last character is a literal refuses a
  name that does not end in it (`globLastOk`). The backtracking definition stays as `globNameRef`
  with explicit fuel, for the tests and the equivalence proof.
- **A process that ends the build when the editor's pipe closes** (a supervisor between the editor
  and `lake`, or a kqueue watcher on the editor's pid). Each needs a new executable, stands between
  the editor and `lake` so Cancel would act on it, and a pid can be reused. The orphaned-group rule
  needs no new program and keeps `lake` the editor's direct child.
- **Opening files: patching each call site**, or moving every open into a task. The shared readers
  were made bounded instead, so a new caller cannot reintroduce a blocking or unbounded read; the
  image tab keeps its task because its manifest lookup and hash are real work.

## Measurements

Where a figure below names no machine or no date, it was not recorded.

**The glob** (compiled `ideil-gui-test`, on the development Mac with other builds running; model and
date not recorded):

| input | backtracking `globNameRef` | the matcher built |
|---|---|---|
| `*a` × k + `*b` against `a` × 2k, k = 10 / 13 | 18.6 ms / 1.21 s | refused by the last letter, about 1 µs |
| the same, k = 20 | did not finish in 240 s | 1.5 µs; `a` × 19 + `b` (every position followed, no match) 5.0 µs; `a` × 40 + `b` (a match) 8.5 µs |
| 222 patterns of 183 real `.gitignore` files × 13,064 distinct names of those trees (2,900,208 pairs) | 1,563 ms, 27,305 matches | 1,574 ms, the same 27,305 matches; no pair differs |
| quick open's rules over IDEiL's own tree (2,842 files, 47 rules) | 17.5 ms | 19.3 ms |
| the same over PrimeNumberTheoremAnd (281 files, 54 rules) | 7.0 ms | 6.2 ms |

## What is tested and what is proved

Tested:

- the model, the store and the chokepoints: `LeanTests/WorkspaceTrust.lean`,
  `LeanTests/TrustRecords.lean` (line format, git's subject from the real path),
  `LeanTests/StayRestricted.lean`, `LeanTests/KeptEngines.lean` (kept engines and their trust),
  `LeanTests/ToolchainSources.lean`, `LeanTests/NoSettingsFolder.lean`;
- the files that the user made here: `LeanTests/OwnFiles.lean` (each way to make one, opened again; a
  file that was changed, replaced, copied or linked; a lakefile and imports beside it; Stop Trusting and
  Stay restricted), `tests/gui/app-flows.sh` flow `cad-own`;
- the two places of a file behind a link: `LeanTests/LinkedFolders.lean` (which places are asked about,
  what runs with each choice of trusted places in both engines and in the worker of the CAD view, a link
  that moves, Stop Trusting of either place), `LeanTests/TextPlaces.lean` (the place of a text: its
  records, the questions, the engines of each kind, kept engines, the CAD view),
  `tests/pty/test_linked_folders.py` (the terminal editor);
- the prompt and banner: `LeanTests/TrustPrompt.lean`, `LeanTests/TrustFixes.lean`,
  `tests/scenarios/112_trust_prompt.txt`, `tests/gui/trust_answer.txt`,
  `tests/gui/trust_site.txt`, `tests/gui/trust_restricted.txt`,
  `tests/gui/trust_trusted.txt`, `tests/pty/test_trust_restart.py`;
- the hostile project: `tests/gui/app-flows.sh` flows `trust` and `hostile` (`tests/gui/hostile-project.sh`,
  `tests/gui/hostile_*.txt`): restricted leaves no marker, no `.lake`, no git call and no lake,
  git or worker process, across a restart; then one run per gate with that gate alone open through
  the test build's `trustHole` hook, whose detector must fire (flows that wait for the marker or the
  logged call for the engine, the build and git; unit checks for the TeX and blueprint gates);
  `LeanTests/HostileFolder.lean` (readers that never leave the folder);
- the permit and the running lookup: `LeanTests/LookupPermit.lean`; `tests/engine/run.sh` lane
  `lookup` (also a step of `scripts/gate.sh`);
- the reach gate: `lake exe ideil-reach selftest`, `plants` and `check`, run by
  `scripts/gate.sh` (step `reach`) and `scripts/qa.sh`;
- git: `LeanTests/RepoHardening.lean` (a scratch repository whose configuration names programs for
  IDEiL's calls to run: none runs; the glob against the reference), `tests/gui/app-flows.sh` flow
  `trust-fsmonitor`;
- toolchains and start-up: `LeanTests/ProjectToolchain.lean`, `LeanTests/TermToolchain.lean`,
  `tests/engine/run.sh` lane `lakerule`, `tests/gui/app-flows.sh` flow `launch-elan` (stand-in tools that
  log their working directory: none runs in the folder), `scripts/toolchain-suites-check.py`;
- pages: `LeanTests/WebLinkSource.lean` (which links act from which page, the Scratchpad's fill),
  `LeanTests/WebJumpTrust.lean`;
- walks and opens: `LeanTests/TreeWalks.lean`, `LeanTests/UserFileOpen.lean` (a FIFO, a device, a
  link loop, a directory named like a picture, a sparse 1 GiB file);
- children: `LeanTests/SpawnHygiene.lean`, `tests/pty/test_child_fds.py`, `tests/gui/child_fds_check.sh`.

Proved (`proofs/IdeilProofs/UI/TrustPolicy.lean`): `allowed_restricted_iff` (restricted mode refuses
a command exactly when its effect runs folder code), `runsFolderCode_iff`, `permits_unchecked`,
`allowed_restricted_serveSite`, `coversOne_iff`, `decide_store`, `remembers_iff`, `mode_off_iff`,
`mode_product_ne_off` (with `offAllowed` false, as in the product, `TrustMode.of` is never `off`).
`proofs/IdeilProofs/Project/Git.lean`: `guardedArgs_fsmonitor`, `guardedArgs_filters`,
`guardedArgs_textconv`, `guardedArgs_bad_filter` (the arguments; reading the driver names is not
proved). `proofs/IdeilProofs/Project/Ignore.lean`: `globName_eq_ref`, `globStart_length`,
`globStep_length`. `proofs/IdeilProofs/Project/Tree.lean`: `walkEntry_descend`, `walkEntry_follow`,
`walkEntry_list`, `insideReal_iff`, `underGit_iff` (one entry's decision, the rule that a link into a
`.git` folder is neither followed nor listed included; not the whole walk).
`proofs/IdeilProofs/Project/Workspace.lean`: `parseToolchain_no_dot`, `toolchainDir_one_component`.

Not proved: that every start asks the decision (that is the reach gate's check, a check and not a
theorem); the trust mode's test override and the default being on (a unit test pins the default,
the reach gate lists the override's uses).

## Known limits

- The type and the gate together establish that a start of folder code passes a permit or a listed
  declaration; they do not establish that a gate uses its permit for the right folder and effect,
  nor anything the gate's lists of primitives do not name (see "What the gate does not establish").
- The same user's processes are not a boundary: the settings folder, and with it the trust file, is
  wherever the environment of the launch puts it.
- Restricted mode is not a sandbox for what the user starts: the terminal panel runs the user's
  shell, and a `cd` into the folder followed by `lake build` runs the folder's code, as in any
  terminal.
- A compiled plugin of a project is not exercised end to end by the hostile flow; its loading is
  behind the engine permit by type.
- A `.git` found by walking up is trusted as the repository git would read; git itself is found on
  `PATH`.
- A build process that ignores or catches SIGHUP, or leaves the group with `setsid`, outlives the
  editor; the placeholder is a stopped `sleep` visible in `ps`.
- A file that the user made here is read once for its digest and once for the engine (the tab's text is
  what runs, from the place where it was read). A program of the same user that puts another text there
  and the old one back between the two is not seen.
- The walk's link check and Replace in Files' check before a write are made by path at a moment;
  a link swapped between that check and the `open(2)` is not caught (the permanent delete, which
  works relative to descriptors, has no such window).
