/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Core.SaveCheck
import Ideil.UI.AppMsg
import Ideil.UI.Find
import Ideil.UI.UiText

/-!
# Shell commands

What the reducer asks the IO shell to do:

* `Cmd`: save, open a file, build, restart the engine, clipboard, title, and other commands;
* `AppJob`: the asynchronous jobs behind `Cmd.io`, whose answers come back as `Event.app`;
* `BlueprintOp`: the blueprint operations for the engine bridge.

The two front ends run them through the same `Ideil.UI.runCmds` (`App/Commands.lean`,
`App/Jobs.lean`).

This is the bottom of the `State` modules: it uses none of the others.

## Implementation notes

The docstring of a job names its answer, the `AppMsg` that the shell sends back. "Synchronous" means
that the shell does the work before it runs the next command. Examples are small files that must be
written before a quit, and native dialogs. Each other job runs in a task, and `drainJobs` gives its
answer to the reducer on a later tick.
-/

namespace Ideil.UI

open Ideil.Core

/-- An asynchronous shell job, the payload of `Cmd.io`. `Ideil.UI.runJob` runs it, and most jobs
answer with an `Event.app`. -/
inductive AppJob where
  /-- Lists the directory `path` for the file tree (answer: `AppMsg.dirLoaded`). -/
  | listDir (path : System.FilePath)
  /-- Walks the workspace under `root` for quick open, with its ignore rules (answer:
  `AppMsg.treeScanned`). -/
  | scanWorkspace (root : System.FilePath)
  /-- Sets the editor font size of the GUI to `px` points (zoom). The answer, `AppMsg.fontChanged`
  with the new grid size, comes only from a front end that can change the size. -/
  | setFontSize (px : Nat)
  /-- Reads the recovery copy of `path` (answer: `AppMsg.recoveryLoaded`). -/
  | readRecovery (path : System.FilePath)
  /-- Writes the theme file, `theme.conf` in the settings directory, with the recipe that the theme
  designer saves for `spec` (`ThemeFile.saveRecipeFor`, answer: `AppMsg.themeSaved`). -/
  | saveTheme (spec : ThemeSpec)
  /-- Writes the UI config, `~/.config/ideil-cad/config` (synchronous, answer:
  `AppMsg.configSaved`). -/
  | saveConfig (cfg : UIConfig)
  /-- Starts the shell `id` of the terminal panel in `cwd` on a `cols × rows` pty, and closes the
  shell that runs. The answer is `AppMsg.ptySpawned`, then `ptyOutput` / `ptyExited` from
  `App.drainTerminal`. -/
  | spawnShell (id : Nat) (cwd : System.FilePath) (cols rows : Nat)
  /-- Writes `bytes` to the pty of shell `id`. There is no answer, and the job is ignored when `id`
  is not the running shell. -/
  | ptyInput (id : Nat) (bytes : Bytes)
  /-- Resizes the pty of shell `id` to `cols × rows` cells (no answer). -/
  | ptyResize (id : Nat) (cols rows : Nat)
  /-- Ends shell `id` (answer: `AppMsg.ptyExited` with its exit code). -/
  | ptyKill (id : Nat)
  /-- Searches the files under `root` for `q`. The answers are `AppMsg.searchBatch id` when it runs,
  then `AppMsg.searchDone id`. A search with a newer `id` stops this one. -/
  | searchFiles (id : Nat) (root : System.FilePath) (q : SearchQuery)
  /-- Stops the running search in files (no answer). Its older answers are also dropped. -/
  | searchCancel
  /-- Searches `lines` for `q` for the find bar, in a task. The answers are `AppMsg.findBatch id`,
  one batch every `Find.batchLines` lines, and the last with `done`. A newer search or `findCancel`
  stops it. -/
  | findSearch (id : Nat) (lines : Array String) (q : SearchQuery)
  /-- Stops the running search of the find bar (no answer). -/
  | findCancel
  /-- Lets go of the replaced outline of a tab (`old`, the symbols of a large file) on a job thread
  a short time later. Thus its many objects are freed there, and not in the frame that replaced it
  (no answer). -/
  | releaseSymbols (old : Array (Array UISymbol))
  /-- Counts the `.lean` files under `root` (not `exclude`) that mention `name` (answer:
  `AppMsg.mentions msg name n`, where `msg` is the message that the count completes). -/
  | countMentions (root : System.FilePath) (name : String) (exclude : System.FilePath)
      (msg : String)
  /-- Replaces the hits `edits` (in files not open in a tab) by `r` on disk. It does this only in
  files whose real path is in the workspace `root` (answer: `AppMsg.replacedOnDisk id`). -/
  | replaceInFiles (id : Nat) (root : System.FilePath) (edits : Array SearchHit) (r : String)
      (q : SearchQuery := {})
  /-- `git status` in `root` (answer: `AppMsg.gitStatus id`). -/
  | gitStatus (id : Nat) (root : System.FilePath)
  /-- `git diff -U0 HEAD -- path` (answer: `AppMsg.gitDiff id path`). -/
  | gitDiff (id : Nat) (root path : System.FilePath)
  /-- `git show HEAD:path`, the base of a diff against the last commit (answer:
  `AppMsg.gitShown path`). -/
  | gitShow (root path : System.FilePath)
  /-- `git <args>` in `root` for `what` (answer: `AppMsg.gitDone what`). -/
  | gitRun (root : System.FilePath) (args : Array String) (what : String)
  /-- Reads `path` as text for a diff (answer: `AppMsg.fileRead path`). -/
  | readFile (path : System.FilePath)
  /-- The Save of the theme designer: the theme file in use, as `saveTheme`, with the recipe of the
  designer (`recipe?`) as its `#@` lines. Nothing is written with `IDEIL_THEME=off` (answer:
  `AppMsg.themeSaved`). -/
  | saveThemeHome (spec : ThemeSpec) (recipe? : Option ThemeRecipe := none)
  /-- A native Open Folder / Open File dialog that starts in `startDir` (synchronous in the GUI,
  answer: `AppMsg.pathPicked`). -/
  | pickPath (kind : PickKind) (startDir : System.FilePath)
  /-- Checks a path typed in the path prompt:

  * A folder must exist. The answer is `AppMsg.openPaths` when it is a directory, else
    `AppMsg.pathMissing`.
  * A file opened with no folder open first brings its project (or its folder, `Tree.rootOfDir`).
    The answer is `AppMsg.openPaths`. -/
  | checkPath (kind : PickKind) (path : System.FilePath)
  /-- Writes the recent-projects file (`State.recentProjects`, `root` first, answer:
  `AppMsg.projectRecorded`). -/
  | recordProject (root : System.FilePath)
  /-- Writes the recent-files list as given (an entry was forgotten, no answer). -/
  | saveRecent (files : Array System.FilePath)
  /-- Writes the recent-projects list as given (an entry was forgotten, no answer). -/
  | saveProjects (dirs : Array System.FilePath)
  /-- Writes the recently used command keys to `~/.config/ideil-cad/commands` (synchronous, answer:
  `AppMsg.commandMruSaved`). -/
  | saveCommandMru (keys : Array String)
  /-- Reads the session of `root` and drops its missing files (synchronous). The answer is
  `AppMsg.sessionLoaded`, after `AppMsg.sessionIgnored` when the file was not used. -/
  | loadSession (root : System.FilePath)
  /-- Reads the recovery copies of `root` and their files as they are on disk now (answer:
  `AppMsg.backupsLoaded`). -/
  | loadBackups (root : System.FilePath)
  /-- Writes the session file of `sess.root` (synchronous, so that the save before a quit lands,
  answer: `AppMsg.sessionSaved`). -/
  | saveSession (sess : Session)
  /-- Writes the scratchpad history (`~/.config/ideil-cad/scratch`, synchronous, answer:
  `AppMsg.scratchHistorySaved`). -/
  | saveScratchHistory (lines : Array String)
  /-- Reads the scratchpad history (synchronous, answer: `AppMsg.scratchHistoryLoaded`). -/
  | loadScratchHistory
  /-- Creates an empty file for the New File of the Explorer. It fails when the file exists (answer:
  `AppMsg.pathCreated`). -/
  | createFile (path : System.FilePath)
  /-- Create a directory for the Explorer's New Folder (answer: `AppMsg.pathCreated`). -/
  | createDir (path : System.FilePath)
  /-- Renames or moves `src` to `dst`. It fails when `dst` exists (answer: `AppMsg.pathRenamed`). -/
  | renamePath (src dst : System.FilePath)
  /-- Moves a file or a directory tree to the Trash (`toTrash`), or deletes it permanently. For the
  Trash, a failure is answered with `AppMsg.pathTrashFailed`, and nothing is deleted. A permanent
  delete never follows a symbolic link out of the tree (`Ideil.Rt.IO.removeAll`, answer:
  `AppMsg.pathDeleted`). -/
  | deletePath (path : System.FilePath) (toTrash : Bool)
  /-- Finds declaration `name` in the `.lean` files under `root` (`Project.Search.findDecl`, answer:
  `AppMsg.declFound`). -/
  | findDecl (root : System.FilePath) (name : String)
  /-- Scans the `.lean` files under `root` for `sorry` (`Project.Search.sorryHits`, answer:
  `AppMsg.sorriesScanned root`). -/
  | scanSorries (root : System.FilePath)
  /-- The TeX macros of the project at `root` (`Project.TexMacros.load`, answer:
  `AppMsg.texMacrosRead`). Nothing is read when the folder is in restricted mode, or when the stamp
  of the files is still `stamp`. -/
  | readTexMacros (root : System.FilePath) (stamp : UInt64)
  /-- Web tab `id`: `back`, `forward`, `reload`, `front` (raise its window), `focus`. There is no
  answer, and nothing occurs in the terminal. -/
  | webTabGo (id : Nat) (verb : String)
  /-- Serves the built site `dir` in process (`Project.Serve`, answer: `AppMsg.siteServed`). There
  is one server, used again for the same directory. -/
  | serveSite (dir : System.FilePath)
  /-- The blueprint node of declaration `name` in the site `dir` (`data-lean-decls` anchors, else
  the manifest, answer: `AppMsg.revealFound`). -/
  | findNode (dir : System.FilePath) (name : String)
  /-- Terminal front end: show `url` in the standalone viewer (`ideil-gui --viewer`) when a
  window server is there, else answer `webEvent "unsupported"` (the browser), or `"viewerOff"`
  with `IDEIL_VIEWER=off`. Its jump events come back through `viewerNext`. -/
  | viewerOpen (url : String)
  /-- Terminal front end: the next event line of the viewer. The answer is `AppMsg.webEvent`, or
  `"viewerEnded"` when the viewer exits. -/
  | viewerNext
  /-- The file of a `lean:source/<rel>:<line>:<col>` link. It is `<rel>` under `root`, under a
  top-level directory of `root` (a package such as `Noperthedron/`), or under `.lake/packages/*`.
  The answer is `AppMsg.declFound rel (file, line - 1)`. -/
  | findSource (root : System.FilePath) (rel : String) (line : Nat)
  /-- Stops the in-process site server (no answer). -/
  | stopSite
  /-- The "Ready to Prove" page of the site `dir` (`BlueprintAnchors.readyPage`, answer:
  `AppMsg.readyPageFound`). -/
  | findReadyPage (dir : System.FilePath)
  /-- If the blueprint site of the workspace at `root` is up to date with its sources
  (`Project.BlueprintCache.check`, answer: `AppMsg.blueprintChecked why`). -/
  | blueprintCheck (root : System.FilePath) (why : CheckWhy)
  /-- Runs script `js` in the page of web tab `id`. `tag` names it in the stub log. There is no
  answer, and nothing occurs in the terminal. -/
  | webTabEval (id : Nat) (tag : String) (js : String)
  /-- Reads the theme file again (`ThemeFile.path`, answer: `AppMsg.themeRead`). Thus View ▸ Custom
  Theme applies an edit made outside IDEiL. -/
  | readThemeFile
  /-- Help: Documentation. This serves the IDEiL manual in process (`Project.Docs.locate`,
  `Project.Serve` key `docs`, next to any blueprint server). It is synchronous, and the answer is
  `AppMsg.docsServed`. -/
  | serveDocs
  /-- The Lean declarations of page `rel` of the site `dir`, for web tab `id`, whose page is `page`
  (`BlueprintAnchors.pageDecls`, answer: `AppMsg.webDecls`). -/
  | pageDecls (id : Nat) (dir : System.FilePath) (rel page : String)
  /-- The file of an `ideil:source/<rel>:<line>:<col>` link of the manual, in the source of IDEiL
  itself (`Project.OwnSource.locate`, `resolve`, answer: `AppMsg.ownSourceFound`). -/
  | findOwnSource (rel : String) (line : Nat)
  -- workspace trust (`Ideil/UI/RunTrust.lean`)
  /-- The trust subjects of `path`, with their levels (`Project.Trust.subjectsOf`, answer:
  `AppMsg.trustChecked`). `path` is one of these:

  * a workspace root (`file = false`): the subjects are the root of its Lake workspace and the top
    of its repository;
  * a Lean file (`file = true`): the subject is the root of its Lake workspace, else the file.
    `readAt?` is the place at which the text of its tab was read (`Document.readAt`), which is a
    subject too when it is another one. -/
  | checkTrust (path : System.FilePath) (file : Bool)
    (readAt? : Option Ideil.Core.TextOrigin := none)
  /-- Records `paths` as trusted, the answer to **Trust** of the prompt (`Project.Trust.grantNamed`,
  synchronous, answer: `AppMsg.trustGranted`). -/
  | grantTrust (paths : Array String)
  /-- Removes the trust `records` (`Project.Trust.revokeNamed` for each), the answer to
  **Stop Trusting** in `Workspace: Manage Trust…` (synchronous, answer: `AppMsg.trustRevoked`). -/
  | revokeTrust (records : Array String)
  /-- Remembers **Stay restricted** for `paths` (`Project.Trust.rememberNamed` for each), so
  that the prompt does not show for them again (synchronous, answer: `AppMsg.restrictedRemembered`).
  -/
  | rememberRestricted (paths : Array String)
  /-- Forgets the remembered **Stay restricted** of `paths` (`Project.Trust.forgetNamed` for
  each), from `Workspace: Manage Trust…` (synchronous, answer: `AppMsg.restrictedForgotten`). -/
  | forgetRestricted (paths : Array String)
  -- the auto-blueprint (`Ideil/UI/RunAutoBlueprint.lean`)
  /-- Reads the declarations of the Lake project at `root` from its build
  (`Project.AutoBlueprint.run`). A worker starts for it, which imports the modules of the project
  and so runs its code. It is refused in restricted mode (answer: `AppMsg.autoBlueprintDone`). -/
  | autoBlueprint (root : System.FilePath)
  -- Blueprint: Create from Code (`Ideil/UI/RunScaffold.lean`)
  /-- Writes a Verso blueprint for the Lake project at `root` into the new folder `folder?`
  (`blueprint` when `none`). The data comes from its generated site (`Project.Scaffold.create`). It
  never writes into a folder that exists, and it is refused in restricted mode. The answer is
  `AppMsg.scaffoldDone`, or `AppMsg.scaffoldAsk` when the folder exists. -/
  | scaffold (root : System.FilePath) (folder? : Option String)
  /-- Runs the migration of the blueprint generator for the single-challenge Comparator layout in
  the Lake project at `root` (`Project.CodeSite.migrateComparator`). It does one of these:

  * its dry run, which changes nothing;
  * with `apply`, the moves themselves (only from the dialog that showed the dry run).

  It is refused in restricted mode (answer: `AppMsg.comparatorMigrated`). -/
  | comparatorMigrate (root : System.FilePath) (apply : Bool)
  -- the generated blueprint site (`Ideil/UI/RunCodeSite.lean`)
  /-- Generates the blueprint site of the Lake project at `root` from its build
  (`Project.CodeSite.generate`). This is the extraction of the auto-blueprint, which runs the code
  of the project, then the verso-blueprint generator. `force` means that each module is read again.
  It is refused in restricted mode (answer: `AppMsg.codeSiteDone`). -/
  | codeSite (root : System.FilePath) (force : Bool)
  /-- Stops the running generation of the site of the project at `root` (Build: Cancel,
  `Project.CodeSite.cancel`). The generator and its kernel replay end. The answer is the
  `AppMsg.codeSiteDone` of the generation, which says that it was canceled. -/
  | codeSiteCancel (root : System.FilePath)
  /-- If the project at `root` has a Verso blueprint, and if its generated site exists and is up to
  date (answer: `AppMsg.codeSiteChecked`). `Project.CodeSite.check` reads only the hash files of the
  build. -/
  | codeSiteCheck (root : System.FilePath)
  /-- Serves the generated site `dir` of the project at `root` in process (`Project.Serve`, answer:
  `AppMsg.siteServed`). The subject of workspace trust is `root`, not the cache folder. -/
  | serveCodeSite (root dir : System.FilePath)
  -- the theme designer's preview (`Ideil/UI/ThemePreview/Kick.lean`): pure work on plain data
  /-- The owner column of scene `scene` built for front end `fe` at `size` under `spec`
  (`ThemePreview.runOwner`, answer: `AppMsg.themeOwner`). -/
  | themeOwner (scene : Scene.Id) (size : Scene.Size) (fe : ThemeSlot.FrontEnd) (spec : ThemeSpec)
      (caps : Ideil.Term.Ansi.Caps) (metrics : UiMetrics) (ownerKey : UInt64)
  /-- The measured pairs of scenes `ids` built for front end `fe` at `size` under `spec`
  (`ThemePreview.runProbe`, answer: `AppMsg.themePairs`). -/
  | themeProbe (ids : Array Scene.Id) (size : Scene.Size) (fe : ThemeSlot.FrontEnd)
      (spec : ThemeSpec) (caps : Ideil.Term.Ansi.Caps) (metrics : UiMetrics)
      (keys : UInt64 × UInt64)
  /-- The value probe of scene `scene` built for front end `fe` at `size` under `spec`, decoded
  (`ThemePreview.runMap`, answer: `AppMsg.themeMap`, made for `key`). -/
  | themeMap (scene : Scene.Id) (size : Scene.Size) (fe : ThemeSlot.FrontEnd) (spec : ThemeSpec)
      (metrics : UiMetrics) (key : UInt64)
  /-- The reach of the selection of the designer in scene `scene` built for front end `fe` at
  `size`. This is what is different between `spec` and `nudged` (`spec` with only the selection
  nudged), made for `key` (`ThemePreview.runReach`, answer: `AppMsg.themeReach`). -/
  | themeReach (scene : Scene.Id) (size : Scene.Size) (fe : ThemeSlot.FrontEnd)
      (spec nudged : ThemeSpec) (metrics : UiMetrics) (key : UInt64)
  /-- The recipe of the theme designer for `spec` (digest `key`), off the main thread (answer:
  `AppMsg.themeRecipe`). It is the recipe of the theme file when `fromFile` is true and the slot
  lines of the file are those of `spec`. Else it is `ThemeSpec.designRecipe` (a fit, about 150 ms).
  -/
  | themeRecipe (spec : ThemeSpec) (fromFile : Bool) (key : UInt64)
      (contrast? : Option ThemeRules.Contrast)
  /-- The work of the edit `edit` of the designer on `recipe`, off the main thread
  (`ThemeEditor.work`, answer: `AppMsg.themeWork`, made for `key`). The edit is a mode switch, the
  other mode generated, or a contrast level. It can also follow the macOS appearance, with the
  system light when `light?` says so. The work generates the other mode and derives the full theme
  that is shown.
  -/
  | themeWork (recipe : ThemeRecipe) (edit : ThemeRecipe.Edit) (light? : Option Bool)
      (key : UInt64)
  /-- The pairs of scenes `ids` built for the terminal at `size` under `spec`, as a terminal of
  color depth `caps` draws them. The colors of the terminal itself come from `term?`
  (`ThemeCheck.runDepth`, answer: `AppMsg.themeDepth`). -/
  | themeDepth (ids : Array Scene.Id) (size : Scene.Size) (spec : ThemeSpec)
      (caps : Ideil.Term.Ansi.Caps) (metrics : UiMetrics) (term? : Option (Array UInt32))
      (key : UInt64)
  -- a VS Code colour theme imported or exported
  /-- Imports the VS Code color theme file `path` and the files that it includes. They are read and
  mapped off the main thread (`Project.ThemeImport.load`, answer: `AppMsg.themeImported`). -/
  | importTheme (path : System.FilePath)
  /-- Writes `spec` as a VS Code color theme file to `path` (`Project.ThemeImport.save`). A color
  theme that is already there is replaced only with `replace`. The answer is `AppMsg.themeExported`,
  or `AppMsg.themeExportAsk` when a theme is there and `replace` is off. -/
  | exportTheme (spec : ThemeSpec) (path : System.FilePath) (replace : Bool := false)
  -- the Library (`Ideil/UI/RunLibrary.lean`)
  /-- Reads the catalog of the Library, its folder and the downloads in it (`Project.Library.scan`,
  answer: `AppMsg.libraryScanned`). -/
  | libraryScan
  /-- **Get** (`update = false`) or **Update** catalog item `item` at `ref` into the folder of the
  Library. This uses only git, in the folder of IDEiL itself (`Project.Library.fetch`). The answers
  are `AppMsg.libraryProgress` when it runs, then `AppMsg.libraryDone`. -/
  | libraryFetch (item : LibraryItem) (ref : String) (update : Bool)
  /-- Cancels the running download of item `id`. It has no answer of its own, because the download
  answers. -/
  | libraryCancel (id : String)
  /-- **Remove**: moves the folder `path` of item `id` to the Trash and drops its trust record
  (`Project.Library.remove`, answer: `AppMsg.libraryDone`). -/
  | libraryRemove (id : String) (path : System.FilePath)
  -- Verify This Build (`Ideil/UI/RunVerify.lean`)
  /-- Checks the app that this program belongs to against its build manifests
  (`Project.BuildVerify.check`). The answers are `AppMsg.verifyProgress` when it runs, then
  `AppMsg.verifyDone`. -/
  | verifyBuild (run : Nat)
  /-- Cancels check `run`. It has no answer of its own, because the check answers that it was
  canceled. -/
  | verifyCancel (run : Nat)
  /-- The syntactic outline (`Outline.symbols .lean`) of `lines`, text version `gen` of the tab of
  `path`, computed in a task as job `job` (`State.nextJob`). Thus the scan of a large file does not
  stop a frame (answer: `AppMsg.leanOutline`). -/
  | leanOutline (path : System.FilePath) (gen job : Nat) (lines : Array String)
  /-- The lexer states and math spans of the tab of `path`, brought to the end of its text from
  `seed` (`LexAhead.run`), in a task. This covers the lines that a frame showed from a guess
  (answer: `AppMsg.lexAhead`). -/
  | lexAhead (path : System.FilePath) (seed : LexAhead.Seed)
  /-- The engine outline `eng` of a large file merged with its syntactic outline
  (`Outline.engineMerge`), for text version `gen` of the tab of `path`. It runs in a task as job
  `job` (`State.nextJob`, answer: `AppMsg.outlineMerge`). The syntactic outline is the scan of
  `lines`, unless `syn?` is the shown outline for this text. `current` means that the answer is for
  this text. -/
  | outlineMerge (path : System.FilePath) (gen job : Nat) (eng : Array UISymbol)
      (syn? : Option (Array UISymbol)) (current : Bool) (lines : Array String)
  /-- Line `line` of `path`, read from the disk, to change UTF-16 column `col` of a workspace symbol
  into a codepoint column. The answer is `AppMsg.symbolTarget`, with `readOnly` passed on. -/
  | symbolAt (path : System.FilePath) (line col : Nat) (readOnly : Bool)
deriving Repr, BEq, Inhabited

/-- What `Cmd.blueprint` asks the engine bridge to do (`Hooks.onBlueprint`). -/
inductive BlueprintOp
  /-- `vbp build` into the build slot, when the fingerprint says the site is stale. -/
  | build
  /-- `vbp build --serve`: build, then serve the site. -/
  | serve
  /-- Stops the blueprint server. -/
  | stop
  /-- Cancels the running blueprint build. -/
  | cancelBuild
  /-- `build` whatever the fingerprint says (Blueprint: Rebuild (force)). -/
  | buildForce
  /-- A `build` that IDEiL itself started (a rebuild on save). It is clamped at utility. `build` and
  `buildForce`, which the user starts, run at the normal priority (`Ideil.Project.buildQos`). -/
  | buildAuto
  /-- A `.lean` file of the served blueprint became the active document. A resident build session
  can elaborate it now, so that its first rebuild is fast (nothing occurs without a session). -/
  | prepare (path : String)
deriving Repr, BEq, Inhabited

/-- What the reducer asks the IO shell to do. `Ideil.UI.runCmds` runs the commands of a reducer step
in order. -/
inductive Cmd where
  /-- Saves the active document. If the file changed on disk after it was read, the
  `[Overwrite] [Revert] [Cancel]` dialog opens instead, unless the overwrite is armed. -/
  | save
  /-- Saves the active untitled tab as `path`, and expects `recorded` there (`Recorded.absent`, or
  the file that a Replace answer accepted). When the file is written, the tab takes the name. If a
  different file is found there, the replace question opens (`State.replaceDialog`), and the tab
  stays untitled. -/
  | saveAs (path : System.FilePath) (recorded : Ideil.Core.Recorded)
  /-- Saves each dirty, writable document of the two editor groups. An untitled tab, or a tab whose
  file changed on disk, is skipped and named in the message. -/
  | saveAll
  /-- The Save All of a quit question, after `saveAll`: when no tab with unsaved changes is left
  (and no input of the Scratchpad that a quit would lose), the editor ends as with `quit`, and keeps
  the copy of the Scratchpad's input as a hot exit does; else it stays open, and the message names
  what was not saved, with the reasons. -/
  | quitIfSaved
  /-- Ends the editor (with the viewer window of the terminal and the site servers). -/
  | quit
  /-- Paints the full terminal again (Ctrl-L, resize). -/
  | redraw
  /-- The buffer text changed, and the engine must check it again. -/
  | docChanged
  /-- Ctrl-R: restart the engine (`Hooks.onRestart`). -/
  | restartEngine
  /-- F7: run `lake build` in the workspace root (`Hooks.onBuild`). -/
  | build
  /-- Puts text on the platform clipboard (TUI: OSC 52). -/
  | setClipboard (text : String)
  /-- Asks the shell for the platform clipboard. It comes back as a `.paste` key. -/
  | requestPaste
  /-- Window / terminal title (TUI: OSC 2). -/
  | setTitle (title : String)
  /-- An asynchronous shell job. -/
  | io (job : AppJob)
  /-- Opens `path` in a tab (or focuses its tab), optionally read-only, optionally at `goto`. -/
  | openFile (path : System.FilePath) (readOnly : Bool := false) (goto : Option Pos := none)
  /-- The active tab changed (switch, close, open): the engine follows. -/
  | docSwitched
  /-- Compares the open documents with the files on disk (`all`: each tab, else the active tab). An
  unmodified tab whose file changed is loaded again. A modified tab gets the notice one time. With
  `force`, the active tab is loaded again also when it is modified (Revert File). -/
  | checkDisk (all : Bool := false) (force : Bool := false)
  /-- Opens `url` (http(s), mailto) in the browser or mail app of the system. -/
  | openUrl (url : String)
  /-- A blueprint operation for the engine bridge (`Hooks.onBlueprint`): `vbp build`,
  `vbp build --serve`, stop the server, or cancel the running build. -/
  | blueprint (op : BlueprintOp)
deriving Repr, BEq, Inhabited

end Ideil.UI
