/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.Commands
import Ideil.UI.SearchHit
import Ideil.UI.Git
import Ideil.UI.PickKind
import Ideil.UI.SessionText
import Ideil.UI.BackupText
import Ideil.UI.BlueprintFresh
import Ideil.UI.ThemeSpec
import Ideil.UI.ThemeRecipe
import Ideil.UI.ThemeImportReport
import Ideil.UI.TrustState
import Ideil.UI.Paint.Types
import Ideil.UI.ThemeCheck
import Ideil.UI.LibraryState
import Ideil.UI.Nav
import Ideil.UI.LexAhead
import Ideil.UI.CadPane
import Ideil.UI.Image
import Ideil.UI.VerifyBuild

/-!
# Async shell answers

`AppMsg` is what the IO shell sends back into the reducer as `Event.app` when an asynchronous job
(`Cmd.io`) or a platform request has an answer. It is in its own module, below both
`Ideil.UI.Event` and `Ideil.UI.State`. `Event` (in `Ideil.UI.Event`) carries it in `app`, and
`Cmd` (in `Ideil.UI.State`) names the jobs that it answers. Thus neither import makes a cycle.

## References

* `docs/design/frame-pacing.md`: the event vocabulary.
-/

namespace Ideil.UI

/-- Raw bytes for the messages and jobs of the terminal panel (`ByteArray` has no `Repr`). -/
structure Bytes where
  /-- The bytes. -/
  data : ByteArray
deriving Inhabited

instance : BEq Bytes := ⟨fun a b => a.data == b.data⟩
instance : Repr Bytes := ⟨fun b _ => s!"<{b.data.size} bytes>"⟩

/-- An answer for the reducer from the shell. It is the result of a job or a platform event (a
menu command, documents sent to the app, an event of a web view). The reducer handles each answer
in the `.app` case of `Ideil.UI.update`. Most answers name the `AppJob` that they answer. -/
inductive AppMsg where
  /-- A directory listing for the file tree: `(name, isDir)` entries. -/
  | dirLoaded (path : System.FilePath) (entries : Array (String × Bool))
  /-- The workspace scan for quick open: relative paths. -/
  | treeScanned (paths : Array String)
  /-- The contents of the platform clipboard (the answer to `Cmd.requestPaste`). -/
  | clipboard (text : String)
  /-- The GUI font changed size, and the grid is now `cols × rows`. -/
  | fontChanged (cols rows : Nat)
  /-- The crash-recovery copy of `path` (its disk bytes), or `none` when there is no copy. -/
  | recoveryLoaded (path : System.FilePath) (text : Option String)
  /-- A command from the macOS menu bar (`IdeilGui.Menu`). The reducer first closes an open
  mode or overlay, then runs the command as a key does. -/
  | command (c : Command)
  /-- Opens the form of the operation `id` of the table of CAD operations
  (`State.openOperation`). -/
  | openOperation (id : String)
  /-- The theme file was written (`Cmd.io (.saveTheme spec)`). -/
  | themeSaved (ok : Bool) (path : String := "theme.conf")
  /-- The UI config file was written (`Cmd.io (.saveConfig cfg)`). -/
  | configSaved (ok : Bool) (path : String := "~/.config/ideil-cad/config")
  /-- The shell `id` of the terminal panel started (`ok`), or failed with `err`. -/
  | ptySpawned (id : Nat) (ok : Bool) (err : String)
  /-- The output of shell `id` (the read of one tick, at most 4 MB). -/
  | ptyOutput (id : Nat) (bytes : Bytes)
  /-- Shell `id` ended (its pty got to the end of the stream) with exit status `code`. -/
  | ptyExited (id : Nat) (code : UInt32)
  /-- A command (not the shell itself) holds the terminal of shell `id` (`busy`), or does not hold
  it now. -/
  | ptyBusy (id : Nat) (busy : Bool)
  /-- Search job `id` runs. `hits` are the hits of the files up to `upTo` (in the order of the
  walk). The job searched `done` of `total` files until now. -/
  | searchBatch (id : Nat) (hits : Array SearchHit) (upTo : System.FilePath) (done total : Nat)
  /-- The remaining preview rows, full count and coverage of search job `id`. -/
  | searchDone (id : Nat) (hits : Array SearchHit) (summary : SearchSummary)
  /-- The search job `id` of the find bar (`AppJob.findSearch`). `hits` are the matches in the lines
  that it searched since its previous batch, up to line `upTo`. `done` is true at its end, and
  `capped` is true when `Find.cap` stopped it. `cut` is the number of lines that the step budget
  of the regular expression cut short. -/
  | findBatch (id : Nat) (hits : Array (Ideil.Core.Pos × Ideil.Core.Pos)) (upTo : Nat)
      (done capped : Bool) (cut : Nat)
  /-- `files` other `.lean` files mention `name` (for the message `msg`). -/
  | mentions (msg : String) (name : String) (files : Nat)
  /-- Replace job `id` changed `hits` matches in `files` files on disk. `skipped` holds each file
  in which it did not replace all the matches, with the reason
  (`Project.Search.replaceOnDiskReport`). -/
  | replacedOnDisk (id : Nat) (files hits : Nat) (skipped : Array NotReplaced)
  /-- The answer of status job `id` (`Ideil/UI/Git.lean`). -/
  | gitStatus (id : Nat) (ans : GitAnswer)
  /-- Diff job `id`: the `-U0` hunks of `path` against HEAD (empty when there are none or when the
  job failed). -/
  | gitDiff (id : Nat) (path : System.FilePath) (hunks : Array Hunk)
  /-- The text of `path` at HEAD, or `none` when the file is not in git or has no HEAD version. -/
  | gitShown (path : System.FilePath) (text? : Option String)
  /-- `git <args>` for `what` (`commit`, `stash`) exited with `code`, and gave `output`. -/
  | gitDone (what : String) (code : Nat) (output : String)
  /-- The text of `path` (`AppJob.readFile`), or `none` when IDEiL cannot read it. -/
  | fileRead (path : System.FilePath) (text? : Option String)
  /-- The image probe `id` of `path` ended (`App.Files.probeImage`). It gives the information of the
  header, or `none` and the sentence that tells why no image tab opens. -/
  | imageProbed (id : Nat) (path : System.FilePath) (info? : Option ImageInfo) (why : String)
  /-- The image files whose size or modification time changed after the probes of their tabs read
  them (`App.Files.pollImages`). Each file has the number of the probe that reads it again. -/
  | imagesChanged (changes : Array (System.FilePath × Nat))
  /-- The answer of `AppJob.pickPath` (a native dialog, or `.unsupported`). -/
  | pathPicked (kind : PickKind) (r : PickResult)
  /-- `AppJob.recordProject` wrote the recent-projects file (`ok`). -/
  | projectRecorded (ok : Bool)
  /-- `AppJob.saveCommandMru` finished (`false`: the file is not written). -/
  | commandMruSaved (ok : Bool)
  /-- `AppJob.loadSession root`: the session saved for `root`. It is `none` when there is no session
  or sessions are off. Tabs whose file is gone are removed (`missing` is their number). -/
  | sessionLoaded (root : System.FilePath) (sess? : Option Session) (missing : Nat)
  /-- `AppJob.loadBackups root`: the recovery copies of `root` with their files as they are on disk
  now. It also gives the refused copies (`name: reason`), which are moved aside. -/
  | backupsLoaded (root : System.FilePath) (items : Array RestoreItem) (bad : Array String)
  /-- `AppJob.saveSession` finished (`false`: the file is not written). `path` is the file. -/
  | sessionSaved (ok : Bool) (path : String)
  /-- Documents sent to the GUI while it runs (`open -a IDEiL x`, a Dock or Finder drop). Each has
  `true` for a folder. A folder becomes the workspace, and a file opens. -/
  | openPaths (paths : Array (System.FilePath × Bool))
  /-- The folder typed in the path prompt does not exist (`AppJob.checkPath`). -/
  | pathMissing (path : System.FilePath)
  /-- IDEiL ignored the session file of the new root (`reason`) and moved it aside. -/
  | sessionIgnored (reason : String)
  /-- An event of web tab `id` or of the shell. The events of a web tab come from
  `Backend.webViewPoll` as `kind\tid\targ` lines. Their kinds are these:

  * `nav`, `commit` (the first content of a load), `done`, `title`;
  * `fail` with a URL;
  * `jump` (the `Lean` button, or a `lean:` or `ideil:` link);
  * `focus`, `dock`, `closed`.

  The events of the shell have `id` 0: `viewerOpened`, `viewerOff`, `unsupported` (no viewer, thus
  the browser) and `viewerEnded`. The events of the standalone viewer of the terminal come as
  `viewer-<kind>`. -/
  | webEvent (kind : String) (id : Nat) (arg : String)
  /-- `AppJob.serveSite`: the URL of the site (`none`: the server did not start, and `err` tells
  why). It also gives what the record of the site says about its marks (`marks`). IDEiL reads
  this record when it serves the site. If IDEiL did not read it, the marks are not known. -/
  | siteServed (dir : System.FilePath) (url? : Option String) (err : String)
      (marks : SiteMarks := .unknown "its record was not read")
  /-- `AppJob.findNode`: the page of the node (relative to the site) and its anchor. -/
  | revealFound (name : String) (loc? : Option (String × String))
  /-- `AppJob.findReadyPage`: the "Ready to Prove" page of the site (relative), if there is one. -/
  | readyPageFound (page? : Option String)
  /-- `AppJob.loadScratchHistory`: the saved scratchpad history (oldest first). -/
  | scratchHistoryLoaded (lines : Array String)
  /-- `AppJob.saveScratchHistory` finished (`false`: the file is not written). -/
  | scratchHistorySaved (ok : Bool)
  /-- `AppJob.createFile` or `createDir` finished (`err` when not `ok`). -/
  | pathCreated (path : System.FilePath) (isDir ok : Bool) (err : String := "")
  /-- `AppJob.renamePath` finished. -/
  | pathRenamed (src dst : System.FilePath) (ok : Bool) (err : String := "")
  /-- `AppJob.deletePath` finished. -/
  | pathDeleted (path : System.FilePath) (ok : Bool) (err : String := "")
  /-- `AppJob.deletePath` to the Trash failed (`err`). Nothing was deleted. -/
  | pathTrashFailed (path : System.FilePath) (err : String)
  /-- `AppJob.findDecl`: the location of declaration `name` (`(path, 0-based line)`). -/
  | declFound (name : String) (loc? : Option (System.FilePath × Nat))
  /-- `AppJob.scanSorries root`: each `sorry` on disk under `root`. An answer for a different root
  is stale, and IDEiL discards it. -/
  | sorriesScanned (root : System.FilePath) (hits : Array SorryHit)
  /-- `AppJob.readTexMacros root stamp`: the TeX macros of the project (name and body), and the
  stamp of the files that IDEiL read them from. `none` means that the files did not change after the
  stamp of the request. An answer for a different root is stale, and IDEiL discards it. -/
  | texMacrosRead (root : String) (stamp : UInt64) (defs? : Option (Array (String × String)))
  /-- `AppJob.blueprintCheck root why`: the site compared with its sources. -/
  | blueprintChecked (why : CheckWhy) (v : BlueprintVerdict)
  /-- `AppJob.readThemeFile`: the spec of the theme file (`none`: no file, or `IDEIL_THEME=off`)
  and its path (empty when there is no theme file). -/
  | themeRead (spec? : Option ThemeSpec) (path : String)
  /-- `AppJob.serveDocs`: the URL of the manual (`none`: no manual or no server, and `err` tells
  why). It also gives the bundled books that are served with it (their paths below the URL, for
  example `reference`). -/
  | docsServed (url? : Option String) (err : String) (books : List String := [])
  /-- `AppJob.pageDecls`: each node of the page `page` of web tab `id`, with its `data-lean-decls`
  names, in the order of the page. -/
  | webDecls (id : Nat) (page : String) (decls : Array (String × Array String))
  /-- `AppJob.findOwnSource`: the file of the source of IDEiL under `root` (empty: no source tree)
  and the 0-based line. It is `none` when the link names no such file. -/
  | ownSourceFound (rel : String) (root : String) (loc? : Option (System.FilePath × Nat))
  /-- The shell got the quit signal `sig` (SIGTERM, SIGHUP or SIGINT, see `Ideil.Rt.Signal`). IDEiL
  quits immediately, without the prompt for unsaved changes. First it writes the recovery copies of
  the dirty tabs. The quit writes the settings and the session as a normal quit does. -/
  | signalQuit (sig : Nat)
  /-- The terminal answered the color query at start-up (`Ideil.Term.ColorQuery`). The words are its
  default foreground, its default background and 16 palette entries, as palette words. An entry
  with no answer is 0. -/
  | termColors (words : Array UInt32)
  /-- The GUI read the appearance of the system, `light` or dark, and it changed (or the GUI read it
  for the first time). While the theme follows the macOS appearance, IDEiL applies the matching
  theme (`State.followSystem`). -/
  | appearance (light : Bool)
  -- workspace trust (`Ideil/UI/RunTrust.lean`)
  /-- `AppJob.checkTrust`: the subjects of the path in the request, and their levels. -/
  | trustChecked (info : TrustInfo)
  /-- `AppJob.grantTrust`: the subjects recorded as trusted. `ok = false` means that there is no
  trust file, or that IDEiL cannot write it. -/
  | trustGranted (paths : Array String) (ok : Bool)
  /-- `AppJob.revokeTrust`: the records that IDEiL removed. `ok = false` means that there is no
  trust file, or that IDEiL cannot write it. -/
  | trustRevoked (records : Array String) (ok : Bool)
  /-- `AppJob.rememberRestricted`: IDEiL keeps the choice **Stay restricted** for `paths`.
  `ok = false` means one of these: there is no file for it, IDEiL cannot write the file, or IDEiL
  cannot record a path. -/
  | restrictedRemembered (paths : Array String) (ok : Bool)
  /-- `AppJob.forgetRestricted`: IDEiL removed the remembered choice of `paths`. `ok = false` means
  that there is no file for it, or that IDEiL cannot write it. -/
  | restrictedForgotten (paths : Array String) (ok : Bool)
  -- the auto-blueprint (`Ideil/UI/RunAutoBlueprint.lean`)
  /-- `AppJob.autoBlueprint root` finished (`ok = false`: refused or failed). `message` is the text
  of the message line. -/
  | autoBlueprintDone (root : System.FilePath) (ok : Bool) (message : String)
  /-- `AppJob.scaffold` ended. It gives the folder of the blueprint when the job wrote it (`none`:
  the job wrote nothing), and the text of the message line. -/
  | scaffoldDone (root : System.FilePath) (dir? : Option System.FilePath) (message : String)
  /-- `AppJob.scaffold` found that the folder `dir` is in use, and wrote nothing. `free` is a free
  name that IDEiL suggests to the user. -/
  | scaffoldAsk (root dir : System.FilePath) (free : String)
  /-- `AppJob.comparatorMigrate root apply` ended. It tells if the migration of the generator was
  successful (a dry run unless `apply`). It also gives its lines, or the one line that tells why
  the migration did not run. -/
  | comparatorMigrated (root : System.FilePath) (apply ok : Bool) (lines : Array String)
  -- the generated blueprint site (`Ideil/UI/RunCodeSite.lean`)
  /-- `AppJob.codeSite root` finished. It gives these values:

  * `ok`;
  * `refused`: workspace trust refused the job;
  * the text of the message line;
  * the pages of the site when the job generated it;
  * the short form of the message (empty if there is none, see
    `Project.SiteGenerator.replayShort?` and `State.withMessageShort`). -/
  | codeSiteDone (root : System.FilePath) (ok refused : Bool) (message : String)
      (dir? : Option System.FilePath) (short : String := "")
  /-- `AppJob.codeSiteCheck root`. It gives these values:

  * `verso`: the project has a Verso blueprint;
  * the pages of its generated site, when there is one;
  * why the site is out of date (`none`: up to date);
  * the source files of the Comparator challenges of the project (a save of one asks for a check).
  -/
  | codeSiteChecked (root : System.FilePath) (verso : Bool) (dir? : Option System.FilePath)
      (stale? : Option SiteStale) (challenges : Array System.FilePath := #[])
  /-- `AppJob.codeSite root`: a different generation of the project runs and holds its generation
  lock (`who` names it). This generation did not start
  (`Ideil.Project.CodeSite.withGenerationLock`). -/
  | codeSiteBusy (root : System.FilePath) (who : String)
  /-- `AppJob.codeSite root`: a line about its kernel replay that the generator printed while it
  runs (`Project.SiteGenerator.replayPrefix`: its start, a module, its end). It also gives the
  short form of its clause when there is one (empty if there is none, see
  `Project.SiteGenerator.replayShort?`). -/
  | codeSiteProgress (root : System.FilePath) (line : String) (short : String := "")
  -- the theme designer's preview (`Ideil/UI/ThemePreview/Kick.lean`)
  /-- `AppJob.themeOwner`: the owner column of the visible scene `scene`, made for the owner key
  `ownerKey`. `shape` is the shape digest of the real frame. IDEiL merges the column only into a
  map of that shape. -/
  | themeOwner (ownerKey : UInt64) (scene : Scene.Id) (shape : UInt64)
      (owners : Paint.OwnerColumn)
  /-- `AppJob.themeProbe`: the measured pairs of each scene, made for the probe keys `keys`. -/
  | themePairs (keys : UInt64 × UInt64) (pairs : Array Paint.Pair)
  /-- `AppJob.themeReach`: the merged boxes of the reach of the selection, made for `key`
  (`ThemePreview.ReachKey.digest`). -/
  | themeReach (key : UInt64) (boxes : Array Paint.Box)
  /-- `AppJob.themeMap`: the decoded value probe of the visible scene and the shape digest of its
  frame, made for `key` (`ThemePreview.mapDigest`). -/
  | themeMap (key : UInt64) (map : Paint.SlotMap) (shape : UInt64)
  /-- `AppJob.themeRecipe`: the recipe of the designer for the theme of digest `key`. It also gives
  the slots whose line in the theme file was edited outside the designer. These slots are now
  overrides. -/
  | themeRecipe (key : UInt64) (recipe : ThemeRecipe) (editedOutside : Array ThemeSlot)
  /-- `AppJob.themeWork`: the work of the designer edit that the request with `key` asked for. -/
  | themeWork (key : UInt64) (work : ThemeRecipe.Work)
  /-- `AppJob.themeDepth`: the pairs of each scene at a reduced color depth, made for `key`
  (`ThemeCheck.depthKey`). -/
  | themeDepth (key : UInt64) (pairs : Array ThemeCheck.DepthPair)
  -- a VS Code colour theme imported or exported
  /-- `AppJob.importTheme`: the imported theme and its counts. It is `none` when IDEiL cannot import
  the file `path`, and then `err` tells why. -/
  | themeImported (path : System.FilePath) (result? : Option (ThemeSpec × ThemeImportReport))
      (err : String)
  /-- `AppJob.exportTheme`: if the file was written, and the message to show. -/
  | themeExported (ok : Bool) (msg : String)
  /-- `AppJob.exportTheme`: a color theme is already at `path` (`link`: the path is a symbolic link
  to one). The job wrote nothing. IDEiL asks the user if it must replace the file. -/
  | themeExportAsk (path : System.FilePath) (link : Bool)
  -- the Library (`Ideil/UI/RunLibrary.lean`)
  /-- `AppJob.libraryScan`: the catalog, the downloads and the folder of the Library. -/
  | libraryScanned (scan : LibraryScan)
  /-- An `AppJob.libraryFetch` of item `id` that runs: the phase of git and its percentage. -/
  | libraryProgress (id : String) (phase : String) (pct : Nat)
  /-- `AppJob.libraryFetch` or `libraryRemove` of item `id` ended. `ok = false` means that the job
  was refused, failed or was cancelled, and nothing changed. `message` is the text of the message
  line, and `inst?` is the new download. -/
  | libraryDone (id : String) (op : LibraryOp) (ok : Bool) (message : String)
      (inst? : Option LibraryInstalled := none)
  /-- `AppJob.leanOutline path gen job`: the syntactic outline of text version `gen` of the tab of
  `path`. The tab asked for it as job `job`. -/
  | leanOutline (path : System.FilePath) (gen job : Nat) (symbols : Array UISymbol)
  /-- `AppJob.lexAhead path`: the lexer states and math spans of the tab of `path` to the end of
  its text. The answer names the version and the job that it is for. -/
  | lexAhead (path : System.FilePath) (answer : LexAhead.Answer)
  /-- `AppJob.outlineMerge path gen job`: the engine outline of the tab of `path` merged with the
  syntactic outline, for text version `gen`. The tab asked for it as job `job`. -/
  | outlineMerge (path : System.FilePath) (gen job : Nat) (symbols : Array UISymbol)
  /-- `AppJob.symbolAt`: opens the workspace symbol at `pos` of `path` (codepoint column). -/
  | symbolTarget (path : System.FilePath) (pos : Ideil.Core.Pos) (readOnly : Bool)
  -- Verify This Build (`Ideil/UI/RunVerify.lean`)
  /-- An `AppJob.verifyBuild run` that runs: how far it is. -/
  | verifyProgress (run : Nat) (p : VerifyBuild.Progress)
  /-- `AppJob.verifyBuild run` ended. It gives its report (cancelled, could not run, or the groups).
  -/
  | verifyDone (run : Nat) (r : VerifyBuild.Report)

  /-- The exact recovery copy, including its display convention. -/
  | recoveryImage (path : System.FilePath) (backup : Backup)

  -- The CAD view (`Ideil/UI/RunCad.lean`, `Ideil/UI/App/Cad.lean`): the answers of the session
  -- `sid` of the CAD worker to the view's request `n`
  /-- The solids of the document `src` at the view's `version`. -/
  | cadListed (src : System.FilePath) (sid n version : Nat) (solids : Array Cad.Solid)
  /-- The scene of the solid `decl` at `version`, read and decoded. -/
  | cadSceneRead (src : System.FilePath) (sid n version : Nat) (decl : Lean.Name)
      (scene : Cad.SceneMsg)
  /-- The worker has no new body for the scene of `decl` at `version` yet, and goes on. -/
  | cadSceneWaits (src : System.FilePath) (sid n version : Nat) (decl : Lean.Name)
  /-- A picture, its bytes in the picture store under `pic.key`. -/
  | cadPictured (src : System.FilePath) (sid n : Nat) (pic : Cad.Picture)
  /-- Which source text made the parts of the scene that `links` names. -/
  | cadLinked (src : System.FilePath) (sid n version : Nat) (decl : Lean.Name) (links : Cad.Links)
  /-- The commands and the features of the document, at the version that they name. -/
  | cadFeatured (src : System.FilePath) (sid n : Nat) (features : Ideil.Core.Cad.Features)
  /-- What leancad gives for the feature `decl` at `version`. -/
  | cadStated (src : System.FilePath) (sid n version : Nat) (decl : Lean.Name)
      (built : Ideil.Core.Cad.Built)
  /-- The picks that mean the edges and faces of the solid `decl` at `version`. -/
  | cadPicked (src : System.FilePath) (sid n version : Nat) (decl : Lean.Name)
      (picks : Ideil.Core.Cad.PartPicks)
  /-- The kinds that a loft of the document can have, at the version it names. -/
  | cadLofted (src : System.FilePath) (sid n : Nat) (loft : Cad.LoftData)
  /-- A sketch of the document at the version it names. -/
  | cadSketched (src : System.FilePath) (sid n : Nat) (sketch : Cad.SketchData)
  /-- The numbers of the sketch `decl` after the move `serial` of the dragged point (binary64 words,
  in the order of `Cad.SketchData.values`), and what the solver says of them. -/
  | cadDragged (src : System.FilePath) (sid n version : Nat) (decl : Lean.Name) (serial : Nat)
      (values : Array UInt64) (note : String)
  /-- The edits of the document that do the change number `serial` of its features. -/
  | cadEdits (src : System.FilePath) (sid n serial : Nat) (edits : Ideil.Core.Cad.FeatureEdits)
  /-- What became of the STEP file for `path` that the view asked for. -/
  | cadStepped (src : System.FilePath) (sid n : Nat) (path : System.FilePath) (r : Cad.StepEnd)
  /-- What became of the files for a 3D printer that the change `serial` of the view asked for. -/
  | cadPrinted (src : System.FilePath) (sid n serial : Nat) (r : Cad.PrintEnd)
  /-- The request `ask` failed with `why`; `restricted`: workspace trust refuses the folder. -/
  | cadFailed (src : System.FilePath) (sid n : Nat) (ask : Cad.Ask) (why : String)
      (restricted : Bool)
deriving Repr, BEq, Inhabited

end Ideil.UI
