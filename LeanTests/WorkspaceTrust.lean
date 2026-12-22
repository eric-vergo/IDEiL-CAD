/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Project.Document
import Ideil.Project.Trust
import Ideil.UI.App.Commands
import Ideil.UI.EngineBridge
import LeanTests.RepoHardening
import LeanTests.Support.TempDir
import LeanTests.Support.Check
import LeanTests.Support.Events
import LeanTests.Support.Ctors
import Ideil.UI.Panel

/-!
# Workspace trust

Run from `LeanTests/Gui.lean`'s `main`:

1. **the predicate** (`allowed`) over a command of every constructor of `Cmd`, `AppJob` and
   `BlueprintOp`, against a table written out here: restricted mode refuses exactly git, Lake,
   the engine, blueprint builds and serving the folder's site; trusted and unchecked allow
   everything;
2. **the store's text and the mode** (`TrustStore`, `TrustMode.of`): which records cover which
   paths, the file's edits, `IDEIL_TRUST`'s values;
3. **the store on disk** (`Ideil.Project.Trust`, with `Trust.override`): records by canonical
   path, through a symbolic link, granted and revoked, the subjects of the engine and of git;
4. **the chokepoint**: in restricted mode the git jobs answer at once and start no task, the
   engine bridge creates no engine (the tab says why) and refuses `lake build` and the blueprint in
   the Build panel, and a Lake project whose lakefile and file write markers when elaborated is
   left without a marker and without `.lake`; `git status` looks inside a submodule only in a
   trusted folder;
5. **the default and the suites' trust**: trust is on when `IDEIL_TRUST` is unset, and the test
   mains' own store (`trustFixtureRoots`) trusts `/tmp`, the temporary folder and the checkout and
   nothing else;
6. **the permit** (`Ideil.Rt.Permit`): the process's one trust decision gives a permit of each of
   the four kinds for a recorded folder and throws the refusal for any other, agrees with
   `Trust.decide`, cannot be replaced, and is what `createEngine` asks.

The same marker project in the real app, restricted and then trusted, is the `trust` flow of
`tests/gui/app-flows.sh`.
-/

namespace LeanTests.WorkspaceTrust

open LeanTests.Support (Check withTempDir uncovered)
open Ideil.Core Ideil.Term Ideil.UI

/-! ## 1. The predicate over every command -/

/-- A job of every `AppJob` constructor with the effect it must have. -/
def jobTable : List (AppJob × Effect) :=
  let p : System.FilePath := "/w/a.lean"
  [(.listDir p, .inProcess), (.scanWorkspace p, .inProcess), (.setFontSize 14, .inProcess),
   (.readRecovery p, .inProcess), (.saveTheme default, .inProcess),
   (.saveConfig default, .inProcess), (.spawnShell 1 p 80 24, .terminal),
   (.ptyInput 1 default, .terminal), (.ptyResize 1 80 24, .terminal), (.ptyKill 1, .terminal),
   (.searchFiles 1 p {}, .inProcess), (.countMentions p "x" p "", .inProcess),
   (.replaceInFiles 1 p #[] "y", .inProcess), (.gitStatus 1 p, .git), (.gitDiff 1 p p, .git),
   (.gitShow p p, .git), (.gitRun p #["commit"] "commit", .git), (.readFile p, .inProcess),
   (.saveThemeHome default (some ThemeRecipe.ideil), .inProcess), (.pickPath .folder p, .inProcess),
   (.checkPath .file p, .inProcess), (.recordProject p, .inProcess),
   (.saveRecent #[], .inProcess), (.saveProjects #[], .inProcess),
   (.saveCommandMru #[], .inProcess), (.loadSession p, .inProcess), (.loadBackups p, .inProcess),
   (.saveSession default, .inProcess), (.saveScratchHistory #[], .inProcess),
   (.loadScratchHistory, .inProcess), (.createFile p, .inProcess), (.createDir p, .inProcess),
   (.renamePath p p, .inProcess), (.deletePath p false, .tool), (.findDecl p "x", .inProcess),
   (.scanSorries p, .inProcess), (.readTexMacros p 0, .inProcess),
   (.webTabGo 1 "back", .inProcess),
   (.serveSite p, .site), (.findNode p "x", .inProcess),
   (.viewerOpen "http://x", .tool), (.viewerNext, .inProcess),
   (.findSource p "a.lean" 1, .inProcess), (.stopSite, .inProcess),
   (.findReadyPage p, .inProcess), (.blueprintCheck p default, .inProcess),
   (.webTabEval 1 "t" "1", .inProcess), (.readThemeFile, .inProcess), (.serveDocs, .inProcess),
   (.pageDecls 1 p "a.html" "a", .inProcess), (.findOwnSource "a.lean" 1, .inProcess),
   (.checkTrust p true, .inProcess), (.grantTrust #["/w"], .inProcess),
   (.revokeTrust #["/w"], .inProcess), (.rememberRestricted #["/w"], .inProcess),
   (.forgetRestricted #["/w"], .inProcess),
   (.autoBlueprint p, .blueprint), (.scaffold p none, .blueprint),
   (.comparatorMigrate p false, .blueprint), (.comparatorMigrate p true, .blueprint),
   (.codeSite p false, .blueprint), (.codeSiteCheck p, .inProcess), (.serveCodeSite p p, .site),
   (.codeSiteCancel p, .inProcess),
   -- the Library: git and the Trash in IDEiL's own folder, its scan and Cancel in process
   (.libraryScan, .inProcess), (.libraryFetch { id := "mil", kind := .get } "" false, .tool),
   (.libraryCancel "mil", .inProcess), (.libraryRemove "mil" p, .tool),
   (.themeOwner .workbench (.cells 1 1) .terminal {} {} {} 0, .inProcess),
   (.themeProbe #[] (.cells 1 1) .gui {} {} {} (0, 0), .inProcess),
   (.themeReach .workbench (.cells 1 1) .gui {} {} {} 0, .inProcess),
   -- the theme designer's recipe begin
   (.themeRecipe {} true 0 none, .inProcess),
   (.themeWork {} .generate none 0, .inProcess),
   (.themeMap .workbench (.cells 1 1) .gui {} {} 0, .inProcess),
   -- the theme designer's recipe end
   (.importTheme p, .inProcess), (.exportTheme {} p, .inProcess),
   -- the find bar's search over the buffer's lines and the symbols handed back, in process
   (.findSearch 1 #["x"] {}, .inProcess), (.findCancel, .inProcess), (.searchCancel, .inProcess),
   (.releaseSymbols #[], .inProcess),
   (.themeDepth #[] (.cells 1 1) {} default {} none 0, .inProcess),
   -- Help: Verify This Build checks IDEiL's own bundle with codesign
   (.verifyBuild 1, .tool), (.verifyCancel 1, .inProcess),
   (.leanOutline p 1 1 #[], .inProcess),
   (.lexAhead p { hl := default, math := default, kind := .none, lines := #[], gen := 0 },
     .inProcess),
   (.outlineMerge p 1 1 #[] none true #[], .inProcess), (.symbolAt p 0 0 false, .inProcess)
   ]

/-- A blueprint operation of every `BlueprintOp` constructor with its effect. -/
def blueprintTable : List (BlueprintOp × Effect) :=
  [(.build, .blueprint), (.serve, .blueprint), (.stop, .inProcess), (.cancelBuild, .inProcess),
   (.buildForce, .blueprint), (.buildAuto, .blueprint), (.prepare "/w/a.lean", .blueprint)]

/-- A command of every `Cmd` constructor (every job and blueprint operation under `io` and
`blueprint`) with its effect. -/
def cmdTable : List (Cmd × Effect) :=
  [(.save, .inProcess), (.saveAs "/w/a.lean" .absent, .inProcess),
   (.saveAll, .inProcess), (.quitIfSaved, .inProcess), (.quit, .inProcess), (.redraw, .inProcess),
   (.docChanged, .inProcess), (.restartEngine, .engine), (.build, .lake),
   (.setClipboard "x", .inProcess), (.requestPaste, .inProcess), (.setTitle "t", .inProcess),
   (.openFile "/w/a.lean", .inProcess), (.docSwitched, .inProcess), (.checkDisk, .inProcess),
   (.openUrl "https://example.invalid", .tool)] ++
  jobTable.map (fun (j, e) => (.io j, e)) ++ blueprintTable.map (fun (o, e) => (.blueprint o, e))

/-- The predicate and the classification against the tables. -/
def predicate (check : Check) : IO Unit := do
  -- the constructors read from the types: one added without a row fails here by name
  let cmds := ctorNames% Cmd
  let jobs := ctorNames% AppJob
  let ops := ctorNames% BlueprintOp
  let missing := uncovered cmds (cmdTable.map (·.1.ctorIdx)) ++
    uncovered jobs (jobTable.map (·.1.ctorIdx)) ++ uncovered ops (blueprintTable.map (·.1.ctorIdx))
  check s!"tables: a sample of every constructor (Cmd {cmds.size}, AppJob {jobs.size}, \
      BlueprintOp {ops.size})"
    (missing.isEmpty && cmds.size ≥ 16 && jobs.size ≥ 79 && ops.size ≥ 6)
    s!"no row for {missing}"
  let wrong := cmdTable.filter fun (c, e) => c.effect != e
  check "Cmd.effect: every command classified as the table says" wrong.isEmpty
    s!"{wrong.map fun (c, e) => (repr c, repr c.effect, repr e)}"
  let folderCode := [Effect.git, .lake, .engine, .blueprint, .site]
  let bad := cmdTable.filter fun (c, _) =>
    allowed .restricted c == folderCode.contains c.effect
  check "allowed: restricted refuses exactly git, Lake, the engine, blueprint builds and the \
    folder's site"
    bad.isEmpty s!"{bad.map (repr ·.1)}"
  check "allowed: trusted and unchecked allow every command"
    (cmdTable.all fun (c, _) => allowed .trusted c && allowed .unchecked c) ""
  let refused := cmdTable.filter fun (c, _) => !allowed .restricted c
  check "allowed: restricted refuses 18 of the table's commands (4 git jobs, build, restart, \
    5 blueprint operations, serving the folder's site, reading its declarations, creating a \
    blueprint, the Comparator migration's dry run and moves, generating and serving its \
    generated site)"
    (refused.length == 18)
    s!"{refused.map (repr ·.1)}"
  check "refusedAnswer: every refused job answers (the reducer never waits for it)"
    (jobTable.all fun (j, _) => allowed .restricted (.io j) || j.refusedAnswer.isSome) ""
  check "refusedAnswer: git status answers 'not read', git run says why"
    (AppJob.refusedAnswer (.gitStatus 7 "/w") == some (.gitStatus 7 {}) &&
     (match AppJob.refusedAnswer (.gitRun "/w" #["commit"] "commit") with
      | some (.gitDone "commit" 1 out) => (Git.failReason out).contains "Restricted mode"
      | _ => false)) ""
  check "fullSubmodules: only in a trusted folder"
    (Trust.trusted.fullSubmodules && !Trust.restricted.fullSubmodules &&
     !Trust.unchecked.fullSubmodules) ""
  let g := Ideil.Project.Git.guardedArgs #[] #["status", "-z"] (fullSubmodules := true)
  check "guardedArgs: a trusted status has no --ignore-submodules, keeps the monitor off"
    (g == some #["-c", "core.fsmonitor=false", "status", "-z"]) s!"{g}"

/-! ## 2. The store's text and the mode -/

/-- Records, coverage, edits and `IDEIL_TRUST`'s values. -/
def storeText (check : Check) : IO Unit := do
  let es := TrustStore.parse "# trusted\n/a/b\n\n  /c/d/  \nrel/x\n/e/f.lean\n"
  check "parse: absolute records, trimmed, no trailing slash; comments, blanks, relative \
    lines dropped" (es == #["/a/b", "/c/d", "/e/f.lean"]) s!"{es}"
  let cov := TrustStore.covers es
  check "covers: the record and everything below it"
    (cov "/a/b" && cov "/a/b/x.lean" && cov "/a/b/c/d" && cov "/c/d/e" && cov "/e/f.lean") ""
  check "covers: a sibling sharing a prefix, a parent, another file: not covered"
    (!cov "/a/bc" && !cov "/a/b.lean" && !cov "/a" && !cov "/e/f.lean2" && !cov "/c") ""
  check "covers: no record covers nothing; `/` covers every absolute path"
    (!TrustStore.covers #[] "/a" && TrustStore.covers (TrustStore.parse "/\n") "/x/y") ""
  check "decide: off is unchecked whatever the records; a store decides by coverage"
    (TrustStore.decide .off #[] "/a" == .unchecked &&
     TrustStore.decide (.store none) #["/a"] "/a/x" == .trusted &&
     TrustStore.decide (.store (some "/t")) #["/a"] "/b" == .restricted) ""
  let t1 := TrustStore.add "" "/a/b/"
  let t2 := TrustStore.add t1 "/a/b"
  let t3 := TrustStore.add "/x" "/y"
  check "add: once, without the trailing slash, on its own line"
    (t1 == "/a/b\n" && t2 == t1 && t3 == "/x\n/y\n") s!"{t1.quote} {t2.quote} {t3.quote}"
  let r := TrustStore.remove "# c\n/a\n/a/b\n/a\n" "/a"
  check "remove: exactly that record, other lines kept" (r == "# c\n/a/b\n") r.quote
  let m (e : Option String) (on : Bool) := TrustMode.of e (some "/h") on (offAllowed := true)
  check "TrustMode.of: off is refused unless the caller allows it (the default fails closed)"
    (TrustMode.of (some "off") (some "/h") true == .store (some "/h/trust")) ""
  check "IDEIL_TRUST: off; an absolute file; unset or empty follows the default"
    (m (some "off") true == .off && m (some "/t/f") false == .store (some "/t/f") &&
     m none false == .off && m (some "") false == .off && m none true == .store (some "/h/trust") &&
     TrustMode.of none none true == .store none) ""
  check "IDEIL_TRUST: any other value turns trust on with no record (fail closed)"
    (m (some "on") false == .store none && m (some "rel/file") false == .store none &&
     m (some "OFF") false == .store none) ""

/-! ## 3. The store on disk -/

/-- Run `f` with the trust mode `m` in place of the environment's. -/
def withMode {α : Type} (m : TrustMode) (f : IO α) : IO α := do
  let old ← Ideil.Project.Trust.override.get
  Ideil.Project.Trust.override.set (some m)
  try f finally Ideil.Project.Trust.override.set old

/-- Records by canonical path, granted and revoked; the subjects of the engine and of git. -/
def storeDisk (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let f := tmp / "home" / "trust"
  let proj := tmp / "proj"
  IO.FS.createDirAll (proj / "sub" / "deeper")
  IO.FS.createDirAll (tmp / "projX")
  IO.FS.writeFile (proj / "lakefile.toml") "name = \"proj\"\n"
  IO.FS.writeFile (proj / "sub" / "deeper" / "A.lean") "def a := 1\n"
  IO.FS.createDirAll (proj / ".git")
  let link := tmp / "link"
  discard <| Ideil.Rt.IO.runUngated { cmd := "ln", args := #["-s", proj.toString, link.toString] }
  let lvl (p : System.FilePath) := withMode (.store (some f)) (Ideil.Project.Trust.levelOf p)
  check "store: nothing recorded: restricted (no file yet)" ((← lvl proj) == .restricted) ""
  let ok ← withMode (.store (some f)) (Ideil.Project.Trust.grant link)
  let text ← IO.FS.readFile f
  check "grant: written by the canonical path (the link resolved)"
    (ok && text == s!"{proj}\n") text.quote
  check "store: the folder, a file below it and the link are trusted; a sibling is not"
    ((← lvl proj) == .trusted && (← lvl (proj / "sub" / "deeper" / "A.lean")) == .trusted &&
     (← lvl link) == .trusted && (← lvl (tmp / "projX")) == .restricted) ""
  let sub := proj / "sub" / "deeper"
  let wsT ← withMode (.store (some f)) (Ideil.Project.Trust.forWorkspace (sub / "A.lean"))
  let gitT ← withMode (.store (some f)) (Ideil.Project.Trust.forGit sub)
  check "subjects: the engine's is the Lake root, git's the repository top"
    ((← Ideil.Project.Trust.codeSubjects (sub / "A.lean")) == #[(proj, .lakeRoot)] &&
     (← Ideil.Project.Trust.gitSubject sub) == proj && wsT == .trusted && gitT == .trusted) ""
  -- a record on a folder below the Lake root does not cover the lakefile that would run
  discard <| withMode (.store (some f)) (Ideil.Project.Trust.revoke proj)
  discard <| withMode (.store (some f)) (Ideil.Project.Trust.grant sub)
  let wsT ← withMode (.store (some f)) (Ideil.Project.Trust.forWorkspace (sub / "A.lean"))
  let gitT ← withMode (.store (some f)) (Ideil.Project.Trust.forGit sub)
  let fileT ← lvl (sub / "A.lean")
  check "subjects: a record below the Lake root and the repository top covers neither"
    (wsT == .restricted && gitT == .restricted && fileT == .trusted) s!"{repr wsT} {repr gitT}"
  check "revoke: only the exact record went"
    ((← IO.FS.readFile f) == s!"{sub}\n") (← IO.FS.readFile f).quote
  let offT ← withMode .off (Ideil.Project.Trust.levelOf (tmp / "projX"))
  let noFile ← withMode (.store none) (Ideil.Project.Trust.levelOf proj)
  let noGrant ← withMode (.store none) (Ideil.Project.Trust.grant proj)
  check "store: off is unchecked; on without a file trusts nothing and records nothing"
    (offT == .unchecked && noFile == .restricted && !noGrant) ""

/-! ## 4. The chokepoint -/

/-- A Lake project in `dir` whose lakefile and `Marker.lean` each write a marker into `marks` when
elaborated. -/
def markerProject (dir marks : System.FilePath) : IO System.FilePath := do
  IO.FS.createDirAll dir
  IO.FS.createDirAll marks
  IO.FS.writeFile (dir / "lakefile.lean")
    s!"import Lake\nopen Lake DSL\n\n\
      #eval (IO.FS.writeFile \"{marks / "lakefile"}\" \"x\" : IO Unit)\n\n\
      package marker\nlean_lib Marker\n"
  IO.FS.writeFile (dir / "lean-toolchain") s!"{Ideil.Project.ideilToolchain}\n"
  IO.FS.writeFile (dir / "Marker.lean")
    s!"#eval (IO.FS.writeFile \"{marks / "engine"}\" \"x\" : IO Unit)\n"
  return dir / "Marker.lean"

/-- A state whose one tab is `path`, loaded from disk. -/
def stateOn (path : System.FilePath) : IO State := do
  let (doc, buf) ← Document.load path
  let root := path.parent.getD "/"
  return { docs := #[({ doc, buf } : EditorDoc).withLang], cols := 120, rows := 30,
           tree := { root } }

/-- Git jobs in restricted mode: an answer at once, no task; in a trusted folder `git status`
marks a submodule with changes inside it, without trust it does not. -/
def gitJobs (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let (repo, _) ← RepoHardening.gitFixture tmp
  IO.FS.writeFile (repo / "sub" / "s.txt") "changed inside the submodule\n"
  let f := tmp / "trust"
  IO.FS.writeFile f ""
  let sh0 : Shell := { st := {} }
  let jobs : Array AppJob := #[.gitStatus 1 repo, .gitDiff 2 repo (repo / "a.txt"),
    .gitShow repo (repo / "a.txt"), .gitRun repo #["commit", "-m", "x"] "commit"]
  let sh ← withMode (.store (some f)) do
    let mut sh := sh0
    for j in jobs do sh ← runJob {} sh j
    pure sh
  -- each answer is already there (a finished task, no git started) and is the refusal
  let mut evs : Array Event := #[]
  for t in sh.jobs do
    if ← IO.hasFinished t then
      if let .ok e := t.get then evs := evs.push e
  let want := jobs.filterMap fun j => j.refusedAnswer.map Event.app
  check "runJob, restricted: the four git jobs answer at once with their refusal"
    (sh.jobs.size == 4 && evs == want) s!"{sh.jobs.size} tasks, {evs.size} answers"
  -- the answer of one `gitStatus` job, run to its end
  let statusWith (m : TrustMode) : IO GitAnswer := withMode m do
    let sh ← runJob {} sh0 (.gitStatus 9 repo)
    let some t := sh.jobs[0]? | return {}
    match ← IO.wait t with
    | .ok (.app (.gitStatus _ a)) => return a
    | _ => return {}
  let unchecked ← statusWith .off
  IO.FS.writeFile f s!"{repo}\n"
  let trusted ← statusWith (.store (some f))
  let marked (a : GitAnswer) := a.entries.any fun (p, _) => p.fileName == some "sub"
  check "git status: the submodule's own change is marked only in a trusted folder"
    (trusted.ok && unchecked.ok && marked trusted && !marked unchecked)
    s!"trusted {trusted.entries.map (·.1)} unchecked {unchecked.entries.map (·.1)}"

/-- The engine bridge in restricted mode: no engine for the marker project's file (the tab says
why), `lake build` and the blueprint refused in the Build panel, no marker and no `.lake`. -/
def bridge (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let marks := tmp / "marks"
  let file ← markerProject (tmp / "proj") marks
  let f := tmp / "trust"
  IO.FS.writeFile f ""
  let s ← stateOn file
  withMode (.store (some f)) do
    let br ← EngineBridge.new { kind := .supervised } file
    let hk := EngineBridge.hooks br
    hk.onOpen s
    let ups ← hk.poll s
    let loc ← br.loc.get
    let label := (ups.findSome? (·.engineLabel)).getD ""
    let goals := ((ups.findSome? (·.goalsText)).getD #[]).toList
    check "bridge, restricted: the tab has no engine and says why"
      (loc.noEngine && loc.restricted && label == "engine: - (restricted)" &&
       goals.any (·.contains "Restricted mode") && (← br.sh.engine.get).isNone &&
       !(← br.sh.opBusy.get)) s!"{label} {goals}"
    let thrown ← try
        discard <| EngineBridge.createEngine br.cfg .embedded file
        pure ""
      catch e => pure (toString e)
    check "createEngine, restricted: refused before anything runs"
      (thrown.contains "Restricted mode") thrown
    check "createEngine, restricted: the refusal is the engine's, and no engine was made"
      (thrown == Trust.refusal .engine && (← br.sh.engine.get).isNone) thrown
    hk.onBuild s
    let lines ← match ← br.sh.build.get with
      | some r => pure (← r.snapshot).lines
      | none => pure #[]
    check "onBuild, restricted: the Build panel says why, no lake"
      (lines.any (·.contains "Lake builds are off")) s!"{lines}"
    hk.onBlueprint s .build
    let lines ← match ← br.sh.build.get with
      | some r => pure (← r.snapshot).lines
      | none => pure #[]
    check "onBlueprint, restricted: the Build panel says why, no vbp"
      (lines.any (·.contains "blueprint builds are off")) s!"{lines}"
    hk.onRestart s
    -- the bridge starts an engine only from a poll, through an op: the poll after the restart is
    -- its decision for the tab, and once it has returned with no op in flight and the tab's record
    -- saying restricted, nothing of the restart can start later, whatever the load. This negative
    -- check holds only while every engine start is synchronous with that decision: a start that
    -- code began later, outside an op (a task that starts an engine some time after the refusal),
    -- is not seen. The product's guard is the permit (a start of a folder's code takes a `Permit`
    -- from `Permit.ask`); it keeps no record of starts and no refusal per folder
    discard <| hk.poll s
    let after ← br.loc.get
    check "onRestart, restricted: the poll after the restart refuses: no engine, no op in flight"
      (after.said.engine.map (·.1) == some .restricted && after.noEngine &&
        !(← br.sh.opBusy.get) && (← br.sh.engine.get).isNone)
      s!"record {repr (after.said.engine.map (·.1))} noEngine {after.noEngine}"
    hk.onQuit
  let ms ← RepoHardening.markers marks
  check "bridge, restricted: no marker, no `.lake`, no manifest"
    (ms.isEmpty && !(← (tmp / "proj" / ".lake").pathExists) &&
     !(← (tmp / "proj" / "lake-manifest.json").pathExists)) s!"{ms}"
  IO.FS.writeFile f s!"{tmp / "proj"}\n"
  let ok ← withMode (.store (some f)) (EngineBridge.engineAllowed file none)
  let ok2 ← withMode .off (EngineBridge.engineAllowed file none)
  check "engineAllowed: trusted and unchecked allow the engine" (ok && ok2) ""

/-! ## 5. The default and the suites' trust -/

/-- Trust is on by default; the test mains' store covers the fixture roots and nothing else; a new
file is under its folder's real path. -/
def suites (check : Check) : IO Unit := do
  check "trust is on by default: an unset IDEIL_TRUST is the settings folder's trust file"
    (Ideil.Project.Trust.onByDefault &&
     TrustMode.of none (some "/h") Ideil.Project.Trust.onByDefault == .store (some "/h/trust")) ""
  let old ← Ideil.Project.Trust.override.get
  try
    LeanTests.Support.trustFixtureRoots
    let lv (p : System.FilePath) := Ideil.Project.Trust.levelOf p
    let tmp ← Ideil.Rt.IO.createTempDir
    let got := (← lv "/tmp/trust-fixture",
      ← lv tmp, ← lv ((← IO.currentDir) / "tests" / "fixtures"),
      ← lv "/usr/bin", ← lv "/")
    check "test mains: /tmp, the temporary folder and the checkout trusted; other folders not"
      (got == (.trusted, .trusted, .trusted, .restricted, .restricted)) s!"{repr got}"
    discard <| (Ideil.Rt.IO.removeAll tmp).toBaseIO
  finally Ideil.Project.Trust.override.set old
  -- a file not saved yet, opened through a symbolic link (`/tmp` is one on macOS), in a folder
  -- recorded by its real path
  withTempDir fun d => do
    let real ← IO.FS.realPath d
    let link := d / "link"
    let _ ← IO.Process.output { cmd := "ln", args := #["-s", real.toString, link.toString] }
    let f := d / "trust"
    IO.FS.writeFile f s!"{real / "proj"}\n"
    IO.FS.createDirAll (real / "proj")
    let lv ← withMode (.store (some f)) (Ideil.Project.Trust.levelOf (link / "proj" / "new.lean"))
    let c ← Ideil.Project.Trust.canonical (link / "proj" / "sub" / "new.lean")
    check "canonical: a new file through a symbolic link is under its folder's real path"
      (lv == .trusted && c == (real / "proj" / "sub" / "new.lean").toString) s!"{repr lv} {c}"

/-! ## 6. The permit -/

/-- The four kinds of permit, each with the effect the trust decision asks about. -/
def permitKinds : List (Ideil.Rt.Permit.For × Effect) :=
  [(.engine, .engine), (.lake, .lake), (.git, .git), (.blueprint, .blueprint)]

/-- The refusal `Permit.ask` throws for kind `e` at `path`, `none` when it gives a permit. -/
def askRefusal (e : Ideil.Rt.Permit.For) (path : System.FilePath) : IO (Option String) := do
  try discard <| Ideil.Rt.Permit.ask e path; return none
  catch ex => return some (toString ex)

/-- A folder with a lakefile, a `.git` and a file `x.lean`, made under `dir`. -/
def permitFolder (dir : System.FilePath) : IO System.FilePath := do
  IO.FS.createDirAll (dir / ".git")
  IO.FS.writeFile (dir / "lakefile.toml") "name = \"p\"\n"
  IO.FS.writeFile (dir / "x.lean") "def x := 1\n"
  return dir / "x.lean"

/-- The process's trust decision: a permit of each kind for the recorded folder, the refusal of the
effect for an unrecorded one, a permit for it with trust off, no second decision installed, and
`Trust.decide` giving the same answers. -/
def permits (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let tFile ← permitFolder (tmp / "T")
  let uFile ← permitFolder (tmp / "U")
  let store := tmp / "trust"
  IO.FS.writeFile store s!"{tmp / "T"}\n"
  withMode (.store (some store)) do
    let mut allowed := true
    let mut refused := true
    let mut said := ""
    for (e, eff) in permitKinds do
      allowed := allowed && (← askRefusal e tFile).isNone
      let r ← askRefusal e uFile
      refused := refused && r == some (Trust.refusal eff)
      said := said ++ s!"{repr e}: {r}; "
    check "Permit.ask: each of the four kinds is given for the recorded folder" allowed ""
    check "Permit.ask: each kind throws its effect's refusal for an unrecorded folder"
      refused said
    let mut agrees := true
    for (e, eff) in permitKinds do
      let t ← Ideil.Project.Trust.decide e tFile
      let u ← Ideil.Project.Trust.decide e uFile
      agrees := agrees && (match t with | .ok s => s == tFile.toString | .error _ => false) &&
        (match u with | .error why => why == Trust.refusal eff | .ok _ => false)
    check "Trust.decide: ok for the recorded folder, the refusal for the other" agrees ""
    let again ← try
        Ideil.Rt.Permit.installTrustDecision fun _ p => pure (.ok p.toString)
        pure ""
      catch ex => pure (toString ex)
    check "installTrustDecision: a second decision is refused" (again.contains "already") again
    check "Permit.ask after the refused second decision: the unrecorded folder is still refused"
      ((← askRefusal .engine uFile) == some (Trust.refusal .engine)) ""
  withMode .off do
    let mut allowed := true
    for (e, _) in permitKinds do
      allowed := allowed && (← askRefusal e uFile).isNone
    check "Permit.ask with trust off: each kind is given for any folder" allowed ""

/-- Every check of the module. -/
def run (check : Check) : IO Unit := do
  predicate check
  storeText check
  storeDisk check
  gitJobs check
  bridge check
  suites check
  permits check

end LeanTests.WorkspaceTrust
