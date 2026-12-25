/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.Project.AutoBlueprint
import Ideil.Project.Scaffold
import Ideil.Project.BlueprintAnchors
import Ideil.Project.BlueprintCache
import Ideil.Project.CodeSite
import Ideil.Project.Config
import Ideil.Project.Docs
import Ideil.Project.OwnSource
import Ideil.Project.Git
import Ideil.Project.IleanRefs
import Ideil.Project.Library
import Ideil.Project.BuildVerify
import Ideil.Project.ScratchFile
import Ideil.Project.Search
import Ideil.Project.TexMacros
import Ideil.Project.Serve
import Ideil.Project.SiteMarks
import Ideil.Project.ThemeFile
import Ideil.Project.ThemeImport
import Ideil.Project.Trust
import Ideil.Project.Viewer
import Ideil.UI.App.Files
import Ideil.UI.App.Terminal
import Ideil.UI.RunWebJump
import Ideil.UI.ThemePreview.Kick
import Ideil.UI.ThemeCheck.Depth

/-!
# Shell jobs

`runJob` is the side of `Cmd.io` in the shell. It has one case for each `AppJob`:

* directory listings and the workspace scan;
* theme and config files;
* searches and git;
* the pty of the terminal;
* file operations and sessions;
* sites and the blueprint;
* web tabs.

Long work runs in a task. Its answer comes back to the reducer as an `Event.app` through
`drainJobs`.

## Workspace trust

`runJob` is one of the two places that apply workspace trust. The other place is the start path of
the engine bridge. Some jobs have an effect that runs the code of the folder (`AppJob.effect`):

* the git jobs;
* a job that serves a site;
* a job that reads the declarations of a project.

`Ideil.UI.allowed` first checks such a job against the trust of its subject. The subject is the
directory that git reads (`Ideil.Project.Trust.forGit`), or the Lake workspace that holds the site
or the project (`forWorkspace`). A refused job starts nothing, and it answers immediately with
`AppJob.refusedAnswer`. In a trusted folder, `git status` also looks in submodules
(`Trust.fullSubmodules`). The jobs of the trust prompt (`checkTrust`, `grantTrust`) read and write
the trust store.
-/

namespace Ideil.UI

open Ideil.Core Ideil.Term

/-- `e`, marked as shared between threads (`Runtime.markMultiThreaded`) in the thread of the job,
and returned. The frame loop keeps each state that it draws in a global reference
(`IdeilGui.Probe`), which marks what is new in it. A large answer that the frame took unmarked cost
that frame about 10 ms to mark. An example is the outline of a large file, half a million symbols.
-/
def sharedHere (e : Event) : IO Event := Runtime.markMultiThreaded e

/-- The newest search of the find bar (`AppJob.findSearch`). A search that runs with a different
number stops at its next batch (`AppJob.findCancel` sets the number to 0). -/
initialize findLatest : IO.Ref Nat ← IO.mkRef 0

/-- `sh` with the answer of job `job` refused by workspace trust (`AppJob.refusedAnswer`). -/
def refusedJob (sh : Shell) (job : AppJob) : Shell :=
  match job.refusedAnswer with
  | some m => pushEvent sh (.app m)
  | none => sh

/-- Runs one asynchronous job of `Cmd.io` (the `io` case of `runCmd`). Most jobs start a task, and
`drainJobs` gives the answer of the task to the reducer as an `Event.app`. The other jobs act
immediately. -/
def runJob (pf : Platform) (sh : Shell) (job : AppJob) : IO Shell := do
  let mut sh := sh
  -- workspace trust: a job that would run the folder's code is checked before it starts
  let trust ← match job with
    | .gitStatus _ root | .gitDiff _ root _ | .gitShow root _ | .gitRun root .. =>
      Ideil.Project.Trust.forGit root
    -- a site is the folder's that holds it (its Lake workspace's root, else the directory)
    | .serveSite dir => Ideil.Project.Trust.forWorkspace dir
    | .autoBlueprint root => Ideil.Project.Trust.forWorkspace root
    | .scaffold root _ | .comparatorMigrate root _ => Ideil.Project.Trust.forWorkspace root
    -- the generated site's subject is the project it is generated from, not the cache folder
    | .codeSite root _ | .serveCodeSite root _ => Ideil.Project.Trust.forWorkspace root
    -- a job of another kind that ran the folder's code would need its own subject: until it has
    -- one, it runs only with trust switched off
    | _ =>
      if !job.effect.runsFolderCode then pure .unchecked
      else do pure (if (← Ideil.Project.Trust.mode) == .off then .unchecked else .restricted)
  if !(← Ideil.Project.Trust.lets trust (Cmd.io job).effect) then
    if let some m := job.refusedAnswer then sh := pushEvent sh (.app m)
    return sh
  -- the proof that git may run with the repository's configuration: every git job takes it to
  -- `Ideil.Project.Git`, which starts nothing without one
  let gitPermit? ← match job with
    | .gitStatus _ root | .gitDiff _ root _ | .gitShow root _ | .gitRun root .. =>
      (try some <$> Ideil.Rt.Permit.ask .git root catch _ => pure none)
    | _ => pure none
  match job with
  -- directory listings and the workspace scan run as tasks; `tickOnce` feeds the answers
  | .listDir p =>
    let t ← IO.asTask do
      return Event.app (.dirLoaded p (← Ideil.Project.Tree.listEntries p))
    sh := { sh with jobs := sh.jobs.push t }
  -- a large file's syntactic outline, off the frame
  | .leanOutline p g j lines =>
    -- (`lazyPure`: the scan runs in the task, not while the task is made; the answer is marked as
    -- shared between threads here, `sharedHere`)
    let t ← IO.asTask do
      sharedHere
        (Event.app (.leanOutline p g j (← IO.lazyPure fun _ => Outline.symbols .lean lines)))
    sh := { sh with jobs := sh.jobs.push t }
  -- the lexer's catch-up, off the frame (a dedicated thread: it may take a second)
  | .lexAhead p seed =>
    let trace := (← IO.getEnv "IDEIL_GUI_TRACE") == some "1"
    let t ← IO.asTask (prio := .dedicated) do
      let t0 ← IO.monoNanosNow
      let a ← IO.lazyPure fun _ => LexAhead.run seed
      -- with the frame trace on, the task's time (the parity runner's far-jump rows)
      if trace then
        IO.eprintln s!"lexahead gen={a.gen} lines={seed.lines.size} work={a.work} \
          us={((← IO.monoNanosNow) - t0) / 1000} end={(← IO.monoNanosNow)}"
      sharedHere (Event.app (.lexAhead p a))
    sh := { sh with jobs := sh.jobs.push t }
  -- the find bar's search of a large document, off the frame: a batch every `Find.batchLines`
  -- lines; a newer search (or the bar closing) stops it between two batches
  | .findSearch id lines q =>
    findLatest.set id
    let trace := (← IO.getEnv "IDEIL_GUI_TRACE") == some "1"
    let t ← IO.asTask (prio := .dedicated) do
      let t0 ← IO.monoNanosNow
      let compiled := q.compiled?
      let mut li := 0
      let mut found := 0
      let mut cut := 0
      repeat
        if (← findLatest.get) != id then
          return Event.app (.findBatch id #[] li true false 0)
        let stop := min lines.size (li + Find.batchLines)
        let r ← IO.lazyPure fun _ => Find.searchRange lines q (Find.cap - found) compiled li stop
        found := found + r.hits.size
        cut := cut + r.cutLines
        if r.capped || stop ≥ lines.size then
          if trace then
            IO.eprintln s!"findsearch id={id} lines={lines.size} upTo={stop} hits={found} \
              us={((← IO.monoNanosNow) - t0) / 1000}"
          return Event.app (.findBatch id r.hits stop true r.capped r.cutLines)
        pushStreamed (.app (.findBatch id r.hits stop false false r.cutLines))
        li := stop
      return Event.app (.findBatch id #[] li true false 0)
    sh := { sh with jobs := sh.jobs.push t }
  | .findCancel => findLatest.set 0
  | .searchCancel => Ideil.Project.Search.latest.set 0
  -- a replaced large outline is let go on a job thread half a second later: by then the frame
  -- loop's states no longer hold it, so its symbols are freed there, not in a frame
  | .releaseSymbols old =>
    let _ ← IO.asTask (prio := .dedicated) do
      IO.sleep 500
      -- (the task holds `old` until here)
      Runtime.hold old
    pure ()
  -- a large file's engine outline merged with the syntactic one, off the frame
  | .outlineMerge p g j eng syn? current lines =>
    let t ← IO.asTask do
      sharedHere (Event.app
        (.outlineMerge p g j (← IO.lazyPure fun _ => Outline.engineMerge eng syn? current lines)))
    sh := { sh with jobs := sh.jobs.push t }
  -- a workspace symbol's UTF-16 column, with its line's text from the disk
  | .symbolAt p line col ro =>
    let t ← IO.asTask do
      let lines ← Ideil.Project.IleanRefs.readLines p
      return Event.app (.symbolTarget p ⟨line, Text.colOfUtf16 (lines[line]?.getD "") col⟩ ro)
    sh := { sh with jobs := sh.jobs.push t }
  | .scanWorkspace root =>
    let t ← IO.asTask (prio := .dedicated) do
      -- with the root's quick-open ignore rules
      return Event.app (.treeScanned
        (← Ideil.Project.Tree.walk root (rules := ← Ideil.Project.Tree.quickOpenRules root)))
    sh := { sh with jobs := sh.jobs.push t }
  -- zoom; the answer is a resize on the next frame plus `.fontChanged`
  | .setFontSize px =>
    if let some (c, r) ← pf.setFontSize px then
      let t : Task (Except IO.Error Event) := .pure (.ok (Event.app (.fontChanged c r)))
      sh :=
        { zoomPanes sh px with fontPx := px, prev := none, needFrame := true,
                               jobs := sh.jobs.push t }
  -- "File: Restore from Recovery Copy"
  | .readRecovery p =>
    waitRecoveryWrites  -- (a copy a task is writing is read once written)
    -- the copy's text, when it reads as a copy (`Backup.decode`): the newest copy of an earlier
    -- session (`Recovery.leftovers`), which a save of the file then removes (`toldCopies`), else
    -- this instance's copy of the file. This instance's copy holds what the buffer held a moment
    -- ago, so it never stands before a copy that holds an earlier session's text
    let own ← match ← Ideil.Project.Recovery.path? p with
      | some rp => pure (if ← Ideil.Rt.IO.fileExists rp then #[rp] else #[])
      | none => pure #[]
    let cands := (← Ideil.Project.Recovery.leftovers p) ++ own
    let mut answer := AppMsg.recoveryLoaded p none
    for rp in cands do
      if let .ok (some b) ← Ideil.Project.Recovery.readCopy rp then
        answer := .recoveryImage p b
        unless own.contains rp do
          -- (a copy that the tab does not take stays when the file is saved: `noteTakenCopy`
          -- counts it once the tab has its text)
          toldCopies.modify (·.filter (· != rp))
          readCopyOf.set (some (p, rp))
        break
    let t : Task (Except IO.Error Event) := .pure (.ok (Event.app answer))
    sh := { sh with jobs := sh.jobs.push t }
  -- write the theme file
  | .saveTheme sp =>
    let t ← IO.asTask do
      let (ok, f) ← Ideil.Project.ThemeFile.save sp  -- the path written
      return Event.app (.themeSaved ok f)
    sh := { sh with jobs := sh.jobs.push t }
  -- Help: Documentation: the manual's site served under its own key (beside a blueprint)
  | .serveDocs =>
    let ev ← match ← Ideil.Project.Docs.locate with
      | .error why => pure (Event.app (.docsServed none why.message))
      | .ok dir =>
        try
          -- with bundled books: the manual and each book under one token, a listing at its root
          let (mounts, index) ← Ideil.Project.Docs.sites dir
          -- the release-written chapter: only its pages, with the strict policy (Serve.Site.strict)
          let srv ← Ideil.Project.Serve.start dir Ideil.Project.Serve.docsKey mounts index
            (strict := [Ideil.Project.Docs.provedDir dir])
          let books := (mounts.map (·.1)).filter (· != Ideil.Project.Docs.manualMount)
          pure (Event.app (.docsServed (some srv.url) "" books))
        catch e => pure (Event.app (.docsServed none s!"Could not serve the documentation: {e}"))
    sh := pushEvent sh ev
  -- View ▸ Custom Theme reads the theme file again
  | .readThemeFile =>
    let t ← IO.asTask do
      match ← Ideil.Project.ThemeFile.path with
      | none => return Event.app (.themeRead none "")
      | some f => return Event.app (.themeRead (← Ideil.Project.ThemeFile.read? f) f.toString)
    sh := { sh with jobs := sh.jobs.push t }
  -- the theme designer's Save, with its recipe (the theme file in use; none with IDEIL_THEME=off)
  | .saveThemeHome sp r? =>
    let t ← IO.asTask do
      let (ok, f) ← Ideil.Project.ThemeFile.saveHome sp r?
      return Event.app (.themeSaved ok f)
    sh := { sh with jobs := sh.jobs.push t }
  -- the UI config, written at once (small; the save before a quit must land)
  | .saveConfig c =>
    let (ok, f) ← Ideil.Project.Config.save c  -- the path in use
    sh := pushEvent sh (.app (.configSaved ok f))
  -- the terminal panel's shell
  | .spawnShell id cwd cols rows =>
    let (sh', old) ← closeTerminal sh
    sh := sh'
    if let some (oid, _) := old then
      if oid != id then sh := pushEvent sh (.app (.ptyExited oid 0))
    match ← (spawnTermPty cwd cols rows).toBaseIO with
    | .ok (pty, notice?) =>
      sh :=
        pushEvent
          { sh with term? := some { id, pty }, wakeFds := #[pty.master] }
          (.app (.ptySpawned id true ""))
      -- a shell started outside its restricted folder says so above its first prompt
      if let some n := notice? then sh := pushEvent sh (.app (.ptyOutput id ⟨n.toUTF8⟩))
    | .error e => sh := pushEvent sh (.app (.ptySpawned id false (toString e)))
  | .ptyInput id b =>
    if let some tc := sh.term? then
      if tc.id == id then try tc.pty.write b.data catch _ => pure ()
  | .ptyResize id cols rows =>
    if let some tc := sh.term? then
      if tc.id == id then
        try
          let pty ← tc.pty.resize cols rows
          sh := { sh with term? := some { tc with pty } }
        catch _ => pure ()
  | .ptyKill id =>
    if (sh.term?.map (·.id)) == some id then
      let (sh', r) ← closeTerminal sh
      sh := sh'
      if let some (i, code) := r then sh := pushEvent sh (.app (.ptyExited i code))
  -- find / replace in files on a job thread, its hits handed on in batches while it runs; a newer
  -- search stops the older one
  | .searchFiles id root q =>
    if sh.st.panel.search.running != some id then return sh
    let buffers := sh.st.panel.search.buffers
    Ideil.Project.Search.latest.set id
    let t ← IO.asTask (prio := .dedicated) do
      let live : IO Bool := return (← Ideil.Project.Search.latest.get) == id
      -- the first batch waits (at most 100 ms) until a frame shows it, the rest go at once
      let first ← IO.mkRef true
      let emit (p : Ideil.Project.Search.Progress) : IO Unit := do
        let e := Event.app (.searchBatch id p.hits p.upTo p.done p.total)
        if ← first.modifyGet (fun b => (b, false)) then discard <| pushStreamedShown e
          else pushStreamed e
      let report ← Ideil.Project.Search.searchReport root q (live := live)
        (emit := some emit) (traceId := some id) (buffers := buffers)
      return Event.app (.searchDone id report.hits report.summary)
    sh := { sh with jobs := sh.jobs.push t }
  | .countMentions root name excl msg =>
    let t ← IO.asTask (prio := .dedicated) do
      return Event.app (.mentions msg name (← Ideil.Project.Search.filesMentioning root name excl))
    sh := { sh with jobs := sh.jobs.push t }
  | .replaceInFiles id root edits r q =>
    let paths := sh.st.allDocs.filterMap fun d =>
      if d.untitled || !(d.kind matches .text) then none else some (sh.st.absPath d.doc.path)
    let t ← IO.asTask (prio := .dedicated) do
      let (files, hits, skipped) ← Ideil.Project.Search.replaceOnDiskReport root edits r q paths
      return Event.app (.replacedOnDisk id files hits skipped)
    sh := { sh with jobs := sh.jobs.push t }
  -- git on job threads (5 s timeout each)
  | .gitStatus id root =>
    let some p := gitPermit? | return refusedJob sh job
    let t ← IO.asTask (prio := .dedicated) do
      let r ← Ideil.Project.Git.status p root (fullSubmodules := trust.fullSubmodules)
      let ans : GitAnswer := match r with
        | some (branch, entries) => { ok := true, branch, entries }
        | none => {}
      return Event.app (.gitStatus id { ans with missing := ← Ideil.Project.Git.missing.get })
    sh := { sh with jobs := sh.jobs.push t }
  | .gitDiff id root p =>
    let some g := gitPermit? | return refusedJob sh job
    let t ← IO.asTask (prio := .dedicated) do
      return Event.app (.gitDiff id p ((← Ideil.Project.Git.diffU0 g root p).getD #[]))
    sh := { sh with jobs := sh.jobs.push t }
  | .gitShow root p =>
    let some g := gitPermit? | return refusedJob sh job
    let t ← IO.asTask (prio := .dedicated) do
      return Event.app (.gitShown p (← Ideil.Project.Git.«show» g root p))
    sh := { sh with jobs := sh.jobs.push t }
  | .gitRun root args what =>
    let some g := gitPermit? | return refusedJob sh job
    let t ← IO.asTask (prio := .dedicated) do
      let (code, out) := (← Ideil.Project.Git.run g root args).getD (1, "git did not answer")
      return Event.app (.gitDone what code out)
    sh := { sh with jobs := sh.jobs.push t }
  -- a file's text for "Compare: Active File with…"
  | .readFile p =>
    let t ← IO.asTask (prio := .dedicated) do
      let text? ← try pure (some (← Ideil.Rt.IO.readFile p)) catch _ => pure none
      return Event.app (.fileRead p text?)
    sh := { sh with jobs := sh.jobs.push t }
  -- the sorry scan (a job thread; `.lake` skipped by `Tree.walk`)
  | .scanSorries root =>
    let t ← IO.asTask (prio := .dedicated) do
      let hits ← try Ideil.Project.Search.sorryHits root catch _ => pure #[]
      return Event.app (.sorriesScanned root hits)
    sh := { sh with jobs := sh.jobs.push t }
  -- the project's TeX macros (a job thread): nothing is read in a folder in restricted mode
  | .readTexMacros root stamp =>
    let t ← IO.asTask (prio := .dedicated) do
      let key := root.toString
      let trust ← try Ideil.Project.Trust.forWorkspace root catch _ => pure .restricted
      if trust == .restricted then return Event.app (.texMacrosRead key 0 (some #[]))
      let found? ← try Ideil.Project.TexMacros.load root stamp catch _ => pure (some {})
      return Event.app <| match found? with
        | some f => .texMacrosRead key f.stamp (some f.macros)
        | none => .texMacrosRead key stamp none
    sh := { sh with jobs := sh.jobs.push t }
  -- a jump's declaration
  | .findDecl root name =>
    let t ← IO.asTask (prio := .dedicated) do
      let loc? ← try Ideil.Project.Search.findDecl root name catch _ => pure none
      return Event.app (.declFound name loc?)
    sh := { sh with jobs := sh.jobs.push t }
  -- the native dialog (synchronous: the window is modal meanwhile), recent projects
  | .pickPath kind dir =>
    let r ← try pf.pickPath kind dir catch _ => pure .unsupported
    sh := { sh with prev := none, needFrame := true }
    -- a file picked with no folder open (a Finder launch) makes its project (or its
    -- folder) the workspace first, so its session is restored; the file then opens active
    if let (.file, .picked p) := (kind, r) then
      if sh.st.tree.root.toString.isEmpty then
        let abs := Path.absOf p (← IO.currentDir)
        let root ← Ideil.Project.Tree.rootOfDir (abs.parent.getD "/")
        sh := pushEvent sh (.app (.pathPicked .folder (.picked root)))
    sh := pushEvent sh (.app (.pathPicked kind r))
  -- a typed folder must exist; a file with no folder open brings its project
  | .checkPath kind p =>
    match kind with
    | .folder =>
      let ok ← try p.isDir catch _ => pure false
      sh := pushEvent sh (.app (if ok then .openPaths #[(p, true)] else .pathMissing p))
    | .file =>
      let root ← Ideil.Project.Tree.rootOfDir (p.parent.getD "/")
      sh := pushEvent sh (.app (.openPaths #[(root, true), (p, false)]))
    -- a theme file is never checked: its pick answers at once
    | .themeImport | .themeExport => pure ()
  | .recordProject _ =>
    -- the reducer already put `root` first in `recentProjects`; this writes the list
    let ok ← try Ideil.Project.Tree.writeProjects sh.st.recentProjects; pure true catch _ =>
      pure false
    sh := pushEvent sh (.app (.projectRecorded ok))
  -- the Explorer's file operations (`RunTreeOps`), through `Ideil.Rt.IO`, as tasks
  | .createFile p =>
    let t ← IO.asTask do
      let r ← try
          -- created in one step: a file made there meanwhile is never truncated
          let make : IO (Except Unit Unit) := .ok <$> Ideil.Rt.IO.createExclusive p
          discard <| Ideil.Project.Trust.writingOwn p "" none true make
          pure (true, "")
        catch e => match e with
          | .alreadyExists .. => pure (false, "it exists already")
          | _ => pure (false, toString e)
      return Event.app (.pathCreated p false r.1 r.2)
    sh := { sh with jobs := sh.jobs.push t }
  | .createDir p =>
    let t ← IO.asTask do
      let r ← try
          if ← Ideil.Rt.IO.fileExists p then pure (false, "it exists already")
          else do Ideil.Rt.IO.mkdir p; pure (true, "")
        catch e => pure (false, toString e)
      return Event.app (.pathCreated p true r.1 r.2)
    sh := { sh with jobs := sh.jobs.push t }
  | .renamePath src dst =>
    let t ← IO.asTask do
      let r ← try
          -- moved in one step only while nothing is at `dst` (a file made there meanwhile is
          -- never replaced)
          Ideil.Rt.IO.renameExclusive src dst; pure (true, "")
        catch e => match e with
          | .alreadyExists .. => pure (false, s!"{dst.fileName.getD dst.toString} exists already")
          | _ => pure (false, toString e)
      return Event.app (.pathRenamed src dst r.1 r.2)
    sh := { sh with jobs := sh.jobs.push t }
  | .deletePath p toTrash =>
    let t ← IO.asTask do
      -- to the Trash only (`Project.Tree.trash`): when that fails nothing is deleted and the
      -- user is asked; for good only when a dialog said so (`Rt.IO.removeAll`: no link followed)
      if toTrash then
        try Ideil.Project.Tree.trash p; return Event.app (.pathDeleted p true "trash")
        catch e => return Event.app (.pathTrashFailed p (toString e))
      let r ← try Ideil.Rt.IO.removeAll p; pure (true, "") catch e => pure (false, toString e)
      return Event.app (.pathDeleted p r.1 r.2)
    sh := { sh with jobs := sh.jobs.push t }
  | .saveRecent files => Ideil.Project.Tree.writeRecent files
  | .saveProjects dirs => Ideil.Project.Tree.writeProjects dirs

  -- the palette's recently used commands, written at once (tiny; before a quit)
  | .saveCommandMru keys =>
    sh := pushEvent sh (.app (.commandMruSaved (← Ideil.Project.Config.saveCommands keys)))
  -- the scratchpad history (tiny; synchronous)
  | .saveScratchHistory lines =>
    sh := pushEvent sh (.app (.scratchHistorySaved (← Ideil.Project.ScratchFile.save lines)))
  | .loadScratchHistory =>
    sh := pushEvent sh (.app (.scratchHistoryLoaded (← Ideil.Project.ScratchFile.load)))
  -- session files (synchronous: small, and the save before a quit must land)
  | .loadSession root =>
    let (sess?, n) ← try Ideil.Project.Session.loadPruned root catch _ => pure (none, 0)
    -- a session file that was not used says why
    let why ← Ideil.Project.Session.takeIgnored
    unless why.isEmpty do sh := pushEvent sh (.app (.sessionIgnored why))
    sh := pushEvent sh (.app (.sessionLoaded root sess? n))
  -- the recovery copies of a new root (read in a task: there may be many and large ones)
  | .loadBackups root =>
    unless ← recoveryOff do
      let t ← IO.asTask do
        let canon ← if root.toString.isEmpty then pure ""
          else Ideil.Project.ConfigDir.canonical root.toString
        let (items, bad) ← Ideil.Project.Recovery.loadFor canon
        return Event.app (.backupsLoaded root items bad)
      sh := { sh with jobs := sh.jobs.push t }
  | .saveSession sess =>
    let (ok, f) ← Ideil.Project.Session.save sess
    sh := pushEvent sh (.app (.sessionSaved ok f))
  -- workspace trust: a check (small reads; synchronous) and the prompt's Trust
  | .checkTrust path file readAt? =>
    let subjects ← try Ideil.Project.Trust.subjectsOf path file readAt? catch _ => pure #[]
    sh := pushEvent sh (.app (.trustChecked { path := path.toString, readAt?, subjects }))
  | .grantTrust paths =>
    -- (exactly the paths that the prompt named, and none when one of them cannot be recorded)
    let mut ok := !paths.isEmpty && paths.all TrustStore.recordable
    if ok then
      for p in paths do
        ok := (← try Ideil.Project.Trust.grantNamed p catch _ => pure false) && ok
    sh := pushEvent sh (.app (.trustGranted paths ok))
  | .revokeTrust records =>
    let mut ok := !records.isEmpty
    for r in records do
      ok := (← try Ideil.Project.Trust.revokeNamed r catch _ => pure false) && ok
    sh := pushEvent sh (.app (.trustRevoked records ok))
  | .rememberRestricted paths =>
    let mut ok := !paths.isEmpty
    for p in paths do
      ok := (← try Ideil.Project.Trust.rememberNamed p catch _ => pure false) && ok
    sh := pushEvent sh (.app (.restrictedRemembered paths ok))
  | .forgetRestricted paths =>
    let mut ok := !paths.isEmpty
    for p in paths do
      ok := (← try Ideil.Project.Trust.forgetNamed p catch _ => pure false) && ok
    sh := pushEvent sh (.app (.restrictedForgotten paths ok))
  -- web tabs, the site server, Reveal in Blueprint, the terminal's viewer
  | .webTabGo id verb => if let some go := pf.webTabGo then go id verb
  | .serveSite dir =>
    let ev ← try
        -- keyed by the project root's realpath, beside the manual's server (`serveDocs`)
        let key ← Ideil.Project.Session.canonical sh.st.bpRoot.toString
        let srv ← Ideil.Project.Serve.start dir key
        pure (Event.app (.siteServed dir (some srv.url) "" (← Ideil.Project.SiteMarks.read dir)))
      catch e => pure (Event.app (.siteServed dir none s!"{e}"))
    sh := pushEvent sh ev
  | .findNode dir name =>
    let t ← IO.asTask (prio := .dedicated) do
      let r ← try Ideil.Project.BlueprintAnchors.findNode dir name catch _ => pure none
      return Event.app (.revealFound name r)
    sh := { sh with jobs := sh.jobs.push t }
  | .findReadyPage dir =>  -- Blueprint: Ready to Prove
    let t ← IO.asTask (prio := .dedicated) do
      let r ← try Ideil.Project.BlueprintAnchors.readyPage dir catch _ => pure none
      return Event.app (.readyPageFound r)
    sh := { sh with jobs := sh.jobs.push t }
  | .viewerOpen url =>
    if (← IO.getEnv "IDEIL_VIEWER") == some "off" then  -- name the real reason
      sh := pushEvent sh (.app (.webEvent "viewerOff" 0 url))
    else if (← Ideil.Project.Viewer.available) && (← Ideil.Project.Viewer.launch url) then
      sh := pushEvent sh (.app (.webEvent "viewerOpened" 0 url))
    else sh := pushEvent sh (.app (.webEvent "unsupported" 0 url))
  | .viewerNext =>
    let t ← IO.asTask (prio := .dedicated) do
      match ← Ideil.Project.Viewer.next with
      | some l =>
        match l.splitOn "\t" with
        | k :: i :: rest =>
          return Event.app (.webEvent ("viewer-" ++ k) (i.toNat?.getD 1) ("\t".intercalate rest))
        | _ => return Event.app (.webEvent "viewer-other" 1 l)
      | none => return Event.app (.webEvent "viewerEnded" 0 "")
    sh := { sh with jobs := sh.jobs.push t }
  | .stopSite => Ideil.Project.Serve.stop (← Ideil.Project.Session.canonical sh.st.bpRoot.toString)
  | .pageDecls id dir rel page =>  -- the web toolbar's Lean
    let t ← IO.asTask (prio := .dedicated) do
      let ds ← try Ideil.Project.BlueprintAnchors.pageDecls (dir / rel) catch _ => pure #[]
      return Event.app (.webDecls id page ds)
    sh := { sh with jobs := sh.jobs.push t }
  | .findSource root rel line =>
    let t ← IO.asTask (prio := .dedicated) do
      let p? ← try Ideil.Project.BlueprintAnchors.resolveSource root rel catch _ => pure none
      return Event.app (.declFound rel (p?.map (·, line - min line 1)))
    sh := { sh with jobs := sh.jobs.push t }
  | .findOwnSource rel line =>  -- a source link of the manual: IDEiL's own source, read-only
    let t ← IO.asTask (prio := .dedicated) do
      match ← (try Ideil.Project.OwnSource.locate catch _ => pure none) with
      | none => return Event.app (.ownSourceFound rel "" none)
      | some root =>
        let p? ← try Ideil.Project.OwnSource.resolve root rel catch _ => pure none
        return Event.app (.ownSourceFound rel root.toString (p?.map (·, line - min line 1)))
    sh := { sh with jobs := sh.jobs.push t }
  -- blueprint freshness
  | .blueprintCheck root why =>
    let t ← IO.asTask (prio := .dedicated) do
      let v ← try
          -- its own trust check: the check reads the project's sources and site and its verdict
          -- starts a background build, so a restricted folder gets none (the build has its own
          -- gate too)
          if !(← Ideil.Project.Trust.forWorkspace root).permits .blueprint then
            pure (.failed (Trust.refusal .blueprint))
          else
          match ← Ideil.Project.find? root with
          | none => pure (.failed "not in a Lake project")
          | some ws =>
            match ← ws.blueprint? with
            | none => pure (.failed "no Verso blueprint")
            | some info =>
              Ideil.Project.BlueprintCache.check ws info
                (← Ideil.Project.BlueprintCache.generatorFlags ws)
        catch e => pure (BlueprintVerdict.failed s!"{e}")
      return Event.app (.blueprintChecked why v)
    sh := { sh with jobs := sh.jobs.push t }
  | .webTabEval id tag js => if let some ev := pf.webTabEval then ev id tag js
  | .autoBlueprint root =>  -- the declarations from the build, in a worker of its own
    let t ← IO.asTask (prio := .dedicated) do
      let (s, _) ← try Ideil.Project.AutoBlueprint.run root
        catch e => pure ({ ok := false, message := s!"Auto-blueprint failed: {e}", root }, #[])
      return Event.app (.autoBlueprintDone root s.ok s.message)
    sh := { sh with jobs := sh.jobs.push t }
  | .scaffold root folder? =>  -- Blueprint: Create from Code, the files written in a task
    let t ← IO.asTask do
      return match ← Ideil.Project.Scaffold.create root folder? with
        | .created d m => Event.app (.scaffoldDone root (some d) m)
        | .ask d free => Event.app (.scaffoldAsk root d free)
        | .refused m => Event.app (.scaffoldDone root none m)
    sh := { sh with jobs := sh.jobs.push t }
  | .comparatorMigrate root apply =>  -- Blueprint: Migrate Comparator Layout…, in a task
    let t ← IO.asTask do
      let (ok, lines) ← try Ideil.Project.CodeSite.migrate root apply
        catch e => pure (false, #[s!"Blueprint: the Comparator migration failed: {e}"])
      return Event.app (.comparatorMigrated root apply ok lines)
    sh := { sh with jobs := sh.jobs.push t }
  -- the generated blueprint site: generate (extract, then the generator), check, serve
  | .codeSite root force =>
    let t ← IO.asTask (prio := .dedicated) do
      try Ideil.Project.CodeSite.clearCancel root catch _ => pure ()
      -- the generator's lines about its kernel replay, as they come
      let onLine (l : String) : IO Unit := do
        if l.startsWith Ideil.Project.SiteGenerator.replayPrefix then
          pushStreamed (.app (.codeSiteProgress root l
            ((Ideil.Project.SiteGenerator.replayShort? l).getD "")))
      -- another running generation of the project: answered at once, the reducer asks again
      let gen := Ideil.Project.CodeSite.generate root force (onBusy := fun _ => pure false)
        (onLine := onLine)
      let r ← try gen
        catch e => pure { ok := false, message := s!"Blueprint: generating the site failed: {e}" }
      match r.busy? with
      | some who => return Event.app (.codeSiteBusy root who)
      | none => return Event.app (.codeSiteDone root r.ok r.refused r.message r.dir? r.short)
    sh := { sh with jobs := sh.jobs.push t }
  | .codeSiteCancel root => try Ideil.Project.CodeSite.cancel root catch _ => pure ()
  | .codeSiteCheck root =>
    let t ← IO.asTask (prio := .dedicated) do
      let verso ← try Ideil.Project.CodeSite.versoBlueprint root catch _ => pure false
      let dir? ← try Ideil.Project.CodeSite.existing? root catch _ => pure none
      let stale? ← if dir?.isNone then pure none else
        try Ideil.Project.CodeSite.check root catch e => pure (some (.checkFailed s!"{e}"))
      let challenges ← try Ideil.Project.CodeSite.challengeSources root catch _ => pure #[]
      return Event.app (.codeSiteChecked root verso dir? stale? challenges)
    sh := { sh with jobs := sh.jobs.push t }
  | .serveCodeSite root dir =>
    let ev ← try
        let key ← Ideil.Project.Session.canonical root.toString
        let srv ← Ideil.Project.Serve.start dir key
        pure (Event.app (.siteServed dir (some srv.url) "" (← Ideil.Project.SiteMarks.read dir)))
      catch e => pure (Event.app (.siteServed dir none s!"{e}"))
    sh := pushEvent sh ev
  -- the theme designer's preview: pure work, the scenes rebuilt from the job's plain data (each
  -- through `lazyPure`, so that the work runs in the task, not while the task is made)
  | .themeOwner sc size fe sp caps m key =>
    let t ← IO.asTask (prio := .dedicated) do
      let (shape, col) ← IO.lazyPure fun _ => ThemePreview.runOwner sc size fe sp caps m
      return Event.app (.themeOwner key sc shape col)
    sh := { sh with jobs := sh.jobs.push t }
  | .themeProbe ids size fe sp caps m keys =>
    let t ← IO.asTask (prio := .dedicated) do
      return Event.app
        (.themePairs keys (← IO.lazyPure fun _ => ThemePreview.runProbe ids size fe sp caps m))
    sh := { sh with jobs := sh.jobs.push t }
  | .themeMap sc size fe sp m key =>
    let t ← IO.asTask (prio := .dedicated) do
      let (mp, shape) ← IO.lazyPure fun _ => ThemePreview.runMap sc size fe sp m
      return Event.app (.themeMap key mp shape)
    sh := { sh with jobs := sh.jobs.push t }
  | .themeReach sc size fe sp nsp m key =>
    let t ← IO.asTask (prio := .dedicated) do
      return Event.app
        (.themeReach key (← IO.lazyPure fun _ => ThemePreview.runReach sc size fe sp nsp m))
    sh := { sh with jobs := sh.jobs.push t }
  -- the theme designer's recipe: the theme file's (read and reconciled: one derive) or a fit
  -- (about 150 ms), off the main thread
  | .themeRecipe sp fromFile key contrast? =>
    let t ← IO.asTask (prio := .dedicated) do
      let c? ← if fromFile then (try Ideil.Project.ThemeFile.loadContents catch _ => pure none)
        else pure none
      let (r, outside) ← IO.lazyPure fun _ =>
        Ideil.Project.ThemeFile.designerRecipe sp c? contrast?
      return Event.app (.themeRecipe key r outside)
    sh := { sh with jobs := sh.jobs.push t }
  -- a heavier designer edit: the other mode generated, the theme shown derived whole
  | .themeWork r ed light? key =>
    let t ← IO.asTask (prio := .dedicated) do
      return Event.app
        (.themeWork key (← IO.lazyPure fun _ => r.work light? ThemeEditor.takenNames ed))
    sh := { sh with jobs := sh.jobs.push t }
  -- a VS Code colour theme: read with its includes and mapped (data only), or written
  | .importTheme p =>
    let t ← IO.asTask do
      let r ← try Ideil.Project.ThemeImport.load p catch _ => pure (.error "it cannot be read")
      return match r with
        | .ok (sp, _, rep) => Event.app (.themeImported p (some (sp, rep)) "")
        | .error e => Event.app (.themeImported p none e)
    sh := { sh with jobs := sh.jobs.push t }
  | .exportTheme sp p replace =>
    let t ← IO.asTask do
      return match ← Ideil.Project.ThemeImport.save sp p replace with
        | .written m => Event.app (.themeExported true m)
        | .refused m => Event.app (.themeExported false m)
        | .ask link => Event.app (.themeExportAsk p link)
    sh := { sh with jobs := sh.jobs.push t }
  -- every scene at a reduced colour depth: pure work, the scenes rebuilt from the job's plain data
  | .themeDepth ids size sp caps m term? key =>
    let t ← IO.asTask (prio := .dedicated) do
      return Event.app
        (.themeDepth key (← IO.lazyPure fun _ => ThemeCheck.runDepth ids size sp caps m term?))
    sh := { sh with jobs := sh.jobs.push t }
  -- the Library: the page's scan, Get / Update with git's progress, Cancel, Remove
  | .libraryScan =>
    let t ← IO.asTask (prio := .dedicated) do
      return Event.app (.libraryScanned (← Ideil.Project.Library.scan))
    sh := { sh with jobs := sh.jobs.push t }
  | .libraryFetch item ref update =>
    let t ← IO.asTask (prio := .dedicated) do
      -- git's progress, at most every 100 ms and on a new phase
      let last ← IO.mkRef ("", 0, 0)
      let emit (ph : String) (p : Nat) : IO Unit := do
        let now ← IO.monoMsNow
        let (lph, lp, lt) ← last.get
        if ph != lph || (p != lp && now ≥ lt + 100) then
          last.set (ph, p, now)
          pushStreamed (.app (.libraryProgress item.id ph p))
      let (ok, msg, inst?) ← Ideil.Project.Library.fetch item ref update emit
      return Event.app (.libraryDone item.id (if update then .update else .get) ok msg inst?)
    sh := { sh with jobs := sh.jobs.push t }
  | .libraryCancel id => Ideil.Project.Library.cancel id
  | .libraryRemove id path =>
    let t ← IO.asTask (prio := .dedicated) do
      let (ok, msg) ← Ideil.Project.Library.remove id path
      return Event.app (.libraryDone id .remove ok msg)
    sh := { sh with jobs := sh.jobs.push t }
  -- Verify This Build: the check off the frame, its progress at most every 100 ms, Cancel
  | .verifyBuild run =>
    let t ← IO.asTask (prio := .dedicated) do
      let last ← IO.mkRef 0
      let emit (p : VerifyBuild.Progress) : IO Unit := do
        let now ← IO.monoMsNow
        if now ≥ (← last.get) + 100 || p.done == p.total then
          last.set now
          pushStreamed (.app (.verifyProgress run p))
      -- never throws: every failure is the report's error, so the dialog always gets an answer
      let r ← Ideil.Project.BuildVerify.job Ideil.Project.BuildVerify.locate emit
        (Ideil.Project.BuildVerify.isCancelled run)
      return Event.app (.verifyDone run r)
    sh := { sh with jobs := sh.jobs.push t }
  | .verifyCancel run => Ideil.Project.BuildVerify.cancel run
  return sh

end Ideil.UI
