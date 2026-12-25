/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.RunBlueprintFresh

/-!
# The generated blueprint site in the reducer

A project without a Verso blueprint gets a blueprint site generated from its compiled code
(`Ideil.Project.CodeSite`). These commands use it:

* **Blueprint: Open** (and Open in Web View and Open in Browser) opens it.
* **Blueprint: Open Site Generated from Code** opens it in any project, also in a project with a
  Verso blueprint. The in-process server then serves the generated site until the blueprint is
  opened again.
* Both generate the site first when there is none.
* **Blueprint: Build** generates it again from the modules whose build changed, and **Blueprint:
  Rebuild (force)** from all modules.
* **Reveal in Blueprint** finds the node of the declaration in it.
* **Build and Serve** serves the generated site in process (and first generates it when there is
  none).

When the site is generated, the message line tells what the kernel replay of the generator does
(`AppMsg.codeSiteProgress`). **Build: Cancel** stops the generation and its replay
(`AppJob.codeSiteCancel`).

The handler comes before `RunWebJump.handle`. It takes these commands only when the workspace has no
Verso blueprint. That is, no blueprint was detected, or the shell answered that the detected
blueprint is not a Verso blueprint (`AppJob.codeSiteCheck`). That check is sent one time for each
root, when no site of the detected blueprint exists.

A LaTeX blueprint (the `blueprint/` folder of leanblueprint,
`Ideil.Project.Workspace.latexBlueprint?`) is not a Verso blueprint. Its workspace takes these
commands. They first tell that IDEiL does not build it (`BlueprintState.latexMsg`, `codeSiteSay`),
also in the trust prompt of a restricted folder.

**Open**: IDEiL first asks the shell (`codeSiteCheck`).

* A site generated before is served at once (`AppJob.serveCodeSite`, the in-process server).
  `AppMsg.siteServed` opens it as for any site. When the check found it stale, it is also generated
  again in the background.
* With no site, the open waits for the generation (`AppJob.codeSite`).

**Freshness**: the site follows the build.

* When a Lake build ends and the site is shown, the shell checks the site (`codeSiteKick`). A save
  of one of the Comparator challenges of the project also causes a check. No build of the default
  targets rebuilds the challenges, and the verdict of each headline comes from its challenge.
* If the site is out of date, the pages get the blueprint banner (`RunBlueprintFresh.bannerJs`). A
  page of the site that loads during the new generation also gets it. Then the site is generated
  again. When that ends, the tabs of the site reload where they were
  (`RunBlueprintFresh.keepReloadJs`).
* The answer of a check causes a new generation in the background only when the site is shown.
* A Build or Rebuild (force) during a generation runs after it ends, also when it failed. If any of
  them was forced, the run is forced.

**Workspace trust**: the generation reads the environment of the project, which runs its code. No
site of a restricted folder is served or shown.

* In a folder that is known to be restricted, the open waits for the trust prompt
  (`CodeSiteView.afterTrust?`). `codeSiteAfterTrust` continues it from `State.trustGrantedMsg`.
* With no answer yet, the chokepoint of the shell refuses the jobs. Their refusal
  (`AppMsg.codeSiteDone` with `refused`, `AppMsg.siteServed` with the refusal) leads to the same
  prompt.
-/

namespace Ideil.UI

namespace State

/-- The project of the generated site: the workspace root. -/
def codeRoot (s : State) : System.FilePath := s.bpRoot

/-- True if the workspace has no Verso blueprint: none was detected, or the detected folder is not
one. -/
def noVersoBlueprint (s : State) : Bool :=
  !s.tree.root.toString.isEmpty &&
    (!s.blueprint.detected ||
      (s.codeSite.root == s.codeRoot.toString && s.codeSite.verso? == some false &&
        !s.blueprint.outExists))

/-- `msg`, with first what a LaTeX blueprint is to IDEiL (`BlueprintState.latexMsg`), when the
workspace has one. Then the Blueprint commands tell why they take the generated site. -/
def codeSiteSay (s : State) (msg : String) : String :=
  if s.blueprint.latex then s!"{BlueprintState.latexMsg}. {msg}" else msg

/-- True if workspace trust refuses the generated site: the Lake project is known to be restricted.
-/
def codeSiteRefused (s : State) : Bool :=
  match s.trust.lakeLevel? with
  | some t => s.trust.enabled && !allowed t (.io (.codeSite s.codeRoot false))
  | none => false

/-- The first lines of the prompt that a refused generated site opens. -/
def codeSiteWhy : Array String :=
  #["IDEiL generates this folder's blueprint site from its build,",
    "which runs the project's code,",
    "only once you trust the folder."]

/-- `s` with the view of the generated site for the current root (a new root starts again from the
start). -/
def codeView (s : State) : CodeSiteView :=
  if s.codeSite.root == s.codeRoot.toString then s.codeSite
  else { root := s.codeRoot.toString, buildSeen := s.codeSite.buildSeen }

/-- `s` with view `v`. -/
def withCode (s : State) (v : CodeSiteView) : State := { s with codeSite := v }

/-- The web tabs that show the generated site. -/
def codeSiteTabs (s : State) : Array WebTab :=
  match s.site.url? with
  | some base =>
    if s.site.dir != s.codeSite.dir || s.codeSite.dir.isEmpty then #[]
    else s.webTabs.filter (·.url.startsWith base)
  | none => #[]

/-- The banner on the tabs of the generated site. -/
def codeSiteBanner (s : State) (kind text : String) : Array Cmd :=
  s.codeSiteTabs.map fun w =>
    .io (.webTabEval w.id s!"banner-{kind}" (RunBlueprintFresh.bannerJs kind text))

/-- A refused open. It waits for the trust of the folder, and the prompt opens. On a workspace with
a LaTeX blueprint, the first line of the prompt tells that IDEiL does not build it. -/
def codeSiteTrustRefused (s : State) (o : SiteOpen) : State × Array Cmd :=
  let s := s.withCode
    { s.codeView with pending? := none, afterTrust? := some o, generating := false }
  let why := if s.blueprint.latex then BlueprintState.latexWhy ++ codeSiteWhy
    else codeSiteWhy
  match s.openTrustPrompt? why with
  | some s => (s, #[])
  | none => s.say (s.codeSiteSay (Trust.refusal .blueprint))

/-- Serves the generated site `dir`, and then opens it (`o`). -/
def serveCodeSite (s : State) (dir : String) (o : SiteOpen) : State × Array Cmd :=
  match s.site.url? with
  | some base =>
    if s.site.dir == dir then s.openSiteAt base o
    else
      ({ s with site := { s.site with pending? := some { o with serveAsked := true } },
                message := "Serving the generated blueprint…" },
        #[.io (.serveCodeSite s.codeRoot dir)])
  | none =>
    ({ s with site := { s.site with pending? := some { o with serveAsked := true } },
              message := "Serving the generated blueprint…" },
      #[.io (.serveCodeSite s.codeRoot dir)])

/-- Generates the site (with `force`, each module is read again). When a generation runs, the
request is kept (a forced request stays forced), and runs after that generation ends. -/
def generateCodeSite (s : State) (force : Bool) (msg : String) : State × Array Cmd :=
  let v := s.codeView
  if v.generating then
    let s := s.withCode { v with again := true, againForce := v.againForce || force }
    if force then
      (s.withMessage "Blueprint: Rebuild (force) runs once the running generation ends", #[.redraw])
    else (s, #[])
  else
  ((s.withCode { v with generating := true, again := false, againForce := false, genForce := force,
                        waiting? := none }).withMessage msg,
    #[.io (.codeSite s.codeRoot force), .redraw])

/-- Blueprint: Open (and its forms) on a project without a Verso blueprint. -/
def openCodeSite (s : State) (o : SiteOpen) (forced : Bool := false) : State × Array Cmd :=
  if s.codeSiteRefused then s.codeSiteTrustRefused o else
  let v := { s.codeView with forced := forced || s.codeView.forced }
  if !v.dir.isEmpty then
    let (s, cs) := s.withCode v |>.serveCodeSite v.dir o
    -- the site is shown as it is; is it up to date?
    if v.checking || v.generating then (s, cs)
    else (s.withCode { s.codeView with checking := true },
      cs.push (.io (.codeSiteCheck s.codeRoot)))
  else
    ((s.withCode { v with pending? := some o, checking := true }).withMessage
        (if s.blueprint.latex then
          s.codeSiteSay "Looking for the site generated from the compiled code…"
        else "No Verso blueprint: looking for a site generated from the compiled code…"),
      #[.io (.codeSiteCheck s.codeRoot), .redraw])

/-- `AppMsg.codeSiteChecked`. `challenges` is kept as `CodeSiteView.challengeSrcs`. -/
def codeSiteCheckedMsg (s : State) (root : System.FilePath) (verso : Bool)
    (dir? : Option System.FilePath) (stale? : Option SiteStale)
    (challenges : Array System.FilePath := #[]) : State × Array Cmd :=
  if root.toString != s.codeRoot.toString then (s, #[]) else
  -- a site another generator wrote, or one without a record, is not shown before it is generated
  -- again (`SiteStale.unserved`)
  let dir? := if stale?.any (·.unserved) then none else dir?
  let v := { s.codeView with checking := false, verso? := some verso,
                             dir := (dir?.map (·.toString)).getD
                               (if stale?.any (·.unserved) then "" else s.codeView.dir),
                             challengeSrcs := challenges.map (·.toString) }
  let s := s.withCode v
  match v.pending? with
  | some o =>
    if verso && !v.forced then
      -- a Verso blueprint after all: the usual open
      (s.withCode { v with pending? := none }).openSite o
    else if v.dir.isEmpty then
      s.generateCodeSite false (if v.forced then
          "Generating the blueprint site from the compiled code…"
        else if s.blueprint.latex then
          s.codeSiteSay "Generating a blueprint site from the compiled code…"
        else "No Verso blueprint: generating a blueprint site from the compiled code…")
    else
      let (s, cs) := (s.withCode { v with pending? := none }).serveCodeSite v.dir o
      match stale? with
      | some why =>
        let (s, c2) :=
          s.generateCodeSite false s!"Blueprint out of date ({why.text}): regenerating…"
        (s.withCode { s.codeSite with stale? := some why }, cs ++ c2)
      | none => (s, cs)
  | none =>
    -- regenerated in the background only while the site is shown (a check to learn whether the
    -- detected blueprint is a Verso one regenerates nothing nobody asked for)
    match stale?, v.dir.isEmpty, s.codeSiteTabs.isEmpty with
    | some why, false, false =>
      let (s, cs) :=
        s.generateCodeSite false s!"Blueprint out of date ({why.text}): regenerating…"
      let s := s.withCode { s.codeSite with stale? := some why }
      (s, cs ++ s.codeSiteBanner "building"
        s!"⟳ Regenerating the blueprint ({why.text}): the pages reload when it is done")
    | _, _, _ => (s, #[])

/-- How long a generation that waits for another generation waits before IDEiL asks again (ms). -/
def codeSiteRetryMs : Nat := 1000

/-- `AppMsg.codeSiteBusy`: another generation of the project runs and holds its lock. This
generation stays wanted (`generating`). IDEiL asks again every `codeSiteRetryMs` until it starts.
The message line tells for whom it waits, and how to stop the wait. -/
def codeSiteBusyMsg (s : State) (root : System.FilePath) (who : String) : State × Array Cmd :=
  if root.toString != s.codeRoot.toString || !s.codeView.generating then (s, #[]) else
  ((s.withCode { s.codeView with waiting? := some who, retryAt := s.nowMs + codeSiteRetryMs })
      |>.withMessage s!"Blueprint: waiting for another generation of this site ({who}); \
        Build: Cancel stops waiting", #[.redraw])

/-- Build: Cancel when a generation waits for another generation. The wait stops, and the generation
does not run. An open that waited for it is removed. -/
def codeSiteStopWaiting (s : State) : State × Array Cmd :=
  ((s.withCode { s.codeView with waiting? := none, generating := false, again := false,
                                 againForce := false, pending? := none }).withMessage
      "Blueprint: stopped waiting for the other generation; this site was not generated",
    #[.redraw])

/-- Build: Cancel when the site is generated. The generation stops (`AppJob.codeSiteCancel`: the
generator and its kernel replay end), and its answer says so. A Build or Rebuild (force) asked for
during that run does not run. -/
def codeSiteCancelRunning (s : State) : State × Array Cmd :=
  ((s.withCode { s.codeView with again := false, againForce := false }).withMessage
      "Blueprint: cancelling the generation of the site…",
    #[.io (.codeSiteCancel s.codeRoot), .redraw])

/-- `AppMsg.codeSiteProgress`: when the site is generated, the message line tells what the kernel
replay of the generator does (its start, each module, its end). A line whose acceptance is the
acceptance of the compiled build comes with its short form (`short`), with the qualification first.
-/
def codeSiteProgressMsg (s : State) (root : System.FilePath) (line : String)
    (short : String := "") : State × Array Cmd :=
  if root.toString != s.codeRoot.toString || !s.codeView.generating then (s, #[]) else
  let pre := "Blueprint: generating the site"
  (s.withMessageShort s!"{pre} from the compiled code; {line}"
    (if short.isEmpty then "" else s!"{pre}; {short}"), #[.redraw])

/-- `AppMsg.codeSiteDone`: the message line shows `message`, with its short form `short` (empty
means none; `State.withMessageShort`). -/
def codeSiteDoneMsg (s : State) (root : System.FilePath) (ok refused : Bool) (message : String)
    (dir? : Option System.FilePath) (short : String := "") : State × Array Cmd :=
  if root.toString != s.codeRoot.toString then (s, #[]) else
  let v := { s.codeView with generating := false, waiting? := none }
  if refused then s.withCode v |>.codeSiteTrustRefused (v.pending?.getD {}) else
  if !ok then
    let s := (s.withCode { v with pending? := none }).withMessage message
    let failed := s.codeSiteBanner "failed" s!"Blueprint generation failed: {message}"
    -- a Build or Rebuild (force) asked for while this ran still runs
    if v.again then
      let (s, cs) := s.generateCodeSite v.againForce message
      (s, cs ++ failed)
    else (s, #[.redraw] ++ failed)
  else
  let dir := (dir?.map (·.toString)).getD v.dir
  let v := { v with dir, stale? := none }
  let s := (s.withCode v).withMessageShort message short
  -- a check found it stale, or a Build or Rebuild (force) came, while this ran: once more
  if v.again then s.generateCodeSite v.againForce message else
  match v.pending? with
  | some o =>
    -- the build message (the declarations, the kernel replay) is shown once it is open
    (s.withCode { v with pending? := none, forced := false }).serveCodeSite dir
      { o with note? := some message }
  | none =>
    -- generated again in the background: the tabs that show it reload where they were, and
    -- read their page declarations again
    let tabs := s.codeSiteTabs
    let (s, decls) := (s.withCode { s.codeSite with restore := tabs.map (·.id) }).webDeclsRefresh
      (tabs.map (·.id))
    (s, #[.redraw] ++ tabs.map (fun w =>
      .io (.webTabEval w.id "keep-reload" RunBlueprintFresh.keepReloadJs)) ++ decls)

/-- Reveal in Blueprint in the generated site: the node of the declaration at the cursor. -/
def revealCodeSite (s : State) : State × Array Cmd :=
  if !(s.cur.kind matches .text) || s.cur.lang != .lean then
    s.say "Reveal in Blueprint needs a Lean declaration: put the cursor on one in a Lean file" else
  let name := s.declAtCursor
  if name.isEmpty then s.say "No declaration at the cursor" else
  let v := s.codeView
  if v.dir.isEmpty then s.say "No generated blueprint yet (Blueprint: Open)" else
  ((s.withCode { v with revealing := true }).withMessage s!"Looking for {name} in the blueprint…",
    #[.io (.findNode v.dir name)])

/-- `AppMsg.revealFound` for the generated site (`none` if the answer is not for this handler). -/
def codeSiteRevealFound? (s : State) (name : String) (loc? : Option (String × String)) :
    Option (State × Array Cmd) :=
  if !s.codeSite.revealing then none else
  let s := s.withCode { s.codeSite with revealing := false }
  some <| match loc? with
    | some l => s.openCodeSite { reveal? := some l }
    | none => s.say s!"{name} has no node in the generated blueprint"

/-- After **Trust**, a kept open of the generated site runs. -/
def codeSiteAfterTrust (s : State) : State × Array Cmd :=
  match s.codeSite.afterTrust? with
  | some o => (s.withCode { s.codeSite with afterTrust? := none }).openCodeSite o
  | none => (s, #[])

/-- True if the commands `cmds` of the reducer save one of these files of the project at `root`:

* a file that is not a Lean file (a Lean edit counts after it is built), for example a leanblueprint
  TeX file or a README;
* the Comparator challenges of the project (`CodeSiteView.challengeSrcs`). No build of the default
  targets rebuilds them, and the headlines show their statements and verdicts. -/
def savesStatementsSource (s : State) (cmds : Array Cmd) (root : String) : Bool :=
  let challenges := s.codeView.challengeSrcs
  let counts (p : String) : Bool :=
    !root.isEmpty && p.startsWith (root ++ "/") &&
      (!p.endsWith ".lean" || challenges.contains p)
  if cmds.any (· matches .saveAll) then
    s.allDocs.any fun d => d.doc.dirty && counts d.doc.path.toString
  else (cmds.any (· matches .save) && counts s.fileView.doc.path.toString) ||
    cmds.any fun | .saveAs p _ => counts p.toString | _ => false

/-- The update hook:

* A root with a detected blueprint but no site is asked if it is a Verso blueprint. This occurs one
  time, on a tick, because the blueprint mirror is applied there.
* The end of a Lake build when the generated site is shown asks if the site is stale.
* A save of a file of the project that is not a Lean file, or is one of its Comparator challenges,
  also asks. These are the sources of the informal statements and of the headline
  (`savesStatementsSource`). This uses the same debounce as the rebuild on save of a Verso blueprint
  (`BpAuto.debounceMs`).
* A generation that waits for another generation is asked again (`codeSiteRetryMs`). -/
def codeSiteKick (s : State) (e : Ideil.Term.Event) (cmds : Array Cmd := #[]) :
    State × Array Cmd := Id.run do
  let running := s.build.data.running && s.build.data.kind == .lake
  let v := s.codeView
  let mut s := s
  let mut out : Array Cmd := #[]
  if s.tree.root.toString.isEmpty then return (s, out)
  -- is the detected blueprint a Verso one?
  if e matches .tick _ && s.blueprint.detected && !s.blueprint.outExists && v.verso?.isNone &&
      !v.checking && s.codeSite.root != s.codeRoot.toString then
    s := s.withCode { v with checking := true }
    out := out.push (.io (.codeSiteCheck s.codeRoot))
  let v := s.codeView
  if v.buildSeen && !running && !v.dir.isEmpty && !v.checking && !v.generating &&
      !s.codeSiteTabs.isEmpty then
    s := s.withCode { v with checking := true }
    out := out.push (.io (.codeSiteCheck s.codeRoot))
  if s.codeSite.buildSeen != running then
    s := s.withCode { s.codeView with buildSeen := running }
  -- a saved statements source while the site is shown: checked once the saves settle
  let v := s.codeView
  if !v.dir.isEmpty && !s.codeSiteTabs.isEmpty && s.savesStatementsSource cmds s.codeRoot.toString
  then
    s := s.withCode { v with saveCheckAt? := some (s.nowMs + BpAuto.debounceMs) }
  if e matches .tick _ then
    let v := s.codeView
    if let some t := v.saveCheckAt? then
      if s.nowMs ≥ t && !v.checking && !v.generating then
        s := s.withCode { v with saveCheckAt? := none, checking := true }
        out := out.push (.io (.codeSiteCheck s.codeRoot))
    -- a generation waiting for another one: asked again (one request at a time)
    let v := s.codeView
    if v.generating && v.waiting?.isSome && s.nowMs ≥ v.retryAt then
      s := s.withCode { v with waiting? := none }
      out := out.push (.io (.codeSite s.codeRoot v.genForce))
  -- a tab reloaded after a generation: back to where it was; a page of a stale site loaded while
  -- it is generated again: the banner says so
  if let .app (.webEvent "done" id _) := e then
    if s.codeSite.restore.contains id then
      s := s.withCode { s.codeSite with restore := s.codeSite.restore.filter (· != id) }
      out := out.push (.io (.webTabEval id "restore-scroll" RunBlueprintFresh.restoreJs))
    else if let some why := s.codeSite.stale? then
      if s.codeSite.generating && s.codeSiteTabs.any (·.id == id) then
        out := out.push (.io (.webTabEval id "banner-building" (RunBlueprintFresh.bannerJs
          "building"
          s!"⟳ Regenerating the blueprint ({why.text}): the pages reload when it is done")))
  return (s, out)

end State

namespace RunCodeSite

/-- Blueprint: Open, Open in Web View, Open in Browser, Build, Rebuild (force), Build and Serve and
Reveal, on a project without a Verso blueprint. Otherwise the value is `none`, and the handlers of
the Verso blueprint take these commands. -/
def handle (c : Command) (s : State) : Option (State × Array Cmd) :=
  if c == .buildCancel && s.codeView.waiting?.isSome then some s.codeSiteStopWaiting else
  -- a running generation is cancelled unless a Lake build runs, which Build: Cancel stops first
  if c == .buildCancel && s.codeView.generating && !s.build.data.running then
    some s.codeSiteCancelRunning else
  if c == .blueprintCodeSite then
    some <| if s.tree.root.toString.isEmpty then
        s.say "The generated blueprint needs an open folder"
      else s.openCodeSite {} (forced := true)
  else
  if !s.noVersoBlueprint then none else
  match c with
  | .blueprintOpen | .blueprintOpenWeb => some (s.openCodeSite {})
  | .blueprintOpenBrowser => some (s.openCodeSite { browser := true })
  -- Build and Serve: the generated site, generated first when there is none, served in process
  | .blueprintServe => some (s.openCodeSite { serveOnly := true })
  | .blueprintBuild =>
    some <| if s.codeSiteRefused then s.codeSiteTrustRefused { serveOnly := true } else
      s.generateCodeSite false
        (s.codeSiteSay "Generating the blueprint site from the compiled code…")
  | .blueprintRebuildForce =>
    some <| if s.codeSiteRefused then s.codeSiteTrustRefused { serveOnly := true } else
      s.generateCodeSite true (s.codeSiteSay "Generating the blueprint site from every module…")
  | .blueprintReveal => some s.revealCodeSite
  | _ => none

end RunCodeSite

end Ideil.UI
