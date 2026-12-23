/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.App
import LeanTests.PixelHitPath
import LeanTests.WorkspaceTrust
import LeanTests.Support.Check
import LeanTests.Support.TempDir
import LeanTests.Support.Events
import LeanTests.Support.Fixtures
import LeanTests.Support.Mouse
import Ideil.UI.Panel

/-!
# The trust prompt and the restricted-mode banner

Run from `LeanTests/Gui.lean`'s `main`:

1. **the site refusal in the model**: `allowed .restricted` refuses serving a folder's site
   (`AppJob.serveSite`), its refused answer is the refusal, and IDEiL's own manual is served in
   any mode;
2. **the checks**: with trust off nothing is asked; with trust on a new root and a new active
   Lean file are checked, once each;
3. **the prompt**: a restricted answer opens it, naming the subject and its kind (the message line
   asks too); **Stay restricted** writes nothing and is not asked again in the session; **Trust**
   records exactly the subjects, and its answer re-runs the engine's start path (`docSwitched`),
   asks for git status and checks again; the place behind a link that leads out of the project is
   named alone, and it is asked about again when the engine reports a trusted document restricted;
4. **the banner**: its row while restricted (both front ends' layouts, the pixel band under the
   title bar), **Trust…** and `×` by mouse, in cells and through the GUI's hit map;
5. **the site entry points** in restricted mode: Blueprint: Open, Open in Browser, Reveal, Build
   and Serve and the terminal's viewer serve nothing and open the prompt, which leads to the site
   after **Trust**; the shell's refusal of a serve leads there too;
6. **with the real store**: a project of the recent list has no trust record and prompts on its
   next open (the record is written only by **Trust**); the shell refuses to serve a restricted
   folder's site and serves a trusted one's.

The same flows in the real app, answered by mouse, are the `trust` flow of `tests/gui/app-flows.sh`.
-/

namespace LeanTests.TrustPrompt

open LeanTests.Support (Check withTempDir evs cmd hasJob frame keys)
open LeanTests.Support.Mouse (press)
open LeanTests.WorkspaceTrust (withMode markerProject)
open Ideil.Core Ideil.Term Ideil.UI

/-! ## 1. The site refusal in the model -/

/-- `allowed` over serving a site and the manual. -/
def model (check : Check) : IO Unit := do
  let site : AppJob := .serveSite "/w/_out/site/html-multi"
  check "allowed: restricted mode serves no site of the folder"
    (!allowed .restricted (.io site) && allowed .trusted (.io site) &&
      allowed .unchecked (.io site)) s!"{repr site.effect}"
  check "allowed: IDEiL's own manual is served in restricted mode"
    (allowed .restricted (.io .serveDocs)) ""
  check "refusedAnswer: a refused serve answers with the refusal at once"
    (site.refusedAnswer == some (.siteServed "/w/_out/site/html-multi" none
      (Trust.refusal .site))) ""
  check "the prompt's jobs run nothing of the folder's"
    (allowed .restricted (.io (.checkTrust "/w" false)) &&
      allowed .restricted (.io (.grantTrust #["/w"]))) ""

/-! ## 2–4. Checks, prompt, banner -/

/-- A restricted Lake project subject at `p`. -/
def lakeSubject (p : String) (level : Trust := .restricted) : TrustSubject :=
  { path := p, kind := .lakeRoot, level }

/-- The GUI state on `/w/proj/A.lean`, root `/w/proj`, git on, trust `on`. -/
def base (on : Bool := true) : State :=
  let d : EditorDoc :=
    ({ doc := { path := "/w/proj/A.lean" }, buf := Buffer.ofString "def a := 1\n" } :
      EditorDoc).withLang
  let s := LeanTests.Support.guiDocs #[d] (tree := FileTree.ofRoot "/w/proj" "/")
  { s with trust := { enabled := on }, git := { enabled := true } }

/-- The state after the root's answer: `/w/proj` a restricted Lake project. -/
def answered (s : State) : State × Array Cmd :=
  evs s [.app (.trustChecked { path := "/w/proj", subjects := #[lakeSubject "/w/proj"] }),
    .app (.trustChecked { path := "/w/proj/A.lean", subjects := #[lakeSubject "/w/proj"] })]

/-- The cell of dialog button `label` of `s`'s dialog (`(0, 0)`: none). -/
def buttonCell (s : State) (label : String) : Nat × Nat :=
  match s.dialog? with
  | some d =>
    let rc := d.rect s.cols s.rows
    match (d.buttonCells rc).find? fun (i, _, _) => (d.buttons[i]?.map (·.1)) == some label with
    | some (_, x, _) => (x + 1, Dialog.buttonRow rc)
    | none => (0, 0)
  | none => (0, 0)

/-- Press the dialog button `label` of `s`. -/
def pressButton (s : State) (label : String) : State × Array Cmd :=
  let (c, r) := buttonCell s label
  evs s [press c r]

/-- The checks, the prompt and its two answers, the banner's controls. -/
def reducer (check : Check) : IO Unit := do
  -- trust off: nothing is asked, no banner
  let (off, cs) := evs (base false) [.focus false]
  check "kick, trust off: no check, no banner"
    (!hasJob cs (· matches .checkTrust ..) && (layout off).banner.isEmpty) ""
  -- trust on: the root and the active Lean file, once each
  let (s, cs) := evs (base) [.focus false]
  let (_, cs2) := evs s [.focus false]
  check "kick: the root and the active Lean file are checked, once"
    (hasJob cs (· == .checkTrust "/w/proj" false) &&
     hasJob cs (· == .checkTrust "/w/proj/A.lean" true) && !hasJob cs2 (· matches .checkTrust ..))
    s!"{repr cs}"
  -- a restricted answer: the prompt, naming the subject; the banner row
  let (s, _) := answered s
  let d? := s.dialog?
  check "prompt: opens on a restricted answer, names the Lake project, Stay restricted selected"
    (match d? with
     | some d => d.title == TrustPrompt.title &&
       d.body.any (·.contains "Lake project: /w/proj") &&
       d.body.any (·.contains "can run code when IDEiL checks it") &&
       (d.buttons.map (·.1)) == #["Trust", "Stay restricted"] && d.sel == 1
     | none => false) s!"{repr d?}"
  check "prompt: the message line asks too (the terminal UI's question)"
    (s.message.startsWith "Trust proj?") s.message
  let l := layout s
  check "banner: its row under the command bar while restricted"
    (!l.banner.isEmpty && l.banner.y == l.commandBar.y + 1 && l.banner.w == s.cols &&
     l.tabBar.y == l.banner.y + 1) s!"{repr l.banner}"
  -- Stay restricted: nothing written, not asked again
  let (s1, cs) := pressButton s "Stay restricted"
  let (s1, cs2) := evs s1 [.focus false, .focus false]
  check "Stay restricted: the prompt closes, nothing is recorded, no prompt again this session"
    (s1.dialog?.isNone && !hasJob (cs ++ cs2) (· matches .grantTrust ..) &&
     s1.trust.asked == #["/w/proj"]) s!"{repr s1.trust.asked}"
  let row := (frame s1).cells.getD (layout s1).banner.y #[]
  let text := String.ofList (row.map (·.ch)).toList
  check "banner: the notice names the folder; Trust… and × at the right"
    (text.contains "Restricted mode: Lean, Lake, Git and the blueprint site are off for proj" &&
     text.contains "Trust…" && text.contains "×") text
  -- the banner's Trust… opens the prompt again
  let lb := (layout s1).banner
  let (tx, _, cx) := Banner.cols lb
  let (s2, _) := evs s1 [press (tx + 1) lb.y]
  check "banner: Trust… opens the prompt" (s2.dialog?.isSome) ""
  -- Trust: exactly the subject is recorded
  let (s3, cs) := pressButton s2 "Trust"
  check "Trust: the prompt closes and the shell records exactly the subject"
    (s3.dialog?.isNone && hasJob cs (· == .grantTrust #["/w/proj"])) s!"{repr cs}"
  -- its answer: the engine's start path again, git status, the checks again (the first status
  -- answered, as the shell would have)
  let s3 := { s3 with git := { s3.git with pending := none } }
  let (s4, cs) := evs s3 [.app (.trustGranted #["/w/proj"] true)]
  check "Trust answered: docSwitched, a git status, the root and file checked again"
    (cs.contains .docSwitched && hasJob cs (· matches .gitStatus ..) &&
     hasJob cs (· == .checkTrust "/w/proj" false) &&
     hasJob cs (· == .checkTrust "/w/proj/A.lean" true)) s!"{repr cs}"
  let (s4, _) := evs s4 [.app (.trustChecked
    { path := "/w/proj", subjects := #[lakeSubject "/w/proj" .trusted] }),
    .app (.trustChecked
      { path := "/w/proj/A.lean", subjects := #[lakeSubject "/w/proj" .trusted] })]
  check "trusted: no banner, no prompt" ((layout s4).banner.isEmpty && s4.dialog?.isNone) ""
  let (s5, _) := evs s4 [.app (.trustGranted #["/w/proj"] false)]
  check "Trust not recorded (no trust file): said, nothing else"
    (s5.message.contains "Could not record the trust") s5.message
  -- × closes the banner for the session
  let (s6, _) := evs s1 [press cx lb.y]
  check "banner: × closes it (the rows move back up); no prompt"
    ((layout s6).banner.isEmpty && s6.dialog?.isNone && (layout s6).tabBar.y == lb.y) ""
  let (s7, _) := cmd s6 .trustManage
  check "Workspace: Manage Trust… asks again after the banner closed" (s7.dialog?.isSome) ""
  -- Esc is Stay restricted
  let (s8, cs) := keys s [.esc]
  check "trust prompt: Esc chooses Stay restricted"
      (s8.dialog?.isNone && !hasJob cs (· matches .grantTrust ..)) ""
  -- another surface asks for its own folder: Trust records exactly that one
  let lib : TrustSubject := { path := "/lib/book", kind := .lakeRoot, level := .restricted }
  let (s10, cs) := pressButton (s1.openTrustPromptFor #[lib]) "Trust"
  check "openTrustPromptFor: the prompt for any subjects; Trust records exactly them"
    (s10.dialog?.isNone && hasJob cs (· == .grantTrust #["/lib/book"]) &&
     s10.trust.asked.contains "/lib/book") s!"{repr cs}"
  -- trust off: Manage Trust says so
  let (s9, _) := cmd (base false) .trustManage
  check "Manage Trust, trust off: says everything runs" (s9.message.contains "trust is off") ""

/-- The place behind a link that leads out of the project: the prompt names it alone, the Lake
commands wait for it, and a link that moves is asked about again. -/
def linkedPlace (check : Check) : IO Unit := do
  let (s, _) := evs (base) [.focus false]
  let answer (path : String) (more : Array TrustSubject) : Event :=
    .app (.trustChecked { path, subjects := #[lakeSubject "/w/proj" .trusted] ++ more })
  let place (kind : TrustSubjectKind) (p : String) : TrustSubject :=
    { path := p, kind, level := .restricted }
  for (kind, words) in [(TrustSubjectKind.linkedFolder, "Folder behind a link: /w/shared"),
      (.linkedProject, "Lake project behind a link: /w/shared")] do
    let (s, _) := evs s [answer "/w/proj" #[],
      answer "/w/proj/A.lean" #[place kind "/w/shared"]]
    let body := (s.dialog?.map (·.body)).getD #[]
    check s!"linked place: the prompt names it and not the trusted project: {words}"
      (body.any (·.contains words) && !body.any (·.contains "/w/proj")) s!"{body}"
    let (_, cs) := pressButton s "Trust"
    check s!"linked place: Trust records it alone: {words}"
      (hasJob cs (· == .grantTrust #["/w/shared"])) s!"{repr cs}"
    let (r, _) := evs s [answer "/w/proj" #[place kind "/w/shared"]]
    check s!"linked place: a project behind a restricted link is restricted for Lake: {words}"
      (r.trust.lakeLevel? == some .restricted) s!"{repr r.trust.lakeLevel?}"
  -- the active document was trusted, and the engine reports it restricted
  let (s, _) := evs s [answer "/w/proj" #[], answer "/w/proj/A.lean" #[]]
  let report (s : State) (run : EngineRun) (path : String := "/w/proj/A.lean") : Bool :=
    let s := s.applyEngineUpdate { path := some path, engineRun := some run }
    hasJob (evs s [.focus false]).2 (· == .checkTrust "/w/proj/A.lean" true)
  check "linked place: a trusted document that the engine refuses is asked about again"
    (report s .restricted && !report s .ready && !report s .restricted "/w/proj/B.lean") ""
  -- the answer to that check: the banner alone, and the prompt when the user asks for it
  let moved := s.applyEngineUpdate { path := some "/w/proj/A.lean", engineRun := some .restricted }
  let (moved, _) := evs moved [.focus false,
    answer "/w/proj/A.lean" #[place .linkedFolder "/w/shared"]]
  check "linked place: a refusal by the engine shows the banner and opens no prompt by itself"
    (moved.dialog?.isNone && moved.trust.bannerShown && moved.trust.toAsk.isEmpty)
    s!"{moved.dialog?.isSome} {repr moved.trust.bannerSubjects}"
  let prompts (s : State) : Bool := s.dialog?.any (·.body.any (·.contains "/w/shared"))
  let (again, _) := cmd moved .restartEngine
  let (again, _) := evs again [.focus false]
  check "linked place: Restart Engine opens the prompt for the new place" (prompts again) ""
  let (managed, _) := cmd moved .trustManage
  check "linked place: Manage Trust opens the prompt for the new place" (prompts managed) ""
  let (r, _) := evs s [.app (.trustChecked
    { path := "/w/proj/A.lean", subjects := #[place .linkedFolder "/w/shared"] })]
  check "linked place: a document that is known to be restricted is not asked about again"
    (!report r .restricted) ""
  -- the text of the document comes from another place now: the file was read again
  let there : System.FilePath := "/w/shared/A.lean"
  let placed (s : State) : State :=
    { s with docs := s.docs.modify s.active fun d =>
        { d with doc := { d.doc with readAt := some there } } }
  let (n, cs) := evs (placed s) [.focus false]
  check "text place: a new place of the text of a trusted document is asked about"
    (hasJob cs (· == .checkTrust "/w/proj/A.lean" true there)) s!"{repr cs}"
  check "text place: the same place is not asked about twice"
    (!hasJob (evs n [.focus false]).2 (· matches .checkTrust ..)) ""
  let (old, _) := evs n [answer "/w/proj/A.lean" #[place .linkedProject "/w/old"]]
  check "text place: an answer for the place before does not count"
    (!old.trust.bannerShown) s!"{repr old.trust.bannerSubjects}"
  let (n, _) := evs n [.app (.trustChecked
    { path := "/w/proj/A.lean", readAt? := there,
      subjects := #[lakeSubject "/w/proj" .trusted, place .linkedFolder "/w/shared"] })]
  check "text place: a place without trust shows the banner and opens no prompt by itself"
    (n.dialog?.isNone && n.trust.bannerShown &&
      n.trust.bannerSubjects.any (·.path == "/w/shared")) s!"{repr n.trust.bannerSubjects}"
  check "text place: Restart Engine opens the prompt for it"
    (prompts (evs (cmd n .restartEngine).1 [.focus false]).1) ""

/-- The banner in pixels: the band under the title bar, its controls through the hit map. -/
def pixels (check : Check) : IO Unit := do
  let s0 := PixelHitPath.scene 1280 800 #["/w/proj/A.lean"]
  let s0 := { s0 with tree := FileTree.ofRoot "/w/proj" "/", trust := { enabled := true } }
  let (s, _) := answered (PixelHitPath.settle (evs s0 [.focus false]).1)
  let (s, _) := pressButton s "Stay restricted"
  let s := PixelHitPath.settle s
  let l := layout s
  let ok := match l.px with
    | some p => p.banner == ⟨0, VsM.titleH, p.window.w, VsM.bannerH⟩ &&
      p.editor.y == VsM.titleH + VsM.bannerH
    | none => false
  check "pixel banner: 26 points under the title bar, the cards below it" ok
    s!"{repr (l.px.map (·.banner))}"
  let h := VM.Hit.Map.of s
  let hit (name : String) : Option (Nat × Nat) := (h.find? name).bind fun r =>
    h.cellAt? (r.x + r.w / 2) (r.y + r.h / 2)
  let (tx, _, cx) := Banner.cols l.banner
  check "pixel banner: Trust… and × stand for their cells of the banner row"
    (hit "banner.trust" == some (tx, l.banner.y) && hit "banner.close" == some (cx, l.banner.y))
    s!"{hit "banner.trust"} {hit "banner.close"}"
  let opsOk := (PxTrust.ops s l).any fun
    | .text _ _ t _ _ _ _ => t.startsWith "Restricted"
    | _ => false
  check "pixel banner: drawn with its notice" opsOk ""
  match hit "banner.trust" with
  | some (c, r) =>
    let (s2, _) := evs s [press c r]
    check "pixel banner: a press on Trust… opens the prompt" s2.dialog?.isSome ""
  | none => check "pixel banner: a press on Trust… opens the prompt" false "no target"

/-! ## 5. The site entry points -/

/-- `base` with a built blueprint and the root's answer (restricted unless `level` says). -/
def withSite (s : State) : State :=
  { s with blueprint := { detected := true, outDir := "/w/proj/_out/site/html-multi",
                          outExists := true } }

/-- No site is served or shown in restricted mode; each entry point opens the prompt and the open
waits for Trust. -/
def site (check : Check) : IO Unit := do
  let (s, _) := answered (withSite (evs (base) [.focus false]).1)
  let (s, _) := keys s [.esc]  -- the first prompt answered: Stay restricted
  let served (cs : Array Cmd) := hasJob cs fun
    | .serveSite .. | .viewerOpen .. | .blueprintCheck .. => true | _ => false
  let opened (cs : Array Cmd) := cs.any (· matches .openUrl _)
  let entry (name : String) (r : State × Array Cmd) (reveal : Bool := false) : IO Unit := do
    let (s', cs) := r
    check s!"site entry point, restricted: nothing served or shown, the prompt instead ({name})"
      (!served cs && !opened cs && s'.webTabs.isEmpty &&
       (s'.dialog?.any (·.body.extract 0 2 == State.siteWhy)) &&
       (s'.site.afterTrust?.any (·.reveal?.isSome == reveal)))
      s!"{repr cs} {repr s'.site.afterTrust?}"
  entry "Blueprint: Open" (cmd s .blueprintOpen)
  entry "Blueprint: Open in Browser" (cmd s .blueprintOpenBrowser)
  entry "Build and Serve" (cmd s .blueprintServe)
  entry "Reveal in Blueprint" (evs s [.app (.revealFound "a" (some ("A.html", "a")))]) true
  entry "Ready to Prove" (evs s [.app (.readyPageFound (some "ready.html"))]) true
  entry "the terminal's viewer" (cmd { s with isGui := false } .blueprintOpen)
  -- Trust from that prompt: the site is served and shown
  let (s1, _) := cmd s .blueprintOpen
  let (s2, cs) := pressButton s1 "Trust"
  let (_, cs2) := evs s2 [.app (.trustGranted #["/w/proj"] true)]
  check "site after Trust: the kept open serves the site"
    (hasJob cs (· matches .grantTrust ..) && hasJob cs2 (· matches .serveSite ..)) s!"{repr cs2}"
  -- the shell's refusal (the root's answer not in yet) leads to the prompt too
  let (t, _) := evs (withSite (base)) [.focus false]
  let (t, cs) := cmd t .blueprintOpen
  let (t, _) := evs t [.app (.siteServed "/w/proj/_out/site/html-multi" none (Trust.refusal .site))]
  let (t, _) := answered t
  check "a refused serve: the open waits, the prompt opens with the answer"
    (hasJob cs (· matches .serveSite ..) && t.site.afterTrust?.isSome && t.dialog?.isSome &&
     t.webTabs.isEmpty) s!"{repr t.site}"
  -- IDEiL's own manual is not the folder's site
  let (_, cs) := cmd s .helpDocs
  check "Help: Documentation in restricted mode: the manual is served"
    (hasJob cs (· matches .serveDocs)) s!"{repr cs}"

/-! ## 6. With the real store -/

/-- The events of the jobs in `cs` run by the shell (`runJob`) under trust file `f`. -/
def runJobs (f : System.FilePath) (cs : Array Cmd) : IO (Array Event) :=
  withMode (.store (some f)) do
    let mut sh : Shell := { st := {} }
    for c in cs do
      if let .io j := c then sh ← runJob {} sh j
    let mut out := #[]
    for t in sh.jobs do
      if let .ok e ← IO.wait t then out := out.push e
    return out

/-- A recent project prompts on its next open and has no record before the answer; the shell's
site server refuses a restricted folder and serves a trusted one. -/
def store (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let file ← markerProject (tmp / "proj") (tmp / "marks")
  let proj := tmp / "proj"
  let f := tmp / "trust"
  IO.FS.writeFile f ""
  let s : State := { docs := #[{}], cols := 120, rows := 30, recentProjects := #[proj],
                     trust := { enabled := true } }
  let s := (s.openRecentPick).1
  let (s, cs) := keys s [.enter]
  check "recent project: its open asks for its subjects"
    (hasJob cs (· == .checkTrust proj false)) s!"{repr cs}"
  let es ← runJobs f cs
  let (s, _) := evs s es.toList
  check "recent project: prompts on its next open, naming the Lake project"
    (s.dialog?.any (·.body.any (·.contains s!"Lake project: {proj}"))) s!"{repr s.dialog?}"
  check "recent project: no trust record before the answer"
    ((← IO.FS.readFile f).isEmpty) (← IO.FS.readFile f)
  let (c, r) := buttonCell s "Trust"
  let (s, cs) := evs s [press c r]
  let es ← runJobs f cs
  let (_, cs2) := evs s es.toList
  check "Trust: the record is the Lake project's canonical path; the engine starts again"
    ((← IO.FS.readFile f) == s!"{proj}\n" && cs2.contains .docSwitched) (← IO.FS.readFile f)
  -- a loose Lean file is its own subject
  let loose := tmp / "loose.lean"
  IO.FS.writeFile loose "def x := 1\n"
  let subs ← withMode (.store (some f)) (Ideil.Project.Trust.subjectsOf loose true)
  check "subjects: a loose Lean file is its own subject; a trusted project's file is trusted"
    (subs.map (·.kind) == #[.file] && subs.map (·.level) == #[.restricted] &&
     (← withMode (.store (some f)) (Ideil.Project.Trust.subjectsOf file true)).map (·.level) ==
       #[.trusted]) s!"{repr subs}"
  -- the shell's site server
  let out := proj / "_out" / "site" / "html-multi"
  IO.FS.createDirAll out
  IO.FS.writeFile (out / "index.html") "<p>site</p>\n"
  let g := tmp / "trust-empty"
  IO.FS.writeFile g ""
  let refused ← runJobs g #[.io (.serveSite out)]
  check "runJob, restricted: the site is not served (the refusal, no server)"
    (refused == #[.app (.siteServed out none (Trust.refusal .site))]) s!"{repr refused}"
  let ok ← runJobs f #[.io (.serveSite out)]
  check "runJob, trusted: the site is served, with what its record says of its marks"
    (match ok with
      | #[.app (.siteServed _ (some u) _ m)] =>
        u.startsWith "http://" && m == .unknown "it has no Project Stats page"
      | _ => false)
    s!"{repr ok}"
  -- the site's own record read from its Project Stats page when it is served
  IO.FS.createDirAll (out / "Project-Stats")
  IO.FS.writeFile (out / "Project-Stats" / "index.html")
    "<div class=\"bp_project_stats\" data-bp-schema-version=\"11\"></div>\n"
  let two ← runJobs f #[.io (.serveSite out)]
  IO.FS.writeFile (out / "Project-Stats" / "index.html")
    "<div class=\"bp_project_stats\" data-bp-schema-version=\"8\"></div>\n"
  let seven ← runJobs f #[.io (.serveSite out)]
  check "runJob, trusted: a site's Project Stats page of schema 11 is the shipped generator's, \
      one of the earlier schema 8 is not known"
    ((match two with | #[.app (.siteServed _ (some _) _ m)] => m == .twoChecker | _ => false) &&
      (match seven with
        | #[.app (.siteServed _ (some _) _ (.unknown why))] => (why.splitOn "schema 8").length > 1
        | _ => false))
    s!"{repr two} {repr seven}"
  discard <| runJobs f #[.io .stopSite]

/-- The body names what runs after **Trust**: the three `afterTrust` lines follow the line about
the authors, in order, for a folder subject and for a file subject, and no line but a subject's
is longer than the dialog fits (58 characters). -/
def afterTrustLines (check : Check) : IO Unit := do
  let authors := "Trust it only if you trust the authors."
  let folder := lakeSubject "/w/proj"
  let file : TrustSubject := { path := "/w/proj/A.lean", kind := .file, level := .restricted }
  for (what, ts) in [("a folder", #[folder]), ("a file", #[file])] do
    let b := TrustPrompt.body ts
    let i := (b.findIdx? (· == authors)).getD b.size
    check s!"the prompt's body for {what}: the three lines of what runs after Trust, in order"
      (TrustPrompt.afterTrust.size == 3 && b.extract (i + 1) (i + 4) == TrustPrompt.afterTrust &&
        TrustPrompt.afterTrust[0]!.startsWith "After Trust") s!"{b}"
    let long := b.filter fun l => !l.startsWith "  " && l.length > 58
    check s!"the prompt's body for {what}: no line but a subject's is over 58 characters"
      long.isEmpty s!"{long}"

/-- Every check of the module. -/
def run (check : Check) : IO Unit := do
  model check
  afterTrustLines check
  reducer check
  linkedPlace check
  pixels check
  site check
  store check

end LeanTests.TrustPrompt
