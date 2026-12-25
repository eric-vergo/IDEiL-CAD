/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.RunWebJump
import Ideil.UI.RunMenu
import Ideil.Core.Path
import Ideil.UI.ComparatorText

/-!
# Blueprint freshness in the reducer

IDEiL compares the site that Blueprint: Open shows with its sources (`AppJob.blueprintCheck`, the
fingerprint of `Ideil/Project/BlueprintCache.lean`). The design is in `docs/design/site-server.md`.

**Open** (`openSite`, for each way the site opens) serves and shows the existing site at once, and
asks for a check (`CheckWhy.opened`):

* `fresh`: nothing else occurs (no `vbp`, no `lake`).
* `stale`: the status item says `stale: Cayley, Main`. The page gets a small banner, which the
  viewer injects (`bannerJs`), not the site. A **background rebuild** starts, with no Build panel
  pop-up.
* `missing`: Blueprint: Open builds first.

**Build end** (`BlueprintUpdate.finished?`, one time for each run):

* Exit 0 gives `fresh`. Each blueprint web tab whose page changed reloads, and keeps its page and
  scroll position. The bridge compares the page hashes of the site before and after. `keepReloadJs`
  stores `scrollX/Y` in the `sessionStorage` of the page, and `restoreJs` puts them back on its next
  `done`. Unchanged pages stay as they are.
* A failure keeps the old site, with `rebuild failed (exit N)`. When the generator refused the
  Comparator files of the project (`ComparatorText.refused`), the message line names the broken
  rule. For the single-challenge layout, it also names the migration command of the fork.
* Build: Cancel makes the site stale again, and removes the queue (as Build: Cancel does for any
  build).

**Rebuild on save** (`blueprintAutoRebuild`, on by default, see Blueprint: Toggle Rebuild on Save):

* A save of a `.lean` or Lake file when the site is served schedules a check 2 s later
  (`BpAuto.noteSave`). Each save starts the debounce again. A stale result causes a rebuild.
* Saves during a build put one check in the queue for its end (`BpAuto.tick`, `buildEnded`). Builds
  never overlap.

**Blueprint: Build** goes through the bridge, which skips `vbp` when the fingerprint matches.
**Blueprint: Rebuild (force)** (`BlueprintOp.buildForce`) always builds (it goes in the queue when a
build runs).

The status item is `Chrome.blueprintItem` + `BlueprintState.freshLabel`. When the site is stale or a
build runs, a click on it opens its menu (`bpStatusMenu`). The menu has the stale chapters, Rebuild
Now, Rebuild (force), Cancel Build, Open, and the rebuild-on-save switch.
-/

namespace Ideil.UI

open Ideil.Core Ideil.Term

namespace RunBlueprintFresh

/-- A JavaScript string literal of `s`. -/
def jsStr (s : String) : String := Id.run do
  let mut out := "\""
  for c in s.toList do
    out := match c with
      | '"' => out ++ "\\\"" | '\\' => out ++ "\\\\" | '\n' => out ++ "\\n" | '\r' => out ++ "\\r"
      | '<' => out ++ "\\u003c"
      | c => out.push c
  return out ++ "\""

/-- The id of the banner element (also what a test looks for in a page). -/
def bannerId : String := "ideil-bp-banner"

/-- The freshness banner: a small fixed pill at the bottom right of the page (`kind` is `stale`,
`building`, `failed` or `unknown`). If the banner is there, this replaces it. A click on it hides it
until the next load. -/
def bannerJs (kind text : String) : String :=
  "(function(){var d=document,b=d.getElementById('" ++ bannerId ++ "');" ++
  "if(!b){b=d.createElement('div');b.id='" ++ bannerId ++ "';b.setAttribute('role','status');" ++
  "b.title=" ++ jsStr (if kind == "unknown" then
    "IDEiL: no check has said whether the blueprint is up to date" else
    "IDEiL: the blueprint is older than its sources") ++ ";" ++
  "b.onclick=function(){b.remove()};d.documentElement.appendChild(b)}" ++
  "b.dataset.kind=" ++ jsStr kind ++ ";b.textContent=" ++ jsStr text ++ ";" ++
  "b.style.cssText='position:fixed;right:14px;bottom:12px;z-index:2147483646;max-width:46ch;" ++
  "padding:4px 10px;border-radius:11px;font:12px \
    -apple-system,system-ui,sans-serif;cursor:default;" ++
  "box-shadow:0 1px 6px rgba(0,0,0,.28);background:'+(" ++ jsStr kind ++
    "==='failed'?'#5a1d1d':'#3a3d41')+';color:#f0f0f0;opacity:.92'" ++
  ";return 1})()"

/-- Removes the banner. -/
def bannerOffJs : String :=
  "(function(){var b=document.getElementById('" ++ bannerId ++ "');if(b)b.remove();return 1})()"

/-- Reloads the page, and keeps its place. Its URL (with the anchor) and scroll position go in the
`sessionStorage` of the page (the same tab and origin after the reload). -/
def keepReloadJs : String :=
  "(function(){try{sessionStorage.setItem('ideil-keep',\
    JSON.stringify({u:location.href,x:scrollX,y:scrollY}))}catch(e){}" ++
  "location.reload();return 1})()"

/-- After a reload, goes back to the kept scroll position. It does this again after the fonts and
the page's own layout scripts settled. -/
def restoreJs : String :=
  "(function(){var k;try{k=sessionStorage.getItem('ideil-keep');\
    sessionStorage.removeItem('ideil-keep')}catch(e){}" ++
  "if(!k)return 0;var o=JSON.parse(k);if(o.u!==location.href)return 0;" ++
  "var go=function(){window.scrollTo(o.x,o.y)};go();setTimeout(go,60);setTimeout(go,300);" ++
  "if(document.fonts&&document.fonts.ready)document.fonts.ready.then(go);return 1})()"

/-- The site page (`Ch/index.html`) that a URL of the site at `base` shows, or `none` for another
site. -/
def pageOf (base url : String) : Option String :=
  let base := Path.withSlash base
  if !(url.startsWith base || url ++ "/" == base) then none else
  let rest := if url.length ≤ base.length then "" else (url.drop base.length).toString
  let rest := (rest.splitOn "#").headD ""
  let rest := (rest.splitOn "?").headD ""
  let rest := RunWebJump.pctDecode rest
  some (if rest.isEmpty || rest.endsWith "/" then rest ++ "index.html" else rest)

/-- The freshness text when no check answered (none yet, the check failed, no site built). It is
never shown as up to date. -/
def unknownLabel : String := "freshness unknown"

/-- The banner when no check answered. -/
def unknownBanner : String :=
  "Whether this page is up to date is not known: no check of its sources has answered"

/-- The freshness text of the status item. It is empty only when the site is known to be built from
the current inputs. -/
def label (fr : Freshness) (a : BpAuto) : String :=
  match fr with
  | .stale cs =>
    if a.failedExit?.isSome then
      s!"rebuild failed: stale {staleLabel cs a.allStale}" else
        s!"stale: {staleLabel cs a.allStale}"
  | .building =>
    if a.stale.isEmpty && !a.allStale then
      "rebuilding" else s!"rebuilding: {staleLabel a.stale a.allStale}"
  | .fresh => ""
  -- no verdict is not a verdict of "up to date": said in words
  | .unknown => unknownLabel

/-- The banner text for a freshness. The value is `none` (no banner) only when the site is known to
be up to date. -/
def bannerText (fr : Freshness) (a : BpAuto) : Option (String × String) :=
  match fr with
  | .stale cs =>
    match a.failedExit? with
    | some c =>
      some ("failed", s!"Blueprint rebuild failed (exit {c}): this is the last good build")
    | none =>
      some ("stale", s!"Blueprint out of date ({staleLabel cs a.allStale 3}): rebuilding soon")
  | .building =>
    some
      ("building",
        s!"⟳ Rebuilding the blueprint (\
          {if a.stale.isEmpty && !a.allStale then "changes" else staleLabel a.stale a.allStale 3}\
          ): changed pages reload when it is done")
  | .unknown => some ("unknown", unknownBanner)
  | .fresh => none

end RunBlueprintFresh

namespace State

/-- The blueprint web tabs. These are the tabs that show the served site, when it is the site of the
Verso blueprint. It is possible that the server shows a site generated from code instead
(`Ideil/UI/RunCodeSite.lean`). -/
def bpTabs (s : State) : Array WebTab :=
  match s.site.url? with
  | some base =>
    if s.site.dir != s.blueprint.outDir then #[] else
    s.webTabs.filter fun w => (RunBlueprintFresh.pageOf base w.url).isSome
  | none => #[]

/-- Sets the freshness, and the label of the status item from it. -/
def setFreshness (s : State) (fr : Freshness) : State :=
  { s with blueprint :=
             { s.blueprint with freshness := fr,
                                freshLabel := RunBlueprintFresh.label fr s.bpAuto } }

/-- The banner on each blueprint tab, as the freshness says (on, updated or off). -/
def bpBanners (s : State) : Array Cmd :=
  let fr := s.blueprint.freshness
  s.bpTabs.map fun w =>
    match RunBlueprintFresh.bannerText fr s.bpAuto with
    | some (k, t) => .io (.webTabEval w.id s!"banner-{k}" (RunBlueprintFresh.bannerJs k t))
    | none => .io (.webTabEval w.id "banner-off" RunBlueprintFresh.bannerOffJs)

/-- Starts a rebuild in the background. The state says building at once, with no Build panel. IDEiL
started it, so it runs clamped at utility (`BlueprintOp.buildAuto`). -/
def bpBackgroundBuild (s : State) : State × Array Cmd :=
  let s := { s with blueprint := { s.blueprint with building := true, lastExit? := none },
                    bpAuto := { s.bpAuto with background := true } }
  let s := s.setFreshness .building
  (s, #[.blueprint .buildAuto] ++ s.bpBanners)

/-- Blueprint: Rebuild (force). -/
def bpForce (s : State) : State × Array Cmd :=
  if !s.blueprint.detected && s.blueprint.outDir.isEmpty then
    s.say "No Verso blueprint in this workspace" else
  if s.blueprint.building then
    ({ s with bpAuto := { s.bpAuto with queuedForce := true },
              message := "A blueprint build is running; Rebuild (force) runs when it ends" }, #[])
  else
    let s := RunBlueprint.showBuild s
      "Rebuilding the blueprint (lake exe vbp build), whatever its fingerprint says"
    let s := { s with blueprint := { s.blueprint with building := true, lastExit? := none } }
    let s := s.setFreshness .building
    (s, #[.blueprint .buildForce] ++ s.bpBanners)

/-- `AppMsg.blueprintChecked why v`. -/
def bpCheckedMsg (s : State) (why : CheckWhy) (v : BlueprintVerdict) : State × Array Cmd :=
  let s := { s with bpAuto := { s.bpAuto with checking := false } }
  match v with
  | .fresh _ =>
    if s.blueprint.building then (s, #[]) else
    let s :=
      { s with bpAuto := { s.bpAuto with stale := #[], allStale := false, failedExit? := none } }
    let s := s.setFreshness .fresh
    (s, s.bpBanners)
  | .stale cs all _ =>
    let s := { s with bpAuto := { s.bpAuto with stale := cs, allStale := all } }
    if s.blueprint.building then
      -- the running build started before this change: one more check when it ends
      ({ s with bpAuto := { s.bpAuto with queued := true } }, #[])
    else
      let lbl := staleLabel cs all 3
      let s := s.setFreshness (.stale cs)
      let (s, c) := s.bpBackgroundBuild
      let s := match why with
        | .opened =>
          s.withMessage
            s!"The blueprint is out of date ({lbl}): showing the last build, \
              rebuilding in the background"
        | .auto => s.withMessage s!"Rebuilding the blueprint ({lbl}) in the background"
      (s, c)
  | .missing | .failed _ => (s.setFreshness .unknown, #[])

/-- Toggles rebuild on save (the `blueprintAutoRebuild` setting, saved with the UI config). -/
def bpToggleAuto (s : State) : State × Array Cmd :=
  let on := !s.bpAuto.enabled
  ({ s with bpAuto := { s.bpAuto with enabled := on, due? := none },
            message := if on then
              "Blueprint: rebuild on save is on (2 s after a save of a .lean or Lake file, \
                while the site is served)"
              else
                "Blueprint: rebuild on save is off \
                  (Blueprint: Open still checks the fingerprint)" }, #[])

/-- A blueprint build ended (`finished`, seen one time): the freshness, the reloads and the queue.
-/
def bpBuildEnded (s : State) (f : BlueprintFinished) : State × Array Cmd := Id.run do
  let cancelled := f.exit == 130
  -- the hint goes again for the active document (the build may have started a session)
  let mut s := { s with bpAuto := { s.bpAuto with seenSeq := f.seq, preparedPath := "" } }
  let wasBackground := s.bpAuto.background
  let mut cs : Array Cmd := #[]
  if f.exit == 0 then
    s := { s with bpAuto := { s.bpAuto with stale := #[], allStale := false, failedExit? := none } }
    s := s.setFreshness .fresh
    -- reload the tabs whose page changed (a page that is gone or new counts), keeping the scroll
    let base := s.site.url?.getD ""
    let mut reloaded : Array Nat := #[]
    for w in s.bpTabs do
      let changed := match RunBlueprintFresh.pageOf base w.url with
        | some p => f.pages.contains p
        | none => false
      if changed then
        reloaded := reloaded.push w.id
        cs := cs.push (.io (.webTabEval w.id "keep-reload" RunBlueprintFresh.keepReloadJs))
      else cs := cs.push (.io (.webTabEval w.id "banner-off" RunBlueprintFresh.bannerOffJs))
    s := { s with bpAuto := { s.bpAuto with restore := s.bpAuto.restore ++ reloaded } }
    -- the page declarations the tabs read may be stale even where no page changed
    let (s', c) := s.webDeclsRefresh (s.bpTabs.map (·.id))
    s := s'
    cs := cs ++ c
    if f.skipped then
      s := s.withMessage
        "The blueprint is up to date: nothing to build (Blueprint: Rebuild (force) builds anyway)"
    else if wasBackground then
      let n := f.pages.size
      s := s.withMessage
        s!"Blueprint rebuilt: {n} page{if n == 1 then "" else "s"} changed\
          {if reloaded.isEmpty then "" else s!", {reloaded.size} tab\
            {if reloaded.size == 1 then "" else "s"} reloaded"}"
  else
    let stale := s.bpAuto.stale
    s :=
      { s with bpAuto := { s.bpAuto with failedExit? := if cancelled then none else some f.exit } }
    s := s.setFreshness (.stale stale)
    -- the generator refused the project's Comparator files: the rule, and the fork's migration
    -- command for the single-challenge layout (`ComparatorText`)
    let lines := s.build.data.lines
    if !cancelled && ComparatorText.refused lines then
      s := s.withMessage (ComparatorText.layoutMessage lines (ComparatorText.legacyFile? lines))
    else if !cancelled && wasBackground then
      s := s.withMessage
        s!"Blueprint rebuild failed (exit {f.exit}): showing the last good build; \
          see the Build panel"
    cs := cs ++ s.bpBanners
  let (a, after) := s.bpAuto.buildEnded cancelled
  s := { s with bpAuto := a }
  match after with
  | .check => return (s, cs.push (.io (.blueprintCheck s.bpRoot .auto)))
  | .force => let (s', c) := s.bpForce; return (s', cs ++ c)
  | .nothing => return (s, cs)

/-- A save will occur (`.save` or `.saveAll` among the commands of the reducer). A `.lean` or Lake
file of a served blueprint schedules the debounced check. -/
def bpSaveSeen (s : State) (cmds : Array Cmd) : State :=
  if !(cmds.any fun c => c matches .save | .saveAs .. | .saveAll) then s else
  if !s.blueprint.detected || s.site.url?.isNone then s else
  let leanish (p : String) : Bool :=
    p.endsWith ".lean" || p.endsWith "lakefile.toml" || p.endsWith "lake-manifest.json" ||
      p.endsWith "lean-toolchain"
  let all := cmds.any (· matches .saveAll)
  let relevant := if all then s.allDocs.any fun d => d.doc.dirty && leanish d.doc.path.toString
    else leanish s.fileView.doc.path.toString
  { s with bpAuto := s.bpAuto.noteSave s.nowMs relevant }

/-- A blueprint tab finished its load. This puts its scroll back after a keep-reload, and shows the
banner when the site is stale or a rebuild runs. -/
def bpPageLoaded (s : State) (id : Nat) : State × Array Cmd :=
  if !(s.bpTabs.any (·.id == id)) then (s, #[]) else
  let (s, cs) : State × Array Cmd :=
    if s.bpAuto.restore.contains id then
      ({ s with bpAuto := { s.bpAuto with restore := s.bpAuto.restore.filter (· != id) } },
       #[.io (.webTabEval id "restore-scroll" RunBlueprintFresh.restoreJs)])
    else (s, #[])
  match RunBlueprintFresh.bannerText s.blueprint.freshness s.bpAuto with
  | some (k, t) =>
    (s, cs.push (.io (.webTabEval id s!"banner-{k}" (RunBlueprintFresh.bannerJs k t))))
  | none => (s, cs)

/-- The active document is a `.lean` file, and the blueprint is served. This gives a `prepare` hint
for the document, one time for each switch. The bridge sends it only to an idle session that stays
in memory. -/
def bpPrepareHint (s : State) : State × Array Cmd :=
  let p := s.doc.path.toString
  if !s.blueprint.detected || s.site.url?.isNone || !p.endsWith ".lean" || p ==
    s.bpAuto.preparedPath then
    (s, #[])
  else ({ s with bpAuto := { s.bpAuto with preparedPath := p } }, #[.blueprint (.prepare p)])

/-- The update hook (`Update.update`): a finished build, the save debounce and page loads. -/
def bpKick (s : State) (e : Event) (cmds : Array Cmd) : State × Array Cmd := Id.run do
  let before := (s.blueprint.freshLabel, s.message)
  let mut s := s.bpSaveSeen cmds
  let (s', hint) := s.bpPrepareHint
  s := s'
  let mut out : Array Cmd := hint
  if let some f := s.blueprint.finished? then
    if f.seq > s.bpAuto.seenSeq && !s.blueprint.building then
      let (s', c) := s.bpBuildEnded f
      s := s'
      out := out ++ c
  -- a build started by anything (Build, the menu, a pending open): `building` until it ends
  if s.blueprint.building && s.blueprint.freshness != .building then
    s := s.setFreshness .building
  else if !s.blueprint.building && s.blueprint.freshness == .building then
    -- no build after all (the bridge refused it: another one was running)
    s := s.setFreshness
      (if s.bpAuto.stale.isEmpty && !s.bpAuto.allStale then .unknown else .stale s.bpAuto.stale)
  let (a, fire) := s.bpAuto.tick s.nowMs s.blueprint.building
  s := { s with bpAuto := a }
  if fire then out := out.push (.io (.blueprintCheck s.bpRoot .auto))
  if let .app (.webEvent "done" id _) := e then
    let (s', c) := s.bpPageLoaded id
    s := s'
    out := out ++ c
  -- a build that ended on a tick changes the status bar with no input event: draw it
  if e matches .tick _ && (s.blueprint.freshLabel, s.message) != before then out := out.push .redraw
  return (s, out)

/-- The menu of the status item when the site is stale or a rebuild runs. -/
def bpStatusMenu (s : State) : Array MenuItem :=
  let a := s.bpAuto
  let ch : Array MenuItem :=
    if a.allStale then #[{ title := "Stale: every chapter", action := .dismiss }]
    else (a.stale.extract 0 8).map fun c => { title := s!"Stale: {c}", action := .dismiss }
  let failed : Array MenuItem := match a.failedExit? with
    | some c => #[{ title := s!"Last rebuild failed (exit {c})", action := .dismiss }]
    | none => #[]
  let building : Array MenuItem := if s.blueprint.building then
      #[{ title := "Rebuilding…", action := .dismiss },
        ContextMenu.cmdItem s.isGui .buildCancel "Cancel Build"]
    else #[ContextMenu.cmdItem s.isGui .blueprintBuild "Rebuild Now"]
  failed ++ ch ++ building ++
    #[ContextMenu.cmdItem s.isGui .blueprintRebuildForce "Rebuild (force)",
      ContextMenu.cmdItem s.isGui .blueprintOpen "Open",
      ContextMenu.cmdItem s.isGui .blueprintAutoRebuildToggle
        (if a.enabled then "Rebuild on Save: on" else "Rebuild on Save: off")]

/-- A click on the status item. When the site is stale or a rebuild runs, this opens the menu.
Otherwise, it runs Blueprint: Open. -/
def bpStatusClick? (s : State) (col row : Nat) : Option State :=
  match s.blueprint.freshness with
  | .stale _ | .building => some (s.showMenu s.bpStatusMenu col row .status)
  | _ => none

end State

namespace RunBlueprintFresh

/-- Blueprint: Rebuild (force) and Toggle Rebuild on Save, or `none` for the other commands. -/
def handle (c : Command) (s : State) : Option (State × Array Cmd) :=
  match c, s with
  | .blueprintRebuildForce, s => some s.bpForce
  | .blueprintAutoRebuildToggle, s => some s.bpToggleAuto
  | _, _ => none

end RunBlueprintFresh

end Ideil.UI
