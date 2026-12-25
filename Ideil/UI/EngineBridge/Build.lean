/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.EngineBridge.Ops
import Ideil.UI.State.Layout

/-!
# Lake build and blueprint

The workspace jobs that the bridge runs next to the engine:

* `lake build` (`onBuild`, `buildData`, `pollBuild`): its output as the data of the Build panel;
* the Verso blueprint (`onBlueprint`, `startBlueprintBuild`, `bpFinished`, `pollBlueprint`): build,
  serve, stop, cancel, and the mirror that the reducer reads.

## Implementation notes

`lake build` and a blueprint build share one slot, `Shared.build`, which the Build panel shows. Only
one runs at a time. A `vbp build --serve` run has its own slot, `Shared.serve`. It is also in the
build slot when nothing else builds, so its output shows in the panel. Each poll sends the data of
the panel or the blueprint mirror only when it changed (`Local.buildSent`, `Local.bpSent`). Thus an
idle tick sends nothing.

Workspace trust: before anything starts, `onBuild` and `onBlueprint` check `Ideil.UI.allowed` for
their command against the trust of the file or folder that they run for (`Asked`,
`Project.Trust.forText`: its Lake workspace, the place behind a symbolic link in its path, and the
place at which the text of the tab was read). A tab without an engine runs nothing of its file, so
its workspace alone counts (`askedFor`). The permit of the run is about the root of the workspace,
the folder in which Lake runs, and it asks about the file or folder too
(`Project.Trust.permitFor`). A refused run puts `Trust.refusal` and the places that are not trusted
in the Build panel instead (`refuse`).
-/

namespace Ideil.UI

open Ideil.Core

namespace EngineBridge

/-- The file or folder that a build runs for, about which workspace trust is asked. -/
structure Asked where
  /-- Its path. -/
  path : System.FilePath
  /-- The place at which the text of its tab was read (`Document.readAt`). -/
  readAt? : Option Ideil.Core.TextOrigin := none

namespace Asked

/-- True if workspace trust permits the effect of `c` for it now. -/
def lets (a : Asked) (c : Cmd) : IO Bool := do
  Project.Trust.lets (← Project.Trust.forText a.path a.readAt?) c.effect

/-- The permit of a run in `root` for it, or `none` when trust refuses the run. -/
def permit? (a : Asked) (e : Ideil.Rt.Permit.For) (root : System.FilePath) :
    IO (Option (Ideil.Rt.Permit e)) := do
  try some <$> Project.Trust.permitFor e root a.path a.readAt? catch _ => pure none

end Asked

/-- A run in `root` refused by workspace trust, as a finished run in the build slot (the Build panel
shows it): the reason, and each place that `asked` needs and that is not trusted. -/
def refuse (br : Bridge) (root : System.FilePath) (c : Cmd) (kind : Project.BuildKind)
    (asked : Asked) : IO Unit := do
  let subjects ← Project.Trust.subjectsOf asked.path true asked.readAt?
  let missing := subjects.filter (·.level == .restricted)
  let lines := #[Trust.refusal c.effect] ++ missing.map fun t => s!"{t.kind.noun}: {t.path}"
  br.sh.build.set (some (← Project.Run.message root lines kind))
  br.loc.modify fun l => { l with buildSent := none }

/-- What a build for the active tab asks workspace trust about. It is the file of the tab when an
engine can run it (`noEngineFor`), so the place behind a symbolic link in its path counts. Else it
is the root of the workspace: the build runs nothing of a licence or a note that lies elsewhere, and
no banner or dialog names its place. -/
def askedFor (s : State) (root : System.FilePath) : Asked :=
  if noEngineFor s then { path := root } else { path := s.doc.path, readAt? := s.doc.readAt }

/-- F7: starts `lake build` in the workspace root. It only starts the process. Background tasks
collect the output, and `poll` reads it. It is refused in restricted mode (`refuse`). -/
def onBuild (br : Bridge) (s : State) : IO Unit := do
  if let some r ← br.sh.build.get then
    if ← r.running then return
  let path := s.doc.path
  -- the workspace of the file's package
  match ← Project.engineWorkspace? path with
  | none =>
    br.sh.build.set none
    br.loc.modify fun l => { l with buildSent := none }
    -- a one-line explanation through the panel itself
    let r ← Project.Run.message (← Project.fileDir path)
      #[s!"{s.doc.displayName} is not in a Lake project (no lakefile.lean/lakefile.toml above it)"]
    br.sh.build.set (some r)
  | some ws =>
    let asked := askedFor s ws.root
    unless ← asked.lets .build do return ← refuse br ws.root .build .lake asked
    -- the proof that Lake may run this workspace's lakefile: no build starts without it
    let some permit ← asked.permit? .lake ws.root
      | return ← refuse br ws.root .build .lake asked
    let r ← Project.start permit ws
    if s.dirty then
      let save := KeyMap.keyName br.cfg.gui .save
      r.lines.modify (·.push s!"(unsaved changes in the editor are not built; {save} first)")
    br.sh.build.set (some r)
    br.loc.modify fun l => { l with buildSent := none }

/-- The Lake workspace a blueprint operation runs in, with what workspace trust is asked about: that
of the open folder with the folder, else that of the active document (`askedFor`). -/
def blueprintWs (s : State) : IO (Option (Project.Workspace × Asked)) := do
  if !s.tree.root.toString.isEmpty then
    if let some ws ← Project.find? s.tree.root then return some (ws, { path := s.tree.root })
  return (← Project.find? s.doc.path).map fun ws => (ws, askedFor s ws.root)

/-- Starts a blueprint build in the build slot. `onBlueprint` runs it on its own thread, so the UI
loop never waits for it. The steps are these:

1. The fingerprint of the inputs is taken first (`BlueprintCache.compute`). This is an mtime + size
   prefilter, and nothing is read when nothing changed. On a first build, each input is read and
   hashed.
2. When the site is up to date with the fingerprint and `force` is off, no `vbp` runs. The Build
   panel says so (a finished run, exit 0, `skipped`).
3. Else `lake exe vbp build --verbose` runs (+ the generic `--reproducible` when the VersoBlueprint
   of the project has it). The fingerprint and the page hashes of the site are kept in `bpRun` for
   `pollBlueprint`.

`byHand` means that the user started it (the normal priority, `Project.buildQos`). -/
def startBlueprintBuild (br : Bridge) (permit : Ideil.Rt.Permit .blueprint)
    (ws : Project.Workspace) (force : Bool)
    (byHand : Bool := true) : IO Unit := do
  let t0 ← Ideil.Rt.IO.monoMs
  let info? ← try ws.blueprint? catch _ => pure none
  let flags ← try Project.BlueprintCache.generatorFlags ws catch _ => pure #[]
  let rec? ← try Project.BlueprintCache.load ws.root catch _ => pure none
  let fp? ← match info? with
    | some info => try some <$>
      Project.BlueprintCache.compute ws info flags ((rec?.map (·.files)).getD #[]) catch _ =>
      pure none
    | none => pure none
  let stamp? ← match info? with
    | some info => Project.BlueprintCache.siteStamp info.outDir
    | none => pure none
  let seq ← br.sh.bpSeq.modifyGet fun n => (n + 1, n + 1)
  let fresh := match fp?.map (Project.BlueprintCache.verdict · stamp? rec?) with
    | some (.fresh _) => true
    | _ => false
  if fresh && !force then
    let r ←
      Project.Run.message ws.root
      #[s!"$ lake {" ".intercalate (Project.vbpArgs .blueprint ++ flags).toList}",
      s!"The blueprint is up to date: its sources, packages and flags are \
        those of the last build (fingerprint {(fp?.map (·.total)).getD ""}); \
        nothing to build.",
      "Blueprint: Rebuild (force) builds anyway."] .blueprint 0
    br.sh.build.set (some r)
    br.sh.bpRun.set (some { seq, run? := none, ws, info?, fp?, flags, pages := #[] })
    Project.BlueprintCache.trace
      s!"build {seq} skipped: fresh (no vbp) in {(← Ideil.Rt.IO.monoMs) - t0} ms"
  else
    let pages ← match info? with
      | some info => try Project.BlueprintCache.pageHashes info.outDir catch _ => pure #[]
      | none => pure #[]
    let resident ← try Project.BlueprintCache.residentAvailable ws catch _ => pure false
    let (r, mode) ← Project.startBlueprint permit ws flags resident (full := force) byHand
    br.sh.build.set (some r)
    br.sh.bpRun.set (some { seq, run? := some r, ws, info?, fp?, flags, pages })
    Project.BlueprintCache.trace
      s!"build {seq} start{if force then " (force)" else ""}: lake \
        {" ".intercalate (Project.vbpArgs .blueprint ++ flags).toList} \
        ({(← Ideil.Rt.IO.monoMs) - t0} ms before the spawn, {pages.size} pages) \
        mode {mode}"

/-- The report of the last blueprint build, after it ended. It is computed one time: the commit of
its fingerprint on exit 0, and the pages whose bytes changed. -/
def bpFinished (br : Bridge) : IO (Option BlueprintFinished) := do
  let some b ← br.sh.bpRun.get | return none
  if let some f := b.finished? then return some f
  let exit? ← match b.run? with
    | none => pure (some 0)
    | some r => r.exitCode.get
  let some code := exit? | return none
  let mut f : BlueprintFinished := { seq := b.seq, exit := code, skipped := b.run?.isNone }
  if b.run?.isSome && code == 0 then
    if let (some info, some fp) := (b.info?, b.fp?) then
      let committed ← try Project.BlueprintCache.commit b.ws info fp b.flags catch _ => pure false
      let after ← try Project.BlueprintCache.pageHashes info.outDir catch _ => pure #[]
      f := { f with committed, pages := Project.BlueprintCache.changedPages b.pages after }
  Project.BlueprintCache.trace
    s!"build {b.seq} ended: exit {code}, {f.pages.size} pages changed\
      {if f.committed then ", recorded" else ""}"
  br.sh.bpRun.set (some { b with finished? := some f })
  return some f

/-- `Cmd.blueprint op`:

* A build takes the lake build slot (single-flight with `lake build`). A serve run in the slot is
  replaced, and it continues to run in `serve`.
* A serve run has its own slot, and it also shows in the Build panel when nothing else builds.
* Stop cancels the server.
* Cancel cancels the run of the build slot, with its descendants (`Project.Run.cancel`).

The `fault` hook of the test build set to `blueprint-throws` makes it throw (a test of the guard of
the loop, `reportFault`). -/
def onBlueprint (br : Bridge) (s : State) (op : BlueprintOp) : IO Unit := do
  -- a test of the loop's guard: the hook throws as an unforeseen failure would
  if (← Ideil.Rt.TestHooks.get .fault) == some "blueprint-throws" then
    throw (IO.userError "the test fault blueprint-throws")
  -- workspace trust: a build, a serve run or a file sent to a build session runs the folder's code
  if (Cmd.blueprint op).effect.runsFolderCode then
    if let some (ws, asked) ← blueprintWs s then
      unless ← asked.lets (.blueprint op) do
        -- a file for a build session is sent on every switch: refused without a word
        if op matches .prepare _ then return
        return ← refuse br ws.root (.blueprint op)
          (if op == .serve then .blueprintServe else .blueprint) asked
  let noProject (kind : Project.BuildKind) : IO Unit := do
    let r ← Project.Run.message (← Project.fileDir s.doc.path)
      #["no Lake project: open a folder with a lakefile (and a Verso blueprint)"]
        kind
    br.sh.build.set (some r)
    br.loc.modify fun l => { l with buildSent := none }
  -- no `lake exe vbp` without a Verso blueprint (a LaTeX one is recognised, never built)
  let noVerso (ws : Project.Workspace) (kind : Project.BuildKind) : IO Bool := do
    if (← try ws.blueprint? catch _ => pure none).isSome then return false
    let latex := (← try ws.latexBlueprint? catch _ => pure none).isSome
    let r ← Project.Run.message ws.root
      #[if latex then BlueprintState.latexMsg
        else "No Verso blueprint in this workspace (BlueprintMain.lean, VbpMain.lean or \
          VersoBlueprint in lake-manifest.json): nothing to build"] kind
    br.sh.build.set (some r)
    br.loc.modify fun l => { l with buildSent := none }
    return true
  match op with
  | .build | .buildForce | .buildAuto =>
    if let some r ← br.sh.build.get then
      if (← r.running) && r.kind != .blueprintServe then return
    match ← blueprintWs s with
    | none => noProject .blueprint
    | some (ws, asked) =>
      if ← noVerso ws .blueprint then return
      -- the fingerprint reads and hashes the project's files: off the UI loop, one at a time
      if ← br.sh.bpStarting.modifyGet fun b => (b, true) then return
      -- the poll that sees the start finished sends the new run (`Local.bpWasStarting`)
      br.loc.modify fun l => { l with bpWasStarting := true }
      discard <| IO.asTask (prio := .dedicated) do
        try
          -- the proof that the generator may run in this workspace, asked as the build starts
          let some permit ← asked.permit? .blueprint ws.root
            | throw (IO.userError (Trust.refusal .blueprint))
          startBlueprintBuild br permit ws (force := op == .buildForce)
            (byHand := op != .buildAuto)
        catch e => Project.BlueprintCache.trace s!"build start failed: {e}"
        finally br.sh.bpStarting.set false
  | .serve =>
    if let some r ← br.sh.serve.get then
      if ← r.running then return
    match ← blueprintWs s with
    | none => noProject .blueprintServe
    | some (ws, asked) =>
      if ← noVerso ws .blueprintServe then return
      let some permit ← asked.permit? .blueprint ws.root
        | return ← refuse br ws.root (.blueprint op) .blueprintServe asked
      let r ← Project.startWith permit ws .blueprintServe (Project.vbpArgs .blueprintServe)
      br.sh.serve.set (some r)
      let free ← match ← br.sh.build.get with
        | some b => do pure !(← b.running)
        | none => pure true
      if free then
        br.sh.build.set (some r)
        br.loc.modify fun l => { l with buildSent := none }
  | .stop => if let some r ← br.sh.serve.get then r.cancel
  | .cancelBuild => if let some r ← br.sh.build.get then r.cancel
  | .prepare path =>
    if let some (ws, _) ← blueprintWs s then
      let sent ← Project.prepareResident ws.root path
      if sent then Project.BlueprintCache.trace s!"prepare {path}: sent to the resident session"

private def sameFile (a b : System.FilePath) : IO Bool := do
  let ra ← realOr a
  let rb ← realOr b
  if ra == rb then return true
  -- macOS file systems are usually case-insensitive (tests/ vs Tests/)
  return System.Platform.isOSX && ra.toString.toLower == rb.toString.toLower

/-- Build output as panel data, with the entries resolved against each open tab. `file` is the exact
`doc.path` of the tab when the file is open, else its absolute path. `inOpenFile` tells that it is
the active tab. -/
def buildData (s : State) (r : Project.Run) (snap : Project.Snapshot) : IO BuildData := do
  let me ← Project.absolutize s.doc.path
  let mut entries := #[]
  -- the problems of the output (not its progress lines)
  for e in Project.parseOutputFor r.kind snap.lines do
    let f : System.FilePath := e.file
    let f := if f.isAbsolute then f else r.root / f
    -- `lake exe vbp` replays the lint warnings of the Lake packages it builds
    -- (`src/VersoBlueprint/Data.lean:443:0`, a path relative to that package, twice per run):
    -- not this project's problems. A blueprint run only reports files that exist under the root.
    if r.kind != .lake && !(← Ideil.Rt.IO.fileExists f) then continue
    let mut file := f.toString
    -- both editor groups' tabs
    for d in s.allDocs do
      if ← sameFile f (← Project.absolutize d.doc.path) then
        file := d.doc.path.toString
        break
    entries := entries.push {
      label := s!"{e.file}:{e.line}:{e.col}", line := e.line, col := e.col,
      isError := e.isError, inOpenFile := ← sameFile f me, outLine := e.outLine, file : BuildEntry }
  let secs (ms : Nat) : String := s!"{ms / 1000}.{(ms % 1000) / 100} s"
  let nErr := (entries.filter (·.isError)).size
  -- `vbp build: …` / `vbp serve: …`; a serving run says `serving :<port>`
  let (kind, pfx) : BuildKind × String := match r.kind with
    | .lake => (.lake, "") | .blueprint => (.blueprint, "vbp build: ") | .blueprintServe =>
      (.blueprintServe, "vbp serve: ")
  let summary := match snap.exitCode? with
    | none => match r.kind, snap.url? with
      | .blueprintServe, some u => s!"{pfx}serving :{(Project.previewPort? u).getD 0}"
      | _, _ => s!"{pfx}running {secs snap.elapsedMs}"
    | some c => pfx ++ Project.finishedSummary c (secs snap.elapsedMs) nErr snap.lines
  return { lines := snap.lines, entries, running := snap.exitCode?.isNone, summary, kind }

/-- The output of the build slot as panel data, when it changed after the last poll (`buildSent`).
`firstDone` is set on the poll that sees the run end. A serve run with a known URL does not change
with the clock now (no repaint on each tick). -/
def pollBuild (br : Bridge) (s : State) (loc : Local) : IO (Local × Option BuildData × Bool) := do
  -- a blueprint build started off the UI loop since the last poll: its run is sent afresh
  let starting ← br.sh.bpStarting.get
  let loc := if loc.bpWasStarting && !starting then { loc with buildSent := none } else loc
  let loc := { loc with bpWasStarting := starting }
  let some r ← br.sh.build.get | return (loc, none, false)
  let snap ← r.snapshot
  let done := snap.exitCode?.isSome
  let clock := if r.kind == .blueprintServe && snap.url?.isSome then 0 else snap.elapsedMs / 100
  let key := (snap.lines.size, done, clock)
  if loc.buildSent == some key then return (loc, none, false)
  let firstDone := done && !((loc.buildSent.map (·.2.1)).getD false)
  let d ← buildData s r snap
  return ({ loc with buildSent := some key }, some d, firstDone)

/-- The blueprint mirror (`EngineUpdate.blueprint`):

* the detection, one time for each workspace root (`Workspace.blueprint?`);
* the URL and life of the serve run;
* the blueprint run of the build slot;
* if the site exists.

The mirror is sent when anything changed. -/
def pollBlueprint (br : Bridge) (s : State) (loc : Local) : IO (Local × Option BlueprintUpdate) :=
  do
  let mut loc := loc
  let rootKey := if s.tree.root.toString.isEmpty then none else some s.tree.root.toString
  if (← br.sh.blueprintRoot.get) != rootKey || (← br.sh.blueprintInfo.get).isNone then
    br.sh.blueprintRoot.set rootKey
    let ws? ← match rootKey with
      | some r => try Project.find? (System.FilePath.mk r) catch _ => pure none
      | none => pure none
    let info? ← match ws? with
      | some ws => try ws.blueprint? catch _ => pure none
      | none => pure none
    br.sh.blueprintInfo.set (some info?)
    -- a LaTeX blueprint (leanblueprint) is recognised, never built
    let latex ← match ws?, info? with
      | some ws, none => (·.isSome) <$> (try ws.latexBlueprint? catch _ => pure none)
      | _, _ => pure false
    loc := { loc with bpLatex := latex, bpOutExists := ← match info? with
      | some i => Ideil.Rt.IO.fileExists (i.outDir / "index.html")
      | none => pure false }
  let info? := (← br.sh.blueprintInfo.get).getD none
  let (serving, url?) ← match ← br.sh.serve.get with
    | some r => do
      let snap ← r.snapshot
      pure (if snap.exitCode?.isNone then (true, snap.url?) else (false, none))
    | none => pure (false, none)
  -- a build being started off the UI loop (`bpStarting`, read before the slot: the start sets the
  -- slot first and clears the flag last) counts as building
  let starting ← br.sh.bpStarting.get
  let (building, exit?) ← if starting then pure (true, none) else match ← br.sh.build.get with
    | some r =>
      if r.kind == .lake then pure (false, none) else do
        let snap ← r.snapshot
        pure (match snap.exitCode? with
          | none => (r.kind == .blueprint || snap.url?.isNone, none)
          | some c => (false, some c))
    | none => pure (false, none)
  -- the site may have appeared: a build ended, or the server printed its URL
  if (loc.bpWasBuilding && !building) ||
    (url?.isSome && (loc.bpSent.map (·.2.2.1)).getD none != url?) then
    if let some i := info? then
      loc :=
        { loc with bpOutExists := ← Ideil.Rt.IO.fileExists (i.outDir / "index.html") }
  loc := { loc with bpWasBuilding := building }
  let outDir := (info?.map (·.outDir.toString)).getD ""
  let fin? ← if building then pure none else bpFinished br
  let key := (info?.isSome, outDir, url?, serving, building, exit?, loc.bpOutExists, loc.bpLatex)
  let finSeq := (fin?.map (·.seq)).getD 0
  if loc.bpSent == some key && loc.bpFinSent == finSeq then return (loc, none)
  loc := { loc with bpSent := some key, bpFinSent := finSeq }
  return (loc,
    some { detected? := some info?.isSome, outDir? := some outDir, url? := some url?,
           serving? := some serving, building? := some building, exit? := some exit?,
           outExists? := some loc.bpOutExists, finished? := fin?, latex? := some loc.bpLatex })

end EngineBridge

end Ideil.UI
