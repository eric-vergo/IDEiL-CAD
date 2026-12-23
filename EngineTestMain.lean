/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import EngineMain
import Ideil.Rt.TestBuild
import Ideil.Project.CadScene
import Ideil.Project.Trust
import Ideil.UI.CadCamera
import LeanTests.CadLinks

/-!
# `ideil-engine-hooks`, the engine program's test build

The root of the engine program that the suites run when they use a test hook in the engine itself
(`lake build ideil-engine-hooks`). Examples are a worker that hangs or exits on request, and a
supervisor that reads the memory of its worker from a file. It is `engineMain` with the test hooks
installed first (`Ideil.Rt.TestBuild`). It is never bundled. The product is
`EngineProductMain.lean`.

It also has the test mode `--cad-session` (`cadSession`), which drives the supervisor of a CAD
worker (`Ideil.Project.CadWorker`) as the GUI does, through the trust decision of the process, and
prints what each step gives. `--cad-links FOLDER` checks which source text the worker names for the
faces of a few documents written into `FOLDER` (`LeanTests.CadLinks`).
-/

open Ideil.Project.CadWorker

/-- The state of a `--cad-session` run: the session, the solids of its last list, the request
started by the last `async-` step, and the latest answer. -/
structure CadRun where
  /-- The session. -/
  s : Session
  /-- The solids of the last `list`. -/
  solids : Array Ideil.Engine.Protocol.CadSolid := #[]
  /-- The request of the last `async-` step. -/
  pending : Option (Task (Except IO.Error (Except String Answer))) := none
  /-- The latest answer. -/
  last : Option Answer := none

/-- A range for the output: `line:col-line:col`, both from 1, or `-`. -/
def cadRangeText : Option Ideil.Engine.Range → String
  | some r => s!"{r.start.line + 1}:{r.start.col + 1}-{r.stop.line + 1}:{r.stop.col + 1}"
  | none => "-"

/-- `approximate:A,exact:E`: how many of `ls` are labeled approximate and how many exact. -/
def cadLabelCounts (ls : Array CadView.Scene.Label) : String :=
  s!"approximate:{(ls.filter (· == .approximate)).size},exact:{(ls.filter (· == .exact)).size}"

/-- The line that describes the answer `a`, with whether it is current. For a scene, the labels
are counted as the decoded scene gives them, for its edges and for its faces. -/
def cadAnswerLine (s : Session) (a : Answer) : IO String := do
  let cur ← s.isCurrent a
  match a.kind with
  | .scene .. =>
    match a.scene with
    | .ok sc =>
      let b := sc.box
      return s!"scene v={a.version} edges={sc.edges.size} faces={sc.faces.size} \
        box={b.lo.x},{b.lo.y},{b.lo.z}..{b.hi.x},{b.hi.y},{b.hi.z} \
        edgeLabels={cadLabelCounts (sc.edges.map (·.label))} \
        faceLabels={cadLabelCounts (sc.faces.map (·.label))} \
        triangles={sc.faces.foldl (fun n f => n + f.triangleCount) 0} \
        meshed={sc.faces.all (·.triangleCount > 0)} deviation={sc.deviation} \
        bytes={a.bytes.size} current={cur} {sc.message}"
    | .error e => return s!"scene error: {e}"
  | .picture .. =>
    match a.pictureSize with
    | .ok (w, h) => return s!"picture v={a.version} png={w}x{h} frame={a.frame.size} \
        current={cur} marks={a.marks.length} hidden={a.marks.toList.count '0'}"
    | .error e => return s!"picture error: {e}"

/-- The solid of a step: `I`, the index of a solid of the last list, or `@NAME`, a constant named
by the step (which the worker evaluates only when it is a solid that a `#cad` command recorded). -/
def cadDeclOf (r : CadRun) (i : String) : Option Lean.Name :=
  if i.startsWith "@" then some (i.drop 1).copy.toName else do
    let c ← r.solids[← i.toNat?]?
    return c.decl

/-- The camera words for a direction, with a default up or two explicit axes.
Use six raw components to test the worker's rejection of malformed axes. -/
def cadAxes (xs : List Int) : Array UInt64 :=
  let a := xs.toArray.map Float.ofInt
  let axes := Id.run do
    let #[x, y, z] := a | return a
    let d := Ideil.UI.Cad.V.unit ⟨x, y, z⟩
    let up := if x == 0 && y == 0 then (⟨0, 1, 0⟩ : Ideil.UI.Cad.Vec3) else ⟨0, 0, 1⟩
    let right := Ideil.UI.Cad.V.unit (Ideil.UI.Cad.V.cross d up)
    let u := Ideil.UI.Cad.V.cross right d
    return #[d.x, d.y, d.z, u.x, u.y, u.z]
  axes.map Float.toBits

/-- Read `scene:I`, `scene:I:N` or `picture:I:X,Y,Z:SIZE` with `I` as in `cadDeclOf`.
For a scene, `N` overrides the default number of divisions. Return `none` for other steps. -/
def cadKindOf (r : CadRun) (step : String) : Option Kind :=
  match step.splitOn ":" with
  | ["scene", i] => return .scene (← cadDeclOf r i) sceneDivisions
  | ["scene", i, n] => return .scene (← cadDeclOf r i) (← n.toNat?)
  | ["picture", i, way, size] => do
    let w ← (way.splitOn ",").mapM String.toInt?
    let decl ← cadDeclOf r i
    let (hash, n) := (do
      let a ← r.last
      let .scene d _ := a.kind | none
      guard (d == decl)
      let sc ← a.scene.toOption
      return (a.sha256, sc.edges.foldl (fun n e => n + e.pointCount) 0) : Option _).getD ("", 0)
    return .picture decl (cadAxes w) (← size.toNat?) hash n
  | _ => none

/-- Prints the result of a request. -/
def cadPrintFetch (r : CadRun) (res : Except String Answer) : IO CadRun := do
  match res with
  | .ok a =>
    printSafe (← cadAnswerLine r.s a)
    if let some old := r.last then r.s.release old
    return { r with last := some a }
  | .error e =>
    printSafe s!"error: {e}"
    return r

-- A header edit has passed its session gate. Resume it just before the signal or after
-- the cleanup task kills the first worker. The engine still checks its own gate on each start.
private def cadCloseDuringEdit (s : Session) (textPath release : String) (late : Bool) :
    IO Unit := do
  let some w ← s.running.get | throw (.userError "missing worker")
  let text ← Ideil.Rt.IO.readFile textPath
  let editing ← IO.mkRef false
  let resumeEdit ← IO.mkRef false
  let updated ← IO.mkRef false
  let resumeCleanup ← IO.mkRef false
  let killed ← IO.mkRef false
  let waitFor := fun (condition : IO Bool) => do
    let started ← IO.monoMsNow
    while !(← condition) do
      if (← IO.monoMsNow) - started > 5000 then throw (.userError "test barrier")
      IO.sleep 1
  let delayedGate := do
    let permit ← s.gate
    editing.set true
    waitFor resumeEdit.get
    return permit
  let before ← w.handle.pid?
  let replace := do
    resumeEdit.set true
    waitFor updated.get
    let some pid ← w.handle.pid? | throw (.userError "no replacement")
    let phase := if late then "shutdown" else "signal"
    printSafe s!"observed-before={before} live-before-{phase}={pid}"
    (← IO.getStdout).flush
    waitFor (System.FilePath.pathExists release)
  let signal := do
    if !late then replace
    w.handle.signal
  let kill := fun why => do
    w.handle.kill why
    if late then
      killed.set true
      waitFor resumeCleanup.get
  s.running.set (some { w with handle := { w.handle with signal, kill } })
  let during := { s with gateFor := fun _ => delayedGate }
  discard <| IO.asTask (prio := .dedicated) do
    during.update 1 text none
    updated.set true
  waitFor editing.get
  s.close
  if late then
    -- The session must close without waiting for the cleanup task.
    try
      waitFor killed.get
      replace
    finally resumeCleanup.set true

/-- One step of `--cad-session` (see `cadSession`). -/
def cadStep (r : CadRun) (step : String) : IO CadRun := do
  let s := r.s
  if step == "list" then
    match ← s.solids with
    | .ok (v, ss) =>
      printSafe s!"solids v={v} n={ss.size}"
      for (c, i) in ss.zipIdx do
        printSafe s!"solid {i} {c.decl} {cadRangeText c.range?} result={c.result}\
          {if c.sketch then " sketch=true" else ""}"
      return { r with solids := ss }
    | .error e => printSafe s!"error: {e}"; return r
  if step == "await" then
    let some t := r.pending | printSafe "error: nothing pending"; return r
    let t0 ← IO.monoMsNow
    let res ← IO.wait t
    printSafe s!"awaited ms={(← IO.monoMsNow) - t0}"
    match res with
    | .ok res => return ← cadPrintFetch { r with pending := none } res
    | .error e => printSafe s!"error: {e}"; return { r with pending := none }
  if step == "pid" then
    match ← s.workerPid? with
    | some p => printSafe s!"worker pid={p}"
    | none => printSafe "worker none"
    return r
  if step == "starts" then
    printSafe s!"starts={← s.starts.get} ready={(← s.readyMs.get).toList}"
    return r
  if step == "current" then
    if let some a := r.last then printSafe s!"current={← s.isCurrent a}"
    else printSafe "current=none"
    return r
  if step == "shutdown" || step == "restart" then
    let some w ← s.running.get | printSafe "error: no worker"; return r
    if step == "restart" then w.eng.restart else w.eng.shutdown
    printSafe s!"engine {step}"
    return r
  if step == "close" then
    let t0 ← IO.monoMsNow
    s.close
    printSafe s!"closed ms={(← IO.monoMsNow) - t0}"
    return r
  match step.splitOn ":" with
  | ["sleep", ms] => IO.sleep (ms.toNat?.getD 0).toUInt32; return r
  | ["edit", path] =>
    let v := (← s.doc.get).version
    let t0 ← IO.monoMsNow
    s.update (v + 1) (← IO.FS.readFile path) none
    printSafe s!"edit v={v + 1} ms={(← IO.monoMsNow) - t0}"
    return r
  | ["async-edit", path] =>
    let v := (← s.doc.get).version
    let text ← IO.FS.readFile path
    discard <| IO.asTask (prio := .dedicated) (s.update (v + 1) text none)
    printSafe s!"edit v={v + 1} started"
    return r
  | ["overlap", textPath, release] | ["cleanup", textPath, release] =>
    cadCloseDuringEdit s textPath release (step.startsWith "cleanup:")
    return r
  | ["wait-picture", ms] =>
    let t0 ← IO.monoMsNow
    while (← s.inFlight.get).isNone && (← IO.monoMsNow) - t0 < ms.toNat?.getD 0 do
      IO.sleep 1
    printSafe s!"pending={(← s.inFlight.get).isSome}"
    return r
  | ["wait-file", path, ms] =>
    let t0 ← IO.monoMsNow
    while !(← System.FilePath.pathExists path) && (← IO.monoMsNow) - t0 < ms.toNat?.getD 0 do
      IO.sleep 20
    printSafe s!"file {← System.FilePath.pathExists path}"
    return r
  | ["read", name] =>
    match ← folder with
    | .error e => printSafe s!"read error: {e}"
    | .ok f =>
      match ← readFile f name "scene" 1024 with
      | .ok _ => printSafe s!"read {name}: taken"
      | .missing => printSafe s!"read {name}: missing"
      | .refused why => printSafe s!"read {name}: refused: {why}"
    return r
  | ["gone", ms] =>
    let t0 ← IO.monoMsNow
    let records ← s.ended.get
    if records.isEmpty then printSafe "ended none"; return r
    repeat
      let mut ended := #[]
      let mut complete := true
      for record in records do
        match ← record.completed.get with
        | some ids => for pid in ids do ended := ended.push (pid, record.why)
        | none =>
          complete := false
          ended := ended.push (record.initial, record.why)
      let alive ← ended.filterM fun (pid?, _) => do
        let some p := pid? | return false
        return (← Ideil.Rt.IO.probeProcess p) != .gone
      if (complete && alive.isEmpty) || (← IO.monoMsNow) - t0 > ms.toNat?.getD 0 then
        unless complete do printSafe "ended pid=unknown gone=false why=shutdown incomplete"
        for (pid?, why) in ended do
          let some p := pid? | printSafe s!"ended pid=unknown gone=false why={why}"; continue
          printSafe s!"ended pid={p} gone={!alive.any (·.1 == pid?)} why={why}"
        printSafe s!"waited ms={(← IO.monoMsNow) - t0}"
        break
      IO.sleep 10
    return r
  | ["withdraw", path] =>
    printSafe s!"withdrawn={← Ideil.Project.Trust.revoke path}"
    return r
  | ["revoke", path] =>
    let ok ← Ideil.Project.Trust.revoke path
    printSafe s!"revoked={ok} closed={← stopRefused}"
    return r
  | ["sketch", i] =>
    let some c := i.toNat?.bind (r.solids[·]?) | printSafe s!"error: bad step {step}"; return r
    match ← s.sketch c.decl with
    | .ok d =>
      let entities := d.entities.map fun e =>
        let state := match e.state with
          | .fixed => "fixed" | .free => "free" | .conflict => "conflict"
        s!"{e.var}:{state}"
      let places := d.places.map fun p => s!"{p.point}@{cadRangeText p.x?},{cadRangeText p.y?}"
      printSafe s!"sketch {d.decl} v={d.version} free={d.freedom} exact={d.exact} \
        entities={",".intercalate entities.toList} places={",".intercalate places.toList}"
    | .error e => printSafe s!"error: {e}"
    return r
  | ["drag", i, serial, point, x, y] =>
    let some c := i.toNat?.bind (r.solids[·]?) | printSafe s!"error: bad step {step}"; return r
    let bits (t : String) : UInt64 := (Float.ofInt (t.toInt?.getD 0)).toBits
    match ← s.drag c.decl (serial.toNat?.getD 0) (point.toNat?.getD 0) (bits x) (bits y) with
    | .ok (v, values, note) =>
      -- in thousandths, so that the line does not depend on the last digits
      let shown := values.map fun w =>
        toString ((Float.ofBits w * 1000).round.toInt64.toInt)
      printSafe s!"drag v={v} values={",".intercalate shown.toList} note={note}"
    | .error e => printSafe s!"error: {e}"
    return r
  | "async-scene" :: _ | "async-picture" :: _ =>
    let some k := cadKindOf r (step.drop 6).copy | printSafe s!"error: bad step {step}"; return r
    return { r with pending := some (← IO.asTask (s.fetch k)) }
  | _ =>
    let some k := cadKindOf r step | printSafe s!"error: bad step {step}"; return r
    let t0 ← IO.monoMsNow
    let res ← s.fetch k
    let r ← cadPrintFetch r res
    printSafe s!"took ms={(← IO.monoMsNow) - t0}"
    return r

/-- `--cad-session [--late-ms N] [--reasks N] [--write-ms N] FILE STEP...`: opens a CAD session for
`FILE` behind the engine gate of the process's trust decision (`Ideil.Rt.Permit.ask`), as the GUI
does, runs the steps in order and prints one line for each result. It closes every session
(`closeAll`) even if a step fails. The steps: `list`; `scene:I` and `picture:I:X,Y,Z:SIZE` for
the solid `I` (`cadDeclOf`), and the same with `async-` in front, whose result `await` prints
(after the time it waited); `sketch:I`, and `drag:I:SERIAL:POINT:X:Y` for a move of its point to a
whole number of units, whose numbers are printed in thousandths;
`edit:PATH` (the next version, with the text of `PATH`), and
`async-edit:PATH`, which hands it over in a task of its own; `sleep:MS`; `pid`; `gone:MS` (waits at
most `MS` for the ended workers to be gone);
`revoke:PATH` (**Stop Trusting** of `PATH`: its trust record removed, then `stopRefused`); `starts`;
`withdraw:PATH` (remove trust before the session checks it), `shutdown` and `restart` (of the
engine while the session stays open), `wait-picture:MS` (wait at most `MS` for a picture or
scene request in flight), `current`; `close`; `overlap:PATH:RELEASE` and `cleanup:PATH:RELEASE`
(resume a header edit during close and wait for the file `RELEASE` before the signal or shutdown),
`read:NAME` (`readFile` of the scene file `NAME` in the folder of the files);
`wait-file:PATH:MS` (waits at most `MS` for `PATH` to exist). -/
def cadSession (args : List String) : IO UInt32 := do
  let rec opts (cfg : Config) : List String → Config × List String
    | "--late-ms" :: n :: rest => opts { cfg with lateMs := n.toNat?.getD cfg.lateMs } rest
    | "--reasks" :: n :: rest => opts { cfg with reasks := n.toNat?.getD cfg.reasks } rest
    | "--write-ms" :: n :: rest => opts { cfg with writeMs := n.toNat?.getD cfg.writeMs } rest
    | rest => (cfg, rest)
  let (cfg, rest) := opts {} args
  let file :: steps := rest | eprintSafe "usage: --cad-session [options] FILE STEP..."; return 1
  let file : System.FilePath := file
  try
    let s ← Session.openFor file 0 (← IO.FS.readFile file) none
      (fun _ => Ideil.Rt.Permit.ask .engine file) cfg
    let mut r : CadRun := { s }
    for step in steps do
      r ← cadStep r step
      (← IO.getStdout).flush
    return 0
  finally closeAll

-- Use the same permit and trust store as the editor. Revocation must hide both a cached
-- result and any later answer from a run that was still in progress.
private def cadPermit (mode : String) (file : System.FilePath) (editing : Bool) :
    IO UInt32 := do
  let some folder := file.parent | throw (IO.userError "missing trust folder")
  unless (← Ideil.Rt.TestHooks.get .trust) == some (folder / "folder.trust").toString do
    throw (IO.userError "expected an isolated test trust store")
  let ask := Ideil.Rt.Permit.ask .engine file
  let permit ← ask
  let (engine, pid) ← if mode == "embedded" then do
      let (eng, _) ← Ideil.Project.createEmbedded permit file
      pure (eng, pure (none : Option Nat))
    else do
      let (eng, handle, _) ← Ideil.Project.createSupervisedWith permit file (gate := ask)
      pure (eng, handle.pid?)
  try
    let .ok bytes ← Ideil.Rt.IO.readControl file | throw (IO.userError "missing CAD fixture")
    let some text := String.fromUTF8? bytes | throw (IO.userError "invalid CAD fixture")
    engine.openDoc file text
    unless ← engine.waitIdle 90000 do throw (IO.userError "not idle")
    unless (← engine.diagnostics).any (·.message.contains "volume 24, exact, not proved") do
      throw (IO.userError "no authorized measurement")
    if mode != "embedded" && (← pid).isNone then throw (IO.userError "missing worker")
    if editing then
      engine.update 1 (text ++ "run_cmd IO.sleep 500\n#cad block (vec 0 0 0) (vec 2 3 5)\n")
    unless ← Ideil.Project.Trust.revoke folder do throw (IO.userError "failed to revoke")
    unless (← permit.stillHeld).isSome && (← engine.diagnostics).isEmpty do
      throw (IO.userError "results after revocation")
    unless ← Ideil.Project.Trust.grant folder do throw (IO.userError "failed to restore")
    if mode == "embedded" then
      unless ← engine.waitIdle 90000 do throw (IO.userError "did not finish")
    else
      for _ in [0:500] do
        if (← pid).isNone then break
        IO.sleep 10
      if (← pid).isSome then throw (IO.userError "worker did not retire")
    unless (← engine.diagnostics).isEmpty do throw (IO.userError "revived expired result")
    printSafe "retired permit"
    return 0
  finally engine.shutdown

/-- Install the test hooks, then run the engine program or a test session. -/
def main (args : List String) : IO UInt32 := do
  Ideil.Rt.TestBuild.install
  if let ["--cad-permit", mode, file, state] := args then
    return ← cadPermit mode file (state == "editing")
  if let "--cad-session" :: rest := args then return ← cadSession rest
  if let ["--cad-links", dir] := args then
    try return ← LeanTests.CadLinks.main dir finally closeAll
  engineMain args
