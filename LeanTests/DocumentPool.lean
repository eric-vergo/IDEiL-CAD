/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.Engine.Pool
import Ideil.Project.Document
import Ideil.Project.Trust
import Ideil.UI.EngineBridge
import Ideil.UI.EngineWorkers
import LeanTests.SpawnClass
import LeanTests.Support.Check
import LeanTests.Support.TempDir
import Ideil.UI.Panel
import LeanTests.Support.Kept

/-!
# The document pool: a worker per open tab

Run from `LeanTests/Engine.lean`'s `main` (`ideil-engine-test`):

1. **The pool's decisions** (`pure`): keys per document and per project, insertion that replaces,
   removal, the members no tab holds (`unheld`), the level changes for the shown documents
   (`levelChanges`), the memory total; the engine label's tail with several workers
   (`poolDetail`), the view state restored on a return (`restoreDoc`), and the worker list the
   status bar's hover and *Lean: Show Engine Workers* show.
2. **The bridge** (`bridge`), with real supervised workers on two loose files: the first file's
   worker is kept, parked, while the second tab is shown; Back on the first tab reaches the same
   worker (same process) and shows its finished state with its diagnostics within 1 s, without
   elaborating it again; the label counts two workers; closing the second tab stops its worker;
   a SIGKILL of the first file's worker during its next elaboration keeps the diagnostics shown
   (the label says `stale`, the message line says the worker was restarted), a new worker
   replaces it, and the quit stops every worker. The two latencies (Back within 1 s, the new
   worker within 5 s) are checks of their own, reported not comparable above the core-count load
   (`loadBoundTime`, on times measured through `LeanTests.Support.Timing`); the functional checks
   wait without measuring the machine.

Trust is switched off for the bridge part (`Trust.override`): the temporary folder is a loose
folder this suite creates, and trust is not what it tests.
-/

namespace LeanTests.DocumentPool

open LeanTests.Support (Check withTempDir Span Stamp timeOf waitUntil loadBoundTime)
open Ideil.UI Ideil.Engine

/-! ## 1. Decisions -/

/-- A stand-in engine (nothing runs). -/
def nullEngine : Engine where
  openDoc _ _ := pure ()
  update _ _ := pure ()
  status := pure { busy := false, progressLine := none, lastError := none, label := "",
                   finished := some 0 }
  diagnostics := pure #[]
  goalsAt _ := pure none
  waitIdle _ := pure true
  restart := pure ()
  shutdown := pure ()

/-- An engine whose `memoryMb` is `mb?`. -/
def memEngine (mb? : Option Nat) : Engine := { nullEngine with memoryMb := pure mb? }

/-- The pool's pure decisions and the bridge's pure helpers. -/
def pure' (check : Check) : IO Unit := do
  check "pool: a supervised document is its own key, a per-project engine its root's"
    (keyFor .perDocument "/w/A.lean" (some "/w") == "/w/A.lean" &&
     keyFor .perProject "/w/A.lean" (some "/w") == "project:/w" &&
     keyFor .perProject "/x/L.lean" none == "project:/x/L.lean") ""
  let m (k : String) (mb? : Option Nat := none) : Pool.Member Nat :=
    { key := k, engine := memEngine mb?, state := 0 }
  let (p, r1) := (({} : Pool Nat).insert (m "/a")).1.insert (m "/b")
  let (p, r2) := p.insert { m "/a" with state := 7 }
  check "pool: inserting under a kept key replaces the member and hands the old one back"
    (r1.isNone && r2.map (·.state) == some 0 && p.size == 2 &&
     (p.find? "/a").map (·.state) == some 7 && p.keys == #["/a", "/b"]) s!"{p.keys}"
  let (p2, gone) := p.erase "/a"
  check "pool: erase removes the member and returns it"
    (gone.isSome && p2.keys == #["/b"] && !p2.contains "/a") s!"{p2.keys}"
  check "pool: the members no open tab holds"
    (p.unheld #["/b", "/c"] == #["/a"] && (p.unheld #["/a", "/b"]).isEmpty) ""
  let lc := p.levelChanges #["/b"]
  let p3 := lc.foldl (fun q (k, l) => q.setLevel k l) p
  check "pool: a document not shown is parked, a shown one active, each level sent once"
    (lc == #[("/a", true)] && (p3.levelChanges #["/b"]).isEmpty &&
     p3.levelChanges #["/a"] == #[("/a", false), ("/b", true)]) s!"{lc}"
  -- a nested project with a member of its own: its documents do not hold the outer one
  let nest := ((({} : Pool Nat).insert (m "project:/w")).1.insert (m "project:/w/blueprint")).1
  check "pool: a nested project's document holds its own member, not the outer project's"
    (nest.unheld #["/w/blueprint/A.lean"] == #["project:/w"] &&
     (nest.unheld #["/w/A.lean", "/w/blueprint/A.lean"]).isEmpty &&
     nest.levelChanges #["/w/blueprint/A.lean"] == #[("project:/w", true)])
    s!"{nest.unheld #["/w/blueprint/A.lean"]}"
  let q := ((({} : Pool Nat).insert (m "/a" (some 3000))).1.insert (m "/b" (some 2500))).1
  let us ← q.usage
  check "pool: the memory of every member and the total"
    (us.map (·.mb?) == #[some 3000, some 2500] && Pool.totalMb us == some 5500 &&
     Pool.totalMb #[] == none) s!"{repr us}"
  check "label: one worker keeps the worker's own tail; several give their count and total"
    (EngineBridge.poolDetail " (pid 12) rss=300M" 1 (some 300) == " (pid 12) rss=300M" &&
     EngineBridge.poolDetail " (pid 12) rss=300M" 3 (some 900) == " (pid 12, 3 workers) rss=900M" &&
     EngineBridge.poolDetail "" 2 none == " (2 workers)")
    (EngineBridge.poolDetail " (pid 12) rss=300M" 3 (some 900))
  let snap : EngineBridge.Local :=
    { version := 4, lastDiags := #[{ range := ⟨⟨1, 0⟩, ⟨1, 3⟩⟩, severity := .error,
                                     message := "x" }],
      openCheckDone := true, projectShown := true, toolchainTag := " [v4.34.1]",
      lastCheckLabel := some "check: ✓", label := "supervised idle", wasBusy := false }
  let cur : EngineBridge.Local := { path := "/a", wasBusy := true, label := "" }
  let r := EngineBridge.restoreDoc cur snap
  check "return: the document's view state comes back, the engine is read afresh"
    (r.version == 4 && r.lastDiags.size == 1 && r.openCheckDone && r.projectShown &&
     r.toolchainTag == " [v4.34.1]" && r.lastCheckLabel == some "check: ✓" && r.wasBusy &&
     r.label == "" && r.path == "/a") ""
  let ws : Array EngineWorker := #[{ file := "/w/src/A.lean", mb? := some 3104, parked := false },
    { file := "/w/B.lean", mb? := some 2900, parked := true },
    { file := "/elsewhere/C.lean", mb? := none, parked := true }]
  let s : State :=
    { engineWorkers := ws, tree := { root := "/w" }, engineLabel := "supervised idle" }
  let hov := (EngineWorkers.hoverText s).getD ""
  check "hover: the workers, their files and memory, and the total"
    (hov.startsWith "3 engine workers, 6004 MB resident in total\nsrc/A.lean  3104 MB\nB.lean  \
       2900 MB (parked)\nC.lean  … (parked)\nPages the workers share" &&
     (EngineWorkers.hoverText { s with engineWorkers := #[] }).isNone) hov
  check "command: Lean: Show Engine Workers lists them on the message line"
    (EngineWorkers.message s == "3 engine workers, 6004 MB resident in total: src/A.lean  \
       3104 MB, B.lean  2900 MB (parked), C.lean  … (parked)" &&
     EngineWorkers.message { s with engineWorkers := #[] } ==
       "No engine workers are kept (supervised engine)") (EngineWorkers.message s)
  let srv : State := { s with engineWorkers := #[{ file := "/w", mb? := some 1200, parked := false,
                                                   server := true }] }
  check "hover: a project's Lean server is named as such, one worker without the shared note"
    (EngineWorkers.hoverText srv ==
      some "1 engine worker, 1200 MB resident in total\nLean server: w  1200 MB\n\
        Click: Restart Engine")
    (toString (EngineWorkers.hoverText srv))

/-! ## 2. The bridge -/

/-- The worker pid in an engine label (`(pid N)` or `(pid N, K workers)`). -/
def pidIn (label : String) : Option Nat :=
  match label.splitOn " (pid " with
  | _ :: rest :: _ => (rest.takeWhile Char.isDigit).toString.toNat?
  | _ => none

/-- Whether process `pid` is alive (`ps -p`: exit status 0 with the pid, 1 with nothing). Any
other answer of `ps` throws, so a probe that failed is never read as "gone" by a check that a
process ended. -/
def alive (pid : Nat) : IO Bool := do
  let some o ← Ideil.Rt.IO.runUngated
    { cmd := "/bin/ps", args := #["-o", "pid=", "-p", toString pid] }
    | throw <| IO.userError s!"ps -p {pid} did not answer"
  let shown := o.stdout.trimAscii.toString
  if o.exitCode == 0 && shown == toString pid then return true
  if o.exitCode == 1 && shown.isEmpty then return false
  throw <| IO.userError s!"ps -p {pid}: exit status {o.exitCode}, {shown} {o.stderr}"

/-- What the bridge's polls reported, accumulated: the label, the diagnostics, the messages and
the worker list. -/
structure Seen where
  /-- The last engine label. -/
  label : String := ""
  /-- Every label sent. -/
  labels : Array String := #[]
  /-- The last diagnostics. -/
  diags : Option (Array Diag) := none
  /-- Every diagnostics update. -/
  diagUpdates : Array (Array Diag) := #[]
  /-- Every message. -/
  messages : Array String := #[]
  /-- The last worker list. -/
  workers : Option (Array EngineWorker) := none

/-- Polls `hk` once with state `s`, folding the updates for `s`'s document into `seen`. -/
def pollOnce (hk : Hooks) (s : State) (seen : IO.Ref Seen) : IO Unit := do
  for u in ← hk.poll s do
    if u.path.any (· != s.doc.path) then continue
    seen.modify fun v => Id.run do
      let mut v := v
      if let some l := u.engineLabel then v := { v with label := l, labels := v.labels.push l }
      if let some d := u.diagnostics then
        v := { v with diags := some d, diagUpdates := v.diagUpdates.push d }
      if let some m := u.message then v := { v with messages := v.messages.push m }
      if let some w := u.workers then v := { v with workers := some w }
      return v

/-- Polls `hk` with state `s` every 20 ms, folding the updates for `s`'s document into `seen`,
until `done` holds or `ms` passed; then whether `done` holds of `seen` (a read of the state the
polls left, made after the wait). -/
def pollUntil (hk : Hooks) (s : State) (seen : IO.Ref Seen) (done : Seen → Bool)
    (ms : Nat := 60000) : IO Bool := do
  LeanTests.Support.waitUntil (stepMs := 20) (limitMs := ms) do
    pollOnce hk s seen
    return done (← seen.get)
  return done (← seen.get)

/-- Polls `hk` with state `s` every 20 ms, folding the updates into `seen` (the bridge parks a
worker only in its polls), until the priorities of process `pid` satisfy `ok` or `ms` passed; the
last reading. -/
def pollForLevel (hk : Hooks) (s : State) (seen : IO.Ref Seen) (pid : Nat) (ok : Array Nat → Bool)
    (ms : Nat := 30000) : IO (Array Nat) := do
  let stop := (← IO.monoMsNow) + ms
  let mut p ← LeanTests.SpawnClass.priorities pid
  while !(ok p && !p.isEmpty) && (← IO.monoMsNow) < stop do
    pollOnce hk s seen
    IO.sleep 20
    p ← LeanTests.SpawnClass.priorities pid
  return p

/-- The document's finished state: the label idle and the one error of the file shown. -/
def finished (v : Seen) : Bool :=
  v.label.startsWith "supervised idle" && (v.diags.map (·.size)) == some 1

/-- The bridge on two loose files (see the module docstring, part 2). -/
def bridge (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let a := tmp / "A.lean"
  let b := tmp / "B.lean"
  -- A takes about 3 s to check (the sleep comes before its one error), B checks at once
  IO.FS.writeFile a "#eval IO.sleep 3000\ndef a : Nat := 1\nexample : a = 2 := rfl\n"
  IO.FS.writeFile b "def b : Nat := 2\nexample : b = 3 := rfl\n"
  let load (f : System.FilePath) : IO EditorDoc := do
    return (← readEditorDoc f).withLang
  let da ← load a
  let db ← load b
  let sA : State := { docs := #[da, db], active := 0, cols := 120, rows := 30,
                      tree := { root := tmp } }
  let sB : State := { sA with active := 1 }
  let br ← EngineBridge.new { kind := .supervised, checker := .off } a
  let hk := EngineBridge.hooks br
  let seen ← IO.mkRef ({} : Seen)
  try
    hk.onOpen sA
    let okA ← pollUntil hk sA seen finished
    let pidA? := pidIn (← seen.get).label
    check "pool bridge: the first file is checked by its worker" (okA && pidA?.isSome)
      (← seen.get).label
    -- the second tab
    seen.set {}
    hk.onDocSwitched sB
    let okB ← pollUntil hk sB seen finished
    let pidB? := pidIn (← seen.get).label
    check "pool bridge: the second file gets a worker of its own"
      (okB && pidB?.isSome && pidB? != pidA?) s!"{pidA?} {pidB?}"
    let pA := pidA?.getD 0
    let pr ← pollForLevel hk sB seen pA LeanTests.SpawnClass.isParked
    check "pool bridge: the first file's worker is kept, parked, while the second is shown"
      ((← alive pA) && LeanTests.SpawnClass.isParked pr) s!"{pr}"
    -- Back
    seen.set {}
    let (back, backTime) ← timeOf do
      hk.onDocSwitched sA
      pollUntil hk sA seen finished 30000
    let v ← seen.get
    check "pool bridge: Back reaches the same worker, finished with its diagnostics"
      (back && pidIn v.label == pidA?) s!"{v.labels}"
    -- the latency: not comparable above the core-count load (the parked worker waits for a core)
    loadBoundTime check
      "pool bridge: Back reaches the same worker, finished with its diagnostics, within 1 s"
      backTime (Span.ofMs 1000) s!"{v.labels}"
    check "pool bridge: nothing is elaborated again on Back (no progress line, no empty list)"
      (!v.labels.any (·.contains " L") && !v.diagUpdates.any (·.isEmpty)) s!"{v.labels}"
    let pr ← pollForLevel hk sA seen pA (·.any (· ≥ 33))
    check "pool bridge: the shown document's worker is active again" (pr.any (· ≥ 33)) s!"{pr}"
    let two ← pollUntil hk sA seen (fun v => v.label.contains "2 workers" &&
      (v.workers.map (·.size)) == some 2) 5000
    check "pool bridge: the label counts both workers and the list names both files"
      (two && ((← seen.get).workers.getD #[]).any (·.file == b.toString)) (← seen.get).label
    -- close the second tab
    let sOne : State := { sA with docs := #[da], active := 0 }
    let pB := pidB?.getD 0
    let closed ← pollUntil hk sOne seen (fun _ => false) 600
    waitUntil (do discard <| hk.poll sOne; return !(← alive pB)) 10000 (stepMs := 50)
    check "pool bridge: closing a tab stops its worker, the other is kept"
      (!closed && !(← alive pB) && (← alive pA) &&
        (← br.sh.pool.get).keys == #[a.toString]) s!"{(← br.sh.pool.get).keys}"
    -- the worker dies during its next elaboration: an edit, then SIGKILL once the list shows the
    -- error of the edited text while it is still checked (its error is above a sleep of 8 s; the
    -- list can be empty before that, as the worker has not reached the error)
    seen.set { diags := some ((← seen.get).diags.getD #[]) }
    let text := "def a : Nat := 1\nexample : a = 3 := rfl\n#eval IO.sleep 8000\n-- edited\n"
    let sEd : State := sOne.modifyDoc fun d => { d with buf := Ideil.Core.Buffer.ofString text }
    hk.onDocChanged sEd
    let errorShown (v : Seen) : Bool :=
      v.diagUpdates.back?.any fun ds => ds.size == 1 && ds.all (·.start.line == 1)
    let busy ← pollUntil hk sEd seen
      (fun v => v.label.startsWith "supervised ⟳" && errorShown v) 30000
    -- from here on the updates are those after the kill
    seen.modify ({ · with diagUpdates := #[] })
    let tKill ← Stamp.now
    discard <| Ideil.Rt.IO.sysKill pA.toUInt64 9
    let shownBefore := ((← seen.get).diags.map (·.size)).getD 0
    let again ← pollUntil hk sEd seen (fun v => (pidIn v.label).any (· != pA)) 60000
    let respawn ← tKill.elapsed
    let done ← pollUntil hk sEd seen finished 60000
    let v ← seen.get
    check "pool bridge: a killed worker is replaced for its document"
      (busy && again && done) s!"{v.labels}"
    loadBoundTime check "pool bridge: a killed worker is replaced within 5 s" respawn
      (Span.ofMs 5000)
    check "pool bridge: its diagnostics stay, marked stale, until the new worker is idle"
      (shownBefore == 1 && !v.diagUpdates.any (·.isEmpty) &&
        v.labels.any (·.contains " stale") && !v.label.contains "stale")
      s!"{v.diagUpdates.map (·.size)} {v.labels}"
    check "pool bridge: the message line says the worker was restarted"
      (v.messages.contains EngineBridge.workerRestartedMessage) s!"{v.messages}"
    let pNew := (pidIn v.label).getD 0
    hk.onQuit
    check "pool bridge: the quit stops every worker" (!(← alive pNew) && !(← alive pA)) ""
  catch e =>
    hk.onQuit
    check "pool bridge: no exception" false (toString e)

/-! ## 3. Returns after a build and with kernel results -/

/-- A kept document's view state with `diags` and a checker verdict of op epoch `ep`.
`statuses?` is the declaration table from the check that returned that verdict. -/
def keptSnap (path : System.FilePath) (diags : Array Diagnostic) (ep : Nat := 0)
    (statuses? : Option DeclStatuses := none) : EngineBridge.Local :=
  { path, kind := .supervised, version := 1, lastDiags := diags, label := "supervised idle",
    wasBusy := false,
    lastVerdict? := some (ep, { outcome := .accepted, accepted := 1, statuses? }) }

/-- The import error a worker shows when an import is not built (an error on the first line). -/
def importError : Diagnostic :=
  { range := ⟨⟨0, 0⟩, ⟨0, 12⟩⟩, severity := .error, message := "object file of B does not exist" }

/-- The pure rules of a return: the restart a build marked, the kernel results moved to the
switch's epoch when the kept engine holds the same text. -/
def returnRules (check : Check) : IO Unit := do
  let snap := { keptSnap "/w/A.lean" #[importError] with restartAt := some 0 }
  let cur : EngineBridge.Local := { path := "/w/A.lean", wasBusy := true }
  check "return: a restart marked in the view state is carried into the shown document"
    ((EngineBridge.restoreDoc cur snap).restartAt == some 0) ""
  let r := EngineBridge.restoreKernel cur snap 7 true
  let r' := EngineBridge.restoreKernel cur snap 7 false
  check "return: the kernel verdict comes back at the switch's epoch when the text is the same"
    ((r.lastVerdict?.map (·.1)) == some 7 && r'.lastVerdict?.isNone) ""
  check "after a build: an import error or an import warning asks for a restart, others not"
    (EngineBridge.needsRestartAfterBuild snap &&
     EngineBridge.needsRestartAfterBuild { cur with projectWarning := true } &&
     !EngineBridge.needsRestartAfterBuild
       (keptSnap "/w/A.lean" #[{ importError with range := ⟨⟨3, 0⟩, ⟨3, 4⟩⟩ }])) ""

/-- A build of a workspace marks a restart in every kept document of it whose imports failed,
not in the shown one, not in a healthy one, not in another workspace's. -/
def buildMarks (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let other := tmp / "other"
  IO.FS.createDirAll other
  let br ← EngineBridge.new { kind := .supervised, checker := .off } (tmp / "A.lean")
  let add (name : String) (root : System.FilePath) (diags : Array Diagnostic) : IO Unit :=
    LeanTests.Support.keptEngine br (root / name).toString nullEngine none fun guard =>
      { kind := .supervised, root := some root, snap := some (keptSnap (root / name) diags),
        guard }
  add "Broken.lean" tmp #[importError]
  add "Shown.lean" tmp #[importError]
  add "Fine.lean" tmp #[]
  add "Far.lean" other #[importError]
  EngineBridge.markRestartAfterBuild br tmp (tmp / "Shown.lean").toString
  let marked (k : System.FilePath) : IO Bool := do
    return ((← br.sh.pool.get).find? k.toString).any fun m =>
      m.state.snap.any (·.restartAt.isSome)
  check "after a build: a hidden kept worker with an import error of that workspace restarts \
      when shown"
    ((← marked (tmp / "Broken.lean")) && !(← marked (tmp / "Shown.lean")) &&
     !(← marked (tmp / "Fine.lean")) && !(← marked (other / "Far.lean"))) ""

/-- Back on a kept document whose check had finished: the declaration statuses asked for after
the return carry its kernel marks and positions, even when the incremental reply puts the same
name elsewhere. A verdict without its declaration table cannot supply those marks. -/
def kernelReturn (check : Check) (judged : Bool) (stale : Bool := false) : IO Unit :=
    withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let a := tmp / "A.lean"
  let b := tmp / "B.md"
  IO.FS.writeFile a "theorem t : True := trivial\n"
  IO.FS.writeFile b "notes\n"
  let load (f : System.FilePath) : IO EditorDoc := do
    return (← readEditorDoc f).withLang
  let sA : State := { docs := #[← load a, ← load b], active := 0, cols := 120, rows := 30,
                      tree := { root := tmp } }
  let sB : State := { sA with active := 1 }
  let ds : DeclStatuses :=
    { decls := #[{ name := "t", constants := #[`t], kind := .theorem,
                   range := ⟨⟨0, 0⟩, ⟨0, 27⟩⟩, selection := ⟨⟨0, 8⟩, ⟨0, 9⟩⟩,
                   status := .accomplished }],
      version := 1, coveredThroughLine := 1, complete := true }
  let br ← EngineBridge.new { kind := .supervised, checker := .off } b
  let hk := EngineBridge.hooks br
  -- A's kept engine, holding the text of its tab at its generation, with the view state of when it
  -- was left
  let incremental := { ds with decls := ds.decls.map fun d =>
    { d with selection := ⟨⟨0, 4⟩, ⟨0, 5⟩⟩ } }
  let statuses? := if judged then some ds else none
  let eng : Engine := { nullEngine with declStatus := pure (some incremental) }
  let source := sA.cur.checkSource?.map fun src =>
    if stale then { src with serial := src.serial + 1 } else src
  let snap := { keptSnap a #[] 0 statuses? with
    sentGen := some sA.cur.editGen, sentLines := sA.buf.lines, checkSource? := source }
  LeanTests.Support.keptEngine br a.toString eng (some a) fun guard =>
    { kind := .supervised, root := none, text := EngineBridge.stateText sA,
      gen := some sA.docs[0]!.editGen, snap := some snap, guard }
  try
    hk.onOpen sB
    discard <| hk.poll sB
    hk.onDocSwitched sA
    let stop := (← IO.monoMsNow) + 5000
    let mut kernels : Array UIKernelState := #[]
    let mut columns : Array Nat := #[]
    while kernels.isEmpty && (← IO.monoMsNow) < stop do
      for u in ← hk.poll sA do
        if let some d := u.declStatus then
          kernels := d.decls.map (·.kernel)
          columns := d.decls.map (·.sel.col)
      IO.sleep 20
    if stale then
      check "return: the same text at another publication has no cached kernel mark"
        (source.isSome && kernels == #[.notRun] && columns == #[4]) s!"{repr kernels}, {columns}"
    else if judged then
      check "return: the kept document's kernel marks are back in its declaration statuses"
        (kernels == #[.verified]) s!"{repr kernels}"
      check "return: the mark stays at the checked selection after the incremental answer"
        (columns == #[8]) s!"{columns}"
    else
      check "return: no kernel mark from a verdict without the declarations it judged"
        (kernels == #[.notRun] && columns == #[4]) s!"{repr kernels}, {columns}"
  finally hk.onQuit

/-- Every check of the module. -/
def run (check : Check) : IO Unit := do
  pure' check
  returnRules check
  buildMarks check
  let old ← Ideil.Project.Trust.override.get
  Ideil.Project.Trust.override.set (some .off)
  try
    kernelReturn check true
    kernelReturn check false
    kernelReturn check true (stale := true)
    bridge check
  finally Ideil.Project.Trust.override.set old

end LeanTests.DocumentPool
