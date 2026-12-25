/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Std.Sync.Mutex
import Std.Data.HashMap
import Ideil.Engine.Types
import Ideil.Engine.Protocol
import Ideil.Engine.Client
import Ideil.Rt.IO
import Ideil.Rt.Permit
import Ideil.Rt.Qos
import Ideil.Rt.Proc

/-!
# Supervised engine

The embedded engine in a child process (`ideil-engine --serve`, `Ideil.Engine.Worker`). It is driven
as `Ideil.Engine.External` drives `lean --server`:

* a reader task resolves request promises, and puts the pushed `status` and `diagnostics` of the
  worker into refs (thus, `status` and `diagnostics` never block);
* a stderr task keeps the last lines for crash reports;
* a waiter task reaps the child.

Each `Engine` field is one `Req` and one `Resp`. An answer that is not there, late or of the wrong
kind gives the default of the field.

## Main definitions

* `create`: starts the worker and returns the `Engine`.
* `createWith`, `Handle`: the same, with the handle that sends the requests that are not `Engine`
  fields and ends the worker at once.
* `Fallback`: the worker to change to when the first one cannot start.
* `State`, `Conn`: the state of the supervisor, and its connection to the current worker.
* `WatchCfg`, `WatchSample`, `WatchAct`, `watchDecide`, `StuckPoll`, `StuckRun`, `stuckStep`,
  `stuckDecide`: the policy of the watchdog, as pure functions.
* `findWorker`: where the worker executable is.

## Implementation notes

Memory: a process never frees imported environments. Thus, each operation that imports again starts
a new worker instead. These operations are:

* `restart`;
* an `openDoc` after the first one;
* an `update` whose `import` lines are different (`IDEIL_WORKER_RESPAWN_ON_HEADER`, default `1`);
* the RSS watchdog (`IDEIL_WORKER_RSS_POLL_MS`, default 3000, and `0` turns it off). The rule is in
  "Watchdog policy" below. The worker must be idle with no request in progress. Then growth over the
  baseline after the import, or the hard cap, gives a new worker with `status.note?`.

A new worker gets the current document again (`openDoc`, then `update` to the current version).

The same poll replaces a worker that continues to use CPU when it is idle after an update. An
example is an `#eval` loop, which never checks for cancellation. The poll counts CPU time. Thus, it
also finds a loop that gets only part of a core on a busy machine (`stuckStep`). It does not replace
a worker in which leancad only computes solids of the present text (`StuckPoll.explained`).

When a scratch evaluation is pending, `evalScratch` samples the RSS of the worker every
`IDEIL_SCRATCH_RSS_POLL_MS` (500). It replaces the worker when the RSS grew by more than
`IDEIL_SCRATCH_RSS_MB` over its RSS at the start, and answers `scratchRssRestartedMsg`. (The default
is 8192, and `off` turns it off.)

A worker that stops is reported one time in `status.lastError`
(`worker exited (exit code N): <stderr tail>`). Pending requests answer their defaults, and a
request to a dead worker is refused at once. `restart` starts a new worker.

A launcher that cannot start its worker is replaced by the worker of the fallback, with the current
document, after its requests failed. (`Fallback` applies to the launcher of the shared-runtime
worker, `Ideil.Engine.SharedRuntime`.) `waitIdle` waits for that worker. A worker that did not say
`hello` in `helloMs` gets the label `[no answer]` and one note. (On macOS, an example is a worker
that waits for a permission prompt.)

Scheduling: the worker runs its threads at the priority of user-initiated. `Engine.setParked true`
lowers them to the priority of utility (SIGUSR1 to the worker, `Ideil.Rt.Qos.park`), and `false`
raises them again. The choice is kept in `State.parked`, and sent after the worker said `hello`
(before that, the signal ends the worker). Thus, a new worker also gets it.

Locks: `mutLock` puts each mutation and each new worker in sequence (the UI thread and the watchdog
both start new workers). Each line to the worker is written under the write lock of the client.

## References

* `docs/design/engine-worker.md`: why a process never frees an imported environment.
* `docs/design/frame-pacing.md`: the scheduling classes of the worker.
-/

namespace Ideil.Engine.Supervised

open Ideil.Engine.Protocol Ideil.Rt.IO

/-- The connection to one worker: its `Client.Link` (generation, liveness, exit code, end of
stderr), and the child and its stdin. Also what the supervisor records for each worker. -/
structure Conn extends Client.Link where
  /-- The authority for this generation, including its later output. -/
  permit : Ideil.Rt.Permit .engine
  /-- Once a refusal is observed it applies to this worker until it exits. -/
  revoked : IO.Ref (Option String)
  /-- The worker process. -/
  child : Child
  /-- The worker's stdin, where requests are written (under the client's write lock). -/
  stdin : Fd
  /-- Mutations sent to this worker (`Notify.*.seq` older than this are stale). -/
  seq : IO.Ref Nat
  /-- True if the worker has a document (the next `openDoc` respawns). -/
  hasDoc : IO.Ref Bool
  /-- When this worker was spawned (ms, `IO.monoMsNow`). -/
  spawnedMs : Nat
  /-- When the waiter saw the worker exit (ms, `IO.monoMsNow`). It is set before
  `Client.Link.exitCode`. -/
  exitedMs : IO.Ref (Option Nat)
  /-- When a write to the worker failed (`IO.monoMsNow`), before the exit report. -/
  writeFailedMs : IO.Ref (Option Nat)
  /-- RSS (MB) when its first elaboration after an import went idle. -/
  baseline : IO.Ref (Option Nat)
  /-- The RSS (MB) at the last idle poll that came after work (an update or a request). The growth
  rule measures from here. `none` means: use `baseline`. -/
  idleRef : IO.Ref (Option Nat)
  /-- True if the worker said `hello` (it started). -/
  hello : IO.Ref Bool
  /-- The process id of the worker. It is the id of the spawned child until `hello`, then the id
  that `hello` reports. They are different when the worker of a test (`findWorker`) is a wrapper
  that starts the worker as its own child. The watchdog must sample the worker, not the wrapper. -/
  pid : IO.Ref Nat

private def Conn.refusal (c : Conn) : IO (Option String) := do
  if let some why ← c.revoked.get then return some why
  if let some why ← c.permit.stillHeld then c.revoked.set (some why)
  c.revoked.get

/-- The worker to start instead when the current one cannot start. A shared-runtime worker whose
launcher exits with `code` before the worker said `hello` is replaced by `exe` with `args`.
`onSwitch` (given the stderr tail of the launcher) returns the message to show. -/
structure Fallback where
  /-- The launcher's exit status that means "could not start" (not a crash of the worker). -/
  code : UInt32
  /-- The program to run instead. -/
  exe : String
  /-- Its command line after the program. -/
  args : Array String
  /-- Records the switch and returns the one-time message (`none`: no message). -/
  onSwitch : String → IO (Option String)

/-- The supervisor's state, shared by the UI thread, the reader and stderr tasks of the current
worker and the watchdog. -/
structure State where
  /-- The worker executable and its command line after it (the command line of the worker starts
  with `--serve`). After a launch failed, these are those of the fallback. -/
  cmd : IO.Ref (String × Array String)
  /-- The worker to change to when the launch fails (`Fallback`). It is `none` after it was used. -/
  fallback : IO.Ref (Option Fallback)
  /-- Set from the switch to the fallback until its worker is started (`waitIdle` waits). -/
  switching : IO.Ref Bool
  /-- The worker whose end caused the change to the fallback (its generation), and the message. Its
  reader starts the worker of the fallback after it failed the requests that it had. -/
  relaunch : IO.Ref (Option (Nat × Option String))
  /-- The goal timeout (ms). Queries wait `queryTimeout`, which comes from it. -/
  goalTimeoutMs : Nat
  /-- Replace the worker when an `update` changes the import header
  (`IDEIL_WORKER_RESPAWN_ON_HEADER`, on unless `0`). -/
  respawnOnHeader : Bool
  /-- The current worker. It is `none` before the first spawn, after a kill and after a failed
  spawn. -/
  conn : IO.Ref (Option Conn)
  /-- Whether shutdown is being observed and the `Conn.pid` references, newest first. Keep
  only this start (even after detachment) until observation begins, then also any replacements
  until shutdown. A late `hello` from an older worker updates only its own reference. -/
  spawnPids : IO.Ref (Bool × List (Option (IO.Ref Nat)))
  /-- The ids (from 1, and mutations also use them), the pending requests, the write lock, the
  generations and the stderr tail. -/
  client : Client.Client Nat Resp
  /-- Puts mutations in sequence, because the UI thread and the RSS watchdog both start new workers.
  -/
  mutLock : Std.Mutex Unit
  /-- True if the worker is parked (`Engine.setParked`): its threads at utility's priority. -/
  parked : IO.Ref Bool
  /-- The document as the editor last gave it: path, version and text (what a respawn replays). -/
  current : IO.Ref (Option (System.FilePath × Nat × String))
  /-- `Protocol.importKey` of the current text. -/
  headerKey : IO.Ref String
  /-- The `busy` of the worker, from its latest current push. A mutation sets it at once. -/
  busy : IO.Ref Bool
  /-- The version that the current worker stated as finished (`EngineStatus.finished` of its latest
  current push). It is kept only when it is the version that the worker was last given. It is kept
  with the import that it rests on (`EngineStatus.imported?`) and the generation of the worker that
  stated it (`Conn.gen`). Each mutation, start, kill and end of a worker clears it. `status` reports
  a finished check only from this value, and only for the generation of the present worker. -/
  finished : IO.Ref (Option (Nat × Option Nat × Nat))
  /-- The worker's `progressLine`, from its latest current push. -/
  progressLine : IO.Ref (Option Nat)
  /-- The worker's own `lastError` (from `Notify.status`). -/
  workerError : IO.Ref (Option String)
  /-- The computations of leancad that run in the worker, from its latest current push. -/
  computing : IO.Ref Computing
  /-- What the re-check in the worker does now, from its latest current push. -/
  checking : IO.Ref (Option Ideil.Kernel.Verify.Stage)
  /-- The worker's diagnostics, from its latest current push (`Engine.diagnostics`). -/
  diags : IO.Ref (Nat × Nat × Array Diagnostic)
  /-- A failure at the level of the supervisor (the worker stopped, or the spawn failed). -/
  lastError : IO.Ref (Option String)
  /-- The one-shot note for `EngineStatus.note?` (why the worker was replaced). -/
  note : IO.Ref (Option String)
  /-- The worker's RSS (MB) at the watchdog's last sample, shown in the status label. -/
  rssMb : IO.Ref (Option Nat)
  /-- Set by `shutdown`: the watchdog stops and nothing respawns a worker any more. -/
  stopped : IO.Ref Bool
  /-- When the last `update` was sent (cleared by a respawn): the stuck-worker rule. -/
  updateSentMs : IO.Ref (Option Nat)
  /-- Each mutation and each request sent increases it by one. The watchdog measures its reference
  RSS again at the first idle poll after a change. -/
  workEpoch : IO.Ref Nat
  /-- The first line in the output of the current worker that reads as Lean's report of a stack
  overflow, in the words of the exit report (`overflowReport?`). A process that the worker started
  can write such a line too. -/
  overflowLine : IO.Ref (Option String)
  /-- A worker that did not say `hello` this long after its spawn is reported as not responsive
  (`IDEIL_WORKER_HELLO_MS`, default 10 000). -/
  helloMs : Nat := 10000
  /-- Environment overrides for the worker (tests: a fault for a test build of the worker). -/
  env : Array (String × Option String) := #[]
  /-- The lines written to the standard input of each worker before any request: the build
  products in Lake's artifact cache that the command line announces (`--import-arts N`,
  `Worker.importArtsLines`), too long for a command line. -/
  preamble : Array String := #[]
  /-- The current worker got the note that it is not responsive. -/
  helloWarned : IO.Ref Bool
  /-- The RSS growth (MB) that a scratch evaluation can add to the worker before the worker is
  replaced (`IDEIL_SCRATCH_RSS_MB`, default 8192). `off` or `0` gives `none`, that is, no limit. -/
  scratchRssCapMb : Option Nat := some 8192
  /-- How often (ms) the engine samples the RSS of the worker when a scratch evaluation is pending
  (`IDEIL_SCRATCH_RSS_POLL_MS`, default 500). -/
  scratchPollMs : Nat := 500
  /-- The engine asks this before each worker start, after the old worker was killed. This is the
  first start, and each replacement: a restart, a later `openDoc`, a change of the header, or the
  watchdog. It gives the proof that workspace trust permits an engine for the folder now
  (`Ideil.Rt.Permit.ask .engine`). It throws when trust does not permit it. No worker starts without
  the permit that it gives. -/
  gate : IO (Ideil.Rt.Permit .engine)
  /-- How long (ms) the write of one message to a worker can take before the worker is ended
  (`Client.Link.watchWrites`, `stoppedReadingNote`); `none`: no bound. -/
  writeDeadlineMs? : Option Nat := none

/-- Appended to the status label when the worker did not say `hello`. -/
def noAnswerTag : String := " [no answer]"
/-- The error a shut-down engine reports (`status`), and why it starts no worker any more: its
document is never shown as checked. -/
def stoppedError : String := "worker shut down: this engine checks nothing any more"
/-- The status detail for a worker that has not said `hello`. -/
def noAnswerNote : String := "worker not responding"
/-- The one-time note for a worker that did not say `hello` and used almost no CPU after it started
(`idleSince`). It waits for something, as a process does when macOS asks the user for a permission.
-/
def stalledNote : String :=
  "worker not responding: it has used no CPU since it started, as when a macOS permission \
    prompt is waiting for an answer"
/-- The one-time note for a worker that did not say `hello` but did work after it started. It is
still in the process of loading (the machine is busy). -/
def slowStartNote : String :=
  "worker not responding yet: it is still starting (the machine is busy)"

/-- True if a process that used `cpuMs` of CPU time in the `elapsedMs` after it started is idle.
That is, it waits and does not work: it used no more than its start costs (250 ms), or under 5 % of
the time. -/
def idleSince (cpuMs elapsedMs : Nat) : Bool := cpuMs ≤ 250 || cpuMs * 20 < elapsedMs

/-- The one-time note for worker `pid`, started `elapsedMs` ago, that did not say `hello`. The note
is `stalledNote` when its CPU time says that it is idle, and `slowStartNote` when it did work. It is
`noAnswerNote` when its CPU time cannot be read. -/
def noAnswerNoteFor (pid elapsedMs : Nat) : IO String := do
  match ← Ideil.Rt.Proc.sample pid with
  | some (_, some cpu) => return if idleSince cpu elapsedMs then stalledNote else slowStartNote
  | _ => return noAnswerNote

/-- True if `c` is still the current worker (it was not replaced or killed in the meantime). -/
def isCurrent (st : State) (c : Conn) : IO Bool :=
  return (← st.conn.get).map (·.gen) == some c.gen

/-- The start of the error of the engine after a failed write to the worker. The exit report
replaces that error. -/
def writeFailedText : String := "write to worker failed"

/-- Writes one line to the stdin of `c` under the write lock. A failed write sets `lastError`,
unless it is already set. -/
def writeLine (st : State) (c : Conn) (line : String) : IO Unit :=
  st.client.write c.toLink (c.stdin.writeAll (Client.lineFrame line)) fun e => do
    -- the reader reports the exit; a write error alone (EPIPE) means the same
    if (← st.lastError.get).isNone then
      c.writeFailedMs.set (some (← IO.monoMsNow))
      st.lastError.set (some s!"{writeFailedText}: {e}")

/-- Sends request `id` to the current worker. Without a current worker, it sends nothing. -/
def send (st : State) (id : Nat) (req : Req) : IO Unit := do
  let some c ← st.conn.get | return
  writeLine st c (encodeLine ({ id, req } : ReqMsg))

/-- Sends a request. Its promise resolves with the answer (or with an error when the worker stops).
Without a live worker, nothing is sent, and the promise already holds the error `no worker`. Thus,
the caller gets its default at once, not after its timeout. -/
def request (st : State) (req : Req) : IO (Nat × IO.Promise (Except String Resp)) := do
  let alive ← match ← st.conn.get with
    | some c => c.alive.get
    | none => pure false
  st.client.request id (refuse? := if alive then none else some "no worker") fun id => do
    st.workEpoch.modify (· + 1)
    send st id req

/-- The answer to `req`, or `none` on timeout or error. A late answer is ignored. Nothing is
cancelled, because the worker has no cancellation. -/
def call (st : State) (req : Req) (timeoutMs : Nat) : IO (Option Resp) := do
  let (id, p) ← request st req
  match ← st.client.await id p timeoutMs with
  | some (.ok r) => return some r
  | _ => return none

/-- Queries block at most for two goal timeouts in the worker (it first waits for the
processor hand-off), plus the round trip. -/
def queryTimeout (st : State) : Nat := 2 * st.goalTimeoutMs + 2000

/-- Sends worker `c` its level (`State.parked`, `Ideil.Rt.Qos.park`) after it said `hello`. The
function does nothing for a worker that did not say it, or that ended. -/
def sendLevel (st : State) (c : Conn) : IO Unit := do
  unless (← c.hello.get) && (← c.alive.get) do return
  if (← c.child.status.get).isSome then return
  -- the pid `hello` reported: the worker itself, also behind a wrapper (`IDEIL_WORKER_EXE`)
  let sig := Ideil.Rt.Qos.parkSignal (← st.parked.get)
  try discard <| sysKill (← c.pid.get).toUInt64 sig catch _ => pure ()

/-- Puts one message of worker `c` into the state. An answer resolves its request. A push older than
the last mutation of `c` is dropped. -/
def handleMsg (st : State) (c : Conn) : Msg → IO Unit
  | .resp id r => st.client.resolve id (.ok r)
  | .notify (.status seq s) => do
    if seq < (← c.seq.get) then return
    st.busy.set s.busy
    st.progressLine.set s.progressLine
    st.workerError.set s.lastError
    st.computing.set s.computing
    st.checking.set s.checking?
    -- the worker's statement, kept only for the version this side last gave it
    let version? := (← st.current.get).map (·.2.1)
    -- (with the worker that made it: a statement of a worker since replaced is never read as
    -- the present one's, `status`)
    st.finished.set
      (if s.finished.isSome && s.finished == version? then
        s.finished.map (·, s.imported?, c.gen) else none)
  | .notify (.diagnostics seq ds) => do
    if (← c.refusal).isSome then return
    if seq != (← c.seq.get) || !(← isCurrent st c) then return
    st.diags.set (c.gen, seq, ds)
  | .notify (.hello pid) => do
    c.pid.set pid
    c.hello.set true
    -- the worker started: its launch can no longer fail over to the fallback
    st.fallback.set none
    if ← st.parked.get then sendLevel st c

/-- How long (ms) the reader waits, after the output of the worker ended, before it reports the
exit. It waits for the exit code and the rest of the stderr (the crash report) of the worker. -/
def exitReportMs : Nat := 1000

/-- Kills the worker (if any) and closes its stdin. Its reader then sees EOF but is no longer
current. -/
def kill (st : State) (why : String := "worker restarted") : IO Unit := do
  let some c ← st.conn.get | return
  st.finished.set none
  st.client.kill c.toLink (st.conn.set none) (why := why) do
    try c.child.kill catch _ => pure ()
    st.client.writeLock.atomically (m := IO) (c.stdin.close)

/-- Why a worker that stopped reading its input was ended (`State.writeDeadlineMs?`): a message
waited `ms` milliseconds for it. -/
def stoppedReadingNote (ms : Nat) : String :=
  s!"worker stopped reading its input (a message waited {ms} ms), so it was ended"

/-- What the tail keeps of one line of the worker's output: its first 200 characters. -/
def tailLine (line : String) : String :=
  (line.take 200).trimAsciiEnd.copy

/-- What the exit report says for the line `line` of the worker's output when it is Lean's report of
a stack overflow, else `none`: the line itself, or for a deep recursion, which is a stack overflow
that Lean noticed before the system did, `Stack overflow detected` and Lean's words. These stand in
a line of the C++ runtime about an uncaught exception, and an advice for `lean` on a command line
follows them. The report leaves both out. -/
def overflowReport? (line : String) : Option String :=
  let deep := "deep recursion was detected"
  if line.contains "Stack overflow" then some line
  else match line.splitOn deep with
    | _ :: rest :: _ => some s!"Stack overflow detected ({deep}{(rest.splitOn " (").headD ""})"
    | _ => none

/-- The report of a worker that ended: its exit code and the tail of its output. After an abort
(exit code 134), or with no exit code, the line of a stack overflow report stands for the tail,
because a backtrace can fill the tail. The line is quoted as output, and the report does not state
it as the reason: the worker and the processes that it started write to the same stderr. -/
def exitReport (code? : Option UInt32) (overflow? : Option String) (tail : String) : String :=
  let overflow? := if code?.all (· == 134) then overflow? else none
  Client.exitReport "worker" code? (overflow?.getD tail)

/-- The stderr of the worker goes into the tail until it ends (`tailLine`), and the first line of a
stack overflow report is kept (`State.overflowLine`, `overflowReport?`). -/
def stderrLoop (st : State) (c : Conn) (rd : LineReader) (fd : Fd) : IO Unit :=
  Client.readLoop rd.next (s := ()) (fun () line => do
      if ← isCurrent st c then
        let line := tailLine line
        st.client.pushTail line
        if (← st.overflowLine.get).isNone then st.overflowLine.set (overflowReport? line))
    (do
      fd.close
      c.stderrDone.set true)

/-- A mutation: answered by the worker, never awaited (the answer is dropped). -/
def mutate (st : State) (req : Req) : IO Unit := do
  let some c ← st.conn.get | return
  unless ← c.alive.get do return
  c.seq.modify (· + 1)
  st.busy.set true
  st.finished.set none
  st.workEpoch.modify (· + 1)
  let id ← st.client.allocId
  send st id req

/-- Sends the current document to a fresh worker, at the current version. -/
def replay (st : State) : IO Unit := do
  let some (path, version, text) ← st.current.get | return
  mutate st (.openDoc path text)
  if version > 0 then mutate st (.update version text)
  if let some c ← st.conn.get then c.hasDoc.set true

/-! The worker's start, its reader, and the switch to the fallback, which starts a worker again
from the reader: one mutual block. -/

/-- The diagnostics shown when a message of the worker was longer than the line limit and was lost.
(The worker cuts its messages to fit, `Worker.capMessages`, so this is a defense.) This is one error
at the start of the file that tells this. Thus, the file never looks checked when its messages are
not there. -/
def lostMessagesDiag : Diagnostic :=
  { range := { start := ⟨0, 0⟩, stop := ⟨0, 0⟩ }, severity := .error,
    message := s!"The engine's report for this file was larger than \
      {Ideil.Rt.IO.maxLineBytes / (1024 * 1024)} MiB and was lost: its messages are not shown. \
      Edit the file (or restart the engine) to check it again." }

mutual

/-- Kills the current worker, if any, and starts a new one with empty state (no document yet),
with its waiter, reader and stderr tasks. Throws when the process cannot be started. -/
partial def spawn (st : State) : IO Unit := do
  kill st
  -- Reserve a place before the gate. A refused start has no id of its own.
  st.spawnPids.modify fun (closing, ids) => (closing, none :: if closing then ids else [])
  let permit ← st.gate
  let gen ← st.client.nextGen
  st.client.stderrTail.set #[]
  st.overflowLine.set none
  let (cmd, args) ← st.cmd.get
  let sa : SpawnArgs := {
    cmd
    args
    env := st.env
    stdin := .piped
    stdout := .piped
    stderr := .piped
  }
  if let some why ← permit.stillHeld then throw (IO.userError why)
  let child ← permit.spawn sa
  let (some stdin, some stdout, some stderr) := (child.stdin?, child.stdout?, child.stderr?)
    | throw <| .userError "worker spawn: missing pipe"
  let c : Conn := { toLink := ← Client.Link.new gen, permit, child, stdin, seq := ← IO.mkRef 0,
                    revoked := ← IO.mkRef none, hasDoc := ← IO.mkRef false,
                    spawnedMs := ← IO.monoMsNow, exitedMs := ← IO.mkRef none,
                    writeFailedMs := ← IO.mkRef none,
                    baseline := ← IO.mkRef none, idleRef := ← IO.mkRef none,
                    hello := ← IO.mkRef false, pid := ← IO.mkRef child.pid.toNat }
  st.helloWarned.set false
  -- a worker that has checked nothing: busy until it says otherwise for a document (`replay`
  -- follows under the same lock; a reader of the status in between sees no finished check)
  st.finished.set none
  st.busy.set true
  st.spawnPids.modify fun (closing, ids) => (closing, some c.pid :: ids.drop 1)
  st.conn.set (some c)
  st.progressLine.set none
  st.workerError.set none
  st.computing.set {}
  st.checking.set none
  st.diags.set (gen, 0, #[])
  st.rssMb.set none
  st.updateSentMs.set none
  c.watchExit do try child.wait finally c.exitedMs.set (some (← IO.monoMsNow))
  -- a worker that stops reading its input is ended once a message has waited for it too long: the
  -- blocked write then fails (when no process that the worker started holds its input) and frees
  -- the locks that its writer holds
  if let some ms := st.writeDeadlineMs? then
    c.watchWrites (deadlineMs := ms) do
      -- the exit report ends with the stderr tail: the reason is its last line
      st.client.pushTail s!"IDEiL: {stoppedReadingNote ms}"
      st.lastError.set (some (stoppedReadingNote ms))
      try c.child.kill catch _ => pure ()
  -- (what the worker reads before any request: the build products its command line announces)
  for line in st.preamble do writeLine st c line
  Client.background do
    readerLoop st c (← LineReader.new stdout) stdout
  Client.background do
    stderrLoop st c (← LineReader.new stderr) stderr

/-- A new worker with the current document. Call it under `mutLock`. After the engine was shut down
(`stopped`), nothing starts, and the engine reports `stoppedError` instead. Thus, a stopped engine
never runs a worker that nothing stops. This is true also when it is still asked to elaborate (an
`openDoc`, an `update` that changes the header, a restart). -/
partial def respawn (st : State) : IO Unit := do
  if ← st.stopped.get then
    st.lastError.set (some stoppedError)
    return
  st.lastError.set none
  try
    spawn st
    replay st
  catch e =>
    st.lastError.set (some s!"worker spawn failed: {e}")

/-- Worker `c` can end with the launch-failure status of the fallback before it said `hello`. Then
the fallback becomes the worker command, and the reader of `c` must start its worker (`relaunch`).
The result is then `true` (the exit is not reported as a crash). -/
partial def switchToFallback (st : State) (c : Conn) (code? : Option UInt32) (tail : String) :
    IO Bool := do
  -- a worker already replaced (by an `openDoc` that found it ended) is not the one to judge
  unless ← isCurrent st c do return false
  let some fb ← st.fallback.get | return false
  let switch := code? == some fb.code && !(← c.hello.get) && !(← st.stopped.get)
  -- `switching` is set before `fallback` is cleared: `Handle.ended?` reads them in the other
  -- order, so it always sees one of the two while the end of `c` can still be the switch
  if switch then st.switching.set true
  -- (after any other end of the first worker, the fallback no longer applies)
  st.fallback.set none
  unless switch do return false
  st.cmd.set (fb.exe, fb.args)
  st.relaunch.set (some (c.gen, ← fb.onSwitch tail))
  return true

/-- This function runs after the end of worker `c` was reported and its requests failed. If the end
of `c` caused the change to the fallback (`switchToFallback`), it starts the worker of the fallback
with the current document. The message becomes the one-time note. The worker starts only now, so
that no request to the new worker fails with those of `c`. -/
partial def relaunchAfter (st : State) (c : Conn) : IO Unit := do
  let some (g, note?) ← st.relaunch.get | return
  unless g == c.gen do return
  st.relaunch.set none
  try
    st.mutLock.atomically (m := IO) do
      if (← st.stopped.get) then return
      respawn st
      if let some n := note? then st.note.set (some n)
  finally st.switching.set false

/-- The stdout of the worker, one message on each line, until it ends. Then comes the exit report.
(`exitReport`.)

* Lines that are not messages are stray output of the worker, and they go to the tail.
* A message cut at the line limit replaces the diagnostics with `lostMessagesDiag`, and ends the
  busy state. The status that it possibly carried (the last status of the worker, when the check
  ended) is lost with it. A worker that still checks sends its next status in any case. -/
partial def readerLoop (st : State) (c : Conn) (rd : LineReader) (fd : Fd) : IO Unit :=
  Client.readLoop rd.next (s := ()) (fun () line => do
      if ← isCurrent st c then
        if !line.trimAscii.isEmpty then
          match decodeLine (α := Msg) line with
          | .ok m => try handleMsg st c m catch e => st.client.pushTail s!"bad message: {e}"
          | .error _ =>
            if line.endsWith (truncationMarker rd.maxLine) then
              st.diags.set (c.gen, ← c.seq.get, #[lostMessagesDiag])
              st.busy.set false
              st.progressLine.set none
            st.client.pushTail (tailLine line))
    (do
      c.alive.set false
      if ← isCurrent st c then st.finished.set none
      fd.close
      st.client.endOfOutput c.toLink (isCurrent st c) exitReportMs (stderr := true)
        (fun code tail => do
          if ← switchToFallback st c code tail then return
          st.lastError.set (some (exitReport code (← st.overflowLine.get) tail))
          st.busy.set false
          st.progressLine.set none)
        "worker exited"
      relaunchAfter st c)

end

/-- Sends the worker the full text as version `version` through `req` (`Req.update` or
`Req.refresh`), under the mutation lock. A changed import header replaces the worker when the
engine does that (`respawnOnHeader`; the new worker opens the text); else the worker's baseline is
measured again. -/
def sendText (st : State) (req : Nat → String → Req) (version : Nat) (text : String) : IO Unit :=
  st.mutLock.atomically (m := IO) do
    let some (path, _, _) ← st.current.get
      | throw <| .userError "Engine.update before openDoc"
    st.current.set (some (path, version, text))
    let key := importKey text
    if st.respawnOnHeader && key != (← st.headerKey.get) then
      st.headerKey.set key
      respawn st
    else
      -- an import in the same worker: its baseline is measured again
      if key != (← st.headerKey.get) then
        st.headerKey.set key
        if let some c ← st.conn.get then
          c.baseline.set none
          c.idleRef.set none
      mutate st (req version text)
      st.updateSentMs.set (some (← IO.monoMsNow))

/-- The orderly shutdown (`Client.stop`): the `shutdown` request, then the kill. -/
def shutdown (st : State) : IO Unit := do
  st.stopped.set true
  let some c ← st.conn.get | return
  Client.stop (some c.toLink)
    (do
      let (id, p) ← request st .shutdown
      discard <| st.client.await id p Client.shutdownReplyMs)
    -- detach first so the reader does not report the expected EOF as a crash
    (st.conn.set (some { c with gen := 0 }))
    (kill st "worker shut down")

/-- The environment variable `name` as a number. The result is `default` when the variable is unset
or is not a number. -/
def envNat (name : String) (default : Nat) : IO Nat := do
  return ((← IO.getEnv name).bind String.toNat?).getD default

/-! ### Watchdog policy

The policy is pure, so `ideil-engine-test` checks it on made-up samples. The memory of a worker is
judged against its own `baseline`. That is the RSS when its first elaboration after an import went
idle (a Mathlib import alone is 2–6 GB).

An idle worker with no request in progress is replaced in two cases. One case is when it grew by
more than `growthMb` over the baseline. The other case is when it is above the hard cap `hardMb` (60
% of the physical memory by default). A cap that is already below the baseline applies only as
growth. There is no replacement in `graceMs` of a spawn, and at most one RSS replacement in each
`minGapMs`. -/

/-- The watchdog's thresholds (`create` reads them from `IDEIL_WORKER_*`). -/
structure WatchCfg where
  /-- The growth (MB) over the reference that an idle worker can have (`IDEIL_WORKER_GROWTH_MB`). -/
  growthMb : Nat := 2048
  /-- The hard cap (MB) on the RSS of an idle worker (`IDEIL_WORKER_MAX_RSS_MB`). `create` sets it
  to `defaultHardMb` by default. -/
  hardMb : Nat := 14000
  /-- No RSS replacement this soon (ms) after a spawn (`IDEIL_WORKER_GRACE_MS`). -/
  graceMs : Nat := 5000
  /-- At least this long (ms) between two RSS respawns (`IDEIL_WORKER_RESPAWN_GAP_MS`). -/
  minGapMs : Nat := 60000
  /-- How long (ms) after an update a hot idle worker counts as stuck (`IDEIL_WORKER_STUCK_MS`). -/
  stuckMs : Nat := 5000
  /-- CPU time (ms) an idle worker must burn, over consecutive busy polls, to count as stuck. -/
  stuckCpuMs : Nat := 2000
  /-- A share (percent) of the wall time of a poll. A poll in which an idle worker used less than
  this share ends its run of busy polls. An idle worker uses almost nothing. -/
  stuckFloorPct : Nat := 5
  deriving Repr, Inhabited

/-- One watchdog poll. -/
structure WatchSample where
  /-- The time of the poll (ms, `IO.monoMsNow`). -/
  nowMs : Nat
  /-- The worker's RSS (MB). -/
  rssMb : Nat
  /-- True if the worker has a document and reports it idle (`busy = false` for the current
  version). -/
  idle : Bool
  /-- True if an awaited request (goals, kernel check, audit, code actions, …) is pending. -/
  inFlight : Bool := false
  /-- When the worker was spawned (ms). -/
  spawnedMs : Nat := 0
  /-- When the watchdog last replaced a worker for its RSS. -/
  lastKillMs? : Option Nat := none
  /-- The baseline of the worker (`Conn.baseline`). It is `none` until it is measured. -/
  baseline? : Option Nat := none
  /-- The RSS at the last idle point after work (`none`: the baseline). -/
  ref? : Option Nat := none
  /-- True if an update or a request went out after the previous idle poll of this worker. -/
  worked : Bool := false
  deriving Repr, Inhabited

/-- What one watchdog poll decides. -/
inductive WatchAct where
  /-- Nothing. -/
  | none
  /-- The first idle poll after an import: `mb` becomes the worker's baseline. -/
  | setBaseline (mb : Nat)
  /-- The first idle poll after work: growth is measured from this RSS from then on. -/
  | rebase (mb : Nat)
  /-- Replace the worker, which is at `mb` MB against its `baseline`. -/
  | kill (mb baseline : Nat)
  deriving Repr, BEq, Inhabited

/-- The RSS above which an idle worker with this baseline is replaced, with the growth measured from
`ref`. (`ref` is the RSS at the last idle point after work, and the baseline by default.) The value
is never below `ref`. A hard cap that is already below the baseline of the new worker permits only
`growthMb` more. -/
def watchLimit (cfg : WatchCfg) (baseline : Nat) (ref : Nat := baseline) : Nat :=
  let growth := ref + cfg.growthMb
  if baseline ≥ cfg.hardMb then growth else min growth cfg.hardMb

/-- The decision of the watchdog on one sample. The watchdog never holds against the worker what an
elaboration or a request added during its run. (An `exact?` builds the library-search cache, +2 GB
on Mathlib.) The first idle poll after work measures the reference again (`rebase`). The growth
limit applies from there. The hard cap still applies to that poll, against the baseline after the
import. -/
def watchDecide (cfg : WatchCfg) (s : WatchSample) : WatchAct :=
  if !s.idle || s.inFlight then .none
  else match s.baseline? with
    | none => .setBaseline s.rssMb
    | some b =>
      let mayKill := s.nowMs ≥ s.spawnedMs + cfg.graceMs &&
        !s.lastKillMs?.any (fun k => s.nowMs < k + cfg.minGapMs)
      if s.worked then
        if mayKill && b < cfg.hardMb && s.rssMb > cfg.hardMb then .kill s.rssMb b
        else .rebase s.rssMb
      else if !mayKill then .none
      else
        if s.rssMb > watchLimit cfg b (s.ref?.getD b) then .kill s.rssMb b
        else .none

/-- What the worker has to do at the time of a poll, for the rule of a worker that does not stop. -/
structure StuckPoll where
  /-- True if the worker reports the current version idle. -/
  idle : Bool := true
  /-- True if an awaited request is in progress. -/
  inFlight : Bool := false
  /-- True if an update went out after the previous poll. -/
  updated : Bool := false
  /-- The `#cad` commands of which a computation of leancad runs. -/
  computing : Computing := {}
  deriving Repr, BEq, Inhabited

/-- True if the CPU time that the worker uses now is work for the present text: the elaboration, a
request, or computations of leancad for solids of the present text only. A new worker would compute
these solids again from the start. When a command that is gone computes too, only a new worker ends
that. -/
def StuckPoll.explained (p : StuckPoll) : Bool :=
  !p.idle || p.inFlight || (p.computing.present > 0 && p.computing.past == 0)

/-- The run of consecutive polls in which an idle worker with nothing in progress continued to use
CPU. It holds the number of polls, and the CPU time (ms) that they used. -/
structure StuckRun where
  /-- Polls in the run. -/
  polls : Nat := 0
  /-- CPU time (ms) the worker used during them. -/
  cpuMs : Nat := 0
  /-- What the last poll found. The time of the next one starts with it. -/
  last : StuckPoll := {}
  deriving Repr, BEq, Inhabited

/-- Puts one poll into the run. `wallMs` and `cpuMs` are the wall time and the CPU time after the
previous poll of the same worker. The poll counts when nothing explains this CPU time
(`StuckPoll.explained`), at its start or at its end. For example, the poll in which a long
elaboration ends has CPU time of that elaboration, and so has a poll in which an update went out or
in which a computation of leancad ended. A poll that does not count ends the run, and so does one
that used less than `stuckFloorPct` of its wall time. The function counts CPU time, not a share of a
core. On a saturated machine, a runaway loop gets a fraction of a core but still adds up. An idle
worker adds nothing, for all loads of the machine. -/
def stuckStep (cfg : WatchCfg) (run : StuckRun) (now : StuckPoll) (wallMs cpuMs : Nat) :
    StuckRun :=
  let count (c : Computing) := c.present + c.past
  let ended := count now.computing < count run.last.computing
  if run.last.explained || now.explained || now.updated || ended || wallMs == 0 ||
      cpuMs * 100 < wallMs * cfg.stuckFloorPct then { last := now }
  else { polls := run.polls + 1, cpuMs := run.cpuMs + cpuMs, last := now }

/-- True if the worker is stuck. The worker is stuck when all these conditions are true:

* it used at least `stuckCpuMs` of CPU over two or more consecutive polls, and nothing explains it
  (`stuckStep`);
* the last update went out `stuckMs` or more ago.

That is, the previous elaboration did not stop (an interpreted loop never checks for cancellation,
and nothing stops a computation of leancad).
-/
def stuckDecide (cfg : WatchCfg) (nowMs : Nat) (updateSentMs? : Option Nat) (run : StuckRun) :
    Bool :=
  run.polls ≥ 2 && run.cpuMs ≥ cfg.stuckCpuMs &&
    updateSentMs?.any (fun u => nowMs ≥ u + cfg.stuckMs)

export Ideil.Rt.Proc (parseCpuTime)

/-- Hard cap default: 60 % of `sysctl -n hw.memsize` (14 000 MB when unknown). -/
def defaultHardMb : IO Nat := do
  let sa : SpawnArgs :=
    { cmd := if System.Platform.isOSX then "/usr/sbin/sysctl" else "sysctl",
      args := #["-n", "hw.memsize"] }
  let o? ← try Ideil.Rt.IO.runUngated sa (timeoutMs? := some 2000) catch _ => pure none
  match o?.bind (·.stdout.trimAscii.toString.toNat?) with
  | some b => return b / 1048576 * 6 / 10
  | none => return 14000

/-- The RSS (MB) and the CPU time (ms) of `pid`. `fake?` (the `workerRssFake` hook of the test
build, a file) replaces the RSS with the number in that file. -/
def sample (pid : Nat) (fake? : Option String) : IO (Option (Nat × Nat)) := do
  let some (kb, cpu?) ← Ideil.Rt.Proc.sample pid | return none
  let mb ← match fake? with
    | some f => do
      let t ← try Ideil.Rt.IO.readFile f catch _ => pure ""
      pure (t.trimAscii.toString.toNat?.getD (kb / 1024))
    | none => pure (kb / 1024)
  return some (mb, cpu?.getD 0)

/-- Every `pollMs`: the RSS and the CPU time of the worker (`Ideil.Rt.Proc.sample`), then
`watchDecide` and `stuckDecide`. -/
partial def watchdog (st : State) (pollMs : Nat) (cfg : WatchCfg) : IO Unit := do
  let fake? := (← Ideil.Rt.TestHooks.get .workerRssFake).filter (!·.isEmpty)
  let mut waited := 0
  let mut lastKill? : Option Nat := none
  -- (worker gen, ms, cpu ms) of the previous poll, and the run of busy idle polls
  let mut prev? : Option (Nat × Nat × Nat) := none
  let mut run : StuckRun := {}
  -- (worker gen, work epoch) at the previous idle poll
  let mut seenWork : Option (Nat × Nat) := none
  repeat
    if ← st.stopped.get then return
    IO.sleep 100
    waited := waited + 100
    if waited < pollMs then continue
    waited := 0
    let some c ← st.conn.get | continue
    unless ← c.alive.get do continue
    let some (mb, cpu) ← sample (← c.pid.get) fake? | continue
    unless ← isCurrent st c do continue
    st.rssMb.set (some mb)
    let now ← IO.monoMsNow
    let idle := (← c.hasDoc.get) && !(← st.busy.get) &&
      (← st.finished.get).any (·.2.2 == c.gen)
    let inFlight ← st.client.inFlight
    -- wall and CPU time since the last poll (same worker only)
    let (wallMs, cpuMs) := match prev? with
      | some (g, t0, c0) => if g == c.gen then (now - t0, cpu - c0) else (0, 0)
      | none => (0, 0)
    prev? := some (c.gen, now, cpu)
    let sent? ← st.updateSentMs.get
    let poll : StuckPoll := { idle, inFlight, updated := sent?.any (now ≤ · + wallMs),
                              computing := ← st.computing.get }
    run := stuckStep cfg run poll wallMs cpuMs
    if stuckDecide cfg now sent? run then
      -- a computation of leancad for an older text is no fault of the present one: no note
      let ofOlderText := poll.computing.past > 0
      st.mutLock.atomically (m := IO) do
        if (← isCurrent st c) && !(← st.client.inFlight) then
          respawn st
          unless ofOlderText do
            st.note.set (some "worker restarted (previous elaboration did not stop)")
      run := {}
      continue
    let epoch ← st.workEpoch.get
    let worked := seenWork.any (fun (g, e) => g == c.gen && e != epoch)
    if idle && !inFlight then seenWork := some (c.gen, epoch)
    let s : WatchSample := { nowMs := now, rssMb := mb, idle, inFlight, spawnedMs := c.spawnedMs,
                             lastKillMs? := lastKill?, baseline? := ← c.baseline.get,
                             ref? := ← c.idleRef.get, worked }
    match watchDecide cfg s with
    | .none => pure ()
    | .setBaseline b => c.baseline.set (some b)
    | .rebase b => c.idleRef.set (some b)
    | .kill mb b =>
      if ← st.stopped.get then continue
      let killed ← st.mutLock.atomically (m := IO) do
        -- re-checked under the lock: a request may have gone out since the sample
        if (← isCurrent st c) && !(← st.client.inFlight) && !(← st.busy.get) then
          respawn st
          st.note.set (some s!"worker restarted at {mb} MB (baseline {b} MB)")
          return true
        return false
      if killed then lastKill? := some now

/-- The worker executable. It is the `workerExe` hook of the test build (`IDEIL_WORKER_EXE`,
`Ideil.Rt.TestHooks`, which the product does not read). If not set, it is `ideil-engine` next to
this program. If there is none, and only in the test build, it is the one on `PATH`. The function
throws when none exists. -/
def findWorker : IO String := do
  if let some e ← Ideil.Rt.TestHooks.get .workerExe then
    if !e.isEmpty then return e
  if let some d := (← IO.appPath).parent then
    let p := d / "ideil-engine"
    if ← fileExists p then return p.toString
  -- `PATH` only in the test build: the product runs the worker beside it and no other, so no
  -- folder on the `PATH` of the app's environment can supply the program that elaborates
  if ← Ideil.Rt.TestHooks.isTestBuild then
    for dir in ((← IO.getEnv "PATH").getD "").splitOn ":" do
      if dir.isEmpty then continue
      let p := System.FilePath.mk dir / "ideil-engine"
      if ← fileExists p then return p.toString
  throw <| .userError "ideil-engine (the engine worker) not found beside this program"

/-- `IDEIL_SCRATCH_RSS_MB`: the growth cap of a scratch evaluation in MB (default 8192). `off` or
`0` turns it off. -/
def scratchRssCapFromEnv : IO (Option Nat) := do
  match (← IO.getEnv "IDEIL_SCRATCH_RSS_MB").map (·.trimAscii.toString) with
  | some "off" | some "0" => return none
  | some v => return some (v.toNat?.getD 8192)
  | none => return some 8192

/-- The worker of a supervised engine as a request sees it, for the requests that are not `Engine`
fields: the CAD requests (`Req.cadSolids`, `Req.cadScene`, `Req.cadPicture`), which the supervisor
of the CAD worker (`Ideil.Project.CadWorker`) sends with its own bounds. -/
structure Handle where
  /-- Sends the request and waits at most the given number of milliseconds for its answer: the
  answer, or why there is none (the worker ended, or `noAnswerError` when the time ran out; a late
  answer is then dropped). -/
  call : Req → Nat → IO (Except String Resp)
  /-- Sends `SIGKILL` to the current worker, when it has not exited. It takes no lock, so it does
  not wait for a write to the worker that the worker does not read. -/
  signal : IO Unit
  /-- Ends the current worker at once with `SIGKILL` (`signal`), then, under the lock of the
  mutations, fails the requests that it had with the reason; the next `Engine.openDoc` starts a new
  one. The lock waits for a write to the worker that is under way. That write fails when the worker
  has ended and no other process holds the input of the worker. -/
  kill : String → IO Unit
  /-- The process id of the current worker (`Conn.pid`), `none` when there is none. -/
  pid? : IO (Option Nat)
  /-- Begin observing shutdown once, before the signal. Returns this start's process id (even
  after detachment) and an action to run once after `Engine.shutdown` for the ids of this start
  and all intervening starts in order. A failed start has no id. Never use these observations
  to send signals or infer liveness. -/
  observeShutdown : IO (Option Nat × IO (List (Option Nat))) := pure (none, pure [none])
  /-- Why the current worker ended by itself, once that is known: `State.lastError` (its exit with
  the reason and the tail of its stderr, a failed write, or a write that waited past
  `State.writeDeadlineMs?`). When another process still holds the output of the worker, that report
  does not come, and the exit code alone is the reason once it is `exitReportMs` old. It is `none`
  while the worker runs, for the short time from its exit to the report, while its start can still
  go to the fallback (`Fallback`), and when there is no worker and no reason. -/
  ended? : IO (Option String)
  /-- True if the current worker ended by itself, also before the reason is known (`ended?`). It is
  false while its start can still go to the fallback. A request that finds an ended worker uses it
  to start another one at once. -/
  hasEnded : IO Bool

/-- What `Handle.call` gives when the time ran out before the answer. -/
def noAnswerError : String := "no answer in time"

/-- The supervised engine that runs worker `exe`, with its `Handle`. The function starts the worker
now, and throws when the worker cannot start.

* `args`: the command line of the worker after the executable, after a launcher's own
  arguments. It is `Worker.Args.toList`, which starts with `--serve`.
* `fallback?`: the worker to run instead when this one cannot start (`Fallback`).
* `note?`: a message that the first status of the engine carries (`EngineStatus.note?`).
* `gate`: asked before each worker start (`State.gate`).
* `preamble`: lines written to each worker's standard input before any request (`State.preamble`).
* `writeDeadlineMs?`: how long a message may wait for the worker to read it before the worker is
  ended (`State.writeDeadlineMs?`).
-/
def createWith (exe : System.FilePath) (args : Array String) (goalTimeoutMs : Nat := 5000)
    (env : Array (String × Option String) := #[]) (helloMs? : Option Nat := none)
    (scratchRssCapMb? : Option (Option Nat) := none) (fallback? : Option Fallback := none)
    (note? : Option String := none) (gate : IO (Ideil.Rt.Permit .engine))
    (preamble : Array String := #[]) (writeDeadlineMs? : Option Nat := none) :
    IO (Engine × Handle) := do
  let helloMs ← match helloMs? with
    | some n => pure n
    | none => envNat "IDEIL_WORKER_HELLO_MS" 10000
  -- the scratch memory cap (tests pass theirs)
  let scratchRssCapMb ← match scratchRssCapMb? with
    | some c => pure c
    | none => scratchRssCapFromEnv
  let scratchPollMs ← envNat "IDEIL_SCRATCH_RSS_POLL_MS" 500
  let st : State := {
    helloMs, env, gate, preamble, writeDeadlineMs?, helloWarned := ← IO.mkRef false
    scratchRssCapMb, scratchPollMs := max 50 scratchPollMs
    cmd := ← IO.mkRef (exe.toString, args), fallback := ← IO.mkRef fallback?, goalTimeoutMs
    switching := ← IO.mkRef false, relaunch := ← IO.mkRef none
    respawnOnHeader := (← IO.getEnv "IDEIL_WORKER_RESPAWN_ON_HEADER") != some "0"
    conn := ← IO.mkRef none
    spawnPids := ← IO.mkRef (false, [])
    client := ← Client.Client.new 1
    mutLock := ← Std.Mutex.new ()
    parked := ← IO.mkRef false
    current := ← IO.mkRef none
    headerKey := ← IO.mkRef ""
    busy := ← IO.mkRef false
    finished := ← IO.mkRef none
    progressLine := ← IO.mkRef none
    workerError := ← IO.mkRef none
    computing := ← IO.mkRef {}
    checking := ← IO.mkRef none
    diags := ← IO.mkRef (0, 0, #[])
    lastError := ← IO.mkRef none
    note := ← IO.mkRef note?
    rssMb := ← IO.mkRef none
    stopped := ← IO.mkRef false
    updateSentMs := ← IO.mkRef none
    workEpoch := ← IO.mkRef 0
    overflowLine := ← IO.mkRef none
  }
  spawn st
  -- Trust can change even while a worker is silent and the memory watchdog is off.
  Client.background do
    repeat
      IO.sleep 100
      if ← st.stopped.get then break
      let some c ← st.conn.get | continue
      let some why ← c.refusal | continue
      st.mutLock.atomically (m := IO) do
        if ← isCurrent st c then
          kill st why
          st.lastError.set (some why)
          st.busy.set false
  let pollMs ← envNat "IDEIL_WORKER_RSS_POLL_MS" 3000
  if pollMs > 0 then
    let cfg : WatchCfg := {
      growthMb := ← envNat "IDEIL_WORKER_GROWTH_MB" 2048
      hardMb := ← envNat "IDEIL_WORKER_MAX_RSS_MB" (← defaultHardMb)
      graceMs := ← envNat "IDEIL_WORKER_GRACE_MS" 5000
      minGapMs := ← envNat "IDEIL_WORKER_RESPAWN_GAP_MS" 60000
      stuckMs := ← envNat "IDEIL_WORKER_STUCK_MS" 5000 }
    let _ ← IO.asTask (prio := .dedicated) (watchdog st pollMs cfg)
  let q := queryTimeout st
  -- the export and the re-check are not bounded by the goal timeout
  let kernelTimeout ← envNat "IDEIL_WORKER_KERNEL_TIMEOUT_MS" 600000
  let eng : Engine := {
    openDoc := fun path text => st.mutLock.atomically (m := IO) do
      st.current.set (some (path, 0, text))
      st.headerKey.set (importKey text)
      let fresh ← match ← st.conn.get with
        | some c => do pure ((← c.alive.get) && !(← c.hasDoc.get))
        | none => pure false
      -- a second document would import again inside the same worker: start a new one
      if fresh then replay st else respawn st
    update := fun version text => sendText st .update version text
    refresh := fun version text => sendText st .refresh version text
    status := do
      let (pid, alive) ← match ← st.conn.get with
        | some c => pure (s!" (pid {← c.pid.get})", ← c.alive.get)
        | none => pure ("", false)
      let rss := match ← st.rssMb.get with | some mb => s!" rss={mb}M" | none => ""
      -- a shut-down engine holds no worker: never idle and clean
      let err := (← st.lastError.get) <|> (← st.workerError.get)
      let lastError := if ← st.stopped.get then some stoppedError else err
      let note? ← st.note.modifyGet fun n => (n, none)
      -- a worker that never said `hello` (blocked before it started, e.g. by a
      -- macOS permission prompt, or slow under load): the label says so, the note once, which
      -- names a permission prompt only when the worker has been idle (`noAnswerNoteFor`)
      let now ← IO.monoMsNow
      let noAnswer? ← match ← st.conn.get with
        | some c => do
          let late := (← c.alive.get) && !(← c.hello.get) && now ≥ c.spawnedMs + st.helloMs
          let pid ← c.pid.get
          pure (if late then some (pid, now - c.spawnedMs) else none)
        | none => pure none
      let noAnswer := noAnswer?.isSome
      let note? ← if noAnswer && !(← st.helloWarned.get) then do
          st.helloWarned.set true
          let (pid, elapsed) := noAnswer?.getD (0, 0)
          pure (some (← noAnswerNoteFor pid elapsed))
        else pure note?
      -- a worker whose output ended is not idle: until its exit is reported (`lastError`, after
      -- the reader waited for its exit code) the engine is busy finding out, never finished
      let ending := !alive && lastError.isNone && (← st.conn.get).isSome
      -- the run: the workers started so far; a finished check is the statement of that run's
      -- worker only (one a worker since replaced left behind is not the present run's)
      let run ← st.client.genCounter.get
      -- finished: the live worker's own statement for the version it was last given
      let finished ← if alive && lastError.isNone then
          pure ((← st.finished.get).filter (·.2.2 == run))
        else pure none
      let computing ← if alive then st.computing.get else pure {}
      let checking? ← if alive then st.checking.get else pure none
      return { busy := (alive && (← st.busy.get)) || ending,
               progressLine := ← st.progressLine.get,
               lastError, label := s!"supervised{pid}{rss}{if noAnswer then noAnswerTag else ""}",
               note?, finished := finished.map (·.1), imported? := finished.bind (·.2.1), run,
               computing, checking? }
    runs := st.client.genCounter.get
    inputs := fun scope => do
      match ← call st (.inputs scope) q with
      | some (.inputs i) => return i
      -- no answer is no statement about the inputs: the caller is told so, not "not tracked"
      | _ => throw (IO.userError "the worker gave no answer about its inputs")
    loadedLibs := do
      match ← call st .loadedLibs q with
      | some (.libs ps) => return ps.map System.FilePath.mk
      | _ => throw (IO.userError "the worker gave no answer about its libraries")
    loadedModules := do
      match ← call st .loadedModules q with
      | some (.modules m) => return m
      | _ => throw (IO.userError "the worker gave no answer about its imported modules")
    diagnostics := do
      let some c ← st.conn.get | return #[]
      let (gen, seq, ds) ← st.diags.get
      if gen != c.gen || (← c.refusal).isSome then return #[]
      if seq != (← c.seq.get) || !(← isCurrent st c) then return #[]
      return ds
    goalsAt := fun pos => do
      match ← call st (.goalsAt pos) q with
      | some (.goals g) => return g
      | _ => return none
    waitIdle := fun t => do
      -- while a launch may still fail over to the fallback (no worker said `hello` yet) or the
      -- switch is under way, a failed answer is not the end: ask the next worker; also when the
      -- switch was made and its worker started while this call was failing (a slow caller)
      let t0 ← IO.monoMsNow
      repeat
        let left := t - min t ((← IO.monoMsNow) - t0)
        let pending ← (·.isSome) <$> st.fallback.get
        let gen ← st.client.genCounter.get
        match ← call st (.waitIdle left) (left + 2000) with
        | some (.bool b) => return b
        | _ =>
          let switched := pending && (← st.client.genCounter.get) != gen
          let launching := (← st.fallback.get).isSome || (← st.switching.get) || switched
          if !launching || left == 0 then return false
          IO.sleep 50
      return false
    restart := st.mutLock.atomically (m := IO) (respawn st)
    shutdown := st.mutLock.atomically (m := IO) (shutdown st)
    elabResult := pure none
    hoverAt := fun pos => do
      match ← call st (.hoverAt pos) q with
      | some (.hover h) => return h
      | _ => return none
    definitionAt := fun pos => do
      match ← call st (.definitionAt pos) q with
      | some (.locations ls) => return ls
      | _ => return #[]
    completionsAt := fun pos maxItems resolveTop => do
      match ← call st (.completionsAt pos maxItems resolveTop) q with
      | some (.completions c) => return c
      | _ => return none
    semanticTokens := do
      match ← call st .semanticTokens q with
      | some (.tokens t) => return t.map WireTokens.toTokens
      | _ => return none
    symbols := do
      match ← call st .symbols q with
      | some (.symbols ss) => return ss
      | _ => return #[]
    referencesAt := fun pos => do
      match ← call st (.referencesAt pos) q with
      | some (.ranges rs) => return rs
      | _ => return #[]
    renameAt := fun pos newName => do
      match ← call st (.renameAt pos newName) q with
      | some (.edits es) => return es
      | _ => return none
    goalsStructuredAt := fun pos width spans => do
      match ← call st (.goalsStructuredAt pos width spans) q with
      | some (.structured g) => return g
      | _ => return none
    declStatus := do
      match ← call st .declStatus q with
      | some (.declStatus d) => return d
      | _ => return none
    auditDecls := fun text? => do
      -- an audit of a text elaborates it afresh first, as the re-check does
      match ← call st (.auditDecls text?) (if text?.isSome then q + kernelTimeout else q) with
      | some (.audit a) => return a
      | _ => return none
    verify := fun text checker timeoutMs => do
      -- the fresh elaboration and the export run before the checker's own timeout starts, and that
      -- one is longer for a large export
      let limit := Ideil.Kernel.Verify.checkerTime timeoutMs Ideil.Kernel.Verify.exportMax
      match ← call st (.verify text checker timeoutMs) (limit + kernelTimeout) with
      | some (.verdict v) => return v
      | _ => return none
    hoverGoalTerm := fun pos g part line col width => do
      match ← call st (.hoverGoalTerm pos g part line col width) q with
      | some (.goalHover h) => return h
      | _ => return none
    codeActionsAt := fun r => do
      -- An empty range may run `exact?` in the worker, which has its own time bound.
      let t := if r.start == r.stop then q + exactTimeoutMs st.goalTimeoutMs else q
      match ← call st (.codeActionsAt r) t with
      | some (.codeActions cas) => return cas
      | _ => return #[]
    -- The worker waits a goal timeout for the file and bounds the commands by two more.
    -- A timed-out evaluation keeps spinning in the worker (interpreted code is not
    -- cancellable), so the worker is replaced at once (`respawn` replays the document); the
    -- next scratch command runs in the new worker.
    -- While the answer is pending the worker's RSS is sampled every `scratchPollMs`; growth
    -- beyond `scratchRssCapMb` over the RSS at the start replaces the worker at once (a runaway
    -- reached 44 GB inside the 10 s window), with its own answer.
    setParked := fun p => do
      st.parked.set p
      if let some c ← st.conn.get then sendLevel st c
    memoryMb := st.rssMb.get
    evalScratch := fun t => do
      let restart (why : String) : IO Unit := do
        if ← st.stopped.get then return  -- a scratch pending at shutdown must not spawn a worker
        st.mutLock.atomically (m := IO) (respawn st)
        st.note.set (some s!"worker restarted ({why})")
      let (id, p) ← request st (.evalScratch t)
      let pid? ← (← st.conn.get).mapM fun c => c.pid.get
      let startMb? ← match st.scratchRssCapMb, pid? with
        | some _, some pid => pure ((← sample pid none).map (·.1))
        | _, _ => pure none
      let deadline := (← IO.monoMsNow) + q + 2 * st.goalTimeoutMs
      let mut answer : Option (Option (Except String Resp)) := none  -- `some none`: timed out
      let mut exceeded? : Option (Nat × Nat) := none  -- (RSS now, cap)
      repeat
        match ← waitTimeout p.result? st.scratchPollMs with
        | some (some r) => answer := some (some r); break
        | some none => answer := some (some (.error "request dropped")); break
        | none => pure ()
        if (← IO.monoMsNow) ≥ deadline then answer := some none; break
        if let (some cap, some start, some pid) := (st.scratchRssCapMb, startMb?, pid?) then
          if let some (mb, _) ← sample pid none then
            if mb > start + cap then exceeded? := some (mb, cap); break
      if let some (mb, cap) := exceeded? then
        st.client.forget id
        restart s!"a scratch evaluation exceeded {cap} MB of growth"
        return #[scratchError (scratchRssRestartedMsg mb cap)]
      match answer with
      | some (some (.ok (.scratch ds))) =>
        if ds.any isScratchTimeout then
          restart "a scratch evaluation did not stop"
          return ds.map fun d => if isScratchTimeout d then
            { d with message := scratchTimeoutRestartedMsg (2 * st.goalTimeoutMs) } else d
        return ds
      | some (some (.ok (.error e))) => return #[scratchError s!"scratch: {e}"]
      | _ =>
        st.client.forget id
        restart "no answer to a scratch evaluation"
        return #[scratchError "scratch: no answer from the worker; the worker was restarted"]
  }
  let signal : IO Unit := do
    if let some c ← st.conn.get then
      if (← c.exitCode.get).isNone then try c.child.kill catch _ => pure ()
  -- an end in the launch can still be the switch to the fallback, which starts the next worker
  -- (`fallback` is read before `switching`: `switchToFallback` writes them in the other order)
  let mayRelaunch : IO Bool := do
    let mayFallBack := (← st.fallback.get).isSome
    if (← st.switching.get) || (← st.relaunch.get).isSome then return true
    let some c ← st.conn.get | return false
    return mayFallBack && !(← c.hello.get)
  let handle : Handle := {
    call := fun req t => do
      let (id, p) ← request st req
      match ← st.client.await id p t with
      | some (.ok r) => return .ok r
      | some (.error e) => return .error e
      | none => return .error noAnswerError
    signal
    kill := fun why => do
      -- the signal first, outside `mutLock`: a write to a worker that does not read holds that
      -- lock, and fails once the worker has ended (unless another process holds its input)
      signal
      st.mutLock.atomically (m := IO) (kill st why)
    pid? := do
      match ← st.conn.get with
      | some c => return some (← c.pid.get)
      | none => return none
    observeShutdown := do
      let readPid := fun (pid? : Option (IO.Ref Nat)) => do
        let some pid := pid? | return none
        let p ← pid.get
        return if p == 0 || p > Ideil.Rt.IO.maxPid then none else some p
      -- Atomically start retaining replacements and select this start. No mutation lock
      -- on the caller's thread. After serialized shutdown `stopped` prevents further starts.
      let first ← st.spawnPids.modifyGet fun (_, ids) => (ids.head?.join, (true, ids))
      let finish := do
        let (_, ids) ← st.spawnPids.swap (false, [])
        ids.reverse.mapM readPid
      return (← readPid first, finish)
    ended? := do
      if ← mayRelaunch then return none
      let some c ← st.conn.get | st.lastError.get
      -- after the end of the output, the reader sets `lastError` within `exitReportMs`
      unless ← c.alive.get do
        let err? ← st.lastError.get
        -- a failed write is noticed before the reader reports the exit, and does not give the
        -- reason: the report has the time to replace it
        if let some t ← c.writeFailedMs.get then
          if err?.any (·.startsWith writeFailedText) &&
              (← IO.monoMsNow) < t + 2 * exitReportMs then return none
        return err?
      -- a process that the worker started can hold the output open: then only the exit code tells
      -- of the end, and it is the reason when the output did not end soon after it
      let some code ← c.exitCode.get | return none
      let some t ← c.exitedMs.get | return none
      if (← IO.monoMsNow) < t + exitReportMs then return none
      return some (exitReport (some code) none "")
    hasEnded := do
      if ← mayRelaunch then return false
      let some c ← st.conn.get | return (← st.lastError.get).isSome
      return !(← c.alive.get) || (← c.exitCode.get).isSome
  }
  return (eng, handle)

/-- The supervised engine that runs worker `exe` (`createWith`, without its `Handle`). -/
def create (exe : System.FilePath) (args : Array String) (goalTimeoutMs : Nat := 5000)
    (env : Array (String × Option String) := #[]) (helloMs? : Option Nat := none)
    (scratchRssCapMb? : Option (Option Nat) := none) (fallback? : Option Fallback := none)
    (note? : Option String := none) (gate : IO (Ideil.Rt.Permit .engine))
    (preamble : Array String := #[]) : IO Engine :=
  (·.1) <$> createWith exe args goalTimeoutMs env helloMs? scratchRssCapMb? fallback? note? gate
    preamble

end Ideil.Engine.Supervised
