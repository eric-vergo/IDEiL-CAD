/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Std.Sync.Mutex
import Std.Data.HashMap
import Ideil.Engine.Types
import Ideil.Rt.IO

/-!
# Engine client core

This module holds what the two out-of-process engines share. They are `Ideil.Engine.External`
(`lean --server`, LSP over stdio) and `Ideil.Engine.Supervised` (the `ideil-engine --serve` worker,
one JSON object on each line). Each engine keeps its own transport and its own document state. The
transport is the type of the child process, the pipe that it reads, and the message type that it
decodes. This module holds the rest of the client:

* **Frames**: `lspFrame` and `readLspBody` give `Content-Length` framing, with the body as bytes, so
  that a caller can examine it before the parse. `FrameReader` is the buffered byte source through
  which `readLspBody` reads the pipe of a child. `lineFrame` gives one line for each message.
* **Request records** (`Client`): the allocation of ids, the table of pending requests with one
  promise each, and `await` with a timeout. Also `failPending` when the child goes away, and the
  write lock under which each frame is sent. Also the generation counter of spawns, and the bounded
  tail of stderr.
* **The life of the child** (`Link`): the alive flag, the exit code (set by one waiter task), and
  the end of its stderr. Also `endOfOutput`, the last steps of the reader: a short wait for the exit
  code, the report, and the failure of what is pending. Also `kill`, and `stop` (an orderly shutdown
  with bounded waits, and the kill last).
* **Tasks**: `readLoop` (the reader task and the stderr task are each one of these) and
  `background`.

Threads: the UI thread sends and awaits. For each child, one dedicated task reads its output (and
resolves promises), one task reads its stderr, and one task waits for its exit. Each shared value is
an `IO.Ref` or is behind `Client.writeLock`. Nothing here blocks except `await`, `Link.awaitExit`,
`stop` and `write`. A deadline bounds each of the first three. `Link.watchWrites` bounds `write`
where an engine starts the watch: it kills the child when one frame takes longer than
`writeDeadlineMs`.

The engines are different in these points, which this module leaves to them (the docstrings of each
adapter say why):

* how ids look on the wire (`RequestID` or `Nat`, through `toId`);
* if a request to a dead child is refused at once (`refuse?` of `request`);
* what a request that timed out does (`onTimeout` of `await`);
* how the kill is sent;
* the deadlines and texts of the exit report.
-/

namespace Ideil.Engine.Client

/-! ## Frames -/

/-- One LSP message: the `Content-Length` header (the body's UTF-8 size), a blank line, the
body. The same bytes as `Lean.Lsp`'s `writeSerializedLspMessage`. -/
def lspFrame (body : String) : String :=
  s!"Content-Length: {toString body.utf8ByteSize}\r\n\r\n" ++ body

/-- One line-framed message: the text and `\n` (the text must not contain a newline). -/
def lineFrame (text : String) : ByteArray :=
  (text ++ "\n").toUTF8

/-- The largest LSP message body `readLspBody` accepts: 256 MiB. -/
def maxLspBodyBytes : Nat := 256 * 1024 * 1024

/-- The body of the next LSP message as bytes, from a stream given by its `getLine` and `read`.
`getLine` gives a line with its ` `, and `read` gives at most that many bytes. Both give an empty
result at the end.

* The result is `none` at the end of the stream. This is also true when the stream ends in a header
  (a last line without its ` `) or in a body.
* The function skips header lines other than `Content-Length`.
* A header without `Content-Length` throws before the function reads any part of the body. So does a
  header that announces more than `maxBody` bytes (`maxLspBodyBytes`).

The function reads the body in as many `read`s as the stream requires. -/
partial def readLspBody (getLine : IO String) (read : USize → IO ByteArray)
    (maxBody : Nat := maxLspBodyBytes) : IO (Option ByteArray) := do
  let mut len : Option Nat := none
  repeat
    let line ← getLine
    -- the end of the stream, also inside a header line (it then has no newline): a line of
    -- blanks cut there is not the blank line that ends the header
    if line.isEmpty || !line.endsWith "\n" then return none
    let t := line.trimAscii.toString
    if t.isEmpty then break
    if t.startsWith "Content-Length:" then len := (t.drop 15).trimAscii.toString.toNat?
  let some n := len | throw (IO.userError "LSP header without Content-Length")
  if n > maxBody then throw (IO.userError s!"LSP message of {n} bytes (the limit is {maxBody})")
  let mut b := ByteArray.empty
  while b.size < n do
    let chunk ← read (n - b.size).toUSize
    if chunk.isEmpty then return none
    b := b ++ chunk
  return some b

/-- The longest header line `FrameReader.getLine` accepts: 64 KiB (Lean's server writes one
`Content-Length` line). -/
def maxHeaderLineBytes : Nat := 64 * 1024

/-- A buffered byte source for `readLspBody`. It gives `getLine` and `read` over `readSome` (the
`Fd.readSome` of a pipe: at most the bytes of one read, empty at the end). -/
structure FrameReader where
  /-- The next bytes of the stream, empty at its end. -/
  readSome : IO ByteArray
  /-- Bytes read and not consumed yet are `buf[pos:]`. -/
  buf : IO.Ref ByteArray
  /-- The offset in `buf` of the first unconsumed byte. -/
  pos : IO.Ref Nat
  /-- The longest header line accepted. -/
  maxLine : Nat := maxHeaderLineBytes

/-- A reader over `readSome` with an empty buffer. -/
def FrameReader.new (readSome : IO ByteArray) (maxLine : Nat := maxHeaderLineBytes) :
    IO FrameReader :=
  return { readSome, buf := ← IO.mkRef .empty, pos := ← IO.mkRef 0, maxLine }

/-- The next line with its `\n` (decoded with loss), the rest without a `\n` at the end of the
stream, or `""` at the end. The function throws when the line, with its `\n`, is longer than
`maxLine` bytes, also when its newline did not come yet. The function examines each byte one time. A
read that brings no newline moves the search past what was searched. Thus, the cost is linear in the
length of the line, for all sizes of reads. -/
partial def FrameReader.getLine (r : FrameReader) : IO String := do
  let mut b ← r.buf.get
  let mut p ← r.pos.get
  -- the first byte not searched for a newline yet
  let mut scan := p
  repeat
    let nl? : Option Nat := Id.run do
      for i in [scan:b.size] do
        if b[i]! == 10 then return some i
      return none
    match nl? with
    | some i =>
      if i + 1 - p > r.maxLine then
        throw (IO.userError s!"LSP header line longer than {r.maxLine} bytes")
      r.buf.set b; r.pos.set (i + 1)
      return Ideil.Rt.IO.decodeLossy (b.extract p (i + 1))
    | none =>
      if b.size - p > r.maxLine then
        throw (IO.userError s!"LSP header line longer than {r.maxLine} bytes")
      let more ← r.readSome
      if more.isEmpty then
        r.buf.set .empty; r.pos.set 0
        return Ideil.Rt.IO.decodeLossy (b.extract p b.size)
      -- (the bytes of earlier lines are dropped once, at the first read of this call)
      if p > 0 then
        b := b.extract p b.size
        p := 0
      scan := b.size
      b := b ++ more
  return ""

/-- At most `n` bytes, from the buffer when it holds bytes, or else from one `readSome`. The result
is empty at the end of the stream. -/
def FrameReader.read (r : FrameReader) (n : USize) : IO ByteArray := do
  let b ← r.buf.get
  let p ← r.pos.get
  if p < b.size then
    let e := min b.size (p + n.toNat)
    if e == b.size then r.buf.set .empty; r.pos.set 0 else r.pos.set e
    return b.extract p e
  let more ← r.readSome
  if more.size ≤ n.toNat then return more
  r.buf.set more; r.pos.set n.toNat
  return more.extract 0 n.toNat

/-- `readLspBody` over a `FrameReader`. -/
def FrameReader.next (r : FrameReader) (maxBody : Nat := maxLspBodyBytes) :
    IO (Option ByteArray) :=
  readLspBody r.getLine r.read maxBody

/-! ## Tasks -/

/-- Runs `act` on a dedicated thread and forgets the task (a reader, a waiter). -/
def background (act : IO Unit) : IO Unit :=
  discard <| IO.asTask (prio := .dedicated) act

/-- Reads frames with `next` until it gives `none` (or throws, which counts as the end), and folds
each frame into `s` with `step`. Then it runs `atEnd`. The reader of the output of a child and the
reader of its stderr are each one of these. -/
partial def readLoop {Frame σ : Type} (next : IO (Option Frame)) (step : σ → Frame → IO σ)
    (atEnd : IO Unit) (s : σ) : IO Unit := do
  match ← (try next catch _ => pure none) with
  | some f => readLoop next step atEnd (← step s f)
  | none => atEnd

/-! ## The child's lifetime -/

/-- What the client knows about one spawned child, shared by its tasks. An engine's connection
record extends it with the child and its pipes. -/
structure Link where
  /-- The generation of the spawn (`Client.nextGen`). The reader ignores the output of an older
  child. An orderly shutdown sets it to 0, so the reader does not report the expected end as a
  crash. -/
  gen : Nat
  /-- Cleared when a write fails, when the output ends and when the child is killed. -/
  alive : IO.Ref Bool
  /-- Set one time, by the waiter task (`watchExit`), the only caller of the `wait` of the child. -/
  exitCode : IO.Ref (Option UInt32)
  /-- Set when the child's stderr reached its end (for engines that wait for the whole tail). -/
  stderrDone : IO.Ref Bool
  /-- The time when the write of the current frame to the child started (`IO.monoMsNow`). It is
  `none` when no write runs (`write`, read by `watchWrites`). -/
  writingSince : IO.Ref (Option Nat)

/-- A fresh `Link` for generation `gen`: alive, not exited. -/
def Link.new (gen : Nat) : IO Link :=
  return { gen, alive := ← IO.mkRef true, exitCode := ← IO.mkRef none,
           stderrDone := ← IO.mkRef false, writingSince := ← IO.mkRef none }

/-- Starts the waiter task: `wait` for the child, then record its exit code (255 when `wait`
throws). -/
def Link.watchExit (l : Link) (wait : IO UInt32) : IO Unit :=
  background do
    let code ← try wait catch _ => pure 255
    l.exitCode.set (some code)

/-- How long (ms) the write of one frame can take before the child counts as dead (`watchWrites`). A
child that reads its input takes a frame of megabytes in much less time. -/
def writeDeadlineMs : Nat := 10000

/-- Starts the write watch of `l`. Every 250 ms, when `l` is alive, the watch examines the current
frame. If its write started more than `deadlineMs` ago, the watch marks `l` dead and runs `onStuck`.
(The child stopped the read of its input, and the pipe is full.) `onStuck` kills the child. The
blocked write then fails and frees the write lock, when no other process holds the input of the
child. (IDEiL's own workers move their pipes away from the processes that they start,
`Ideil.Engine.Worker.protocolFds`. A process that a language server started can hold its input.)
Thus, the other
writers, a restart and the quit continue. -/
def Link.watchWrites (l : Link) (onStuck : IO Unit) (deadlineMs : Nat := writeDeadlineMs) :
    IO Unit :=
  background do
    repeat
      IO.sleep 250
      unless ← l.alive.get do break
      if let some t ← l.writingSince.get then
        if (← IO.monoMsNow) ≥ t + deadlineMs then
          l.alive.set false
          try onStuck catch _ => pure ()
          break

/-- Waits until the exit code of the child is known, or until `ms` passed. With `stderr`, it also
waits for the end of its stderr. It polls every 10 ms. -/
def Link.awaitExit (l : Link) (ms : Nat) (stderr : Bool := false) : IO Unit := do
  let deadline := (← IO.monoMsNow) + ms
  while ((← l.exitCode.get).isNone || (stderr && !(← l.stderrDone.get))) &&
      (← IO.monoMsNow) < deadline do
    IO.sleep 10

/-- ` (exit code N)`, or nothing when the code is not known. -/
def exitSuffix (code? : Option UInt32) : String :=
  match code? with
  | some code => s!" (exit code {code})"
  | none => ""

/-- `<who> exited (exit code N): <tail>`. This is the status line for a child that went away. It has
the code and the tail of stderr only when they are known. -/
def exitReport (who : String) (code? : Option UInt32) (tail : String) : String :=
  s!"{who} exited{exitSuffix code?}{if tail.isEmpty then "" else ": " ++ tail}"

/-- How long an orderly shutdown waits for the answer to its `shutdown` request (ms). -/
def shutdownReplyMs : Nat := 2000

/-- How long an orderly shutdown then waits for the child to exit by itself (ms). -/
def shutdownExitMs : Nat := 2000

/-- How many stderr lines a client keeps for its exit report. -/
def tailLines : Nat := 20

/-- Stops a child. If it is still `alive`, the function does these steps:

1. `orderly`: the shutdown of the protocol (a request awaited for at most `shutdownReplyMs`, then an
   exit notification);
2. `detach`, so that its end is not reported as a crash;
3. a wait of up to `exitMs` for the child to exit by itself.

In all cases, `kill` comes last. Without a child, there is nothing to do. -/
def stop (l? : Option Link) (orderly detach kill : IO Unit) (exitMs : Nat := shutdownExitMs) :
    IO Unit := do
  let some l := l? | return
  if ← l.alive.get then
    orderly
    detach
    l.awaitExit exitMs
  kill

/-! ## Requests -/

/-- The request side of a client. `Id` is how a request id looks on the wire, and `Resp` is what an
answer decodes to. The ids are allocated as numbers, and `toId` changes one into an `Id`. -/
structure Client (Id Resp : Type) [BEq Id] [Hashable Id] where
  /-- The next id to hand out. -/
  nextId : IO.Ref Nat
  /-- The requests that were sent and not answered yet, each with the promise that its answer
  resolves. -/
  pending : IO.Ref (Std.HashMap Id (IO.Promise (Except String Resp)))
  /-- Held when a frame is written, so frames from different threads never mix. -/
  writeLock : Std.Mutex Unit
  /-- The last generation handed out (`nextGen`). -/
  genCounter : IO.Ref Nat
  /-- The child's last `tailLines` stderr lines (and whatever else the engine wants reported
  with its exit). -/
  stderrTail : IO.Ref (Array String)

namespace Client

variable {Id Resp : Type} [BEq Id] [Hashable Id]

/-- A client whose first request id is `firstId`. -/
def new (firstId : Nat := 0) : IO (Client Id Resp) :=
  return { nextId := ← IO.mkRef firstId, pending := ← IO.mkRef {},
           writeLock := ← Std.Mutex.new (), genCounter := ← IO.mkRef 0,
           stderrTail := ← IO.mkRef #[] }

/-- A new request id (`firstId`, then one more each time). -/
def allocId (cl : Client Id Resp) : IO Nat :=
  cl.nextId.modifyGet fun n => (n, n + 1)

/-- A new generation for the next spawn (1, 2, …). -/
def nextGen (cl : Client Id Resp) : IO Nat :=
  cl.genCounter.modifyGet fun g => (g + 1, g + 1)

/-- Records a request under a new id and calls `send` with it. Returns the id and the promise that
its answer resolves. With `refuse? = some why`, nothing is recorded or sent, and the promise is
already resolved with the error `why` (the id is still used). -/
def request (cl : Client Id Resp) (toId : Nat → Id) (send : Id → IO Unit)
    (refuse? : Option String := none) : IO (Id × IO.Promise (Except String Resp)) := do
  let id := toId (← cl.allocId)
  let p ← IO.Promise.new
  if let some why := refuse? then
    p.resolve (.error why)
    return (id, p)
  cl.pending.modify (·.insert id p)
  send id
  return (id, p)

/-- Routes an answer. It resolves and forgets the pending request `id`. It ignores an unknown id
(timed out, already answered, or never sent). -/
def resolve (cl : Client Id Resp) (id : Id) (r : Except String Resp) : IO Unit := do
  if let some p := (← cl.pending.modifyGet fun m => (m[id]?, m.erase id)) then
    p.resolve r

/-- Waits at most `timeoutMs` for the answer to `id`. `none` on timeout: the request is
forgotten (a late answer is ignored) and `onTimeout` runs. A promise dropped unresolved gives
the error `request dropped`. -/
def await (cl : Client Id Resp) (id : Id) (p : IO.Promise (Except String Resp)) (timeoutMs : Nat)
    (onTimeout : IO Unit := pure ()) : IO (Option (Except String Resp)) := do
  match ← waitTimeout p.result? timeoutMs with
  | some (some r) => return some r
  | some none => return some (.error "request dropped")
  | none =>
    cl.pending.modify (·.erase id)
    onTimeout
    return none

/-- Forgets the pending request `id` without a resolution. -/
def forget (cl : Client Id Resp) (id : Id) : IO Unit :=
  cl.pending.modify (·.erase id)

/-- Resolves each pending request with the error `why`, and empties the table. -/
def failPending (cl : Client Id Resp) (why : String) : IO Unit := do
  let ps ← cl.pending.modifyGet fun m => (m, {})
  for (_, p) in ps do p.resolve (.error why)

/-- True if a request waits for its answer. -/
def inFlight (cl : Client Id Resp) : IO Bool :=
  return !(← cl.pending.get).isEmpty

/-- Writes one frame with `act` under the write lock, unless the child is no longer alive. A failed
write marks the child dead and gives the error to `onError` (the reader reports the exit). When
`act` runs, `Link.writingSince` tells when it started. Thus, `watchWrites` can end a write that the
child does not take. -/
def write (cl : Client Id Resp) (l : Link) (act : IO Unit) (onError : IO.Error → IO Unit) :
    IO Unit := do
  unless ← l.alive.get do return
  try
    cl.writeLock.atomically (m := IO) do
      unless ← l.alive.get do return
      l.writingSince.set (some (← IO.monoMsNow))
      try act finally l.writingSince.set none
  catch e =>
    l.alive.set false
    onError e

/-- Appends a line to the tail of stderr, and keeps the last `tailLines`. -/
def pushTail (cl : Client Id Resp) (line : String) : IO Unit :=
  cl.stderrTail.modify fun a => (if a.size ≥ tailLines then a.eraseIdxIfInBounds 0 else a).push line

/-- The stderr tail, one line per line. -/
def tailText (cl : Client Id Resp) : IO String :=
  return "\n".intercalate (← cl.stderrTail.get).toList

/-- The last steps of the reader when the output of the child ended. The child is no longer alive.
When it is still the `current` child, the function does these steps:

1. It waits up to `ms` for the exit code of the child (with `stderr`, also for the end of its
   stderr).
2. It gives `report` the code and the tail of stderr.
3. It fails each pending request with `why`. With `recheck`, it does this only when the child is
   still the current one after the wait.

The output of a replaced or detached child ends silently. -/
def endOfOutput (cl : Client Id Resp) (l : Link) (current : IO Bool) (ms : Nat)
    (report : Option UInt32 → String → IO Unit) (why : String) (stderr : Bool := false)
    (recheck : Bool := false) : IO Unit := do
  l.alive.set false
  if ← current then
    l.awaitExit ms stderr
    -- with `recheck`, a restart while the exit code was awaited made another child current: its
    -- requests and its error state are not this child's to end (the supervised engine's report
    -- itself may switch to its fallback, so it always reports)
    if !recheck || (← current) then
      report (← l.exitCode.get) (← cl.tailText)
      cl.failPending why

/-- Ends the use of a child by the client. The steps are `detach` (the engine forgets its
connection), and the child is no longer alive. Then `signal` runs (the kill of the engine, which
closes its pipes), and each pending request fails with `why`. -/
def kill (cl : Client Id Resp) (l : Link) (detach signal : IO Unit) (why : String) : IO Unit := do
  detach
  l.alive.set false
  signal
  cl.failPending why

end Client

end Ideil.Engine.Client
