/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean.Data.Lsp.Communication
import Ideil.Engine.Client
import Ideil.Engine.External
import Ideil.Engine.Supervised
import LeanTests.Support.Check
import LeanTests.Support.TempDir
import LeanTests.Support.Permits

/-!
# Engine client tests

Checks of the engine client. The core (`Ideil.Engine.Client`) against an in-process fake peer
(byte pipes whose reads return what the test chooses): frames split across reads and several in
one read, answers out of order, a timeout, a child that dies, the order of a shutdown. Then what
`External` and `Supervised` put on the wire and report, each driven against a scripted fake child
(a small Python or shell program standing in for `lean --server` or the worker): request ids, the
messages of an orderly shutdown and their order, the kill when the child does not exit, status
strings of a child that dies, a request to a dead child, a timed-out request, an answer to a
server-to-client request. Run by `ideil-engine-test`.
-/

namespace LeanTests.EngineClient

open Ideil.Engine LeanTests.Support

/-- A fake `lean --server`: LSP over stdio, every message it gets logged as one line
(`<method> <id>`, `<method>` for a notification, `response <id> <result>`) to the file named by
its second argument; the third is the mode (`normal`, `noexit`: ignores `exit`). It answers
`initialize`, `waitForDiagnostics` and `shutdown`, never `$/lean/plainGoal`; on `didOpen` it sends
a busy progress, one diagnostic and an idle progress; before it answers `waitForDiagnostics` it
sends a server-to-client request. -/
def fakeLspPy : String := "import sys, json
log_path, mode = sys.argv[2], sys.argv[3]
inp, out = sys.stdin.buffer, sys.stdout.buffer
def log(s):
    with open(log_path, 'a') as f: f.write(s + '\\n')
def send(o):
    b = json.dumps(o, separators=(',', ':'), sort_keys=True).encode()
    out.write(b'Content-Length: %d\\r\\n\\r\\n' % len(b) + b); out.flush()
def read():
    n = None
    while True:
        line = inp.readline()
        if not line: return None
        line = line.strip()
        if not line: break
        if line.startswith(b'Content-Length:'): n = int(line[15:])
    return json.loads(inp.read(n))
def rng(l): return {'start': {'line': l, 'character': 0}, 'end': {'line': l + 1, 'character': 0}}
while True:
    m = read()
    if m is None:
        log('eof'); break
    meth, mid = m.get('method'), m.get('id')
    if meth is None:
        log('response %s %s' % (mid, json.dumps(m.get('result')))); continue
    log(meth if mid is None else '%s %s' % (meth, mid))
    if meth == 'initialize':
        send({'jsonrpc': '2.0', 'id': mid, 'result': {'capabilities': {}}})
    elif meth == 'textDocument/didOpen':
        uri = m['params']['textDocument']['uri']
        td = {'uri': uri, 'version': 0}
        send({'jsonrpc': '2.0', 'method': '$/lean/fileProgress',
              'params': {'textDocument': td, 'processing': [{'range': rng(5), 'kind': 1}]}})
        send({'jsonrpc': '2.0', 'method': 'textDocument/publishDiagnostics',
              'params': {'uri': uri, 'version': 0,
                         'diagnostics': [{'range': rng(1), 'severity': 1, 'message': 'bad'}]}})
        send({'jsonrpc': '2.0', 'method': '$/lean/fileProgress',
              'params': {'textDocument': td, 'processing': []}})
    elif meth == 'textDocument/waitForDiagnostics':
        send({'jsonrpc': '2.0', 'id': 'r1', 'method': 'workspace/semanticTokens/refresh'})
        send({'jsonrpc': '2.0', 'id': mid, 'result': {}})
    elif meth == 'shutdown':
        send({'jsonrpc': '2.0', 'id': mid, 'result': None})
    elif meth == 'exit' and mode != 'noexit':
        log('bye'); sys.exit(0)
"

/-- A fake worker (`ideil-engine --serve`): one JSON line per message, each request logged as
`<request> <id>` to the file named by its first argument; the second is the mode (`normal`,
`noexit`: answers `shutdown` but keeps running). It answers `waitIdle` (true) and `shutdown`,
never `goalsAt`. -/
def fakeWorkerPy : String := "import sys, json
log_path, mode = sys.argv[1], sys.argv[2]
def log(s):
    with open(log_path, 'a') as f: f.write(s + '\\n')
def send(o):
    sys.stdout.write(json.dumps(o, separators=(',', ':')) + '\\n'); sys.stdout.flush()
for line in sys.stdin:
    m = json.loads(line)
    req = m['req']
    name = req if isinstance(req, str) else next(iter(req))
    log('%s %d' % (name, m['id']))
    if name == 'waitIdle':
        send({'id': m['id'], 'resp': {'bool': {'b': True}}})
    elif name == 'shutdown':
        send({'id': m['id'], 'resp': 'unit'})
        if mode != 'noexit':
            log('bye'); sys.exit(0)
log('eof')
"

/-- An executable `dir/name` running `body` with `/bin/sh`. -/
def writeSh (dir : System.FilePath) (name body : String) : IO String := do
  let p := dir / name
  IO.FS.writeFile p ("#!/bin/sh\n" ++ body ++ "\n")
  IO.setAccessRights p { user := { read := true, write := true, execution := true } }
  return p.toString

/-- An executable `dir/name` that runs the Python program `py` (isolated mode) with its
arguments. -/
def writePy (dir : System.FilePath) (name py : String) : IO String := do
  IO.FS.writeFile (dir / s!"{name}.py") py
  writeSh dir name s!"exec python3 -I \"$0.py\" \"$@\""

/-- The log's lines (empty when there is none yet). -/
def logLines (p : System.FilePath) : IO (List String) := do
  if !(← p.pathExists) then return []
  return ((← IO.FS.readFile p).splitOn "\n").filter (!·.isEmpty)

/-- Polls `cond` every 20 ms for at most `ms`; then `cond` once more (a read of the state, made
after the wait). -/
def waitFor (ms : Nat) (cond : IO Bool) : IO Bool := do
  LeanTests.Support.waitUntil cond ms (stepMs := 20)
  cond

/-- The pid in a status label `… (pid N)…`. -/
def pidOf (label : String) : Option Nat :=
  match label.splitOn "(pid " with
  | [_, rest] => (rest.takeWhile Char.isDigit).toString.toNat?
  | _ => none

/-- Whether process `pid` still exists (`ps -p`). -/
def running (pid : Nat) : IO Bool := do
  let o ← IO.Process.output { cmd := "ps", args := #["-o", "pid=", "-p", toString pid] }
  return o.exitCode == 0 && !o.stdout.trimAscii.isEmpty

/-- `act`'s result and its wall time, as a measured time (`LeanTests.Support.timeOf`): it is
compared only through the support module, a floor (`floorCheck`: load only lengthens a wait) or a
ceiling that is not judged on a loaded machine (`loadBoundTime`). -/
def timed {α : Type} (act : IO α) : IO (α × LeanTests.Support.Span) := timeOf act

/-- `n` milliseconds, as the limit of a measured time (`floorCheck`, `loadBoundTime`). -/
def msBound (n : Nat) : LeanTests.Support.Span := LeanTests.Support.Span.ofMs n

/-! ## The core, against an in-process fake peer -/

/-- One direction of a fake pipe: the chunks written and not read yet, and whether the writer
closed it. A read returns at most one chunk (so a test decides where reads split). -/
structure FakePipe where
  /-- The chunks written and not read yet. -/
  chunks : IO.Ref (Array ByteArray)
  /-- Whether the writer closed the pipe. -/
  closed : IO.Ref Bool

private def FakePipe.new : IO FakePipe :=
    return { chunks := ← IO.mkRef #[], closed := ← IO.mkRef false }

private def FakePipe.push (f : FakePipe) (b : ByteArray) : IO Unit := f.chunks.modify (·.push b)

private def FakePipe.close (f : FakePipe) : IO Unit := f.closed.set true

/-- The next bytes (at most `n`, at most one chunk), waiting for a chunk; empty once closed and
drained. -/
partial def FakePipe.read (f : FakePipe) (n : Nat) : IO ByteArray := do
  -- one atomic step: the writer pushes from another thread
  let got ← f.chunks.modifyGet fun cs =>
    if h : 0 < cs.size then
      let c := cs[0]
      if c.size ≤ n then (some c, cs.eraseIdx 0) else (some (c.extract 0 n),
          cs.set 0 (c.extract n c.size))
    else (none, cs)
  if let some b := got then return b
  if ← f.closed.get then
    -- a chunk pushed just before the close
    if (← f.chunks.get).isEmpty then return .empty
    return ← f.read n
  IO.sleep 1
  f.read n

/-- The pipe as the reading end of a stream: `read` as above, `getLine` up to and including
`\n` (or what is left at the end). -/
def FakePipe.stream (f : FakePipe) : IO.FS.Stream where
  flush := pure ()
  read n := f.read n.toNat
  write b := f.push b
  getLine := do
    let mut acc := ByteArray.empty
    repeat
      let b ← f.read 1
      if b.isEmpty then break
      acc := acc ++ b
      if b[0]! == 10 then break
    return String.fromUTF8! acc
  putStr s := f.push s.toUTF8
  isTty := pure false

/-- `s` as chunks of the given sizes (the rest as the last chunk). -/
def chunked (s : String) (sizes : List Nat) : Array ByteArray := Id.run do
  let b := s.toUTF8
  let mut out := #[]
  let mut i := 0
  for n in sizes do
    if i ≥ b.size then break
    out := out.push (b.extract i (i + n))
    i := i + n
  if i < b.size then out := out.push (b.extract i b.size)
  return out

/-- Every body `readLspBody` reads from `chunks` until the end. -/
partial def bodiesOf (chunks : Array ByteArray) : IO (Array String) := do
  let f ← FakePipe.new
  for c in chunks do f.push c
  f.close
  let rec go (acc : Array String) : IO (Array String) := do
    match ← Client.readLspBody f.stream.getLine f.stream.read with
    | some b => go (acc.push (String.fromUTF8! b))
    | none => return acc
  go #[]

private def framingTests (check : Check) : IO Unit := do
  -- the same bytes as the toolchain's writer
  let msg : Lean.JsonRpc.Message := .request (.num 7) "textDocument/hover" (some (.obj {}))
  let buf ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  Lean.IO.FS.Stream.writeLspMessage (IO.FS.Stream.ofBuffer buf) msg
  let body := (Lean.toJson msg).compress
  check "engine client: lspFrame is the toolchain's LSP frame"
    (String.fromUTF8! (← buf.get).data == Client.lspFrame body) (Client.lspFrame body)
  check "engine client: lineFrame is the text and a newline"
    (Client.lineFrame "{\"id\":1}" == "{\"id\":1}\n".toUTF8) ""
  let a := "{\"jsonrpc\":\"2.0\",\"id\":1,\"result\":\"π ≠ 3\"}"
  let b := "{\"jsonrpc\":\"2.0\",\"method\":\"x\"}"
  let two := Client.lspFrame a ++ Client.lspFrame b
  check "engine client: two frames in one read"
    ((← bodiesOf #[two.toUTF8]) == #[a, b]) ""
  check "engine client: a frame split across reads (header, blank line, body)"
    ((← bodiesOf (chunked two [3, 11, 5, 1, 1, 7, 2, 30, 1]))  == #[a, b]) ""
  check "engine client: a frame one byte per read"
    ((← bodiesOf (chunked two (List.replicate two.utf8ByteSize 1))) == #[a, b]) ""
  check "engine client: the body length counts UTF-8 bytes"
    ((← bodiesOf (chunked (Client.lspFrame a) [30])) == #[a]) ""
  check "engine client: other header lines are skipped"
    ((← bodiesOf #[s!"Content-Type: application/json\r\n{Client.lspFrame b}".toUTF8]) == #[b]) ""
  check "engine client: the stream ending inside a body is the end"
    ((← bodiesOf #[(Client.lspFrame a).toUTF8.extract 0 30]) == #[]) ""
  let noLen ← try
      discard <| bodiesOf #["X-Other: 1\r\n\r\n{}".toUTF8]; pure false
    catch _ => pure true
  check "engine client: a header without Content-Length throws" noLen ""

/-- A fake peer: reads the client's frames from `inp` (`{"id":n,…}`) until it has `count`, then
answers each with `{"id":n,"result":n*10}` in reverse order on `out`. -/
def answerReversed (inp out : FakePipe) (count : Nat) : IO Unit := do
  let mut ids := #[]
  while ids.size < count do
    let some b ← Client.readLspBody inp.stream.getLine inp.stream.read | return
    let some id := (Lean.Json.parse (String.fromUTF8! b)).toOption.bind
      (·.getObjValAs? Nat "id" |>.toOption) | return
    ids := ids.push id
  for id in ids.reverse do
    out.push (Client.lspFrame s!"\{\"id\":{id},\"result\":{id * 10}}").toUTF8

/-- The reader a test client runs: each body's `id` and `result` resolved through `cl`. -/
def readAnswers (cl : Client.Client Nat Nat) (out : FakePipe) (atEnd : IO Unit) : IO Unit :=
  Client.readLoop (Client.readLspBody out.stream.getLine out.stream.read) (fun () b => do
      let j := (Lean.Json.parse (String.fromUTF8! b)).toOption.getD .null
      if let (.ok id, .ok r) := (j.getObjValAs? Nat "id", j.getObjValAs? Nat "result") then
        cl.resolve id (.ok r)) atEnd ()

private def requestTests (check : Check) : IO Unit := do
  -- ids
  let c0 ← Client.Client.new (Id := Nat) (Resp := Nat) 0
  let c1 ← Client.Client.new (Id := Nat) (Resp := Nat) 1
  let ids0 ← (List.range 3).mapM fun _ => c0.allocId
  let ids1 ← (List.range 3).mapM fun _ => c1.allocId
  check "engine client: ids count up from the first id" (ids0 == [0, 1, 2] && ids1 == [1, 2, 3])
    s!"{ids0} {ids1}"
  let gens ← (List.range 2).mapM fun _ => c0.nextGen
  check "engine client: generations count up from 1" (gens == [1, 2]) s!"{gens}"
  -- a refused request: resolved at once, not pending, not sent, its id used up
  let sent ← IO.mkRef 0
  let (id, p) ← c1.request (fun n => n) (fun _ => sent.modify (· + 1)) (refuse? := some "no worker")
  let r ← c1.await id p 1000
  check "engine client: a refused request answers its error at once and is not sent"
    (r.map (·.toOption) == some none && !(← c1.inFlight) && (← sent.get) == 0 &&
     (← c1.allocId) == 5) ""
  -- out of order: three requests answered in reverse order reach their own awaiters
  let toPeer ← FakePipe.new
  let fromPeer ← FakePipe.new
  let cl ← Client.Client.new (Id := Nat) (Resp := Nat) 0
  let link ← Client.Link.new 1
  Client.background (answerReversed toPeer fromPeer 3)
  Client.background (readAnswers cl fromPeer (pure ()))
  let send (id : Nat) : IO Unit :=
    cl.write link (toPeer.push (Client.lspFrame s!"\{\"id\":{id}}").toUTF8) fun _ => pure ()
  let reqs ← (List.range 3).mapM fun _ => cl.request (fun n => n) send
  let answers ← reqs.mapM fun (id, p) => cl.await id p 5000
  check "engine client: answers out of order reach their requests"
    (answers.map (·.bind (·.toOption)) == [some 0, some 10, some 20] && !(← cl.inFlight))
    s!"{answers.map (·.bind (·.toOption))}"
  toPeer.close
  fromPeer.close
  -- a timeout: forgotten, `onTimeout` runs, a late answer is ignored
  let timedOut ← IO.mkRef false
  let (id, p) ← cl.request (fun n => n) fun _ => pure ()
  let (r, ms) ← timed (cl.await id p 60 (timedOut.set true))
  cl.resolve id (.ok 1)
  check "engine client: a request times out, is forgotten and runs onTimeout"
    (r.isNone && (← timedOut.get) && !(← cl.inFlight)) ""
  floorCheck check "engine client: a request that times out waits its timeout" ms (msBound 55)
  let late ← waitTimeout p.result? 50
  check "engine client: an answer after the timeout is ignored"
    (!(late matches some (some (.ok _)))) ""
  -- a dropped promise
  let (id, p) ← cl.request (fun n => n) fun _ => pure ()
  cl.forget id
  let r ← cl.await id p 50
  check "engine client: a forgotten request times out like an unanswered one" r.isNone ""
  -- failPending
  let ps ← (List.range 2).mapM fun _ => cl.request (fun n => n) fun _ => pure ()
  cl.failPending "gone"
  let rs ← ps.mapM fun (id, p) => cl.await id p 1000
  check "engine client: failPending answers every pending request with its error"
    (rs.all (· matches some (.error "gone")) && !(← cl.inFlight)) ""
  -- writes: not to a dead child; a failed write marks it dead
  let wrote ← IO.mkRef false
  let errs ← IO.mkRef #[]
  let dead ← Client.Link.new 2
  dead.alive.set false
  cl.write dead (wrote.set true) fun e => errs.modify (·.push (toString e))
  let bad ← Client.Link.new 3
  cl.write bad (throw (IO.userError "EPIPE")) fun e => errs.modify (·.push (toString e))
  check "engine client: no write to a dead child; a failed write marks it dead"
    (!(← wrote.get) && !(← bad.alive.get) && (← errs.get) == #["EPIPE"]) s!"{← errs.get}"
  -- the stderr tail
  for i in [0:25] do cl.pushTail s!"l{i}"
  let tail ← cl.stderrTail.get
  check "engine client: the stderr tail keeps the last 20 lines"
    (tail.size == 20 && tail[0]? == some "l5" && tail.back? == some "l24") ""

private def lifetimeTests (check : Check) : IO Unit := do
  check "engine client: exit reports"
    (Client.exitReport "worker" (some 3) "boom" == "worker exited (exit code 3): boom" &&
     Client.exitReport "lean --server" none "" == "lean --server exited") ""
  -- a child that dies: the reader ends, the exit code is waited for, pending requests fail
  let cl ← Client.Client.new (Id := Nat) (Resp := Nat) 0
  let out ← FakePipe.new
  let link ← Client.Link.new 1
  link.watchExit (do IO.sleep 50; pure 7)
  cl.pushTail "boom"
  let report ← IO.mkRef (none : Option String)
  let done ← IO.mkRef false
  let (id, p) ← cl.request (fun n => n) fun _ => pure ()
  Client.background <| readAnswers cl out do
    cl.endOfOutput link (pure true) 2000 (fun code tail =>
      report.set (some (Client.exitReport "fake" code tail))) "fake exited"
    done.set true
  out.close
  let r ← cl.await id p 5000
  let _ ← waitFor 2000 done.get
  check "engine client: a dead child: exit code and tail reported, pending requests fail"
    ((← report.get) == some "fake exited (exit code 7): boom" && !(← link.alive.get) &&
     r matches some (.error "fake exited")) s!"{← report.get}"
  -- no exit code within the deadline: reported without one
  let link2 ← Client.Link.new 2
  let (_, ms) ← timed <| cl.endOfOutput link2 (pure true) 80 (fun code tail =>
    report.set (some (Client.exitReport "fake" code tail))) "fake exited"
  check "engine client: the exit code is waited for at most the deadline"
    ((← report.get) == some "fake exited: boom") s!"{← report.get}"
  floorCheck check "engine client: the exit code is waited for until the deadline" ms
    (msBound 75)
  loadBoundTime check "engine client: the wait for the exit code ends at the deadline" ms
    (msBound 1000) (strict := true)
  -- with the stderr wait: until stderr ended too
  let link3 ← Client.Link.new 3
  link3.exitCode.set (some 0)
  Client.background do IO.sleep 60; link3.stderrDone.set true
  let (_, ms) ← timed <| cl.endOfOutput link3 (pure true) 2000 (fun _ _ => pure ()) "x"
    (stderr := true)
  floorCheck check "engine client: the end of stderr is waited for when asked" ms (msBound 55)
  loadBoundTime check "engine client: the wait for the end of stderr ends when stderr ends" ms
    (msBound 1500) (strict := true)
  -- a replaced child's output ends silently
  report.set none
  let (_, p) ← cl.request (fun n => n) fun _ => pure ()
  let link4 ← Client.Link.new 4
  cl.endOfOutput link4 (pure false) 2000 (fun _ _ => report.set (some "x")) "x"
  check "engine client: the end of a replaced child is not reported"
    ((← report.get).isNone && (← cl.inFlight) && !(← IO.hasFinished p.result?)) ""
  cl.failPending "cleanup"
  -- shutdown ordering
  let events ← IO.mkRef (#[] : Array String)
  let ev (s : String) : IO Unit := events.modify (·.push s)
  let link5 ← Client.Link.new 5
  let (_, ms) ← timed <| Client.stop (some link5)
    (do ev "orderly"; Client.background (do IO.sleep 30; link5.exitCode.set (some 0)))
    (ev "detach") (ev "kill")
  check "engine client: stop: orderly shutdown, detach, the exit, then the kill"
    ((← events.get) == #["orderly", "detach", "kill"]) s!"{← events.get}"
  loadBoundTime check "engine client: stop: a child that exits ends the stop at once" ms
    (msBound 1000) (strict := true)
  events.set #[]
  let link6 ← Client.Link.new 6
  let (_, ms) ← timed <| Client.stop (some link6) (ev "orderly") (ev "detach") (ev "kill")
    (exitMs := 100)
  check "engine client: stop: a child that does not exit is killed after the exit wait"
    ((← events.get) == #["orderly", "detach", "kill"]) s!"{← events.get}"
  floorCheck check "engine client: stop: the kill comes after the exit wait" ms (msBound 95)
  events.set #[]
  link6.alive.set false
  Client.stop (some link6) (ev "orderly") (ev "detach") (ev "kill")
  Client.stop none (ev "orderly") (ev "detach") (ev "kill")
  check "engine client: stop: a dead child is only killed, no child is nothing"
    ((← events.get) == #["kill"]) s!"{← events.get}"
  -- kill: detach, dead, signal, then the pending requests fail
  events.set #[]
  let link7 ← Client.Link.new 7
  let (id, p) ← cl.request (fun n => n) fun _ => pure ()
  cl.kill link7 (ev "detach") (do ev s!"signal alive={← link7.alive.get} pending={← cl.inFlight}")
    "restarted"
  let r ← cl.await id p 1000
  check "engine client: kill: detach, signal the dead child, then fail what is pending"
    ((← events.get) == #["detach", "signal alive=false pending=true"] &&
     r matches some (.error "restarted")) s!"{← events.get}"

/-! ## External (`lean --server`) -/

private def externalTests (check : Check) (dir : System.FilePath) : IO Unit := do
  let fake ← writePy dir "fake-lean" fakeLspPy
  -- a session: open, diagnostics, a goal request that times out, an orderly shutdown
  let log := dir / "lsp.log"
  let doc := dir / "A.lean"
  IO.FS.writeFile doc "theorem t : True := trivial\n"
  let eng ← External.create (LeanTests.Support.permit .engine)
    (cwd := some dir) (serverArgs := #[log.toString, "normal"])
    (goalTimeoutMs := 300) (leanCmd := fake)
  eng.openDoc doc "theorem t : True := trivial\n"
  let idle ← eng.waitIdle 5000
  let st ← eng.status
  let ds ← eng.diagnostics
  check "engine client: external waitIdle answered" idle ""
  check "engine client: external progress and diagnostics folded in"
    (!st.busy && st.progressLine.isNone && st.lastError.isNone &&
     ds.map (·.message) == #["bad"]) s!"{repr st} {ds.map (·.message)}"
  check "engine client: external label names the pid"
    (st.label.startsWith "lean --server (pid " && (pidOf st.label).isSome) st.label
  let (g, ms) ← timed (eng.goalsAt ⟨0, 0⟩)
  -- the timeout re-sends the document (a killed file worker leaves the server silent)
  check "engine client: external goal request times out after the goal timeout" g.isNone ""
  floorCheck check "engine client: external goal request waits the goal timeout" ms
    (msBound 280)
  loadBoundTime check "engine client: external goal request ends at the goal timeout" ms
    (msBound 3000) (strict := true)
  let (_, ms) ← timed eng.shutdown
  let _ ← waitFor 2000 (return (← logLines log).contains "bye")
  let lines ← logLines log
  check "engine client: external messages, ids and their order"
    (lines == ["initialize 0", "initialized", "textDocument/didOpen",
      "textDocument/waitForDiagnostics 1", "response r1 null", "$/lean/plainGoal \
            2", "$/cancelRequest", "textDocument/didChange",
      "shutdown 3", "exit", "bye"]) s!"{lines}"
  loadBoundTime check "engine client: external orderly shutdown needs no kill" ms
    (msBound 1500) (strict := true)
  -- a server that ignores `exit`: killed once the exit wait is over
  let log2 := dir / "lsp-second.log"
  let eng2 ← External.create (LeanTests.Support.permit .engine)
    (cwd := some dir) (serverArgs := #[log2.toString, "noexit"])
    (goalTimeoutMs := 300) (leanCmd := fake)
  let pid? := pidOf (← eng2.status).label
  let (_, ms) ← timed eng2.shutdown
  let gone ← match pid? with
    | some pid => waitFor 2000 (return !(← running pid))
    | none => pure false
  check "engine client: external shutdown kills a server that does not exit, after the wait"
    (gone && (← logLines log2).getLast? == some "exit") s!"gone={gone} {← logLines log2}"
  floorCheck check "engine client: external shutdown waits for the exit before the kill" ms
    (msBound 1900)
  loadBoundTime check "engine client: external shutdown ends after the exit wait" ms
    (msBound 6000) (strict := true)
  -- a server that dies at once
  let dead ← writeSh dir "dead-lean" "echo boom >&2\nsleep 0.2\nexit 3"
  let eng3 ← External.create (LeanTests.Support.permit .engine)
    (cwd := some dir) (goalTimeoutMs := 300) (leanCmd := dead)
  let st ← eng3.status
  check "engine client: external dead server reported with its exit code and stderr"
    (st.lastError == some "initialize failed: lean --server exited (exit code 3): boom" &&
     !st.busy) s!"{st.lastError}"
  eng3.openDoc doc "theorem t : True := trivial\n"
  let (g, ms) ← timed (eng3.goalsAt ⟨0, 0⟩)
  check "engine client: external request to a dead server answers" g.isNone ""
  loadBoundTime check "engine client: external request to a dead server answers at once" ms
    (msBound 280) (strict := true)
  eng3.shutdown

/-! ## Supervised (the worker) -/

private def supervisedTests (check : Check) (dir : System.FilePath) : IO Unit := do
  let fake ← writePy dir "fake-worker" fakeWorkerPy
  let log := dir / "worker.log"
  let eng ← Supervised.create fake #[log.toString, "normal"] 300
    (gate := LeanTests.Support.permit .engine)
  eng.openDoc (dir / "B.lean") "def x := 1\n"
  let idle ← eng.waitIdle 5000
  check "engine client: supervised waitIdle answered" idle ""
  let st ← eng.status
  check "engine client: supervised label names the pid"
    (st.label.startsWith "supervised (pid " && (pidOf st.label).isSome) st.label
  let (g, ms) ← timed (eng.goalsAt ⟨0, 0⟩)
  -- the query timeout: two goal timeouts and the round trip
  check "engine client: supervised goal request times out after the query timeout" g.isNone ""
  floorCheck check "engine client: supervised goal request waits the query timeout" ms
    (msBound 2500)
  loadBoundTime check "engine client: supervised goal request ends at the query timeout" ms
    (msBound 6000) (strict := true)
  let (_, ms) ← timed eng.shutdown
  let _ ← waitFor 2000 (return (← logLines log).contains "bye")
  let lines ← logLines log
  check "engine client: supervised requests, ids and their order (no cancel)"
    (lines == ["openDoc 1", "waitIdle 2", "goalsAt 3", "shutdown 4", "bye"]) s!"{lines}"
  loadBoundTime check "engine client: supervised orderly shutdown needs no kill" ms
    (msBound 1500) (strict := true)
  -- a worker that answers `shutdown` but does not exit: killed after the wait
  let log2 := dir / "worker2.log"
  let eng2 ← Supervised.create fake #[log2.toString, "noexit"] 300
    (gate := LeanTests.Support.permit .engine)
  let pid? := pidOf (← eng2.status).label
  let (_, ms) ← timed eng2.shutdown
  let gone ← match pid? with
    | some pid => waitFor 2000 (return !(← running pid))
    | none => pure false
  check "engine client: supervised shutdown kills a worker that does not exit, after the wait"
    gone s!"gone={gone} {← logLines log2}"
  floorCheck check "engine client: supervised shutdown waits for the exit before the kill" ms
    (msBound 1900)
  loadBoundTime check "engine client: supervised shutdown ends after the exit wait" ms
    (msBound 6000) (strict := true)
  -- a worker that dies at once
  let dead ← writeSh dir "dead-worker" "echo boom >&2\nexit 3"
  let eng3 ← Supervised.create dead #[] 300
    (gate := LeanTests.Support.permit .engine)
  let _ ← waitFor 5000 (return (← eng3.status).lastError.isSome)
  let st ← eng3.status
  check "engine client: supervised dead worker reported with its exit code and stderr"
    (st.lastError == some "worker exited (exit code 3): boom" && !st.busy &&
     st.progressLine.isNone) s!"{st.lastError}"
  let (g, ms) ← timed (eng3.goalsAt ⟨0, 0⟩)
  check "engine client: supervised request to a dead worker answers" g.isNone ""
  loadBoundTime check "engine client: supervised request to a dead worker answers at once" ms
    (msBound 500) (strict := true)
  eng3.shutdown
  -- a worker that reports a stack overflow: its line replaces the backtrace
  let ovf ← writeSh dir "ovf-worker"
    "echo 'Stack overflow detected. Aborting.' >&2\necho 'frame 1' >&2\nexit 134"
  let eng4 ← Supervised.create ovf #[] 300
    (gate := LeanTests.Support.permit .engine)
  let _ ← waitFor 5000 (return (← eng4.status).lastError.isSome)
  let st ← eng4.status
  check "engine client: supervised stack overflow reported as such"
    (st.lastError == some "worker exited (exit code 134): Stack overflow detected. Aborting.")
      s!"{st.lastError}"
  eng4.shutdown
  -- a process of the document can write such a line, and a long one: the exit code is the reason,
  -- and the lines are quoted as output, each cut
  check "engine client: another exit code is not reported as a stack overflow"
    (Supervised.exitReport (some 3) (some "deep recursion was detected") "last line" ==
        "worker exited (exit code 3): last line" &&
      Supervised.exitReport none (some "Stack overflow") "frame" ==
        "worker exited: Stack overflow") ""
  check "engine client: Lean's report of a deep recursion reads as one of a stack overflow"
    (Supervised.overflowReport? "libc++abi: terminating due to uncaught exception of type \
          lean::throwable: deep recursion was detected at 'interpreter' (potential solution: \
          increase elaboration stack size using the `lean --tstack` fl" ==
        some "Stack overflow detected (deep recursion was detected at 'interpreter')" &&
      Supervised.overflowReport? "frame 1" == none) ""
  let word ← writeSh dir "word-worker"
    "printf '%05000d\\n' 7 >&2\necho 'note: deep recursion was detected' >&2\nexit 3"
  let eng5 ← Supervised.create word #[] 300
    (gate := LeanTests.Support.permit .engine)
  let _ ← waitFor 5000 (return (← eng5.status).lastError.isSome)
  let st ← eng5.status
  check "engine client: a long line of the worker's output is cut in the exit report"
    (st.lastError == some ("worker exited (exit code 3): " ++ "".pushn '0' 200 ++
      "\nnote: deep recursion was detected")) s!"{st.lastError}"
  eng5.shutdown
  -- a worker that closes its input and ends half a second later: the write that fails before the
  -- end does not stand for the reason, and the worker counts as ended at once
  let closed := dir / "closed"
  let shut ← writeSh dir "shut-worker"
    s!"exec 0<&-\n: >'{closed}'\nsleep 0.5\necho boom >&2\nexit 3"
  let (eng6, h) ← Supervised.createWith shut #[] 300
    (gate := LeanTests.Support.permit .engine)
  let _ ← waitFor 5000 closed.pathExists
  eng6.openDoc "/tmp/ideil-shut.lean" ("".pushn '-' 200000)
  let early ← h.hasEnded
  let _ ← waitFor 10000 (return (← h.ended?).isSome)
  let why? ← h.ended?
  check "engine client: a failed write does not replace the reason of the worker's end"
    (early && why? == some "worker exited (exit code 3): boom") s!"{early} {why?}"
  eng6.shutdown

/-- Every check of this file. -/
def run (check : Check) : IO Unit :=
  withTempDir fun dir => do
    framingTests check
    requestTests check
    lifetimeTests check
    externalTests check dir
    supervisedTests check dir

end LeanTests.EngineClient
