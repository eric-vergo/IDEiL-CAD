/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import CadView.Cad.MeasurePolicy

/-!
# The host of a CAD measurement

A trusted startup callback supplies a lease for this command. The host keeps both paths
private and stable until every child has exited. No project option selects a program.
The supervising task reserves one slot until it has reaped the child and joined all pipe tasks.
-/

namespace CadView.Cad.Measure

open Lean System

/-- Authorization for this generation. A change can only remove permission. -/
inductive Access where
  /-- The host authorizes measurement and publication. -/
  | live
  /-- No verified startup, or loss of its guarantee. Only ordinary diagnostics are allowed. -/
  | ordinary
  /-- An edit, cancellation or loss of permission. Publish nothing. -/
  | stale
  deriving BEq

/-- The verified measuring program and a private parent directory for scratch space. -/
structure Tool where
  /-- Absolute path to the immutable executable. -/
  executable : FilePath
  /-- Absolute directory for this host process, outside all workspaces. -/
  scratch : FilePath

/-- One lease from the host, bound to the current import and document generation. -/
structure Lease where
  /-- The number of the document that has the command, for this process, and 0 when no document has
  it. -/
  generation : UInt64
  /-- Identity of the verified installation, including its measuring program. -/
  build : ByteArray
  /-- Absent if the verified measuring program is unavailable. -/
  tool : Option (IO (Tool × IO Unit))
  /-- Run the action exactly once under the host's guard against revocation and edits.
  The access level must never increase during this lease. The first argument is true only
  for publication to the command message log. -/
  guardAccess : Bool → (Access → BaseIO Unit) → BaseIO Unit
  /-- Tells the host that the command ended before the computation that it asked for, whose end the
  task gives. The host then elaborates the command again by itself, if a document still has it. It
  is `none` for a host that does not do this. The function decides nothing about a number: the
  command that is elaborated again gets a lease of its own. -/
  late? : Option (Task Unit → BaseIO Unit) := none

/-- Does the short action `act` under the host's guard if a document has the command: it still has
the import of the command and the same text up to its end, and its engine is open and permitted.
Once this has ended it does not hold again. The token of the command is not asked
(`Session.commit`), because Lean also sets it for the last command that it keeps. -/
def Lease.whileHeld (l : Lease) (act : BaseIO Unit) : BaseIO Unit := do
  unless l.generation == 0 do
    l.guardAccess false fun level => unless level == .stale do act

/-- True as long as a document has the command (`Lease.whileHeld`). -/
def Lease.held (l : Lease) : BaseIO Bool := do
  let held ← IO.mkRef false
  l.whileHeld (held.set true)
  held.get

/-- Match the current elaboration to its host permission, before any computation starts. -/
abbrev Host := Environment → Core.Context → BaseIO Lease

/-- An ordinary import has no permission to start a program or issue an exact label. -/
def ordinary : Lease := ⟨0, {}, none, fun _ f => f .ordinary, none⟩

/-- The host lease and the cancellation token of the command. -/
structure Session where
  /-- Lease of the current command. -/
  lease : Lease
  /-- Lean's own cancellation token. -/
  cancel : Option IO.CancelToken
  /-- Lowest permission seen, including during pipe operations. -/
  private access : IO.Ref Access

/-- Obtain the lease once. Losing it cannot be repaired by a later host response. -/
def beginSession (host : Host) : CoreM Session := do
  let ctx ← read
  let lease ← host (← getEnv) ctx
  return ⟨lease, ctx.cancelTk?, ← IO.mkRef .live⟩

/-- Commit a short action at the current access level. Do no blocking work in the action. -/
def Session.commit (s : Session) (f : Access → BaseIO Unit) (publishing := false) :
    BaseIO Unit :=
  s.lease.guardAccess publishing fun level => do
    let canceled ← match s.cancel with
      | some tk => tk.isSet
      | none => pure false
    let status ← s.access.modifyGet fun old =>
      let next := if canceled || level == .stale || old == .stale then Access.stale
        else if level == .ordinary || old == .ordinary then .ordinary else .live
      (next, next)
    f status

/-- Poll the same guard used at publication. Fail closed if it declines the action. -/
def Session.status (s : Session) : BaseIO Access := do
  let result ← IO.mkRef Access.stale
  s.commit result.set
  result.get

private def drain (h : IO.FS.Handle) (cap : Nat) : IO ByteArray := do
  let mut b := ByteArray.empty
  for _ in [:cap + 1] do
    let bs ← h.read (min 4096 (cap + 1 - b.size)).toUSize
    if bs.isEmpty then return b
    if b.size + bs.size > cap then throw (IO.userError "output cap")
    b := b ++ bs
  throw (IO.userError "read limit")

private def failed {α : Type} (t : Task (Except IO.Error α)) : BaseIO Bool := do
  unless ← IO.hasFinished t do return false
  return !t.get.isOk

/-- The most memory that the measuring program may use, in kilobytes. -/
def maxMemory : Nat := 4 * 1024 * 1024

-- The memory that the process `pid` uses now, in kilobytes, as the system's `ps` gives it.
private def memoryOf (pid : UInt32) : BaseIO Nat := do
  let out ← (IO.Process.output {
    cmd := "/bin/ps", args := #["-o", "rss=", "-p", toString pid], inheritEnv := false }).toBaseIO
  return (out.toOption.bind (·.stdout.trimAscii.toString.toNat?)).getD 0

private def exchange (tool : Tool) (dir : FilePath) (deadline : Nat)
    (bytes : ByteArray) (wanted : BaseIO Bool) : IO (Except Failure ByteArray) := do
  let args := #["-i", s!"HOME={dir}", s!"CFFIXED_USER_HOME={dir}", s!"TMPDIR={dir}",
    "LEAN_NUM_THREADS=4", tool.executable.toString]
  unless ← wanted do return .error .origin
  if (← IO.monoMsNow) ≥ deadline then return .error .timeout
  let (input, child) ← (← IO.Process.spawn {
    cmd := "/usr/bin/env", args, inheritEnv := false, cwd := some dir
    stdin := .piped, stdout := .piped, stderr := .piped }).takeStdin
  let out ← IO.asTask (prio := .dedicated) (drain child.stdout maxReply)
  let err ← IO.asTask (prio := .dedicated) (drain child.stderr 16384)
  let keep ← IO.mkRef (some input)
  let writer ← IO.asTask (prio := .dedicated) (do
    input.write bytes
    input.flush : IO Unit)
  let reaped ← IO.mkRef false
  let mut look := (← IO.monoMsNow) + 1000
  try
    repeat
      unless ← wanted do return .error .origin
      if (← IO.monoMsNow) ≥ look then
        if (← memoryOf child.pid) > maxMemory then return .error .memory
        look := (← IO.monoMsNow) + 1000
      if (← IO.monoMsNow) ≥ deadline then return .error .timeout
      if (← failed out) || (← failed err) || (← failed writer) then return .error .reply
      if let some code ← child.tryWait then
        reaped.set true
        if code == 42 then return .error .timeout
        if code == 127 || code == 126 then return .error .unavailable
        unless code == 0 do return .error .reply
        break
      IO.sleep 2
    let .ok () := writer.get | return .error .reply
    let .ok stderr := err.get | return .error .reply
    let .ok stdout := out.get | return .error .reply
    unless stderr.isEmpty do return .error .reply
    return .ok stdout
  finally
    keep.set none
    try
      unless ← reaped.get do
        try child.kill catch _ => pure ()
        discard child.wait
    finally
      discard <| IO.wait writer
      discard <| IO.wait out
      discard <| IO.wait err

-- Run the program on one frame, for as long as `wanted` holds, and read its reply.
private def run {α : Type} (s : Session) (a : Attempt) (frame : Option ByteArray)
    (read : ByteArray → Option α) (wanted : BaseIO Bool) : IO (Except Failure α) := do
  let some stage := s.lease.tool | return .error .unavailable
  let (tool, cleanup) ← stage
  try
    unless tool.executable.isAbsolute && tool.scratch.isAbsolute do return .error .unavailable
    let some bytes := frame | return .error .data
    let dir := tool.scratch / s!"measure-{a.id}"
    IO.FS.createDir dir
    try
      match ← exchange tool dir a.deadline.toNat bytes wanted with
      | .error why => return .error why
      | .ok response =>
        let some done := read response | return .error .reply
        return .ok done
    finally
      IO.FS.removeDir dir
  finally cleanup

/-- One lock for reservations and short cache updates. Never wait for a task under it. -/
private initialize stateLock : Std.BaseMutex ← Std.BaseMutex.new

/-- Protect a short update of reservation or cache state. -/
def locked {α : Type} (act : BaseIO α) : BaseIO α := do
  stateLock.lock
  try act finally stateLock.unlock

private initialize slot : IO.Ref (Nat × Bool) ← IO.mkRef (0, false)

-- How many computations of bounds run, and how many can.
private initialize boundsBusy : IO.Ref Nat ← IO.mkRef 0
private def boundsSlots : Nat := 2

private def reserve : BaseIO (Option UInt64) := locked do
  let (n, busy) ← slot.get
  if busy || n ≥ UInt64.size then return none
  slot.set (n + 1, true)
  return some n.toUInt64

private def ownChild (s : Session) (bound : BoundRequest) (a : Attempt) :
    BaseIO (Except Failure Completed) := do
  try
    let live := return (← s.status) == .live
    match ← (run s a (requestFrame? a bound.bytes) (accept? bound a) live).toBaseIO with
    | .ok r => return r
    | .error _ => return .error .unavailable
  finally
    locked <| slot.modify fun (n, _) => (n, false)

/-- Start one clean calculation. Wait through teardown even if the generation expires.
An expired request, even one that eventually succeeds, cannot supply a result. -/
def calculate (s : Session) (bound : BoundRequest) (deadline : Nat) :
    ExceptT Failure CoreM Completed := do
  if deadline ≥ UInt64.size then throwThe Failure .timeout
  repeat
    Core.checkInterrupted
    unless (← s.status) == .live do throwThe Failure .origin
    if (← IO.monoMsNow) ≥ deadline then throwThe Failure .timeout
    if let some id ← reserve then
      let a := Attempt.mk id s.lease.generation deadline.toUInt64
      let task ← BaseIO.asTask (prio := .dedicated) (ownChild s bound a)
      let result ← IO.wait task
      Core.checkInterrupted
      unless (← s.status) == .live do throwThe Failure .origin
      if (← IO.monoMsNow) ≥ deadline then throwThe Failure .timeout
      return ← ExceptT.mk (pure result)
    IO.sleep 2
  throwThe Failure .timeout

/-! ### Bounds on the volume -/

/-- Why there are no bounds, in the words of a message. -/
def Failure.noBounds : Failure → String
  | .timeout => "none were found within the time limit of #cad (cad.timeout)"
  | .memory => "they need more memory than #cad gives them"
  | why => why.words

/-- True if some command still wants what is computed for the command of `s`: a document has it, or
it belongs to no document and is not cancelled. -/
def Session.wanted (s : Session) : BaseIO Bool := do
  if s.lease.generation == 0 then
    match s.cancel with
    | some tk => return !(← tk.isSet)
    | none => return true
  s.lease.held

/-- True until `wanted` has been false for `grace` milliseconds: after an edit above a command, or
when the host elaborates a command again, the same command of the next run can take the computation
over. -/
def patient (wanted : BaseIO Bool) (grace : BaseIO Nat := pure 2000) :
    BaseIO (BaseIO Bool) := do
  let since ← IO.mkRef (none : Option Nat)
  return do
    if ← wanted then
      since.set none
      return true
    let now ← IO.monoMsNow
    let first := (← since.get).getD now
    since.set (some first)
    return now - first < (← grace)

/-- A question to the verified measuring program whose answer is bounds on a volume. -/
structure Question where
  /-- The frame of an attempt. -/
  frame : Attempt → Option ByteArray
  /-- The answer in the reply to an attempt. -/
  read : Attempt → ByteArray → Option BoundsAnswer

/-- The question for the bounds of the recipe that Lean's kernel accepted. -/
def BoundRequest.question (b : BoundRequest) : Question :=
  ⟨(boundsFrame? · b.bytes), (boundsReplyOf? · b.request)⟩

/-- The question for the bounds of the loft that Lean's kernel accepted. -/
def BoundLoft.question (b : BoundLoft) : Question :=
  ⟨(loftFrame? · b.bytes), (loftReplyOf? · b.request)⟩

/-- Bounds on a volume, by the verified measuring program for `s`, or in this process by `own` when
there is no question for that program; `own` ends when what it is given says so. The work begins
when one of the places for it is free, takes at most `limit` milliseconds and ends when nobody wants
it. -/
def calculateBounds (s : Session) (ask? : Option Question)
    (own : BaseIO Bool → BaseIO BoundsAnswer) (limit : Nat) (wanted : BaseIO Bool) :
    BaseIO BoundsAnswer := do
  let wanted ← patient wanted
  repeat
    unless ← wanted do return .error "the command is gone"
    let free ← locked <| boundsBusy.modifyGet fun n =>
      if n < boundsSlots then (true, n + 1) else (false, n)
    if free then break
    IO.sleep 20
  try
    let deadline := (← IO.monoMsNow) + limit
    match ask? with
    | none => own do return (← IO.monoMsNow) ≥ deadline || !(← wanted)
    | some ask =>
      let id ← locked <| slot.modifyGet fun (n, busy) => (n, n + 1, busy)
      let a := Attempt.mk id.toUInt64 s.lease.generation deadline.toUInt64
      match ← (run s a (ask.frame a) (ask.read a) wanted).toBaseIO with
      | .ok (.ok answer) => return answer
      | .ok (.error why) => return .error why.noBounds
      | .error _ => return .error Failure.unavailable.noBounds
  finally locked <| boundsBusy.modify (· - 1)

end CadView.Cad.Measure
