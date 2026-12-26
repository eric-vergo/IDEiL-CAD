/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import CadView.Cad.Command

/-!
# Limits and isolation of the CAD measurement cache

Use ordinary leases only. A miss after eviction must start a fresh candidate. A repeated key while
the first job runs must share its computation.

In the second part the commands belong to a made-up host, and a computation ends when the test says
so. So each order of an edit, a command that asks and the end of the computation can be tried:

* `lasting`: a value is kept under its own key and in its own import, whatever became of its
  command. A computation that failed leaves nothing.
* `orders`: a computation belongs to the first command that asked for it, as long as a document has
  this command, and then to the next one that asks and that a document has.
* `left`: a host hears of a command that stopped waiting when the computation has ended, and the memo
  has the value or the reason by then.
* `counted`: a computation holds the guard of the command to which it belongs until it ends, and no
  other one. The engine counts by this.
-/

namespace MeasureCache

open Lean CadView.Cad CadView.Cad.Measure LeanKernel

private def key (width : Nat) : MemoKey :=
  { term := mkRawNatLit width, depth := 8, deps := #[] }

/-- `candidateTask` for a computation that gives its candidate alone. -/
private def wholeTask (s : Session) (k : MemoKey) (start : CoreM (Task (Except String Candidate)))
    (wait : Nat := 0) : CoreM (Task (Except String Candidate)) :=
  return (← Measure.candidateTask s k (return ⟨.pure none, ← start⟩) wait).whole

private def sample : Candidate :=
  capture 8 false (.ok (Solid.block (vec 0 0 0) (vec 2 3 4)))

private def probe (s : Session) (k : MemoKey) (hit : Bool) : CoreM Unit := do
  let started ← IO.mkRef false
  let t ← wholeTask s k do
    started.set true
    return .pure (.ok sample)
  let some (.ok c) ← awaitFor t 60000 | throwError "candidate error"
  unless (← started.get) != hit && c.recipe == sample.recipe do throwError "unexpected cache hit"

private def pending (s : Session) : CoreM Unit := do
  let done ← IO.Promise.new (α := Except String Candidate)
  let first ← wholeTask s (key 1000) (pure (done.resultD (.error "lost")))
  let next ← wholeTask s (key 1000) (pure (.pure (.error "duplicate start")))
  done.resolve (.ok sample)
  for t in [first, next] do
    let some (.ok _) ← awaitFor t 60000 | throwError "pending result lost"
  probe s (key 1000) true

private def limits (s : Session) : CoreM Unit := do
  for i in [:memoCap] do probe s (key i) false
  probe s (key 0) true
  probe s (key memoCap) false
  probe s (key 0) false
  -- These strings share storage. The accounting must charge all the copies in a key.
  let chunk := "".pushn 'x' (1024 * 1024)
  let large := Array.replicate 48 (Name.anonymous, chunk)
  let big := fun n => { key n with code := large }
  probe s (big 1) false
  probe s (big 2) false
  probe s (big 1) true
  probe s (big 3) false
  probe s (big 1) false
  let tooLarge := { key 4 with code := large ++ large ++ large }
  probe s tooLarge false
  probe s tooLarge false

/-! ## Commands of a made-up host -/

/-- A command of a made-up host. -/
private structure Command where
  /-- Its session. -/
  session : Session
  /-- False when no document has the command any more: after an edit above it, another import, the
  end of trust, or the end of the document. -/
  there : IO.Ref Bool
  /-- How often its guard was asked. -/
  asked : IO.Ref Nat

/-- A command of the document `number`, or of none when that is 0. -/
private def command (number : UInt64 := 1) (cancel? : Option IO.CancelToken := none) :
    CoreM Command := do
  let there ← IO.mkRef true
  let asked ← IO.mkRef 0
  let session ← withReader ({ · with cancelTk? := cancel? }) <| beginSession fun _ _ =>
    return ⟨number, {}, none, fun _ f => do
      asked.modify (· + 1)
      f (if ← there.get then .ordinary else .stale), none⟩
  return ⟨session, there, asked⟩

/-- The command of `c` can publish no more, by `go`, and its computation ends after that. -/
private def lasting (what : String) (k : Nat) (c : Command) (go : CoreM Unit) : CoreM Unit := do
  let done ← IO.Promise.new (α := Except String Candidate)
  let t ← wholeTask c.session (key k) (pure (done.resultD (.error "lost")))
  go
  unless (← c.session.status) == .stale do throwError "{what}: the command can still publish"
  let another ← importModules #[{ module := `CadView.Cad.Command }] {}
  let other := (← command).session
  -- (over the other import, the command starts a computation of its own)
  withEnv another do probe other (key k) false
  done.resolve (.ok sample)
  let some (.ok _) ← awaitFor t 60000 | throwError "{what}: no result"
  probe other (key (k + 1)) false
  probe other { key k with depth := 9 } false
  probe other (key k) true
  let failed ← wholeTask other (key (k + 2)) (pure (.pure (.error "failed")))
  let some (.error _) ← awaitFor failed 60000 | throwError "{what}: no error"
  probe other (key (k + 2)) false

/-- What happens while a computation runs. -/
private inductive Event where
  /-- The command at this place asks for it. -/
  | asks (i : Nat)
  /-- No document has the command at this place any more. -/
  | goes (i : Nat)

/-- What can happen to a computation: the documents of some commands, and events, each with the
place of the command to which the computation belongs after it. It has none (`none`) as long as only
a command without a document asked for it. -/
private def orders : Array (String × Array UInt64 × Array (Event × Option Nat)) := #[
  ("a lower command, which goes", #[1, 1],
    #[(.asks 0, some 0), (.asks 1, some 0), (.goes 1, some 0), (.asks 0, some 0)]),
  ("two edits above", #[1, 1, 1],
    #[(.asks 0, some 0), (.goes 0, some 0), (.asks 1, some 1), (.goes 1, some 1),
      (.asks 2, some 2)]),
  ("the higher of two goes", #[1, 1, 1],
    #[(.asks 0, some 0), (.asks 1, some 0), (.goes 0, some 0), (.goes 1, some 0),
      (.asks 2, some 2)]),
  ("a command of an earlier text asks late", #[1, 1, 1],
    #[(.asks 0, some 0), (.goes 0, some 0), (.goes 1, some 0), (.asks 1, some 0),
      (.asks 2, some 2), (.asks 1, some 2)]),
  ("the first command has no document", #[0, 1, 0],
    #[(.asks 0, none), (.asks 1, some 1), (.asks 2, some 1), (.goes 1, some 1),
      (.asks 2, some 1)])]

/-- Tries `orders` on computations of one kind. `fresh` makes a new one: a command asks for it by
the first action, which starts it when it does not run, and the second one ends it. -/
private def tryOrders (kind : String)
    (fresh : CoreM ((Session → CoreM Unit) × CoreM Unit)) : CoreM Unit := do
  for (what, documents, events) in orders do
    let (ask, finish) ← fresh
    let cs ← documents.mapM (command ·)
    let place (i : Nat) : CoreM Command := do
      let some c := cs[i]? | throwError "{what}: no command {i}"
      return c
    -- a command without a document takes nothing, and the computation asks for the command to which
    -- it belongs
    let belongs : CoreM (Array Nat) := do
      let before ← cs.mapM (·.asked.get)
      ask (← command 0).session
      let after ← cs.mapM (·.asked.get)
      return (Array.range cs.size).filter fun i => before[i]! != after[i]!
    for h : n in [0:events.size] do
      let (event, want?) := events[n]
      match event with
      | .asks i => ask (← place i).session
      | .goes i => (← place i).there.set false
      let now ← belongs
      unless now == want?.toArray do
        throwError "{kind}: {what}: after event {n} it belongs to {now}, not to {want?.toArray}"
    finish
    unless (← belongs).isEmpty do throwError "{kind}: {what}: it belongs to a command at its end"

/-- Two angles are not evaluated at the same time, and a command that asks for one angle does not
take over the evaluation of another one. The mark is kept when its command is gone. -/
private def angles : CoreM Unit := do
  let started ← IO.mkRef 0
  let ask (n : Nat) (s : Session) (work : Task (Except String (Rat × Exactness))) :
      CoreM (Option (Task (Except String (Rat × Exactness)))) :=
    angleTask? s (key n) do
      started.modify (· + 1)
      return work
  let done ← IO.Promise.new (α := Except String (Rat × Exactness))
  let (a, b) := (← command, ← command)
  let some t ← ask 5000 a.session (done.resultD (.error "lost")) | throwError "no turn"
  a.there.set false
  unless (← ask 5001 b.session (.pure (.ok (1, .exact)))).isNone do
    throwError "two angles at a time"
  let before ← b.asked.get
  discard <| ask 5000 (← command 0).session (.pure (.error "started again"))
  unless (← b.asked.get) == before do throwError "an angle belongs to a command that wants another"
  done.resolve (.ok (1, .exact))
  discard <| awaitFor t 60000
  for (n, starts) in [(5000, 1), (5001, 2)] do
    let some t ← ask n b.session (.pure (.ok (1, .exact))) | throwError "the turn is not free"
    let some (.ok _) ← awaitFor t 60000 | throwError "no mark"
    unless (← started.get) == starts do throwError "angle {n}: {← started.get} evaluations"

/-- A command asks for the computation `work` of `k`, and only its guard remains. The first result
is `Command.there`, and the second one ends when nothing holds the guard any more. -/
private def guarded (k : MemoKey) (work : Task (Except String Candidate)) :
    CoreM (IO.Ref Bool × Task (Option Unit)) := do
  let there ← IO.mkRef true
  let held ← IO.Promise.new (α := Unit)
  let session ← beginSession fun _ _ =>
    return ⟨1, {}, none, fun _ f => do
      unless ← held.isResolved do f (if ← there.get then .ordinary else .stale), none⟩
  discard <| wholeTask session k (pure work)
  return (there, held.result?)

/-- The guards that a computation holds. The memo has no place for the key `large`. -/
private def counted (k large : MemoKey) : CoreM Unit := do
  let free (what : String) (guard : Task (Option Unit)) (want : Bool) : CoreM Unit := do
    -- (a guard that is let go is gone in a moment)
    for _ in [:if want then 6000 else 5] do
      if ← IO.hasFinished guard then break
      IO.sleep 10
    unless (← IO.hasFinished guard) == want do throwError "{what}: its guard is let go: {!want}"
  for (name, k, shared) in [("a solid", k, true), ("a solid with a large key", large, false)] do
    let done ← IO.Promise.new (α := Except String Candidate)
    let (there, first) ← guarded k (done.resultD (.error "lost"))
    free s!"{name}, while it is computed" first false
    there.set false
    if shared then
      let (_, second) ← guarded k (.pure (.error "started again"))
      free s!"{name}, the command before" first true
      free s!"{name}, the next command" second false
      done.resolve (.ok sample)
      free s!"{name}, the next command, at the end" second true
    else
      done.resolve (.ok sample)
      free s!"{name}, at the end" first true

/-- A command stops waiting. Its host hears of it, once the value or the reason is there. -/
private def left (k large : MemoKey) : CoreM Unit := do
  let ask (s : Session) (k : MemoKey) (work : Task (Except String Candidate)) (wait : Nat) :=
    wholeTask s k (pure work) wait
  let start (k : MemoKey) : CoreM (IO.Promise (Except String Candidate) × Bool × Task Unit) := do
    let heard ← IO.mkRef (none : Option (Task Unit))
    let s ← beginSession fun _ _ =>
      return ⟨1, {}, none, fun _ f => f .ordinary, some fun t => heard.set (some t)⟩
    let done ← IO.Promise.new
    let told ← leave s k (← ask s k (done.resultD (.error "lost")) 10)
    return (done, told, (← heard.get).getD (.pure ()))
  let s := (← command).session
  -- a value
  let (done, told, ended) ← start k
  if !told || (← IO.hasFinished ended) then throwError "left: the host heard of the end too early"
  done.resolve (.ok sample)
  IO.wait ended
  probe s k true
  -- an error: it is there for the command that waits as long as before, and not for a longer wait
  let k := { k with depth := 7 }
  let (done, _, ended) ← start k
  IO.sleep 50
  done.resolve (.error "failed")
  IO.wait ended
  let some (.error "failed") ← awaitFor (← ask s k (.pure (.error "again")) 10) 60000
    | throwError "left: no reason"
  let some (.error "again") ← awaitFor (← ask s k (.pure (.error "again")) 600000) 60000
    | throwError "left: a longer wait does not start it again"
  -- no place in the memo, no computation, and a host that does not hear
  if (← start large).2.1 then throwError "left: the memo has no such computation"
  let t ← ask s k (.pure (.error "again")) 600000
  if ← leave s k t then throwError "left: this host hears nothing"

private def lifetimes : CoreM Unit := do
  let tk ← IO.CancelToken.new
  lasting "cancelled" 2000 (← command (cancel? := some tk)) tk.set
  let c ← command
  lasting "gone" 2010 c (c.there.set false)
  let next ← IO.mkRef 3000
  let new : BaseIO MemoKey := key <$> next.modifyGet fun n => (n, n + 1)
  tryOrders "solid" do
    let k ← new
    let done ← IO.Promise.new (α := Except String Candidate)
    let ask (s : Session) : CoreM Unit :=
      discard <| wholeTask s k (pure (done.resultD (.error "lost")))
    return (ask, do
      let t ← wholeTask (← command 0).session k (pure (.pure (.error "started again")))
      done.resolve (.ok sample)
      let some (.ok _) ← awaitFor t 60000 | throwError "no solid")
  tryOrders "angle" do
    let k ← new
    let done ← IO.Promise.new (α := Except String (Rat × Exactness))
    let t? ← IO.mkRef none
    let ask (s : Session) : CoreM Unit := do
      if let some t ← angleTask? s k (pure (done.resultD (.error "lost"))) then t?.set (some t)
    return (ask, do
      done.resolve (.ok (1, .exact))
      let some t ← t?.get | throwError "no turn"
      let some (.ok _) ← awaitFor t 60000 | throwError "no mark")
  angles
  let chunk := "".pushn 'x' (1024 * 1024)
  let huge := { ← new with code := Array.replicate 160 (Name.anonymous, chunk) }
  left (← new) huge
  counted (← new) { ← new with code := Array.replicate 160 (Name.anonymous, chunk) }

run_cmd Elab.Command.liftCoreM do
  let s ← beginSession fun _ _ => pure ordinary
  pending s
  limits s
  lifetimes
  logInfo "CAD cache controls passed"

end MeasureCache
