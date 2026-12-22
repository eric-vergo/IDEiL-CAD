/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Core.LineDiff
import Ideil.Engine.Types
import Ideil.Project.ConfigDir
import Ideil.Project.Workspace
import Ideil.UI.EngineReport

/-!
# What an engine says of the documents it holds

The record of each verdict on the side of the engine. A `Guard` goes with each engine that the
bridge uses. For each document that the engine has open, it holds the one statement that the bridge
last made of it (`Said`). The statement tells for which tab, which generation of its text and which
lines, in which run of the engine, and of which finished version.

Nothing else in the editor keeps a verdict. The marks of the tabs are derived from these records
each time the bridge publishes them (`EngineBridge.publish`). When a record is gone, its mark is
gone.

**The record cannot outlive what it is about.** The bridge never holds an engine without its guard.
`Guard.wrap` returns the engine with each operation that changes what it holds sent through the
guard first:

* `openDoc`, `update`, `refresh`, `restart`, `closeDoc` and `shutdown` drop the statements of the
  documents that they touch. They do this before the engine sees the call, and they move the serial
  number of the guard;
* `Guard.say` records a statement only for the document that the engine is pointed at. The serial
  must also be the serial that the bridge read before it examined the status of the engine.

Thus a statement on record is always of the text that the engine holds now, whoever gave it. It is
also of an engine that was not shut down. When the record is published, IDEiL reads from the engine
itself that the engine still runs, and that it runs the same process (`EngineBridge.liveVerdict`).

The fields of `Guard` are private to this module, and its functions are the only writers.

## Main definitions

* `Said`: one statement.
* `Guard`, `Guard.wrap`: the record, and the engine wrapped with it.
* `Guard.say`, `Guard.qualify`: the two ways that the bridge writes a statement. These are its
  status step, and an answer that the inputs or project settings changed.
* `Guard.saidOf`, `Guard.claims`, `Guard.serialOf`, `Guard.tokenOf`: the readers.
* `docIdentity`: the identity of a document, computed from the disk when it is asked for.
-/

namespace Ideil.UI

namespace EngineBridge

/-- The identity of the document at `path`, read from the disk now. It is its absolute path with
each symbolic link resolved (`ConfigDir.canonicalPath`). For a file that does not exist, it is the
real path of its nearest existing folder followed by the rest. Thus these are one document:

* `/tmp/p` and `/private/tmp/p`;
* a path through a linked folder and the real path;
* the two letter cases of a name on a volume that ignores case.

It is never kept after the moment that it is used for, except by `Shared.keys`. `Shared.keys` is
refreshed on each round in which the tabs are held against the engines. -/
def docIdentity (path : System.FilePath) : IO String := do
  Project.ConfigDir.canonicalPath (← Project.absolutize path)

/-- One statement of an engine about one document it holds. -/
structure Said where
  /-- The tab whose text the engine was handed (`EditorDoc.uid`). -/
  uid : Nat
  /-- The engine and re-check items, each with the generation of that tab's text. -/
  verdict : DocVerdict
  /-- The run number of the engine itself when this was said (`Engine.EngineStatus.run`). A
  statement of a process that the engine replaced after that is none. -/
  run : Nat
  /-- The version that the engine stated as finished when this was said
  (`Engine.EngineStatus.finished`). It is `none` for a statement that claims no finished check. -/
  version : Option Nat
  /-- The lines of the text that the engine was given (the array of the tab itself at the hand-over,
  `Local.sentLines`). The statement is of exactly this text. It is of a tab only when its lines are
  these (`Ideil.Core.sameLines`: the same object, or equal). -/
  lines : Array String
deriving Inhabited

/-- True if two statements say the same of the same text. The lines are compared as objects first
(`Ideil.Core.sameLines`), so the statement made again on each poll costs one pointer comparison. -/
def Said.same (a b : Said) : Bool :=
  a.uid == b.uid && a.verdict == b.verdict && a.run == b.run && a.version == b.version &&
    Ideil.Core.sameLines a.lines b.lines

/-- The record that travels with one engine (`Guard.wrap`). -/
structure Guard where
  private mk ::
  /-- Moved by every operation that changes what the engine holds. -/
  private serial : Nat
  /-- The identity (`docIdentity`) of the document the engine is pointed at. -/
  private current : Option String
  /-- The statements, by document identity. -/
  private said : Array (String × Said)
  /-- The engine was shut down. -/
  private gone : Bool
  /-- The engine holds one document at a time (an `openDoc` replaces it): a hand-over of any
  document drops every statement. -/
  private single : Bool
  /-- What the engine was created for, as one number (the settings of the project, `settingsToken`).
  It is compared with the present value on each round of questions about the inputs. -/
  private token : UInt64
  /-- Why the scan of those settings was not complete, when it was not (`settingsReading`). A
  change in what it did not read can go unseen, so no check of the engine is current. -/
  private settingsGap? : Option String
  /-- The version counter of all the records of the bridge (`Shared.rev`). It moves with each change
  of this record, so that what was built from the records is known to be out of date. -/
  private rev : IO.Ref Nat

namespace Guard

private def touch (g : IO.Ref Guard) (f : Guard → Guard) : IO Unit := do
  let rev ← g.modifyGet fun x => let y := f x; (y.rev, { y with serial := y.serial + 1 })
  rev.modify (· + 1)

/-- Engine `e` with its record. Each `openDoc`, `update`, `refresh`, `restart`, `closeDoc` and
`shutdown` of the returned engine first drops the statements of the documents that it touches. It
also moves the serial number. Then it calls `e`. For an engine that holds one document at a time
(`single`), it drops all statements. The arguments are these:

* `token`: what the engine was created for (`tokenOf`);
* `settingsGap?`: why the scan of the settings behind `token` was not complete (`settingsGapOf`);
* `rev`: the version counter of the bridge;
* `holding`: the document that `e` already has open, for an engine taken over with it.

The bridge uses the returned engine and never `e`. -/
def wrap (single : Bool) (rev : IO.Ref Nat) (token : UInt64) (e : Engine.Engine)
    (holding : Option System.FilePath := none) (settingsGap? : Option String := none) :
    IO (Engine.Engine × IO.Ref Guard) := do
  let current ← holding.mapM docIdentity
  let g ← IO.mkRef ({ serial := 0, current, said := #[], gone := false, single, token,
                      settingsGap?, rev } : Guard)
  let drop (x : Guard) (k? : Option String) : Array (String × Said) :=
    if x.single then #[] else x.said.filter (some ·.1 != k?)
  let eng : Engine.Engine := { e with
    openDoc := fun p t => do
      let k ← docIdentity p
      touch g fun x => { x with current := some k, said := drop x (some k) }
      e.openDoc p t
    update := fun v t => do
      touch g fun x => { x with said := drop x x.current }
      e.update v t
    refresh := fun v t => do
      touch g fun x => { x with said := drop x x.current }
      e.refresh v t
    restart := do
      touch g fun x => { x with said := #[] }
      e.restart
    closeDoc := fun p => do
      let k ← docIdentity p
      touch g fun x =>
        { x with said := x.said.filter (·.1 != k),
                 current := if x.current == some k then none else x.current }
      e.closeDoc p
    shutdown := do
      touch g fun x => { x with said := #[], gone := true, current := none }
      e.shutdown }
  return (eng, g)

/-- The serial number now: read before the engine's status, and handed to `say`. -/
def serialOf (g : IO.Ref Guard) : IO Nat := return (← g.get).serial

/-- What the engine was created for (`wrap`). -/
def tokenOf (g : IO.Ref Guard) : IO UInt64 := return (← g.get).token

/-- Why the scan of the settings that the engine was created for was not complete, when it was
not. While it was not, no finished check of the engine is current (`EngineRun.uncovered`). -/
def settingsGapOf (g : IO.Ref Guard) : IO (Option String) := return (← g.get).settingsGap?

/-- Records `sd` as what the engine says of document `key` (its identity now, `docIdentity`). It is
refused, and nothing changes, in these cases:

* the engine was shut down;
* the engine is pointed at a different document (after the engine opened it, a link on the path of
  the tab got a new target);
* the engine was given something after `serial` was read.

Returns if the statement is on record after the call. -/
def say (g : IO.Ref Guard) (key : String) (serial : Nat) (sd : Said) : IO Bool := do
  let (ok, changed, rev) ← g.modifyGet fun x =>
    if x.gone || x.serial != serial || x.current != some key then ((false, false, x.rev), x)
    else if x.said.any (fun (k, o) => k == key && o.same sd) then ((true, false, x.rev), x)
    else ((true, true, x.rev), { x with said := (x.said.filter (·.1 != key)).push (key, sd) })
  if changed then rev.modify (· + 1)
  return ok

/-- Each statement of the engine that claims something of a check now says `unconfirmed why` in its
engine item. This applies only to document `key?` when it is given. The statement keeps the
generation that it named. This is an answer that the inputs or the settings of the project behind it
changed. -/
def qualify (g : IO.Ref Guard) (why : String) (key? : Option String := none) : IO Unit := do
  let rev ← g.modifyGet fun x =>
    (x.rev, { x with said := x.said.map fun (k, sd) =>
      if (key?.any (· != k)) then (k, sd) else
      match sd.verdict.engine with
      | some (.ready, n) | some (.busy, n) | some (.noProject _, n) | some (.uncovered _, n)
      | some (.awaitingLake, n) =>
        (k, { sd with verdict := { sd.verdict with engine := some (.unconfirmed why, n) } })
      | _ => (k, sd) })
  rev.modify (· + 1)

/-- What the engine says of document `key`, if anything. -/
def saidOf (g : IO.Ref Guard) (key : String) : IO (Option Said) :=
  return ((← g.get).said.find? (·.1 == key)).map (·.2)

/-- True if a statement of the engine claims a finished check (`ready`, finished without the
settings of the project, before the answer of Lake, or with inputs that are not all watched). This
is what a question about its inputs can confirm or take back. -/
def claims (g : IO.Ref Guard) : IO Bool :=
  return (← g.get).said.any fun (_, sd) =>
    match sd.verdict.engine with
    | some (.ready, _) | some (.noProject _, _) | some (.uncovered _, _)
    | some (.awaitingLake, _) => true
    | _ => false

/-- True if the engine is pointed at document `key`. -/
def pointsAt (g : IO.Ref Guard) (key : String) : IO Bool :=
  return (← g.get).current == some key

end Guard

end EngineBridge

end Ideil.UI
