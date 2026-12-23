/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.EngineBridge.Types
import Ideil.UI.State.Access
import Ideil.Engine.Pool
import Ideil.Project.CadWorker

/-!
# Engine operations

The serialized engine mutations, and the hooks that schedule them:

* `runOp`: at most one op in flight, on a dedicated task;
* `openOp`, `switchOp`, `new`;
* the document hooks `onOpen`, `onDocSwitched`, `onDocChanged`, `onDocReloaded`, `onSaved`,
  `onRestart` and `onQuit`.
  They record what `poll` must do, or start an op. Only `onQuit` waits, at most 3 s, for the op in
  flight.

The supervised engine runs one worker for each open document, kept in the document pool
(`Shared.pool`, `Ideil.Engine.Pool`):

* `openOp` adds a new engine to the pool;
* `switchOp` makes the engine of the document itself the active engine again, and does not elaborate
  the file again;
* `onDocSwitched` keeps the view state of the document that the user left next to its engine
  (`DocMember.snap`), so that the return restores it;
* `closeMember` stops the engine of a document that no tab holds now.

A member is keyed by the identity of its document (`docIdentity`: the real path, read from the
disk). The identity of the path of each open tab is read again at these times:

* on each round in which the tabs are held against the engines;
* at each hand-over of a text;
* at a save, a restart and a tab switch (`rekey`).

Between these times, `docKey` answers from what was last read. The member of the active engine is
known by the key stored when it became active (`Shared.activeKey`). Each text given to an engine is
recorded next to it (`noteActive`), so a return sends exactly what the engine does not have. When
workspace trust is taken back, all parts of the refused folders stop immediately (`stopRefused`).

**No engine without its record.** Each engine that the bridge uses is the engine that `Guard.wrap`
returned. `openOp` is the one place where an engine is created. Its record is next to it
(`DocMember.guard`, `Shared.guard`). Whatever is given to it, and its shutdown, first drops what it
said (`Guard.lean`). `release` and `releaseAll` shut down an engine. `releaseDoc` makes an engine
let a document go, and `detach` makes it leave the front.

## Implementation notes

Each op on the active document or its engine ends with an increment of `Shared.opEpoch` (also when
it threw). Thus a background answer computed before an edit, a restart or a switch can be seen to be
stale. The epoch counts only the ops of the active document. The op that gives the kept engine of a
hidden tab its text (`sendHidden`) does not change it. Thus the replay and re-check verdicts of the
active document stay in its declaration statuses, as they stay on its tab.

The hooks run on the UI thread and never block:

* `onDocChanged` only records the buffer, which `poll` sends after the debounce;
* `onDocSwitched` only resets the state of each document, and `poll` starts the switch op when no op
  is in flight.
-/

namespace Ideil.UI

open Ideil.Core

namespace EngineBridge

/-- The text the engine gets for buffer `b`: its lines with `\n` between them, and a final newline
when the file has one. This is the file text of the buffer with LF line ends (`Document.encode`),
the bytes that a save of an LF document writes. -/
def textOf (b : Buffer) (finalNewline : Bool) : String :=
  Document.encode b finalNewline false

/-- `textOf` of the active document. -/
def stateText (s : State) : String := textOf s.buf s.doc.finalNewline

/-- The `textOf` of the active document, made by the task that runs it (`IO.lazyPure`) and not by
the frame that starts the task. The text of the document is a pass over all its lines (about 10 ms
for 500,000 lines). Only the buffer and its final-newline flag are kept for the task. -/
def stateTextLater (s : State) : IO String :=
  let (b, nl) := (s.buf, s.doc.finalNewline)
  IO.lazyPure fun _ => textOf b nl

/-- A text of a document for an engine, with the place at which it was read. An op takes no other
text: the engine asks workspace trust about the place before it elaborates the text
(`createEngine`). -/
structure DocText where
  /-- The text (`textOf`). -/
  text : String
  /-- Where it was read (`Document.readAt`). -/
  readAt? : Option System.FilePath

namespace DocText

/-- Opens the document `path` with the text on `e`. -/
def openIn (t : DocText) (e : Engine.Engine) (path : System.FilePath) : IO Unit := do
  e.textFrom t.readAt?
  e.openDoc path t.text

/-- Gives the text to `e` as version `v` of its current document: afresh when it came from the disk
(`Engine.refresh`), else as an edit (`Engine.update`). -/
def giveTo (t : DocText) (e : Engine.Engine) (v : Nat) (fresh : Bool) : IO Unit := do
  e.textFrom t.readAt?
  if fresh then e.refresh v t.text else e.update v t.text

end DocText

/-- The text of the active document for an engine. -/
def docText (s : State) : DocText := { text := stateText s, readAt? := s.doc.readAt }

/-- `docText`, with the text made by the task that runs it (`stateTextLater`). -/
def docTextLater (s : State) : IO DocText :=
  let (later, readAt?) := (stateTextLater s, s.doc.readAt)
  return { text := ← later, readAt? }

/-- Runs `act` in a dedicated background task as the single op in flight. It sets `opBusy`, records
the start and clears `opError`. The task records an exception in `opError`, except for an op that
nobody waits for any more (`endLookup`). At its end, the task increments `opEpoch` and clears
`opBusy`. The caller checks that no op is in flight.

`onActive := false` is for an op that touches neither the active document nor its engine. An example
is when the kept engine of a hidden tab gets the text of its tab. It is serialized as each op is,
and it does not change `opEpoch`. Thus what was answered of the active document stays current. -/
def runOp (br : Bridge) (act : Option Engine.Engine → IO Unit) (onActive : Bool := true) :
    IO Unit := do
  br.sh.opBusy.set true
  br.sh.opSinceMs.set (← IO.monoMsNow)
  br.sh.opError.set none
  br.sh.opEnded.set none
  let _ ← IO.asTask (prio := .dedicated) do
    try
      act (← br.sh.engine.get)
    catch e =>
      if (← br.sh.opEnded.get).isNone then br.sh.opError.set (some (toString e))
    finally
      if onActive then br.sh.opEpoch.modify (· + 1)
      br.sh.opBusy.set false

/-- Nobody waits for the op in flight any more. If it waits for the answer of Lake before the start
of an engine, that question ends (within `Project.trustRecheckMs`) and the op makes no engine. An op
that is past its question goes on. -/
def endLookup (br : Bridge) (why : String) : IO Unit := do
  if ← br.sh.opBusy.get then br.sh.opEnded.set (some why)

/-- How engines of `kind` enter the document pool:

* the supervised engine: one worker for each document;
* the external engine: one member for each project. The server of Lean keeps a worker for each open
  file itself. The member is pointed again at each document of the project, and these documents stay
  open on the server until their tabs close;
* the embedded engine (one for each process, because `Lean.initSearchPath` is global to the
  process): it stays outside the pool (`none`). -/
def poolSharing : EngineKind → Option Engine.Sharing
  | .supervised => some .perDocument
  | .external => some .perProject
  | .embedded => none

/-- The pool key of `abs` for an engine of `kind` in workspace `root?`. The value is `none` for a
kind outside the pool. -/
def poolKey (kind : EngineKind) (abs : System.FilePath) (root? : Option System.FilePath) :
    Option String :=
  (poolSharing kind).map fun sh => Engine.keyFor sh abs root?

/-- The identity of document `path`, read from the disk now (`docIdentity`), kept in `Shared.keys`
for `docKey`. It is called wherever the identity is used for a decision that outlives the moment:

* each hand-over of a text (`openOp`, `switchOp`);
* a save, a restart, a tab switch;
* for each open tab, on each round in which the tabs are held against the engines (`publish`). -/
def rekey (br : Bridge) (path : System.FilePath) : IO System.FilePath := do
  let abs ← Project.absolutize path
  let k : System.FilePath := ⟨← docIdentity abs⟩
  br.sh.keys.modify (·.insert abs.toString k)
  return k

/-- The path of the pool key for document `path`. It is its identity as last read from the disk
(`rekey`), or read now for a path not seen yet. The identity is `docIdentity`, with the symbolic
links resolved. Thus `/tmp/p` and `/private/tmp/p`, or a tab opened by name and a tab reached by Go
to Definition, share one engine. For the path of an open tab, it is never older than
`Config.holdMs`. -/
def docKey (br : Bridge) (path : System.FilePath) : IO System.FilePath := do
  let abs ← Project.absolutize path
  if let some k := (← br.sh.keys.get)[abs.toString]? then return k
  rekey br path

/-- The Lake workspace root of the package of `path`, as the pool keys it (with symbolic links
resolved, as `docKey` resolves documents). The value is `none` for a loose file. -/
def poolRoot (path : System.FilePath) : IO (Option System.FilePath) := do
  match ← Project.engineWorkspace? path with
  | some ws => return some (← realOr ws.root)
  | none => return none

/-- Records `text`, taken from the tab `uid` at its `EditorDoc.editGen` `gen`, as what the active
engine holds. The record is in its pool member (`Shared.activeKey`), and there is none for an engine
outside the pool. Each text given to the active engine is recorded in this way. This includes the
open, the debounced edit, the edit with a restart, and the text sent on a return. -/
def noteActive (br : Bridge) (text : String) (gen : Option Nat) (uid : Nat := 0) : IO Unit := do
  if let some k ← br.sh.activeKey.get then
    br.sh.pool.modify (·.modifyState k fun m =>
      { m with text, gen, uid := if uid == 0 then m.uid else uid })

/-- The active engine is not the engine of the active document now. Its refs and those of its record
are cleared. The engine itself stays in the pool with its record, or the caller releases it. The
version counter of the bridge moves, so that what the tabs show is built again from the records that
are left (`publish`). -/
def detach (br : Bridge) : IO Unit := do
  br.sh.engine.set none
  br.sh.guard.set none
  br.sh.engineTag.set none
  br.sh.engineDoc.set none
  br.sh.activeKey.set none
  br.sh.rev.modify (· + 1)

/-- **The one way that an engine is shut down.** It runs on a background task (`background`), or
immediately on the thread of the caller. On a background task, the orderly shutdown of a worker
waits for its answer, and a failure is dropped. On the thread of the caller, a failure goes to the
caller. `e` is the engine that `Guard.wrap` returned. Thus its record says nothing from the moment
that the shutdown is called (not from when it ended). The caller took the engine out of the pool and
out of the active refs, or does so in the same op. -/
def release (_br : Bridge) (e : Engine.Engine) (background : Bool := true) : IO Unit := do
  if background then
    let _ ← IO.asTask (prio := .dedicated) (try e.shutdown catch _ => pure ())
  else e.shutdown

/-- **The one way that a shared engine lets a document go** (`Engine.closeDoc`). The server of the
external engine ends the worker of that file, and its record drops what it said of the document. A
failure is dropped. -/
def releaseDoc (_br : Bridge) (e : Engine.Engine) (doc : String) : IO Unit := do
  try e.closeDoc doc catch _ => pure ()

/-- **The one way several engines are shut down side by side** (`Engine.shutdownAll`, at quit). -/
def releaseAll (_br : Bridge) (engines : Array Engine.Engine) : IO Unit := do
  Engine.shutdownAll engines

/-- Takes the member under `key` out of the pool, and shuts down its engine on a background task
(`release`). A question to Lake that is out for it ends (`Project.ProjectInfo.endCheck`). The active
refs are cleared when it is the active engine (`Shared.activeKey`). That key was stored when the
engine became active, and is never computed again from the path of its document.
Nothing occurs when the pool has no such member. -/
def closeMember (br : Bridge) (key : String) : IO Unit := do
  let some m ← br.sh.pool.modifyGet (fun p => let (p', m?) := p.erase key; (m?, p')) | return
  if (← br.sh.activeKey.get) == some key then detach br
  -- (out of the pool, so nothing reads its record from here on)
  br.sh.rev.modify (· + 1)
  m.state.info.endCheck
  release br m.engine

/-- Document `doc` (its key, `docKey`) now uses an engine of `kind`. The toolchain or route of its
project changed, or a guard moved it. Its member of a different kind for each document is closed. A
member of a different kind for each project lets the document go (`Engine.closeDoc`), and it is
closed when it held no other document. The old engine of the tab is not kept next to the new one. -/
def closeOtherKinds (br : Bridge) (kind : EngineKind) (doc : String) : IO Unit := do
  for m in (← br.sh.pool.get).members do
    if m.state.kind == kind then continue
    if m.key == doc || (m.state.docs.contains doc && m.state.docs.size ≤ 1) then
      closeMember br m.key
    else if m.state.docs.contains doc then
      releaseDoc br m.engine doc
      br.sh.pool.modify (·.modifyState m.key fun st =>
        { st with docs := st.docs.filter (· != doc) })

/-- Creates the engine (if necessary) and opens the document with the text `t`. A folder in
restricted mode gets no engine. The refusal is the error of the op, and never a fallback to a
different engine. A new engine of a pooled kind (`poolSharing`) joins the pool under the key of the
document. A member that it replaces is shut down. `gen` and `uid` are the `EditorDoc.editGen` of the
tab that `t` was taken at, and the tab (`EditorDoc.uid`). -/
def openOp (br : Bridge) (kind : EngineKind) (path : System.FilePath) (t : DocText)
    (gen : Option Nat := none) (uid : Nat := 0) : Option Engine.Engine → IO Unit := fun eng? => do
  let abs ← Project.absolutize path
  let eng ← match eng? with
    | some e => pure e
    | none =>
      unless ← engineAllowed path t.readAt? do throw (IO.userError (Trust.refusal .engine))
      -- what the engine is created for, read before its project is looked up: a change of the
      -- settings during the lookup is found by the first round of questions after it
      let (token, settingsGap?) ← settingsReading path
      let (kind, e, info) ← try
          let (e, info) ← createEngine br.cfg kind path (text? := some t.text)
            (readAt? := t.readAt?) (ended := br.sh.opEnded.get)
          pure (kind, e, info)
        catch err => do
          -- no worker (not built, not bundled): the embedded engine, said once by `poll`
          if kind != .supervised || (← br.sh.opEnded.get).isSome then throw err
          br.sh.supervisedFailed.set (some (some (supervisedFallbackMessage (toString err))))
          let (e, info) ← createEngine br.cfg .embedded path (text? := some t.text)
            (readAt? := t.readAt?) (ended := br.sh.opEnded.get)
          pure (EngineKind.embedded, e, info)
      -- the engine with its record: the only form of it the bridge keeps or uses
      let (e, guard) ← Guard.wrap (poolSharing kind != some .perProject) br.sh.rev token e
        (settingsGap? := settingsGap?)
      br.sh.project.set (some info)
      br.sh.engine.set (some e)
      br.sh.guard.set (some guard)
      -- the workspace of the file's package
      let root ← poolRoot path
      br.sh.engineTag.set (some (kind, root))
      let dk ← rekey br abs
      if let some key := poolKey kind dk root then
        -- the document's engine of another kind is not kept beside this one
        closeOtherKinds br kind dk.toString
        let m : Engine.Pool.Member DocMember :=
          { key, engine := e, state := { kind, root, info, text := t.text, gen,
                                         shown := abs.toString, docs := #[dk.toString], guard,
                                         uid } }
        let old? ← br.sh.pool.modifyGet fun p => let (p', o?) := p.insert m; (o?, p')
        if let some old := old? then
          try release br old.engine (background := false) catch _ => pure ()
        br.sh.activeKey.set (some key)
      pure e
  t.openIn eng abs
  br.sh.engineDoc.set (some abs)
  noteActive br t.text gen uid

/-- True if a tab switch goes back to the document that the engine (same kind, same Lake workspace)
already has open (Lean → Markdown → Lean). Such a switch sends the text again as an `update`, and
not as `openDoc`. `openDoc` is a new elaboration with its imports, and the supervised engine starts
a new worker for each `openDoc` after the first. -/
def switchKeepsDoc (tag : Option (EngineKind × Option System.FilePath))
    (engineDoc : Option System.FilePath) (kind : EngineKind) (root : Option System.FilePath)
    (abs : System.FilePath) : Bool :=
  tag == some (kind, root) && engineDoc == some abs

/-- Asks Lake about `abs`, the file of the active engine, with the header of `text`, behind the
engine (`Project.ProjectInfo.recheck`), which has the setup of an answer from before. The tick waits
for the answer (`ProjectInfo.check?`), also when the tab is left and shown again, so the member of
the pool gets it too. Lake runs only where the engine may: the same trust question as `openOp`.
`waits` and `made?` are as in `ProjectInfo.recheck`. -/
def recheckProject (br : Bridge) (abs : System.FilePath) (text : String) (waits : Bool := true)
    (made? : Option Project.Imported := none) : IO Unit := do
  let some info ← br.sh.project.get | return
  let some permit ← (try some <$> Ideil.Rt.Permit.ask .engine abs catch _ => pure none) | return
  let info ← info.recheck permit abs (some text) waits made?
  br.sh.project.set (some info)
  if let some key ← br.sh.activeKey.get then
    br.sh.pool.modify (·.modifyState key fun st => { st with info })

/-- The tab switch op. The active engine of a pooled kind stays in the pool with its project (the
poll sets its parked level: `poolUpkeep`). The steps are these:

* When the pool has an engine of the document itself, that engine becomes the active engine again.
  Nothing is elaborated. Only a text that is different from the text it holds (`DocMember.text`) is
  sent (`update` at `version`). The engine of the document of a different kind is closed first
  (`closeOtherKinds`).
* Else the same engine kind in the same Lake workspace is pointed again at `path`. This is
  `openDoc`, a new elaboration, or an `update` when it already has that document open
  (`switchKeepsDoc`).
* Else the old engine is shut down and a new one is created. `Lean.initSearchPath` is global to the
  process, so one embedded engine follows the tab.

`gen` and `uid` are the `EditorDoc.editGen` of the tab that `t` was taken at, and the tab. With
`clean` (the tab has no unsaved changes), a text that differs from the one the engine holds came
from the disk (a reload while the tab was hidden): it goes out as `Engine.refresh`, elaborated
afresh as an open is, never as an incremental `update`. -/
def switchOp (br : Bridge) (kind : EngineKind) (path : System.FilePath) (t : DocText)
    (version : Nat := 0) (gen : Option Nat := none) (uid : Nat := 0) (clean : Bool := false) :
    Option Engine.Engine → IO Unit := fun eng? => do
  let root ← poolRoot path
  let abs ← Project.absolutize path
  -- the active engine of a pooled kind leaves the front: kept, with its project
  if let (some _, some (k, _)) := (eng?, ← br.sh.engineTag.get) then
    if (poolSharing k).isSome then
      if let some ak ← br.sh.activeKey.get then
        if let some info ← br.sh.project.get then
          br.sh.pool.modify (·.modifyState ak fun m => { m with info })
      detach br
  let eng? ← br.sh.engine.get
  let dk ← rekey br abs
  -- the document's engine of another kind (its toolchain, its route or a guard changed) stops
  closeOtherKinds br kind dk.toString
  if let some key := poolKey kind dk root then
    if let some m := (← br.sh.pool.get).find? key then
      if m.state.kind == kind && m.state.root == root then
        -- the document's own engine, of the project that the path leads to now: it holds the
        -- elaborated file
        br.sh.engine.set (some m.engine)
        br.sh.guard.set (some m.state.guard)
        br.sh.engineTag.set (some (kind, m.state.root))
        br.sh.engineDoc.set (some abs)
        br.sh.activeKey.set (some key)
        br.sh.project.set (some m.state.info)
        -- shown again: active at once (the poll's upkeep parks what is no longer shown)
        m.engine.setParked false
        br.sh.pool.modify (·.setLevel key false)
        if poolSharing kind == some .perProject then
          -- the project's engine: re-pointed at this document, which it keeps elaborated when
          -- it holds it already (`openDoc`), and which it then holds until its tab closes
          t.openIn m.engine abs
          let d := dk.toString
          br.sh.pool.modify (·.modifyState key fun st =>
            { st with docs := if st.docs.contains d then st.docs else st.docs.push d })
        else
          -- the engine holds another text than the tab (an edit not sent before the tab was
          -- left, a reload from the disk): the tab's text goes out, afresh when it is the file's
          if m.state.text != t.text then t.giveTo m.engine version clean
          noteActive br t.text gen uid
        return
  match eng?, ← br.sh.engineTag.get with
  | some e, some (k, r) =>
    if switchKeepsDoc (some (k, r)) (← br.sh.engineDoc.get) kind root abs then
      -- (a refresh of the text the engine elaborated afresh before redoes nothing)
      t.giveTo e 0 clean
    else if k == kind && r == root then
      t.openIn e abs
      br.sh.engineDoc.set (some abs)
      -- the engine's setup is another file's: this file's own Lake answer is judged behind it, as
      -- early as it comes (the marks wait for the one after the import, `poll`)
      recheckProject br abs t.text (waits := false)
    else
      release br e (background := false)
      detach br
      openOp br kind path t gen uid none
  | some e, none =>
    release br e (background := false)
    detach br
    openOp br kind path t gen uid none
  | none, _ => openOp br kind path t gen uid none

/-- A bridge for `cfg` whose first document is `path`: no engine yet (`onOpen` creates it), every
flag clear. -/
def new (cfg : Config) (path : System.FilePath) : IO Bridge := do
  let sh : Shared := {
    engine := ← IO.mkRef none
    engineTag := ← IO.mkRef none
    engineDoc := ← IO.mkRef none
    opBusy := ← IO.mkRef false
    opSinceMs := ← IO.mkRef 0
    opError := ← IO.mkRef none
    opEnded := ← IO.mkRef none
    opEpoch := ← IO.mkRef 0
    goalsBusy := ← IO.mkRef false
    goalsAnswer := ← IO.mkRef none
    checkBusy := ← IO.mkRef false
    checkOwner := ← IO.mkRef none
    checkCount := ← IO.mkRef 0
    checkAnswer := ← IO.mkRef none
    checkLost := ← IO.mkRef false
    project := ← IO.mkRef none
    build := ← IO.mkRef none
    semBusy := ← IO.mkRef false
    semAnswer := ← IO.mkRef none
    navBusy := ← IO.mkRef #[]
    navAnswers := ← IO.mkRef #[]
    wsBusy := ← IO.mkRef false
    wsAnswers := ← IO.mkRef #[]
    declBusy := ← IO.mkRef false
    declAnswer := ← IO.mkRef none
    supervisedFailed := ← IO.mkRef none
    blueprintInfo := ← IO.mkRef none, blueprintRoot := ← IO.mkRef none, serve := ← IO.mkRef none
    bpSeq := ← IO.mkRef 0, bpStarting := ← IO.mkRef false, bpRun := ← IO.mkRef none,
    pool := ← IO.mkRef {},
    activeKey := ← IO.mkRef none, keys := ← IO.mkRef {},
    bannerShown := ← IO.mkRef #[]
    inputsBusy := ← IO.mkRef false, inputsAnswers := ← IO.mkRef #[],
    inputsSilent := ← IO.mkRef #[],
    inputsRounds := ← IO.mkRef 0, ownCosts := ← IO.mkRef {},
    pkgCosts := ← IO.mkRef {}, guard := ← IO.mkRef none,
    rev := ← IO.mkRef 0,
    trustDue := ← IO.mkRef true, settingsChanged := ← IO.mkRef #[] }
  return { cfg, sh, loc := ← IO.mkRef { path, kind := cfg.kind } }

/-- True if the active tab has no engine:

* read-only (go-to-definition targets);
* unreadable;
* a language without an engine (Markdown, TOML, …: the tab stays editable);
* untitled (it gets an engine after it is saved). -/
def noEngineFor (s : State) : Bool :=
  s.readOnly || s.doc.loadError.isSome || !s.cur.lang.hasEngine || s.cur.isUntitled

/-- True if some open tab (in either group) uses an engine. -/
def anyEngineTab (s : State) : Bool :=
  -- an untitled tab gets its engine once saved
  let need (d : EditorDoc) := d.kind == .text && d.lang.hasEngine && !d.readOnly &&
    d.doc.loadError.isNone &&
    !d.isUntitled
  s.docs.any need || (s.other?.map (·.docs.any need)).getD false

/-- After the supervised engine failed to start, tabs that ask for it use the embedded engine. -/
def effKind (br : Bridge) (k : EngineKind) : IO EngineKind := do
  if k == .supervised && (← br.sh.supervisedFailed.get).isSome then return .embedded
  return k

/-- The state of the active document for an import that starts now. -/
def importStateOf (s : State) : ImportState := .of s.inputsWanted s.buf.lines

/-- `Hooks.onOpen`: creates the engine for the first document and opens it (an op), or marks the tab
as one with no engine. -/
def onOpen (br : Bridge) (s : State) : IO Unit := do
  let path := s.doc.path
  let restricted ← if noEngineFor s then pure false else
    pure !(← engineAllowed path s.doc.readAt)
  -- a project without a toolchain to run (no `lean-toolchain`, none from elan) starts nothing
  let noToolchain ← if noEngineFor s || restricted then pure none else toolchainRefusal? path
  if noEngineFor s || restricted || noToolchain.isSome then
    br.loc.modify fun l =>
      { l with path, noEngine := true, noEngineShown := false, restricted, noToolchain }
    return
  let (kind, _) ← kindFor br.cfg path (some s.buf.lines)
  let kind ← effKind br kind
  br.loc.modify fun l => { l with busySinceMs := 0, label := "", path, kind, noEngine := false,
                                  restricted := false, sentLines := s.buf.lines,
                                  sentGen := some s.cur.editGen,
                                  importedAt := importStateOf s }
  -- the text made in the op's task (`stateTextLater`)
  let later := docTextLater s
  let gen := some s.cur.editGen
  let uid := s.cur.uid
  runOp br fun eng? => do openOp br kind path (← later) gen uid eng?

/-- The active tab changed: reset the per-document state and ask `poll` to open the
new document (as soon as no op is in flight, `switchOp`). Answers for the previous
document are dropped: `poll` ignores diagnostics and goals until the switch op's epoch, and
every update carries `path`. Inactive tabs keep their last diagnostics as a snapshot. -/
def onDocSwitched (br : Bridge) (s : State) : IO Unit := do
  let path := s.doc.path
  let restricted ← if noEngineFor s then pure false else
    pure !(← engineAllowed path s.doc.readAt)
  let noToolchain ← if noEngineFor s || restricted then pure none else toolchainRefusal? path
  let noEngine := noEngineFor s || restricted || noToolchain.isSome
  let l0 ← br.loc.get
  -- the document left keeps its view state beside its pooled engine, for the return; not when
  -- the switch to it was never carried out (a second switch came first): `l0` is then the state
  -- this hook reset for it, and what its engine's member keeps from its last visit stays
  if !l0.noEngine && !l0.switchWanted && (poolSharing l0.kind).isSome then
    let key := (← docKey br l0.path).toString
    -- its re-check's verdict only when it describes the text it leaves (no op since it ran):
    -- `restoreKernel` shows them again on the return
    -- (an edit not sent yet, or an op in flight, makes them describe an older text)
    let ep ← br.sh.opEpoch.get
    let current := !l0.pending && !(← br.sh.opBusy.get)
    -- a re-check that was asked for or runs is owed to the document: its answer is not taken
    -- once another tab is followed, so it runs again on the return
    let owed := l0.checkWanted || l0.lastCheckRun.any CheckRun.isPending
    let snap := { l0 with lastVerdict? := l0.lastVerdict?.filter (current && ·.1 == ep),
                          checkWanted := owed && br.cfg.checker != .off }
    br.sh.pool.modify (·.modifyState key fun m => { m with snap := some snap })
  -- what the tabs show is built again from the engines' records (`publish`), with trust asked
  -- for every tab: the document left may have no engine (one outside the pool follows the active
  -- tab), a tab may name another file than before (a rename ends in this hook), and trust may
  -- have changed (**Trust** does)
  br.sh.trustDue.set true
  br.sh.rev.modify (· + 1)
  -- the identity of the document shown is read from the disk now
  discard <| rekey br path
  -- a document now in restricted mode loses the engine it had
  if restricted then closeMember br (← docKey br path).toString
  let (kind, msg) ← if noEngine then pure (l0.kind, "") else
    kindFor br.cfg path (some s.buf.lines)
  let kind ← effKind br kind
  br.loc.set { l0 with
    path, kind, noEngine, restricted, noToolchain, noEngineShown := false,
    sentGen := none, inputsEpoch? := none, runSeen := none, said := {}, reopen? := none,
    switchWanted := !noEngine,
    switchMsg := msg,
    pending := false, version := 0, lastDiags := #[], goalsKey := none, openCheckDone := false,
    kernelRetries := 0,
    wasBusy := true, label := "", recheckWhy := "", recheckWhySent := none,
    checkWanted := false, checkSource? := none,
    -- the check badge belongs to the previous document: re-sent (`check: -`) by the next
    -- `poll`, then the new tab's check runs
    restartAt := none, relookup := false, rebuilt? := none, importedAt := {}, reopenedAt? := none,
    lakeFor? := none,
    -- (an audit asks Lake again for each of its files)
    auditWaiting := none, auditAsked? := none, importStamp? := none, importStampSent? := none,
    checkLabelSent := false,
    projectShown := false, toolchainTag := "", toolchain := "", projectWarning := false,
    lastDecl? := none, lastDeclGen? := none, lastDeclRun? := none, declWanted := false,
    semWanted := false,
    lastVerdict? := none, lastProgress := none,
    -- the labels and the stale mark are the previous document's (`restoreDoc` brings a kept
    -- document's back)
    lastCheckLabel := none, lastCheckRun := none,
    staleUntilIdle := false, stopped := false }

/-- `Hooks.onDocChanged`: marks the text as edited and remembers the time. `poll` sends the text of
the state after the debounce. The buffer itself is not kept here. Else a record shared with the
background tasks holds the lines of the tab, and each next edit copies the full array. -/
def onDocChanged (br : Bridge) (_s : State) : IO Unit := do
  let now ← IO.monoMsNow
  br.loc.modify fun l => { l with pending := true, lastEditMs := now }

/-- `Hooks.onDocReloaded`: as `onDocChanged`, and the text is the file's (it was loaded again from
the disk). `poll` sends it as `Engine.refresh` when the tab still has no unsaved changes: the engine
elaborates it afresh, so no mark of the tab comes from an incremental run that took results from the
text before. The check after an open runs again on that run. A tab in restricted mode is opened as
one just shown (`onDocSwitched`), because the text can come from another place now. -/
def onDocReloaded (br : Bridge) (s : State) : IO Unit := do
  if (← br.loc.get).restricted then return ← onDocSwitched br s
  let now ← IO.monoMsNow
  br.loc.modify fun l => { l with pending := true, lastEditMs := now, reloaded := true }

/-- Called after each successful Ctrl-S. The re-check starts at the next `poll` at which the engine
holds the saved text (it may still wait for the debounce): the engine elaborates that text afresh
beside its own run and judges that elaboration (`recheckStep`, `Engine.verify`). Until the re-check
answers, the tab's check is pending. A tab in restricted mode is opened as one just shown
(`onDocSwitched`): the save can have put its text at a place that is trusted. -/
def onSaved (br : Bridge) (s : State) : IO (Array EngineUpdate) := do
  -- the file the tab names is read from the disk again: the save went to it
  discard <| rekey br s.doc.path
  if (← br.loc.get).restricted then onDocSwitched br s
  if br.cfg.checker == .off then
    return #[{ checkLabel := some "check: off", checkRun := some .off }]
  if (← br.loc.get).noEngine then return #[]
  if (← br.loc.get).kind == .external then
    let tc := (← br.loc.get).toolchain
    return #[{ checkLabel := some (Engine.External.Limits.checkLabel tc),
               checkRun := some (externalCheckRun tc) }]
  if s.cur.checkSource?.isNone then
    br.loc.modify fun l =>
      { l with checkWanted := false, checkSource? := none, lastVerdict? := none,
               lastCheckRun := some .none, lastCheckLabel := none,
               said := l.said.record l.sentGen s.cur.editGen none (some .none) l.said.run }
    let why := if s.doc.leanDiffers then "saved line endings change the checker input"
      else "saved input not confirmed"
    return #[{ checkLabel := some s!"check: skipped ({why})", checkRun := some .none }]
  -- kept with the document too, so a return before the check ran shows it pending, not the
  -- verdict of the version before the save
  -- (and in what the bridge says of the document: no acceptance of the re-check before stands
  -- from here on, `Local.said`)
  br.loc.modify fun l =>
    { l with checkWanted := true, checkSource? := none, lastVerdict? := none,
             lastCheckLabel := some "check: pending",
             lastCheckRun := some .pending,
             said := l.said.record l.sentGen s.cur.editGen none (some .pending) l.said.run }
  return #[{ checkLabel := some "check: pending", checkRun := some .pending }]

/-- Each engine, build and served site that workspace trust now refuses stops, whatever tab is
shown:

* each kept engine whose document is refused (`engineAllowed`), or that holds a refused text
  (`Engine.allowed`), also those of hidden tabs. The engine of a project holds the texts of all its
  tabs, and it stops for each of them. The other tabs get a new engine when they are shown;
* the active engine outside the pool;
* a running `lake build` or blueprint build;
* the blueprint server;
* each CAD worker (`Ideil.Project.CadWorker.stopRefused`, which closes its session).

Nothing occurs for what can still run. -/
def stopRefused (br : Bridge) : IO Unit := do
  for m in (← br.sh.pool.get).members do
    let doc := if m.state.shown.isEmpty then m.key else m.state.shown
    unless (← engineAllowed doc none) && (← m.engine.allowed) do closeMember br m.key
  -- an engine outside the pool (the built-in one) on a document now refused
  if (← br.sh.activeKey.get).isNone then
    if let some e ← br.sh.engine.get then
      unless ← e.allowed do
        detach br
        release br e
  for r? in [← br.sh.build.get, ← br.sh.serve.get] do
    if let some r := r? then
      unless ← engineAllowed r.root none do try r.cancel catch _ => pure ()
  discard <| Ideil.Project.CadWorker.stopRefused

/-- `Hooks.onRestart` (Ctrl-R, and the end of **Stop Trusting**). It schedules a restart now (`poll`
runs it when no op is in flight). An op that waits for Lake ends (`endLookup`). The restart asks
Lake about the file again (`Local.relookup`: never a cached answer). It also permits an automatic
restart again. What workspace trust now refuses stops immediately (`stopRefused`), whatever tab is
shown. A tab without an engine is opened as one just shown (`onDocSwitched`): trust and the
toolchain are asked again. Thus a file whose folder was trusted in another window runs again. -/
def onRestart (br : Bridge) (s : State) : IO Unit := do
  let now ← IO.monoMsNow
  -- (a tab that was read again a moment ago and has no engine gets a new one from its switch)
  let l ← br.loc.get
  let opening := !noEngineFor s && (l.noEngine ||
    (l.switchWanted && !(← br.sh.pool.get).contains (← docKey br s.doc.path).toString))
  br.loc.modify fun l => { l with armed := true, restartAt := some now, relookup := true }
  -- a question to Lake that has no answer yet does not hold up the restart, which asks again
  endLookup br "Restart Engine"
  stopRefused br
  -- every tab of a folder that trust now refuses says so, shown or not (`publish`)
  br.sh.trustDue.set true
  br.sh.rev.modify (· + 1)
  -- the file the tab names is read from the disk again
  discard <| rekey br s.doc.path
  if opening then onDocSwitched br s

/-- `Hooks.onQuit`: ends the blueprint server and builds, and waits at most 3 s for the op in
flight. Then it shuts down the engines (the active engine and each kept engine, side by side) and
the CAD workers, and removes the folder of the CAD files (`Ideil.Project.CadWorker.closeAll`). It
kills each process that the app started, and removes the private folder of a re-check that one of
them, or the app itself, was running (`Ideil.Kernel.Verify.removeCheckDirs`). -/
def onQuit (br : Bridge) : IO Unit := do
  -- every process the app started (the worker and the `lake` / `git` it runs),
  -- found now, while they are still our descendants, and killed after the shutdown
  let me := (← IO.Process.getPID).toNat
  let kids ← try Ideil.Rt.IO.descendants me catch _ => pure #[]
  -- the blueprint server and a running build end first (SIGTERM; SIGKILL below)
  if let some r ← br.sh.serve.get then try r.cancel catch _ => pure ()
  if let some r ← br.sh.build.get then try r.cancel catch _ => pure ()
  -- let an in-flight op (usually a quick `update`) finish, but not forever
  let deadline := (← IO.monoMsNow) + 3000
  while (← br.sh.opBusy.get) && (← IO.monoMsNow) < deadline do
    IO.sleep 10
  -- the active engine and every kept one, side by side
  let kept := (← br.sh.pool.get).members.map (·.engine)
  let active ← br.sh.engine.get
  let pooled := (← br.sh.engineTag.get).any fun (k, _) => (poolSharing k).isSome
  let extra := if pooled then #[] else active.toArray
  br.sh.pool.set {}
  releaseAll br (kept ++ extra)
  Ideil.Project.CadWorker.closeAll
  Ideil.Rt.IO.killAll kids
  try
    Ideil.Kernel.Verify.removeCheckDirs (← Ideil.Rt.IO.tempBase) fun pid =>
      return pid == me || kids.contains pid
  catch _ => pure ()

end EngineBridge

end Ideil.UI
