/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Lean
import Ideil.Engine.CadInstall
import Ideil.Engine.Embedded.Plugins
import Ideil.Engine.Embedded.Requests
import Ideil.Rt.Permit
import Ideil.Rt.Sysroot

/-!
# Authorization of the measurement command in the embedded engine

One protected initialization precedes the first CAD import. The shared worker loads
the linked command before any project plugins. The built-in engine interprets the
same modules and loses eligibility on any attempt to load native code.

A document is the file of an engine over one import. Its number goes with the import
(`internal.ideil.cadDocument`), so each command over the import says to which document it belongs.
A command gets a lease on its document when the text of its run and the present text are the same
up to its end. The lease holds until a later text differs before that end (`Texts`), another import
starts, the engine closes or trust ends. So a command that Lean keeps for a later text, and one that
the run of an earlier text still starts, belong to the present document
(`docs/design/cad-measurement.md`, "The text and the import of a result").

An import for a file of a project also has the list of the project's files that it reads
(`Session.expect`), made before Lake is asked about them. They are compared after the import
(`Session.changedImport?`). When one of them is not as it was, nobody knows which version the
import read, and nothing of that import is measured or published.

A command that did not wait for its solid to the end says so to its document (`Late`). The engine
then elaborates it again by itself when the computation has ended (`Session.hear`,
`Session.lateFrom?`). That ends its lease as an edit at its first byte does (`Session.beginRun`),
and the new command gets a lease of its own. So the number that comes by itself passes each check
that any other one passes.
-/

namespace Ideil.Engine.Embedded.CadHost

open Lean System Ideil.Engine.CadInstall

private abbrev Stage := IO (FilePath × FilePath × IO Unit)

/-- The callback that the engine gives to the library. It is `CadView.Cad.HostBridge`, written out
again, because no program of the engine contains a module of the library
(`docs/design/bundled-libraries.md`, "Two copies in one process"). When the engine takes the
library's function, Lean compares only the name of its type. So `LeanTests.CadBridge` has the proof
that the two types are the same. -/
abbrev Bridge := Nat × String → Environment → Core.Context → BaseIO
  (UInt64 × ByteArray × Option (IO (FilePath × FilePath × IO Unit)) ×
    (Bool → (Bool → Bool → BaseIO Unit) → BaseIO Unit) ×
    Option (Task Unit → BaseIO Unit))

/-- The option `internal.ideil.cadDocument`, the number of the document for which an import was made
(`Session.beginRun`). The engine puts it in the options of each import that leads to the CAD
library, and the host finds the document of a command by it. It is registered, because Lean refuses
an import with an option that it does not know. It is not for a file to set. A command under a
number that no document of its file has gets the ordinary label. -/
builtin_initialize documentOption : Lean.Option Nat ←
  Lean.Option.register `internal.ideil.cadDocument {
    defValue := 0
    descr := "(internal) the number that the IDEiL engine gives to the document of an import" }

/-- The present text of a document over one import, and what tells for a command of an earlier text
if the text up to the end of that command is still the same. -/
structure Texts where
  /-- The present text. -/
  source : String
  /-- The number of the present text. -/
  number : Nat := 0
  /-- The numbers of later texts with the first byte at which a command can differ from the text
  before (`changedFrom?`), the last text first. A text is not listed when a later one differs at the
  same byte or before it. So the bytes decrease, and the list has at most one entry per byte. -/
  changes : List (Nat × Nat) := []

/-- The document gets the text `source`, which can differ from the present one at byte `first`. -/
def Texts.next (t : Texts) (source : String) (first : Nat) : Texts :=
  let number := t.number + 1
  { source, number, changes := (number, first) :: t.changes.dropWhile (first ≤ ·.2) }

/-- True if no text after the text `number` differs from the one before it at a byte before `stop`.
Once it is false it stays false: a change above a command ends its lease also when it is undone. -/
def Texts.keeps (t : Texts) (number stop : Nat) : Bool :=
  (t.changes.takeWhile (number < ·.1)).all (stop ≤ ·.2)

/-- How often the engine elaborates one text again by itself from the same command, at the most. -/
def resumesMax : Nat := 3

/-- A command that ended before the computation that it asked for. -/
structure Late where
  /-- True while its lease holds. Once it is false it stays false. -/
  holds : BaseIO Bool
  /-- The byte at which the command starts. -/
  start : Nat
  /-- Ends when the computation has ended. -/
  ended : Task Unit

private structure Document where
  allowed : BaseIO Bool
  -- Hears of the commands that did not wait to the end.
  tell : Late → BaseIO Unit
  path : String
  id : Nat
  texts : Texts

-- The last import: its number, its files, if it ended, and the answer about its files.
private structure Expected where
  number : Nat := 0
  files : Array InputFile := #[]
  ended : Bool := false
  answer? : Option (Option String) := none

/-- One lifetime for the active document of an engine. -/
structure Session where
  private mk ::
  private permit : Ideil.Rt.Permit .engine
  private key : Nat
  private revoked : IO.Ref Bool
  private expected : IO.Ref Expected
  private lates : IO.Ref (Array Late)
  private hearer : IO.Ref (Late → BaseIO Unit)

private structure Control where
  layout : Option Layout := none
  retired : Bool := false
  next : Nat := 1
  docs : Array (Nat × Document) := #[]
  eligible : Array Nat := #[]
  deriving Inhabited

private builtin_initialize control : IO.Ref Control ← IO.mkRef {}
private builtin_initialize guardLock : Std.BaseMutex ← Std.BaseMutex.new
private builtin_initialize startup : Std.BaseMutex ← Std.BaseMutex.new

private def locked {α : Type} (act : BaseIO α) : BaseIO α := do
  guardLock.lock
  try act finally guardLock.unlock

/-- Allocate an engine identity. The caller retains its current workspace permit. -/
def create (permit : Ideil.Rt.Permit .engine) : BaseIO Session := locked do
  let revoked ← IO.mkRef false
  let expected ← IO.mkRef {}
  let lates ← IO.mkRef #[]
  let hearer ← IO.mkRef fun _ => pure ()
  control.modifyGet fun s =>
    (⟨permit, s.next, revoked, expected, lates, hearer⟩, { s with next := s.next + 1 })

/-- Restoring trust requires a new engine. It never revives old results. -/
def Session.allowed (session : Session) : BaseIO Bool := do
  if ← session.revoked.get then return false
  if (← session.permit.stillHeld.toBaseIO).toOption != some none then session.revoked.set true
  return !(← session.revoked.get)

/-- The files that the import which starts now reads for the modules of the project, as they were
before Lake was asked about it. The list is empty when Lake is not asked. -/
def Session.expect (session : Session) (files : Array InputFile) : BaseIO Unit :=
  session.expected.modify fun e => { number := e.number + 1, files }

/-- The import that started last has ended. The engine says it before another one can start. -/
def Session.importEnded (session : Session) : BaseIO Unit :=
  session.expected.modify ({ · with ended := true })

/-- The module of the project of which a file is not what it was before Lake was asked about it, for
the last import (`expect`). It is `none` when the files are the same, so the import read what Lake
answered for. Only an elaboration that follows the import may take the answer. The files are
compared one time for each import that ended. Before that, the answer is not kept, because a command
of the run before can ask while the import still reads. -/
def Session.changedImport? (session : Session) : BaseIO (Option String) := do
  let e ← session.expected.get
  if let some answer := e.answer? then return answer
  let mut answer := none
  for f in e.files do
    unless (← f.same.toBaseIO).toOption == some true do
      answer := some f.module
      break
  -- (two commands can ask at the same time: the first answer stays)
  session.expected.modifyGet fun now =>
    if now.number != e.number || !e.ended then (answer, now)
    else match now.answer? with
      | some first => (first, now)
      | none => (answer, { now with answer? := some answer })

/-- The module that `changedImport?` found, when it was asked after the last import and found
one. -/
def Session.foundChange? (session : Session) : BaseIO (Option String) :=
  return (← session.expected.get).answer?.join

/-- From now on `act` gets each command of the engine's document that did not wait to the end, at
the time when it ends. -/
def Session.hear (session : Session) (act : Late → BaseIO Unit) : BaseIO Unit :=
  session.hearer.set act

private def Session.tell (session : Session) (l : Late) : BaseIO Unit := do
  session.lates.modify (·.push l)
  (← session.hearer.get) l

/-- The first byte of the highest command of the present text that did not wait to the end and whose
computation has ended since. -/
def Session.lateFrom? (session : Session) : BaseIO (Option Nat) := do
  let mut first? := none
  let mut held := #[]
  -- (a command can come meanwhile, and it stays in the list)
  let lates ← session.lates.get
  for l in lates do
    unless ← l.holds do continue
    held := held.push l
    if ← IO.hasFinished l.ended then
      first? := some (first?.elim l.start (min l.start))
  session.lates.modify fun now => held ++ now.extract lates.size now.size
  return first?

/-- The document of the engine has the text `source` now. The engine says it before it starts the
run of that text. With `first? = some n` the run takes the import of the run before it, and no
command that ends at byte `n` or before it changed (`changedFrom?`): the leases of those commands go
on. With `none` the run makes a new import, for which there is a new document. The result is the
number of the document, for the options of that import (`documentOption`). -/
def Session.beginRun (session : Session) (path source : String) (first? : Option Nat) :
    BaseIO Nat := locked do
  control.modifyGet fun s =>
    let kept? : Option Document := do
      let first ← first?
      let (_, doc) ← s.docs.find? (·.1 == session.key)
      return { doc with texts := doc.texts.next source first }
    let doc := kept?.getD {
      allowed := do return (← session.allowed) && (← session.changedImport?).isNone
      tell := session.tell, path, id := s.next, texts := { source } }
    (doc.id, { s with
      next := max s.next (doc.id + 1)
      docs := (s.docs.filter (·.1 != session.key)).push (session.key, doc) })

/-- Invalidate every lease of the engine and release its document. -/
def Session.close (session : Session) : BaseIO Unit := locked do
  -- (what hears of the commands holds the engine, and the engine holds the session)
  session.hearer.set fun _ => pure ()
  session.lates.set #[]
  control.modify fun s => { s with
    docs := s.docs.filter (·.1 != session.key)
    eligible := s.eligible.erase session.key }

private def retire : BaseIO Unit := locked do
  control.modify fun s => { s with retired := true }

private def stage (d : Layout) : Stage := do
  let dir ← Ideil.Rt.IO.createTempDir 0o700
  try
    return (← d.stage dir, dir, Ideil.Rt.IO.removeAll dir)
  catch e =>
    Ideil.Rt.IO.removeAll dir
    throw e

private def held (p : Ideil.Rt.Permit .engine) : BaseIO Bool := do
  return (← p.stillHeld.toBaseIO).toOption == some none

/-- The right of a command to publish its result, on the document to which it belongs. -/
structure Lease where
  private mk ::
  private key : Nat
  private doc : Document
  private stop : Nat

/-- The lease of the command that `ctx` elaborates. Its document is the one whose number the import
of the command has. The text of the command's run can be an earlier one. It has to be the present
text up to the end of the command, and as a whole when the command has no place in it. -/
def lease? (ctx : Core.Context) : BaseIO (Option Lease) := do
  let number := documentOption.get ctx.options
  let some (key, doc) := (← control.get).docs.find? (·.2.id == number) | return none
  unless doc.path == ctx.fileName do return none
  let source := ctx.fileMap.source
  let stop := (ctx.ref.getTrailingTailPos?.map (·.byteIdx)).getD (source.utf8ByteSize + 1)
  let first? ← (changedFrom? ctx.fileName source doc.texts.source).toBaseIO
  let .ok (some first) := first? | return none
  return if stop ≤ first then some { key, doc, stop } else none

-- Runs `f` while no engine can change its document. `f` gets whether the lease holds.
private def Lease.guarded {α : Type} (l : Lease) (f : Bool → Control → BaseIO α) : BaseIO α := do
  let allowed ← l.doc.allowed
  locked do
    let now ← control.get
    -- (the texts since the one with which the command was compared)
    f (allowed && now.docs.any fun (_, d) =>
      d.id == l.doc.id && d.texts.keeps l.doc.texts.number l.stop) now

/-- True while the lease holds: the import of the command is the present one, no later text differs
before the end of the command, the engine is open and has its permit, and no file of the import
changed while it was read. Once it is false it stays false. -/
def Lease.holds (l : Lease) : BaseIO Bool := l.guarded fun holds _ => pure holds

/-- A command that got its lease from `bridge` (or none) and may still compute. -/
private structure Running where
  /-- Its lease. It is `none` for a command that no document has. -/
  lease? : Option Lease
  /-- Ends when nothing has the answer of `bridge` any more (`whileHeld`). Then the command has
  ended, and so has the computation whose result it keeps. -/
  ended : Task (Option Unit)

private builtin_initialize running : IO.Ref (Array Running) ← IO.mkRef #[]

-- The commands that may still compute, without those that ended. Call it under the lock.
private def stillRunning : BaseIO (Array Running) := do
  let mut now := #[]
  for r in (← running.get) do
    unless ← IO.hasFinished r.ended do now := now.push r
  running.set now
  return now

-- Does `act`, for a function that has the promise `held` as long as it exists. Nobody resolves the
-- promise, and Lean ends the task of a promise that is gone. So the task tells when the last copy
-- of the function is gone. (Not inlined: the function must have the promise, not only its task.)
@[noinline] private def whileHeld (held : IO.Promise Unit) (act : BaseIO Unit) : BaseIO Unit := do
  unless ← held.isResolved do act

/-- The `#cad` commands of which a computation still runs in this process, for the status of the
engine. A command of a document that another engine has open is left out. -/
def Session.computing (session : Session) : BaseIO Computing := do
  if (← running.get).isEmpty then return {}
  let mut c : Computing := {}
  for r in (← locked stillRunning) do
    match r.lease? with
    | some l =>
      if ← l.holds then
        if l.key == session.key then c := { c with present := c.present + 1 }
      else c := { c with past := c.past + 1 }
    | none => c := { c with past := c.past + 1 }
  return c

private def bridge (layout : Layout) : Bridge := fun pin env ctx => do
  let lease? ← lease? ctx
  let held ← IO.Promise.new
  locked do running.set ((← stillRunning).push { lease?, ended := held.result? })
  let some lease := lease? | return (0, {}, none, fun _ f => whileHeld held (f true false), none)
  -- (it does not hold the promise: a command that stopped waiting still counts by its computation)
  let late? := ctx.ref.getPos?.map fun start => fun ended =>
    lease.doc.tell { holds := lease.holds, start := start.byteIdx, ended }
  let s ← control.get
  let home := (env.getModuleIdxFor? `CadView.Cad.installCadBridge).bind fun i =>
    env.allImportedModuleNames[i.toNat]?
  let id := lease.doc.id
  let valid := !s.retired && s.eligible.contains lease.key &&
    pin == measurePin && home == some `CadView.Cad.Dispatch && id < UInt64.size
  let valid := valid && (← lease.doc.allowed) &&
    (← layout.canReplay.toBaseIO).toOption == some true
  let paths := if valid then some (stage layout) else none
  return (id.toUInt64, identityBytes, paths, (fun _ f => whileHeld held <|
    lease.guarded fun holds now =>
      f holds (holds && valid && !now.retired && now.eligible.contains lease.key)), late?)

private unsafe def installUnsafe (permit : Ideil.Rt.Permit .engine) (d : Layout)
    (shared : Bool) : IO Unit := do
  unless ← held permit do throw (IO.userError "CAD permission expired")
  let mut plugins := #[]
  if shared then
    let fresh ← takePlugins d.libraries
    -- The only admitted earlier native import is this installation's kernel.
    unless fresh == d.libraries || fresh == #[d.libraries[1]!] do
      throw (IO.userError "CAD loaded before startup")
    if fresh == d.libraries then plugins := #[Plugin.ofFilePath fresh[0]!]
    plugins := plugins.push
      { path := d.libraries[1]!, initFn? := some "initialize_cadview_CadView_Cad_Dispatch" }
  -- The compiled code of the library offered its installer when the plugin was initialized
  -- (`CadView.Cad.offer`), so the small module that has `start` is enough to call it. Without the
  -- plugins, the installer itself is interpreted, from the module of the command.
  let (home, entry) := if shared then (`CadView.Cad.Start, `CadView.Cad.start)
    else (`CadView.Cad.Dispatch, `CadView.Cad.installCadBridge)
  enableInitializersExecution
  let env ← importModules #[{ module := home }] {} (plugins := plugins)
    (loadExts := !shared) (leakEnv := true)
  let some idx := env.getModuleIdxFor? entry | throw (IO.userError "missing CAD startup")
  unless env.allImportedModuleNames[idx.toNat]? == some home do
    throw (IO.userError "invalid CAD startup")
  let start ← IO.ofExcept <| env.evalConstCheck (Bridge → IO Unit) {}
    `CadView.Cad.Installer entry
  withImporting (start (bridge d))
  let es := (← Elab.Command.commandElabAttribute.tableRef.get).findD `CadView.Cad.cad []
  unless es.length == 1 && es.all (·.isBuiltin) do throw (IO.userError "CAD startup failed")

/-- Run the verified installation during initialization of a permitted import. -/
@[implemented_by installUnsafe]
private opaque install (permit : Ideil.Rt.Permit .engine) (d : Layout) (shared : Bool) : IO Unit

private def prepare (session : Session) (arts : NameMap ImportArtifacts)
    (plugins : Array FilePath) (kernelOnly := false) : IO Unit := do
  let state ← control.get
  if state.retired then return
  let shared ← hostsPlugins
  let layout ← Layout.ofApp (← Ideil.Rt.sysroot)
  unless ← layout.resolves (← searchPathRef.get) arts do
    throw (IO.userError "unverified CAD imports")
  if shared && !kernelOnly && !layout.libraries.all (plugins.contains ·) then
    throw (IO.userError "missing CAD plugins")
  if shared then
    let image ← Ideil.Rt.runtimeImage ()
    unless (← IO.FS.realPath image) ==
        (← IO.FS.realPath (layout.tool / "lib" / "lean" / "libleanshared.dylib")) do
      throw (IO.userError "different CAD runtime")
  layout.verify shared
  if kernelOnly then
    unless plugins == #[layout.libraries[0]!] do throw (IO.userError "unknown native imports")
    return
  if state.layout.isNone then
    install session.permit layout shared
  locked do
    control.modify fun s => { s with
      layout := some layout
      eligible := (s.eligible.erase session.key).push session.key }

/-- Before a plugin or dynamic library can run, install the protected callback when
the header requests it. A failed check never recovers by importing another header. -/
def Session.admit (session : Session) (arts : NameMap ImportArtifacts)
    (imports : Array Name) (plugins dynlibs : Array FilePath) : IO Unit := do
  let check : IO Unit := do
    unless ← session.allowed do throw (IO.userError "workspace permission expired")
    let shared ← hostsPlugins
    if !shared && !dynlibs.isEmpty then retire
    if imports.any (·.getRoot == `CadView) then
      try prepare session arts plugins catch _ => retire
    else
      locked do control.modify fun s => { s with eligible := s.eligible.erase session.key }
    if (← control.get).layout.isNone then
      if !dynlibs.isEmpty then retire
      if shared && !plugins.isEmpty then
        try prepare session arts plugins (kernelOnly := true) catch _ => retire
    for d in dynlibs do
      unless ← session.allowed do throw (IO.userError "workspace permission expired")
      let stamp ← fileStamp d
      try session.permit.loadDynlib d; noteLoaded d stamp catch _ => pure ()
  startup.lock
  try check finally startup.unlock

end Ideil.Engine.Embedded.CadHost
