/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import Lean
import Ideil.Engine.CadInstall
import Ideil.Engine.Embedded.Plugins
import Ideil.Rt.Permit
import Ideil.Rt.Sysroot

/-!
# Authorization of the measurement command in the embedded engine

One protected initialization precedes the first CAD import. The shared worker loads
the linked command before any project plugins. The built-in engine interprets the
same modules and loses eligibility on any attempt to load native code. Each run has
its own document and permit. The engine retires a run before accepting another text.
-/

namespace Ideil.Engine.Embedded.CadHost

open Lean System Ideil.Engine.CadInstall

private abbrev Stage := IO (FilePath × FilePath × IO Unit)

private abbrev Bridge := Nat × String → Environment → Core.Context → BaseIO
  (UInt64 × ByteArray × Option Stage × (Bool → (Bool → Bool → BaseIO Unit) → BaseIO Unit))

private structure Document where
  allowed : BaseIO Bool
  path : String
  source : String
  id : Nat

/-- One lifetime for the active document of an engine. -/
structure Session where
  private mk ::
  private permit : Ideil.Rt.Permit .engine
  private key : Nat
  private revoked : IO.Ref Bool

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
  control.modifyGet fun s => (⟨permit, s.next, revoked⟩, { s with next := s.next + 1 })

/-- Restoring trust requires a new engine. It never revives old results. -/
def Session.allowed (session : Session) : BaseIO Bool := do
  if ← session.revoked.get then return false
  if (← session.permit.stillHeld.toBaseIO).toOption != some none then session.revoked.set true
  return !(← session.revoked.get)

/-- Invalidate all leases for the earlier generation before starting the new run. -/
def Session.beginRun (session : Session) (path source : String) : BaseIO Unit := locked do
  control.modify fun s =>
    let doc : Document := ⟨session.allowed, path, source, s.next⟩
    { s with
      next := s.next + 1
      docs := (s.docs.filter (·.1 != session.key)).push (session.key, doc) }

/-- Invalidate every lease of the engine and release its document. -/
def Session.close (session : Session) : BaseIO Unit := locked do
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

private def bridge (layout : Layout) : Bridge := fun pin env ctx => do
  let s ← control.get
  let matchesDoc := s.docs.filter fun (_, doc) =>
    doc.path == ctx.fileName && doc.source == ctx.fileMap.source
  let some (key, doc) := matchesDoc[0]? | return (0, {}, none, fun _ f => f true false)
  let home := (env.getModuleIdxFor? `CadView.Cad.installCadBridge).bind fun i =>
    env.allImportedModuleNames[i.toNat]?
  let valid := !s.retired && matchesDoc.size == 1 && s.eligible.contains key &&
    pin == measurePin && home == some `CadView.Cad.Dispatch && doc.id < UInt64.size
  let valid := valid && (← doc.allowed) && (← layout.canReplay.toBaseIO).toOption == some true
  let paths := if valid then some (stage layout) else none
  return (doc.id.toUInt64, identityBytes, paths, fun _ f => do
    let trusted ← doc.allowed
    locked do
      let now ← control.get
      let fresh := trusted && now.docs.any (·.2.id == doc.id)
      f fresh (fresh && valid && !now.retired && now.eligible.contains key))

private def layoutOfApp : IO Layout := do
  let some bin := (← IO.appPath).parent | throw (IO.userError "missing program folder")
  let parent := bin.parent.getD bin
  let modules ← IO.FS.realPath <| match bin.fileName with
    | some "MacOS" => parent / "Resources" / "lean-libs"
    | some "bin" => parent / "lean-libs"
    | _ => bin / "lean-libs"
  let up := modules.parent.getD modules
  let app := up.parent.getD up
  let plugins := if up.fileName == some "Resources" then app / "Frameworks" else up / "lib"
  let programs := if up.fileName == some "Resources" then app / "MacOS" else up / "bin"
  return ⟨← Ideil.Rt.sysroot, modules, plugins, programs⟩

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
  enableInitializersExecution
  let env ← importModules #[{ module := `CadView.Cad.Dispatch }] {} (plugins := plugins)
    (loadExts := true) (leakEnv := true)
  let entry := `CadView.Cad.installCadBridge
  let some idx := env.getModuleIdxFor? entry | throw (IO.userError "missing CAD startup")
  unless env.allImportedModuleNames[idx.toNat]? == some `CadView.Cad.Dispatch do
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
  let layout ← layoutOfApp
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
