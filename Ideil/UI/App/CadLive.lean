/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import CadView.Scene.Basic
import Ideil.Project.CadWorker
import Ideil.UI.CadPane

/-!
# The shell's side of an open CAD view

For each open CAD view (`Ideil.UI.RunCad`) the shell holds a `CadLive`: the session of the
document's CAD worker (`Ideil.Project.CadWorker.Session`), the version of the text that the session
has, and the keys of the pictures that the view put in the picture store. `Ideil.UI.App.Cad` keeps
them in step with the views.
-/

namespace Ideil.UI.App

/-- Opens the session of a document's CAD worker: the document, the view's version, its text and the
place at which the text was read (`Ideil.Core.Document.readAt`). -/
abbrev CadOpener :=
  System.FilePath → Nat → String → Option Ideil.Core.TextOrigin → IO Ideil.Project.CadWorker.Session

/-- What the shell knows about the last look at whether the answers of a session still hold
(`Session.stale?`). -/
structure CadLook where
  /-- The time (`IO.monoMsNow`) when the next look is due. -/
  due : Nat := 0
  /-- `State.inputsWanted` at the last look. It moves with each save and with each return to the
  window. -/
  wanted : Nat := 0
  /-- True while the session is asked, in a task of its own. -/
  running : Bool := false
  /-- The version of the view whose answers do not hold any more. -/
  stale? : Option Nat := none

/-- What the worker imported, at the granularity of the engine's input checks.
The module stamp summarizes file names, modification times, sizes and absence.
It is not a digest of file contents. -/
structure CadImports where
  /-- The physical workspace and its toolchain, or no workspace for a loose file. -/
  workspace? : Option Ideil.Project.Workspace
  /-- The settings of the workspace, including local dependencies. -/
  settings : Array Ideil.Project.SettingsFile
  /-- Module names, locations and stamp. Only the time of import is cleared. -/
  modules : Ideil.Engine.LoadedModules
  /-- The number of present inputs confirmed by the worker. -/
  count : Nat
  /-- Native libraries, which the engine checks separately from the modules. -/
  libraries : Array (System.FilePath × Nat × Nat)
  deriving BEq

/-- The observation of a finished scene, including an unsuccessful check.
Keep the previous run of the same text for a request from a superseded scene. -/
structure CadObservation where
  /-- Version of the text in this session. -/
  version : Nat
  /-- Session worker and process run within the worker. -/
  process : Nat × Nat
  /-- No import comparison is possible when the worker could not confirm its inputs. -/
  imports? : Option CadImports
  /-- At most one earlier successful observation of this version. -/
  previous? : Option ((Nat × Nat) × CadImports)

/-- The shell's side of one open CAD view. -/
structure CadLive where
  /-- The document of the view. -/
  src : System.FilePath
  /-- The session of the document's CAD worker. -/
  session : Ideil.Project.CadWorker.Session
  /-- The newest version of the view's text that the session has (`Session.update` returned). -/
  handed : IO.Ref Nat
  /-- True while a text is handed to the session, in a task of its own. -/
  updating : IO.Ref Bool
  /-- The number of requests sent so far (each request has the next number). -/
  asks : Nat := 0
  /-- The number of the last request, when it was for the files of an export (`Cad.Ask.print`). -/
  printAsk : Option Nat := none
  /-- The keys of the pictures that this view put in the picture store, newest last, at most
  `keptKeys`: the picture store keeps them. -/
  keys : IO.Ref (Array String)
  /-- The last look at whether the view's answers still hold. -/
  look : IO.Ref CadLook
  /-- The last scene of a part of several bodies, whole, with its definition: the bodies that did
  not change are taken from it (`CadView.Scene.merge`). -/
  last : IO.Ref (Option (Lean.Name × CadView.Scene))
  /-- The imports behind the scene, for checking a redraw after a worker restart. -/
  observed : IO.Ref (Option CadObservation)
  /-- The files awaiting confirmation, with the replacement guards and the full request. -/
  prints : IO.Ref (Option (Array Core.Recorded × Cad.Export × Array (System.FilePath × ByteArray)))
  /-- True when the files of an export that are being made are not wanted any more, or when those to
  write must not be begun: the user stopped them, or changed the text. -/
  stopped : IO.Ref Bool

/-- How many picture keys a view keeps in the picture store: the picture shown and the one
before. -/
def CadLive.keptKeys : Nat := 2

private def CadLive.currentRun (l : CadLive) (r : Ideil.Project.CadWorker.Running)
    (worker run version : Nat) : IO Bool := do
  let s := l.session
  return !(← s.closed.get) && (← s.starts.get) == worker && (← s.running.get).isSome &&
    (← s.doc.get).version == version && (← r.given.get) == version &&
    (← r.eng.runs) == run && !(← r.handle.hasEnded)

-- A worker can reload its imports without a change of session. The two statuses
-- must describe the same completed import as the list of modules.
private def CadLive.readImports (l : CadLive) (eng : Ideil.Engine.Engine)
    (run version : Nat) : IO (Option CadImports) := do
  let before ← eng.status
  if before.run != run || before.finished != some version then return none
  let some modules ← eng.loadedModules | return none
  if !modules.imported || modules.importAt == 0 || modules.stamp == 0 ||
      before.imported? != some modules.importAt then return none
  let workspace? ← Ideil.Project.engineWorkspace? l.session.file
  let scan ← match workspace? with
    | none => pure ({} : Ideil.Project.SettingsScan)
    | some ws => Ideil.Project.settingsScan ws.root
  if scan.gap?.isSome then return none
  let mut libraries := #[]
  for path in ← eng.loadedLibs do
    let some stamp ← Ideil.Engine.Embedded.fileStamp path | return none
    libraries := libraries.push (path, stamp)
  let .unchanged count ← eng.inputs .all | return none
  let after ← eng.status
  if after.run != run || after.finished != some version || after.imported? != before.imported? then
    return none
  return some { workspace?, settings := scan.files, modules := { modules with importAt := 0 },
                count, libraries }

-- Called under the request lock. Scene pieces and refinements share an import check.
private def CadLive.observe (l : CadLive) (worker run version : Nat) :
    IO (Option CadImports) := do
  let some r ← l.session.running.get | return none
  unless ← l.currentRun r worker run version do return none
  let old? := (← l.observed.get).filter (·.version == version)
  if let some old := old? then
    if old.process == (worker, run) then return old.imports?
  let imports? ← try l.readImports r.eng run version catch _ => pure none
  unless ← l.currentRun r worker run version do return none
  let previous? := old?.bind fun old => old.imports?.map (old.process, ·)
  l.observed.set (some { version, process := (worker, run), imports?, previous? })
  return imports?

/-- Record the imports of the scene the worker just returned. An unknown import
leaves the scene usable but cannot authorize an export across a restart. -/
def CadLive.observeScene (l : CadLive) (worker run version : Nat) : IO Unit :=
  l.session.lock.atomically (m := IO) do
    discard <| l.observe worker run version

/-- Compare two observations of the same version. Call after the session has
confirmed the new scene is current. A missing observation never matches. -/
def CadLive.sameImports (l : CadLive) (oldWorker oldRun worker run version : Nat) : IO Bool :=
  l.session.lock.atomically (m := IO) do
    let some old ← l.observed.get | return false
    if old.version != version then return false
    let key := (oldWorker, oldRun)
    let expected? := if old.process == key then old.imports?
      else (old.previous?.filter (·.1 == key)).map (·.2)
    let some expected := expected? | return false
    let some actual ← l.observe worker run version | return false
    return actual == expected

end Ideil.UI.App
