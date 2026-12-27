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
  /-- The files awaiting confirmation, with the replacement guards and the full request. -/
  prints : IO.Ref (Option (Array Core.Recorded × Cad.Export × Array (System.FilePath × ByteArray)))
  /-- True when the files of an export that are being made are not wanted any more, or when those to
  write must not be begun: the user stopped them, or changed the text. -/
  stopped : IO.Ref Bool

/-- How many picture keys a view keeps in the picture store: the picture shown and the one
before. -/
def CadLive.keptKeys : Nat := 2

end Ideil.UI.App
