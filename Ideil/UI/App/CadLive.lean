/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Project.CadWorker

/-!
# The shell's side of an open CAD view

For each open CAD view (`Ideil.UI.RunCad`) the shell holds a `CadLive`: the session of the
document's CAD worker (`Ideil.Project.CadWorker.Session`), the version of the text that the session
has, and the keys of the pictures that the view put in the picture store. `Ideil.UI.App.Cad` keeps
them in step with the views.
-/

namespace Ideil.UI.App

/-- Opens the session of a document's CAD worker: the document, the view's version and its text. -/
abbrev CadOpener :=
  System.FilePath → Nat → String → IO Ideil.Project.CadWorker.Session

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
  /-- The keys of the pictures that this view put in the picture store, newest last, at most
  `keptKeys`: the picture store keeps them. -/
  keys : IO.Ref (Array String)

/-- How many picture keys a view keeps in the picture store: the picture shown and the one before. -/
def CadLive.keptKeys : Nat := 2

end Ideil.UI.App
