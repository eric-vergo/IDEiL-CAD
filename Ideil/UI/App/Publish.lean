/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import Ideil.Project.Document
import Ideil.Project.Trust
import Ideil.UI.State.Doc

/-!
# Exact publication of an editor tab

The shell runs this operation synchronously. No edit can interleave with preparation, dispatch
or completion. An existing tab records a failed attempt even when the file check throws.
-/

namespace Ideil.UI.EditorDoc

open Ideil.Core Ideil.Core.Document

/-- The document to keep after each outcome. Adopt a new path only for a successful save. -/
inductive Publication where
  /-- Published exact bytes and acknowledged the file identity. -/
  | saved (d : EditorDoc)
  /-- A different file appeared. -/
  | conflict (d : EditorDoc) (found : Found)
  /-- Nothing was acknowledged. -/
  | failed (d : EditorDoc) (error : IO.Error)

/-- The tab `d` after its text was written. Its origin has the digest of that text only when the
save counted as one of an own text (`own`, `Project.Trust.writingOwn`): the undo history stays, and
can hold a text of somebody else that was there before. -/
private def published (d : EditorDoc) (t : SavedTab) (id : FileId) (own : Bool) :
    IO Publication := do
  let saved := t.file.saved
  -- the user put the text at this place: workspace trust asks about it from now on
  let place ← placeOfSaved d.doc.path id
  let readAt : Ideil.Core.TextOrigin :=
    if own then originOf place saved.baseline.text.toUTF8 else { place }
  let doc := { d.doc.withFile id with
    existed := true, readAt := some readAt, savedFinalNewline := saved.layout.finalNewline,
    savedCrlf := saved.layout.crlf, leanDiffers := !saved.baseline.inputAgrees t.file.current }
  return .saved (installTab { d with
    doc, overwriteArmed := false, conflictFound := none,
    restored := none, reloadFailed := none, diskNoticed := none, unreadPath := false } t)

/-- Write an exact snapshot with conflict checks. A missing baseline starts a fresh tab only
after success. Check the visible buffer before writing to reject an unpaired edit. `fresh` says that
the user made the document here: workspace trust then knows the file as one that the app wrote
(`Ideil.Project.Trust.writingOwn`). -/
def publish (d : EditorDoc) (recorded : Recorded := d.doc.recorded) (fresh : Bool := false) :
    IO Publication :=
  publicationLock.atomically do
    let x := d.layout
    if x.lines != d.buf.lines || x.finalNewline != d.doc.finalNewline || x.crlf != d.doc.crlf then
      return .failed d (IO.userError "The buffer and its line endings are out of sync")
    let invalid := IO.userError
      "Cannot preserve these line endings. Convert the line endings first."
    let key := d.fileKey
    if let some t := d.savedTab then
      let .ok request := t.freeze | return .failed d invalid
      let pending := t.step (.start request)
      unless t.key == key && pending.serial == t.serial + 1 do
        return .failed d (IO.userError "The tab changed or has a pending save")
      let finish (ok : Bool) := pending.step (.finish key pending.serial ok)
      try
        let write := d.doc.savePending pending key pending.serial recorded
        let text := request.image.baseline.text
        match ← Project.Trust.writingOwn d.doc.path text d.doc.readAt fresh write with
        | .ok (id, own) => return ← published d (finish true) id own
        | .error found => return .conflict (d.installTab (finish false)) found
      catch e => return .failed (d.installTab (finish false)) e
    let .ok image := FileImage.prepare x | return .failed d invalid
    try
      let write := d.doc.saveImage key image recorded
      match ← Project.Trust.writingOwn d.doc.path image.baseline.text d.doc.readAt fresh write with
      | .error found => return .conflict d found
      | .ok (id, own) =>
        let t := SavedTab.load key image.baseline.text x.finalNewline
        return ← published d (t.step (.replace d.buf x.finalNewline x.crlf x.separators)) id own
    catch e => return .failed d e

end Ideil.UI.EditorDoc
