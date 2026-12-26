/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.RunCore
import Ideil.UI.RunTree
import Ideil.UI.RunGit
import Ideil.UI.FileTree

/-!
# Files changed on disk, New File, Save As

An edit made outside IDEiL (another editor, `git checkout`, the integrated terminal) gets to the
open tabs. Thus the Comparator audit and the diff view never certify stale text. This is the rule:

* IDEiL compares each open tab with the disk every `pollMs`, also when the tab is not shown. A tab
  that is not shown must not keep a mark for text that is no longer the text of the file. Also, a
  terminal gets no focus events. The command is `Cmd.checkDisk`, which the shell runs
  (`Ideil.Rt.IO.observe` examines the files). IDEiL also compares at once in these cases:
  * the window gets the focus again;
  * the active tab changes;
  * F5 or "Sidebar: Refresh";
  * before a diff or an audit.
* A text tab can find that its path no longer holds the file that it recorded at the load or last
  save. The record (`Document.recorded`) is the modification time, device, inode and size. It can
  also find a file where it recorded none (it was opened on a missing path, or saw its file go).
  When the tab is unmodified, IDEiL **reloads** it. The cursor and scroll stay where the new text
  allows, the undo history is removed, and the engine runs again.
* A **modified** tab gets the one-line notice
  `<name>: file changed on disk (Revert File to reload)`, one time for each disk change.
  `File: Revert File` reloads it, and removes the changes. Its next save asks (Overwrite, Revert or
  Cancel).
* The path of a tab can lead to another place although the file is the same (a folder was moved, and
  the link to it follows). An unmodified tab then reads its file again, because workspace trust asks
  about the place at which the text was read (`Document.readAt`).
* A tab whose file IDEiL renamed has not read the file under its new path. IDEiL reads it when the
  tab is shown (`reread`). The same bytes as the saved image of the tab acknowledge the file, so a
  new check can start. Other bytes are a change on disk as above.
* A reload can fail (the new file is not UTF-8, is too large, is a folder, and other causes). Then
  the tab keeps its text, which counts as modified, with the notice
  `<name>: the file on disk can no longer be read (<reason>); the tab keeps its text`, one time
  (`failedDoc`, `EditorDoc.reloadFailed`). Its next save asks before it overwrites the file.
* A tab whose file is **gone** (deleted, or moved away) keeps its text, which is now the only copy.
  The tab counts as modified, with the notice `<name>: file deleted on disk (Save writes it again)`.
  Thus nothing says of it that a saved version was checked.

IDEiL does not see a file that another file replaced, if the new file has the same modification time
to the nanosecond. The size and the inode must also be the same.

`decide`, `reloadDoc` and `failedDoc` are pure. `App.checkDisk` examines and reads the files.

This module also has `File: New File` (an untitled tab), and the Save As prompt that the Save of an
untitled tab opens.
-/

namespace Ideil.UI

open Ideil.Core

/-- What a disk check does with one tab. -/
inductive DiskAction where
  /-- Nothing: the file is unchanged, or the tab has none. -/
  | keep
  /-- Read the file again into the tab. -/
  | reload
  /-- Show the "file changed on disk" notice (the tab has unsaved changes). -/
  | notice
  /-- The file is gone: the tab keeps its text as unsaved changes and says so. -/
  | gone
deriving Repr, BEq, Inhabited

namespace RunDisk

/-- IDEiL compares each open tab with the disk at this interval (ms) when the app runs (the default
of `Shell.diskPollMs`). -/
def pollMs : Nat := 2000

/-- What to do with tab `d` when its path now holds `now` (`Ideil.Rt.IO.observe`).

* `force` (Revert File) also reloads a modified tab.
* A file that is gone is `gone` one time, for a modified tab and for an unmodified tab.
* A file found where the tab recorded none is a change like any other.
* An untitled tab, a tab that is not text, and a tab that never loaded its file are kept. -/
def decide (d : EditorDoc) (now : Found) (force : Bool := false) : DiskAction :=
  if d.kind != .text || d.isUntitled || d.doc.loadError.isSome then .keep else
  match now, d.doc.recorded with
  | .absent, .absent => .keep
  -- gone since it was loaded or saved (said once: the tab then records no file)
  | .absent, .file _ => .gone
  | .file id, r | .other id, r =>
    let known := match now, r with
      | .file _, .file st => st.matches id
      | _, _ => false
    if force then .reload
    else if known then .keep
    else if d.doc.dirty then (if d.diskNoticed == some id.mtime then .keep else .notice)
    else .reload

/-- What a read of the file at the new path of tab `d` gives, when the read found the text `raw` at
the place `readAt?`:

* the same bytes as the saved image of the tab: the tab with that image acknowledged. Its text, its
  unsaved changes and its undo history stay. An unmodified tab records the place
  (`TextOrigin.taken`). A modified tab keeps the place that it recorded, because its text is not
  that of the file;
* other bytes: an external change. An unmodified tab reloads (`none`). A modified tab keeps its text
  and records no file, so its next save asks, and it shows the notice of `noticeText`. -/
def reread (d : EditorDoc) (now : Found) (raw : String) (readAt? : Option Ideil.Core.TextOrigin) :
    Option (EditorDoc × Bool) :=
  match d.savedTab.bind (·.reread raw) with
  | some t =>
    let d := { d.installTab t with unreadPath := false }
    let readAt := if d.doc.dirty then d.doc.readAt else
      Ideil.Core.TextOrigin.taken d.doc.readAt readAt?
    some ({ d with doc := { d.doc with readAt } }, false)
  | none =>
    if !d.doc.dirty then none else
    let seen := match now with | .file id | .other id => some id.mtime | .absent => none
    some ({ d with unreadPath := false, diskNoticed := seen, doc := d.doc.withRecorded .absent },
      true)

/-- The status notice for a modified tab `d` whose file changed on disk. -/
def noticeText (d : EditorDoc) : String :=
  s!"{d.tabName}: file changed on disk (Revert File to reload)"

/-- The status notice for tab `d` whose file is gone. -/
def goneText (d : EditorDoc) : String :=
  s!"{d.tabName}: file deleted on disk (Save writes it again)"

/-- Tab `d` after its file went away. Its text is the only copy, so it has unsaved changes until a
save writes the file again. It records no file (`Recorded.absent`). Thus a file that comes into view
there later is a change, and the next save asks about it. -/
def goneDoc (d : EditorDoc) : EditorDoc :=
  let d := d.detachFile
  { d with doc := { d.doc with dirty := true }.withRecorded .absent, savedLines := none,
           diskNoticed := none, overwriteArmed := false, conflictFound := none }

/-- The status notice for tab `d` whose file changed on disk into something that IDEiL cannot read,
for the reason `why`. -/
def failedText (d : EditorDoc) (why : String) : String :=
  s!"{d.tabName}: the file on disk can no longer be read ({why}); the tab keeps its text"

/-- Tab `d` after a read of its changed file (found as `now`) failed, for the reason `why`.

* It keeps its text, which is no longer the text of the file, so it counts as modified.
* It keeps what it recorded of the old file. Thus its next save finds another file there, and asks
  before it overwrites it.
* The notice shows one time for this change of the disk (`diskNoticed`). -/
def failedDoc (d : EditorDoc) (now : Found) (why : String) : EditorDoc :=
  let t := match now with | .file id | .other id => some id.mtime | .absent => none
  let d := d.detachFile
  { d with doc := { d.doc with dirty := true }, savedLines := none, diskNoticed := t,
           reloadFailed := some why, overwriteArmed := false, conflictFound := none }

/-- Tab `d` with the text that was read from disk (`doc`, `buf`). The cursor and the first shown
line stay where the new text allows. A cursor that comes into a closed row stands for the row
(`EditorDoc.stand`). The undo history (of the old text) is removed. IDEiL asks for
the git hunks again. -/
def reloadDoc (d : EditorDoc) (doc : Document) (buf : Buffer) : EditorDoc :=
  let b := buf.setCursor (buf.clamp d.buf.cur)
  let t := d.detachFile.withText b
  let t := { t with looseEnds := none }
  { t with doc := { doc with displayName := d.doc.displayName }, undo := {},
           anchor := none, scrollLine := min d.scrollLine (b.lineCount - min b.lineCount 1),
           scrollSub := if d.scrollLine + 1 < b.lineCount then d.scrollSub else 0,
           overwriteArmed := false, conflictFound := none,
           diskNoticed := none, reloadFailed := none,
           gitHunks := none, abbrev? := none, declFresh := none }.asLoaded.stand

/-! ### File ▸ New File -/

/-- `untitled-N.lean`, with the smallest `N ≥ 1` that no open tab uses. -/
def untitledName (s : State) : String := Id.run do
  let mut k := 1
  for _ in [0:s.allDocs.size + 1] do  -- both editor groups
    if s.allDocs.any (·.doc.path.toString == s!"untitled-{k}.lean") then k := k + 1 else break
  return s!"untitled-{k}.lean"

/-- A new empty tab, modified, in Lean mode. IDEiL writes nothing until Save names it. -/
def newFile (s : State) : State × Array Cmd :=
  let name := untitledName s
  let d : EditorDoc := { doc := { path := name, dirty := true }, untitled := true }
  let s := s.openDoc d
  (s.withMessage s!"New file {name}: Save asks where to write it", #[.docSwitched])

/-- The title of the Save As prompt for the untitled tab `name`. -/
def saveAsPrompt (name : String) : String :=
  s!"Save {name} as (a path; Enter saves, Esc cancels)"

/-- The path that a Save As answer names. Relative paths are under the workspace root, or otherwise
under the directory in which IDEiL started. When there is no extension, IDEiL adds `.lean`. -/
def saveAsPath (s : State) (answer : String) : System.FilePath :=
  let a := answer.trimAscii.toString
  let a := if (a : System.FilePath).extension.isNone then a ++ ".lean" else a
  let p : System.FilePath := a
  if p.isAbsolute then p
  else if s.tree.root.toString.isEmpty then s.absPath p else s.tree.root / p

/-- The Save of an untitled tab. IDEiL asks for the path, and then saves the tab there
(`Cmd.saveAs`). IDEiL never replaces anything at that path without a question. When a file is there
(or comes into view before the write), the shell asks `replaceDialog`. The tab keeps its untitled
name until a write succeeds. -/
def saveUntitled (s : State) : State × Array Cmd :=
  match s.pickAccepted? with
  | none =>
    ((s.openQuickPick (.input (saveAsPrompt s.cur.tabName) fun _ => some .save)).withInputRow
      "[Save]", #[])
  | some ans =>
    let s := { s with pickAccepted? := none }
    -- an empty answer cancels, and a pending close of the tab with it
    if ans.trimAscii.isEmpty then
      ({ s.clearCloseAfterSave with message := "Save cancelled: empty path" }, #[]) else
    let p := saveAsPath s ans
    if s.allDocs.any (fun d => s.absPath d.doc.path == p) then  -- in either editor group
      s.say s!"{p} is open in another tab"
    else (s, #[.saveAs p .absent])

/-- The active untitled tab, named `p` by a Save As that wrote it. It is no longer untitled, and
records no file yet (the save of the shell gives it the file that it wrote). Its language comes from
its new name. -/
def adoptPath (s : State) (p : System.FilePath) : State :=
  let s := s.modifyDoc fun d =>
    let d := d.withPath p p.toString
    { d with untitled := false, doc := { d.doc with existed := false }.withRecorded .absent }
  s.modifyDoc fun d => let d' := d.withLang; { d' with hl := d'.hl.reset d'.lang }

/-- The question of a Save As onto `p`, where the file `found` is (as the save panel of macOS asks
it): `[Replace] [Cancel]`, with Cancel selected. -/
def replaceDialog (p : System.FilePath) (found : Found) : Dialog :=
  let name := p.fileName.getD p.toString
  { title := "Save As",
    body := #[s!"“{name}” already exists. Do you want to replace it?",
      "Replacing it will overwrite its current contents."],
    buttons := #[("Replace", .saveAsReplace p found), ("Cancel", .cancel)], sel := 1 }

/-- `Revert File`, `New File` and the Save of an untitled tab. The value is `none` for the other
commands, and for the Save of a tab that has a file. -/
def handle (c : Command) (s : State) : Option (State × Array Cmd) :=
  match c, s with
  | .newFile, s => some (newFile s)
  | .save, s => if s.cur.untitled then some (saveUntitled s) else none
  | .revertFile, s =>
    if s.cur.kind != .text || !s.doc.existed then
      some (s.say "Revert File: this tab has no file on disk")
    else some (s, #[.checkDisk false true])
  | _, _ => none

/-- True if IDEiL compares the open tabs with the disk before the command (`Command.run`). -/
def wantsCheck : Command → Bool
  | .refreshTree | .gitRefresh | .gitDiffHead | .compareWith | .comparatorAudit => true
  | _ => false

end RunDisk

end Ideil.UI
