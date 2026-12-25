/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.UI.Session
import Ideil.UI.BackupText
import Ideil.UI.RunEol
import Ideil.UI.FileTree

/-!
# The restore of unsaved buffers, and a quit without the save prompt

The reducer side of hot exit, as the `files.hotExit` default (`onExit`) of VS Code has it:

* The shell keeps a recovery copy of each unsaved buffer (`Ideil.Project.Recovery`). These are
  files, File ▸ New File tabs that were never saved, and the input line of the scratchpad.
* A quit keeps the copies, instead of a question about the save.
* The next start (or an Open Folder of that root) brings each copy back.

**Restore** (`State.applyBackups`) uses the copies of the workspace root, each with its file as it
is on disk now (`RestoreItem`):

* A copy of a file whose tab is open (the session opened it again) becomes the text of that tab.
* Otherwise, a tab opens at the place (group, index) of the copy. It shows the file as it is on
  disk, or an empty tab of that path when the file is gone. An untitled copy opens an untitled tab
  of its name.
* One undo step restores the lines, boundaries, hidden newline and insertion preference together.
  A copy without view metadata uses the tab's EOF convention when its text permits it.
* The notice of the tab (`EditorDoc.restored`, `restoreNotice`) tells when the copy was written. It
  also tells if the file changed on disk after that, or is gone.
* If the file changed on disk, the tab keeps the text of the copy. It also keeps the modification
  time of the file when the copy was made. Thus a save asks before it overwrites the newer file, as
  VS Code reports the conflict on save. If the file is gone, a save writes it again.
* An open tab with changes of its own keeps them. A tab with the saved bytes can take a copy,
  even when Lean reads a lone carriage return differently from the editor.
* The bytes of a restored file are compared against the actual disk read. The copy does not
  establish a saved baseline.
* The copy of the scratchpad fills its input line when that line is empty.

The restored copies go to the shell (`restoredCopies`), which manages them from then on. A save, a
revert, a close of the tab, or a quit that discards removes them.

**Quit** (`State.quitAsks`, `State.quitCommand` in `Ideil/UI/RunCore.lean`):

* When IDEiL can write copies (`backupsOn`, which the shell keeps current), a quit asks only in two
  cases. The setting `askToSaveOnQuit` is on, or a command runs in the terminal. Otherwise, it quits
  and keeps the copies (`quitKeeps`).
* The shell then writes the copy of each unsaved buffer, waits for the writes, and reads each copy
  back. A tab whose current text is in no such copy stops the quit. The causes are a failed write, a
  name that cannot name a copy, a text that is too large, or an unread file. The quit dialog names
  those tabs (`State.uncopiedQuit`, and `quitKeeping` of the shell).
* When IDEiL cannot write copies (no recovery folder, `IDEIL_RECOVERY=off`, a folder that IDEiL
  cannot write), the quit asks about the unsaved buffers.

Thus unsaved text is never lost without a word. The close button of the window and a quit request
from the system quit in the same way, without the question of the setting (`closeRequestQuit`). The
system also sends such a request (`Event.closeRequest`) at log-out and restart. A close of one tab
with unsaved changes still asks.
-/

namespace Ideil.UI

open Ideil.Core

namespace State

/-- The notice of the restored tab: when its copy was written, and what occurred to the file after
that. -/
def restoreNotice (it : RestoreItem) : String :=
  let b := it.backup
  let base := match b.kind with
    | .file => s!"Restored unsaved changes from {it.stamp}"
    | _ => s!"Restored unsaved text from {it.stamp}"
  let disk := if b.kind != .file then "" else
    match it.disk, it.diskMtime with
    | none, none => "; the file is no longer on disk (a save writes it again)"
    | none, some _ =>
      "; the file on disk can no longer be read as text (a save asks before overwriting it)"
    | _, m =>
      if m != b.mtime then "; the file changed on disk since (a save asks before overwriting it)"
      else ""
  let temp := if it.temp then " (the copy was in the temporary folder)" else ""
  base ++ disk ++ temp

/-- True if `d` is a tab into which the copy `b` restores. Such a tab is the tab of the path of a
file, or an untitled tab of its name. -/
def restoreTarget (s : State) (b : Backup) (d : EditorDoc) : Bool :=
  match b.kind with
  | .file => d.kind == .text && !d.untitled && (s.absPath d.doc.path).toString == b.path
  | .untitled => d.untitled && d.doc.path.toString == b.path
  | .scratch => false

/-- The tab that a copy opens when no tab shows it. This is the file as it is on disk now, or an
untitled tab of the name of the copy. When the file is gone, the tab is empty, with that path.

A file that is on disk but is no longer text (`disk` none, `diskMtime` some) gives an empty tab.
That tab knows that the file exists, and has no modification time of it. Thus a save always asks
before it overwrites the file (`EditorDoc.publish` reports a conflict: Overwrite, Revert or
Cancel). -/
def restoreFresh (s : State) (it : RestoreItem) : EditorDoc :=
  let b := it.backup
  match b.kind with
  | .file =>
    let displayName := Document.relativeName s.tree.cwd b.path
    match it.disk with
    | some t =>
      let x := Document.decode t
      ({ buf := x.buf, doc := { x.doc b.path displayName with
                                mtime := it.diskMtime, readAt := it.diskAt } } :
        EditorDoc).readText t |>.withLang
    | none =>
      ({ doc := { path := b.path, displayName, existed := it.diskMtime.isSome } } :
        EditorDoc).withLang
  | _ => ({ doc := { path := b.path }, untitled := true } : EditorDoc).withLang

/-- `d` in the focused group at index `i` (at most its size). It becomes the active tab. A lone
Welcome tab, or a lone blank untitled placeholder, gives its place. -/
def insertTabAt (s : State) (i : Nat) (d : EditorDoc) : State :=
  if s.docs.size == 1 && (s.cur.kind == .welcome || (s.cur.isBlank && !s.cur.doc.dirty)) then
    { s with docs := #[d], active := 0 }
  else
    let i := min i s.docs.size
    { s with docs := s.docs.insertIdxIfInBounds i d, active := i }

/-- True if a tab that shows the file of the copy did not load it (a start argument that is no
longer text). The copy is not applied to it, because that tab can never be saved. -/
def restoreBlocked (s : State) (b : Backup) : Bool :=
  s.allDocs.any fun d => s.restoreTarget b d && d.doc.loadError.isSome

/-- Restores one copy into a tab (see the module doc). The value is `true` when the tab now holds
the text of the copy as a change to save (`EditorDoc.holdsChange`): a copy with the lines, the final
newline and the end-of-line sequence of the file restores nothing. Never restores into a tab that
did not load its file (`restoreBlocked`), nor into a tab that holds a change already. When the text
of the copy cannot go into the tab, nothing changes and the value is `false`, so the copy is kept. A
tab that is unsaved only because Lean reads its file as a different text holds no change, and takes
the copy.

The tab records the place of the text of the copy (`Backup.readAt?`), because workspace trust asks
about it. When that is not the place of the text before, the undo history is removed: an undo would
bring that text back with the place of the other one. When only the digests differ, the tab gets
none (`TextOrigin.taken`). -/
def restoreTab (s : State) (it : RestoreItem) : State × Bool :=
  let b := it.backup
  let p := s.restoreTarget b
  if s.restoreBlocked b || s.allDocs.any fun d => p d && d.holdsChange then (s, false) else
  let s0 := s
  let s := (s.toGroupWith p).1
  let s := match s.docs.findIdx? p with
    | some i => { s with active := i }
    | none =>
      let s := if s.isSplit && b.group != s.activeGroup then (s.focusGroup b.group).1 else s
      s.insertTabAt b.index (s.restoreFresh it)
  let x := Document.decodeLayout b.text ((b.view.map (·.1)).getD s.doc.finalNewline)
  let x := { x with crlf := (b.view.map (·.2)).getD (Document.copyCrlf b.text s.doc.crlf) }
  let nb := Buffer.ofLines x.lines
  match s.tryEdit (fun _ => nb.setCursor (nb.clamp ⟨b.line, b.col⟩)) .other
    (some [replaceEnds s.cur x]) with
  | .error _ => (s0, false)
  | .ok (s, _) =>
  if !s.cur.holdsChange then (s, false) else
  -- a file changed on disk since: the notice says so already, the disk check need not again
  let noticed := if b.kind == .file && it.diskMtime != b.mtime then it.diskMtime else none
  let readAt := b.readAt? it.diskMtime it.diskAt
  let s := s.modifyDoc fun d =>
    let here := d.doc.readAt.map (·.place) == readAt.map (·.place)
    { d with restored := some (restoreNotice it),
             undo := if here then d.undo.breakGroup else {},
             diskNoticed := noticed.orElse fun _ => d.diskNoticed,
             doc := { d.doc with readAt := if here then TextOrigin.taken d.doc.readAt readAt
                                   else readAt,
                                 mtime := if b.kind == .file && it.disk.isSome then b.mtime
                                   else d.doc.mtime } }
  (s, true)

/-- The message of a start. It has these parts:

* the number `n` of restored buffers, and how many of them (`foreign`) came from copies of another
  computer, which stay where they are;
* the refused copies `bad` (`name: reason`);
* the copies of the files `kept` that were kept but not restored (their tabs did not load the file);
* the notice `act` of the active tab. -/
def restoredMessage (n : Nat) (bad : Array String) (act : Option String)
    (kept : Array String := #[]) (foreign : Nat := 0) : String :=
  let parts := (if n == 0 then #[] else
      #[s!"Restored {n} unsaved buffer{if n == 1 then "" else "s"} from recovery copies"]) ++
    (if foreign == 0 then #[] else if foreign == 1 then
      #[s!"{foreign} of them is another computer's copy, which stays in the recovery folder until \
        IDEiL on that computer removes it"]
    else
      #[s!"{foreign} of them are another computer's copies, which stay in the recovery folder \
        until IDEiL on that computer removes them"]) ++
    (act.map fun a => #[a]).getD #[] ++
    (if kept.isEmpty then #[] else
      #[s!"the recovery cop{if kept.size == 1 then "y" else "ies"} of \
        {", ".intercalate kept.toList} {if kept.size == 1 then "is" else "are"} kept, not \
        restored: the file cannot be read as text now (it comes back when the file reads again \
        or is gone)"]) ++
    (if bad.isEmpty then #[] else
      #[s!"{bad.size} recovery cop{if bad.size == 1 then "y" else "ies"} could not be read \
        and {if bad.size == 1 then "was" else "were"} set aside as .bad ({bad[0]!}" ++
        (if bad.size > 1 then ", …)" else ")")])
  "; ".intercalate parts.toList

/-- Restores the copies `items`, and reports the refused copies `bad` (see the module doc). The
active tab stays active when it is still open. The copies of the scratchpad come last. A copy of
another computer (`RestoreItem.foreign`) is restored but not taken over (`restoredCopies`), so
nothing on this computer removes it, and the message says so once. -/
def applyBackups (s : State) (items : Array RestoreItem) (bad : Array String) : State :=
  let actPath := s.cur.doc.path
  let actKind := s.cur.kind
  let tabs := (items.filter (·.backup.kind != .scratch)).qsort fun a b =>
    a.backup.group < b.backup.group ||
      (a.backup.group == b.backup.group && a.backup.index < b.backup.index)
  -- a copy whose file's tab failed to load is kept and named, never applied (`restoreBlocked`)
  let kept := (tabs.filter fun it => s.restoreBlocked it.backup).map fun it =>
    (System.FilePath.mk it.backup.path).fileName.getD it.backup.path
  -- another computer's copy is restored, not taken over: no removal of this computer reaches it
  let take (copies : Array String) (it : RestoreItem) :=
    if it.foreign then copies else copies.push it.copy
  let (s, n, copies, first?, foreignTabs) := tabs.foldl (init := (s, 0, #[], none, 0))
    fun (s, n, copies, first?, f) it =>
      let (s', ok) := s.restoreTab it
      if ok then
        (s', n + 1, take copies it, first?.orElse (fun _ => some s'.cur.doc.path),
          if it.foreign then f + 1 else f)
      else (s', n, copies, first?, f)
  -- the scratchpad's unsent input
  let (s, n, copies, foreignInput) := match items.find? (·.backup.kind == .scratch) with
    | some it =>
      if !s.scratch.input.isEmpty || it.backup.text.isEmpty then (s, n, copies, 0) else
      let row : ScratchRow :=
        { text := s!"Restored the unsent input from {it.stamp}", kind := .info }
      ({ s with scratch := { (s.scratch.setInput it.backup.text) with
                             rows := s.scratch.rows.push row } }, n + 1, take copies it,
        if it.foreign then 1 else 0)
    | none => (s, n, copies, 0)
  -- the tab that was active, else the first one restored
  let back (q : System.FilePath) (k : DocKind) : State :=
    let same (d : EditorDoc) := d.doc.path == q && d.kind == k
    let s := (s.toGroupWith same).1
    match s.docs.findIdx? same with
    | some i => { s with active := i }
    | none => s
  let s := if s.allDocs.any fun d => d.doc.path == actPath && d.kind == actKind then
      back actPath actKind
    else match first? with
      | some q => back q .text
      | none => s
  let s := { s with restoredCopies := s.restoredCopies ++ copies }
  let foreign := min n (foreignTabs + foreignInput)
  let msg := restoredMessage n bad (s.cur.restored.filter fun _ => s.cur.doc.dirty) kept foreign
  if msg.isEmpty then s else s.addMessage msg

/-- `AppMsg.backupsLoaded`: restores the copies of the current root (`applyBackups`). An answer for
another root is removed. -/
def backupsLoadedMsg (s : State) (root : System.FilePath) (items : Array RestoreItem)
    (bad : Array String) : State × Array Cmd :=
  if Path.normPath root != Path.normPath s.tree.root then (s, #[]) else
  if items.isEmpty && bad.isEmpty then (s, #[]) else
  (s.applyBackups items bad, #[.docSwitched, .docChanged, .redraw])

/-! ## Quit -/

/-- `Event.closeRequest`: the close button of the window, or a quit request from the system (also at
log-out or restart).

* When IDEiL can write copies, it quits and keeps them, without the question of the setting. The
  shell still asks about tabs that got no copy (`uncopiedQuit`).
* Otherwise, it is the quit key (`Ctrl-Q`, which asks when there are unsaved buffers). Then the
  value is `none`. -/
def closeRequestQuit (s : State) : Option (State × Array Cmd) :=
  if s.backupsOn then
    some ({ s with quitKeeps := true, quitUncopiedAsked := false, quitNamed := {},
                   quitRemoveTold := false, mode := .normal,
                   overlay := none }, #[.quit])
  else none

/-- True if a quit question is open: a dialog in `Mode.confirmQuit` (the quit dialog, the
no-recovery-copy dialog, the input's dialog, the dialog of copies that could not be removed). No
quit request answers it: the quit key, the menu's Quit, the close button and a quit request of the
system are ignored while it is open, and only its own buttons and their keys answer it. -/
def quitDialogOpen (s : State) : Bool :=
  s.mode == .confirmQuit && s.dialog?.isSome

/-- What a close request does to an open dialog before the quit key runs: any dialog other than a
quit question (the trust prompt, a question about a delete or a tab close) closes without an
answer, as a menu command closes it. A quit question never gets here (`quitDialogOpen`). -/
def closeRequestDialog (s : State) : State :=
  match s.dialog? with
  | some d =>
    if (d.keyButton? (.ctrl 'q')).isSome then s
    else { s with overlay := none, mode := .normal, message := "" }
  | none => s

end State

end Ideil.UI
