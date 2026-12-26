/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.Project.Document
import Ideil.Project.Recovery
import Ideil.Rt.TestHooks
import Ideil.Rt.SharedRuntime
import Ideil.UI.App.Shell
import Ideil.UI.RunDisk
import Ideil.UI.FileTree
import Ideil.UI.App.ImageStore
import Ideil.UI.ImageManifest
import Ideil.UI.RunDialog

/-!
# Shell file work

What the shell does with files outside the reducer:

* the crash-recovery copies (`syncRecovery`, `clearRecovery`, `dropRecoveryOf`).
  `Ideil.Project.Recovery` gives where they are;
* the bytes that a save writes (`diskText`, `docDiskText`);
* the message for a file that opens (`openMessage`);
* the image probe that fills in an image tab from a task (`readImage`, `probeImage`,
  `syncImageProbes`), and the check of its file on disk (`pollImages`);
* the check of the open tabs against their files on disk (`checkDisk`);
* `sameOpenFile`, a tab that holds the same file under a different spelling;
* `openUrl`, which gives a URL to the handler of the system.
-/

namespace Ideil.UI

open Ideil.Core Ideil.Term

/-- Open a tab without inferring a saved image from a missing or failed read. -/
def readEditorDoc (path : System.FilePath) : IO EditorDoc := do
  match ← Document.loadExact path with
  | .read doc buf raw => return ({ doc, buf } : EditorDoc).readText raw
  | .absent doc | .failed doc => return { doc }

/-! ### Recovery copies, written by a task

Each unsaved buffer has a recovery copy (`Ideil.Project.Recovery`, in the format of
`Ideil.UI.Backup`). The unsaved buffers are these (`wantedCopies`):

* the tab of a file;
* a File ▸ New File tab that was never saved;
* the input line of the scratchpad.

A copy is written `recoveryMs` (1 s) after the last change of an unsaved buffer. If changes
continue, it is written at most `recoveryMaxMs` (3 s) after the first change that is not copied yet.
A copy is written again only when its source changed (`WantedCopy.sig`).

The writes never run on the main thread. Each write is a task (`writeCopyLater`) that serializes the
buffer and writes the copy durably (`Recovery.write`). The copy gets a temporary name, is flushed to
the disk, and is renamed into place. The writes make one chain (`recoveryWrites`), and each write
starts when the write before it ended. Thus copies land in the order that they were made. Each
removal of a copy, and the read of File ▸ Restore from Recovery Copy, first waits for the chain
(`waitRecoveryWrites`). Thus a write never lands after the removal of its copy. A quit also waits
for the chain.

Each write reads its copy back and records how it ended (`copyOutcomes`, `copyReports`). A quit that
keeps the unsaved buffers does not ask about the tabs whose current text is in such a copy. It asks
about each other unsaved item (`quitEntries`, `quitChecked`). The message line tells about a failed
write one time, and `State.backupsOn` is false until a write succeeds (`noteCopyResults`). The
message line names a tab that can have no copy one time (`warnUncopiable`). -/

/-- Render the physical text for inspection. Publication separately checks round-trip safety. -/
def docDiskText (d : EditorDoc) : String :=
  let x := d.layout
  Separators.render "" x.lines.toList x.separators.values.toList

/-- Above this many lines a tab's text for the terminal's crash handler is serialized in a task,
not in the frame. -/
def recoveryTaskLines : Nat := 10000

/-- The last write of a recovery copy that still runs in a task, if there is one (the end of the
chain). -/
initialize recoveryWrites : IO.Ref (Option (Task (Except IO.Error Unit))) ← IO.mkRef none

/-- Waits until each recovery copy given to a task is written. -/
def waitRecoveryWrites : IO Unit := do
  if let some t ← recoveryWrites.get then
    discard <| IO.wait t
    recoveryWrites.set none

/-- The source of the text of a copy: the buffer of a tab (serialized by the task that writes the
copy), or a text. -/
inductive CopySource where
  /-- A tab's lines, its line endings and final newline. -/
  | buffer (buf : Buffer) (crlf finalNewline : Bool)
  /-- A tab with exact physical boundaries. -/
  | layout (x : Document.Layout)
  /-- A text (the scratchpad's input). -/
  | text (t : String)

/-- Validate a recovery image before it can qualify as a durable copy. -/
def CopySource.payload : CopySource → Option String
  | .layout x => x.payload.toOption
  | .buffer buf crlf nl => some (Document.encode buf nl crlf)
  | .text t => some t

/-- A copy that must exist now. It has the place where it is kept and its header (the text comes
from `src`). It also has what it is written from (`sig`: the text version and place of the tab, or
the hash of the input). -/
structure WantedCopy where
  /-- Where the copy is kept. -/
  path : System.FilePath
  /-- The header (`Backup.text` empty). -/
  head : Backup
  /-- The text's source. -/
  src : CopySource
  /-- What the copy is written from. -/
  sig : CopyVersion
  /-- The unsaved item the copy keeps, for the quit (`QuitRule.Item`). -/
  item : QuitRule.Item

/-- How one copy write ended. -/
inductive CopyResult where
  /-- Written durably and read back the same (`Recovery.writeChecked`). -/
  | written
  /-- Not written: the text is over `Backup.maxTextBytes` bytes. -/
  | tooLarge
  /-- The write or its read-back failed, for the reason given (the folder cannot be written, the
  disk is full). -/
  | failed (why : String)
deriving BEq, Inhabited, Repr

/-- The reason for a result other than `written`, as a message says it. -/
def CopyResult.why : CopyResult → String
  | .written => ""
  | .tooLarge => s!"larger than a recovery copy can hold ({Backup.maxTextBytes / 1048576} MiB)"
  | .failed why => why

/-- How the last finished write of each copy ended, by the path of the copy: what it was written
from (`WantedCopy.sig`) and the result. The tasks that write the copies set it, and the quit reads
it (`uncopied`). -/
initialize copyOutcomes : IO.Ref (Std.HashMap String (CopyVersion × CopyResult)) ← IO.mkRef {}

/-- The results of the copy writes that ended after the shell last looked (`noteCopyResults`). Each
has the name of the tab (`""`: the input of the scratchpad) and the result, in the order that the
writes ended. -/
initialize copyReports : IO.Ref (Array (String × CopyResult)) ← IO.mkRef #[]

/-- The copies whose removal failed and that are still there, each with the name of what it kept
(`removeCopy`). A quit tries them again and tells the user about each that stays
(`State.removeFailedQuit`). -/
initialize removeFailures : IO.Ref (Array (System.FilePath × String)) ← IO.mkRef #[]

/-- The name of what each copy written in this session keeps (the tab's name, or
`State.scratchInputName`), by the path of the copy, for `removeFailures`. -/
initialize copyNames : IO.Ref (Std.HashMap String String) ← IO.mkRef {}

/-- The name of what the copy `p` keeps: the name it was written under in this session
(`copyNames`), else the readable part of its file name (after the hash and the `-`). -/
def copyLabel (p : System.FilePath) : IO String := do
  if let some n := (← copyNames.get)[p.toString]? then return n
  let f := p.fileName.getD p.toString
  return ((f.splitOn "-").drop 1 |> "-".intercalate) |>.trimAscii.toString

/-- Removes the copy `p` (through this instance's folder held open when it is there,
`Recovery.removeCopyFile`). True when it is gone, or when it is a copy of another computer
(`Recovery.foreignCopy`), which this computer never removes: it stays, and is no failure. The
folder of another instance of this computer (one that ended, whose copy this one restored) goes too
once it is empty. A copy that is still there afterwards (the folder cannot be changed, a disk error)
is recorded in `removeFailures` under the name of what it kept (`copyLabel`); one that is gone is
taken out of that list. Every removal goes through `Recovery.ours?`. -/
def removeCopy (p : System.FilePath) : IO Bool := do
  if ← Ideil.Project.Recovery.foreignCopy p then return true
  try Ideil.Project.Recovery.removeCopyFile p catch _ => pure ()
  if ← Ideil.Rt.IO.fileExists p then
    let name ← copyLabel p
    removeFailures.modify fun fs => if fs.any (·.1 == p) then fs else fs.push (p, name)
    return false
  removeFailures.modify (·.filter (·.1 != p))
  -- the folder of an instance that ended goes with its last copy (only an empty folder is removed,
  -- and only one this computer may change: `Recovery.ours?`)
  if let some up := p.parent then
    if (Ideil.Project.Recovery.Instance.ofName? (up.fileName.getD "")).isSome &&
        (← Ideil.Project.Recovery.dir) != some up then
      if let some o ← Ideil.Project.Recovery.ours? up then
        try o.removeDir catch _ => pure ()
  return true

/-- Writes the copy `w` (of the tab named `name`, `""` for none) in a task, after the writes before
it. It records how the write ended (`copyOutcomes` by the path of the copy, `copyReports` by
`name`). The result is one of these:

* written, with this instance as its `writer`, and read back (`Recovery.writeChecked`);
* a text over `Backup.maxTextBytes` bytes, not written;
* the failure. -/
def writeCopyLater (w : WantedCopy) (name : String := "") : IO Unit := do
  -- the task holds only the text it writes (what it holds is made shareable between threads when
  -- the task starts, a pass over all of it), and serializes it itself (`lazyPure`)
  let (p, head, src, sig) := (w.path, w.head, w.src, w.sig)
  copyNames.modify (·.insert p.toString
    (if head.kind == .scratch then State.scratchInputName else name))
  let act : IO Unit := do
    let r ← try
        let some text ← IO.lazyPure fun _ => src.payload
          | throw (IO.userError "Cannot preserve the line endings in the recovery copy")
        if text.utf8ByteSize > Backup.maxTextBytes then pure CopyResult.tooLarge else
        let time ← Ideil.Project.Recovery.nowSeconds
        let writer := (← Ideil.Project.Recovery.self).name
        Ideil.Project.Recovery.writeChecked p ({ head with text, time, writer }).encode.toUTF8
        pure .written
      catch e => pure (.failed (toString e))
    copyOutcomes.modify (·.insert p.toString (sig, r))
    copyReports.modify (·.push (name, r))
    -- a copy written again is wanted: it is no longer one whose removal failed
    if r == .written then removeFailures.modify (·.filter (·.1 != p))
  let t ← match ← recoveryWrites.get with
    | some prev => IO.bindTask prev fun _ => IO.asTask act
    | none => IO.asTask act
  recoveryWrites.set (some t)

/-- Writes the recovery copy `p` of tab `d` (its header `head`) in a task (`writeCopyLater`). -/
def writeRecoveryLater (p : System.FilePath) (d : EditorDoc) (head : Backup := { kind := .file }) :
    IO Unit :=
  writeCopyLater { path := p, src := .layout d.layout, sig := .direct, item := .tab p.toString,
                   head := { head with view := some (d.doc.finalNewline, d.doc.crlf) } }

/-- The copies of earlier sessions whose text a tab took (File ▸ Restore from Recovery Copy,
`noteTakenCopy`): a save of their file removes them (`dropRecoveryOf`). A copy that the command read
and the tab did not take, for example because it would lose unsaved changes (`State.restoreLoses`),
is not one of them. No other copy of another instance is removed by a save, so a copy that an
instance which ended left of a file that this one saves stays for the next start, which offers
it. -/
initialize toldCopies : IO.Ref (Array System.FilePath) ← IO.mkRef #[]

/-- The copies of earlier sessions that the message of an opened file named (`openMessage`). Nobody
answered that message, so a save removes such a copy only when the file then has its text
(`dropRecoveryOf`). -/
initialize namedCopies : IO.Ref (Array System.FilePath) ← IO.mkRef #[]

/-- The copy that Restore from Recovery Copy read last, with the file it is of. It becomes one of
`toldCopies` when the tab has its text (`noteTakenCopy`). -/
initialize readCopyOf : IO.Ref (Option (System.FilePath × System.FilePath)) ← IO.mkRef none

/-- After the event `e` with the text of a recovery copy: when the tab has that text now
(`State.holdsCopy`), a save of the file can remove the copy (`toldCopies`). When the tab did not
take it, for whatever reason, the copy stays. -/
def noteTakenCopy (st : State) (e : Event) : IO Unit := do
  let .app (.recoveryImage p b) := e | return
  let some (file, copy) ← readCopyOf.get | return
  if file != p then return
  readCopyOf.set none
  if st.holdsCopy p b then
    toldCopies.modify fun cs => if cs.contains copy then cs else cs.push copy

/-- After `p` was saved with the text `text`, its recovery copy is removed: this instance's copy of
it, and each copy of an earlier session of that file whose text a tab took (`toldCopies`), or that
was named when the file was opened and has the text `text` (`namedCopies`). The saved file is newer
than these, and else IDEiL offers a stale copy over it the next time. A copy with another text that
nobody loaded stays: a save is no answer about it. A copy of a live instance is never removed. A
removal that fails is recorded (`removeCopy`), and the quit tells about it. -/
def dropRecoveryOf (p : System.FilePath) (text : String) : IO Unit := do
  let some r ← Ideil.Project.Recovery.path? p | return
  waitRecoveryWrites
  let taken := (← toldCopies.get).filter (·.fileName == r.fileName)
  let same ← (← namedCopies.get).filterM fun c => do
    if c.fileName != r.fileName || taken.contains c then return false
    let .ok (some b) ← Ideil.Project.Recovery.readCopy c | return false
    return b.text == text
  let told := taken ++ same
  for c in #[r] ++ told do
    if ← Ideil.Rt.IO.fileExists c then
      copyNames.modify fun m => if m.contains c.toString then m
        else m.insert c.toString (Ideil.Core.Invisible.visibleName (p.fileName.getD p.toString))
      if ← removeCopy c then
        toldCopies.modify (·.filter (· != c))
        namedCopies.modify (·.filter (· != c))

/-- The bytes that a save writes. -/
def diskText (s : State) : String :=
  docDiskText s.cur

/-- How many folders up from an image `imageVerdict` looks for a `manifest.json`. -/
def manifestLevels : Nat := 8

/-- The folders that `imageVerdict` reads a `manifest.json` in, nearest first. Each folder comes
with the path of the image relative to it. The image has the real path with the components `img`
(`realPath`: no symbolic link in it). The workspace has the real path with the components `root`
(empty: no workspace open). The folders are these:

* when the image is in the workspace: its folder and the folders above it, up to the top of the
  workspace;
* else: its folder and the `manifestLevels` folders above it.

Each folder named is a prefix of the real path of the image, so no link moves the lookup to a
different place. -/
def manifestFolders (img root : List String) : Array (String × String) := Id.run do
  let inside := !root.isEmpty && root.length < img.length && img.take root.length == root
  let most := if inside then img.length - root.length else manifestLevels + 1
  let mut out := #[]
  for up in [1:(min most (manifestLevels + 1)) + 1] do
    if up > img.length then break
    out := out.push ("/" ++ "/".intercalate (img.take (img.length - up)),
      "/".intercalate (img.drop (img.length - up)))
  return out

/-- The source record `src` of the image `path`, whose bytes as read hash to `sha`. It has the
verdict of the first `manifest.json` found (`ImageSource.manifestVerdict`). IDEiL looks for the
manifest in the folders that `manifestFolders` names. These come from the real path of the image and
the real path of the workspace folder `root`.

Nothing outside the workspace is read for an image in the workspace. When the path of the image is
in `root` but its real path is not (a link leads out), IDEiL reads no manifest. The verdict is then
`notLooked`. A path that cannot be resolved reads nothing. A manifest is read only as a regular file
(no symbolic link) of at most 16 MiB.

`live` is asked before each folder. When it says `false` (the tab closed), the lookup stops and
`src` comes back as it is. This uses only `Ideil.Rt.IO`, and it runs in a task (`probeImage`). -/
def imageVerdict (path : System.FilePath) (src : ImageSource) (sha : String)
    (live : IO Bool := pure true) (root : String := "") : IO ImageSource := do
  let cwd ← IO.currentDir
  let abs := if path.isAbsolute then path else cwd / path
  let comps (p : System.FilePath) := p.components.filter (!·.isEmpty)
  -- (the test build's `trustHole` named `image` reads by the lexical path, with no bound at the
  -- folder's top: the detector of the `hostile` flow)
  let hole ← Ideil.Rt.TestHooks.holeOpen "image"
  let folders ← if hole then pure (manifestFolders (comps abs) []) else do
    let some img ← Ideil.Project.ConfigDir.realPath? abs.toString | return src
    let rootReal ← if root.isEmpty then pure none
      else Ideil.Project.ConfigDir.realPath? root
    let rootComps := (rootReal.map fun r => comps r).getD []
    let lexRoot := comps root
    let lexInside := !lexRoot.isEmpty && lexRoot.length < (comps abs).length &&
      (comps abs).take lexRoot.length == lexRoot
    let inside := !rootComps.isEmpty && rootComps.length < (comps img).length &&
      (comps img).take rootComps.length == rootComps
    if lexInside && !inside then return { src with verdict := .notLooked }
    pure (manifestFolders (comps img) (if inside then rootComps else []))
  for (dir, rel) in folders do
    unless ← live do return src
    match ← Ideil.Rt.IO.readControl (System.FilePath.mk dir / "manifest.json")
        (16 * 1024 * 1024) with
    | .ok m => return { src with verdict := ImageSource.manifestVerdict m rel sha src }
    | _ => pure ()
  return src

/-- The address that PILean gives to the page of a figure below the root of a site (the `pageSlug`
of its adapters). It is the name of the declaration in this case: the name has only ASCII letters,
digits, `.`, `_` and `-`. It does not start with `.`, and it has at most 100 characters. Else it is
the name with each other character made `_`, cut to 100 characters, with a leading `.` made `_`.
Then come `-` and the first 12 digits of the SHA-256 of the name. -/
def figurePageSlug (decl : String) : String :=
  let clean := String.ofList (decl.toList.map fun c =>
    if c.toNat < 128 && (c.isAlphanum || c == '.' || c == '_' || c == '-') then c else '_')
  let cut := (clean.take 100).toString
  let cut := if cut.startsWith "." then "_" ++ (cut.drop 1).toString else cut
  if cut == decl then cut else s!"{cut}-{(Ideil.Rt.sha256Bytes decl.toUTF8).take 12}"

/-- The page of the figure `decl` on the built blueprint site in `site` (`Figures/<slug>/`), if the
site has the page as a regular file. The check uses `Ideil.Rt.IO.readControl` on the first bytes of
the page, never on the full page. A link or a folder is not a page. -/
def figurePage? (site : String) (decl : String) : IO (Option String) := do
  if site.isEmpty then return none
  let rel := s!"Figures/{figurePageSlug decl}/index.html"
  match ← Ideil.Rt.IO.readControl (System.FilePath.mk site / rel) 64 (truncate := true) with
  | .ok _ => return some rel
  | _ => return none

/-- What a probe read: the tab's information and the bytes (`ImageStore`). -/
structure ImageRead where
  /-- The header's information, the hash and the source record with its verdict. -/
  info : ImageInfo
  /-- The file's bytes, as hashed. -/
  bytes : ByteArray

/-- An image file, read one time and fully. It is read by `Ideil.Rt.IO.readUser`, up to
`ImageSource.maxInput` bytes. Thus a FIFO, a device, a directory, a link loop or a huge file answers
immediately. The result has these items:

* its header (`Image.probe?` over the first `Image.probeBytes`);
* its size;
* the SHA-256 of those bytes;
* its source record, with the verdict of the manifest about those bytes (`imageVerdict`);
* the page of the figure on the built blueprint site `site` of the workspace, when it has one
  (`figurePage?`);
* the bytes themselves.

Else the result is the sentence that tells why no picture is shown:

* "x.png is not a readable image";
* "x.png is not a regular file …";
* "x.png is too large to show …".

A header over `Image.withinBudget` is refused before anything is decoded. `live` stops the manifest
lookup when the tab is gone. It runs in a task (`startImageProbe`), never on the main loop. It uses
only `Ideil.Rt.IO`. -/
def readImage (path : System.FilePath) (live : IO Bool := pure true) (root : String := "")
    (site : String := "") : IO (Except String ImageRead) := do
  let name := path.fileName.getD path.toString
  match ← Ideil.Rt.IO.readUser path ImageSource.maxInput with
  | .absent => return .error s!"{name} does not exist"
  | .refused r => return .error s!"{name} {r.text}"
  | .ok bytes st =>
    let head := bytes.extract 0 Image.probeBytes
    let some (w, h, format) := Image.probe? head
      | return .error s!"{name} is not a readable image"
    if !Image.withinBudget w h then
      return .error s!"{name} is too large to show ({w}×{h} pixels; at most \
        {Image.maxSide} on a side and {Image.maxPixels / 1048576} Mpx in all)"
    let sha := Ideil.Rt.sha256Bytes bytes
    let source ← match ImageSource.read? head with
      | some src =>
        let src ← imageVerdict path src sha live root
        pure (some { src with figurePage := ← figurePage? site src.decl })
      | none => pure none
    return .ok { info := { w, h, format, bytes := st.size, source, sha }, bytes }

/-- `readImage` without the bytes: what an image tab shows of the file `path`. -/
def probeImage (path : System.FilePath) (live : IO Bool := pure true) (root : String := "") :
    IO (Except String ImageInfo) :=
  return (← readImage path live root).map (·.info)

/-- The image probes that started and did not answer yet, by probe number. Each has the flag that
its task reads (`false`: the tab is gone, the task stops and its answer is dropped). -/
initialize imageProbes : IO.Ref (Array (Nat × IO.Ref Bool)) ← IO.mkRef #[]

/-- The last probe number handed out (`nextImageProbe`). -/
initialize imageProbeLast : IO.Ref Nat ← IO.mkRef 0

/-- A new probe number for an image tab that is still in the check (`ImageInfo.checking`). -/
def nextImageProbe : IO Nat := imageProbeLast.modifyGet fun n => (n + 1, n + 1)

/-- The image tabs of `st` (both editor groups) that wait for their probe: number and path. -/
def checkingImages (st : State) : Array (Nat × System.FilePath) :=
  st.allDocs.filterMap fun d => match d.kind with
    | .image i => i.checking.map (·, d.doc.path)
    | _ => none

/-- How a file was on disk when its image was last read: its size and modification time in
nanoseconds (`0, 0`: no such file). -/
def imageStampOf (path : System.FilePath) : IO (Nat × Nat) := do
  try
    let st ← Ideil.Rt.IO.stat path
    return (st.size, st.mtimeSec * 1000000000 + st.mtimeNsec)
  catch _ => return (0, 0)

/-- The stamp (`imageStampOf`) of each image file as its last probe read it, by path. -/
initialize imageStamps : IO.Ref (Array (String × Nat × Nat)) ← IO.mkRef #[]

/-- Starts the probe `id` of the image `path` in a task (`readImage`). Its answer is
`AppMsg.imageProbed`. In the GUI, the bytes go to `ImageStore` under the key of the tab. Thus the
drawn picture is the bytes that the answer is about. The stamp of the file is recorded first
(`imageStamps`). Thus `pollImages` sees a change during or after the read. -/
def startImageProbe (sh : Shell) (id : Nat) (path : System.FilePath) : IO Shell := do
  let flag ← IO.mkRef true
  imageProbes.modify (·.push (id, flag))
  let gui := sh.st.isGui
  let t ← IO.asTask (prio := .dedicated) do
    let stamp ← imageStampOf path
    imageStamps.modify fun a => (a.filter (·.1 != path.toString)).push (path.toString, stamp)
    let r ← readImage path flag.get sh.st.tree.root.toString
      (if sh.st.blueprint.outExists then sh.st.blueprint.outDir else "")
    if gui then
      if let .ok rd := r then
        if let some k := rd.info.textureKey then ImageStore.put k id rd.bytes
    return Event.app (match r with
      | .ok rd => .imageProbed id path (some rd.info) ""
      | .error why => .imageProbed id path none why)
  return { sh with jobs := sh.jobs.push t }

/-- How often the open image tabs' files are compared with their stamps (`pollImages`), in
milliseconds: `RunDisk.pollMs`, as for text files. -/
def imagePollMs : Nat := 2000

/-- When `pollImages` last started a comparison (monotonic milliseconds). -/
initialize imagePollLast : IO.Ref Nat ← IO.mkRef 0

/-- The image tabs of `st` that show a file's answer (both groups): their paths. -/
def shownImages (st : State) : Array System.FilePath :=
  st.allDocs.filterMap fun d => match d.kind with
    | .image i => if i.checking.isNone then some d.doc.path else none
    | _ => none

/-- Every `imagePollMs`, compares the files of the shown image tabs with the stamps that their
probes recorded, in a task (`stat` only: nothing is read). A file whose size or modification time
changed (or that was removed or that came into view) gets a new probe number. The answer
`AppMsg.imagesChanged` makes its tab wait for that probe. The picture, the source line and the
verdict go until the file is read again. The time is linear in the number of image tabs. -/
def pollImages (sh : Shell) : IO Shell := do
  let paths := shownImages sh.st
  if paths.isEmpty then return sh
  let now ← IO.monoMsNow
  if now < (← imagePollLast.get) + imagePollMs then return sh
  imagePollLast.set now
  let t ← IO.asTask (prio := .dedicated) do
    let stamps ← imageStamps.get
    let mut changed : Array (System.FilePath × Nat) := #[]
    for p in paths do
      let some (_, was) := stamps.find? (·.1 == p.toString) | continue
      if (← imageStampOf p) != was then changed := changed.push (p, ← nextImageProbe)
    return Event.app (.imagesChanged changed)
  return { sh with jobs := sh.jobs.push t }

/-- Keeps the image probes in step with the tabs, one time in each tick:

* A tab that waits for a probe that did not start yet gets one (`startImageProbe`). Such a tab was
  opened by a command, the command line, the session or a changed file.
* A probe whose tab is gone is told to stop and is forgotten. `State.imageProbedMsg` drops its
  answer, if there is one.
* The image bytes and stamps that no tab or probe names now are dropped (a CAD view's pictures,
  `App.CadLive.keys`, are kept).
* The files of the shown tabs are compared with their stamps (`pollImages`).

The work is linear in the number of tabs. -/
def syncImageProbes (sh : Shell) : IO Shell := do
  let running ← imageProbes.get
  let waiting := checkingImages sh.st
  let keys := sh.st.allDocs.filterMap fun d => match d.kind with
    | .image i => i.textureKey
    | _ => none
  -- and the pictures of the open CAD views (`App.CadLive.keys`)
  let mut cadKeys : Array String := #[]
  for c in sh.cadLive do cadKeys := cadKeys ++ (← c.keys.get)
  ImageStore.retain (keys ++ cadKeys) (running.map (·.1))
  let paths := sh.st.allDocs.filterMap fun d =>
    if d.kind.isImage then some d.doc.path.toString else none
  if !(← imageStamps.get).isEmpty then imageStamps.modify (·.filter (paths.contains ·.1))
  let sh ← pollImages sh
  if waiting.isEmpty && running.isEmpty then return sh
  let mut sh := sh
  for (id, flag) in running do
    unless waiting.any (·.1 == id) do flag.set false
  imageProbes.set (running.filter fun (id, _) => waiting.any (·.1 == id))
  for (id, p) in waiting do
    unless running.any (·.1 == id) do sh ← startImageProbe sh id p
  return sh

/-- Opens `url` with the handler of the system (`/usr/bin/open` on macOS, `xdg-open` on other
systems) through `Ideil.Rt.IO`. A task reaps the child. In the test build, the `openUrl` hook names
a different program (`Ideil.Rt.TestHooks`). -/
def openUrl (url : String) : IO Unit := do
  try
    let system := if System.Platform.isOSX then "/usr/bin/open" else "xdg-open"
    let cmd := ((← Ideil.Rt.TestHooks.get .openUrl).filter (!·.isEmpty)).getD system
    let c ← Ideil.Rt.IO.spawnUngated { cmd, args := #[url], stdout := .null, stderr := .null }
    discard <| IO.asTask (do discard <| c.wait)
  catch _ => pure ()

/-- The message shown on open, in this order:

* a load error;
* the notice of a file that Lean reads as a different text than the buffer (`State.loneCrMessage`,
  with the words for a read-only tab when `readOnly`);
* a leftover recovery copy of the file (`Recovery.leftovers`: one directly in the recovery folder,
  or of an instance that no longer runs), with the path of the copy. This does not include
  `restoring`, the copies that a start restores without help. A copy that a quit discarded and
  could not remove (`Recovery.isMarked`) is named as such, never as one to restore; a copy of
  another computer (`Recovery.foreignCopy`) is named with how to load it and that it stays; any
  other is named with how to load it, and stays until then (`namedCopies`);
* `extra`. -/
def openMessage (doc : Document) (extra : String) (restoring : Array String := #[])
    (readOnly : Bool := false) : IO String := do
  let mut parts : Array String := #[]
  if let some e := doc.loadError then
    parts := parts.push s!"Cannot open {doc.displayName}: {e}. Empty buffer; saving is disabled"
  -- a file that Lean reads as a different text than the buffer: the tab is modified, and says why
  if doc.leanDiffers then
    parts := parts.push
      (State.loneCrMessage ((System.FilePath.mk doc.displayName).fileName.getD doc.displayName)
        readOnly)
  let left := (← Ideil.Project.Recovery.leftovers doc.path).filter (!restoring.contains ·.toString)
  if let some rp := left[0]? then
    let temp ← match ← Ideil.Project.Recovery.root with
      | some d => Ideil.Project.Recovery.inTemp d
      | none => pure false
    let place := if temp then s!"{rp}, in the temporary folder until a restart" else rp.toString
    if ← Ideil.Project.Recovery.isMarked rp then
      parts := parts.push
        (s!"A recovery copy of {doc.displayName} that a quit discarded is still there (it could " ++
          "not be removed; the next start removes it, and it is not restored) " ++
          s!"(the copy: {place})")
    else if ← Ideil.Project.Recovery.foreignCopy rp then
      parts := parts.push
        ("Recovery copy from another computer: File: Restore from Recovery Copy loads it; it " ++
          s!"stays until IDEiL on that computer removes it (the copy: {place})")
    else
      namedCopies.modify fun cs => if cs.contains rp then cs else cs.push rp
      parts := parts.push
        ("Recovery copy from a crash: File: Restore from Recovery Copy loads it; it stays " ++
          s!"until then (the copy: {place})")
  unless extra.isEmpty do parts := parts.push extra
  return "; ".intercalate parts.toList

/-- True if recovery copies are switched off for this run (`IDEIL_RECOVERY=off`). The test harnesses
use this, because they kill apps on the files of the repository itself. -/
def recoveryOff : IO Bool := return (← IO.getEnv "IDEIL_RECOVERY") == some "off"

/-- The workspace root as the header of a copy names it, in its canonical spelling (`""`: no
folder). -/
def copyRoot (st : State) : IO String := do
  let r := st.tree.root.toString
  if r.isEmpty then return "" else Ideil.Project.ConfigDir.canonical r

/-- An unsaved tab that gets no recovery copy, or whose copy is not current. It has the name of its
tab, the reason, and the path of the copy when it has one. It is possible that an older copy is
there. -/
structure Uncopied where
  /-- The tab's name. -/
  name : String
  /-- Why it has no current copy, as a message says it. -/
  why : String
  /-- Where its copy is kept (`none`: it has no copy's name). -/
  copy : Option System.FilePath := none
  /-- The unsaved item, for the quit (`none`: not known). -/
  item : Option QuitRule.Item := none
deriving Inhabited, Repr

/-- What the unsaved buffers must have (`copyPlan`). These are the copies that must exist now, and
the unsaved tabs that can have no copy. Each copy has the name of its tab (`""` for the input line
of the scratchpad). -/
structure CopyPlan where
  /-- The copies, with their tab's name. -/
  wanted : Array (WantedCopy × String) := #[]
  /-- The unsaved tabs that get no copy. -/
  skipped : Array Uncopied := #[]

/-- `plan` with the unsaved tab `u` among those that get no copy. -/
def CopyPlan.skip (plan : CopyPlan) (u : Uncopied) : CopyPlan :=
  { plan with skipped := plan.skipped.push u }

/-- True if tab `d` holds unsaved changes that the quit must keep or ask about. The tab is modified
and writable, and it is not a File ▸ New File tab that is still empty (it holds nothing to keep). -/
def unsavedDoc (d : EditorDoc) : Bool :=
  d.doc.dirty && !d.readOnly && !(d.isUntitled && d.buf.lines == #[""])

/-- True if tab `d` holds text that a recovery copy must keep: it is unsaved (`unsavedDoc`), and it
holds a change that its file does not hold (`EditorDoc.holdsChange`). A tab that is unsaved only
because Lean reads its file as a different text gets no copy and is no item of a quit that keeps
the copies: its buffer is the text of its file, so a copy would keep nothing, and at the next start
it would stand where a copy with an edit of an earlier session is looked for. -/
def copyDoc (d : EditorDoc) : Bool := unsavedDoc d && d.holdsChange

/-- The copies that the unsaved buffers of `st` must have now (module doc), and the unsaved tabs
that get none. The copies are for these buffers:

* each unsaved text tab of the two editor groups that was loaded and holds a change (`copyDoc`),
  if its path or name can name a copy. A copy of a file is by its path, and a copy of an untitled
  tab is by its name;
* the input line of the scratchpad, when it is not empty and is not code that a page put there
  (`ScratchState.fromPage`).

Without a recovery directory, nothing is wanted and nothing is listed. -/
def copyPlan (st : State) : IO CopyPlan := do
  let some dir ← Ideil.Project.Recovery.dir | return {}
  let root ← copyRoot st
  let labels := st.unsavedLabels
  let mut out : CopyPlan := {}
  let groups : Array (Nat × Array EditorDoc) :=
    #[(if st.isSplit then st.activeGroup else 0, st.docs)] ++
      ((st.other?.map fun g => #[(1 - st.activeGroup, g.docs)]).getD #[])
  for (group, docs) in groups do
    for h : index in [0:docs.size] do
      let d := docs[index]
      unless copyDoc d do continue
      let name := st.labelIn labels d
      let item := some (QuitRule.Item.tab (st.quitKey d))
      if d.kind != .text then
        out := out.skip { name, why := "it is not a text tab", item }
        continue
      if d.doc.loadError.isSome then
        out := out.skip { name, why := "the file could not be read, so its tab cannot be saved",
                          item }
        continue
      let c := d.buf.cur
      let src := CopySource.layout d.layout
      let sig := CopyVersion.tab d.uid d.editGen d.doc.crlf d.doc.finalNewline group index
        root d.doc.path.toString
      let head : Backup := { kind := .file, root, group, index, line := c.line, col := c.col,
                             view := some (d.doc.finalNewline, d.doc.crlf),
                             -- (an untitled tab has an origin when it took the copy of a file)
                             place := Backup.placeName d.doc.readAt,
                             digest := Backup.digestOf d.doc.readAt }
      if d.isUntitled then
        let tab := d.doc.path.toString
        if !Backup.goodTabName tab then
          out := out.skip { name, why := "its name cannot name a recovery copy", item }
          continue
        let w : WantedCopy := { path := dir / Ideil.Project.Recovery.untitledName root tab,
                                head := { head with kind := .untitled, path := tab }, src, sig,
                                item := .tab (st.quitKey d) }
        out := { out with wanted := out.wanted.push (w, name) }
      else
        let path := (Path.normPath (st.absPath d.doc.path)).toString
        let some p ← Ideil.Project.Recovery.path? d.doc.path | continue
        unless Backup.goodAbsPath path do
          out := out.skip { name, why := Backup.pathTrouble path, copy := some p, item }
          continue
        let w : WantedCopy :=
          { path := p, head := { head with path, mtime := d.doc.mtime }, src, sig,
            item := .tab (st.quitKey d) }
        out := { out with wanted := out.wanted.push (w, name) }
  -- code a page's link put there (not edited since) is not the user's text: no copy keeps it
  let input := if st.scratch.fromPage then "" else st.scratch.input
  unless input.isEmpty do
    let w : WantedCopy := { path := dir / Ideil.Project.Recovery.scratchName root,
                            head := { kind := .scratch, root }, src := .text input,
                            sig := .scratch (hash (input, root)), item := .input }
    out := { out with wanted := out.wanted.push (w, "") }
  return out

/-- The copies that the unsaved buffers of `st` must have now (`copyPlan`). -/
def wantedCopies (st : State) : IO (Array WantedCopy) := do
  return (← copyPlan st).wanted.map (·.1)

/-- True if the last finished write of the copy of `w` wrote what `w` holds now, and read it back.
-/
def copyCurrent (outs : Std.HashMap String (CopyVersion × CopyResult)) (w : WantedCopy) : Bool :=
  outs[w.path.toString]? == some (w.sig, .written)

/-- Each unsaved item of `st` at a quit (`QuitRule.Entry`), with what its recovery copy holds.
Call this function after the writes were waited for (`quitChecked`, `keepCopies`). The items are
these, in this order:

* the tabs that can have no copy (`copyPlan`);
* the tabs and the input of the Scratchpad (`State.scratchInputName`) that want a copy: `current`
  when the last write of the copy wrote what the item holds now and read it back, and the copy is
  still there; `failed` when that write failed or was refused; else `stale`;
* with copies off (`IDEIL_RECOVERY=off`, `State.recoveryOn` false) or no recovery folder: each
  unsaved tab and the input, none with a copy.

The code of a page in the Scratchpad has no copy and is no item. -/
def quitEntries (st : State) : IO (Array QuitRule.Entry) := do
  let off := (← recoveryOff) || !st.recoveryOn || (← Ideil.Project.Recovery.dir).isNone
  if off then
    let why := "recovery copies are off"
    let labels := st.unsavedLabels
    let tabs := (st.allDocs.filter unsavedDoc).map fun d =>
      ({ item := .tab (st.quitKey d), name := st.labelIn labels d, copy := .none, why } :
        QuitRule.Entry)
    let input := if st.scratch.fromPage || st.scratch.input.isEmpty then #[] else
      #[({ item := .input, name := State.scratchInputName, copy := .none, why } : QuitRule.Entry)]
    return tabs ++ input
  let plan ← copyPlan st
  let outs ← copyOutcomes.get
  let mut out : Array QuitRule.Entry := plan.skipped.map fun u =>
    { item := u.item.getD (.tab u.name), name := u.name, copy := .none, why := u.why }
  for (w, name) in plan.wanted do
    let name := if w.head.kind == .scratch then State.scratchInputName else name
    if copyCurrent outs w && (← Ideil.Rt.IO.fileExists w.path) then
      out := out.push { item := w.item, name, copy := .current }
      continue
    out := out.push <| match outs[w.path.toString]? with
      | some (_, .written) | none =>
        { item := w.item, name, copy := .stale, why := "no copy of its current text was written" }
      | some (_, r) => { item := w.item, name, copy := .failed, why := r.why }
  return out

/-- The unsaved items of `st` whose current text is in no copy that was written durably and read
back (`quitEntries`), with the reason and the path of the copy. -/
def uncopied (st : State) : IO (Array Uncopied) := do
  let plan ← copyPlan st
  let copyOf (i : QuitRule.Item) : Option System.FilePath :=
    (plan.wanted.find? (·.1.item == i)).map (·.1.path) <|>
      (plan.skipped.find? (·.item == some i)).bind (·.copy)
  return (← quitEntries st).filterMap fun e =>
    if e.copy == .current then none
    else some { name := e.name, why := e.why, copy := copyOf e.item, item := some e.item }

/-- A fingerprint of the unsaved buffers of `st` (which tabs are unsaved, and the scratchpad's
input): `afterTick` schedules the copies when it changes. -/
def unsavedKey (st : State) : UInt64 :=
  st.allDocs.foldl (init := hash st.scratch.input) fun h d =>
    if d.doc.dirty then mixHash h (hash d.doc.path.toString) else h

/-- Removes the recovery copies of this shell that no unsaved buffer wants now. The copies of the
shell are those that it wrote or restored (`State.restoredCopies`). With `keep`, it removes each
copy not in `keep` instead (the copies a quit keeps, `quitChecked`). A restored copy of another
instance whose buffer is still unsaved stays until this instance's own copy of that buffer (the
same name in its own folder) is written and read back, so no moment is left with neither. A copy
that cannot be removed is recorded (`removeCopy`). -/
def clearRecovery (sh : Shell) (keep : Option (Array System.FilePath) := none) : IO Shell := do
  let restored := sh.st.restoredCopies
  let sh := if restored.isEmpty then sh else
    { sh with st := { sh.st with restoredCopies := #[] },
              recoverWritten := sh.recoverWritten ++
                ((restored.map System.FilePath.mk).filter (!sh.recoverWritten.contains ·)) }
  if sh.recoverWritten.isEmpty then return sh
  let wanted ← wantedCopies sh.st
  let keep := keep.getD (wanted.map (·.path))
  let (kept, gone) := sh.recoverWritten.partition keep.contains
  -- a copy a task is still writing is removed once written
  unless gone.isEmpty do waitRecoveryWrites
  -- a restored copy of another instance (its own name in another folder) whose buffer is still
  -- unsaved stays until this instance's own copy of it is written and read back
  let outs ← copyOutcomes.get
  let pending (p : System.FilePath) : Bool :=
    wanted.any fun w => w.path != p && w.path.fileName == p.fileName && !copyCurrent outs w
  let (held, gone) := gone.partition pending
  let kept := kept ++ held
  for p in gone do
    discard <| removeCopy p
    copyOutcomes.modify (·.erase p.toString)
  return { sh with recoverWritten := kept,
                   recoverSigs := sh.recoverSigs.filter fun (p, _) => kept.contains p }

/-- The message line's words for an unsaved tab that has no recovery copy. -/
def copyWarning (u : Uncopied) : String :=
  s!"No recovery copy of {u.name}: {u.why}; a quit asks before discarding its changes"

/-- Tells on the message line that a tab gets no recovery copy, and why (`copyWarning`). It does
this one time for each unsaved tab of `skipped` not named before (`Shell.copyWarned`). -/
def warnUncopiable (sh : Shell) (skipped : Array Uncopied) : Shell := Id.run do
  let mut sh := sh
  for u in skipped do
    if sh.copyWarned.contains u.name then continue
    sh := { sh with copyWarned := sh.copyWarned.push u.name, needFrame := true,
                    st := sh.st.withMessage (copyWarning u) }
  return sh

/-- Takes the results of the copy writes that ended after the last look (`copyReports`). When this
instance's folder was removed and held anew (`Recovery.takeReheld`), every copy is due again.
`State.backupsOn` follows them. After a failed write, copies cannot be written now, so a quit asks.
After a successful write, copies can be written again. The message line tells about the first
failure one time (and one more time if a write succeeded between failures). It names a buffer that
is too large for a copy one time (`warnUncopiable`). -/
def noteCopyResults (sh : Shell) : IO Shell := do
  -- this instance's folder was removed and is held anew: the copies it held are gone, so every
  -- copy is written again now
  let sh := if ← Ideil.Project.Recovery.takeReheld then
      { sh with recoverSigs := #[], recoverDue := some 0 } else sh
  let reps ← copyReports.modifyGet fun r => (r, #[])
  if reps.isEmpty then return sh
  let mut sh := sh
  for (name, r) in reps do
    match r with
    | .written =>
      sh := { sh with st := { sh.st with backupsOn := true },
                      copyWarned := sh.copyWarned.filter (· != "") }
    | .failed why =>
      sh := { sh with st := { sh.st with backupsOn := false } }
      unless sh.copyWarned.contains "" do
        let why := (why.splitOn "\n").headD why
        sh := { sh with copyWarned := sh.copyWarned.push "", needFrame := true,
                        st := sh.st.withMessage s!"Recovery copies cannot be written ({why}); \
                          a quit asks before discarding unsaved changes" }
    | .tooLarge =>
      unless name.isEmpty do sh := warnUncopiable sh #[{ name, why := r.why }]
  return sh

/-- Hands each copy of `wanted` whose source changed after its last copy to a task that writes it
(`writeCopyLater`, in the two shells). The shell records it as written (`recoverWritten`) and from
what (`recoverSigs`). -/
def writeWanted (sh : Shell) (wanted : Array (WantedCopy × String)) : IO Shell := do
  let mut sh := sh
  let outs ← copyOutcomes.get
  for (w, name) in wanted do
    -- a write of this source already handed on is not repeated, unless it ended without a copy
    let failed := match outs[w.path.toString]? with
      | some (sig, r) => sig == w.sig && r != .written
      | none => false
    if sh.recoverSigs.contains (w.path, w.sig) && !failed then continue
    try
      writeCopyLater w name
      sh := { sh with recoverSigs := (sh.recoverSigs.filter (·.1 != w.path)).push (w.path, w.sig),
                      recoverWritten :=
                        if sh.recoverWritten.contains w.path then sh.recoverWritten
                        else sh.recoverWritten.push w.path }
    catch _ => pure ()
  return sh

/-- When due (`force`: now), writes the recovery copy of each unsaved buffer (`wantedCopies`) whose
source changed after its last copy. Tasks write the copies (`writeCopyLater`, in the two shells).
This covers SIGKILL and a power cut, which no signal handler sees. It also removes the copies that
nothing wants now (`clearRecovery`). -/
def syncRecovery (sh : Shell) (now : Nat) (force : Bool := false) : IO Shell := do
  let some due := sh.recoverDue | return sh
  if now < due && !force then return sh
  let sh := { sh with recoverDue := none, recoverSince := none }
  if ← recoveryOff then return sh
  let plan ← copyPlan sh.st
  let sh ← writeWanted (warnUncopiable sh plan.skipped) plan.wanted
  clearRecovery sh

/-- Before a quit that keeps the unsaved buffers (a quit signal, or `State.quitKeeps`): the copy of
each unsaved buffer is written now. It is on the disk before the process ends. The results are noted
(`noteCopyResults`). -/
def keepCopies (sh : Shell) : IO Shell := do
  let sh ← syncRecovery { sh with recoverDue := some 0 } 0 (force := true)
  waitRecoveryWrites
  noteCopyResults sh

/-- The text that the copy `w` must hold now: its tab's text as a save writes it, or the input. -/
def wantedText (w : WantedCopy) : String :=
  w.src.payload.getD ""

/-- Why the copy of `w` on disk does not hold what it must (`none`: it does). The copy is read
again (through this instance's folder held open, without following a link) and compared with the
text it must hold (`wantedText`) and with this instance as its `writer`. The reasons, as a dialog
says them:

* the recovery folder was moved or replaced while IDEiL ran (`Recovery.heldCurrent`);
* the copy was removed;
* it was replaced by a link or by something that is not a file;
* it is damaged (it does not decode, `Backup.decode`, with why);
* it holds another text, or names another writer. -/
def copyTrouble (w : WantedCopy) (writer : String) : IO (Option String) := do
  let held ← Ideil.Project.Recovery.heldFor w.path
  if let some h := held then
    if let some why ← Ideil.Project.Recovery.heldCurrent h then return some why
  let some st ← (try pure (some (← Ideil.Rt.IO.lstat w.path)) catch _ => pure none)
    | return some "its recovery copy was removed"
  if st.kind != .file then
    return some "its recovery copy was replaced by a link or by something that is not a file"
  let cap := Backup.maxHeaderBytes + Backup.maxTextBytes
  let raw ← try
      match held with
      | some h => pure (Except.ok (← Ideil.Project.Recovery.readHeld h
          (w.path.fileName.getD "") cap))
      | none => pure (.ok (← Ideil.Rt.IO.readBytes w.path cap))
    catch e => pure (.error (toString e))
  match raw with
  | .error e => return some s!"its recovery copy cannot be read ({e})"
  | .ok raw =>
  match Backup.decode raw with
  | .error why => return some s!"its recovery copy is damaged ({why})"
  | .ok b =>
    if b.writer != writer then
      return some "its recovery copy names another IDEiL instance as its writer"
    let some expected := w.src.payload | return some "its line endings cannot be preserved"
    if b.view != w.head.view then return some "its recovery copy has a different line ending view"
    if b.text != expected then return some "its recovery copy holds another text"
    return none

/-- The words a quit dialog gives a tab whose input method's composition was not committed into it
(`composingEntries`). -/
def composingWhy : String :=
  "the text that the input method composes in it is not in the tab yet"

/-- `es` with the active tab marked as not kept (`QuitRule.Copy.failed`, `composingWhy`), added when
it is not among them, while the input method composes text in it that is not committed
(`State.composition`, where the editor takes typed text, `State.editorTakesText`). Each quit request
of the GUI commits the composition first (the close button, the system's quit, a menu item, a key
with Command: `c/ideil_native_mark.m`), so this holds only when that commit did not reach the
editor before the quit's check; then the dialog names the tab instead of losing the text. -/
def composingEntries (st : State) (es : Array QuitRule.Entry) : Array QuitRule.Entry :=
  if st.composition.text.isEmpty || !st.editorTakesText || st.cur.readOnly then es else
  let item := QuitRule.Item.tab (st.quitKey st.cur)
  let name := st.labelIn st.unsavedLabels st.cur
  if es.any (·.item == item) then
    es.map fun e => if e.item == item then { e with copy := .failed, why := composingWhy } else e
  else es.push { item, name, copy := .failed, why := composingWhy }

/-- The check of every quit that is not a signal's (`Cmd.quit`, and the quit after the Save All of
a quit dialog). The record of the quit dialog (`State.quitNamed`, empty when no dialog asked) says
what the user chose to discard. These are the steps:

1. The items the quit keeps are `QuitRule.keeps` of the record. The copy of each is written now when
   its text changed after its last copy (`writeWanted`, then `waitRecoveryWrites`).
2. Each kept copy is then read again and compared with the text it must hold and its writer
   (`copyTrouble`); one that differs, is missing or is not a file (another program changed it, the
   folder was swapped) is written again and read back. Only an item whose copy still fails that
   check is not current, with the true reason.
3. Each kept item without a current copy (`QuitRule.mustName`) stops the quit: the result is the
   shell with the dialog that names them (`State.uncopiedQuit`, which adds them to the record), and
   `false`. The quit waits for the user. A tab with an input method's composition that did not
   reach it is such an item (`composingEntries`).
4. The copies of `QuitRule.removes` (what the record names) are removed, and each copy of this
   shell that no kept item has (`clearRecovery`); so are the copies whose removal failed earlier
   (`removeFailures`), unless a kept item has them.
5. When a copy is still there, it is recorded in the marker beside the recovery folder
   (`Recovery.markDiscarded`), so that the next start does not restore it. The first time, the
   result is the shell with the dialog that names those copies (`State.removeFailedQuit`) and
   `false`; after that, the quit goes on.

Else the result is `true`: every unsaved item is saved, named by the record, or in a current copy,
and this instance's folder is removed when it keeps no copy (`Recovery.releaseOwn`). -/
def quitChecked (sh : Shell) : IO (Shell × Bool) := do
  let named := sh.st.quitNamed
  let mut sh := sh
  let plan ← copyPlan sh.st
  let keptItems := QuitRule.keeps named (← quitEntries sh.st)
  let kept := plan.wanted.filter fun (w, _) => keptItems.contains w.item
  -- what the content check found for each kept copy (`none`: current)
  let mut checked : Array (QuitRule.Item × Option String) := #[]
  if !(← recoveryOff) && sh.st.recoveryOn then
    sh ← writeWanted (warnUncopiable sh plan.skipped) kept
    waitRecoveryWrites
    let writer := (← Ideil.Project.Recovery.self).name
    -- the write's own failure, when the last write of this text failed (then that is the reason)
    let writeFailed (outs : Std.HashMap String (CopyVersion × CopyResult)) (w : WantedCopy) :
        Option String :=
      match outs[w.path.toString]? with
      | some (sig, r) => if sig == w.sig && r != .written then some r.why else none
      | none => none
    let outs ← copyOutcomes.get
    let mut again : Array (WantedCopy × String × Option String) := #[]
    for (w, name) in kept do
      match ← copyTrouble w writer with
      | none => checked := checked.push (w.item, none)
      | some why => again := again.push (w, name, (writeFailed outs w).getD why |> some)
    for (w, name, _) in again do writeCopyLater w name
    waitRecoveryWrites
    let outs' ← copyOutcomes.get
    for (w, _, why?) in again do
      match ← copyTrouble w writer with
      | none => checked := checked.push (w.item, none)
      | some now =>
        let why := why?.getD now
        checked := checked.push (w.item, some <| match writeFailed outs w, writeFailed outs' w with
          | some _, some later => later
          | none, some later => s!"{why}, and writing it again failed ({later})"
          | _, none => s!"{why}, and it changed again after it was written")
    sh ← noteCopyResults sh
  let entries := composingEntries sh.st <| (← quitEntries sh.st).map fun e =>
    match checked.find? (·.1 == e.item) with
    | some (_, none) => { e with copy := .current, why := "" }
    | some (_, some why) => { e with copy := .failed, why }
    | none => e
  let missing := QuitRule.mustName named entries
  if !missing.isEmpty then
    let st := sh.st.uncopiedQuit missing
    return ({ sh with st := st.fitListHint, needFrame := true }, false)
  let copyOf (i : QuitRule.Item) : Option System.FilePath :=
    (plan.wanted.find? (·.1.item == i)).map (·.1.path) <|>
      (plan.skipped.find? (·.item == some i)).bind (·.copy)
  let keep := (QuitRule.keeps named entries).filterMap copyOf
  sh ← clearRecovery sh (keep := some keep)
  -- the copies of what the record named that this shell did not write (an older copy)
  for p in (QuitRule.removes named entries).filterMap copyOf do
    if ← Ideil.Rt.IO.fileExists p then discard <| removeCopy p
  -- the removals that failed earlier (a save's), again
  for (p, _) in ← removeFailures.get do
    if keep.contains p then removeFailures.modify (·.filter (·.1 != p))
    else discard <| removeCopy p
  let failed ← removeFailures.get
  if failed.isEmpty then
    Ideil.Project.Recovery.releaseOwn
    return (sh, true)
  let recorded ← Ideil.Project.Recovery.markDiscarded (failed.map (·.1))
  if sh.st.quitRemoveTold then return (sh, true)
  let st := sh.st.removeFailedQuit (failed.map (·.2)) recorded
  return ({ sh with st := st.fitListHint, needFrame := true }, false)

/-- Schedules the copies after a change of an unsaved buffer at `now` (ms). They are due
`recoveryMs` after the change, and at most `recoveryMaxMs` after the first change that is not copied
yet. -/
def scheduleRecovery (sh : Shell) (now : Nat) : Shell :=
  let since := sh.recoverSince.getD now
  { sh with recoverSince := some since,
            recoverDue := some (min (now + sh.recoveryMs) (since + sh.recoveryMaxMs)) }

/-- Compares the open tabs (`all`) or the active tab with their files on disk (`RunDisk.decide`):

* It loads again the unmodified tabs whose file changed.
* It shows the notice one time for a modified tab.
* It keeps the text of a tab whose file is gone as unsaved changes.
* It reads the file of a shown tab again after a rename (`RunDisk.reread`), in both groups.
* It reads the file of an unmodified tab again when the path leads to another place than the one at
  which the text was read (`Document.readAt`).
* With `force`, it loads the active tab again even when it is modified (Revert File).

A reloaded active tab goes to the engine immediately, so an audit that follows sees the new text. A
reloaded tab that is not shown has a new text generation. Thus its check mark says "changed since
its last check" until it is shown.

A file that changed and cannot be read now leaves its tab with its text as unsaved changes
(`RunDisk.failedDoc`), at a new generation. The reason is told one time (`RunDisk.failedText`), so
no mark of the earlier text stays. -/
def checkDisk (hooks : Hooks) (sh : Shell) (all force : Bool) : IO Shell := do
  let mut st := sh.st
  let mut changedActive := false
  let mut notices : Array String := #[]
  let mut reloaded : Array String := #[]
  -- with `all` the other editor group's tabs too (a second pass on the swapped state)
  let otherUnread := st.other?.any fun g => g.docs[g.active]?.any (·.unreadPath)
  for pass in [0:(if st.isSplit && (all || otherUnread) then 2 else 1)] do
   if pass == 1 then st := st.swapped
   for i in [0:st.docs.size] do
    unless all || i == st.active do continue
    let d := st.docs[i]!
    let now ← try Ideil.Rt.IO.observe d.doc.path catch _ => pure .absent
    let mut action := RunDisk.decide d now (force && i == st.active && pass == 0)
    let moved ← if action != .keep || d.unreadPath || d.doc.dirty || d.doc.readAt.isNone ||
        d.isUntitled || d.kind != .text then pure false else
      pure (d.doc.readAt.map (·.place) != some (← Document.placeOf d.doc.path))
    if moved || action == .keep && d.unreadPath && i == st.active then
      -- the first read under a new name or at a new place: the same bytes acknowledge the file,
      -- others are a change
      try
        if let .read doc _ raw ← Document.loadExact d.doc.path then
          match RunDisk.reread d now raw doc.readAt with
          | some (d', changed) =>
            st := { st with docs := st.docs.set! i d' }
            if changed then notices := notices.push (RunDisk.noticeText d')
            -- (the engine asks workspace trust about the new place)
            if moved && i == st.active && pass == 0 then changedActive := true
          | none => action := .reload
        else action := .reload
      catch _ => action := .reload
    match action with
    | .keep => pure ()
    | .notice =>
      notices := notices.push (RunDisk.noticeText d)
      let t := match now with | .file id | .other id => some id.mtime | .absent => none
      st := { st with docs := st.docs.set! i { d with diskNoticed := t } }
    | .gone =>
      notices := notices.push (RunDisk.goneText d)
      st := { st with docs := st.docs.set! i (RunDisk.goneDoc d) }
    | .reload =>
      -- a read that fails keeps the tab's text, says why once, and makes the next save ask; the
      -- text is a new version (`EditorDoc.withText`), so no mark of the file's text stays on it
      let failed (why : String) : Array String × State :=
        (notices.push (RunDisk.failedText d why),
          { st with docs := st.docs.set! i ((RunDisk.failedDoc d now why).withText d.buf) })
      try
        match ← Document.loadExact d.doc.path with
        | .read doc buf raw =>
          let reloadedDoc := (RunDisk.reloadDoc d doc buf).readText raw
          st := { st with docs := st.docs.set! i reloadedDoc }
          reloaded := reloaded.push d.tabName
          if doc.leanDiffers then
            notices := notices.push (State.loneCrMessage d.tabName d.readOnly)
          if i == st.active && pass == 0 then changedActive := true
        | .failed doc => (notices, st) := failed (doc.loadError.getD "read failed")
        | .absent _ => (notices, st) := failed "file disappeared during reload"
      catch e => (notices, st) := failed (toString e)
   if pass == 1 then st := st.swapped
  if !reloaded.isEmpty then
    st := { (st.setGit fun g => { g with want := true }) with
      message := s!"Reloaded from disk: {", ".intercalate reloaded.toList}" }
  if let some n := notices.back? then st := st.withMessage n
  let now ← IO.monoMsNow
  let sh := { sh with st, needFrame := sh.needFrame || !reloaded.isEmpty || !notices.isEmpty,
                      diskCheckAt := now, diskCheckFor := (st.active, st.doc.path.toString) }
  if changedActive then hooks.onDocReloaded sh.st
  return sh

/-- A saved file tab shows `path` if the normalized spellings agree or the real paths agree
(`/tmp/x` and `/private/tmp/x`, a folder through a symbolic link). The real paths are computed one
time here (IO), so the predicate of the reducer stays pure. -/
def sameOpenFile (cwd : System.FilePath) (st : State) (path : System.FilePath) :
    IO (EditorDoc → Bool) := do
  let abs := Path.absOf path cwd
  let realOr (p : System.FilePath) : IO System.FilePath := try IO.FS.realPath p catch _ => pure p
  let rp ← realOr abs
  let mut aliases : Array System.FilePath := #[]
  for d in st.allDocs do
    if d.isUntitled then continue
    let a := Path.absOf d.doc.path cwd
    if a != abs && (← realOr a) == rp then aliases := aliases.push d.doc.path
  return fun d => !d.isUntitled &&
    (Path.absOf d.doc.path cwd == abs || aliases.contains d.doc.path)

end Ideil.UI
