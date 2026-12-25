/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.Core.SavedTab
import Ideil.Rt.CheckedWrite
import Ideil.Rt.SharedRuntime
import Std.Sync.Mutex

/-!
# Documents on disk: load and save

`Document.load` and the saves below read and write the file behind a buffer through `Ideil.Rt.IO`.
They use the rules of `Ideil.Core.Document`:

* the final newline and the end-of-line sequence (one per document, `Document.decode`);
* the identity of the file recorded at load. It refuses to overwrite a file that changed on disk. It
  also refuses to overwrite a file that came into view at a path that the tab knew as empty;
* the load error, which refuses each save;
* the origin of the text (`Document.readAt`), which workspace trust asks about.

`loadExact` also preserves the original UTF-8 text. A tab registers a frozen image and `savePending`
writes that image, with every line end as it was. `saveImage` writes the first image of a tab
without one, and the file of Replace in Files. `save` writes the uniform text of a buffer. No
program of the product calls it: the tests write files with it through the same checked write.

Each save writes through `Ideil.Rt.IO.writeChecked`. The names stay in the `Ideil.Core.Document`
namespace, so `d.save b` works on a document. The module is a project service because it does IO,
which the pure layers below it must not do.
-/

namespace Ideil.Core

namespace Document

/-- The modification time of `path` as `(seconds, nanoseconds)`, `none` when it does not exist. -/
def mtimeOf (path : System.FilePath) : IO (Option (Nat × Nat)) :=
  Ideil.Rt.IO.mtime? path

/-- One-line reason for a failed read. -/
def loadErrorText (path : System.FilePath) (e : IO.Error) : IO String := do
  if ← Ideil.Rt.IO.isDir path then return "is a directory"
  let s := toString e
  if (s.splitOn "UTF-8").length > 1 || (s.splitOn "UTF8").length > 1 then
    return "not valid UTF-8 text"
  return s

/-- The result of a read. Only a successful read supplies a baseline for a saved tab. -/
inductive ExactRead where
  /-- A missing path, with no load error. -/
  | absent (doc : Document)
  /-- A refused read or invalid UTF-8. The document records the load error. -/
  | failed (doc : Document)
  /-- File identity, decoded buffer and the exact text before newline conversion. -/
  | read (doc : Document) (buf : Buffer) (raw : String)

/-- The place of the file that `path` leads to, as `Document.readAt` records it. -/
def placeOf (path : System.FilePath) : IO System.FilePath :=
  return (← Ideil.Rt.IO.exactPath? path).getD nowhere

/-- The largest text whose digest an origin has, in bytes. Workspace trust asks about a larger
one. -/
def digestCap : Nat := 16 * 1024 * 1024

/-- The origin of a text whose file at `place` has the bytes `bytes`. -/
def originOf (place : System.FilePath) (bytes : ByteArray) : TextOrigin :=
  { place, digest := if bytes.size ≤ digestCap then some (Ideil.Rt.sha256Bytes bytes) else none }

/-- The place of the text that a save wrote to `path` as the file `id`: that of `path` now
(`placeOf`), when that very file is there. Else a link in `path` got another target meanwhile, or
another program wrote the file, and the place is `nowhere`. The next look at the disk reads the file
again then. -/
def placeOfSaved (path : System.FilePath) (id : FileId) : IO System.FilePath := do
  let place ← placeOf path
  -- (the save is done: an error here must not make it a failed one)
  match ← try Ideil.Rt.IO.observe place catch _ => pure .absent with
  | .file now => return if now == id then place else nowhere
  | _ => return nowhere

/-- Reads the file of `path` with `read`, and gives what it read with the place of the file
(`placeOf`). The file is read by its physical path, and the path is looked up again after that. Thus
the two belong together also when a symbolic link in `path` gets another target meanwhile. The place
is `nowhere` when the path does not hold still. -/
def readPlaced {α : Type} (path : System.FilePath) (read : System.FilePath → IO α) :
    IO (α × System.FilePath) := do
  for _ in [0:3] do
    let place ← placeOf path
    if place == nowhere then break
    let x ← read place
    if (← placeOf place) == place then return (x, place)
  return (← read path, nowhere)

/-- Read the file once. The raw text, the file identity and the place come from the same read
(`readPlaced`). -/
def loadExact (path : System.FilePath) : IO ExactRead := do
  let displayName := relativeName (← IO.currentDir) path
  let (found, place) ← readPlaced path fun p => Ideil.Rt.IO.readUser p
  match found with
  | .absent => return .absent { path, displayName }
  | .refused r =>
    let loadError := some (match r with | .dir => "is a directory" | r => r.text)
    return .failed { path, displayName, existed := true, loadError }
  | .ok bytes st =>
    try
      let raw ← Ideil.Rt.IO.decodeUtf8 path.toString bytes
      let x := decode raw
      let doc := { x.doc path displayName with readAt := some (originOf place bytes) }
      return .read (doc.withFile (Ideil.Rt.IO.Stat.fileId st)) x.buf raw
    catch e =>
      let loadError := some (← loadErrorText path e)
      return .failed { path, displayName, existed := true, loadError }

/-- Loads `path` (`Document.decode`, `Decoded.doc`). A file that Lean reads as a different text
than the buffer (`Document.leanDiffers`) opens with a change to save. A missing file gives an empty
buffer. A file that cannot be read gives an empty
buffer with `loadError`. `Ideil.Rt.IO.readUser` reads the file, so no path stalls the caller.
These get an immediate answer, with the reason as the load error: a directory, a FIFO, a device,
a socket, a symbolic link loop. A file over `Ideil.Rt.IO.userFileMax` bytes also gets one. -/
def load (path : System.FilePath) : IO (Document × Buffer) := do
  match ← loadExact path with
  | .absent d | .failed d => return (d, {})
  | .read d buf _ => return (d, buf)

/-- The outcome of `save` when it did not throw. -/
inductive SaveResult where
  /-- Written. `d` is the document with the identity of the file written (`Document.saved`). It is
  not dirty, unless Lean reads the written text differently (`Document.encodeDiffers`). -/
  | saved (d : Document)
  /-- Nothing was written. The path holds a file that the document did not record (`found`). The
  file changed after it was loaded or last saved, or it came into view where there was none. -/
  | changedOnDisk (found : Found)

/-- True if `p` can name a file to write. Such a path is not empty, and it is not the `web:<n>` of a
web tab. It is also not the pseudo-name of a special tab (`<Welcome>`, `<Color Theme>`: `<…>`). -/
def isFilePath (p : System.FilePath) : Bool :=
  let s := p.toString
  let n := (p.fileName.getD s)
  !s.isEmpty && !(n.startsWith "<" && n.endsWith ">") && !s.startsWith "web:"

private def writeText (d : Document) (text : Unit → String) (recorded : Recorded) (create : Bool) :
    IO (Except Found FileId) := do
  unless isFilePath d.path do
    throw (IO.userError s!"{d.displayName} is not a file; nothing was written")
  if let some e := d.loadError then
    throw (IO.userError s!"{d.displayName} was not loaded ({e}); not overwriting it")
  let bytes := (text ()).toUTF8
  match ← Ideil.Rt.IO.writeChecked d.path bytes recorded create with
  | .written id =>
    return .ok id
  | .conflict found => return .error found
  | .refused why => throw (IO.userError s!"{d.displayName} {why}; nothing was written")

/-- Serialize tab publication and closed-file replacement, including aliases of one file.
Hold the lock through the acknowledgment of a tab. -/
builtin_initialize publicationLock : Std.Mutex Unit ← Std.Mutex.new ()

/-- Publish a prepared image for a tab with no acknowledgment. Check the destination and
the recorded file just as for a pending save. Only success establishes a baseline. -/
def saveImage (d : Document) (key : TabKey) (image : FileImage)
    (recorded : Recorded := d.recorded) (create : Bool := true) : IO (Except Found FileId) := do
  unless key.destination == d.path do
    throw (IO.userError s!"{d.displayName} has a different destination")
  writeText d (fun _ => image.baseline.text) recorded create

/-- Write the registered request only when its key, path and serial match the current tab.
The caller must serialize dispatch and completion for the destination, including aliases, and
supply the latest tab at dispatch. A conflict returns the observed file. A refusal throws.
Only `.ok` supplies a new identity and permits a successful `SavedTab.Event.finish` on the
latest live tab. This operation never marks the buffer clean. -/
def savePending (d : Document) (tab : SavedTab) (key : TabKey) (serial : Nat)
    (recorded : Recorded := d.recorded) (create : Bool := true) : IO (Except Found FileId) := do
  let some request := tab.pending
    | throw (IO.userError s!"{d.displayName} has no pending write")
  unless key = tab.key ∧ key.destination = d.path ∧ serial = tab.serial ∧
      request.key = key ∧ request.serial = serial do
    throw (IO.userError s!"{d.displayName} has a different pending write")
  writeText d (fun _ => request.image.baseline.text) recorded create

/-- Writes the uniform text of the buffer (`encode`) through `Ideil.Rt.IO.writeChecked`, against
`recorded`. The programs of the product write with `savePending` and `saveImage`. By default,
`recorded` is what `d` recorded at the load or the last save (`Document.recorded`). An answer of
Overwrite gives the file that the conflict found (`Recorded.ofFound`). These rules apply:

* when nothing is at the path, the file is created (with `create := false`, it is
  `changedOnDisk .absent` instead, and nothing is written);
* when the recorded file is there, it is replaced;
* any other file there is `changedOnDisk`, and nothing is written.

It throws, and writes nothing, in these cases:

* a path that is not the path of a file (`isFilePath`: a special tab is never written to disk
  under its pseudo-name);
* a document that failed to load;
* a path that holds no regular file (a folder, a dangling link), or a file that `writeChecked`
  refuses to write. -/
def save (d : Document) (b : Buffer) (recorded : Recorded := d.recorded) (create : Bool := true) :
    IO SaveResult := do
  match ← writeText d (fun _ => encode b d.finalNewline d.crlf) recorded create with
  | .ok id =>
    let readAt ← placeOfSaved d.path id
    return .saved { (d.saved b).withFile id with readAt := some { place := readAt } }
  | .error found => return .changedOnDisk found

end Document

end Ideil.Core
