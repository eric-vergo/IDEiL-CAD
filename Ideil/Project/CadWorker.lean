/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Std.Data.HashMap
import Std.Sync.Mutex
import Ideil.Core.Hex
import Ideil.Engine.PrintAnswer
import Ideil.Engine.StepAnswer
import Ideil.Engine.Supervised
import Ideil.Project.CacheDir
import Ideil.Project.ConfigDir
import Ideil.Project.Engines
import Ideil.Rt.IO
import Ideil.Rt.Permit
import Ideil.Rt.SharedRuntime
import Ideil.Rt.TestHooks
import Ideil.UI.Image

/-!
# The CAD worker and its supervisor

A document that a viewport shows as geometry gets a second engine process: its CAD worker
(`Ideil.Engine.Worker.Args.cad`, answers in `Ideil.Engine.CadAnswer`). It runs on the shared
runtime as the document's main worker does, so the kernel that comes with the app runs natively in
it, and it elaborates the same text. A `Session` is the supervisor of one document's CAD worker, on
the side of the GUI. The design is in `docs/design/cad-worker.md`.

* **On demand.** A session starts no process when it opens. The first request starts the worker
  (`Session.ensure`); `Session.close` ends it when no viewport needs it any more.
* **Trust.** The workspace-trust gate of the engine is asked before each start of the worker
  (also by the supervised engine itself, `Supervised.State.gate`), before each text that is handed
  to it (`Session.update`), and again before an answer is given (`Session.refusal`). A folder that
  trust refuses gets no worker and no geometry. `stopRefused` (called when trust is withdrawn) ends
  the worker of each session whose folder trust now refuses, and closes the session.
* **Imports.** The worker asks Lake before it imports the CAD library, as each engine does. When
  Lake does not confirm the import, nothing is computed over it, and the request gets the reason.
  The next request asks Lake again with a new worker. A worker from before a change of the project
  is replaced within the request (`Session.ready`). `Session.stale?` tells a viewport that the
  project changed since its last answer.
* **Stale and late answers.** leancad's computations cannot be stopped, so the supervisor ends the
  whole worker process (`SIGKILL`, `Supervised.Handle.kill`): at once when the document moves on
  while a scene or a picture of an older version is being computed (`Session.update`), and when an
  answer does not come within the bound (`Config.sceneMs`, `Config.lateMs`), or when the worker ends
  by itself while it elaborates (`Supervised.Handle.ended?`). The next request starts a fresh
  worker, also after a worker ended by itself while it was idle. Neither end depends on the worker's
  cooperation: the
  signal comes first and takes no lock, and the rest of the end runs in a task of its own
  (`Session.endWorker`), so a close, Stop Trusting and the quit do not wait for the worker. A worker
  that does not read a text handed to it within `Config.writeMs` is ended. The worker keeps the
  pipes of its protocol from the processes that its elaboration starts
  (`Ideil.Engine.Worker.protocolFds`), so its end ends its output, and a write to it then fails and
  frees the writer.
* **Threads.** `Session.solids` and `Session.fetch` wait for the worker (up to their bounds), and
  `Session.update` writes the text to it (up to `Config.writeMs`): callers run them off the UI
  thread.
* **Newest request only.** A request waits for the one in flight; when a newer one came meanwhile,
  it gives up (`supersededText`).
* **Files.** The worker writes each scene and picture into this instance's folder (`folder`), a
  folder of `cad-scenes` in IDEiL's cache folder (`root`) made with mode 0700 and held open by its
  descriptor. The session takes only the hash from the answer, checks that it is 64 lowercase hex
  digits, reads the file relative to the descriptor (a regular file, no link, at most a cap),
  compares the SHA-256 of the bytes with the name, and gives the bytes, not a path. A file that is
  not there is asked for again, at most `Config.reasks` times, and then the request fails with a
  plain message (`missingText`). Files are counted per use and removed when no session uses them
  (`Session.release`); the folder is removed at quit (`closeAll`), and folders of instances whose
  process is gone are removed when the folder is made (`sweep`).
* **Generations.** Each answer names the document version it describes (`Answer.version`);
  `Session.isCurrent` tells a viewport whether it still describes the document, and whether its
  folder is still trusted.

## Main definitions

* `Ideil.Project.CadWorker.Session`, `Ideil.Project.CadWorker.Session.openFor`: a document's
  session.
* `Ideil.Project.CadWorker.Session.solids`, `Ideil.Project.CadWorker.Session.fetch`: the requests.
* `Ideil.Project.CadWorker.stopRefused`, `Ideil.Project.CadWorker.closeAll`: for the shell.
-/

namespace Ideil.Project.CadWorker

open Ideil.Engine Ideil.Engine.Protocol

/-! ## The folder of the files -/

/-- `c/ideil_recdir.c`: holds the folder `name` relative to the held folder `dfd` (`2^64 - 1`: a
path), made with mode 0700 when `create`, never through a link, owned by this user. -/
@[extern "ideil_dir_hold"]
private opaque dirHoldRaw (dfd : UInt64) (name : @& String) (create : Bool) : IO UInt64

/-- `c/ideil_recdir.c`: a regular file `name` of the held folder (at most `max` bytes), read without
following a link and without blocking. -/
@[extern "ideil_at_read"]
private opaque atRead (dfd : UInt64) (name : @& String) (max : UInt64) : IO ByteArray

/-- `c/ideil_recdir.c`: `name` removed from the held folder (never what a link names). -/
@[extern "ideil_at_unlink"] private opaque atUnlink (dfd : UInt64) (name : @& String) : IO Unit

/-- The folder of the scene files of all instances: `cad-scenes` in IDEiL's cache folder
(`CacheDir.dirFor`, with no variable of its own), `none` when the rule gives no folder. -/
def root : IO (Option System.FilePath) := do
  return CacheDir.dirFor "cad-scenes" none (← IO.getEnv "IDEIL_CONFIG") (← Ideil.Rt.IO.homeDir?)
    (← IO.getEnv "XDG_CACHE_HOME") System.Platform.isOSX (← IO.getEnv "IDEIL_HOME")

/-- This instance's folder, held open: its path, its descriptor, and its device and inode when it
was opened. -/
structure Folder where
  /-- The folder's path, which the worker writes to. -/
  path : System.FilePath
  /-- The descriptor that every read goes through. -/
  fd : UInt64
  /-- The device of the folder that was opened. -/
  dev : Nat
  /-- Its inode. -/
  ino : Nat
  deriving Inhabited

/-- This instance's folder, once it is held. -/
initialize folderRef : IO.Ref (Option Folder) ← IO.mkRef none

/-- Held while this instance's folder is looked for, made or removed, so that two calls at the same
time cannot make two. -/
builtin_initialize folderLock : Std.Mutex Unit ← Std.Mutex.new ()

/-- Why there is no folder for the files when the cache rule gives none. -/
def offText : String :=
  "IDEiL's cache folder is off (IDEIL_HOME or IDEIL_CONFIG), so no geometry is shown"

/-- The process id of an instance folder named `<pid>-<8 lowercase hex digits>`, else `none`. -/
def instancePid? (name : String) : Option Nat :=
  match name.splitOn "-" with
  | [p, r] =>
    if r.length == 8 && r.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) then p.toNat?
    else none
  | _ => none

/-- Removes the instance folders in `r` whose process is gone. A folder whose process cannot be
probed stays. -/
def sweep (r : System.FilePath) : IO Unit := do
  let me ← ConfigDir.selfPid
  for n in ← (try Ideil.Rt.IO.listDir r catch _ => pure #[]) do
    let some pid := instancePid? n | continue
    if pid == me || pid == 0 then continue
    let gone ← try pure ((← Ideil.Rt.IO.probeProcess pid) == .gone) catch _ => pure false
    if gone then try Ideil.Rt.IO.removeAll (r / n) catch _ => pure ()

/-- True if the folder at `f`'s path is still the one that was opened (a real folder, the same
device and inode). -/
def Folder.current (f : Folder) : IO Bool := do
  try
    let st ← Ideil.Rt.IO.lstat f.path
    return st.kind == .dir && st.dev == f.dev && st.ino == f.ino
  catch _ => return false

/-- `hold`, for a caller that has `folderLock`. -/
private def holdLocked (r : System.FilePath) : IO (Except String Folder) := do
  if let some f ← folderRef.get then
    return .error s!"the folder {f.path} already holds this instance's CAD files"
  try
    if let some up := r.parent then Ideil.Rt.IO.mkdirAll up
    let rfd ← dirHoldRaw 0xFFFFFFFFFFFFFFFF r.toString true
    let name := s!"{← ConfigDir.selfPid}-{Ideil.Core.Hex.hexLower
      ((← IO.getRandomBytes 4).foldl (fun n b => n * 256 + b.toNat) 0) 8}"
    let fd ← try
        sweep r
        dirHoldRaw rfd name true
      finally discard <| Ideil.Rt.IO.sysClose rfd
    let st ← (⟨fd⟩ : Ideil.Rt.IO.Fd).stat
    let f : Folder := { path := r / name, fd, dev := st.dev, ino := st.ino }
    folderRef.set (some f)
    return .ok f
  catch e => return .error s!"no folder for the CAD files in {r}: {e}"

/-- Holds a new instance folder in `r`: `r` made (its parents as needed, itself with mode 0700)
and opened without following a link, the folders of gone instances removed (`sweep`), and a new
folder `<pid>-<random>` made in it with mode 0700, held open and kept as this instance's folder
(`closeAll` removes it). When a folder is held already, that one stays and the answer is an error,
before anything is made; of two calls at the same time one makes the folder and the other gets the
error (`folderLock`). `folder` does the same with `root`; a test calls it with a temporary folder,
so that no file of its workers lands in the user's cache folder. -/
def hold (r : System.FilePath) : IO (Except String Folder) :=
  folderLock.atomically (holdLocked r)

/-- This instance's folder: the one held before, else a new one in the folder that `root` gives
(`hold`). The error says why there is none: the cache rule gives no folder, or the folder was moved
or replaced. Calls at the same time all get the one folder (`folderLock`). -/
def folder (root : IO (Option System.FilePath) := root) : IO (Except String Folder) :=
  folderLock.atomically do
    if let some f ← folderRef.get then
      if ← f.current then return .ok f
      return .error "the folder of the CAD files was moved or replaced while IDEiL ran"
    let some r ← root | return .error offText
    holdLocked r

/-- True if `s` is a SHA-256 as the worker names its files: 64 lowercase hex digits. -/
def isHash (s : String) : Bool :=
  s.length == 64 && s.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')

/-- What a read of an answer's file found. -/
inductive Found where
  /-- The bytes, whose SHA-256 is the answer's. -/
  | ok (b : ByteArray)
  /-- No file of that name. -/
  | missing
  /-- A file that is not taken, with why. -/
  | refused (why : String)

/-- The test faults of the session, which only the test build reads (`Ideil.Rt.TestHooks`, `fault`):
`cad-file-vanish` removes each file before it is read, `cad-file-alter` changes one byte of what
was read, and `cad-start-pause` waits `faultHangMs` (default 60 000 ms) after the worker's process
started and before the session records it (`Session.ensure`). -/
def fault? : IO (Option String) := Ideil.Rt.TestHooks.get .fault

/-- The file `<sha>.<ext>` of `f`, read relative to its descriptor without following a link (a
regular file of at most `max` bytes), and taken only when the SHA-256 of its bytes is `sha`. -/
def readFile (f : Folder) (sha ext : String) (max : Nat) : IO Found := do
  unless isHash sha do
    return .refused "the CAD worker named its file with something other than a hash"
  let name := s!"{sha}.{ext}"
  let fault ← fault?
  if fault == some "cad-file-vanish" then try atUnlink f.fd name catch _ => pure ()
  match ← (atRead f.fd name (max + 1).toUInt64).toBaseIO with
  | .error (.noFileOrDirectory ..) => return .missing
  | .error e => return .refused s!"the CAD worker's file was not read: {e}"
  | .ok b =>
    if b.size > max then return .refused s!"the CAD worker's file is larger than {max} bytes"
    let b := if fault == some "cad-file-alter" && b.size > 0 then
      b.set! (b.size - 1) (b.get! (b.size - 1) ^^^ 1) else b
    if Ideil.Rt.sha256Bytes b != sha then
      return .refused "the CAD worker's file does not match its hash, so it is not shown"
    return .ok b

/-- How many sessions use each file of this instance's folder, by name. -/
initialize uses : IO.Ref (Std.HashMap String Nat) ← IO.mkRef {}

/-- Counts one more use of the file `name`. -/
def use (name : String) : IO Unit :=
  uses.modify fun m => m.insert name (m.getD name 0 + 1)

/-- Counts one use less of the file `name`, and removes the file when none is left. -/
def unuse (name : String) : IO Unit := do
  let left ← uses.modifyGet fun m =>
    let n := m.getD name 0 - 1
    (n, if n == 0 then m.erase name else m.insert name n)
  if left == 0 then
    if let some f ← folderRef.get then
      if ← f.current then try atUnlink f.fd name catch _ => pure ()

/-- Removes the file `name` of an answer that was refused, unless a session uses it. `name` is a
hash and an extension (the caller checked the hash with `isHash`). -/
def dropFile (name : String) : IO Unit := do
  if (← uses.get).contains name then return
  if let some f ← folderRef.get then
    if ← f.current then try atUnlink f.fd name catch _ => pure ()

/-- True if `fr` is the frame of a picture as `Protocol.CadFile.frame` gives it: thirteen finite
numbers, of which the last two (the half width of the picture and the width of a pixel) are
positive. -/
def frameOk (fr : Array Float) : Bool :=
  fr.size == 13 && fr.all (fun x => !x.isNaN && !x.isInf) && fr[11]! > 0 && fr[12]! > 0

/-- Check the right-handed screen axes, the requested directions and pixel spacing.
The frame uses binary64 words, so the step calculation can be compared without rounding. -/
def matchesCamera (fr : Array Float) (way : Array UInt64) (size : Nat) : Bool := Id.run do
  if !frameOk fr || size == 0 || size > 1024 then return false
  let #[x, y, z, u, v, w] := way.map Float.ofBits | return false
  let close (a b : Float) := (a - b).abs ≤ 1e-10
  return fr[6]! == x && fr[7]! == y && fr[8]! == z &&
    close (x * x + y * y + z * z) 1 && close (u * u + v * v + w * w) 1 &&
    close (x * u + y * v + z * w) 0 &&
    close fr[3]! u && close fr[4]! v && close fr[5]! w &&
    close fr[0]! (y * w - z * v) && close fr[1]! (z * u - x * w) && close fr[2]! (x * v - y * u) &&
    (2 : Float) * fr[11]! / size.toFloat == fr[12]!

/-- Only a checked scene can have marks, one binary digit per edge point.
The point limit is the scene decoder's limit. -/
def marksOk (hash : String) (points : Nat) (f : CadFile) : Bool :=
  f.sceneHash == hash && (if hash.isEmpty then points == 0 else isHash hash) &&
    points ≤ 1048576 && f.marks.utf8ByteSize == points &&
    f.marks.all (fun m => m == '0' || m == '1')

/-- True if `p` is a place of the text whose lines are `lines`: one of its lines, and a column at
most the length of that line in characters. -/
def posIn (lines : Array String) (p : Pos) : Bool :=
  match lines[p.line]? with
  | some l => p.col ≤ l.length
  | none => false

/-- `c` with its range kept only when the range is a range of `text` (`posIn`, its start not after
its stop): the worker runs the folder's code, so the range is not taken on its word. -/
def checkRange (text : String) (c : CadSolid) : CadSolid :=
  let lines := (text.splitOn "\n").toArray
  match c.range? with
  | some r =>
    if posIn lines r.start && posIn lines r.stop && compare r.start r.stop != .gt then c
    else { c with range? := none }
  | none => c

/-! ## Sessions -/

/-- The bounds of a session. -/
structure Config where
  /-- How long an answer that needs the boundary of a solid may take, in milliseconds, before the
  supervisor ends the worker: a scene, a picture, a STEP file, the state of a feature, the names of
  its faces. A cube that one feature cuts from six sides into 27 bodies, each with arcs, takes
  the largest part of it on a busy computer: the bodies are worked out before the first one is
  drawn. -/
  sceneMs : Nat := 120000
  /-- How long a part of several bodies may go without a further body, in milliseconds, before the
  drawing is given up (`Session.drew`). Its scene comes in many answers, each in about a second. The
  user sees how many bodies are there and can stop it, so the bound is long. -/
  bodyWaitMs : Nat := 600000
  /-- How long another answer about the document may take, in milliseconds: links, a sketch,
  the change of a feature. -/
  lateMs : Nat := 30000
  /-- How long the list of solids may take, in milliseconds. -/
  listMs : Nat := 20000
  /-- How long a request waits for the elaboration of the document, in milliseconds, before the
  supervisor ends the worker. The time of the import does not count, but an import that stands
  still for so long is ended too (`Progress`). -/
  elabMs : Nat := 300000
  /-- How long the import of a document may take in all, in milliseconds, also when it moves on.
  An initializer of an imported module that does not end is stopped by this bound. -/
  importMs : Nat := 1800000
  /-- The time between two looks at an import, in milliseconds (`Progress.look`). -/
  lookMs : Nat := 1000
  /-- How many times a file that is not there is asked for again. -/
  reasks : Nat := 3
  /-- How long a text handed to the worker may wait for the worker to read it, in milliseconds,
  before the supervisor ends the worker (`Supervised.State.writeDeadlineMs?`). -/
  writeMs : Nat := Client.writeDeadlineMs
  /-- The engine's goal timeout, in milliseconds. -/
  goalTimeoutMs : Nat := 5000
  /-- The largest scene file read, in bytes (`CadView.Scene.maxFileBytes`, 64 MiB). -/
  sceneMaxBytes : Nat := 64 * 1024 * 1024
  /-- The largest picture file read, in bytes. -/
  pictureMaxBytes : Nat := 16 * 1024 * 1024
  /-- The largest STEP file read, in bytes. -/
  stepMaxBytes : Nat := 64 * 1024 * 1024
  /-- How long the files of an export may take, in milliseconds: long, as the user can stop them
  (`Session.interrupt`). -/
  printMs : Nat := 1800000
  /-- The largest file for a 3D printer read, in bytes. -/
  printMaxBytes : Nat := 512 * 1024 * 1024
  deriving Inhabited

/-- A running CAD worker. -/
structure Running where
  /-- Its engine. -/
  eng : Engine
  /-- Its handle. -/
  handle : Supervised.Handle
  /-- The version of the document that it was last given. -/
  given : IO.Ref Nat
  /-- When it was started (`IO.monoMsNow`). -/
  startMs : Nat
  /-- The run of the engine (`Engine.EngineStatus.run`) whose import is known to be over. -/
  imported : IO.Ref (Option Nat)

/-- The CAD view requests a deviation of one thousandth of the longest box side. -/
def sceneDivisions : Nat := CadAnswer.viewDivisions

/-- What a request asks for. -/
inductive Kind where
  /-- The scene of `decl` at the given number of divisions of the longest box side. See
  `Protocol.Req.cadScene` for the other two. -/
  | scene (decl : Lean.Name) (divisions : Nat) (have_ : Array (UInt64 × UInt64) := #[])
      (whole : Bool := true)
  /-- The picture of the solid `decl` with camera axes `way` and the named scene, without the bodies
  `hidden`. -/
  | picture (decl : Lean.Name) (way : Array UInt64) (size : Nat) (hash : String)
      (points : Nat) (hidden : Array String := #[])
  deriving BEq, Repr, Inhabited

/-- An answer: the bytes of a scene or a picture of one version of the document. -/
structure Answer where
  /-- What was asked. -/
  kind : Kind
  /-- The version of the document that it describes. -/
  version : Nat
  /-- The SHA-256 of the bytes, and the name of the file without its extension. -/
  sha256 : String
  /-- The bytes, checked against the hash (`readFile`); not yet decoded. -/
  bytes : ByteArray
  /-- The frame of a picture (`Protocol.CadFile.frame`); empty for a scene. -/
  frame : Array Float
  /-- The visibility of the edge points. Empty for a scene. -/
  marks : String := ""
  /-- An answer cannot cross a change of worker and hence of project setup. -/
  worker : Nat := 0
  /-- The process run in that worker when the request began. -/
  run : Nat := 0
  deriving Inhabited

/-- The name of an answer's file. -/
def Answer.fileName (a : Answer) : String :=
  match a.kind with
  | .scene .. => s!"{a.sha256}.{CadAnswer.sceneExt}"
  | .picture .. => s!"{a.sha256}.{CadAnswer.pictureExt}"

/-- The most bytes of one entry of `Protocol.CadStepCheck.left`. -/
def maxStepText : Nat := 400

/-- Why the bytes `b` with the check `c?` are not a STEP file that the session gives, or `none`: a
file starts with the first line of the format, and its check has at most `Protocol.maxStepLeft`
short texts. -/
def stepRefusal? (b : ByteArray) (c? : Option Protocol.CadStepCheck) : Option String :=
  if b.extract 0 13 != "ISO-10303-21;".toUTF8 then
    some "the CAD worker's file is not a STEP file, so it is not used"
  else match c? with
  | none => some "the CAD worker's STEP file came without its check, so it is not used"
  | some c =>
    if c.left.size > Protocol.maxStepLeft || c.left.any (·.utf8ByteSize > maxStepText) then
      some "the check of the CAD worker's STEP file is too long, so the file is not used"
    else none

/-- The observation of one shutdown, shared with the cleanup task. -/
structure WorkerEnd where
  /-- Why the session ended the worker. -/
  why : String
  /-- The process id observed before the signal, if already known. -/
  initial : Option Nat
  /-- After engine shutdown, the process ids from the observed start through any replacements,
  in order. A failed start has no id. The outer `none` means cleanup is still pending. -/
  completed : IO.Ref (Option (List (Option Nat)))

/-- A version of the document of a session. -/
structure DocVersion where
  /-- Its number. -/
  version : Nat
  /-- Its text. -/
  text : String
  /-- The place at which the text was read (`Ideil.Core.Document.readAt`), which workspace trust
  asks about before the worker gets the text. -/
  readAt? : Option Ideil.Core.TextOrigin

/-- What a request for the list of solids waits for before the document is elaborated. -/
inductive Loading where
  /-- Lake's answer about the imports, asked at the time `since` (`IO.monoMsNow`). -/
  | lookup (since : Nat)
  /-- The worker's import, waited for since the time `since`: the number of modules that Lake
  names for it (0: not known), and whether modules of Mathlib are among them. -/
  | modules (since count : Nat) (mathlib : Bool)
  deriving BEq, Repr, Inhabited

/-- A scene that is being made. -/
structure Drawing where
  /-- The version of the document. -/
  version : Nat
  /-- What is drawn: the definition and the resolution. -/
  what : String
  /-- When it began, or when its last body came (`IO.monoMsNow`). -/
  since : Nat
  /-- How many bodies are to come, once that is known. -/
  left? : Option Nat := none
  deriving Repr, Inhabited

/-- `d?` after an answer at the time `now`: the scene `what` of `version` still lacks `left?`
bodies. The time counts anew with another scene, with the first number of bodies, and with fewer of
them. -/
def Drawing.after (d? : Option Drawing) (version : Nat) (what : String) (left? : Option Nat)
    (now : Nat) : Drawing :=
  match d?.filter fun d => d.version == version && d.what == what with
  | none => { version, what, since := now, left? }
  | some d =>
    let moved : Bool := match d.left?, left? with
      | some a, some b => b < a
      | none, some _ => true
      | _, none => false
    { d with left? := left?.orElse fun _ => d.left?, since := if moved then now else d.since }

/-- The session of one document's CAD worker (see the module docstring). -/
structure Session where
  /-- The session's number in this process. -/
  id : Nat
  /-- The document. -/
  file : System.FilePath
  /-- The engine gate of the document for a text that was read at a place
  (`EngineBridge.engineGate`): the permit that trust gives for it now, or the refusal. -/
  gateFor : Option Ideil.Core.TextOrigin → IO (Ideil.Rt.Permit .engine)
  /-- Starts a worker with the permit (`Project.createCadWorker` with the gate). -/
  start : Ideil.Rt.Permit .engine → IO (Engine × Supervised.Handle)
  /-- Recheck the workspace and options while the worker is still elaborating. -/
  setupWarning? : IO (Option String) := pure none
  /-- Recheck the settings and the inputs of the finished elaboration, and that the CAD library was
  imported when the document needs it (`ProjectInfo.settingsWarning?`). In a project with a CAD
  library of its own that is not built, the reason names that library (`Bundled.notesFor`). -/
  settingsWarning? : IO (Option String) := pure none
  /-- True if the settings or the inputs of the worker changed since it got them
  (`ProjectInfo.changed?`). -/
  changed? : IO Bool := pure false
  /-- The bounds. -/
  cfg : Config
  /-- The newest version of the document. -/
  doc : IO.Ref DocVersion
  /-- The worker, when one runs. -/
  running : IO.Ref (Option Running)
  /-- One request at a time. -/
  lock : Std.Mutex Unit
  /-- Puts the hand-over of texts to the worker in sequence. -/
  handLock : Std.Mutex Unit
  /-- The number of the newest request. -/
  ticket : IO.Ref Nat
  /-- The version of the scene or picture being computed, when one is. -/
  inFlight : IO.Ref (Option Nat)
  /-- The scene that is being made, also between two requests for its bodies. -/
  drawing : IO.Ref (Option Drawing)
  /-- The workers started so far. -/
  starts : IO.Ref Nat
  /-- The process ids and reason for each worker shutdown. -/
  ended : IO.Ref (Array WorkerEnd)
  /-- For each worker started: the milliseconds from its start to its first finished elaboration. -/
  readyMs : IO.Ref (Array Nat)
  /-- Set by `close`. -/
  closed : IO.Ref Bool
  /-- The files of the answers that this session gave and that are not released. -/
  held : IO.Ref (Array String)
  /-- True if the newest request got no worker because the setup or the imports of the worker did
  not count (`NotReady.outdated`). -/
  refused : IO.Ref Bool
  /-- What the newest request waits for before the document is elaborated, if it does. -/
  loading : IO.Ref (Option Loading)
  /-- What Lake named for the import of the worker (`CadWorker.importPlan`). -/
  importPlan : IO (Nat × Bool) := pure (0, false)

/-- The open sessions of this process. -/
initialize sessions : IO.Ref (Array Session) ← IO.mkRef #[]

/-- The numbers of sessions. -/
initialize sessionCount : IO.Ref Nat ← IO.mkRef 0

/-- The refusal when a newer request came while this one waited. -/
def supersededText : String := "a newer request for this document came, so this one was dropped"

/-- The refusal when the document moved on while its scene or picture was being computed. -/
def staleText : String :=
  "the document changed while this was computed; the CAD worker was ended, and the next request \
  starts a new one"

/-- The refusal after a file that the worker named was not found `n` times. -/
def missingText (n : Nat) : String :=
  s!"the CAD worker's file did not appear after {n} requests, so no geometry is shown"

/-- The refusal when an answer took longer than `ms`. -/
def lateText (what : String) (ms : Nat) : String :=
  s!"the CAD worker gave no {what} within {ms} ms; the worker was ended, and the next request \
  starts a new one"

/-! ### The import -/

/-- How many modules Lake names for the import of `r`, and whether modules of Mathlib are among
them. -/
def importPlan (r : SetupResult) : Nat × Bool :=
  let isMathlib (m : String) := m == "Mathlib" || m.startsWith "Mathlib."
  (r.importArts.size + r.pathModules.size,
    r.importArts.any (isMathlib ·.1) || r.pathModules.any (isMathlib ·.1))

/-- The last look at how far a worker's import is. -/
structure Progress where
  /-- The time of the last look (`IO.monoMsNow`). -/
  lookedMs : Nat
  /-- The time of the last look that found a move. -/
  movedMs : Nat
  /-- The resident memory of the worker at the last look, in KiB. -/
  kb : Nat := 0
  /-- The CPU time of the worker at the last look, in milliseconds. -/
  cpuMs : Nat := 0
  deriving Repr, Inhabited, BEq

/-- The look at the time `now`, with the resident memory (KiB) and the CPU time (ms) of the worker
when the system gives them. An import moves on when, since the last look, the worker used a
twentieth of the time on a processor or its memory grew by 1 MiB: a worker that waits for
something else does neither, and one that reads its files from a busy disk does. -/
def Progress.look (p : Progress) (now : Nat) (sample? : Option (Nat × Option Nat)) : Progress :=
  match sample? with
  | none => { p with lookedMs := now }
  | some (kb, cpu?) =>
    let cpuMs := cpu?.getD p.cpuMs
    let moved := kb ≥ p.kb + 1024 || cpuMs ≥ p.cpuMs + max 1 ((now - p.lookedMs) / 20)
    { lookedMs := now, movedMs := if moved then now else p.movedMs, kb, cpuMs }

/-- The refusal when an import stood still for `ms`. -/
def stillText (ms : Nat) : String :=
  s!"the import of the document stood still for {ms / 1000} s; the worker was ended, and the next \
  request starts a new one"

/-- The refusal when an import took longer than `ms`. -/
def longImportText (ms : Nat) : String :=
  s!"the import of the document was not finished after {ms / 60000} minutes; the worker was ended, \
  and the next request starts a new one"

/-- The refusal of a closed session. -/
def closedText : String := "the CAD view of this document is closed"

/-- A new session for the document `file` at `version` with `text`, which was read at `readAt?`. It
starts no process. `gateFor` is the engine gate of the document, asked before each start and each
text handed over, with the place of the text. -/
def Session.openFor (file : System.FilePath) (version : Nat) (text : String)
    (readAt? : Option Ideil.Core.TextOrigin)
    (gateFor : Option Ideil.Core.TextOrigin → IO (Ideil.Rt.Permit .engine)) (cfg : Config := {}) :
    IO Session := do
  let project ← IO.mkRef (none : Option (ProjectInfo × Engine))
  let doc ← IO.mkRef { version, text, readAt? : DocVersion }
  let gate := do gateFor (← doc.get).readAt?
  let start := fun permit => do
    let (eng, h, info) ← Project.createCadWorker permit file cfg.goalTimeoutMs gate cfg.writeMs
      (text? := some (← doc.get).text)
    project.set (some (info, eng))
    return (eng, h)
  let s : Session := {
    id := ← sessionCount.modifyGet fun n => (n + 1, n + 1)
    file, gateFor, start, cfg
    setupWarning? := do
      let some (info, _) ← project.get | return none
      info.settingsWarning? file
    settingsWarning? := do
      let some (info, eng) ← project.get | return none
      if let some why ← info.settingsWarning? file (some eng) then return some why
      if info.bundled.refused.isEmpty then return none
      return (Bundled.notesFor info.bundled.refused (← eng.diagnostics))[0]?.map (·.message)
    changed? := do
      let some (info, eng) ← project.get | return false
      info.changed? file eng
    importPlan := do
      let some (info, _) ← project.get | return (0, false)
      return ((info.setup?.map CadWorker.importPlan).getD (0, false))
    loading := ← IO.mkRef none
    doc
    running := ← IO.mkRef none
    lock := ← Std.Mutex.new ()
    handLock := ← Std.Mutex.new ()
    ticket := ← IO.mkRef 0
    inFlight := ← IO.mkRef none
    drawing := ← IO.mkRef none
    starts := ← IO.mkRef 0
    ended := ← IO.mkRef #[]
    readyMs := ← IO.mkRef #[]
    closed := ← IO.mkRef false
    held := ← IO.mkRef #[]
    refused := ← IO.mkRef false
  }
  sessions.modify (·.push s)
  return s

/-- The engine gate for the newest text of the document. -/
def Session.gate (s : Session) : IO (Ideil.Rt.Permit .engine) := do
  s.gateFor (← s.doc.get).readAt?

/-- Why the document gets no worker and no geometry now (the gate's refusal), or `none`. -/
def Session.refusal (s : Session) : IO (Option String) := do
  try discard s.gate; return none catch e => return some (toString e)

/-- Ends the worker, if one runs: `SIGKILL` at once (`Supervised.Handle.signal`), and a record of
its process id if known and `why`. A task of its own fails the worker's requests with `why`
(`Supervised.Handle.kill`), shuts down the engine and records any intervening replacements.
That part waits for a write to the worker that is under way, and such a write can wait while another
process holds the input of the worker. Thus, a close, Stop Trusting and the quit do not wait
for it. -/
def Session.endWorker (s : Session) (why : String) : IO Unit := do
  s.drawing.set none
  let some r ← s.running.modifyGet (fun r => (r, none)) | return
  let (initial, finish) ← r.handle.observeShutdown
  r.handle.signal
  let completed ← IO.mkRef none
  s.ended.modify (·.push { why, initial, completed })
  discard <| IO.asTask (prio := .dedicated) do
    r.handle.kill why
    r.eng.shutdown
    completed.set (some (← finish))

/-- Hands the newest text to the worker `r` when it has an older one, after the gate; a refusal
ends the worker. -/
def Session.handOver (s : Session) (r : Running) : IO Unit :=
  s.handLock.atomically (m := IO) do
    let d ← s.doc.get
    if (← r.given.get) == d.version then return
    match ← (s.gateFor d.readAt?).toBaseIO with
    | .ok _ =>
      r.given.set d.version
      r.eng.update d.version d.text
    | .error e => s.endWorker s!"workspace trust refuses the folder: {e}"

/-- The document is now at `version` with `text`, which was read at `readAt?`. When a scene or a
picture of an older version is being computed, the worker is ended at once (its answer would be
stale); else a running worker gets the text (after the gate). The same holds between two requests
for the bodies of a scene (`drawing`), because the worker goes on with them. With `keep` the worker
keeps its work: the new text begins with the text that the worker has, so the part is the same. The
call then lets the request under way end first.

The caller gives each new text a version greater than any it gave before: an answer is current
for the version it names (`Session.isCurrent`), and a text under a version that the worker already
has is not handed over. The call writes the text to the worker and can take up to
`Config.writeMs`, so it runs off the UI thread. -/
def Session.update (s : Session) (version : Nat) (text : String)
    (readAt? : Option Ideil.Core.TextOrigin) (keep : Bool := false) : IO Unit := do
  if keep then
    -- (a request for bodies is answered in about a second)
    for _ in [0:250] do
      if (← s.inFlight.get).isNone then break
      IO.sleep 20
  s.doc.set { version, text, readAt? }
  if let some v ← s.inFlight.get then
    if v < version then
      s.endWorker "the document moved on"
      return
  if keep then s.drawing.modify (·.map ({ · with version, left? := none }))
  else if (← s.drawing.get).any (·.version < version) then
    s.endWorker "the document moved on"
    return
  if let some r ← s.running.get then s.handOver r

/-- The worker, started now when none runs, or when the one that runs has ended by itself
(`Supervised.Handle.hasEnded`, for example while it was idle): the gate first (a refusal starts
nothing), then the worker with the newest text. -/
def Session.ensure (s : Session) : IO (Except String Running) := do
  if ← s.closed.get then return .error closedText
  let permit ← match ← s.gate.toBaseIO with
    | .ok p => pure p
    | .error e => return .error (toString e)
  if let some r ← s.running.get then
    if ← r.handle.hasEnded then s.endWorker "the CAD worker stopped"
    else
      -- Inputs are untracked during an edit. Wait for that version instead
      -- of running the edited commands a second time in a new process.
      let v ← r.given.get
      let finished := (← r.eng.status).finished == some v
      if let some why ← if finished then s.settingsWarning? else s.setupWarning? then
        s.endWorker why
      else return .ok r
  let t0 ← IO.monoMsNow
  s.loading.set (some (.lookup t0))
  let started ← (s.start permit).toBaseIO
  s.loading.set none
  let (eng, handle) ← match started with
    | .ok x => pure x
    | .error e => return .error s!"the CAD worker did not start: {e}"
  -- (a newer text can have come from another place while the worker started)
  let d ← s.doc.get
  if let .error e ← (s.gateFor d.readAt?).toBaseIO then
    eng.shutdown
    return .error (toString e)
  eng.openDoc s.file d.text
  if d.version > 0 then eng.update d.version d.text
  if (← fault?) == some "cad-start-pause" then
    IO.sleep (← Ideil.Rt.TestHooks.nat .faultHangMs 60000).toUInt32
  let r : Running := { eng, handle, given := ← IO.mkRef d.version, startMs := t0,
                       imported := ← IO.mkRef none }
  s.running.set (some r)
  s.starts.modify (· + 1)
  -- a `close` (also Stop Trusting's) that came while the worker started found no worker to end:
  -- this end, or the close's, takes it from `running` and ends it
  if ← s.closed.get then
    s.endWorker "the CAD view closed while its worker started"
    return .error closedText
  return .ok r

/-- Why a worker is not ready for a request. -/
structure NotReady where
  /-- The reason, as the request gets it. -/
  why : String
  /-- The worker finished the text, but its setup or its imports do not count
  (`Session.settingsWarning?`). -/
  outdated : Bool := false
  /-- The project changed since the worker got its setup and its imports (`Session.changed?`). -/
  changed : Bool := false

/-- Waits until the worker states the newest version as finished, and gives that version; the
version follows the document while it waits. The worker is ended when it takes longer than
`Config.elabMs` (or, during its import, when that stands still for so long or takes longer than
`Config.importMs`), when it ended by itself (`Supervised.Handle.ended?`), when its setup or its
imports do not count any more, and when the session was closed. During the import `Session.loading`
says so. A worker that did not import the
CAD library (`Embedded.isCadRefusal`) stays until the next request. It knows the files that the
import looked at (`stale?`). -/
def Session.waitFinished (s : Session) (r : Running) : IO (Except NotReady Nat) := do
  try wait finally s.loading.set none
where wait : IO (Except NotReady Nat) := do
  let begun ← IO.monoMsNow
  -- the bound of the elaboration counts from here: the last move of the import, then its end
  let mut t0 := begun
  let mut look : Progress := { lookedMs := begun, movedMs := begun }
  let first := (← s.readyMs.get).size < (← s.starts.get)
  repeat
    if ← s.closed.get then
      s.endWorker "the CAD view closed"
      return .error { why := closedText }
    unless (← s.running.get).any (·.startMs == r.startMs) do
      return .error { why := "the CAD worker was ended" }
    s.handOver r
    -- (the hand-over can wait for a text that the worker does not read, and a close meanwhile)
    if ← s.closed.get then
      s.endWorker "the CAD view closed"
      return .error { why := closedText }
    let v := (← s.doc.get).version
    let st ← r.eng.status
    if st.finished == some v && (← r.given.get) == v then
      if let some why ← s.settingsWarning? then
        let changed ← s.changed?
        unless Embedded.isCadRefusal why do s.endWorker why
        return .error { why, outdated := true, changed }
      if first then s.readyMs.modify (·.push ((← IO.monoMsNow) - r.startMs))
      return .ok v
    if let some why ← r.handle.ended? then
      s.endWorker "the CAD worker stopped"
      return .error { why := s!"the CAD worker stopped: {why}" }
    let now ← IO.monoMsNow
    -- A worker states a line above 0 once it has the imports, which are at the top.
    if st.progressLine.any (· > 0) then r.imported.set (some st.run)
    let importing := (← r.imported.get) != some st.run
    if !importing then s.loading.set none
    else
      if (← s.loading.get).isNone then
        let (count, mathlib) ← s.importPlan
        s.loading.set (some (.modules begun count mathlib))
      if now ≥ look.lookedMs + s.cfg.lookMs then
        let sample? ← match ← r.handle.pid? with
          | some pid => Ideil.Rt.Proc.sample pid
          | none => pure none
        look := look.look now sample?
        t0 := look.movedMs
      if now - begun > s.cfg.importMs then
        s.endWorker "long import"
        return .error { why := longImportText s.cfg.importMs }
    if now - t0 > s.cfg.elabMs then
      if importing then
        s.endWorker "the import stood still"
        return .error { why := stillText s.cfg.elabMs }
      s.endWorker "late elaboration"
      return .error { why := lateText "elaboration of the document" s.cfg.elabMs }
    IO.sleep 20
  return .error { why := closedText }

/-- The worker with the newest text finished, and the version of that text (`ensure`,
`waitFinished`). A new worker takes the place of one that is outdated (`NotReady.outdated`), once in
a request:

* when the worker is from before the request, or the project changed while it worked
  (`NotReady.changed`);
* when the import of the CAD library needed another setup (`Embedded.cadSetupNeeded`), although the
  lookup for the worker gave no warning. The new worker gets a new lookup.

Else the reason is what Lake says of the project now, or the project changes each time. The request
gets the reason. -/
def Session.ready (s : Session) : IO (Except String (Running × Nat)) := do
  let started ← s.starts.get
  let once : IO (Except NotReady (Running × Nat)) := do
    match ← s.ensure with
    | .error why => return .error { why }
    | .ok r => return (← s.waitFinished r).map (r, ·)
  let again (e : NotReady) : IO Bool := do
    unless e.outdated do return false
    let setup := e.why.startsWith Embedded.cadSetupNeeded
    unless e.changed || (← s.starts.get) == started || (setup && (← s.setupWarning?).isNone) do
      return false
    if setup then
      if let some ws ← engineWorkspace? s.file (toolchain := false) then invalidate ws.root
    return true
  let mut r ← once
  if let .error e := r then
    if ← again e then r ← once
  s.refused.set (match r with | .error e => e.outdated | .ok _ => false)
  return r.mapError (·.why)

/-- Sends `req` about version `v` to the worker and waits at most `ms`. When there is no answer the
worker is ended: the answer is stale when the document moved on meanwhile (`update` then ended the
worker), else late. `kernel` marks a request whose computation a newer version makes stale. -/
def Session.ask (s : Session) (r : Running) (v : Nat) (req : Req) (ms : Nat) (what : String)
    (kernel : Bool) : IO (Except String Resp) := do
  if kernel then s.inFlight.set (some v)
  try
    -- (after `inFlight` is set: an `update` from here on ends the worker)
    if (← s.doc.get).version != v then return .error staleText
    match ← r.handle.call req ms with
    | .ok (.error e) => return .error e
    | .ok resp => return .ok resp
    | .error e =>
      if (← s.doc.get).version != v then
        s.endWorker "the document moved on"
        return .error staleText
      if e == Supervised.noAnswerError then
        s.endWorker s!"no {what} within {ms} ms"
        return .error (lateText what ms)
      -- (the worker's end fails its requests after the report of the end is there)
      let why := (← r.handle.ended?).getD e
      s.endWorker s!"the CAD worker ended: {why}"
      return .error s!"the CAD worker ended without an answer: {why}"
  finally
    if kernel then s.inFlight.set none

/-- Runs `k` as the newest request of the session: after the one in flight, and not at all when a
newer request came meanwhile. -/
def Session.newest {α : Type} (s : Session) (k : IO (Except String α)) : IO (Except String α) := do
  let t ← s.ticket.modifyGet fun n => (n + 1, n + 1)
  s.lock.atomically (m := IO) do
    if (← s.ticket.get) != t then return .error supersededText
    k

/-- The solids of the document at its newest version, which the answer names. -/
def Session.solids (s : Session) : IO (Except String (Nat × Array CadSolid)) := s.newest do
  let (r, v) ← match ← s.ready with | .ok x => pure x | .error e => return .error e
  match ← s.ask r v (.cadSolids v) s.cfg.listMs "list of solids" false with
  | .ok (.cadSolids v' ss) =>
    if v' != v then return .error staleText
    if let some why ← s.refusal then return .error why
    if let some why ← s.settingsWarning? then return .error why
    let d ← s.doc.get
    if d.version != v then return .error staleText
    return .ok (v, ss.map (checkRange d.text))
  | .ok _ => return .error "the CAD worker gave another answer"
  | .error e => return .error e

/-- Lets go of `a`'s file for this session (a newer answer replaces it); the file is removed when
no session uses it. -/
def Session.release (s : Session) (a : Answer) : IO Unit := do
  let had ← s.held.modifyGet fun hs =>
    match hs.idxOf? a.fileName with
    | some i => (true, hs.eraseIdx! i)
    | none => (false, hs)
  if had then unuse a.fileName

/-- The scene or the picture of `k` at the document's newest version: the worker writes its file,
and the session reads it (`readFile`), asking again at most `Config.reasks` times for a file that
is not there. The answer is given only while the document is still at its version and its folder
is trusted; the session then uses its file until `release`. -/
def Session.fetch (s : Session) (k : Kind) : IO (Except String Answer) := s.newest do
  let f ← match ← folder with | .ok f => pure f | .error e => return .error e
  let (r, v) ← match ← s.ready with | .ok x => pure x | .error e => return .error e
  let run ← r.eng.runs
  let (req, ext, max, what) := match k with
    | .scene decl n have_ whole =>
      (Req.cadScene v decl f.path n have_ whole, CadAnswer.sceneExt, s.cfg.sceneMaxBytes, "scene")
    | .picture decl way size hash _ hidden =>
      (Req.cadPicture v decl f.path way size hash hidden, CadAnswer.pictureExt,
        s.cfg.pictureMaxBytes, "picture")
  let mut asked := 0
  repeat
    asked := asked + 1
    match ← s.ask r v req s.cfg.sceneMs what true with
    | .error e => return .error e
    | .ok (.cadFile cf) =>
      let name := s!"{cf.sha256}.{ext}"
      if cf.version != v then
        if isHash cf.sha256 then dropFile name
        return .error staleText
      match ← readFile f cf.sha256 ext max with
      | .refused why =>
        if isHash cf.sha256 then dropFile name
        return .error why
      | .missing => if asked > s.cfg.reasks then return .error (missingText asked)
      | .ok bytes =>
        let frame := if cf.frame.size == 13 then cf.frame.map Float.ofBits else #[]
        if let .picture _ way size hash points _ := k then
          unless matchesCamera frame way size do
            dropFile name
            return .error "the CAD worker's picture has no valid frame, so it is not shown"
          unless marksOk hash points cf do
            dropFile name
            return .error "the CAD worker's edge marks do not match the scene"
        if let some why ← s.refusal then
          dropFile name
          return .error why
        if let some why ← s.settingsWarning? then
          dropFile name
          return .error why
        if (← s.doc.get).version != v then
          dropFile name
          return .error staleText
        if (← r.eng.runs) != run then
          dropFile name
          return .error staleText
        let a : Answer :=
          { kind := k, version := v, sha256 := cf.sha256, bytes, frame, marks := cf.marks,
            worker := ← s.starts.get, run }
        use a.fileName
        s.held.modify (·.push a.fileName)
        -- a close since the check above released the files that it found, but not this one
        if ← s.closed.get then
          s.release a
          return .error closedText
        return .ok a
    | .ok _ => return .error "the CAD worker gave another answer"
  return .error (missingText asked)

/-- The scene `what` of `version` still lacks `left?` bodies (`none`: it is not known how
many). The result is how long no body came, in milliseconds (`Config.bodyWaitMs`). -/
def Session.drew (s : Session) (version : Nat) (what : String) (left? : Option Nat) : IO Nat := do
  let now ← IO.monoMsNow
  let d := Drawing.after (← s.drawing.get) version what left? now
  s.drawing.set (some d)
  return now - d.since

/-- The most files of an export in one answer. -/
def maxPrintFiles : Nat := 1024

/-- The most lines of the words on the files of one answer. -/
def maxPrintWords : Nat := 8192

/-- The most bytes of one line of the words on a file. -/
def maxPrintText : Nat := 1000

/-- Why the bytes `b` are not the file `f` for a 3D printer that the session gives, or `none`: an
STL file has as many bytes as its triangles take, and a 3MF file starts as a zip archive does. -/
def printRefusal? (threeMf : Bool) (f : Protocol.CadPrintFile) (b : ByteArray) : Option String :=
  let ok := if threeMf then b.extract 0 4 == ⟨#[0x50, 0x4b, 3, 4]⟩ else
    b.size == 84 + 50 * f.triangles
  if ok then none else
    some "the CAD worker's file is not one for a 3D printer, so it is not used"

/-- What the session says when the user stopped an export. -/
def stoppedText : String := "the export was stopped"

/-- The files that `req` asks for, given the document's newest version and the session's folder.
Each comes with its bytes, which are checked against the hash and by `refusal?`; they have the
extension `ext` and at most `max` bytes. `what` names one of them. Nothing is asked once `stopped`
says that the user stopped it; `interrupt` ends one that is being made. -/
def Session.produce (s : Session) (req : Nat → System.FilePath → Req) (ext : String) (max : Nat)
    (what : String) (refusal? : Protocol.CadPrintFile → ByteArray → Option String)
    (stopped : IO Bool) :
    IO (Except String (Nat × Array (Protocol.CadPrintFile × ByteArray))) := s.newest do
  let f ← match ← folder with | .ok f => pure f | .error e => return .error e
  let (r, v) ← match ← s.ready with | .ok x => pure x | .error e => return .error e
  if ← stopped then return .error stoppedText
  match ← s.ask r v (req v f.path) s.cfg.printMs what true with
  | .error e => return .error (if ← stopped then stoppedText else e)
  | .ok (.cadPrints v' files) =>
    let names := (files.filter fun x => isHash x.sha256).map fun x => s!"{x.sha256}.{ext}"
    names.forM use
    try
      if v' != v then return .error staleText
      let lines := files.flatMap fun x => x.brief ++ x.words
      if files.size > maxPrintFiles || lines.size > maxPrintWords ||
          lines.any (·.utf8ByteSize > maxPrintText) then
        return .error "the CAD worker's answer is too long, so it is not used"
      let mut out := #[]
      for x in files do
        match ← readFile f x.sha256 ext max with
        | .refused why => return .error why
        | .missing => return .error (missingText 1)
        | .ok bytes =>
          if let some why := refusal? x bytes then return .error why
          out := out.push (x, bytes)
      if let some why ← s.refusal then return .error why
      if let some why ← s.settingsWarning? then return .error why
      if (← s.doc.get).version != v then return .error staleText
      if ← s.closed.get then return .error closedText
      return .ok (v, out)
    finally names.forM unuse
  | .ok _ => return .error "the CAD worker gave another answer"

/-- The files for a 3D printer of the solid `decl` (`Session.produce`). `Protocol.Req.cadPrint` has
the arguments. -/
def Session.prints (s : Session) (decl : Lean.Name) (name : String) (threeMf : Bool)
    (deviation : UInt64) (only : Array String) (joined : Bool) (stopped : IO Bool) :
    IO (Except String (Nat × Array (Protocol.CadPrintFile × ByteArray))) :=
  s.produce (Req.cadPrint · decl · name threeMf deviation only joined)
    (PrintAnswer.extension threeMf) s.cfg.printMaxBytes "file for a 3D printer"
    (printRefusal? threeMf) stopped

/-- The STEP files of the solid `decl` (`Session.produce`), each with leancad's check of it.
`Protocol.Req.cadStep` has the arguments. -/
def Session.steps (s : Session) (decl : Lean.Name) (name : String) (only : Array String)
    (joined : Bool) (stopped : IO Bool) :
    IO (Except String (Nat × Array (Protocol.CadPrintFile × ByteArray))) :=
  s.produce (Req.cadStep · decl · name only joined) StepAnswer.stepExt s.cfg.stepMaxBytes
    "STEP file" (fun f b => stepRefusal? b f.step?) stopped

/-- Ends the worker when it computes something: nobody waits for that any more. The next request
starts a new one. -/
def Session.interrupt (s : Session) : IO Unit := do
  if (← s.inFlight.get).isSome then s.endWorker stoppedText

/-- True while `a` describes the document as it is (its version is the newest), the session is
open, and trust still permits its folder: what a viewport checks before it shows `a`. -/
def Session.isCurrent (s : Session) (a : Answer) : IO Bool := do
  if ← s.closed.get then return false
  if (← s.doc.get).version != a.version then return false
  if (← s.refusal).isSome || (← s.starts.get) != a.worker then return false
  return (← s.settingsWarning?).isNone

/-- True if a new request can get another answer about the same text:

* the settings, or a file behind the imports of the worker, changed since the worker got them
  (`changed?`);
* the last request got no worker because of the project (`refused`), and the user `saved` a file or
  came back to the window since. What Lake missed can be there now.

The result is `false` while a request is under way or the worker works. -/
def Session.stale? (s : Session) (saved : Bool) : IO Bool := do
  if (← s.inFlight.get).isSome || (← s.drawing.get).isSome then return false
  if saved && (← s.refused.get) then return true
  let some r ← s.running.get | return false
  unless (← r.eng.status).finished == some (← r.given.get) do return false
  s.changed?

/-- Closes the session: its worker ends, its files are released, and it leaves the open sessions. -/
def Session.close (s : Session) (why : String := "the CAD view closed") : IO Unit := do
  s.closed.set true
  s.endWorker why
  for n in ← s.held.modifyGet fun hs => (hs, #[]) do unuse n
  sessions.modify (·.filter (·.id != s.id))

/-- The process id of the session's worker, `none` when none runs. -/
def Session.workerPid? (s : Session) : IO (Option Nat) := do
  let some r ← s.running.get | return none
  r.handle.pid?

/-- The size of a picture's answer as the image path reads it (`Ideil.UI.Image.probe?`): its width
and height when its bytes start as a PNG, else why not. -/
def Answer.pictureSize (a : Answer) : Except String (Nat × Nat) :=
  match Ideil.UI.Image.probe? a.bytes with
  | some (w, h, "PNG") => .ok (w, h)
  | _ => .error "the CAD worker's picture is not a PNG"

/-- Closes each open session whose folder trust now refuses, which ends its worker: what **Stop
Trusting** does to CAD workers (`EngineBridge.stopRefused`). The result is the number closed. -/
def stopRefused : IO Nat := do
  let mut n := 0
  for s in ← sessions.get do
    if let some why ← s.refusal then
      s.close s!"workspace trust refuses the folder: {why}"
      n := n + 1
  return n

/-- Closes every session, which ends their workers, and removes this instance's folder: at quit. -/
def closeAll : IO Unit := do
  for s in ← sessions.get do s.close "IDEiL quits"
  folderLock.atomically do
    if let some f ← folderRef.modifyGet (fun f => (f, none)) then
      discard <| Ideil.Rt.IO.sysClose f.fd
      if ← f.current then try Ideil.Rt.IO.removeAll f.path catch _ => pure ()

end Ideil.Project.CadWorker
