/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Core.SaveCheck
import Ideil.Rt.IO

/-!
# The checked write of a user file

`writeChecked` is the one function that writes a file that the user edits. `Document.savePending`
and `Document.saveImage` call it for Save, Save All, the save of a quit or a close, Save As, and
Replace in Files. It examines the path (`observe`), and `Ideil.Core.SaveStep.decide` compares what
it found with what the tab recorded. Then:

* **create**: the function writes the text to a new file next to the path and flushes it to the
  disk. Then it gives that file the name of the path in one step, only if the name is still free
  (`renamex_np` with `RENAME_EXCL`). Thus, the path never shows an empty or a partly written file,
  and the function never writes over a file that a different program made after the examination.
  The save reports a conflict instead. On a volume that cannot do an exclusive rename, the function
  creates the file at the path exclusively (`open` with `O_CREAT | O_EXCL`) and writes into it.
* **replace**: the function writes the new text to a new file next to the file. (It follows a
  symbolic link to the file that it names, and the link continues to name that file.) The new file
  gets the permission bits of the file. It also gets its ACL and extended attributes where the
  system copies them. The function flushes the new file to the disk, examines the path a last time,
  and swaps the two names in one step (`renamex_np` with `RENAME_SWAP`).
  * Then it examines the new file's name. The file of the examination there: done. A different
    file there (a program wrote after the last look): the function swaps the names back and the
    save reports a conflict, so the text of that program stays at the path. Nothing there, and the
    new text at the path: done, with the last look as the check. The new text still there: the save
    fails.
  * On a volume that reports the swap as not supported, the last look comes directly before a plain
    rename. Any other error of the swap fails the save, and the file stays as it was. On such a
    volume, a write by a different program between the last look and the rename is replaced.
  * Some files are written in place. These are a file with more than one name (a hard link), and a
    file in a folder where IDEiL cannot create a file. The write goes through a descriptor whose
    file the function first checks against the identity. The function refuses a file that IDEiL does
    not have permission to write.
* **conflict** and **refuse**: the function writes nothing.

The tab next records the identity of the new file, read from its own descriptor. Thus, IDEiL sees a
change that a different program makes after the save as a change.

`physicalPath` is the one path of a file for each of its spellings, also before the first save makes
the file. `exactPath?` is the same path for a decision that rests on it, such as workspace trust: it
gives none when the system cannot tell the path of something that is there.
-/

namespace Ideil.Rt.IO

open Ideil.Core

/-- The C binding of `open(2)` for a write in place: no create, no truncation. -/
@[extern "ideil_sys_open_in_place"] opaque sysOpenInPlace (path : @& String) : IO UInt64
/-- The C binding of `ftruncate(2)`. -/
@[extern "ideil_sys_ftruncate"] opaque sysFtruncate (fd len : UInt64) : IO Unit
/-- The C binding that puts the permission bits, the ACL and the extended attributes of the file
`src` on the descriptor `dst`. It does not copy the times, or the user that the file belongs to. -/
@[extern "ideil_fd_copy_meta"] opaque sysCopyMeta (src : @& String) (dst : UInt64) : IO Unit
/-- The C binding of an atomic exchange of the names `a` and `b` (both must exist). -/
@[extern "ideil_sys_rename_swap"] opaque sysRenameSwap (a b : @& String) : IO Unit
/-- The C binding of `realpath(3)`. -/
@[extern "ideil_sys_realpath"] opaque sysRealPath (p : @& String) : IO String
/-- The C binding of `access(2)` with `W_OK`. -/
@[extern "ideil_sys_writable"] opaque sysWritable (p : @& String) : IO Bool

/-- The physical path of `p` (`physicalPath`), and `true` when the system resolved it. The flag is
`false` when something is at `p`, or at one of its parents, whose path the system does not give. An
example is a symbolic link to a folder whose physical path is longer than the system permits: a file
in it can be opened by way of the link. The path is then only as good as its spelling, so it must
not decide where the file lies (`exactPath?`). -/
private def resolve (p : System.FilePath) : IO (System.FilePath × Bool) := do
  -- (the current directory is asked for only by a relative path, and a path that leads somewhere
  -- is resolved in one call: this runs for every open tab several times a second)
  let abs ← if p.isAbsolute then pure p else pure ((← IO.currentDir) / p)
  let mut d := abs
  let mut rest : List String := []
  let mut exact := true
  for _ in [0:64] do
    -- (the system reads a path up to a NUL: a path that holds one leads nowhere)
    if d.toString.contains '\u0000' then exact := false
    else
      match ← (sysRealPath d.toString).toBaseIO with
      | .ok real =>
        return (⟨rest.foldl (init := real) fun acc name =>
          if acc.endsWith "/" then acc ++ name else s!"{acc}/{name}"⟩, exact)
      -- nothing is there, so there is no file whose place could be wrong
      | .error (.noFileOrDirectory ..) | .error (.inappropriateType ..) => pure ()
      | .error _ => exact := false
    let (some up, some name) := (d.parent, d.fileName) | break
    if up == d then break
    rest := name :: rest
    d := up
  return (abs, false)

/-- The physical path of `p`: absolute (a relative `p` is taken from the current directory), with
each symbolic link and each `.` and `..` resolved (`realpath(3)`). Thus each spelling of one file
has the same physical path, `/tmp/x` and `/private/tmp/x` for example. A path that does not exist (a
new file not saved) gets the physical path of its nearest existing ancestor, followed by the rest.
Thus the save that makes the file does not change its physical path. -/
def physicalPath (p : System.FilePath) : IO System.FilePath := return (← resolve p).1

/-- The physical path of `p`, or `none` when the system does not give it although something is there
(`resolve`). A decision that rests on the place of a file uses this function. -/
def exactPath? (p : System.FilePath) : IO (Option System.FilePath) := do
  let (real, exact) ← resolve p
  return if exact then some real else none

/-- The identity of the file `s` describes. -/
def Stat.fileId (s : Stat) : FileId :=
  { dev := s.dev, ino := s.ino, size := s.size, mtime := (s.mtimeSec, s.mtimeNsec) }

/-- What is at `p` now (`Found`):

* a regular file, or a symbolic link to one, is `file`;
* nothing at all is `absent`;
* all other things are `other`: a folder, a device, a dangling or looping link, or a path that IDEiL
  cannot examine. -/
def observe (p : System.FilePath) : IO Found := do
  try
    let s ← stat p
    return if s.kind == .file then .file s.fileId else .other s.fileId
  catch _ =>
    try return .other (← lstat p).fileId
    catch e =>
      match e with
      | .noFileOrDirectory .. => return .absent
      | _ => return .other default

/-- The outcome of `writeChecked`. -/
inductive WriteOutcome where
  /-- Written. The value is the identity of the file that now holds the text. -/
  | written (id : FileId)
  /-- Nothing was written. Either a regular file that the caller did not record is at the path
  (`found`), or, with `create := false`, nothing is at the path (`found = .absent`): the file was
  removed before the write, also after the first look of the write. -/
  | conflict (found : Found)
  /-- Nothing was written, for the reason `why` (a phrase: "is a directory"). -/
  | refused (why : String)
  deriving Repr, BEq, Inhabited

/-- The test's stand-in for another program at a step of `writeChecked`
(`TestHooks.saveStandIn`). -/
private def standIn (step : String) (p : System.FilePath) : IO Unit := do
  if let some k ← TestHooks.saveStandIn.get then k step p
  -- the terminal and GUI tests' different program (`TestHooks.Hook.savePlant`)
  if step == "install" then
    if let some t ← TestHooks.get .savePlant then writeFile p t

/-- Why a symbolic link `p` names no file that can be read: `"is a symbolic link to nothing"`
when what it names does not exist, else `"is a symbolic link that cannot be followed"` (a loop,
a folder that cannot be searched). -/
def linkRefusal (p : System.FilePath) : IO String := do
  try
    discard <| stat p
    return "is a symbolic link that cannot be followed"
  catch e =>
    match e with
    | .noFileOrDirectory .. => return "is a symbolic link to nothing"
    | _ => return "is a symbolic link that cannot be followed"

/-- Why `writeChecked` refuses a path whose look found `f`. -/
def refusedText (p : System.FilePath) (f : Found) : IO String := do
  if ← isDir p then return "is a directory"
  if ← isLink p then return ← linkRefusal p
  return match f with
    | .other id => if id == default then "cannot be looked at" else "is not a regular file"
    | _ => "is not a regular file"

private builtin_initialize sideSeq : IO.Ref Nat ← IO.mkRef 0

/-- A new name next to `target` for its new text, `.<name>.<clock>-<n>.save` (the monotonic clock in
nanoseconds and a counter of the process), created exclusively with the permission bits `mode`,
less the umask (`sysOpenExcl`). If the name is taken, the function uses a new `n`. The result is
the name and the open descriptor. A save that stops before its rename leaves this file; nothing
removes it. -/
private def openBeside (target : System.FilePath) (mode : UInt32 := 0o600) :
    IO (System.FilePath × Fd) := do
  let dir := (target.parent.filter (!·.toString.isEmpty)).getD "."
  let name := String.ofList ((target.fileName.getD "file").toList.take 120)
  let mut last : Option IO.Error := none
  for _ in [0:16] do
    let n ← sideSeq.modifyGet fun n => (n, n + 1)
    let tmp := dir / s!".{name}.{← monoNanos}-{n}.save"
    try return (tmp, ⟨← sysOpenExcl tmp.toString mode⟩)
    catch e =>
      match e with
      | .alreadyExists .. => last := some e
      | _ => throw e
  throw (last.getD (IO.userError s!"no free name beside {target}"))

/-- `flushDirOf`, with a failure ignored. The text is written, and a folder entry that the system
did not flush yet is no reason to report that the save failed. -/
private def flushDir (p : System.FilePath) : IO Unit := do
  try flushDirOf p catch _ => pure ()

/-- The outcome when the name `p` was taken after the examination: a conflict with the regular
file that is there now, or the reason to refuse anything else. -/
private def takenOutcome (p : System.FilePath) : IO WriteOutcome := do
  let now ← observe p
  if now matches .file _ then return .conflict now
  return .refused (← refusedText p now)

/-- Creates `p` with `b` directly at its name, on a volume that cannot do an exclusive rename. A
name that something took after the examination is a conflict with what is there now. If the write
fails, the function removes the file that it created. -/
private def createAtName (p : System.FilePath) (b : ByteArray) : IO WriteOutcome := do
  let fd ← try pure (some (← sysOpenExcl p.toString 0o644)) catch e =>
    match e with
    | .alreadyExists .. => pure none
    | _ => throw e
  let some fd := fd | takenOutcome p
  let f : Fd := ⟨fd⟩
  let mine ← f.stat
  try
    f.writeAll b
    f.flushToDisk
    let st ← f.stat
    f.close
    flushDir p
    return .written st.fileId
  catch e =>
    f.close
    -- the file this create made, and only that one, goes again
    try
      let now ← lstat p
      if now.dev == mine.dev && now.ino == mine.ino then discard <| sysUnlink p.toString
    catch _ => pure ()
    throw e

/-- The identity of the file that a rename put at `p`, whose text was written as `written`. A
rename keeps the device, the size and the time of a file; on some volumes it gives the file another
inode. The result is the identity found at `p` when its size and time are those of `written`, and
`none` when anything else is there. -/
private def landed (p : System.FilePath) (written : FileId) : IO (Option FileId) := do
  match ← observe p with
  | .file now =>
    return if now.dev == written.dev && now.size == written.size && now.mtime == written.mtime then
      some now else none
  | _ => return none

/-- Creates `p` with `b` (`SaveStep.create`). The function writes `b` to a new file next to `p`
(mode 0644 less the umask) and flushes it to the disk. Then it renames that file to `p`, only if
nothing took the name (`renameExclusive`). A name that something took after the examination is a
conflict with what is there now, and the new file goes. A volume that cannot rename exclusively gets
`createAtName`. -/
private def createNew (p : System.FilePath) (b : ByteArray) : IO WriteOutcome := do
  let (tmp, f) ← openBeside p 0o644
  let drop : IO Unit := try discard <| sysUnlink tmp.toString catch _ => pure ()
  let newId ← try
      f.writeAll b
      f.flushToDisk
      pure (← f.stat).fileId
    catch e => f.close; drop; throw e
  f.close
  try standIn "install" p catch e => drop; throw e
  try renameExclusive tmp p
  catch e =>
    drop
    match e with
    | .alreadyExists .. => return ← takenOutcome p
    | .unsupportedOperation .. | .invalidArgument .. => return ← createAtName p b
    | _ => throw e
  flushDir p
  return .written ((← landed p newId).getD newId)

/-- Writes `b` into the file `target` itself. This is for a file with more than one name, or a file
in a folder where no file can be created. The write goes through a descriptor whose file the
function first checks to be `id`. -/
private def writeInPlace (target : System.FilePath) (b : ByteArray) (id : FileId) :
    IO WriteOutcome := do
  let f : Fd := ⟨← sysOpenInPlace target.toString⟩
  try
    let st ← f.stat
    if st.kind != .file || st.fileId != id then
      return .conflict (if st.kind == .file then .file st.fileId else .other st.fileId)
    standIn "inPlace" target
    discard <| f.seek 0
    f.writeAll b
    sysFtruncate f.fd b.size.toUInt64
    f.flushToDisk
    return .written (← f.stat).fileId
  finally f.close

/-- Exchanges the names `a` and `b` in one step (`sysRenameSwap`), or calls the stand-in of a unit
test (`TestHooks.swapCall`). -/
private def swapNames (a b : System.FilePath) : IO Unit := do
  if let some k ← TestHooks.swapCall.get then k a.toString b.toString
  else sysRenameSwap a.toString b.toString

/-- True for the errors of a volume that cannot exchange names (`ENOTSUP`, `EINVAL`). -/
private def cannotSwap : IO.Error → Bool
  | .unsupportedOperation .. | .invalidArgument .. => true
  | _ => false

/-- Replaces the file `id` at `p` with `b` (`SaveStep.replace`, see the module doc). -/
private def replaceKnown (p : System.FilePath) (b : ByteArray) (id : FileId) :
    IO WriteOutcome := do
  -- a symbolic link keeps naming the file: its file is the one replaced
  let target : System.FilePath ←
    if ← isLink p then
      try pure (← sysRealPath p.toString) catch _ => return .conflict (← observe p)
    else pure p
  -- removed after the look: nothing to replace, and nothing is created
  if (← observe target) matches .absent then return .conflict .absent
  unless ← sysWritable target.toString do return .refused "is read-only"
  let st ← try stat target catch e =>
    match e with
    | .noFileOrDirectory .. => return .conflict .absent
    | _ => throw e
  if st.fileId != id then return .conflict (← observe target)
  if st.nlink > 1 then return ← writeInPlace target b id
  let side ← try pure (some (← openBeside target)) catch e =>
    match e with
    | .permissionDenied .. => pure none
    | _ => throw e
  let some (tmp, f) := side | writeInPlace target b id
  let drop : IO Unit := try discard <| sysUnlink tmp.toString catch _ => pure ()
  let newId ← try
      f.writeAll b
      sysCopyMeta target.toString f.fd
      f.flushToDisk
      pure (← f.stat).fileId
    catch e => f.close; drop; throw e
  f.close
  try standIn "swap" target catch e => drop; throw e
  -- the last look before the names change: the only check of a volume without an exchange
  let before ← observe target
  if before != .file id then drop; return .conflict before
  try standIn "exchange" target catch e => drop; throw e
  let swapped ← try swapNames tmp target; pure true catch e =>
    if cannotSwap e then pure false else do
      drop
      throw (IO.userError s!"{target} was not saved: exchanging it with its new text failed ({e})")
  if swapped then
    -- what is at the new text's name now: the file of the look, one written since, or nothing
    let old ← observe tmp
    if old == .file id then
      drop
      flushDir target
      return .written newId
    if old matches .absent then
      -- the new text is at the path and nothing is at the other name: the last look is the check
      -- of this save
      if let some now ← landed target newId then
        flushDir target
        return .written now
      throw (IO.userError s!"{target}: the save cannot tell where its new text went; the file \
        is as found now")
    if old == .file newId then
      drop
      throw (IO.userError s!"{target} was not saved: its name and the new text's were not \
        exchanged")
    try swapNames tmp target
    catch e =>
      throw (IO.userError s!"{target} changed while it was saved, and putting it back failed \
        ({e}): the text found there is kept as {tmp}")
    drop
    return .conflict old
  -- a volume that cannot exchange names: the last look above, then the rename
  try rename tmp target catch e => drop; throw e
  flushDir target
  return .written ((← landed target newId).getD newId)

/-- Writes `b` to the user file `p`, which the caller recorded as `r` (see the module doc). The
function creates the file when nothing is there, and replaces it when the recorded file is there. If
not, it writes nothing, and the outcome tells what it found. With `create := false`, a path where
nothing is is also a conflict (`.conflict .absent`): Replace in Files never creates a file that was
deleted after its search. A recorded file that is removed after the look is `.conflict .absent` too,
and nothing is created. It throws when the system refuses a step. The file then keeps its old
contents, except for a write in place, where a failed write can leave the file partly written. -/
def writeChecked (p : System.FilePath) (b : ByteArray) (r : Recorded) (create : Bool := true) :
    IO WriteOutcome := do
  let found ← observe p
  standIn "found" p
  match SaveStep.decide r found with
  | .refuse => return .refused (← refusedText p found)
  | .conflict => return .conflict found
  | .create => if create then createNew p b else return .conflict found
  | .replace id => replaceKnown p b id

end Ideil.Rt.IO
