/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Std.Time
import Std.Data.HashMap
import Ideil.Core.Hex
import Ideil.Core.Path
import Ideil.Project.Document
import Ideil.Project.ConfigDir
import Ideil.Project.CacheDir
import Ideil.Rt.TestHooks
import Ideil.UI.BackupText
import Ideil.Term.Screen

/-!
# Where crash-recovery copies live

These write the crash-recovery copy of a modified tab:

* the `syncRecovery` of the shell, one second after the last change. When changes continue, it
  writes at most three seconds after the first change not yet copied (`Ideil.UI.scheduleRecovery`);
* the signal handler of the terminal.

The copy is kept in the settings directory, never next to the file of the user:
`<settings dir>/recover/<name>`. The directory is created with mode 0700. Each copy is written with
mode 0600, and never through a symbolic link. Thus a copy cannot be committed, synchronized or read
by a different user with the project, and `.gitignore` has no effect.

After a crash, IDEiL finds a copy again by its name alone, which the canonical path of the file
decides (`fileName`). The name has these parts:

* 16 hex digits of the 64-bit FNV-1a hash of the path (`fnv1a64`). Its definition fixes it, so a
  later IDEiL finds the copies of an earlier one.
* `-`;
* the name of the file itself, with each character outside `A–Z a–z 0–9 . _ -` replaced by `_`
  (at most 64 of them).

An example is `3f9a…c2-Basic.lean`. The hash keeps two files of the same name apart. The name is
there for a person who looks in the folder. When the file opens again, IDEiL calculates the same
name. Thus the open message and File ▸ Restore from Recovery Copy find the copy. A save of the file
removes it.

With no settings directory (`IDEIL_HOME=off`, or no `HOME`), the copies go to the per-user
temporary folder instead (`tempDir`): `<folder>/ideil-cad-recover/` (the folder name of the app,
`Ideil.AppIdentity.folder`, then `-recover`). The folder is `$TMPDIR` when that is a directory of
this user that no other person can write. Else it is the per-user folder that the system names
(`confstr`), never the shared `/tmp` (`userTempDir`, in `c/ideil_errlog.c`). There,
IDEiL also checks that the directory belongs to this user and is not a symbolic link (`privateDir`),
before it uses it. A directory that fails the check means no copies. Such copies survive a crash,
but not a restart of the machine. The test mains set `dirOverride` to a scratch folder. The
terminal test harness gives each start without a settings folder its own `TMPDIR`.

## The pure parts

`dirIn`, `tempDirIn`, `dirFrom`, `fileName` and `pathIn` are pure. Each path `pathIn d canon` is
`d / n` for a single component `n` that starts with a hex digit and holds no `/`. Thus it is never
`.` or `..`.
-/

namespace Ideil.Project.Recovery

/-- The recovery directory inside the settings directory `home` (`none`: no settings directory,
so no recovery copies). -/
def dirIn (home : Option System.FilePath) : Option System.FilePath :=
  home.map (· / "recover")

/-- The recovery directory inside the per-user temporary folder `base`: `<folder>-recover`, after
the folder name of the app (`Ideil.AppIdentity.folder`). -/
def tempDirIn (base : System.FilePath) : System.FilePath :=
  base / (Ideil.AppIdentity.folder ++ "-recover")

/-- The recovery directory for the settings directory `home`, else `temp`. When there is a settings
directory, it is the one of that directory (`dirIn`). Else it is the recovery directory in the
per-user temporary folder, as `tempDir` gives it. `dir` asks for it only when there is no settings
directory. -/
def dirFrom (home temp : Option System.FilePath) : Option System.FilePath :=
  match dirIn home with
  | some d => some d
  | none => temp

/-- The 64-bit FNV-1a hash of `s`'s UTF-8 bytes. -/
def fnv1a64 (s : String) : UInt64 :=
  s.toUTF8.foldl (fun h b => (h ^^^ b.toUInt64) * 0x100000001b3) 0xcbf29ce484222325

/-- True if `c` is kept as it is in the readable part of the name of a copy. Such a character is an
ASCII letter or digit, `.`, `_` or `-`. -/
def nameChar (c : Char) : Bool :=
  (c.isAlphanum && c.toNat < 128) || c == '.' || c == '_' || c == '-'

/-- The longest readable part of a copy's name. -/
def maxNameChars : Nat := 64

/-- The name of the recovery copy of the file whose canonical path is `canon`. It is 16 hex digits
of `fnv1a64 canon`, then `-`, then at most `maxNameChars` characters of its last component. In that
component, each character outside `nameChar` is replaced by `_`. -/
def fileName (canon : String) : String :=
  let last := (canon.splitOn "/").getLast?.getD ""
  let safe := (last.toList.take maxNameChars).map fun c => if nameChar c then c else '_'
  Ideil.Core.Hex.hexLower (fnv1a64 canon).toNat 16 ++ "-" ++ String.ofList safe

/-- The recovery copy of the file with canonical path `canon` in the recovery directory `d`. -/
def pathIn (d : System.FilePath) (canon : String) : System.FilePath :=
  d / fileName canon

/-- Set by the test mains: the recovery directory instead of the settings directory's. -/
initialize dirOverride : IO.Ref (Option System.FilePath) ← IO.mkRef none

/-- `c/ideil_errlog.c`: the per-user temporary folder's real path, `""` when there is none. -/
@[extern "ideil_user_temp_dir"] private opaque userTempDirRaw : IO String

/-- The per-user temporary folder, resolved to its real path. It is `$TMPDIR` when that is a
directory of this user that neither its group nor others can write. Else it is the per-user folder
that `confstr` names. The result is `none` when neither is such a folder (the shared `/tmp` never
is). -/
def userTempDir : IO (Option System.FilePath) := do
  let d ← userTempDirRaw
  return if d.isEmpty then none else some d

/-- `c/ideil_errlog.c`: make `p` a private directory of this user (see `privateDir`). -/
@[extern "ideil_private_dir"] private opaque privateDirRaw (p : @& String) (create : Bool) : IO Bool

/-- True if `d` is a private directory of this user. IDEiL opens it, but does not follow a link at
`d`. It makes sure that it is a directory owned by this user, and then sets its mode to 0700. With
`create`, IDEiL first creates a missing `d` (mode 0700). -/
def privateDir (d : System.FilePath) (create : Bool := false) : IO Bool :=
  privateDirRaw d.toString create

/-- The recovery directory in the per-user temporary folder (`tempDirIn` of `userTempDir`). The
result is `none` when there is no such folder. It is also `none` when something other than a private
directory of this user (`privateDir`) is at its name. -/
def tempDir : IO (Option System.FilePath) := do
  let some base ← userTempDir | return none
  let d := tempDirIn base
  if (← Ideil.Rt.IO.fileExists d) && !(← privateDir d) then return none
  return some d

/-- True if `d` is the recovery directory in the per-user temporary folder (`tempDirIn` of
`userTempDir`). -/
def inTemp (d : System.FilePath) : IO Bool := do
  return (← userTempDir).map tempDirIn == some d

/-- The recovery folder of this process, which holds the folder of each instance: `dirOverride` when
set, else `dirFrom` the settings directory (`ConfigDir.dir`) and, asked only when there is none, the
per-user temporary folder's (`tempDir`). -/
def root : IO (Option System.FilePath) := do
  if let some d := ← dirOverride.get then return some d
  let home ← ConfigDir.dir
  let temp ← if home.isSome then pure none else tempDir
  return dirFrom home temp

/-! ## Instances

Several IDEiL processes can run on one settings folder, and a settings folder can be shared by two
computers (synchronized, or on a network volume). Each process is an *instance* with an id of its
own (`Instance`: the computer's id, its process id, the time that process started, and a random
part), and keeps its copies in a folder of its own inside the recovery folder (`Instance.name`,
`dir`), so that no two live instances ever write one file. A copy records its instance in its
header (`Backup.writer`).

The computer's id (`hostId`) is 16 hex digits of the FNV-1a hash of the machine's hardware UUID
(`gethostuuid`, `c/ideil_recdir.c`): stable on one computer, the same for every user and every
settings folder, never stored, and not the UUID itself (the settings folder can be synchronized).
When the UUID cannot be read (the system refuses, or a build for another system), the id is 16
random hex digits made once and kept in a file of this user on this computer, outside the settings
folder (`idFile`: the platform's cache folder, which no synchronized settings folder holds), and
the log says so once. It is never empty, so a folder of this computer never looks like an older
IDEiL's.

At a start, the copies of this computer's instances that no longer run (`Instance.alive` false:
the process is gone, or its id now names another process) are offered for restore, as are the
copies directly in the recovery folder (written by no instance) and those in a folder whose name is
no instance's (`oddFolders`). The copies of a live instance of this computer are never restored or
removed by another one. Whether an instance of another computer runs cannot be told here: its copies
are offered for restore and never removed, set aside or written by this recovery code
(`Instance.foreignTo`, `foreignCopy`). A folder of an older IDEiL, whose name has no computer's id,
counts as this computer's: on a settings folder that two computers share, each of them takes it
for its own, and may restore and remove its copies when its process id names no process here, so an
older IDEiL that still runs on the other computer can lose such a copy. This IDEiL never writes
such a folder. -/

/-- `c/ideil_recdir.c`: this machine's hardware UUID as text (`""`: the system cannot tell). -/
@[extern "ideil_host_uuid"] private opaque hostUuidRaw : IO String

/-- True if `c` is a lowercase hex digit. -/
def hexLowerChar (c : Char) : Bool := c.isDigit || ('a' ≤ c && c ≤ 'f')

/-- True if `s` is a computer's id: exactly 16 lowercase hex digits. -/
def goodHostId (s : String) : Bool := s.length == 16 && s.all hexLowerChar

/-- The computer's id made from its hardware UUID `uuid`: 16 hex digits of the FNV-1a hash of
`ideil-host:` and the UUID; `""` when there is no UUID. -/
def hostIdOf (uuid : String) : String :=
  if uuid.isEmpty then "" else Ideil.Core.Hex.hexLower (fnv1a64 ("ideil-host:" ++ uuid)).toNat 16

/-- This computer's id, made once (`hostId`). -/
initialize hostRef : IO.Ref (Option String) ← IO.mkRef none

/-- Set by the test mains: the file of `idFile` instead of the one in the platform's cache
folder. -/
initialize idFileOverride : IO.Ref (Option System.FilePath) ← IO.mkRef none

/-- The file that keeps this computer's id when its hardware UUID cannot be read: `host/id` in the
platform's cache folder of the app (`CacheDir.platformDir`: `~/Library/Caches/ideil-cad/host/id` on
macOS, `$XDG_CACHE_HOME/ideil-cad/host/id` or `~/.cache/ideil-cad/host/id` elsewhere), whatever
`IDEIL_HOME` and `IDEIL_CONFIG` say, because the settings folder can be synchronized between
computers and this file must not be. `none` without a
home folder. `idFileOverride` when set. -/
def idFile : IO (Option System.FilePath) := do
  if let some f ← idFileOverride.get then return some f
  let dir := CacheDir.dirFor "host" none none (← Ideil.Rt.IO.homeDir?)
    (← Ideil.Rt.IO.getEnv "XDG_CACHE_HOME") System.Platform.isOSX
  return dir.map (· / "id")

/-- 16 random lowercase hex digits (`IO.getRandomBytes`). -/
def randomHostId : IO String := do
  let bytes ← IO.getRandomBytes 8
  return Ideil.Core.Hex.hexLower (bytes.foldl (fun n b => n * 256 + b.toNat) 0) 16

/-- The id kept in the file `f`, when it holds one (`goodHostId`, after spaces and a line end are
trimmed). -/
def readHostId (f : System.FilePath) : IO (Option String) := do
  match ← Ideil.Rt.IO.readControl f 64 with
  | .ok b =>
    let t := (Ideil.Rt.IO.decodeLossy b).trimAscii.toString
    return if goodHostId t then some t else none
  | _ => return none

/-- The name of the lock file beside the id file (`withIdLock`). -/
def idLockName : String := ".id.lock"

/-- True if `n` is the name of a file that an id write leaves when its process is killed before it
ends: a temporary file of `writeId` (`.id.<hex>.tmp`), or a damaged file that an earlier IDEiL set
aside (`.id.<hex>.damaged`). Never the id file, never the lock. -/
def isIdLeftover (n : String) : Bool :=
  n.startsWith ".id." && (n.endsWith ".tmp" || n.endsWith ".damaged") && n != idLockName

/-- What `withIdLock` did. -/
inductive IdLock where
  /-- The lock was held and the action ran. -/
  | ran
  /-- Another process holds the lock now. -/
  | busy
  /-- No lock can be had here: the lock file cannot be made or opened, it is not a plain file, or
  the file system has no file locks. -/
  | unavailable
  deriving BEq, Repr

/-- Runs `act` while this process holds the lock of the id file's folder `dir`: an exclusive file
lock (`flock`, the toolchain handle's `tryLock`) on `dir/.id.lock`. The system gives such a lock
back when the process that holds it ends in any way (also `SIGKILL` or a crash), so a lock never
outlives its holder and no rule about stale locks is needed. The lock file is created exclusively
(never through a link) when it is missing, and used only when it is a plain file. The function
never waits: `busy` when another process holds the lock. -/
def withIdLock (dir : System.FilePath) (act : IO Unit) : IO IdLock := do
  let p := dir / idLockName
  try Ideil.Rt.IO.createExclusive p catch _ => pure ()
  let plain ← try pure ((← Ideil.Rt.IO.lstat p).kind == .file) catch _ => pure false
  unless plain do return .unavailable
  let some h ← (try some <$> IO.FS.Handle.mk p .read catch _ => pure none) | return .unavailable
  let got ← try h.tryLock catch _ => return .unavailable
  unless got do return .busy
  try
    act
    return .ran
  finally
    try h.unlock catch _ => pure ()

/-- Writes the new id `id` to `f` through a temporary file of its own beside it
(`Rt.IO.writeDurable`: created exclusively with mode 0600, flushed to the disk, then renamed). With
`exclusive`, the rename takes the name only when nothing is at `f` (`Rt.IO.renameExclusive`), so it
never replaces any file; without it, the rename replaces what is at `f`. The temporary file is
removed when the write fails; a process killed during the write leaves it (`isIdLeftover`). -/
def writeId (f : System.FilePath) (id : String) (exclusive : Bool) : IO Unit := do
  let some dir := f.parent | throw (IO.userError s!"{f}: no folder")
  let tmp := dir / s!".id.{← randomHostId}.tmp"
  discard <| Ideil.Rt.IO.writeDurable f (id ++ "\n").toUTF8 (some tmp) exclusive

/-- What is at the id file's path. -/
inductive IdState where
  /-- A plain file that holds an id (`readHostId`). -/
  | good (id : String)
  /-- Nothing. -/
  | missing
  /-- A plain file that was read and holds no id: damaged. -/
  | damaged
  /-- A plain file that cannot be read (its mode, an error of the read): not known to be
  damaged, so it is left as it is. -/
  | unreadable
  /-- A folder, a link or anything else that is not a plain file. -/
  | other
  deriving BEq, Repr

/-- What is at `f` now: one read of it (`Rt.IO.readControl`), and its `lstat` when the read gave no
bytes. A plain file larger than an id file can be is damaged; one whose open or read fails is
unreadable. -/
def idState (f : System.FilePath) : IO IdState := do
  match ← Ideil.Rt.IO.readControl f 64 with
  | .ok b =>
    let t := (Ideil.Rt.IO.decodeLossy b).trimAscii.toString
    return if goodHostId t then .good t else .damaged
  | .absent => return .missing
  | .refused _ =>
    match ← try pure (some (← Ideil.Rt.IO.lstat f)) catch _ => pure none with
    | none => return .missing
    | some st =>
      if st.kind != .file then return .other
      return if st.size > 64 then .damaged else .unreadable

/-- The most rounds of `storedHostId` before it gives up: about 0.2 s when another process holds
the lock all along (each round waits 5 ms). Such a start keeps no id (`IdMiss.lockBusy`) instead of
holding back the first frame. A lock is held only for one read and one write of the file. -/
def idRounds : Nat := 32

/-- Why `storedHostIdWhy` keeps no id in the file. -/
inductive IdMiss where
  /-- The file cannot be read: it is left as it is (`IdState.unreadable`). -/
  | unreadable
  /-- A folder, a link or anything else that is not a plain file is at the file's name. -/
  | notPlain
  /-- Another process held the lock beside the file for all of `idRounds`. -/
  | lockBusy
  /-- The file holds no id and the file system gives no lock, so it is not replaced. -/
  | damagedNoLock
  /-- The folder cannot be made or does not take the file. -/
  | notWritable
  deriving BEq, Repr

/-- What the log says for `m`, after "no id can be kept". -/
def IdMiss.text : IdMiss → String
  | .unreadable => "the id file cannot be read"
  | .notPlain => "something other than a plain file is at the id file's name"
  | .lockBusy => "the lock beside the id file is held longer than the bound"
  | .damagedNoLock => "the id file holds no id and its folder gives no file lock"
  | .notWritable => "the id file's folder cannot be written"

/-- The step of `storedHostId` that runs while the lock of the id file's folder is held: what is at
`f` read once more (`idState`), and the write that this read alone decides. An id there is left as
it is; nothing there takes a new id exclusively; a damaged file is replaced by a new id (said once
on standard error); anything else, an unreadable file too, is left. The files that killed writes
left (`isIdLeftover`) are removed first. A write that fails leaves `f` as it was. -/
def idStepLocked (f dir : System.FilePath) : IO Unit := do
  let st ← idState f
  if st matches .good _ || st matches .other || st matches .unreadable then return
  for n in ← Ideil.Rt.IO.listDir dir do
    if isIdLeftover n then try Ideil.Rt.IO.remove (dir / n) catch _ => pure ()
  try
    writeId f (← randomHostId) (exclusive := st == .missing)
    if st == .damaged then
      IO.eprintln s!"ideil: {Ideil.Term.Screen.safeText f.toString} held no computer id; a new one \
        is written there"
  catch _ => pure ()

/-- The id kept in the file `f` (`goodHostId`), or, when it holds none, a new random one
(`randomHostId`) written there for this user only; the reason (`IdMiss`) when no id can be kept
there.

The guarantee, for every start of this IDEiL on one id file: the result is the id that `f` holds
when the start's decision ends (the last read of `f`), and once `f` holds an id, no start replaces
or removes it. Thus starts at the same moment, in one process or in many, all get the one id that
`f` keeps. The steps of each round:

1. Read what is at `f` (`idState`): an id there is the result; a folder, a link or anything else
   that is not a plain file means that no id can be kept (`notPlain`), and so does a plain file
   that cannot be read, which is left as it is (`unreadable`: it is not known to be damaged).
2. Else take the lock of the folder (`withIdLock`) and run `idStepLocked`, whose write only the
   read made under the lock decides. Thus only the holder of the lock replaces a file, and only a
   file that it read as damaged while it held the lock; nothing else removes `f`.
3. When another process holds the lock, wait 5 ms. When the file system gives no lock, write a new
   id only into an empty name, exclusively (`Rt.IO.renameExclusive`), and give up on a damaged
   file (`damagedNoLock`).

Then the next round reads `f` again. After `idRounds` rounds without an id, the result is
`lockBusy` when the lock was busy in the last round. `beforeLock` runs in each round just before
the lock is asked for; the tests use it to let another start run there. -/
def storedHostIdWhy (f : System.FilePath) (beforeLock : IO Unit := pure ()) :
    IO (Except IdMiss String) := do
  if let some t ← readHostId f then return .ok t
  try
    let some dir := f.parent | return .error .notWritable
    if let some up := dir.parent then Ideil.Rt.IO.mkdirAll up
    unless ← Ideil.Rt.IO.isDir dir do
      try Ideil.Rt.IO.mkdir dir 0o700 catch e => unless ← Ideil.Rt.IO.isDir dir do throw e
    let mut busy := false
    for _ in [0:idRounds] do
      let st ← idState f
      match st with
      | .good t => return .ok t
      | .other => return .error .notPlain
      | .unreadable => return .error .unreadable
      | _ => pure ()
      beforeLock
      busy := false
      match ← withIdLock dir (idStepLocked f dir) with
      | .ran => pure ()
      | .busy =>
        busy := true
        IO.sleep 5
      | .unavailable =>
        if st == .damaged then return .error .damagedNoLock
        try writeId f (← randomHostId) true
        catch _ =>
          -- (nothing there after a failed write: the folder takes no file)
          if (← idState f) == .missing then return .error .notWritable
    match ← idState f with
    | .good t => return .ok t
    | .other => return .error .notPlain
    | .unreadable => return .error .unreadable
    | _ => return .error (if busy then .lockBusy else .notWritable)
  catch _ => return .error .notWritable

/-- The id of `storedHostIdWhy`, without the reason: `none` when no id can be kept in `f`. -/
def storedHostId (f : System.FilePath) (beforeLock : IO Unit := pure ()) :
    IO (Option String) :=
  return (← storedHostIdWhy f beforeLock).toOption

/-- This computer's id when its hardware UUID reads as `uuid`: `hostIdOf uuid`, or, when `uuid` is
empty (the system cannot tell), the id kept in `idFile` (`storedHostIdWhy`), else a random one for
this process alone; the second case and the third are said once on standard error, the third with
its cause (no home folder, or the `IdMiss`). Never empty. -/
def hostIdFrom (uuid : String) : IO String := do
  if !uuid.isEmpty then return hostIdOf uuid
  let kept ← match ← idFile with
    | some f => pure ((← storedHostIdWhy f).mapError IdMiss.text)
    | none => pure (.error "there is no home folder")
  match kept with
  | .ok t =>
    IO.eprintln s!"ideil: this computer's hardware id cannot be read; its recovery folders carry \
      the id kept in {Ideil.Term.Screen.safeText ((← idFile).getD "").toString}"
    return t
  | .error why =>
    IO.eprintln s!"ideil: this computer's hardware id cannot be read and no id can be kept \
      ({Ideil.Term.Screen.safeText why}); this process's recovery folders carry an id of their \
      own, which other processes treat as another computer's"
    randomHostId

/-- The value of the test build's `hostId` hook that stands for a hardware UUID that cannot be
read. -/
def unreadUuid : String := "unread"

/-- This computer's id (`hostIdFrom` its hardware UUID: `hostIdOf` the UUID, or the id kept in
`idFile` when the system cannot tell). The test build's `hostId` hook gives another one when it is
a `goodHostId`, and `unreadUuid` reads the UUID as if the system could not tell. The same for the
life of the process, and never empty. -/
def hostId : IO String := do
  if let some h ← hostRef.get then return h
  let h ← match ← Ideil.Rt.TestHooks.get .hostId with
    | some t =>
      if goodHostId t then pure t
      else if t == unreadUuid then hostIdFrom ""
      else hostIdFrom (← hostUuidRaw)
    | none => hostIdFrom (← hostUuidRaw)
  hostRef.set (some h)
  return h

/-- `c/ideil_recdir.c`: when the process `pid` started, in microseconds after 1970 (0: no such
process). -/
@[extern "ideil_proc_start_us"] private opaque procStartRaw (pid : UInt32) : IO UInt64

/-- When the process `pid` started, in microseconds after 1970; 0 when there is no such process. -/
def procStart (pid : Nat) : IO Nat := return (← procStartRaw pid.toUInt32).toNat

/-- An IDEiL instance: the computer's id, its process id, the start time of that process
(microseconds after 1970), and a random part. On one computer the pid and the start time together
name one process for as long as the system runs; the random part keeps two ids apart when the start
time cannot be read. -/
structure Instance where
  /-- The process id. -/
  pid : Nat
  /-- When the process started (microseconds after 1970; 0: not known). -/
  start : Nat
  /-- Eight lowercase hex digits, random. -/
  nonce : String
  /-- The computer's id (`hostId`; `""`: none, a folder of an older IDEiL). -/
  host : String := ""
deriving BEq, Repr, Inhabited

/-- The prefix of an instance's folder name. -/
def instancePrefix : String := "inst-"

/-- The name of the instance's folder in the recovery folder, which is also the `writer` of its
copies: `inst-<host>-<pid>-<start>-<nonce>`, or `inst-<pid>-<start>-<nonce>` without a computer's
id. It holds only ASCII letters, digits and `-` (`Backup.goodOwner`). -/
def Instance.name (i : Instance) : String :=
  if i.host.isEmpty then s!"{instancePrefix}{i.pid}-{i.start}-{i.nonce}"
  else s!"{instancePrefix}{i.host}-{i.pid}-{i.start}-{i.nonce}"

/-- True if `s` is a number as `Instance.name` writes one: ASCII digits only, at least one, and no
leading zero unless it is `0`. -/
def plainDigits (s : String) : Bool :=
  !s.isEmpty && s.all Char.isDigit && (s.length == 1 || !s.startsWith "0")

/-- The instance that `n` names (`Instance.name`), if it is exactly such a name: the prefix, an
optional computer's id (`goodHostId`), the pid and the start time as `plainDigits`, and eight
lowercase hex digits. Any other name (a sign, a `_`, a leading zero, capitals, another length) is
none. -/
def Instance.ofName? (n : String) : Option Instance := do
  unless n.startsWith instancePrefix do none
  let num (t : String) : Option Nat := if plainDigits t then t.toNat? else none
  let good (r : String) : Bool := r.length == 8 && r.all hexLowerChar
  match ((n.drop instancePrefix.length).toString.splitOn "-") with
  | [p, t, r] =>
    let pid ← num p
    let start ← num t
    unless good r do none
    return { pid, start, nonce := r }
  | [h, p, t, r] =>
    unless goodHostId h do none
    let pid ← num p
    let start ← num t
    unless good r do none
    return { pid, start, nonce := r, host := h }
  | _ => none

/-- True if the instance `i` is of another computer than the one whose id is `me` (`hostId`): it
names a computer's id, and not `me`. A folder without one counts as this computer's. -/
def Instance.foreignTo (me : String) (i : Instance) : Bool := !i.host.isEmpty && i.host != me

/-- The instances of this process that ended (`startOver`): they count as not running. -/
initialize endedRef : IO.Ref (Array String) ← IO.mkRef #[]

/-- True if the instance `i` runs now: its process exists and started at `i.start`, and it is not
one this process ended (`startOver`). An instance whose start time is not known (0) counts as
running while its process id names a process, so its copies are never taken from it by mistake. -/
def Instance.alive (i : Instance) : IO Bool := do
  if (← endedRef.get).contains i.name then return false
  let t ← procStart i.pid
  return t != 0 && (i.start == 0 || t == i.start)

/-- This process's instance, made once (`self`). -/
initialize selfRef : IO.Ref (Option Instance) ← IO.mkRef none

/-- This process's instance: the computer's id (`hostId`), its pid, its start time (`procStart`)
and a random part, made the first time it is asked for and the same afterwards. -/
def self : IO Instance := do
  if let some i ← selfRef.get then return i
  let pid ← ConfigDir.selfPid
  let start ← procStart pid
  let bytes ← IO.getRandomBytes 4
  let nonce := Ideil.Core.Hex.hexLower (bytes.foldl (fun n b => n * 256 + b.toNat) 0) 8
  let i : Instance := { pid, start, nonce, host := ← hostId }
  selfRef.set (some i)
  return i

/-- This instance's recovery folder: `<root>/<Instance.name>` (`none`: no recovery folder). Every
copy this process writes goes there. -/
def dir : IO (Option System.FilePath) := do
  let some r ← root | return none
  return some (r / (← self).name)

/-! ## The folder held open

This instance's folder is opened once (`hold`) and its descriptor kept: each copy is created,
renamed into place, read back and removed relative to it (`writeHeld`, `readHeld`, `removeHeld`),
never through a link. Before each write and at a quit its identity is compared with what is at its
name (`heldCurrent`): when the folder, or the recovery folder above it, was moved, replaced or made
a link, copies cannot be written now, and IDEiL says so (a quit asks). -/

/-- `c/ideil_recdir.c`: holds the folder `name` relative to the held folder `dfd` (`2^64 - 1`: a
path), made with mode 0700 when `create`, never through a link, owned by this user; its mode is
kept. -/
@[extern "ideil_dir_hold"]
private opaque dirHoldRaw (dfd : UInt64) (name : @& String) (create : Bool) : IO UInt64

/-- `c/ideil_recdir.c`: a new file `name` in the held folder, created exclusively, never through a
link. -/
@[extern "ideil_at_open_excl"]
private opaque atOpenExcl (dfd : UInt64) (name : @& String) (mode : UInt32) : IO UInt64

/-- `c/ideil_recdir.c`: `src` renamed over `dst` in the held folder. -/
@[extern "ideil_at_rename"] private opaque atRename (dfd : UInt64) (src dst : @& String) : IO Unit

/-- `c/ideil_recdir.c`: a regular file `name` of the held folder (at most `max` bytes), read without
following a link. -/
@[extern "ideil_at_read"]
private opaque atRead (dfd : UInt64) (name : @& String) (max : UInt64) : IO ByteArray

/-- `c/ideil_recdir.c`: `name` removed from the held folder (never what a link names). -/
@[extern "ideil_at_unlink"] private opaque atUnlink (dfd : UInt64) (name : @& String) : IO Unit

/-- A folder held open: its path, its descriptor, and its device and inode when it was opened. -/
structure Held where
  /-- The folder's path. -/
  path : System.FilePath
  /-- The descriptor. -/
  fd : UInt64
  /-- The device of the folder that was opened. -/
  dev : Nat
  /-- Its inode. -/
  ino : Nat
deriving Inhabited

/-- This instance's folder, held open (`hold`). -/
initialize heldRef : IO.Ref (Option Held) ← IO.mkRef none

/-- Why the held folder `h` cannot take copies now (`none`: it can): the folder at its path, and the
recovery folder above it, must be real folders (no link), and the folder at its path must be the
one that was opened (its device and inode). -/
def heldCurrent (h : Held) : IO (Option String) := do
  let gone := "the recovery folder was moved or replaced while IDEiL ran"
  try
    if let some up := h.path.parent then
      if (← Ideil.Rt.IO.lstat up).kind != .dir then return some gone
    let st ← Ideil.Rt.IO.lstat h.path
    if st.kind != .dir || st.dev != h.dev || st.ino != h.ino then return some gone
    return none
  catch _ => return some gone

/-- Creates the recovery folder `d` (and its parents) for this user only, with mode 0700. The
folder in the per-user temporary folder (`inTemp`) must also be a folder of this user and not a
link (`privateDir`). Else this fails. -/
def ensureRoot (d : System.FilePath) : IO Unit := do
  if ← inTemp d then
    unless ← privateDir d (create := true) do
      throw <| IO.userError s!"{d}: not a private directory of this user"
    return
  if let some parent := d.parent then Ideil.Rt.IO.mkdirAll parent
  unless ← Ideil.Rt.IO.isDir d do
    try Ideil.Rt.IO.mkdir d 0o700 catch e => unless ← Ideil.Rt.IO.isDir d do throw e

/-- Set when `hold` made and held this instance's folder again after it was removed; read and
cleared by `takeReheld`. -/
initialize reheldRef : IO.Ref Bool ← IO.mkRef false

/-- True (once) when this instance's folder was made and held again after it was removed while
IDEiL ran (`hold`): the copies it held are gone, so the shell writes every copy again. -/
def takeReheld : IO Bool := reheldRef.modifyGet fun b => (b, false)

/-- True if the held folder `h` was removed: nothing is at its path, and the recovery folder above
it is a real folder or is gone too (never a link or a file). -/
def heldRemoved (h : Held) : IO Bool := do
  let absent (p : System.FilePath) : IO Bool := do
    try discard <| Ideil.Rt.IO.lstat p; return false catch _ => return true
  unless ← absent h.path do return false
  let some up := h.path.parent | return true
  if ← absent up then return true
  return (← Ideil.Rt.IO.lstat up).kind == .dir

/-- This instance's folder `d` held open: the one held before, when it is still current
(`heldCurrent`); else, the first time, the recovery folder above it made (`ensureRoot`) and opened
without following a link, then `d` made in it (mode 0700) and opened the same way (each owned by
this user; a mode is never changed, so a folder made read-only stays so and takes no copy). A folder
held before that was removed (`heldRemoved`) is made and held again the same way, and
`takeReheld` then says so once. Throws when `d` cannot be held, or when the folder held before was
moved, replaced or made a link. -/
def hold (d : System.FilePath) : IO Held := do
  if let some h ← heldRef.get then
    if h.path == d then
      match ← heldCurrent h with
      | none => return h
      | some why =>
        unless ← heldRemoved h do throw (IO.userError why)
        discard <| Ideil.Rt.IO.sysClose h.fd
        heldRef.set none
        reheldRef.set true
  let some up := d.parent | throw (IO.userError s!"{d}: no recovery folder above it")
  ensureRoot up
  let rfd ← dirHoldRaw 0xFFFFFFFFFFFFFFFF up.toString false
  let fd ← try dirHoldRaw rfd (d.fileName.getD "") true
    finally discard <| Ideil.Rt.IO.sysClose rfd
  let st ← (⟨fd⟩ : Ideil.Rt.IO.Fd).stat
  let h : Held := { path := d, fd, dev := st.dev, ino := st.ino }
  if let some old ← heldRef.get then discard <| Ideil.Rt.IO.sysClose old.fd
  heldRef.set (some h)
  return h

/-- The held folder when `p` is a file directly in it (`none`: `p` is elsewhere, or nothing is
held). -/
def heldFor (p : System.FilePath) : IO (Option Held) := do
  let some h ← heldRef.get | return none
  return if p.parent == some h.path then some h else none

/-- Writes `b` as the file `name` of the held folder `h`, as `Rt.IO.writeDurable` writes a file: a
temporary file of its own (created exclusively, mode 0600, never through a link) written and
flushed to the disk, renamed over `name` (a link there is replaced), then the folder flushed. Every
step is relative to the descriptor, so a folder swapped for a link is never written through. The
result is `none` when the folder's flush worked too, else why it failed (the copy is in place, but a
power cut can still lose its name). Throws when the folder is not current (`heldCurrent`). -/
def writeHeld (h : Held) (name : String) (b : ByteArray) : IO (Option String) := do
  if let some why ← heldCurrent h then throw (IO.userError why)
  let tmp := ((← Ideil.Rt.IO.durableTemp (h.path / name)).fileName.getD (name ++ ".tmp"))
  let f : Ideil.Rt.IO.Fd := ⟨← atOpenExcl h.fd tmp 0o600⟩
  try
    try
      f.writeAll b
      Ideil.Rt.IO.flushStep f "data"
    finally f.close
    if let some k ← Ideil.Rt.TestHooks.durableStandIn.get then k "rename"
    atRename h.fd tmp name
  catch e =>
    try atUnlink h.fd tmp catch _ => pure ()
    throw e
  try Ideil.Rt.IO.flushStep ⟨h.fd⟩ "dir"; return none catch e => return some (toString e)

/-- The file `name` of the held folder `h`, a regular file of at most `max` bytes, read without
following a link. -/
def readHeld (h : Held) (name : String) (max : Nat) : IO ByteArray :=
  atRead h.fd name max.toUInt64

/-- Removes the file `name` of the held folder `h` (a link itself, never what it names; a name that
is not there is no error). -/
def removeHeld (h : Held) (name : String) : IO Unit := atUnlink h.fd name

/-- True if the copy `p` lies in the folder of an instance of another computer
(`Instance.foreignTo` this computer's `hostId`): this computer never removes, sets aside or writes
such a copy. -/
def foreignCopy (p : System.FilePath) : IO Bool := do
  let some up := p.parent | return false
  let some i := Instance.ofName? (up.fileName.getD "") | return false
  return i.foreignTo (← hostId)

/-! ## What this computer may change

Every removal, rename and write of a file or folder under the recovery folder by its path takes an
`Ours`: a path checked not to be another computer's (`ours?`). Its constructor is private to this
file, so code outside this file cannot make one for a path `ours?` refused: a removal, a setting
aside or a write of another computer's copy cannot be written with these functions. The reach gate
holds the code outside this file to it (`LeanTests/Reach/RecoveryRule.lean`): a declaration that
names a function of this module and removes, renames, moves to the Trash or writes a path by itself
is a finding unless `LeanTests/Reach/Allow.lean` lists it. The one listed is the shell's job
dispatcher: the Explorer acts on the files that the user selects, those under the settings folder's
`recover/` too when the user opens that folder as a project; that is the user's own action on
files, not this code's. The creation of a missing folder (`ensureRoot`, `ensureDir`)
removes and overwrites nothing and is not such a change. (The writes and removals relative to the
held folder, `writeHeld` and `removeHeld`, change only this instance's own folder, which is never
another computer's.) -/

/-- A path under the recovery folder that this computer may remove, set aside or write: it is not
a copy in the folder of an instance of another computer (`foreignCopy`), and not such a folder.
Only `ours?` makes one. -/
structure Ours where
  private mk ::
  /-- The path. -/
  path : System.FilePath

/-- `p` as `Ours` when this computer may change it: not a copy of another computer
(`foreignCopy`), and not the folder of an instance of another computer (`Instance.foreignTo`);
`none` otherwise. -/
def ours? (p : System.FilePath) : IO (Option Ours) := do
  if ← foreignCopy p then return none
  if let some i := Instance.ofName? (p.fileName.getD "") then
    if i.foreignTo (← hostId) then return none
  return some ⟨p⟩

/-- Removes the file `o`: through the held folder when it is in it (`removeHeld`), else by its
path (`Rt.IO.remove`, which unlinks a link itself). -/
def Ours.remove (o : Ours) : IO Unit := do
  match ← heldFor o.path with
  | some h => removeHeld h (o.path.fileName.getD "")
  | none => Ideil.Rt.IO.remove o.path

/-- Removes the empty folder `o` (`Rt.IO.remove`). -/
def Ours.removeDir (o : Ours) : IO Unit := Ideil.Rt.IO.remove o.path

/-- Writes `b` as the file `o` durably (`Rt.IO.writeDurable`); true when its folder was flushed
too. -/
def Ours.writeDurable (o : Ours) (b : ByteArray) : IO Bool := Ideil.Rt.IO.writeDurable o.path b

/-- Renames the file `o` to `dst` in the same folder, exclusively (`Rt.IO.renameExclusive`: an
existing `dst` is never replaced). -/
def Ours.renameExclusive (o : Ours) (dst : System.FilePath) : IO Unit :=
  Ideil.Rt.IO.renameExclusive o.path dst

/-- Removes the copy `p`, when this computer may (`ours?`, `Ours.remove`). A copy of another
computer is left where it is. -/
def removeCopyFile (p : System.FilePath) : IO Unit := do
  if let some o ← ours? p then o.remove

/-- Removes this instance's folder when it holds nothing but temporary files of its own writes (a
quit that keeps no copy, `Ideil.UI.quitChecked`), and then lets go of it (a later write holds it
anew). Nothing else is touched. -/
def releaseOwn : IO Unit := do
  let some h ← heldRef.get | return
  try
    let names ← Ideil.Rt.IO.listDir h.path
    if names.all (·.startsWith ".") && (← heldCurrent h).isNone then
      for n in names do try removeHeld h n catch _ => pure ()
      if let some o ← ours? h.path then o.removeDir
      discard <| Ideil.Rt.IO.sysClose h.fd
      heldRef.set none
  catch _ => pure ()

/-- The canonical spelling of `p` that names its copy. It is absolute (a relative `p` is taken from
the current directory) and normalized, then its real path when it has one (`ConfigDir.canonical`).
-/
def canonicalOf (p : System.FilePath) : IO String := do
  let abs := Ideil.Core.Path.absOf p (← IO.currentDir)
  ConfigDir.canonical abs.toString

/-- The copies that `path?` calculated, by the path of the file as given. The terminal gives the
path of the copy to its signal handler on each edit. The shell calculates the copy of each unsaved
tab on each write. This cache stops the resolution of the same path each time. -/
initialize pathCache : IO.Ref (Std.HashMap String System.FilePath) ← IO.mkRef {}

/-- Where the recovery copy of the file `p` is kept (`none`: no recovery directory). -/
def path? (p : System.FilePath) : IO (Option System.FilePath) := do
  let some d ← dir | return none
  if let some r := (← pathCache.get)[p.toString]? then
    if r.parent == some d then return some r
  let r := pathIn d (← canonicalOf p)
  pathCache.modify fun m => (if m.size > 4096 then {} else m).insert p.toString r
  return some r

/-- This process starts over as a new instance, as the next start after a quit would: the instance
it was counts as ended (`Instance.alive` is false for it), a new id is made at the next `self`, and
the folder held open is let go. The test mains stage a quit and the next start in one process with
it; IDEiL itself never calls it. -/
def startOver : IO Unit := do
  if let some i ← selfRef.get then endedRef.modify (·.push i.name)
  selfRef.set none
  if let some h ← heldRef.get then discard <| Ideil.Rt.IO.sysClose h.fd
  heldRef.set none

/-- Makes the folder `d` ready for copies: this instance's folder is held open (`hold`); any other
folder (a recovery folder itself) is made as `ensureRoot` makes it. -/
def ensureDir (d : System.FilePath) : IO Unit := do
  if (← dir) == some d then discard <| hold d else ensureRoot d

/-- Writes `text` as the recovery copy `rp`, so that it survives a power cut after this returns.
These are the steps:

1. The directory is created for this user only.
2. The file is written with mode 0600, never through a symbolic link, to a temporary name.
3. The file is flushed to the disk and renamed into place (`writeHeld` in this instance's folder,
   relative to its descriptor; `Rt.IO.writeDurable` elsewhere). -/
def write (rp : System.FilePath) (text : String) : IO Unit := do
  if let some d := rp.parent then ensureDir d
  match ← heldFor rp with
  | some h => discard <| writeHeld h (rp.fileName.getD "") text.toUTF8
  | none =>
    let some o ← ours? rp | throw (IO.userError s!"{rp}: another computer's recovery copy")
    discard <| o.writeDurable text.toUTF8

/-- Writes the copy `bytes` as `rp`, as `write` does, then reads it back. This fails unless the file
now holds exactly `bytes`, they decode as a copy (`Backup.decode`), and the folder's entry was
flushed to the disk too: a write whose folder flush failed is made once more, and fails when the
flush fails again (`the recovery folder could not be flushed to the disk (…)`). In this instance's
folder the write and the read go through its descriptor (`writeHeld`, `readHeld`). Thus IDEiL never
counts as kept a copy that the next start refuses, or one that a power cut can still take away. -/
def writeChecked (rp : System.FilePath) (bytes : ByteArray) : IO Unit := do
  let once : IO (Option String) := do
    if let some d := rp.parent then ensureDir d
    let (back, unflushed) ← match ← heldFor rp with
      | some h =>
        let name := rp.fileName.getD ""
        let why ← writeHeld h name bytes
        pure (← readHeld h name (bytes.size + 1), why)
      | none =>
        let some o ← ours? rp | throw (IO.userError s!"{rp}: another computer's recovery copy")
        let flushed ← o.writeDurable bytes
        pure (← Ideil.Rt.IO.readBytes rp, if flushed then none else some "the flush failed")
    unless back == bytes do throw (IO.userError "the copy read back differs from what was written")
    if let .error why := Ideil.UI.Backup.decode back then
      throw (IO.userError s!"the copy does not read back as a copy ({why})")
    return unflushed
  if (← once).isNone then return
  if let some why ← once then
    throw (IO.userError s!"the recovery folder could not be flushed to the disk ({why})")

/-- Does a check that copies can be written in the recovery directory `d` now. IDEiL creates `d` for
this user when it is missing (`ensureDir`; this instance's folder is held open), then creates and
removes a file in it. The result is
`none` when copies can be written. Else it is the reason (a folder that cannot be written, a file at
its name, a full disk). -/
def probe (d : System.FilePath) : IO (Option String) := do
  try
    ensureDir d
    match ← heldFor (d / ".probe") with
    | some h =>
      if let some why ← heldCurrent h then throw (IO.userError why)
      -- a leftover probe (or a link at its name) goes first: it is unlinked, never followed
      try removeHeld h ".probe" catch _ => pure ()
      discard <| Ideil.Rt.IO.sysClose (← atOpenExcl h.fd ".probe" 0o600)
      removeHeld h ".probe"
    | none =>
      let some o ← ours? (d / ".probe") | throw (IO.userError s!"{d}: another computer's folder")
      try o.remove catch _ => pure ()
      Ideil.Rt.IO.writePrivate o.path ""
      o.remove
    return none
  catch e => return some (toString e)

/-! ## Untitled tabs and the scratchpad

A tab that was never saved has no file to name its copy after. Its copy is named after the
workspace root and the name of the tab (`untitledName`). The copy of the scratchpad is named after
the root (`scratchName`). Both go through the same `fileName`. Thus they are also single
components that start with a hex digit, and IDEiL never builds them from the text of the buffer. -/

/-- The copy's name of the untitled tab `name` in the workspace root `root`. -/
def untitledName (root name : String) : String :=
  fileName s!"untitled:{root}\x00/{name}"

/-- The copy's name of the scratchpad's input line in the workspace root `root`. -/
def scratchName (root : String) : String :=
  fileName s!"scratchpad:{root}\x00/scratchpad"

/-! ## Reading copies back -/

/-- True if `n` names a copy in a recovery folder. Such a name is not the temporary file of a write,
not a copy set aside because it cannot be read, and not an instance's folder (`instancePrefix`). -/
def isCopyName (n : String) : Bool :=
  !n.startsWith "." && !n.endsWith ".tmp" && !n.endsWith ".bad" && !n.startsWith instancePrefix

/-- The names of the folders in a recovery folder that are no instance's (`Instance.ofName?`) and
were already named in the log (`oddFolders`), so each is named once. -/
initialize oddLogged : IO.Ref (Array String) ← IO.mkRef #[]

/-- The folders in the recovery folder `d` whose names are no instance's (`Instance.ofName?`: a
name an IDEiL never writes, such as `inst-1_2-3-abcd` or `old`) and that hold a copy (an
`isCopyName` that is a regular file). A start offers their copies as it offers the copies directly
in `d`, so a folder that holds copies is never passed over. Each such name, with or without copies,
is named once in the log (standard error), each control character of the name as its picture
(`Ideil.Term.Screen.safeText`). A link is not followed. -/
def oddFolders (d : System.FilePath) (names : Array String) : IO (Array System.FilePath) := do
  let mut out := #[]
  for n in names do
    if (Instance.ofName? n).isSome then continue
    let isDir ← try pure ((← Ideil.Rt.IO.lstat (d / n)).kind == .dir) catch _ => pure false
    unless isDir do continue
    unless (← oddLogged.get).contains n do
      oddLogged.modify (·.push n)
      IO.eprintln s!"ideil: the recovery folder holds a folder whose name is no IDEiL instance's: \
        {Ideil.Term.Screen.safeText n} (its copies are offered as copies of no instance)"
    let inner ← try Ideil.Rt.IO.listDir (d / n) catch _ => continue
    let holds ← inner.anyM fun m => do
      unless isCopyName m do return false
      try return (← Ideil.Rt.IO.lstat (d / n / m)).kind == .file catch _ => return false
    if holds then out := out.push (d / n)
  return out

/-- Where copies are, in the recovery folder `d`: `d` itself (copies of no instance), each folder
whose name is no instance's but that holds copies (`oddFolders`, as `d`), and the folder of each
instance that `keep` accepts, each with its instance (`none` for `d` and the odd folders). An
instance's folder is a real folder whose name is an `Instance.name` (a link at such a name is
skipped). -/
def copyFolders (d : System.FilePath) (keep : Instance → IO Bool) :
    IO (Array (System.FilePath × Option Instance)) := do
  let names ← try Ideil.Rt.IO.listDir d catch _ => return #[]
  let mut out := #[(d, none)]
  for f in ← oddFolders d names do out := out.push (f, none)
  for n in names do
    let some i := Instance.ofName? n | continue
    let isDir ← try pure ((← Ideil.Rt.IO.lstat (d / n)).kind == .dir) catch _ => pure false
    if isDir && (← keep i) then out := out.push (d / n, some i)
  return out

/-- The folders whose copies a start may offer (`copyFolders`): the recovery folder `d` itself, the
folders with names of no instance that hold copies, the folder of each instance of this computer
that does not run now (`Instance.alive`), never this instance's own and never a live one's, and the
folder of each instance of another computer (`Instance.foreignTo`), whose liveness cannot be told
here (its copies are offered, and never removed by this recovery code). -/
def restorableFolders (d : System.FilePath) : IO (Array (System.FilePath × Option Instance)) := do
  let me ← self
  let host ← hostId
  copyFolders d fun i => do
    if i == me then return false
    if i.foreignTo host then return true
    return !(← i.alive)

/-- The first bytes of the file `p`, up to the header of a copy and the blank line after it
(`Backup.maxHeaderBytes` and two more). `Ideil.Rt.IO.readUser` reads them (a regular file only,
opened without blocking). This fails for anything else. -/
def readHead (p : System.FilePath) : IO ByteArray := do
  match ← Ideil.Rt.IO.readUser p (Ideil.UI.Backup.maxHeaderBytes + 2) (truncate := true) with
  | .ok b _ => return b
  | .absent => throw <| IO.userError s!"{p}: no such file or directory"
  | .refused r => throw <| IO.userError s!"{p} {r.text}"

/-- The copy `p` read back, or the reason why it is refused. The reasons are these:

* a link;
* something that is not a regular file;
* a file larger than a copy can be;
* a read error;
* a refused header (`Backup.headerRoot`) or a refused text (`Backup.decode`).

With `root? = some r`, IDEiL reads only the header of a copy of a different workspace root, and
the answer is `.ok none`. Never throws. -/
def readCopy (p : System.FilePath) (root? : Option String := none) :
    IO (Except String (Option Ideil.UI.Backup)) := do
  try
    let st ← Ideil.Rt.IO.lstat p
    if st.kind != .file then return .error "not a regular file"
    if st.size > Ideil.UI.Backup.maxHeaderBytes + Ideil.UI.Backup.maxTextBytes then
      return .error "larger than a recovery copy can be"
    if let some root := root? then
      match Ideil.UI.Backup.headerRoot (← readHead p) with
      | .error why => return .error why
      | .ok r => if r != root then return .ok none
    return (Ideil.UI.Backup.decode (← Ideil.Rt.IO.readBytes p)).map some
  catch e => return .error s!"cannot be read: {e}"

/-- The copies in the recovery folder `d` and in the folder of every instance in it, live or not,
each read and decoded (`readCopy`), or the reason it is refused. Never throws. -/
def scan (d : System.FilePath) : IO (Array (System.FilePath × Except String Ideil.UI.Backup)) := do
  let mut out := #[]
  for (f, _) in ← copyFolders d fun _ => pure true do
    let names ← try Ideil.Rt.IO.listDir f catch _ => continue
    for n in names do
      unless isCopyName n do continue
      let p := f / n
      let r ← readCopy p
      out := out.push (p, r.bind fun b? => match b? with
        | some b => .ok b
        | none => .error "no copy")
  return out

/-- The `n`-th name that a copy `p` set aside can take: `<p>.bad`, then `<p>.2.bad`, `<p>.3.bad`, ….
Each ends in `.bad`, so IDEiL does not read any of them as a copy (`isCopyName`). -/
def asideName (p : System.FilePath) (n : Nat) : System.FilePath :=
  if n ≤ 1 then p.toString ++ ".bad" else p.toString ++ s!".{n}.bad"

/-- The most names `setAside` tries. -/
def asideTries : Nat := 100

/-- Sets the copy `p` aside, under the first free `asideName`, by an exclusive rename. IDEiL keeps
it for the user to examine, and does not read it again. A copy set aside before is never replaced.
If no name is free, the copy stays where it is. IDEiL refuses it again at the next start, and never
removes it. -/
def setAside (p : Ours) : IO Unit := do
  for n in [1:asideTries + 1] do
    try p.renameExclusive (asideName p.path n); return
    catch _ => continue

/-- The age (seconds) at which a start removes a temporary file of the write of a copy
(`.<copy>.<clock>-<n>.tmp`, `Rt.IO.durableTemp`). Such a file is the write of a process that
crashed or was killed when it wrote. The name of a copy itself never starts with a dot
(`isCopyName`). Thus IDEiL never takes the copy of a file whose name ends in `.tmp` for such a file.
-/
def staleTempSeconds : Nat := 600

/-- Removes the temporary file `p` of the write of a copy when it is older than `staleTempSeconds`
(`now`, seconds after 1970). A younger file can be a write in progress of a different IDEiL. -/
def dropStaleTemp (p : Ours) (now : Nat) : IO Unit := do
  try
    let st ← Ideil.Rt.IO.lstat p.path
    if st.kind == .file && st.mtimeSec + staleTempSeconds < now then p.remove
  catch _ => pure ()

/-- Seconds after 1970, now. -/
def nowSeconds : IO Nat := do
  return (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.val.toNat

/-- The local time `t` (seconds after 1970) in the words of the restore notice: `14:32` when it is
the day of `now`, else `12 Nov 14:32`. -/
def stampOf (t now : Nat) : IO String := do
  try
    let rules ← Std.Time.Database.defaultGetLocalZoneRules
    let wall (x : Nat) :=
      let ts := Std.Time.Timestamp.ofSecondsSinceUnixEpoch ⟨Int.ofNat x⟩
      let off := (rules.findLocalTimeTypeForTimestamp ts).getTimeZone.offset
      Std.Time.PlainDateTime.ofWallTime (Std.Time.WallTime.ofTimestamp ts off)
    let d := wall t
    let n := wall now
    let two (k : Nat) : String := if k < 10 then s!"0{k}" else toString k
    let hm := s!"{two d.hour.val.toNat}:{two d.minute.val.toNat}"
    if d.year == n.year && d.month.val == n.month.val && d.day.val == n.day.val then return hm
    let months := #["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov",
      "Dec"]
    return s!"{d.day.val} {months[d.month.val.toNat - 1]!} {hm}"
  catch _ => return "an earlier session"

/-- The copy `p`, when it belongs to a workspace root that does not exist now (a folder deleted or
moved after the copy). This is the copy of a file or of an untitled tab, read and decoded. The
result is `none` for any other copy: its root exists, it has none, it is that of the scratchpad,
or it cannot be read. Never throws. -/
def orphan? (p : System.FilePath) : IO (Option Ideil.UI.Backup) := do
  try
    let .ok r := Ideil.UI.Backup.headerRoot (← readHead p) | return none
    if r.isEmpty || (← Ideil.Rt.IO.fileExists r) then return none
    match ← readCopy p with
    | .ok (some b) => return if b.kind == .scratch then none else some b
    | _ => return none
  catch _ => return none

/-! ## Copies the user discarded that could not be removed

A quit removes the copies of the changes the user discarded, and a save removes the copy of the
saved file. When such a removal fails (a folder that cannot be changed, a disk error), the copy is
still there, and the next start would restore it: text the user discarded, or an older text over the
saved file. So the quit records each such copy in the marker beside the recovery directory
(`markerOf`), and the next start neither restores a copy the marker names nor keeps it when it can
remove it (`loadFor`). The marker names a copy by its file name, its `time` and the hash of its
text, so a later copy at the same name is restored as usual. -/

/-- The marker of discarded copies of the recovery directory `d`: `<d>.discarded`, beside it, so
that it can be written when the directory itself cannot be changed. -/
def markerOf (d : System.FilePath) : System.FilePath := ⟨d.toString ++ ".discarded"⟩

/-- The largest marker, in bytes. A marker is never made larger: a copy that would take it past
this is not recorded (`markDiscarded` answers false, and the quit says the next start restores it),
and a marker found larger is left as it is and read as naming nothing. -/
def markerMaxBytes : Nat := 1048576

/-- The name of the copy `p` in the marker of the recovery folder `d`: its path below `d` (`name`
for a copy directly in `d`, `inst-…/name` for one in an instance's folder). -/
def markName (d p : System.FilePath) : String :=
  let ds := d.toString ++ "/"
  if p.toString.startsWith ds then (p.toString.drop ds.length).toString else p.fileName.getD ""

/-- The line of the marker that names the copy `b` kept under the name `name` (`markName`): the
name, the copy's `time` and 16 hex digits of the FNV-1a hash of its text, separated by tabs. -/
def markLine (name : String) (b : Ideil.UI.Backup) : String :=
  s!"{name}\t{b.time}\t{Ideil.Core.Hex.hexLower (fnv1a64 b.text).toNat 16}"

/-- The lines of the marker of the recovery directory `d`: `some #[]` when there is none, `none`
when one is there that cannot be read as a regular file of at most `markerMaxBytes` (it is then
never rewritten). A line with an empty name is dropped. -/
def readMarker (d : System.FilePath) : IO (Option (Array String)) := do
  let m := markerOf d
  let there ← try pure ((← Ideil.Rt.IO.lstat m).kind != .other) catch _ => pure false
  if !there then return some #[]
  match ← Ideil.Rt.IO.readControl m markerMaxBytes with
  | .ok b =>
    let t := Ideil.Rt.IO.decodeLossy b
    return some ((t.splitOn "\n").filter fun l => !l.isEmpty && !l.startsWith "\t").toArray
  | _ => return none

/-- Writes `lines` as the marker of `d` durably (`Rt.IO.writeDurable`), or removes the marker when
`lines` is empty. True when that succeeded. -/
def writeMarker (d : System.FilePath) (lines : Array String) : IO Bool := do
  try
    let some o ← ours? (markerOf d) | return false
    if lines.isEmpty then
      if ← Ideil.Rt.IO.fileExists o.path then o.remove
    else
      let text := "\n".intercalate lines.toList ++ "\n"
      discard <| o.writeDurable text.toUTF8
    return true
  catch _ => return false

/-- Records in the marker each copy of `paths` that is still there, so that the next start does
not restore it (the user discarded its text, or its file was saved). True when the marker now
names every such copy that can be read. A copy that cannot be read is not named: the next start
sets it aside anyway. False when the marker could not be written, when a marker is there that
cannot be read (`readMarker`), or when the new lines would take it past `markerMaxBytes`: older
lines are never dropped to make room. A copy of another computer (`foreignCopy`) is never named. -/
def markDiscarded (paths : Array System.FilePath) : IO Bool := do
  let some d ← root | return false
  let some old ← readMarker d | return false
  let mut lines := old
  for p in paths do
    if ← foreignCopy p then continue
    if let .ok (some b) ← readCopy p then
      let l := markLine (markName d p) b
      unless lines.contains l do lines := lines.push l
  if lines.size == old.size then return true
  if (lines.foldl (fun n l => n + l.utf8ByteSize + 1) 0) > markerMaxBytes then return false
  writeMarker d lines

/-- True if the copy `p` is named by the marker of the recovery folder (a copy that a quit discarded
and could not remove). -/
def isMarked (p : System.FilePath) : IO Bool := do
  let some d ← root | return false
  let some lines ← readMarker d | return false
  if lines.isEmpty then return false
  match ← readCopy p with
  | .ok (some b) => return lines.contains (markLine (markName d p) b)
  | _ => return false

/-- The copies of the file `p` that no live instance owns and that this instance did not write:
those directly in the recovery folder and in the folders of instances that no longer run
(`restorableFolders`), newest first by their modification time. File ▸ Restore from Recovery Copy
and the open message of a file use them. -/
def leftovers (p : System.FilePath) : IO (Array System.FilePath) := do
  let some d ← root | return #[]
  let name := fileName (← canonicalOf p)
  let mut out : Array (System.FilePath × Nat) := #[]
  for (f, _) in ← restorableFolders d do
    let c := f / name
    if let some st ← (try pure (some (← Ideil.Rt.IO.lstat c)) catch _ => pure none) then
      if st.kind == .file then out := out.push (c, st.mtimeSec * 1000000000 + st.mtimeNsec)
  return (out.qsort fun a b => a.2 > b.2).map (·.1)

/-- The key under which two copies restore into the same place: the path of a file, the name of an
untitled tab, or the Scratchpad's input. -/
def placeKey (b : Ideil.UI.Backup) : String :=
  match b.kind with
  | .file => "file:" ++ b.path
  | .untitled => "untitled:" ++ b.path
  | .scratch => "scratch:"

/-- The name of the untitled tab that a second copy of one place restores into (`loadFor`): the
place's own name and when the copy was written (`a.lean (recovered 14:32)`, `the Scratchpad's
input (recovered 12 Nov 14:32)`), with ` 2`, ` 3`, … when that name is taken. -/
def secondName (b : Ideil.UI.Backup) (stamp : String) (taken : Array String) : String := Id.run do
  let base := match b.kind with
    | .file => (System.FilePath.mk b.path).fileName.getD "file"
    | .untitled => b.path
    | .scratch => "the Scratchpad's input"
  let first := s!"{base} (recovered {stamp})"
  if !taken.contains first then return first
  for k in [2:1000] do
    let n := s!"{first} {k}"
    if !taken.contains n then return n
  return s!"{first} {taken.size}"

/-- The copies of the workspace root `root` (canonical, or `""` for no folder) that this start
offers, ready to restore (`State.applyBackups`). They are the copies directly in the recovery folder
and in the folders of instances that no longer run (`restorableFolders`); a live instance's copies
are never read. Each comes with its file as it is on disk now. The result also has the refused
copies (`readCopy`) set aside (`setAside`), with their reasons. Of a copy of a different root,
IDEiL reads only the header (`readCopy` with the root). Thus a start does not read the texts of the
copies of other workspaces.

**Two copies of one place** (`placeKey`: the same file, untitled tab name or Scratchpad input, of
two instances that ended): the newest is restored into the place; an older one with the same text
keeps nothing more and is removed (left, when either is another computer's); each other older one
is written again,
in its folder, as the copy of an untitled tab named after the place and its time (`secondName`),
then its old copy is removed, so that it opens in a tab of its own and nothing is lost. When that
write fails, the older copy stays where it is and is named in the second result.

**Another computer's copies** (`foreignCopy`) are offered and marked `foreign`, and nothing here
changes them: not set aside when they cannot be read (the log names them), not removed when the
marker names them, not written again as a second copy (an older one opens in a tab of its own from
where it is, or not at all when a copy restored here holds the same text), and their folder is not
removed.

A window without a folder (`root = ""`) also takes the file and untitled copies of roots that do
not exist now (`orphan?`). VS Code also restores the backups of a folder that is gone in an empty
window. Such a copy is shown, with its notice, so that it does not stay in the folder forever. It
goes after its tab is saved, or closed without a save. An instance's folder that holds no copy any
more (only old temporary files) is removed. -/
def loadFor (root : String) : IO (Array Ideil.UI.RestoreItem × Array String) := do
  let some d ← Recovery.root | return (#[], #[])
  let temp ← inTemp d
  let now ← nowSeconds
  let mut items : Array Ideil.UI.RestoreItem := #[]
  let mut refused := #[]
  let marked := (← readMarker d).getD #[]
  let folders ← restorableFolders d
  let host ← hostId
  for (f, i?) in folders do
    -- another computer's folder: read only, never changed here
    let foreign := match i? with | some i => i.foreignTo host | none => false
    let names ← try Ideil.Rt.IO.listDir f catch _ => continue
    for n in names do
      -- the temporary file of a write that never finished
      -- (only a dot name: a copy's own name never starts with a dot, whatever its file is called)
      if n.startsWith "." && n.endsWith ".tmp" then
        if let some o ← ours? (f / n) then dropStaleTemp o now
      unless isCopyName n do continue
      let p := f / n
      -- a folder is never a copy (one whose name is no instance's is read as a folder of copies,
      -- `oddFolders`)
      if ← (try pure ((← Ideil.Rt.IO.lstat p).kind == .dir) catch _ => pure false) then continue
      -- the header alone first: a copy of another workspace is not read further
      let b ← match ← readCopy p (some root) with
        | .error why =>
          if foreign then
            IO.eprintln s!"ideil: another computer's recovery copy cannot be read and is left \
              where it is: {Ideil.Term.Screen.safeText s!"{markName d p}: {why}"}"
            continue
          if let some o ← ours? p then setAside o
          refused := refused.push s!"{markName d p}: {why}"
          continue
        | .ok none =>
          if !root.isEmpty then continue
          match ← orphan? p with
          | some b => pure b
          | none => continue
        | .ok (some b) => pure b
      -- a copy the user discarded (or whose file was saved) that a quit could not remove
      if !marked.isEmpty && marked.contains (markLine (markName d p) b) then
        if let some o ← ours? p then try o.remove catch _ => pure ()
        continue
      let (disk, diskMtime, diskAt) ← if b.kind != .file then pure (none, none, none) else
        try
          if !(← Ideil.Rt.IO.fileExists b.path) then pure (none, none, none) else
          let m ← Ideil.Core.Document.mtimeOf b.path
          let (text, place) ← Ideil.Core.Document.readPlaced b.path fun p => Ideil.Rt.IO.readFile p
          pure (some text, m, some (Ideil.Core.Document.originOf place text.toUTF8))
        catch _ => pure (none, ← try Ideil.Core.Document.mtimeOf b.path catch _ => pure none, none)
      items := items.push
        { backup := b, copy := p.toString, disk, diskMtime, diskAt,
          stamp := ← stampOf b.time now, temp, foreign }
  -- two copies of one place: the newest restores there, each older one into a tab of its own
  let sorted := items.qsort fun a b => a.backup.time > b.backup.time
  let mut out : Array Ideil.UI.RestoreItem := #[]
  let mut seen : Array String := #[]
  let mut taken : Array String :=
    (items.filter (·.backup.kind == .untitled)).map (·.backup.path)
  for it in sorted do
    let k := placeKey it.backup
    if !seen.contains k then
      seen := seen.push k
      out := out.push it
      continue
    let p : System.FilePath := it.copy
    -- an older copy of the text the place's newest copy holds keeps nothing more: this
    -- computer's goes (when the newest is this computer's too), another computer's stays
    if let some w := out.find? fun o =>
        placeKey o.backup == k && o.backup.text == it.backup.text then
      if !w.foreign then
        if let some o ← ours? p then try o.remove catch _ => pure ()
      continue
    -- another computer's older copy of a text that a copy restored here holds already: nothing
    -- more to show (it stays where it is)
    if it.foreign && out.any (·.backup.text == it.backup.text) then continue
    let name := secondName it.backup it.stamp taken
    taken := taken.push name
    let b : Ideil.UI.Backup :=
      { it.backup with
        kind := .untitled, path := name, mtime := none,
        -- (the text is still that of the file, and its new tab must not count as a new document)
        place := it.backup.place.orElse fun _ =>
          if it.backup.kind == .file && it.backup.mtime.isSome then some it.backup.path else none }
    -- another computer's older copy opens in a tab of its own from where it is, never written
    -- again or removed here
    if it.foreign then
      out := out.push { it with backup := b, disk := none, diskMtime := none }
      continue
    let np := (p.parent.getD d) / untitledName b.root name
    let ok ← try
        let some o ← ours? np | pure false
        discard <| o.writeDurable b.encode.toUTF8
        match ← readCopy np with
        | .ok (some back) => pure (back == b)
        | _ => pure false
      catch _ => pure false
    if ok then
      if let some o ← ours? p then try o.remove catch _ => pure ()
      out := out.push { it with backup := b, copy := np.toString, disk := none, diskMtime := none }
    else
      refused := refused.push s!"{markName d p}: a second copy of one tab, kept where it is"
  -- the marker keeps only the lines of copies that are still there
  unless marked.isEmpty do
    let left ← marked.filterM fun l => do
      Ideil.Rt.IO.fileExists (d / ((l.splitOn "\t").headD ""))
    if left.size != marked.size then discard <| writeMarker d left
  -- the folder of an instance that ended and holds no copy any more goes
  for (f, i?) in folders do
    let some i := i? | continue
    if i.foreignTo host then continue
    let names ← try Ideil.Rt.IO.listDir f catch _ => continue
    if names.all fun n => n.startsWith "." && n.endsWith ".tmp" then
      for n in names do
        if let some o ← ours? (f / n) then dropStaleTemp o now
      if let some o ← ours? f then try o.removeDir catch _ => pure ()
  return (out, refused)

end Ideil.Project.Recovery
