/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Rt.Signal
import Ideil.Rt.TestHooks

/-!
# `Ideil.Rt.IO`: files, directories, processes and the clock over POSIX

Each operation here goes through `c/ideil_sys.c` or `c/ideil_spawn.c`. `c/ideil_sys.c` is a set of
wrappers, each for one system call (open/read/write/close/fstat/lseek,
stat/lstat/mkdir/opendir+readdir/ unlink/rmdir/rename, pipe/waitpid/kill, environ, clock_gettime).
`c/ideil_spawn.c` is `posix_spawnp` with the spawn attributes of the child.

All policy is in Lean: buffers, whole-file reads, UTF-8 validation, `mkdir -p`, and recursive
removal (never through a symbolic link). Also the merge of environments, the timeout loop and the
split into lines. This module uses none of the file, process or async modules of the toolchain.
These are the `FS` and `Process` namespaces under `IO`, and the libuv bindings.
`scripts/purity-check.sh` checks this.

## What stays on the Lean runtime, and why

* **Allocation and objects**: `ByteArray`, `String`, `Array` and their reference counts belong to
  the runtime (mimalloc and `lean.h`). An allocator written in Lean belongs in a native back end,
  not in this layer.
* **Strings**: UTF-8 validation uses `String.fromUTF8?`, the validator of the runtime. The
  whole-file reader of the toolchain also uses it. `firstInvalidUtf8` of IDEiL only finds the byte
  that is not valid, for the error message.
* **Errors**: the C side changes `errno` into an `IO.Error` with `lean_decode_io_error` of the
  runtime. Thus, the messages are the same as those of the toolchain ("no such file or directory
  (error code: 2)"). The `IO` monad itself belongs to the runtime.
* **Tasks**: the concurrent pipe readers and the pump for the build output are `IO.asTask` threads
  with `prio := .dedicated`. They do a blocking `read` on a dedicated thread. The thread pool of the
  runtime and `IO.sleep` stay.
* **Paths**: `System.FilePath` is plain Lean data, and IDEiL uses it as it is.

## Spawn attributes

Each child gets the descriptors 0, 1 and 2 of this process as `SpawnArgs` tells, and no other
descriptor. Each other descriptor is closed when the child starts, also when it was not marked
close-on-exec. (The libraries of the system, among them the shader cache of Metal, open files that
are not marked.) The child starts with each signal at its default action and with no signal blocked.

A child with `SpawnArgs.ownGroup` (a build) runs in its own process group. This group also holds a
stopped placeholder (`/bin/sleep`, the leader of the group, a child of this process). This process
can end in any way (also by `SIGKILL`). The group then loses its last parent in the session when it
has a stopped member. The system then sends `SIGHUP` and `SIGCONT` to each process in the group (the
rule for orphaned process groups of POSIX). Thus, the build and all that it started end with this
process. The placeholder prevents the reuse of the number of the group while the child runs. IDEiL
kills the placeholder when the child is reaped.

Each child also starts with two attributes:

* Its quality-of-service class (`SpawnArgs.qos`). `inherit` lets the system decide. `utility` and
  `background` clamp the child and all that it starts. Thus, builds stay off the cores that the
  worker of the active file and the UI use.
* Reset exception ports. When this process runs under the crash reporter of a terminal, the crash,
  resource and guard exception ports of the child are reset. (The crash reporter is a task-level
  `EXC_CRASH` handler, as the Crashpad of VS Code sets for each process in its terminal.) Thus, a
  child that aborts gets the small crash report of the system. It does not get a memory dump of up
  to 2 GiB in the folder of the reporter. When IDEiL starts from Finder or the Dock, there is no
  such handler, and nothing changes.

## References

* `docs/design/testing.md`: the dumps that the crash reporter of a terminal wrote for test children.
  Also the reset that the test scripts apply (`scripts/crashpad_off.py`).
* `docs/design/frame-pacing.md`: the classes that IDEiL gives its threads and children.
-/

namespace Ideil.Rt.IO

/-! ## Raw wrappers (`c/ideil_sys.c`) -/

/-- The C binding of `open(2)` (close-on-exec). The values of `kind` are these:

* 0: open to read;
* 1: open to write (create, truncate);
* 2: open to append (create);
* 3: as 1, but private (created with mode 0600, and never through a symbolic link: the call fails on
  one);
* 4: open to read, without blocking and never through a symbolic link;
* 5: open to read, without blocking, through links.

The result is the descriptor. -/
@[extern "ideil_sys_open"] opaque sysOpen (path : @& String) (kind : UInt32) : IO UInt64
/-- The C binding of `close(2)`. -/
@[extern "ideil_sys_close"] opaque sysClose (fd : UInt64) : IO UInt64
/-- The C binding of `read(2)`: up to `n` bytes as a fresh `ByteArray`. -/
@[extern "ideil_sys_read"] opaque sysRead (fd : UInt64) (n : UInt64) : IO ByteArray
/-- The C binding of `write(2)`. It writes `buf` from byte `off`, and returns the number of bytes
written. -/
@[extern "ideil_sys_write"]
opaque sysWrite (fd : UInt64) (buf : @& ByteArray) (off : UInt64) : IO UInt64
/-- The C binding of `lseek(2)`. If `whence` is 0, it sets the offset. If 1, it adds to the current
offset. If 2, it counts from the end. The result is the new offset. -/
@[extern "ideil_sys_lseek"]
opaque sysLseek (fd : UInt64) (off : Int64) (whence : UInt32) : IO UInt64
/-- The C binding of `stat(2)`: `#[kind (0 file, 1 directory, 2 other), size in bytes, mtime
seconds, mtime nanoseconds, device, inode, link count, ctime seconds, ctime nanoseconds]`. -/
@[extern "ideil_sys_stat"] opaque sysStat (path : @& String) : IO (Array UInt64)
/-- The C binding of `lstat(2)`, with the layout of `sysStat` and kind 3 for a symbolic link (the
link itself, not what it names). -/
@[extern "ideil_sys_lstat"] opaque sysLstat (path : @& String) : IO (Array UInt64)
/-- The C binding of `fstat(2)`, with the layout of `sysStat`. -/
@[extern "ideil_sys_fstat"] opaque sysFstat (fd : UInt64) : IO (Array UInt64)
/-- The C binding of `mkdir(2)` with the permission bits `mode` (less the process's umask). -/
@[extern "ideil_sys_mkdir"] opaque sysMkdir (path : @& String) (mode : UInt32) : IO UInt64
/-- The C binding of `unlink(2)`. -/
@[extern "ideil_sys_unlink"] opaque sysUnlink (path : @& String) : IO UInt64
/-- The C binding of `rmdir(2)`. -/
@[extern "ideil_sys_rmdir"] opaque sysRmdir (path : @& String) : IO UInt64
/-- The C binding of `rename(2)`. -/
@[extern "ideil_sys_rename"] opaque sysRename (src dst : @& String) : IO UInt64
/-- The C binding of a directory list: the entry names, without `.` and `..`. -/
@[extern "ideil_sys_list_dir"] opaque sysListDir (path : @& String) : IO (Array String)
/-- The C binding of a bounded directory list: at most `max` entry names (without `.` and `..`).
They are in the order that the directory gives them. The binding never reads the rest. -/
@[extern "ideil_sys_list_dir_max"]
opaque sysListDirMax (path : @& String) (max : UInt32) : IO (Array String)
/-- The C binding of `removeAll` (`c/ideil_rmtree.c`). It drops the trailing slashes of `path` and
refuses an empty path, `/` and a last component `.` or `..`. If `path` is not a real directory, the
binding unlinks it. If not, it empties the directory relative to its open descriptor (`openat` with
`O_NOFOLLOW`, `fstatat`, `unlinkat`) and removes it. It goes into at most 100 levels of folders. -/
@[extern "ideil_sys_remove_tree"] opaque sysRemoveTree (path : @& String) : IO Unit
/-- The C binding of `pipe(2)`: `(read end << 32) | write end`, both close-on-exec. -/
@[extern "ideil_sys_pipe"] opaque sysPipe : IO UInt64
/-- The C binding of `posix_spawnp` (`c/ideil_spawn.c`). It returns the pid. The arguments are
these:

* `argv` (`argv[0]` is found on `PATH`);
* `envp` (empty: inherit);
* `cwd` (`""`: inherit);
* the descriptors that the child gets as 0, 1 and 2. The value `i` for stream `i` means this
  process's own descriptor `i`, inherited as itself. No other descriptor goes to the child;
* its class `qos` (`SpawnQos.code`);
* its process group `pg`. `0` means the group of this process, and `1` means a new group with the
  child as leader. Other values mean the existing group `pg`.

Each signal starts at its default action, and no signal is blocked. Under the crash reporter of a
terminal, the crash exception ports of the child are reset (see the module docstring). This does not
occur if `qos` has bit 8 set (`0x100`, the `keepCrashPorts` of the test build). Then an inherited
handler stays. -/
@[extern "ideil_sys_spawn"] opaque sysSpawn (argv envp : @& Array String) (cwd : @& String)
    (f0 f1 f2 qos : UInt32) (pg : UInt64) : IO UInt64
/-- The C binding of `waitpid`. It returns 0 when the child runs, or else 1 plus its exit status
(128 + signal when killed). With `nohang`, it returns at once and does not wait. -/
@[extern "ideil_sys_wait"] opaque sysWait (pid : UInt64) (nohang : Bool) : IO UInt64
/-- The C binding of `kill(2)`. -/
@[extern "ideil_sys_kill"] opaque sysKill (pid : UInt64) (sig : UInt32) : IO UInt64
/-- The C binding of the process environment, as `KEY=value` strings. -/
@[extern "ideil_sys_environ"] opaque sysEnviron : IO (Array String)
/-- The C binding of `clock_gettime(CLOCK_MONOTONIC)`, in nanoseconds. -/
@[extern "ideil_sys_mono_ns"] opaque sysMonoNs : IO UInt64

/-! ## Clock -/

/-- The monotonic clock in nanoseconds. -/
def monoNanos : IO Nat := return (← sysMonoNs).toNat
/-- The monotonic clock in milliseconds. -/
def monoMs : IO Nat := return (← sysMonoNs).toNat / 1000000

/-! ## File descriptors -/

/-- An owned file descriptor. -/
structure Fd where
  /-- The descriptor number. -/
  fd : UInt64
  deriving Inhabited, BEq, Repr

namespace Fd

/-- Opens the file at `p` to read it. -/
def openRead (p : System.FilePath) : IO Fd := return ⟨← sysOpen p.toString 0⟩
/-- Opens the file at `p` to write it, and creates it. The file is truncated unless `append` is
true. -/
def openWrite (p : System.FilePath) (append := false) : IO Fd :=
  return ⟨← sysOpen p.toString (if append then 2 else 1)⟩
/-- Opens the file at `p` to write it. It creates the file with mode 0600, or truncates it. The
function fails when `p` is a symbolic link. -/
def openPrivate (p : System.FilePath) : IO Fd := return ⟨← sysOpen p.toString 3⟩
/-- Opens the file at `p` to read it, without blocking (a FIFO opens at once, with no writer). It
never opens through a symbolic link, and it fails when `p` is one. -/
def openNoFollow (p : System.FilePath) : IO Fd := return ⟨← sysOpen p.toString 4⟩
/-- Opens the file at `p` to read it, without blocking (a FIFO opens at once, with no writer). It
follows symbolic links, and a loop fails at once. The caller decides on what was opened (`Fd.stat`).
An example is `readUser`. -/
def openUser (p : System.FilePath) : IO Fd := return ⟨← sysOpen p.toString 5⟩
/-- Close the descriptor (an error from `close(2)` is ignored). -/
def close (f : Fd) : IO Unit := discard <| sysClose f.fd

/-- Up to `n` bytes. The result is empty at the end of the file. The function blocks until there is
data. -/
def readSome (f : Fd) (n : Nat := 65536) : IO ByteArray := sysRead f.fd n.toUInt64

/-- All bytes until end of file. -/
partial def readToEnd (f : Fd) (chunk : Nat := 65536) : IO ByteArray := do
  let rec go (acc : ByteArray) : IO ByteArray := do
    let b ← f.readSome chunk
    -- the first chunk is kept as it is: a whole file read at once is never copied
    if b.isEmpty then return acc else go (if acc.isEmpty then b else acc ++ b)
  go .empty

/-- Write every byte (loops over short writes). -/
partial def writeAll (f : Fd) (b : ByteArray) : IO Unit := do
  let rec go (off : Nat) : IO Unit := do
    if off < b.size then
      let n ← sysWrite f.fd b off.toUInt64
      go (off + n.toNat)
  go 0

/-- Moves the file offset (`whence` 0 from the start, 1 from the current offset, 2 from the end).
Returns the new offset. -/
def seek (f : Fd) (off : Int) (whence : UInt32 := 0) : IO Nat :=
  return (← sysLseek f.fd (Int64.ofInt off) whence).toNat

end Fd

/-! ## Metadata -/

/-- What a path names. -/
inductive Kind where
  /-- A regular file. -/
  | file
  /-- A directory. -/
  | dir
  /-- Anything else (device, socket, ...). -/
  | other
  /-- A symbolic link (only `lstat` reports one: `stat` follows it). -/
  | link
  deriving BEq, Inhabited, Repr

/-- File metadata. -/
structure Stat where
  /-- What the path is. -/
  kind : Kind
  /-- The size in bytes. -/
  size : Nat
  /-- The modification time: seconds and nanoseconds after the epoch. -/
  mtimeSec : Nat
  /-- The nanoseconds part of the modification time. -/
  mtimeNsec : Nat
  /-- The device the file is on. -/
  dev : Nat := 0
  /-- The inode that names the file on its device. -/
  ino : Nat := 0
  /-- The number of names (hard links) the file has. -/
  nlink : Nat := 1
  /-- The time of the last change of the file or of what is recorded about it, in seconds and
  nanoseconds after the epoch. No program can set it to an earlier one, so a file that got an old
  modification time, or that was moved, has a new one. -/
  ctimeSec : Nat := 0
  /-- The nanoseconds part of that time. -/
  ctimeNsec : Nat := 0
  deriving BEq, Inhabited, Repr

private def decodeStat (a : Array UInt64) : Stat :=
  { kind := match a[0]! with | 0 => .file | 1 => .dir | 3 => .link | _ => .other
    size := a[1]!.toNat, mtimeSec := a[2]!.toNat, mtimeNsec := a[3]!.toNat,
    dev := (a[4]?.map (·.toNat)).getD 0, ino := (a[5]?.map (·.toNat)).getD 0,
    nlink := (a[6]?.map (·.toNat)).getD 1,
    ctimeSec := (a[7]?.map (·.toNat)).getD 0, ctimeNsec := (a[8]?.map (·.toNat)).getD 0 }

/-- Metadata of the file at `p` (symbolic links are followed). -/
def stat (p : System.FilePath) : IO Stat := return decodeStat (← sysStat p.toString)
/-- Metadata of `p` itself: a symbolic link is reported as `.link`, not followed. -/
def lstat (p : System.FilePath) : IO Stat := return decodeStat (← sysLstat p.toString)
/-- Metadata of the open descriptor. -/
def Fd.stat (f : Fd) : IO Stat := return decodeStat (← sysFstat f.fd)

/-- `(seconds, nanoseconds)`, or `none` if `p` cannot be stat'ed. -/
def mtime? (p : System.FilePath) : IO (Option (Nat × Nat)) := do
  try let s ← stat p; return some (s.mtimeSec, s.mtimeNsec) catch _ => return none

/-- True if `p` exists. -/
def fileExists (p : System.FilePath) : IO Bool := do
  try discard <| stat p; return true catch _ => return false

/-- True if `p` is a directory that exists (a symbolic link to one counts). -/
def isDir (p : System.FilePath) : IO Bool := do
  try return (← stat p).kind == .dir catch _ => return false

/-- True if `p` itself is a symbolic link (dangling or not). -/
def isLink (p : System.FilePath) : IO Bool := do
  try return (← lstat p).kind == .link catch _ => return false

/-- True if `p` is a directory and not a symbolic link to one. This is what a walk can go into. -/
def isRealDir (p : System.FilePath) : IO Bool := do
  try return (← lstat p).kind == .dir catch _ => return false

/-! ## Whole files -/

/-- Run `k` on the descriptor from `open_` and close it afterwards, even on failure. -/
def withFd {α} (open_ : IO Fd) (k : Fd → IO α) : IO α := do
  let f ← open_
  try k f finally f.close

/-- The byte offset of the first byte that breaks UTF-8 (for the error message). The validation
itself is `String.fromUTF8?`. -/
def firstInvalidUtf8 (b : ByteArray) : Nat := Id.run do
  let mut i := 0
  while i < b.size do
    let c := b[i]!
    let (n, lo, hi) : Nat × UInt8 × UInt8 :=
      if c < 0x80 then (0, 0x80, 0xBF)
      else if c < 0xC2 then (99, 0, 0)
      else if c < 0xE0 then (1, 0x80, 0xBF)
      else if c == 0xE0 then (2, 0xA0, 0xBF)
      else if c == 0xED then (2, 0x80, 0x9F)
      else if c < 0xF0 then (2, 0x80, 0xBF)
      else if c == 0xF0 then (3, 0x90, 0xBF)
      else if c < 0xF4 then (3, 0x80, 0xBF)
      else if c == 0xF4 then (3, 0x80, 0x8F)
      else (99, 0, 0)
    if n == 99 || i + n ≥ b.size then return i
    for k in [1:n+1] do
      let d := b[i + k]!
      let (l, h) := if k == 1 then (lo, hi) else ((0x80 : UInt8), (0xBF : UInt8))
      if d < l || d > h then return i
    i := i + n + 1
  return b.size

/-- Decode UTF-8 or fail with the path and byte offset. -/
def decodeUtf8 (what : String) (b : ByteArray) : IO String :=
  match String.fromUTF8? b with
  | some s => return s
  | none => throw <| IO.userError
      s!"{what}: not valid UTF-8 (invalid byte at offset {firstInvalidUtf8 b}); not loaded"

/-- Decodes UTF-8, and replaces each byte that is not valid with U+FFFD (for process output). -/
def decodeLossy (b : ByteArray) : String :=
  match String.fromUTF8? b with
  | some s => s
  | none => Id.run do
    let mut out := ""
    let mut i := 0
    while i < b.size do
      let j := firstInvalidUtf8 (b.extract i b.size)
      out := out ++ String.fromUTF8! (b.extract i (i + j))
      i := i + j
      if i < b.size then
        out := out.push '�'
        i := i + 1
    return out

/-- The size limit of `readControl` by default, in bytes: a one-line file such as `lean-toolchain`
is far below it. -/
def controlFileMax : Nat := 4096

/-- At most `cap + 1` bytes of the regular file that is open as `f`. Its size was `size` when it was
opened. The first read asks for `min cap size + 1` bytes (one read of the correct size, then the end
of the file). The limit bounds the loop, because a regular file answers each read at once. -/
def readCapped (f : Fd) (cap size : Nat) : IO ByteArray := do
  let mut acc ← f.readSome (min cap size + 1)
  if acc.isEmpty then return acc
  for _ in [0:cap + 2] do
    if acc.size > cap then break
    let b ← f.readSome (min 65536 (cap + 1 - acc.size))
    if b.isEmpty then break
    acc := acc ++ b
  return acc

/-- What `readControl` found at a path. -/
inductive ControlRead where
  /-- Nothing is there (or the path cannot be examined). -/
  | absent
  /-- Something is there that the function does not read (`why`). It is not a regular file (a
  symbolic link, a FIFO, a device, a directory), or it is larger than the limit. -/
  | refused (why : String)
  /-- The file's bytes (with `truncate`, the first bytes of a larger file, up to the limit). -/
  | ok (bytes : ByteArray)
  deriving Inhabited

/-- A small control file (`lean-toolchain`, a lakefile, the settings of elan). The function reads it
so that a crafted file cannot stall or exhaust the reader:

* it reads only a regular file. `lstat` decides this without a symbolic link followed, and the
  function checks it again on the open descriptor;
* it opens the file without blocking, and never through a link;
* it reads at most `cap` bytes.

The function refuses a larger file. With `truncate`, it reads such a file up to `cap` bytes. -/
def readControl (p : System.FilePath) (cap : Nat := controlFileMax) (truncate : Bool := false) :
    IO ControlRead := do
  let some st ← (try some <$> lstat p catch _ => pure none) | return .absent
  let notRegular (k : Kind) : Option String := match k with
    | .file => none
    | .link => some s!"{p} is a symbolic link"
    | .dir => some s!"{p} is a directory"
    | .other => some s!"{p} is not a regular file"
  if let some why := notRegular st.kind then return .refused why
  if st.size > cap && !truncate then return .refused s!"{p} is larger than {cap} bytes"
  let f ← try Fd.openNoFollow p catch e => return .refused s!"{p}: {e}"
  try
    -- the path may name something else since the `lstat`: decide again on what was opened
    let fs ← f.stat
    if let some why := notRegular fs.kind then return .refused why
    let acc ← readCapped f cap fs.size
    if acc.size ≤ cap then return .ok acc
    if truncate then return .ok (acc.extract 0 cap)
    return .refused s!"{p} is larger than {cap} bytes"
  finally f.close

/-- The text of the small control file at `p` (`readControl`, decoded with loss). The result is `""`
for all that the function does not read. -/
def readControlText (p : System.FilePath) (cap : Nat := controlFileMax) (truncate : Bool := false) :
    IO String := do
  match ← readControl p cap truncate with
  | .ok b => return decodeLossy b
  | _ => return ""

/-- The size limit of `readUser` by default, in bytes (256 MiB): above it a file is not opened
in a tab. -/
def userFileMax : Nat := 256 * 1024 * 1024

/-- Why `readUser` read nothing from a path that names something. -/
inductive UserRefusal where
  /-- A directory. -/
  | dir
  /-- Not a regular file: a FIFO, a device or a socket. -/
  | special
  /-- A regular file of `size` bytes, over the limit `cap`. -/
  | tooLarge (size cap : Nat)
  /-- A symbolic link that leads nowhere: a loop, or a target that does not exist. -/
  | badLink
  /-- The open or the read failed, for the reason given. -/
  | failed (why : String)
  deriving Inhabited, BEq, Repr

/-- `n` bytes as a message says them: a whole number of MiB or of KiB as such (`4 MiB`, `512 KiB`),
any other number in bytes, so two sizes that differ never read alike. -/
def sizeText (n : Nat) : String :=
  if n ≥ 1048576 && n % 1048576 == 0 then s!"{n / 1048576} MiB"
  else if n ≥ 1024 && n % 1024 == 0 then s!"{n / 1024} KiB"
  else s!"{n} bytes"

/-- Why a file of `size` bytes is over the limit `cap`, both in bytes when one of them is no whole
number of KiB, so that the two compare at sight. -/
def overLimitText (size cap : Nat) : String :=
  let (a, b) := if size % 1024 == 0 && cap % 1024 == 0 then (sizeText size, sizeText cap)
    else (s!"{size} bytes", s!"{cap} bytes")
  s!"{a}; the limit is {b}"

/-- The refusal as the end of a sentence about the file ("x.png is not a regular file"). -/
def UserRefusal.text : UserRefusal → String
  | .dir => "is a directory"
  | .special => "is not a regular file (a pipe, a device or a socket)"
  | .tooLarge size cap => s!"is too large to open ({overLimitText size cap})"
  | .badLink => "is a symbolic link that leads nowhere (a loop or a missing target)"
  | .failed why => s!"cannot be read: {why}"

/-- What `readUser` found at a path. -/
inductive UserRead where
  /-- Nothing is there. -/
  | absent
  /-- Something is there that is not read (`UserRefusal`). -/
  | refused (r : UserRefusal)
  /-- The file's bytes (with `truncate`, at most the limit), and its metadata at the open. -/
  | ok (bytes : ByteArray) (st : Stat)
  deriving Inhabited

/-- A file that the user opens to view or edit it. Examples are the text of a tab, the header of an
image, a tab of a session, a recent file and an argument. The function reads it so that no path can
stall the caller:

* it follows symbolic links, and a loop fails at once;
* it opens the file without blocking (a FIFO with no writer opens at once);
* it reads the file only when the opened descriptor is a regular file of at most `cap` bytes.

The function refuses a larger file before it opens it. With `truncate`, it reads such a file up to
`cap` bytes. Each path returns quickly: a FIFO, a device, a socket, a directory, a link loop, and a
file over the limit. -/
def readUser (p : System.FilePath) (cap : Nat := userFileMax) (truncate : Bool := false) :
    IO UserRead := do
  let some st ← (try some <$> stat p catch _ => pure none)
    | return if ← isLink p then .refused .badLink else .absent
  let kindRefusal (k : Kind) : Option UserRefusal := match k with
    | .file => none
    | .dir => some .dir
    | _ => some .special
  if let some r := kindRefusal st.kind then return .refused r
  if st.size > cap && !truncate then return .refused (.tooLarge st.size cap)
  let f ← try Fd.openUser p catch e => return .refused (.failed (toString e))
  try
    -- the path may name something else since the `stat`: decide again on what was opened
    let fs ← f.stat
    if let some r := kindRefusal fs.kind then return .refused r
    if fs.size > cap && !truncate then return .refused (.tooLarge fs.size cap)
    let acc ← readCapped f cap fs.size
    if acc.size ≤ cap then return .ok acc fs
    if truncate then return .ok (acc.extract 0 cap) fs
    return .refused (.tooLarge acc.size cap)
  catch e => return .refused (.failed (toString e))
  finally f.close

/-- All bytes of the file at `p`, read by `readUser` (thus, no path stalls the caller). The function
fails with the reason for all that is not a regular file of at most `cap` bytes. It also fails for a
file that does not exist. Examples are a directory, a FIFO, a device, a socket, a loop of symbolic
links and a larger file.

Each whole-file read in IDEiL goes through this function or `readUser`. The reach gate
(`lake exe ideil-reach check`) fails on a declaration that opens a file and is not in its lists. -/
def readBytes (p : System.FilePath) (cap : Nat := userFileMax) : IO ByteArray := do
  match ← readUser p cap with
  | .ok b _ => return b
  | .absent => throw <| IO.userError s!"{p}: no such file or directory"
  | .refused r => throw <| IO.userError s!"{p} {r.text}"

/-- The text of the file at `p` (`readBytes`). The function fails when the text is not valid UTF-8.
-/
def readFile (p : System.FilePath) (cap : Nat := userFileMax) : IO String := do
  decodeUtf8 p.toString (← readBytes p cap)

/-- Writes `b` to `p`, and creates or truncates it. -/
def writeBytes (p : System.FilePath) (b : ByteArray) : IO Unit :=
  withFd (Fd.openWrite p) (·.writeAll b)

/-- Writes the UTF-8 text `s` to `p`, and creates or truncates it. -/
def writeFile (p : System.FilePath) (s : String) : IO Unit := writeBytes p s.toUTF8

/-- Write the UTF-8 text `s` to `p` for this user only (`Fd.openPrivate`: created with mode 0600,
never through a symbolic link). -/
def writePrivate (p : System.FilePath) (s : String) : IO Unit :=
  withFd (Fd.openPrivate p) (·.writeAll s.toUTF8)

/-! ## Directories -/

/-- Entry names (no `.`/`..`), sorted. -/
def listDir (p : System.FilePath) : IO (Array String) := do
  return (← sysListDir p.toString).qsort (· < ·)

/-- At most `max` entry names of `p` (without `.` and `..`), sorted, and a flag that is true if
there were more. The list stops the read of the directory after `max + 1` names. Thus, a folder of a
million entries costs no more than `max`. -/
def listDirMax (p : System.FilePath) (max : Nat) : IO (Array String × Bool) := do
  let names ← sysListDirMax p.toString (min (max + 1) 0xFFFFFFFF).toUInt32
  return ((names.extract 0 max).qsort (· < ·), names.size > max)

/-- Create the directory `p` (its parent must exist) with the permission bits `mode`. -/
def mkdir (p : System.FilePath) (mode : UInt32 := 0o755) : IO Unit :=
  discard <| sysMkdir p.toString mode

/-- `mkdir -p`. -/
partial def mkdirAll (p : System.FilePath) : IO Unit := do
  if ← isDir p then return
  if let some parent := p.parent then
    if parent != p && !parent.toString.isEmpty then mkdirAll parent
  try mkdir p catch e => unless ← isDir p do throw e

/-- Remove a file, a symbolic link (the link itself, never what it names) or an empty
directory. -/
def remove (p : System.FilePath) : IO Unit := do
  if ← isRealDir p then discard <| sysRmdir p.toString else discard <| sysUnlink p.toString

/-- `rm -r` that never follows a symbolic link. The function unlinks a link at any place in the
tree, `p` itself included, and touches nothing behind it. (Examples are a link to a folder outside
`p`, to a file, a dangling link and a cycle of links.)

Each step below `p` is relative to the open descriptor of the folder that it is in
(`sysRemoveTree`). No step uses a path from the top. Thus, if a different process replaces a folder
with a link during the removal, the removal cannot go outside `p`. Only the path of `p` itself is
resolved. Trailing slashes of `p` are dropped, so `p` names the entry itself (`ln/` is the link
`ln`, never the folder it names). An empty path, `/` and a path whose last component is `.` or `..`
are refused. The function refuses folders nested more than 100 levels deep (the error names `p`). -/
def removeAll (p : System.FilePath) : IO Unit := sysRemoveTree p.toString

/-- Rename `src` to `dst`. -/
def rename (src dst : System.FilePath) : IO Unit :=
  discard <| sysRename src.toString dst.toString

/-- The C binding of an exclusive rename (`renamex_np` with `RENAME_EXCL` on macOS,
`renameat2` with `RENAME_NOREPLACE` on Linux). -/
@[extern "ideil_sys_rename_excl"] opaque sysRenameExcl (src dst : @& String) : IO UInt64

/-- Moves `src` to `dst` in one step, only when `dst` names nothing. The function fails when `dst`
is anything, also an empty directory or a dangling symbolic link. (A plain rename replaces or
follows these.) -/
def renameExclusive (src dst : System.FilePath) : IO Unit :=
  discard <| sysRenameExcl src.toString dst.toString

/-- `c/ideil_flush.c`: flushes the file of descriptor `fd` to the disk itself. On macOS this is
`fcntl(F_FULLFSYNC)`, because `fsync` alone leaves the data in the cache of the drive. On a file
system without it, this is `fsync`. On the descriptor of a folder, this flushes its entries (for
example, a rename into it). -/
@[extern "ideil_fd_flush_to_disk"] opaque sysFlushToDisk (fd : UInt64) : IO Unit

/-- Flush `f`'s file (or, for a folder, its entries) to the disk itself (`sysFlushToDisk`). -/
def Fd.flushToDisk (f : Fd) : IO Unit := sysFlushToDisk f.fd

/-- `flushToDisk`, or the stand-in of the test (`TestHooks.durableStandIn`). The stand-in is called
first with the name of the step (`"data"` for the file, `"dir"` for the entry of the folder). It can
throw to simulate a failure there. -/
def flushStep (f : Fd) (step : String) : IO Unit := do
  if let some k ← TestHooks.durableStandIn.get then k step
  f.flushToDisk

private builtin_initialize durableSeq : IO.Ref Nat ← IO.mkRef 0

/-- A new temporary name for `writeDurable` next to `p`, `.<name>.<clock>-<n>.tmp`. A counter makes
it new for each write of this process, and the monotonic clock makes it new for each other process.
It starts with a dot, so it is never the name of a file that a reader of the folder takes as its
own. (The name of a recovery copy never starts with a dot: `Recovery.isCopyName`.) -/
def durableTemp (p : System.FilePath) : IO System.FilePath := do
  let n ← durableSeq.modifyGet fun n => (n, n + 1)
  let dir := (p.parent.filter (!·.toString.isEmpty)).getD "."
  return dir / s!".{p.fileName.getD "file"}.{← monoNanos}-{n}.tmp"

/-- True if `name` is a temporary name that `durableTemp` gives for the file named `base`. -/
def isDurableTemp (base name : String) : Bool :=
  name.startsWith ("." ++ base ++ ".") && name.endsWith ".tmp"

/-- The C binding of an exclusive create (`c/ideil_save.c`). It is `open(2)` to write, with
`O_CREAT | O_EXCL` and the permission bits `mode` (less the umask). It fails when something takes
the name, also a symbolic link (dangling or not). Thus, it never writes through a link. -/
@[extern "ideil_sys_open_excl"] opaque sysOpenExcl (path : @& String) (mode : UInt32) : IO UInt64

/-- Creates the empty file `p` (mode 0644 less the umask) in one step. It fails (`alreadyExists`)
when something is at the name, also a dangling symbolic link. Thus, no file is truncated and no link
is followed. -/
def createExclusive (p : System.FilePath) : IO Unit := do
  discard <| sysClose (← sysOpenExcl p.toString 0o644)

/-- Flush the entries of the folder of `p` to the disk (a create or a rename into it,
`flushStep`'s `"dir"`). -/
def flushDirOf (p : System.FilePath) : IO Unit := do
  let dir := (p.parent.filter (!·.toString.isEmpty)).getD "."
  withFd (Fd.openRead dir) (flushStep · "dir")

/-- Writes `b` to `p` for this user only. After the rename, `p` holds all of `b`. Before the rename,
`p` holds its old contents. This is also true after a power failure. The steps are these:

1. The function writes `b` to the temporary file `tmp` next to `p`. This is a new `durableTemp p`,
   unless the caller gives one. The file is created exclusively with mode 0600. Thus, it is never a
   file that exists, never a symbolic link, and no two writes of one file share it.
2. It flushes the file to the disk itself (`flushToDisk`).
3. It renames the file over `p`.
4. It flushes the entry of the folder.

With `exclusive`, the rename takes the name only when nothing is at `p` (`renameExclusive`). Thus,
the function never replaces a file that something made there after the caller examined the path, and
the write fails. If a failure occurs before the rename, the function removes the temporary file, `p`
keeps its old contents, and the function throws the error.

The result tells if the entry of the folder was flushed after the rename. If `false`, `p` holds `b`,
but a power failure before the system writes the folder can bring back the old contents. The
function throws nothing then, because `p` was replaced. -/
def writeDurable (p : System.FilePath) (b : ByteArray) (tmp : Option System.FilePath := none)
    (exclusive : Bool := false) : IO Bool := do
  let tmp ← match tmp with | some t => pure t | none => durableTemp p
  -- the temporary file is this write's own from here on (a name taken fails here, untouched)
  let f : Fd := ⟨← sysOpenExcl tmp.toString 0o600⟩
  try
    try
      f.writeAll b
      flushStep f "data"
    finally f.close
    if let some k ← TestHooks.durableStandIn.get then k "rename"
    if exclusive then renameExclusive tmp p else rename tmp p
  catch e =>
    try discard <| sysUnlink tmp.toString catch _ => pure ()
    throw e
  try flushDirOf p; return true catch _ => return false

/-! ## Environment and temp dirs -/

/-- The process environment as `(key, value)` pairs. -/
def environ : IO (Array (String × String)) := do
  return (← sysEnviron).map fun kv =>
    match kv.splitOn "=" with
    | k :: rest => (k, "=".intercalate rest)
    | [] => (kv, "")

/-- The value of the environment variable `k`, `none` when it is unset. -/
def getEnv (k : String) : IO (Option String) := do
  return (← environ).find? (·.1 == k) |>.map (·.2)

/-- `$HOME` when it names a folder, that is, when it is set and absolute. An empty or relative
`HOME` is not a home directory, because each path for the user built on it then goes under the
working directory. -/
def homeDir? : IO (Option String) := do
  return (← getEnv "HOME").filter (·.startsWith "/")

private builtin_initialize tempCounter : IO.Ref Nat ← IO.mkRef 0

/-- The folder of temporary files: `$TMPDIR`, or `/tmp` when that is unset or empty. -/
def tempBase : IO System.FilePath :=
  return ((← getEnv "TMPDIR").filter (!·.isEmpty)).getD "/tmp"

/-- A new directory `<stem>-<time>-<count>` in `tempBase`, made with `mode` (0o700: for this user
only). The function throws when it cannot make the directory there (for example, `TMPDIR` names a
folder that does not exist or cannot be written). The error names the folder and the variable. -/
partial def createTempDir (mode : UInt32 := 0o755) (stem : String := "ideil") :
    IO System.FilePath := do
  let base ← tempBase
  let n ← tempCounter.modifyGet fun n => (n, n + 1)
  let d := base / s!"{stem}-{← monoNanos}-{n}"
  try mkdir d mode; return d
  catch e =>
    if ← fileExists d then createTempDir mode stem else
    throw <| IO.userError s!"cannot make a temporary folder in {base} (TMPDIR, else /tmp): {e}"

/-! ## Processes -/

/-- What a child's standard stream is connected to. -/
inductive Stdio where
  /-- `/dev/null`: opened to read for standard input, to write for standard output and error. -/
  | null
  /-- The parent's own stream. -/
  | inherit
  /-- A pipe whose parent end is in the `Child`. -/
  | piped
  deriving BEq, Inhabited, Repr

/-- The quality-of-service class a child starts with (`SpawnArgs.qos`). -/
inductive SpawnQos where
  /-- The choice of the system: the main thread of the child starts at the class of the thread that
  starts it. -/
  | inherit
  /-- A clamp at utility for the child and its descendants: builds that run beside the user's
  work. -/
  | utility
  /-- A clamp at background: efficiency cores only and throttled I/O. -/
  | background
  deriving BEq, Inhabited, Repr

/-- The number `c/ideil_spawn.c` reads for `q`. -/
def SpawnQos.code : SpawnQos → UInt32
  | .inherit => 0
  | .utility => 1
  | .background => 2

/-- How to start a child process. -/
structure SpawnArgs where
  /-- The program. If it has no `/`, the function finds it on `PATH`. -/
  cmd : String
  /-- The arguments after the program name. -/
  args : Array String := #[]
  /-- The working directory. `none` means inherit. -/
  cwd : Option System.FilePath := none
  /-- Overrides: `(k, some v)` sets, `(k, none)` unsets. -/
  env : Array (String × Option String) := #[]
  /-- What the child's standard input is connected to. -/
  stdin : Stdio := .null
  /-- What the child's standard output is connected to. -/
  stdout : Stdio := .piped
  /-- What the child's standard error is connected to. -/
  stderr : Stdio := .piped
  /-- The child's quality-of-service class. -/
  qos : SpawnQos := .inherit
  /-- Runs the child in its own process group, which the system ends when this process ends, also by
  `SIGKILL` (see the module docstring). This is for builds. If not, their `lean` processes continue
  to run, and write into the project, after the editor stopped. -/
  ownGroup : Bool := false
  deriving Inhabited

/-- A child process that runs (or that finished). -/
structure Child where
  /-- The process id. -/
  pid : UInt64
  /-- Parent ends of the pipes requested with `.piped`. -/
  stdin? : Option Fd
  /-- The parent's end of the child's standard output pipe, when it was `.piped`. -/
  stdout? : Option Fd
  /-- The parent's end of the child's standard error pipe, when it was `.piped`. -/
  stderr? : Option Fd
  /-- The exit status after the child is reaped (thus, `kill` never hits a recycled pid). -/
  status : IO.Ref (Option UInt32)
  /-- With `SpawnArgs.ownGroup`: the stopped placeholder that leads the process group of the child
  (its pid is the number of the group). IDEiL kills and reaps it when the child is reaped. -/
  guard? : Option UInt64 := none

private def mergedEnv (ov : Array (String × Option String)) : IO (Array String) := do
  if ov.isEmpty then return #[]
  let base := (← environ).filter fun (k, _) => !ov.any (·.1 == k)
  let extra := ov.filterMap fun | (k, some v) => some (k, v) | _ => none
  return (base ++ extra).map fun (k, v) => s!"{k}={v}"

private def pipe : IO (Fd × Fd) := do
  let p ← sysPipe
  return (⟨p >>> 32⟩, ⟨p &&& 0xFFFFFFFF⟩)

/-- SIGSTOP (17 on macOS, 19 on Linux). -/
private def sigStopNum : UInt32 := if System.Platform.isOSX then 17 else 19

/-- End `ownGroup`'s placeholder `g`: killed and reaped, so its pid is free again. -/
private def endGuard (g : UInt64) : IO Unit := do
  try discard <| sysKill g 9; discard <| sysWait g false catch _ => pure ()
  Ideil.Rt.Signal.untrack g

/-- The placeholder of an `ownGroup` child (see the module docstring). It is `/bin/sleep`, with its
streams on `null`, as the leader of a new process group, and then stopped. A stopped process does
not sleep its time out. It ends when the child is reaped, or with this process. -/
private def startGuard (null : UInt32) : IO UInt64 := do
  let g ← sysSpawn #["/bin/sleep", "86400"] #[] "" null null null 0 1
  Ideil.Rt.Signal.track g
  try discard <| sysKill g sigStopNum catch e => endGuard g; throw e
  return g

/-- Starts a child. The child gets its class `a.qos` and only the streams that `a` names. Under the
crash reporter of a terminal, its crash exception ports are reset (see the module docstring). For
each `.piped` stream, the end of the parent is in the `Child`. A streaming consumer such as the
build panel follows the output when it reads that end step by step (`Fd.readSome`, `LineReader`). A
step can fail (a pipe that cannot be made, or the spawn itself). Then, before it throws the error,
the function closes each descriptor that it opened and ends the placeholder of `a.ownGroup`.

This primitive has no gate: it does not ask for workspace trust. A child that runs the code of a
folder starts through `Ideil.Rt.Permit.spawn`, which takes the proof that trust permitted it. Only
IDEiL's own tools and the user's own programs use this name directly. The lists of the reach gate
name each use (`LeanTests/Reach/Allow.lean`). -/
def spawnUngated (a : SpawnArgs) : IO Child := do
  let opened ← IO.mkRef (#[] : Array Fd)  -- every descriptor opened here: closed on any failure
  let guard ← IO.mkRef (none : Option UInt64)
  try
    -- `/dev/null` opened to read for standard input and to write for the output streams, so a
    -- child that writes to a `.null` stream goes on (opened read-only, each such write would fail)
    let devnull ← Fd.openRead "/dev/null"
    opened.modify (·.push devnull)
    let devnullW ← Fd.openWrite "/dev/null" (append := true)
    opened.modify (·.push devnullW)
    let mut childFds : Array UInt32 := #[]
    let mut parent : Array (Option Fd) := #[]
    for (i, s) in [(0, a.stdin), (1, a.stdout), (2, a.stderr)] do
      match s with
      | .null =>
        childFds := childFds.push (if i == 0 then devnull else devnullW).fd.toUInt32
        parent := parent.push none
      | .inherit => childFds := childFds.push (UInt32.ofNat i); parent := parent.push none
      | .piped =>
        let (r, w) ← pipe
        opened.modify (·.push r |>.push w)
        let (mine, theirs) := if i == 0 then (w, r) else (r, w)
        childFds := childFds.push theirs.fd.toUInt32
        parent := parent.push (some mine)
    let env ← mergedEnv a.env
    let cwd := (a.cwd.map (·.toString)).getD ""
    let pg ← if a.ownGroup then do
        let g ← startGuard devnull.fd.toUInt32
        guard.set (some g)
        pure g
      else pure 0
    -- the test build's `keepCrashPorts`: an inherited crash handler stays (bit 8 of the class)
    let keep : UInt32 := if ← TestHooks.flag .keepCrashPorts then 0x100 else 0
    -- the test build's record of every start (`spawnLog`): the program as started and where
    if let some log := (← TestHooks.get .spawnLog).filter (!·.isEmpty) then
      try
        let f ← Fd.openWrite log (append := true)
        try f.writeAll s!"{a.cmd}\t{cwd}\n".toUTF8 finally f.close
      catch _ => pure ()
    let pid ← sysSpawn (#[a.cmd] ++ a.args) env cwd childFds[0]! childFds[1]! childFds[2]!
      (a.qos.code ||| keep) pg
    -- the child has its copies: only the parent's ends stay open here
    for f in ← opened.get do
      unless parent.contains (some f) do f.close
    Ideil.Rt.Signal.track pid  -- ended with this process (`Ideil.Rt.Signal`)
    return { pid, stdin? := parent[0]!, stdout? := parent[1]!, stderr? := parent[2]!,
             status := ← IO.mkRef none, guard? := ← guard.get }
  catch e =>
    for f in ← opened.get do
      try f.close catch _ => pure ()
    if let some g ← guard.get then endGuard g
    throw e

namespace Child

/-- The exit code (or 128 + signal) if the child exited. The function never blocks. When the child
is reaped, its `guard?` also ends. -/
def tryWait (c : Child) : IO (Option UInt32) := do
  if let some s ← c.status.get then return some s
  let r ← sysWait c.pid true
  if r == 0 then return none
  let s := (r - 1).toUInt32
  c.status.set (some s)
  Ideil.Rt.Signal.untrack c.pid
  if let some g := c.guard? then endGuard g
  return some s

/-- Waits for the child to exit, and returns its exit code (128 + signal when killed). When the
child is reaped, its `guard?` also ends. -/
def wait (c : Child) : IO UInt32 := do
  if let some s ← c.status.get then return s
  let s := ((← sysWait c.pid false) - 1).toUInt32
  c.status.set (some s)
  Ideil.Rt.Signal.untrack c.pid
  if let some g := c.guard? then endGuard g
  return s

/-- Send `sig` (default SIGKILL) unless the child was already reaped. -/
def kill (c : Child) (sig : UInt32 := 9) : IO Unit := do
  if (← c.status.get).isNone then discard <| sysKill c.pid sig

end Child

/-- The longest line `LineReader.next` returns whole by default: 16 MiB. -/
def maxLineBytes : Nat := 16 * 1024 * 1024

/-- What ends a line that `LineReader.next` cut at `maxLine` bytes (the rest of that line is
dropped): ` [line truncated at 16 MiB]`. The size is in bytes when `maxLine` is not a whole number
of MiB. -/
def truncationMarker (maxLine : Nat) : String :=
  let mib := 1024 * 1024
  let size := if maxLine % mib == 0 then s!"{maxLine / mib} MiB" else s!"{maxLine} bytes"
  s!" [line truncated at {size}]"

/-- Splits a stream of bytes into lines (without the `\n`), and decodes each line with loss. A line
longer than `maxLine` bytes is cut to its first `maxLine` bytes, followed by `truncationMarker`. The
rest of the line is dropped. Thus, a reader holds at most `maxLine` bytes plus one read. -/
structure LineReader where
  /-- The stream the lines are read from. -/
  fd : Fd
  /-- The longest line returned whole. -/
  maxLine : Nat
  /-- Unconsumed bytes are `buf[pos:]`. -/
  buf : IO.Ref ByteArray
  /-- The offset in `buf` of the first unconsumed byte. -/
  pos : IO.Ref Nat
  /-- `buf[pos:scan]` were searched already and hold no newline. -/
  scan : IO.Ref Nat
  /-- True if the reader drops the rest of a line that it cut. -/
  dropping : IO.Ref Bool
  /-- True if the stream ended. -/
  eof : IO.Ref Bool

/-- A reader over `fd` that returns lines of at most `maxLine` bytes whole. -/
def LineReader.new (fd : Fd) (maxLine : Nat := maxLineBytes) : IO LineReader :=
  return { fd, maxLine, buf := ← IO.mkRef .empty, pos := ← IO.mkRef 0, scan := ← IO.mkRef 0,
           dropping := ← IO.mkRef false, eof := ← IO.mkRef false }

/-- Where the next line of `b[pos:]` ends, as `LineReader.next` decides it. -/
inductive LineCut where
  /-- A whole line `b[pos:stop]`: `b[stop]` is its newline. -/
  | line (stop : Nat)
  /-- No newline in the first `maxLine + 1` bytes: the line is cut after `maxLine`. -/
  | long
  /-- More bytes are necessary. `b[pos:scan]` hold no newline. -/
  | more (scan : Nat)
  deriving Repr, BEq

/-- Where the next line of `b[pos:]` ends, when it is known that `b[pos:scan]` hold no newline. The
search covers only `b[max pos scan : min b.size (pos + maxLine + 1)]`. Thus, over the reads of a
line, the function examines each byte one time. -/
def LineCut.find (b : ByteArray) (pos scan maxLine : Nat) : LineCut := Id.run do
  let stop := min b.size (pos + maxLine + 1)
  for i in [max pos scan:stop] do
    if b[i]! == 10 then return .line i
  return if b.size > pos + maxLine then .long else .more stop

private def findNewline (b : ByteArray) (start : Nat) : Option Nat := Id.run do
  for i in [start:b.size] do
    if b[i]! == 10 then return some i
  return none

/-- Reads more of the stream into the reader. The reader keeps the bytes `b[pos:]` and appends the
next read in place. It moves the kept bytes to the front when at least half of `b` is consumed, so
the copies stay linear in the stream. At the end of the stream, `eof` is set. -/
private def LineReader.refill (r : LineReader) (b : ByteArray) (p scan : Nat) : IO Unit := do
  let more ← r.fd.readSome
  if more.isEmpty then
    r.eof.set true
    r.buf.set b; r.pos.set p; r.scan.set scan
  else if 2 * p ≥ b.size then
    r.buf.set (b.extract p b.size ++ more); r.pos.set 0; r.scan.set (scan - p)
  else
    r.buf.set (b ++ more); r.pos.set p; r.scan.set scan

/-- Next line, or `none` at end of stream (a final unterminated line is returned first). Blocks
until a full line, `maxLine` bytes of one, or EOF. -/
partial def LineReader.next (r : LineReader) : IO (Option String) := do
  -- the buffer taken out of its ref, so appending to it does not copy
  let b ← r.buf.swap .empty
  let p ← r.pos.get
  if ← r.dropping.get then
    -- the rest of a cut line: dropped up to and including its newline
    if let some i := findNewline b p then
      r.dropping.set false
      r.buf.set b; r.pos.set (i + 1); r.scan.set (i + 1)
    else if ← r.eof.get then
      r.pos.set 0; r.scan.set 0
      return none
    else
      r.refill .empty 0 0
    return ← r.next
  match LineCut.find b p (← r.scan.get) r.maxLine with
  | .line i =>
    r.buf.set b; r.pos.set (i + 1); r.scan.set (i + 1)
    return some (decodeLossy (b.extract p i))
  | .long =>
    let head := decodeLossy (b.extract p (p + r.maxLine))
    r.dropping.set true
    r.buf.set b; r.pos.set (p + r.maxLine); r.scan.set (p + r.maxLine)
    return some (head ++ truncationMarker r.maxLine)
  | .more scan =>
    if ← r.eof.get then
      r.buf.set b; r.pos.set b.size; r.scan.set b.size
      return if p ≥ b.size then none else some (decodeLossy (b.extract p b.size))
    r.refill b p scan
    r.next

/-- What a finished child printed and how it ended. -/
structure Output where
  /-- The exit code (128 + signal when killed). -/
  exitCode : UInt32
  /-- Everything written to standard output, decoded with `decodeLossy`. -/
  stdout : String
  /-- Everything written to standard error, decoded with `decodeLossy`. -/
  stderr : String
  deriving Inhabited, Repr

/-- Read a pipe to EOF on a dedicated thread, then close it. -/
def drainTask (f? : Option Fd) : IO (Task (Except IO.Error String)) :=
  IO.asTask (prio := .dedicated) do
    let some f := f? | return ""
    try return decodeLossy (← f.readToEnd) finally f.close

/-- Runs to completion, and captures stdout and stderr. The result is `none` on timeout. (The child
is killed with SIGKILL and reaped. The reader threads close its pipes when all grandchildren that
hold them exit.) With a time limit, the child is also killed when `over` is true, with the result
`none`. There is no gate, as for `spawnUngated`. A run of the code of a folder goes through
`Ideil.Rt.Permit.run`. -/
def runUngated (a : SpawnArgs) (timeoutMs? : Option Nat := none) (pollMs : Nat := 10)
    (over : IO Bool := return false) : IO (Option Output) := do
  let c ← spawnUngated { a with stdout := .piped, stderr := .piped }
  if let some f := c.stdin? then f.close
  let outT ← drainTask c.stdout?
  let errT ← drainTask c.stderr?
  let code ← match timeoutMs? with
    | none => some <$> c.wait
    | some t => do
      let deadline := (← monoMs) + t
      let mut r := none
      repeat
        if let some s ← c.tryWait then
          r := some s
          break
        if (← monoMs) ≥ deadline || (← over) then break
        IO.sleep pollMs.toUInt32
      pure r
  let some code := code
    | try
        c.kill
        discard c.wait
      catch _ => pure ()
      return none
  let out := match ← IO.wait outT with | .ok s => s | .error _ => ""
  let err := match ← IO.wait errT with | .ok s => s | .error _ => ""
  return some { exitCode := code, stdout := out, stderr := err }

/-- `pgrep` by full path on macOS, never one that `PATH` or the working directory (an opened folder)
can name. On other systems, `pgrep` by name. -/
def pgrepCmd : String := if System.Platform.isOSX then "/usr/bin/pgrep" else "pgrep"

/-- The descendants of process `pid` (`pgrep -P`, children before their own children, at most
`depth` levels), or `none` when one `pgrep` did not answer: it could not start, it did not end
within `limitMs`, or it failed (an exit status other than 0, children found, and 1, none found). A
caller that reads "no descendants" as a fact (a check that nothing was started or that nothing is
left) compares with `some #[]`, so a probe that did not answer is never read as an empty list. -/
partial def descendants? (pid : Nat) (depth : Nat := 6) (limitMs : Nat := 2000) :
    IO (Option (Array Nat)) := do
  if depth == 0 then return some #[]
  let o? ← try runUngated { cmd := pgrepCmd, args := #["-P", toString pid] } (some limitMs)
    catch _ => pure none
  let some o := o? | return none
  unless o.exitCode == 0 || o.exitCode == 1 do return none
  let kids := ((o.stdout.splitOn "\n").filterMap (·.trimAscii.toString.toNat?)).toArray
  let mut out := kids
  for k in kids do
    let some ks ← descendants? k (depth - 1) limitMs | return none
    out := out ++ ks
  return some out

/-- The descendants of process `pid` (`pgrep -P`, children before their own children, at most
`depth` levels). The result is empty when `pgrep` is not there or fails, and it holds only what
was found before a `pgrep` that did not answer within 2 s. For a cleanup that ends what it finds;
a check that reads an empty result as a fact uses `descendants?`. -/
partial def descendants (pid : Nat) (depth : Nat := 6) : IO (Array Nat) := do
  if depth == 0 then return #[]
  let o? ← try runUngated { cmd := pgrepCmd, args := #["-P", toString pid] } (some 2000)
    catch _ => pure none
  let some o := o? | return #[]
  let kids := ((o.stdout.splitOn "\n").filterMap (·.trimAscii.toString.toNat?)).toArray
  let mut out := kids
  for k in kids do out := out ++ (← descendants k (depth - 1))
  return out

/-- The largest process id the process probe takes (`probeProcess`): `kill` reads its argument as
a signed 32-bit `pid_t`, where zero and a negative value name a process group, not a process. -/
def maxPid : Nat := 2 ^ 31 - 1

/-- What the process probe (`probeProcess`) learned about a process id. -/
inductive ProcessAnswer where
  /-- A process has the id, and this process may signal it (the same user). -/
  | running
  /-- A process of another user has the id (the system refused the probe for permission). -/
  | otherUser
  /-- No process has the id. -/
  | gone
  deriving BEq, Repr, Inhabited

/-- Probes process `pid` with `kill(pid, 0)`, which sends no signal (`sysKill`): `.running` when
the call succeeds, `.otherUser` when the system refuses it for permission (`EPERM`), `.gone` only
when no process has the id (`ESRCH`). Any other failure throws, and so does an id of 0 or above
`maxPid`, so a probe that failed is never read as "gone". A process that ended and that its parent
has not reaped yet (a zombie) is `.running`. -/
def probeProcess (pid : Nat) : IO ProcessAnswer := do
  if pid == 0 || pid > maxPid then
    throw <| IO.userError s!"probeProcess: {pid} is not a process id"
  try
    discard <| sysKill pid.toUInt64 0
    return .running
  catch e =>
    match e with
    | .noSuchThing _ 3 _ => return .gone
    | .permissionDenied _ 1 _ => return .otherUser
    | _ => throw <| IO.userError s!"probeProcess {pid}: {e}"

/-- Whether process `pid` exists (`probeProcess` is not `.gone`): a process of another user with
the id exists too. It throws where `probeProcess` throws. -/
def processExists (pid : Nat) : IO Bool := return (← probeProcess pid) != .gone

/-- Sends `sig` (by default 9, SIGKILL) to each of `pids`. The caller collects them with
`descendants` before a shutdown. Thus, it finds the grandchildren that a worker leaves (`lake`,
`git`) when they still belong to this process. Give 15 (SIGTERM) for a gentler first pass. -/
def killAll (pids : Array Nat) (sig : UInt32 := 9) : IO Unit := do
  for p in pids do
    try discard <| sysKill p.toUInt64 sig catch _ => pure ()

/-- Stops process `pid` (SIGSTOP, 17 on macOS), then each of its descendants in the same way, at
most `depth` levels. A process is stopped before its children are listed (`pgrep -P`). The result is
each stopped process, `pid` first. A stopped process cannot start a different process, so the list
is the whole tree. -/
partial def stopTree (pid : Nat) (depth : Nat := 6) : IO (Array Nat) := do
  try discard <| sysKill pid.toUInt64 17 catch _ => pure ()
  if depth == 0 then return #[pid]
  -- the process is stopped, so its children stay as they are: `pgrep` may take its time (a
  -- loaded machine took more than 2 s), and one that did not answer is asked once more
  let ask : IO (Option Output) :=
    try runUngated { cmd := pgrepCmd, args := #["-P", toString pid] } (some 30000)
    catch _ => pure none
  let o? ← match ← ask with
    | some o => pure (some o)
    | none => ask
  let kids : Array Nat := match o? with
    | some o => ((o.stdout.splitOn "\n").filterMap (·.trimAscii.toString.toNat?)).toArray
    | none => #[]
  let mut out := #[pid]
  for k in kids do out := out ++ (← stopTree k (depth - 1))
  return out

/-- Asks process `pid` and each process under it to end, as the cancel of a build does:

1. The function stops the tree (`stopTree`). Thus, no process in it can start a different process
   during the next steps.
2. Each member gets SIGTERM, then SIGCONT. (A stopped process handles its SIGTERM after it
   continues.)
3. After `graceMs`, each member that is still there gets SIGKILL.

The function waits for the grace period. Call it in a task. -/
def termTree (pid : Nat) (graceMs : Nat := 300) (depth : Nat := 6) : IO Unit := do
  let tree ← stopTree pid depth
  killAll tree 15
  -- SIGCONT: 19 on macOS, 18 on Linux
  killAll tree (if System.Platform.isOSX then 19 else 18)
  IO.sleep graceMs.toUInt32
  killAll tree 9

/-- Ends process `pid` and each process under it, also a process that it starts during this
function. The function stops the tree (`stopTree`), then sends SIGKILL to each member, which a
stopped process takes. A different method lists the children first and sends a signal to them after
(`descendants`, `killAll`). That method does not find a child started between the two steps. That
child then continues to run and keeps the pipes of the parent open. -/
def killTree (pid : Nat) (depth : Nat := 6) : IO Unit := do
  killAll (← stopTree pid depth)

end Ideil.Rt.IO
