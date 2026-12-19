/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Core.AppIdentity
import Ideil.Rt.IO
import Std.Sync.Mutex

/-!
# Settings-file plumbing

The settings files are in the default settings directory `~/.config/ideil-cad/` (the folder name
is `Ideil.AppIdentity.folder`): `config`,
`commands`, `scratch`, `theme.conf`, `sessions/`, `recent` and `projects`. Each takes an
`IDEIL_*` override and can be switched `off`, and IDEiL reads and writes them all in the same way.
Each module that owns a file keeps its own API (`Config.load`, `Session.save`, …) and its `disabled`
ref (set by the test mains). The shared parts are here.

**One settings directory.** Each per-user file comes from one directory (`dir`, `dirFor`). The
first rule that applies gives the directory:

1. `IDEIL_HOME=<dir>` gives that directory. `IDEIL_HOME=off` gives none: there is no per-user file
   at all, unless the variable of the file names a path.
2. Else `IDEIL_CONFIG=<file>` (a path) gives the directory of that file. Thus an isolated config
   takes each other file with it (`IDEIL_CONFIG=/tmp/x/config` → `/tmp/x/theme.conf`,
   `/tmp/x/sessions/`, …).
3. Else the directory is `~/.config/ideil-cad` (`$HOME`). With no `HOME`, or an empty or relative
   one, there is none, so nothing is written under the working directory. `noDirWhy` gives the
   reason.

The variable of each file still overrides its path (a path) or switches it off (`off`):

**The per-file rules** (tests fix them, and they must stay different). Each item gives the file, its
variable, and what the value `off` and an empty value give. "The directory's" is the file in the
settings directory:

* `config`: `IDEIL_CONFIG`. `off` gives none. An empty value gives the directory's.
* `commands`: no variable of its own (the file is beside `config`). `off` and an empty value act
  as they do for `config`.
* `scratch`: `IDEIL_SCRATCH_HISTORY`. `off` gives none. An empty value gives the directory's.
* `sessions/`: `IDEIL_SESSION`. `off` gives none. An empty value gives the directory's.
* `theme.conf`: `IDEIL_THEME`. `off` gives none. An empty value gives the directory's. The words
  `light` and `dark` also give the directory's.
* `recent`: `IDEIL_RECENT`. `off` gives none. An empty value switches the file **off**.
* `projects`: no variable of its own (the file is beside `recent`). `off` acts as it does for
  `recent`. An empty value switches the file **off**.
* the blueprint cache: `IDEIL_BLUEPRINT_CACHE`. `off` gives none. For an empty value, see below.

`IDEIL_CONFIG=off` switches off only the config file (and `commands`). The directory is then that
of `IDEIL_HOME`, or `~/.config/ideil-cad`. The pure `pathFor env home` functions of the owners are
the rules for the default directory (`$HOME/.config/ideil-cad`). `pathIn env dir` takes the
directory.

The blueprint cache directory (`BlueprintCache.dirFor`) is `<dir>/blueprint-cache` when the
settings directory was moved (rule 1 or 2). Else it is the cache directory of the platform.

The owners fix the file **names on disk**. These names must not change, because they name the
files of existing users:

* `Session.fileName`: the unpadded hex of the hash of the root string, with no extension;
* `BlueprintCache.fileIn`: 16 hex digits of a different hash, with `.json`.

**Reads** go through one bounded reader (`read`, `readText?`). These rules apply:

* A symbolic link is resolved first, so a settings file kept as a link to a file in a different
  place works.
* Only a regular file is read. It is opened without blocking, and never read past the size cap of
  its kind (`smallCap`, `sessionCap`, `themeCap`, `dataCap`).
* The file must be UTF-8 text.

A refused file reads as no file, so IDEiL uses the defaults. Examples are a FIFO, a device such as
`/dev/zero`, a folder, a file over its cap, and bytes that are not UTF-8. A settings file gives the
reason one time for each run on the message line (`note`, `takeNotes`). The rule of the session
file for a corrupt file (moved to `.bad`) stays in `Project/Session.lean`.

**Writes** (`writeText`) follow these rules:

* Each settings file is written fully to a temporary file next to it, with a name that no other
  write uses (`tempFor`). The temporary file is flushed to the disk and renamed over the file.
  Thus a reader (or a crash, or a power cut) never sees half a file.
* On a failure, the temporary file is removed.
* Writes are serialized in the process (`writeLock`), so two saves of one file never interleave.
* The next write next to it removes a temporary file that a killed process left (`sweepTemps`).
* A file that is a symbolic link is written through it. The target of the link is replaced, and
  the link stays.

## References

* `LeanTests/SharedHelpers.lean`: the tests that fix the per-file rules.
-/

namespace Ideil.Project.ConfigDir

/-- `~/.config/ideil-cad` (`AppIdentity.folder`) for the home directory `home`. -/
def configHome (home : System.FilePath) : System.FilePath :=
  home / ".config" / Ideil.AppIdentity.folder

/-- The settings directory for `IDEIL_HOME`, `IDEIL_CONFIG` and `$HOME` (`none`: no per-user files).
See the module doc. -/
def dirFor (ideilHome config home : Option String) : Option System.FilePath :=
  match ideilHome with
  | some "off" => none
  | some v => if v.isEmpty then fromConfig else some v
  | none => fromConfig
where
  /-- Rule 2, else rule 3. -/
  fromConfig : Option System.FilePath :=
    match config with
    | some c =>
      if c.isEmpty || c == "off" then home.map configHome
      else some ((c : System.FilePath).parent.getD ".")
    | none => home.map configHome

/-- The settings directory of this process (`dirFor` of the environment). -/
def dir : IO (Option System.FilePath) := do
  return dirFor (← IO.getEnv "IDEIL_HOME") (← IO.getEnv "IDEIL_CONFIG") (← Ideil.Rt.IO.homeDir?)

/-- The reason why this process has no settings directory (`dir` is `none`), in the words of the
messages of the features that use one. The result is `none` when it has one. -/
def noDirWhy : IO (Option String) := do
  if (← dir).isSome then return none
  if (← IO.getEnv "IDEIL_HOME") == some "off" then return some "IDEIL_HOME=off"
  return some <| match ← IO.getEnv "HOME" with
    | none => "HOME is not set"
    | some "" => "HOME is empty"
    | some _ => "HOME is not an absolute path"

/-- The settings file `name` for an override value `env` in the settings directory `dir` (`none`:
off, or no directory). These rules apply:

* `off` is off;
* an empty value is `dir / name` (with `emptyIsOff`, off instead);
* a value in `defaultWords` is `dir / name`;
* each other value is the path itself. -/
def resolveIn (env : Option String) (dir : Option System.FilePath) (name : String)
    (emptyIsOff : Bool := false) (defaultWords : List String := []) : Option System.FilePath :=
  let dflt := dir.map (· / name)
  match env with
  | some "off" => none
  | some v => if v.isEmpty then (if emptyIsOff then none else dflt)
              else if defaultWords.contains v then dflt else some v
  | none => dflt

/-- `resolveIn` in the default directory `~/.config/ideil-cad` of `$HOME` (`home`). -/
def resolve (env home : Option String) (name : String) (emptyIsOff : Bool := false)
    (defaultWords : List String := []) : Option System.FilePath :=
  resolveIn env (home.map configHome) name emptyIsOff defaultWords

/-- The real path of `p` (`realpath(3)`). Each symbolic link along it is resolved, and `/tmp/…` and
`/private/tmp/…` have one spelling. The result is `none` when that fails (nothing at `p`, a
dangling link, a link cycle). -/
def realPath? (p : String) : IO (Option String) := do
  try return some (← IO.FS.realPath p).toString catch _ => return none

/-- `p`'s real path (`realPath?`), or `p` as given when that fails (a path that does not
exist). -/
def canonical (p : String) : IO String := do
  return (← realPath? p).getD p

/-- The canonical spelling of a path that possibly does not exist yet. It is absolute (a relative
`p` is taken from the current directory). Each symbolic link is resolved (`realpath(3)`), so
`/tmp/x` and `/private/tmp/x` are one path. A path that does not exist (a new file not saved) gets
the real path of its nearest existing ancestor, followed by the rest. Thus the spelling
of a folder is a prefix of that of its new files, independent of which spelling named them. This
is the one spelling for the trust records (`Ideil.Project.Trust.canonical`). -/
def canonicalPath (p : System.FilePath) : IO String := do
  -- (the current directory is asked for only by a relative path, and a path that leads somewhere
  -- is resolved in one call: this runs for every open tab several times a second)
  let abs ← if p.isAbsolute then pure p else pure ((← IO.currentDir) / p)
  if let some r ← realPath? abs.toString then return r
  let mut d := abs
  let mut rest : List String := []
  for _ in [0:64] do
    if ← d.pathExists then break
    match d.parent, d.fileName with
    | some up, some name => if up == d then break else rest := name :: rest; d := up
    | _, _ => break
  let base ← canonical d.toString
  return rest.foldl (fun (acc n : String) => (System.FilePath.mk acc / n).toString) base

/-! ### Reading -/

/-- The size cap of the small settings files (bytes): `config`, `commands`, `scratch`, `recent`,
`projects` and the trust records, each a few kilobytes at most. -/
def smallCap : Nat := 1024 * 1024

/-- The size cap of a session file (bytes): a few hundred bytes per open tab. -/
def sessionCap : Nat := 4 * 1024 * 1024

/-- The size cap of the theme file (bytes). Its slot lines and up to 4096 `#@` recipe lines of at
most 512 characters (`ThemeFile.maxRecipeLines`, `ThemeFile.maxRecipeLine`) take at most about
2 MiB. -/
def themeCap : Nat := 4 * 1024 * 1024

/-- The default size cap of `readText?` (bytes). It applies to the data files that IDEiL writes and
reads back (the auto-blueprint index and module data, the files of a generated site). It also
applies to the project files read through it (`lake-manifest.json`, a lakefile). -/
def dataCap : Nat := 64 * 1024 * 1024

/-- What `read` found at a path. -/
inductive Found where
  /-- Nothing is there (or a symbolic link that leads nowhere). -/
  | absent
  /-- There is something that is not read (`why`, a phrase such as "it is not a regular file"). It
  is not a regular file, or it is larger than the cap. -/
  | refused (why : String)
  /-- A regular file in the cap whose bytes are not UTF-8 text (`why` says where). -/
  | notText (why : String)
  /-- The file's text. -/
  | ok (text : String)
  deriving Inhabited

/-- `n` bytes as a short size: `4 MiB`, `512 KiB`, `100 bytes`. -/
def sizeText (n : Nat) : String :=
  if n ≥ 1048576 && n % 1048576 == 0 then s!"{n / 1048576} MiB"
  else if n ≥ 1024 && n % 1024 == 0 then s!"{n / 1024} KiB"
  else s!"{n} bytes"

/-- Reads the file `f` so that nothing at that path can stall or exhaust the reader. These are the
steps:

1. A symbolic link is resolved first (`realPath?`). A link that goes nowhere is `absent`.
2. Only a regular file is read (`Rt.IO.readControl`). The check does not follow a link, and it
   occurs again on the open descriptor. The file is opened without blocking, and at most `cap`
   bytes are read.
3. Its bytes must be UTF-8. -/
def read (f : System.FilePath) (cap : Nat) : IO Found := do
  let some real ← realPath? f.toString | return .absent
  let some st ← (try some <$> Ideil.Rt.IO.lstat real catch _ => pure none) | return .absent
  match st.kind with
  | .dir => return .refused "it is a folder"
  | .other => return .refused "it is not a regular file (a FIFO, a device or a socket)"
  | .link => return .refused "it is a symbolic link that changed while it was read"
  | .file =>
    if st.size > cap then return .refused s!"it is larger than {sizeText cap}"
    match ← Ideil.Rt.IO.readControl real cap with
    | .absent => return .absent
    | .refused _ => return .refused s!"it is larger than {sizeText cap} or not a regular file"
    | .ok b =>
      match String.fromUTF8? b with
      | some t => return .ok t
      | none =>
        let at_ := Ideil.Rt.IO.firstInvalidUtf8 b
        return .notText s!"it is not UTF-8 text (invalid byte at offset {at_})"

/-- The notes of the run (`note`): the paths noted so far, and the messages not yet shown. -/
initialize notes : IO.Ref (Array String × Array String) ← IO.mkRef (#[], #[])

/-- Keeps `msg` about the file `f` for the message line (`takeNotes`), one time for each path in
each run. -/
def note (f : System.FilePath) (msg : String) : IO Unit :=
  notes.modify fun (seen, msgs) =>
    if seen.contains f.toString then (seen, msgs) else (seen.push f.toString, msgs.push msg)

/-- The notes not shown yet. This call clears them. The shells put them on the message line (at
start, and on the tick after a later read was refused). -/
def takeNotes : IO (Array String) :=
  notes.modifyGet fun (seen, msgs) => (msgs, (seen, #[]))

/-- The message about a settings file `f` that was not read (`why`), ending with what is used
instead (`fallback`): `theme.conf not read: it is larger than 4 MiB; the default theme is used`. -/
def notReadMessage (f : System.FilePath) (why fallback : String) : String :=
  s!"{f.fileName.getD f.toString} not read: {why}; {fallback}"

/-- The text of `f` through the bounded reader (`read`, at most `cap` bytes). The result is `none`
when there is nothing there or the reader refuses it. With a `fallback` (what IDEiL uses instead,
for a settings file), a refusal is noted for the message line one time (`note`,
`notReadMessage`). -/
def readText? (f : System.FilePath) (cap : Nat := dataCap) (fallback : String := "") :
    IO (Option String) := do
  match ← read f cap with
  | .ok t => return some t
  | .absent => return none
  | .refused why | .notText why =>
    unless fallback.isEmpty do note f (notReadMessage f why fallback)
    return none

/-! ### Writing -/

/-- Serializes the settings writes of this process (`writeText`). Thus two saves of one file (two
jobs, or a job and a synchronous save) never interleave their temporary files and renames. -/
builtin_initialize writeLock : Std.Mutex Unit ← Std.Mutex.new ()

/-- This process's id (`getpid(2)`), for the temporary names of its writes (`tempFor`). -/
def selfPid : IO Nat := return (← IO.Process.getPID).toNat

/-- A counter that makes every temporary name of this process new (`tempFor`). -/
initialize tempSeq : IO.Ref Nat ← IO.mkRef 0

/-- The temporary file that a write of `f` uses. It is next to `f`, and its name has the process id
and a counter: `<file>.<pid>-<n>.tmp`. Thus no other write (of this process or a different one)
uses the same name. -/
def tempFor (f : System.FilePath) : IO System.FilePath := do
  let n ← tempSeq.modifyGet fun n => (n, n + 1)
  return f.toString ++ s!".{← selfPid}-{n}.tmp"

/-- The process id in a temporary name of `f`'s (`tempFor`), if `name` is one. -/
def tempPid? (f : System.FilePath) (name : String) : Option Nat := do
  let base ← f.fileName
  guard (name.startsWith (base ++ ".") && name.endsWith ".tmp")
  let mid := ((name.drop (base.length + 1)).dropEnd 4).toString
  match mid.splitOn "-" with
  | [pid, n] =>
    guard (!pid.isEmpty && !n.isEmpty && pid.all Char.isDigit && n.all Char.isDigit)
    pid.toNat?
  | _ => none

/-- Removes the temporary files of the writes of `f` (`tempFor`) that processes left before they
stopped (a process killed during a save). A file is removed only when the process probe says that
no process has its id (`Rt.IO.probeProcess` is `.gone`): the file of a process that runs, also one
of another user (a folder that two users write), and a file whose probe failed are kept. It
ignores errors. -/
def sweepTemps (f : System.FilePath) : IO Unit := do
  let some d := f.parent | return
  let d : System.FilePath := if d.toString.isEmpty then "." else d
  let names ← try Ideil.Rt.IO.listDir d catch _ => return
  for n in names do
    let some pid := tempPid? f n | continue
    if pid == (← selfPid) then continue
    let gone ← try pure ((← Ideil.Rt.IO.probeProcess pid) == .gone) catch _ => pure false
    if gone then
      try Ideil.Rt.IO.remove (d / n) catch _ => pure ()

/-- Writes `text` to `f` safely. These are the steps:

1. The parent directory is created.
2. The text is written to a new temporary file next to `f` (`tempFor`, mode 0600, never through
   a link).
3. The file is flushed to the disk and renamed over `f` (`Rt.IO.writeDurable`).

On a failure, the temporary file is removed and `f` keeps its old contents. A file that is a
symbolic link is written through the link. Writes are serialized in the process (`writeLock`).
Old temporary files of killed processes are removed (`sweepTemps`). The result is `false` when
the write failed. -/
def writeText (f : System.FilePath) (text : String) : IO Bool := do
  writeLock.atomically do
    try
      let f : System.FilePath ←
        if ← Ideil.Rt.IO.fileExists f then pure (← canonical f.toString) else pure f
      if let some d := f.parent then Ideil.Rt.IO.mkdirAll d
      sweepTemps f
      discard <| Ideil.Rt.IO.writeDurable f text.toUTF8 (some (← tempFor f))
      return true
    catch _ => return false

end Ideil.Project.ConfigDir
