/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Core.Document
import Ideil.Project.ConfigDir
import Ideil.Project.Document
import Ideil.Project.Setup
import Ideil.Rt.Permit
import Ideil.Rt.SharedRuntime
import Ideil.Rt.TestHooks
import Ideil.UI.OwnFiles
import Ideil.UI.TrustPolicy

/-!
# Workspace trust: the store on disk

The trust records (`Ideil.UI.TrustStore`) have one canonical real path on each line, and a record
covers all that is below it. They are in `IDEIL_HOME/trust`, the `trust` file of the settings
directory. In the test build, the variable `IDEIL_TRUST` (the `trust` hook, `Ideil.Rt.TestHooks`)
overrides it. `off` switches trust off. An absolute path names a different file: the fixture
roots of the test suites, or an empty file for the tests of trust itself. See
`Ideil.UI.TrustMode.of`.

The product reads no such variable. No variable names a trust file by itself, and none switches
trust off. The records of the product are the `trust` file of the settings folder, wherever that
folder is. The variables that move the full settings folder (`IDEIL_HOME`, `IDEIL_CONFIG` and
`HOME`, in `Ideil.Project.ConfigDir`) move the trust file with it. Thus a process that sets the
environment of a start can give IDEiL a settings folder whose trust file trusts each folder. That
process runs as the same user, which is not a boundary that IDEiL defends (`SECURITY.md`, the threat
model).

Trust is on by default (`onByDefault`). An unset `IDEIL_TRUST` means the `trust` file of the
settings directory. Sometimes there is no settings directory (`IDEIL_HOME=off`, no `HOME`, or a
`HOME` that is not absolute) and `IDEIL_TRUST` is unset. Then **Trust** records in memory for this
run (`sessionGrants`). The editor says one time that it keeps the trust until it quits. The test
suites name their own file (`scripts/home-isolate.sh`).

**The subjects of a check** are the directories whose code runs, which are not always the folder
that is open:

* for the engine and `lake build` (`codeSubjects`), there are two places. The first is the root of
  the Lake workspace, because `lake setup-file` and `lake build` elaborate that lakefile. Else it is
  the loose file itself. The second is the project, or the folder, in which the file really lies,
  because the text there runs. The two are one place unless a symbolic link in the path leads out of
  the workspace.
* for the text of a tab (`forText`), there is one more: the place at which the text was read. It is
  one of the two above until a link in the path of the tab gets another target.
* for git, it is the top of the repository: the nearest directory at or above the folder with a
  `.git`. Git reads that configuration (`gitSubject`).

A record on a folder below the subject does not cover it. All subjects must be covered.

The checks read the store on each call (a few hundred bytes). Thus a record that a different
window writes counts immediately.

**The subjects of the prompt** (`subjectsOf`): the trust prompt and banner
(`Ideil/UI/RunTrust.lean`) name the directories above. For an opened folder, these are its Lake
root and the top of its repository (when it has them). For an active Lean file, this is its Lake
root (else the file). In each case, the place behind a link comes after the Lake root. **Trust**
records exactly those (`grant`).

**A remembered Stay restricted** (`rememberRestricted`, `remembered`). The **Stay restricted** of
the prompt writes the subjects that it named to a second file next to the trust file. This is
`restrictedFile?`: the path of the trust file with `.restricted` added. The file has the form and
the rules of the trust file:

* canonical real paths only;
* a path that is not `TrustStore.recordable` is never written;
* the file is read with the same bounded reader (`ConfigDir.read`, `ConfigDir.smallCap`, a regular
  file and never through a link).

Its records only stop the prompt from an automatic open. A record matches exactly its own path
(`TrustStore.remembers`), never a folder inside it. No trust decision reads the file (`levelOf`
reads the trust file alone). Thus a changed file can at most make IDEiL ask again or not ask, but
never run anything. **Trust** forgets the choice for what it records. With no settings folder, the
choice is kept in memory for this run (`sessionRestricted`), as trust is.

**The Lean files that the app wrote itself** (`ownHeld`). A Lean file that the user made here (New
Part, New File and its save) is trusted without a question, and only that one file. Its record is a
third file next to the trust file (`ownFile?`, `Ideil.UI.OwnFiles`), with the canonical real path
and the sha256 of what IDEiL wrote. The record counts only while all of these are true:

* the file at that real path has exactly the recorded text now. A file that was changed or replaced
  by another program is a file of somebody else, and IDEiL asks about it;
* the text of the tab comes from a recorded text of the file (`Ideil.Core.TextOrigin`, `ownText`);
* the file is in no Lake workspace, by its real path and by the path that opened it. Else the
  lakefile would run, and the question is about the workspace;
* no import of the file names a file next to it (`importsBeside`);
* no **Stay restricted** is remembered for the file.

A save by IDEiL keeps the record of a file, but only when the text that the tab last read or wrote
has a record too (`writingOwn`), also after a restore of a recovery copy. Thus a save never makes
the text of somebody else an own one.
**Stop Trusting** removes the record. The record is about what the disk has. It does not tell who
wrote a file whose text is the recorded one, and it says nothing about the programs and libraries
that the text uses.
-/

namespace Ideil.Project.Trust

open Ideil.UI

/-- Trust is on when `IDEIL_TRUST` is unset. Thus a folder that no record covers runs nothing until
the user trusts it (the prompt, `Ideil/UI/RunTrust.lean`). -/
def onByDefault : Bool := true

/-- A mode that a test main sets instead of `IDEIL_TRUST` (`none`: the environment decides). -/
initialize override : IO.Ref (Option TrustMode) ← IO.mkRef none

/-- The trust mode of this process: `override`, else the test build's `trust` hook
(`IDEIL_TRUST`), else the settings directory's file. -/
def mode : IO TrustMode := do
  if let some m ← override.get then return m
  return TrustMode.of (← Ideil.Rt.TestHooks.get .trust) (← ConfigDir.dir) onByDefault
    (← Ideil.Rt.TestHooks.trustOffAllowed)

/-- The records made in this run when trust has no store file only because there is no settings
directory (`sessionOnly`). They are gone when the process ends. -/
initialize sessionGrants : IO.Ref (Array String) ← IO.mkRef #[]

/-- True if trust is on with no store file, because there is no settings directory (`IDEIL_TRUST`
unset or empty). Then records are kept in memory for this run (`sessionGrants`). Any other value of
`IDEIL_TRUST` that names no file fails closed, with no records. -/
def sessionOnly (m : TrustMode) : IO Bool := do
  if m != .store none || (← override.get).isSome then return false
  return ((← Ideil.Rt.TestHooks.get .trust).getD "").isEmpty && (← ConfigDir.dir).isNone

/-- The remembered **Stay restricted** records made in this run when there is no settings directory
(`sessionOnly`). They are gone when the process ends. -/
initialize sessionRestricted : IO.Ref (Array String) ← IO.mkRef #[]

/-- What IDEiL uses instead of a trust store that cannot be read (the note of
`ConfigDir.readText?`). -/
def unreadNote : String := "no folder is trusted until it can be read"

/-- The records of `m`. There are none when trust is off, there is no file, or the file cannot be
read (the message line says so one time). When `sessionOnly`, they are the `sessionGrants` of this
run. -/
def entries (m : TrustMode) : IO (Array String) := do
  match m with
  | .store (some f) =>
    return ((← ConfigDir.readText? f ConfigDir.smallCap unreadNote).map TrustStore.parse).getD #[]
  | _ => if ← sessionOnly m then sessionGrants.get else return #[]

/-- The canonical spelling of `p`. It is absolute, with symbolic links resolved (`realpath(3)`), so
`/tmp/x` and `/private/tmp/x` are one path. A path that does not exist yet (a new file not saved)
gets the canonical spelling of its nearest existing ancestor, followed by the rest. Thus a record
of a folder covers a new file in it, for each spelling that opened it. -/
def canonical (p : System.FilePath) : IO String := ConfigDir.canonicalPath p

/-- The trust of path `p` (a folder or a file), from the store. A path whose physical path the
system does not give (`Ideil.Rt.IO.exactPath?`) is restricted: nobody can tell which folder it is
in. -/
def levelOf (p : System.FilePath) : IO Trust := do
  let m ← mode
  if m == .off then return .unchecked
  let some c ← Ideil.Rt.IO.exactPath? p | return .restricted
  return TrustStore.decide m (← entries m) c.toString

/-- The trust of the place `p`, a physical path that was read before. Only the records are asked,
and no link that stands at `p` now is followed. Thus a folder whose place a link took later does not
get the trust of the folder to which that link leads. -/
def levelAt (p : System.FilePath) : IO Trust := do
  let m ← mode
  if m == .off then return .unchecked
  return TrustStore.decide m (← entries m) p.toString

/-- True if `path`, by its real path, is in the `src/` folder of a toolchain that IDEiL itself
resolves. This is a toolchain installed under the home of elan (`Ideil.Rt.elanHome?`,
`toolchains/<name>/src/`), or that of IDEiL (`Ideil.Rt.findSysroot`, `src/`). Such a file is the
source of a toolchain, which Go to Definition opens read-only. A path that cannot be resolved is not
one. -/
def toolchainSource (path : System.FilePath) : IO Bool := do
  let real (p : System.FilePath) : IO (Option String) := ConfigDir.realPath? p.toString
  let some f ← real path | return false
  let under (dir : String) : Bool := f.startsWith (dir ++ "/")
  if let some h ← Ideil.Rt.elanHome? then
    if let some tcs ← real (h / "toolchains") then
      if under tcs then
        -- `<toolchains>/<name>/src/…`
        match ((f.drop (tcs.length + 1)).toString.splitOn "/") with
        | _ :: "src" :: _ :: _ => return true
        | _ => pure ()
  if let .ok root ← Ideil.Rt.findSysroot then
    if let some src ← real (root / "src") then
      if under src then return true
  return false

/-- The folder outside each Lake workspace in which `real` lies, as the subject of a check for the
path `abs` that leads to it from the workspace with the physical path `root`. It is the folder that
the first symbolic link on the way leads to. Thus IDEiL asks one time for a folder of sources, and
not for each folder in it. For a link to a single file, it is the folder that holds the file. A
folder that also holds the workspace is not named for a file: the file itself is. -/
private def linkedFolder (root abs real : System.FilePath) :
    IO (System.FilePath × TrustSubjectKind) := do
  let holds (d p : System.FilePath) : Bool :=
    Ideil.Core.Path.within d.toString p.toString
  let mut found? : Option System.FilePath := none
  let mut d := abs
  for _ in [0:64] do
    let target ← Ideil.Rt.IO.physicalPath d
    if holds target real && !holds target root && (← target.isDir) then found? := some target
    let some up := d.parent | break
    if up == d then break
    d := up
  if let some target := found? then return (target, .linkedFolder)
  let folder ← folderOf real
  return if folder != real && holds folder root then (real, .file) else (folder, .linkedFolder)

/-- The place where the file or folder with the physical path `real` lies, as the subject of a
check for the path `abs`, which leads to it and belongs to the workspace `ws`. The result is `none`
when that place is in `ws`, whose trust covers it. Else it is one of these:

* the shared packages folder of `ws` (`packagesFolder`), when a symbolic link in `abs` leads to it
  and `real` is in a package in it, also one in a subfolder of its repository. Thus IDEiL asks one
  time for the folder, and not for each package. A folder that holds `ws` itself is never this
  subject;
* the root of the Lake workspace of `real`;
* a folder, when `real` is in no workspace (`linkedFolder`). -/
private def placeBehindLink? (ws : Workspace) (abs real : System.FilePath) :
    IO (Option (System.FilePath × TrustSubjectKind)) := do
  if Ideil.Core.Path.within ws.realRoot.toString real.toString then return none
  let some there ← (try engineWorkspace? real (toolchain := false) catch _ => pure none)
    | return some (← linkedFolder ws.realRoot abs real)
  let packages ← packagesFolder ws (← Ideil.Rt.IO.readControlText ws.manifest manifestProbeBytes)
  let holds (p : System.FilePath) : Bool :=
    Ideil.Core.Path.within packages.toString p.toString
  if holds there.realRoot && !holds ws.realRoot && (← spelledIn abs packages) != packages then
    return some (packages, .linkedFolder)
  return some (there.realRoot, .linkedProject)

/-- The places whose code an elaboration or a build of `path` runs, each with its kind. All of them
must be trusted. The first is the root of the Lake workspace of `path` (`engineWorkspace?`, without
a search for its toolchain), else `path` itself (a loose file). The second is the project or the
folder in which `path` really lies, when a symbolic link anywhere in `path` leads out of that
workspace (`placeBehindLink?`). The physical path is read from the disk at each call. A `path` whose
physical path the system does not give (`Ideil.Rt.IO.exactPath?`) is itself the only place, and it
is restricted (`levelOf`).

Thus neither place lends its trust to the other. A file that is opened through a link in a trusted
project does not run when the folder that it lies in is not trusted, and a trusted file does not run
with the lakefile of another project. What Lake compiles for a trusted project is not asked about:
its lakefile selects these modules, also those that lie behind a link. -/
def codeSubjects (path : System.FilePath) :
    IO (Array (System.FilePath × TrustSubjectKind)) := do
  let abs ← absolutize path
  let some real ← Ideil.Rt.IO.exactPath? abs | return #[(path, .file)]
  let some ws ← (try engineWorkspace? abs (toolchain := false) catch _ => pure none)
    | return #[(path, .file)]
  return #[(ws.root, .lakeRoot)] ++ (← placeBehindLink? ws abs real).toArray

/-- The place whose text the tab of `path` holds, as one more subject of a check, with its kind and
its trust. The text was read at the physical path `readAt` (`Ideil.Core.Document.readAt`). The
result is `none` when `codeSubjects path` covers that place. That is so when `path` still leads
there, and when the place is in the Lake workspace of `path`. Else a link in `path` has another
target now, or is gone, and the tab kept its text. The place is one of these:

* `path`, always restricted, for a text whose place IDEiL could not tell (`Document.nowhere`);
* the root of the Lake workspace of `readAt`;
* the folder that holds `readAt`, when it is in no workspace. It is the file itself when `path` is
  in no workspace either, and when that folder also holds the workspace of `path`.

The trust is that of the place as it was then (`levelAt`): when a link stands there now, the folder
to which it leads says nothing about the text. -/
def textSubject? (path readAt : System.FilePath) :
    IO (Option (System.FilePath × TrustSubjectKind × Trust)) := do
  let abs ← absolutize path
  if readAt == Ideil.Core.Document.nowhere then return some (abs, .file, .restricted)
  if (← Ideil.Rt.IO.exactPath? abs) == some readAt then return none
  let holds (d p : System.FilePath) : Bool :=
    Ideil.Core.Path.within d.toString p.toString
  let ws? ← try engineWorkspace? abs (toolchain := false) catch _ => pure none
  if ws?.any fun ws => holds ws.realRoot readAt then return none
  if (← Ideil.Rt.IO.exactPath? readAt) == some readAt then
    if let some there ← (try engineWorkspace? readAt (toolchain := false)
        catch _ => pure none) then
      return some (there.realRoot, .linkedProject, ← levelAt there.realRoot)
  let own ← levelAt readAt
  let some ws := ws? | return some (readAt, .file, own)
  let folder := readAt.parent.getD readAt
  if own != .restricted || holds folder ws.realRoot then return some (readAt, .file, own)
  return some (folder, .linkedFolder, own)

/-- The directory whose configuration git reads in `root`. It is the nearest directory with a `.git`
at or above the real path of `root`. The `.git` is a directory, or a file for a worktree or
submodule. Else it is that real path. The real path is used (`canonical`) because git finds the
repository from the physical folder. Thus, through a link, git walks the parents of the target, not
those of the link.

IDEiL examines each folder from that real path up to `/` (one for each component of the path, at
any depth). Thus the answer is that real path only when no folder above it has a `.git`. -/
def gitSubject (root : System.FilePath) : IO System.FilePath := do
  let abs := System.FilePath.mk (← canonical root)
  let mut d := abs
  -- a canonical path has finitely many components: the walk reaches `/` before the bound
  for _ in [0:abs.components.length + 1] do
    if ← (d / ".git").pathExists then return d
    match d.parent with
    | some p => if p == d then break else d := p
    | none => break
  return abs

/-- The trust store file in use. The result is `none` when trust is off or there is no file. -/
def file? : IO (Option System.FilePath) := do
  match ← mode with
  | .store (some f) => return some f
  | _ => return none

/-- The file of the remembered **Stay restricted** records: the path of the trust file with
`.restricted` added. The result is `none` when trust is off or there is no trust file. -/
def restrictedFile? : IO (Option System.FilePath) := do
  return (← file?).map fun f => System.FilePath.mk (f.toString ++ ".restricted")

/-- True if `f` is the trust file itself under a different name (a link to it). Then IDEiL does not
read or write it as the remembered records. Thus a link cannot make a grant erase its own record. -/
def sameAsTrustFile (f : System.FilePath) : IO Bool := do
  let some t ← file? | return false
  match ← ConfigDir.realPath? f.toString, ← ConfigDir.realPath? t.toString with
  | some a, some b => return a == b
  | _, _ => return false

/-- The remembered **Stay restricted** records. There are none when trust is off, there is no file,
or the file cannot be read. When `sessionOnly`, they are the `sessionRestricted` of this run. -/
def restrictedEntries : IO (Array String) := do
  match ← restrictedFile? with
  | some f =>
    if ← sameAsTrustFile f then return #[]
    return ((← ConfigDir.readText? f ConfigDir.smallCap
      "IDEiL asks again about the folders it was told to keep restricted").map
      TrustStore.parse).getD #[]
  | none => if ← sessionOnly (← mode) then sessionRestricted.get else return #[]

/-- Edits the text of the remembered records with `f`, for exactly the path `c`. The result is
`false` in these cases:

* there is no file for them;
* the file cannot be read (it is kept as it is), or cannot be written;
* `c` is not recordable. -/
private def editRestricted (c : String) (f : String → String → String)
    (session : Array String → String → Array String) : IO Bool := do
  unless TrustStore.recordable c do return false
  let some file ← restrictedFile? | do
    if !(← sessionOnly (← mode)) then return false
    sessionRestricted.modify (session · (TrustStore.dropSlashes c))
    return true
  if ← sameAsTrustFile file then return false
  let text ← match ← ConfigDir.read file ConfigDir.smallCap with
    | .ok t => pure t
    | .absent => pure ""
    | .refused _ | .notText _ => return false
  ConfigDir.writeText file (f text c)

/-- Forgets the remembered **Stay restricted** of exactly the path `c`, as a check named it. The
result is `true` when there was none. -/
def forgetNamed (c : String) : IO Bool := do
  if (← mode) == .off || !TrustStore.remembers (← restrictedEntries) c then return true
  editRestricted c TrustStore.remove fun rs c => rs.filter (· != c)

/-! ### The Lean files that the app wrote itself -/

/-- The record of the files that the app wrote: the path of the trust file with `.own` added. The
result is `none` when trust is off or there is no trust file. -/
def ownFile? : IO (Option System.FilePath) := do
  return (← file?).map fun f => System.FilePath.mk (f.toString ++ ".own")

/-- The text of the record of this run when there is no settings directory (`sessionOnly`). It is
gone when the process ends. -/
initialize sessionOwn : IO.Ref String ← IO.mkRef ""

/-- The records that this process found or wrote. A save removes the record of the text before, and
a second window can do that too. An engine, a view and the undo history then still hold a text of
that origin, which stays an own text as long as the file has a record (`ownText`). -/
initialize ownSeen : IO.Ref (Array OwnFile) ← IO.mkRef #[]

/-- Adds `r` to `ownSeen`, which keeps the newest `OwnFiles.maxLines`. -/
private def noteOwn (r : OwnFile) : IO Unit :=
  ownSeen.modify fun rs =>
    let rs := (rs.filter (· != r)).push r
    rs.extract (rs.size - OwnFiles.maxLines) rs.size

/-- Reads the file of the records, and never through a link: a link there is refused. -/
private def readOwn (f : System.FilePath) : IO ConfigDir.Found := do
  let link ← try pure ((← Ideil.Rt.IO.lstat f).kind matches .link) catch _ => pure false
  if link then return .refused "it is a symbolic link"
  ConfigDir.read f ConfigDir.smallCap

/-- The records of the files that the app wrote. There are none when trust is off, there is no file,
or the file cannot be read. When `sessionOnly`, they are the `sessionOwn` of this run. -/
def ownEntries : IO (Array OwnFile) := do
  match ← ownFile? with
  | some f =>
    if ← sameAsTrustFile f then return #[]
    match ← readOwn f with
    | .ok t => return OwnFiles.parse t
    | .absent => return #[]
    | .refused why | .notText why =>
      ConfigDir.note f (ConfigDir.notReadMessage f why
        "IDEiL asks about the files that you made here until it can be read")
      return #[]
  | none =>
    if ← sessionOnly (← mode) then return OwnFiles.parse (← sessionOwn.get) else return #[]

/-- Edits the text of the record with `f`. The result is `false` when there is no file for it, and
when the file cannot be read (it is kept as it is) or written. -/
private def editOwn (f : String → String) : IO Bool := do
  let some file ← ownFile? | do
    if !(← sessionOnly (← mode)) then return false
    sessionOwn.modify f
    return true
  if ← sameAsTrustFile file then return false
  let text ← match ← readOwn file with
    | .ok t => pure t
    | .absent => pure ""
    | .refused _ | .notText _ => return false
  let new := f text
  if new == text then return true
  ConfigDir.writeText file new

/-- Forgets that the app wrote the file `c`, or the files below the folder `c`. The result is `true`
when there was nothing to forget.

It is `false` when the records cannot be read, because nobody can tell then what they say of `c`.
What stands there gets the name of the file with `.bad` added, so that it does not count again when
it can be read later. IDEiL then asks about all files that the user made here. -/
def forgetOwn (c : String) : IO Bool := do
  let c := TrustStore.dropSlashes c
  ownSeen.modify (·.filter fun r => !TrustStore.coversOne c r.path)
  if let some file ← ownFile? then
    if (← readOwn file) matches .refused _ | .notText _ then
      ownSeen.set #[]
      try Ideil.Rt.IO.rename file (file.toString ++ ".bad") catch _ => pure ()
      return false
  if !(← ownEntries).any (TrustStore.coversOne c ·.path) then return true
  editOwn (OwnFiles.forget · c)

/-- True if an import of `text` names a file in one of the folders `dirs`: its source, or what Lean
made of it. The reader is that of Lake. A header that it cannot read is an error, and then IDEiL
asks. -/
def importsBeside (text : String) (dirs : Array System.FilePath) : IO Bool := do
  let header ← Lean.parseImports' text ""
  for i in header.imports do
    for d in dirs do
      for ext in ["lean", "olean"] do
        if ← Ideil.Rt.IO.fileExists (Lean.modToFilePath d i.module ext) then return true
  return false

/-- True if the text with this digest is one that the app wrote to the file `real`: it has one of
the records `mine` of that file, or had one that this process saw (`ownSeen`). It is false for a
file without a record. -/
private def ownText (mine : Array OwnFile) (real digest : String) : IO Bool := do
  if mine.isEmpty then return false
  return OwnFiles.holds mine real digest || OwnFiles.holds (← ownSeen.get) real digest

/-- True if `path` leads to a Lean file that the app wrote itself, with exactly the text that it
wrote, and nothing else in its folder runs with it (see the module docstring for the conditions).
The file is found by its real path and read again at each call. All that fails gives `false`.

`origin?` is the origin of the text of the tab, when the question is about that text. The disk can
hold the recorded text while the tab has one that another program had put there. Thus the text that
the tab was read from or saved as must be an own one too (`ownText`), and an origin without a digest
is none. -/
def ownHeld (path : System.FilePath) (origin? : Option Ideil.Core.TextOrigin := none) :
    IO Bool := do
  try
    let abs ← absolutize path
    let some real ← Ideil.Rt.IO.exactPath? abs | return false
    let mine := (← ownEntries).filter (·.path == real.toString)
    if mine.isEmpty then
      ownSeen.modify (·.filter (·.path != real.toString))
      return false
    if TrustStore.remembers (← restrictedEntries) real.toString then return false
    for p in #[abs, real] do
      if (← find? p (toolchain := false)).isSome then return false
    let .ok bytes _ ← Ideil.Rt.IO.readUser real Ideil.Core.Document.digestCap | return false
    let there : OwnFile := { path := real.toString, digest := Ideil.Rt.sha256Bytes bytes }
    unless OwnFiles.holds mine there.path there.digest do return false
    noteOwn there
    if let some origin := origin? then
      let some digest := origin.digest | return false
      unless ← ownText mine there.path digest do return false
    let some text := String.fromUTF8? bytes | return false
    return !(← importsBeside text #[← folderOf abs, ← folderOf real])
  catch _ => return false

/-- Runs `write`, which puts `text` at `path`, and keeps the record of the files that the app wrote.
The record is for a Lean file in these two cases:

* `fresh`: the user made this document here, so nothing in it comes from a file. A remembered
  **Stay restricted** was about another file at this path, and it is forgotten;
* the text that the tab was last read from or saved as (`origin?`) is an own one (`ownText`). Else
  the text that is saved can come from somebody else. The disk does not count here: after a restore
  of a recovery copy it can have another text than the one from which the tab comes.

The new text has its record before the write, and the old one loses its record after it. When
nothing was written, or the file is at another place than before, the new record goes again. An
error of the record never stops the save: IDEiL asks about the file then.

The value has the answer of `write`, and true when the text that was written counts as an own one. A
tab whose save gives false has a text of somebody else, or can bring one back with Undo and Redo, so
its origin gets no digest (`Ideil.Core.TextOrigin.digest`). -/
def writingOwn {ε α : Type} (path : System.FilePath) (text : String)
    (origin? : Option Ideil.Core.TextOrigin) (fresh : Bool) (write : IO (Except ε α)) :
    IO (Except ε (α × Bool)) := do
  let started ← (try start catch _ => pure none)
  let finish (ok : Bool) : IO Bool := do
    let some (r, had) := started | return false
    try
      if ok && (← canonical (← absolutize path)) == r.path then
        if ← editOwn (OwnFiles.only · r) then noteOwn r
        if fresh then discard <| forgetNamed r.path
        return true
      unless had do discard <| editOwn (OwnFiles.drop · r)
      return false
    catch _ => return false
  try
    let answer ← write
    let own ← finish answer.isOk
    return answer.map (·, own)
  catch e =>
    discard <| finish false
    throw e
where
  /-- The new record, and if it was there before. The value is `none` for a file without one. -/
  start : IO (Option (OwnFile × Bool)) := do
    if (← mode) == .off || path.extension != some "lean" then return none
    let r : OwnFile :=
      { path := ← canonical (← absolutize path), digest := Ideil.Rt.sha256Bytes text.toUTF8 }
    let there ← ownEntries
    let own ← match origin?.bind (·.digest) with
      | some d => ownText (there.filter (·.path == r.path)) r.path d
      | none => pure false
    unless fresh || own do return none
    let had := there.contains r
    if !had then unless ← editOwn (OwnFiles.add · r) do return none
    return some (r, had)

/-- The trust for an elaboration or a build of `path`: that of its subjects (`codeSubjects`), and
restricted when one of them is. A Lean file outside each workspace that the app wrote itself is
trusted (`ownHeld`). `origin?` is the origin of the text of the tab, when that text is to run. -/
def forWorkspace (path : System.FilePath) (origin? : Option Ideil.Core.TextOrigin := none) :
    IO Trust := do
  if (← mode) == .off then return .unchecked
  for (p, kind) in ← codeSubjects path do
    let t ← levelOf p
    if t == .restricted && !(kind == .file && (← ownHeld p origin?)) then return t
  return .trusted

/-- The trust for an elaboration of the text that the tab of `path` holds: that of `path` now
(`forWorkspace`), and that of the place at which the text was read (`textSubject?`). Both must be
trusted. -/
def forText (path : System.FilePath) (readAt? : Option Ideil.Core.TextOrigin) : IO Trust := do
  let now ← forWorkspace path readAt?
  if now != .trusted then return now
  let some readAt := readAt? | return now
  let some (_, _, level) ← textSubject? path readAt.place | return now
  return level

/-- The trust for git in `root` (`gitSubject`). -/
def forGit (root : System.FilePath) : IO Trust := do
  if (← mode) == .off then return .unchecked
  levelOf (← gitSubject root)

/-- The effect a permit of kind `e` allows (`Ideil.Rt.Permit.For`). -/
def effectOf : Ideil.Rt.Permit.For → Effect
  | .engine => .engine
  | .lake => .lake
  | .git => .git
  | .blueprint => .blueprint

/-- The name of the gate of each effect, as the `trustHole` hook of the test build spells it. An
effect that runs none of the code of a folder has no gate (`""`). -/
def gateName : Effect → String
  | .engine => "engine"
  | .lake => "lake"
  | .git => "git"
  | .blueprint | .site => "blueprint"
  | .inProcess | .tool | .terminal => ""

/-- True if trust `t` lets effect `e` run, as each check that decides about a start asks it. This is
`Trust.permits`, or, in the test build only, the `trustHole` hook that names the gate of `e`. The
trust suites open one gate at a time to show that their detectors fire. The product reads no hook.
-/
def lets (t : Trust) (e : Effect) : IO Bool := do
  if t.permits e then return true
  let g := gateName e
  if g.isEmpty then return false
  Ideil.Rt.TestHooks.holeOpen g

/-- The trust decision of the process (`Ideil.Rt.Permit.Decider`). `e` at `path` is permitted when
the trust of its subjects permits the effect (`forGit` for git, `forWorkspace` for the rest). Else
the result is the refusal. IDEiL asks it through `Ideil.Rt.Permit.ask` at each start of a process
that runs the code of a folder, before any of that code is loaded. -/
def decide (e : Ideil.Rt.Permit.For) (path : System.FilePath) : IO (Except String String) := do
  let t ← match e with
    | .git => forGit path
    | _ => forWorkspace path
  if ← lets t (effectOf e) then return .ok path.toString
  return .error (Trust.refusal (effectOf e))

/-- The refusal of `e` for the text that the tab of `path` holds, read at `readAt?`, or `none` when
it may run now (`forText`). -/
def refused? (e : Ideil.Rt.Permit.For) (path : System.FilePath)
    (readAt? : Option Ideil.Core.TextOrigin := none) : IO (Option String) := do
  let t ← try forText path readAt? catch _ => pure .restricted
  return if ← lets t (effectOf e) then none else some (Trust.refusal (effectOf e))

/-- The permit of a process for `e` that runs in the folder `root`, on behalf of the file or folder
`asked`, whose text was read at `readAt?`. The trust decision is asked about `root`, because the
lakefile there runs, and about `asked` (`refused?`). Both are asked again each time that the permit
is looked at (`Ideil.Rt.Permit.stillHeld`). Thus a link in `asked` that gets another target after
`root` was looked up gives no permission for `root`. It throws the refusal. -/
def permitFor (e : Ideil.Rt.Permit.For) (root asked : System.FilePath)
    (readAt? : Option Ideil.Core.TextOrigin := none) : IO (Ideil.Rt.Permit e) := do
  let permit ← Ideil.Rt.Permit.ask e root
  if let some why ← refused? e asked readAt? then throw (IO.userError why)
  return permit.withEnd (refused? e asked readAt?)

/-- The one installation of the process's trust decision, as the program starts
(`Ideil.Rt.Permit.installTrustDecision` refuses a second one). -/
builtin_initialize Ideil.Rt.Permit.installTrustDecision decide

/-- The nearest directory at or above `root` with a `.git` (a directory, or a file for a worktree or
submodule). The result is `none` when there is none. -/
def gitTop? (root : System.FilePath) : IO (Option System.FilePath) := do
  let top ← gitSubject root
  return if ← (top / ".git").pathExists then some top else none

/-- The records that cover path `p` (its own record, or that of a folder above it), in the order of
the store. There are none when trust is off. -/
def recordsFor (p : System.FilePath) : IO (Array String) := do
  let m ← mode
  if m == .off then return #[]
  let c ← canonical p
  return (← entries m).filter (TrustStore.coversOne · c)

/-- True if **Stay restricted** is remembered for exactly `p`, by its canonical path
(`TrustStore.remembers`), never for a folder above it. -/
def remembered (p : System.FilePath) : IO Bool := do
  if (← mode) == .off then return false
  return TrustStore.remembers (← restrictedEntries) (← canonical p)

/-- Remembers **Stay restricted** for exactly the path `c`, a subject as a check named it
(`editRestricted`; no link is followed). There is nothing to do (`true`) when `c` is not restricted
now (trusted in the meantime, from a different window). -/
def rememberNamed (c : String) : IO Bool := do
  if (← levelAt c) != .restricted then return true
  editRestricted c TrustStore.add fun rs c => if rs.contains c then rs else rs.push c

/-- Remembers **Stay restricted** for `p`, by its canonical path (`rememberNamed`). -/
def rememberRestricted (p : System.FilePath) : IO Bool := do rememberNamed (← canonical p)

/-- Forgets the remembered **Stay restricted** of `p`, by its canonical path (`forgetNamed`). -/
def forgetRestricted (p : System.FilePath) : IO Bool := do forgetNamed (← canonical p)

/-- Records exactly the path `c`, a subject as a check named it (`subjectsOf`), as trusted (in
`sessionGrants` when `sessionOnly`). No link is followed: when a link stands at `c` by now, the
folder to which it leads was not in the question. The result is `false` in these cases:

* there is no store file;
* the file cannot be read (it is kept as it is);
* the file was not written;
* the path cannot be recorded as itself (`TrustStore.recordable`: it has a line break, a control
  character, or a blank at an edge). -/
def grantNamed (c : String) : IO Bool := do
  unless TrustStore.recordable c do return false
  let some f ← file? | do
    if !(← sessionOnly (← mode)) then return false
    let c := TrustStore.dropSlashes c
    sessionGrants.modify fun gs => if gs.contains c then gs else gs.push c
    discard <| forgetNamed c
    return true
  let text ← match ← ConfigDir.read f ConfigDir.smallCap with
    | .ok t => pure t
    | .absent => pure ""
    | .refused _ | .notText _ => return false
  let ok ← ConfigDir.writeText f (TrustStore.add text c)
  -- trusting a folder forgets a remembered Stay restricted for it
  if ok then discard <| forgetNamed c
  return ok

/-- Records `p` (a folder or a loose file) as trusted, by its canonical path (`grantNamed`). -/
def grant (p : System.FilePath) : IO Bool := do grantNamed (← canonical p)

/-- Removes exactly the record `c`, as the store has it (records above or below it stay), and a
remembered **Stay restricted** of it. The records of the files that the app wrote at or below `c` go
too (`forgetOwn`), so that nothing there still runs. No link is followed: a record stays the same
record when a link takes the place of its folder. The result is `false` when there is no store file,
or the file was not written. It is also `false` when the file cannot be read (it is kept as it is).
-/
def revokeNamed (c : String) : IO Bool := do
  let forgot ← forgetOwn c
  return (← fromStore) && forgot
where
  /-- The removal of the record `c` of the trust file. -/
  fromStore : IO Bool := do
    let some f ← file? | do
      if !(← sessionOnly (← mode)) then return false
      let c := TrustStore.dropSlashes c
      sessionGrants.modify (·.filter (· != c))
      return true
    let text ← match ← ConfigDir.read f ConfigDir.smallCap with
      | .ok t => pure t
      | .absent => return true
      | .refused _ | .notText _ => return false
    let ok ← ConfigDir.writeText f (TrustStore.remove text c)
    -- a stale remembered choice would keep the next session from asking
    if ok then discard <| forgetNamed c
    return ok

/-- Removes the record of `p`, by its canonical path (`revokeNamed`). -/
def revoke (p : System.FilePath) : IO Bool := do revokeNamed (← canonical p)

/-- The subjects of a trust check of `path` (`AppJob.checkTrust`):

* for a workspace root (`file = false`): the places whose code runs (`codeSubjects`) when it is in a
  Lake workspace, and the top of its repository when there is one;
* for a file: the places whose code runs, which is the file itself outside each Lake workspace;
* for a file whose text the tab read at `readAt?`: also that place, when it is another one
  (`textSubject?`);
* none for the source of a toolchain (`toolchainSource`).

There is one subject for each canonical path. A Lake root that is also the top of the repository
is named one time, as the Lake project. Each subject has its level (`levelOf`) and the records
that cover it (`recordsFor`). When it is restricted, it also tells if **Stay restricted** is
remembered for it (`remembered`). -/
def subjectsOf (path : System.FilePath) (file : Bool)
    (readAt? : Option Ideil.Core.TextOrigin := none) : IO (Array TrustSubject) := do
  -- an installed toolchain's own sources (Go to Definition into `Init`, `Lean`, `Std`, `Lake`)
  -- open read-only with no engine: nothing of theirs runs, so nothing is asked
  if file then
    if ← toolchainSource path then return #[]
  let mut cands ← codeSubjects path
  unless file do
    -- (a folder outside each Lake workspace runs no code)
    cands := cands.filter (·.2 != .file)
    if let some top ← gitTop? path then cands := cands.push (top, .gitTop)
  let mut out : Array TrustSubject := #[]
  for (p, kind) in cands do
    let c ← canonical p
    unless out.any (·.path == c) do
      let level ← levelOf p
      if level == .restricted && kind == .file && (← ownHeld p readAt?) then
        -- (its own path is the record that Stop Trusting removes)
        out := out.push { path := c, kind, level := .trusted, records := #[c] }
        continue
      let kept ← if level == .restricted then remembered p else pure false
      out := out.push { path := c, kind, level, records := ← recordsFor p, remembered := kept }
  if let some readAt := readAt? then
    if let some (p, kind, level) ← textSubject? path readAt.place then
      let c := TrustStore.dropSlashes p.toString
      if out.any (·.path == c) then
        if level == .restricted then
          out := out.map fun t => if t.path == c then { t with level, records := #[] } else t
      else
        let kept := level == .restricted && TrustStore.remembers (← restrictedEntries) c
        let records := (← entries (← mode)).filter (TrustStore.coversOne · c)
        out := out.push { path := c, kind, level, records, remembered := kept }
  return out

end Ideil.Project.Trust
