/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Project.ConfigDir
import Ideil.Project.Setup
import Ideil.Rt.Permit
import Ideil.Rt.TestHooks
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

/-- The trust of path `p` (a folder or a file), from the store. -/
def levelOf (p : System.FilePath) : IO Trust := do
  let m ← mode
  if m == .off then return .unchecked
  return TrustStore.decide m (← entries m) (← canonical p)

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
  and `real` is in a package directly in it. Thus IDEiL asks one time for the folder, and not for
  each package. A folder that holds `ws` itself is never this subject;
* the root of the Lake workspace of `real`;
* a folder, when `real` is in no workspace (`linkedFolder`). -/
private def placeBehindLink? (ws : Workspace) (abs real : System.FilePath) :
    IO (Option (System.FilePath × TrustSubjectKind)) := do
  if Ideil.Core.Path.within ws.realRoot.toString real.toString then return none
  let some there ← (try engineWorkspace? real (toolchain := false) catch _ => pure none)
    | return some (← linkedFolder ws.realRoot abs real)
  let packages ← packagesFolder ws (← Ideil.Rt.IO.readControlText ws.manifest manifestProbeBytes)
  if there.realRoot.parent == some packages && (← spelledIn abs packages) != packages &&
      !Ideil.Core.Path.within packages.toString ws.realRoot.toString then
    return some (packages, .linkedFolder)
  return some (there.realRoot, .linkedProject)

/-- The places whose code an elaboration or a build of `path` runs, each with its kind. All of them
must be trusted. The first is the root of the Lake workspace of `path` (`engineWorkspace?`, without
a search for its toolchain), else `path` itself (a loose file). The second is the project or the
folder in which `path` really lies, when a symbolic link anywhere in `path` leads out of that
workspace (`placeBehindLink?`). The physical path is read from the disk at each call.

Thus neither place lends its trust to the other. A link in a trusted project does not run a file of
another folder, and a trusted file does not run with the lakefile of another project. -/
def codeSubjects (path : System.FilePath) :
    IO (Array (System.FilePath × TrustSubjectKind)) := do
  let abs ← absolutize path
  let some ws ← (try engineWorkspace? abs (toolchain := false) catch _ => pure none)
    | return #[(path, .file)]
  let real ← Ideil.Rt.IO.physicalPath abs
  return #[(ws.root, .lakeRoot)] ++ (← placeBehindLink? ws abs real).toArray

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

/-- The trust for an elaboration or a build of `path`: that of its subjects (`codeSubjects`), and
restricted when one of them is. -/
def forWorkspace (path : System.FilePath) : IO Trust := do
  if (← mode) == .off then return .unchecked
  for (p, _) in ← codeSubjects path do
    let t ← levelOf p
    if t == .restricted then return t
  return .trusted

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

/-- True if **Stay restricted** is remembered for exactly `p`, by its canonical path
(`TrustStore.remembers`), never for a folder above it. -/
def remembered (p : System.FilePath) : IO Bool := do
  if (← mode) == .off then return false
  return TrustStore.remembers (← restrictedEntries) (← canonical p)

/-- Edits the text of the remembered records with `f` (with the canonical path of `p` given). The
result is `false` in these cases:

* there is no file for them;
* the file cannot be read (it is kept as it is), or cannot be written;
* `p` is not recordable. -/
private def editRestricted (p : System.FilePath) (f : String → String → String)
    (session : Array String → String → Array String) : IO Bool := do
  let c ← canonical p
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

/-- Remembers **Stay restricted** for `p`, by its canonical path (`editRestricted`). There is
nothing to do (`true`) when `p` is not restricted now (trusted in the meantime, from a different
window). -/
def rememberRestricted (p : System.FilePath) : IO Bool := do
  if (← levelOf p) != .restricted then return true
  editRestricted p TrustStore.add fun rs c => if rs.contains c then rs else rs.push c

/-- Forgets the remembered **Stay restricted** of exactly `p`. The result is `true` when there was
none. -/
def forgetRestricted (p : System.FilePath) : IO Bool := do
  if !(← remembered p) then return true
  editRestricted p TrustStore.remove fun rs c => rs.filter (· != c)

/-- Records `p` (a folder or a loose file) as trusted, by its canonical path (in `sessionGrants`
when `sessionOnly`). The result is `false` in these cases:

* there is no store file;
* the file cannot be read (it is kept as it is);
* the file was not written;
* the path cannot be recorded as itself (`TrustStore.recordable`: it has a line break, a control
  character, or a blank at an edge). -/
def grant (p : System.FilePath) : IO Bool := do
  unless TrustStore.recordable (← canonical p) do return false
  let some f ← file? | do
    if !(← sessionOnly (← mode)) then return false
    let c := TrustStore.dropSlashes (← canonical p)
    sessionGrants.modify fun gs => if gs.contains c then gs else gs.push c
    discard <| forgetRestricted p
    return true
  let text ← match ← ConfigDir.read f ConfigDir.smallCap with
    | .ok t => pure t
    | .absent => pure ""
    | .refused _ | .notText _ => return false
  let ok ← ConfigDir.writeText f (TrustStore.add text (← canonical p))
  -- trusting a folder forgets a remembered Stay restricted for it
  if ok then discard <| forgetRestricted p
  return ok

/-- Removes the record of exactly `p` (records above or below it stay), and a remembered **Stay
restricted** of it. The result is `false` when there is no store file, or the file was not
written. It is also `false` when the file cannot be read (it is kept as it is). -/
def revoke (p : System.FilePath) : IO Bool := do
  let some f ← file? | do
    if !(← sessionOnly (← mode)) then return false
    let c := TrustStore.dropSlashes (← canonical p)
    sessionGrants.modify (·.filter (· != c))
    return true
  let text ← match ← ConfigDir.read f ConfigDir.smallCap with
    | .ok t => pure t
    | .absent => return true
    | .refused _ | .notText _ => return false
  let ok ← ConfigDir.writeText f (TrustStore.remove text (← canonical p))
  -- a stale remembered choice would keep the next session from asking
  if ok then discard <| forgetRestricted p
  return ok

/-- The subjects of a trust check of `path` (`AppJob.checkTrust`):

* for a workspace root (`file = false`): the places whose code runs (`codeSubjects`) when it is in a
  Lake workspace, and the top of its repository when there is one;
* for a file: the places whose code runs, which is the file itself outside each Lake workspace;
* none for the source of a toolchain (`toolchainSource`).

There is one subject for each canonical path. A Lake root that is also the top of the repository
is named one time, as the Lake project. Each subject has its level (`levelOf`) and the records
that cover it (`recordsFor`). When it is restricted, it also tells if **Stay restricted** is
remembered for it (`remembered`). -/
def subjectsOf (path : System.FilePath) (file : Bool) : IO (Array TrustSubject) := do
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
      let kept ← if level == .restricted then remembered p else pure false
      out := out.push { path := c, kind, level, records := ← recordsFor p, remembered := kept }
  return out

end Ideil.Project.Trust
