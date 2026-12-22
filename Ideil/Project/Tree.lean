/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.Rt.IO
import Ideil.Project.Workspace
import Ideil.UI.FileTree
import Ideil.Project.Ignore
import Ideil.Core.Path
import Std.Data.HashSet
import Ideil.Project.ConfigDir

/-!
# File system side of the file tree and quick open

This module has these parts:

* directory listings for the sidebar (`listEntries`);
* the workspace scan for quick open (`walk`);
* the tree root for a file (`rootFor`);
* the recent-files and recent-projects lists;
* the delete to the Trash of the Explorer.

All go through `Ideil.Rt.IO` (no `IO.FS`). The shell runs `listEntries` and `walk` in tasks
(`App.runCmds`, jobs `AppJob.listDir` and `scanWorkspace`), and gives the answers back as
`Event.app`.

## Main definitions

* `listEntries`, `walk`, `walkCapped`, `walkEntry`, `insideReal`, `quickOpenRules`: the tree and
  quick open.
* `walkWith` (`WalkRules`, `WalkLinks`, `walkEntryWith`, `underGit`, `depthFirstLt`): the one tree
  walk that each recursive walk of the product goes through.
* `rootFor`, `rootOfDir`: the tree root of a file or folder.
* `readRecent`, `addRecent`, `readProjects`, `addProject`: the recent lists, saved under
  `~/.config/ideil-cad/` (`recent`, `projects`).
* `trash`, `trashWith`: the delete to the Trash of the Explorer, which never deletes permanently.
  `moveToTrashWith`: to the Trash when there is one, else permanently.
-/

namespace Ideil.Project.Tree

open Ideil.UI

/-- Entries of `dir` as `(name, isDir)`: ignored names dropped, directories first, then
case-insensitive. An unreadable directory lists as empty. -/
def listEntries (dir : System.FilePath) : IO (Array (String × Bool)) := do
  let names ← try Ideil.Rt.IO.listDir dir catch _ => pure #[]
  let mut out : Array (String × Bool) := #[]
  for n in names do
    if FileTree.ignored.contains n then continue
    let d ← Ideil.Rt.IO.isDir (dir / n)
    -- a hidden file (build output, recovery file) is left out; directories stay
    if !d && FileTree.hiddenFile n then continue
    out := out.push (n, d)
  return FileTree.sortEntries out

/-- True if the real path `real` is the real path `rootReal` of the workspace, or is below it. This
is a textual test on fully resolved paths, so `..` and links cannot occur in either
(`Ideil.Core.Path.within`). -/
def insideReal (rootReal real : String) : Bool := Ideil.Core.Path.within rootReal real

/-- True if the real path `real`, inside the real path `rootReal` of the workspace, is in the `.git`
folder of a repository there. That is, a component of `real` below `rootReal` is `.git`. IDEiL never
lists, searches or rewrites the files of git itself through a link (`walkEntry`,
`Search.replaceOnDisk`). A link into `.lake` (a package) is followed as any other. -/
def underGit (rootReal real : String) : Bool :=
  real != rootReal &&
    ((real.drop (Ideil.Core.Path.withSlash rootReal).length).toString.splitOn "/").contains ".git"

/-- What the workspace scan does with one entry of a listed directory (`walkEntry`). -/
inductive WalkEntry where
  /-- A real directory: descend into it. -/
  | dir
  /-- A file, or a symbolic link whose target, fully resolved, is a file inside the workspace:
  list it. -/
  | file
  /-- A symbolic link whose target, fully resolved, is the directory `real` inside the workspace.
  The walk goes into it under the path of the link, unless that real directory was walked already.
  -/
  | linkDir (real : String)
  /-- The walk does not include it. This is a link whose target is outside the workspace, or in the
  `.git` folder of a repository inside it (`underGit`). It is also a dangling link, a link in a
  link cycle, and anything that is not a file or a directory. -/
  | skip
  deriving BEq, Repr, Inhabited

/-- Report failed metadata and link lookups separately from known exclusions. -/
def inspectEntry (rootReal : String) (p : System.FilePath) (failed : IO Unit) :
    IO WalkEntry := do
  match ← (try some <$> Ideil.Rt.IO.lstat p catch _ => pure none) with
  | none => failed; pure .skip
  | some st =>
    match st.kind with
    | .dir => pure .dir
    | .file => pure .file
    | .other => pure .skip
    | .link =>
      match ← ConfigDir.realPath? p.toString with
      | none => failed; pure .skip
      | some real =>
        if insideReal rootReal real && !underGit rootReal real then
          match ← (try some <$> Ideil.Rt.IO.stat real catch _ => pure none) with
          | some { kind := .dir, .. } => pure (.linkDir real)
          | some { kind := .file, .. } => pure .file
          | none => failed; pure .skip
          | _ => pure .skip
        else pure .skip

/-- How the workspace scan treats the entry `p` (`WalkEntry`). A real file or directory is found by
`lstat`. A symbolic link is judged by the real path of its target at the time of the call (each
link along it resolved). That path must be `rootReal` or below it, and not in the `.git` folder of
a repository there (`underGit`). -/
def walkEntry (rootReal : String) (p : System.FilePath) : IO WalkEntry :=
  inspectEntry rootReal p (pure ())

/-- What a walk does with symbolic links (`WalkRules.links`). -/
inductive WalkLinks where
  /-- Follows a link whose target, fully resolved, is inside the root (`walkEntry`). The walk goes
  into a linked folder under the path of the link, unless its real folder was walked already. It
  lists a linked file. This is the rule of the workspace scan. -/
  | inside
  /-- Lists a link to a file inside the root (`walkEntry`). Never goes into a link to a folder. -/
  | files
  /-- Lists a link to a file, also when the file is outside the root. Never goes into a link to a
  folder. The coverage is incomplete when an entry is not listed (`walkWith`'s flag). This is for a
  walk that reads the state of files and not their contents. -/
  | targets
  /-- Leave every link out (`lstat` only). -/
  | none
  deriving BEq, Repr, Inhabited

/-- The rules of one tree walk (`walkWith`). Whatever they say, an entry named `.git` is never
entered, nothing outside the root is listed (except with the link rule `targets`), a link cycle ends
and the walk is bounded. -/
structure WalkRules where
  /-- True for a name whose entries the walk does not include. The walk reads nothing about such
  entries. -/
  skipName : String → Bool := fun _ => false
  /-- True for an entry that the walk does not include. The test uses the path of the entry relative
  to the root and its kind (folder or not). These are the rules of the ignore files, applied after
  the kind is known. -/
  skip : String → Bool → Bool := fun _ _ => false
  /-- True for the name of a file that the walk lists. -/
  keepFile : String → Bool := fun _ => true
  /-- What is done with symbolic links. -/
  links : WalkLinks := .inside
  /-- At most this many files are listed (the walk then stops and says so). -/
  cap : Nat := 20000
  /-- The walk examines at most this many entries in total, folders, links and excluded entries
  included. Then the walk stops and says so. The listing of a folder reads no more names than are
  left of this budget. Thus one very large folder costs no more than the budget. -/
  entryCap : Nat := 200000
  /-- Folders deeper than this many levels below the root are not entered. -/
  depthCap : Nat := 12

/-- How `walkWith` treats the entry `p` under the link rule `links`. For `inside`, it is
`walkEntry`. For the others, a real file or directory is found by `lstat`. A link is treated as
`walkEntry` says when `files` lists a linked file. For `targets`, it is a file when its target is
one. Else it is not included. -/
def walkEntryWith (links : WalkLinks) (rootReal : String) (p : System.FilePath) :
    IO WalkEntry := do
  if links == .inside then return ← walkEntry rootReal p
  match ← (try some <$> Ideil.Rt.IO.lstat p catch _ => pure none) with
  | some { kind := .dir, .. } => pure .dir
  | some { kind := .file, .. } => pure .file
  | some { kind := .link, .. } =>
    if links == .files then
      return if (← walkEntry rootReal p) == .file then .file else .skip
    if links == .targets then
      let target ← try some <$> Ideil.Rt.IO.stat p catch _ => pure none
      return if target.any (·.kind == .file) then .file else .skip
    pure .skip
  | _ => pure .skip

/-- **The one tree walk of the product**: the files under `root` as paths relative to it, by the
rules `r`. The second component reports incomplete coverage. Each recursive walk of the folders of
IDEiL goes through it. The reach gate, `lake exe ideil-reach check`, fails on a declaration that
lists a folder and is not named in its lists.

The real directories come first, depth-first in listing order (the files of a folder before its
subfolders). Then come the symbolic links to directories found on the way, in the order found (a
folder reached through one can hold more). The walk follows a link only when its target, fully
resolved, is inside the root and not in the `.git` of a repository there (`walkEntry`). It walks
each real directory one time (the set of real paths walked). Thus these cases all end: a link
cycle, a link to an ancestor, and two links to one folder. A folder that the walk visits for real
is not listed again under the path of a link.

The walk never goes into an entry named `.git`. It lists nothing outside the root, except a linked
file with `targets`. The work is bounded by `r.entryCap` examined entries, in any spread over the
folders. The flag reports an entry, file or depth limit, a failed folder listing, with `inside` a
failed metadata or link lookup, and with `targets` each entry that is not listed.
A failure in one folder does not stop the walk in other folders. -/
partial def walkWith (root : System.FilePath) (r : WalkRules := {}) :
    IO (Array String × Bool) := do
  let acc ← IO.mkRef (#[] : Array String)
  let truncated ← IO.mkRef false
  let gaps ← IO.mkRef false
  let walked ← IO.mkRef (Std.HashSet.emptyWithCapacity : Std.HashSet String)
  -- the entries looked at so far (`WalkRules.entryCap`)
  let seen ← IO.mkRef 0
  -- links to directories not yet followed: (path, relative path, real path, depth)
  let links ← IO.mkRef (#[] : Array (System.FilePath × String × String × Nat))
  let rootPath ← ConfigDir.realPath? root.toString
  if rootPath.isNone then gaps.set true
  let rootReal := rootPath.getD root.toString
  let rec go (dir : System.FilePath) (rel real : String) (depth : Nat) : IO Unit := do
    if (← truncated.get) || (← walked.get).contains real then return
    if depth > r.depthCap then return ← gaps.set true
    walked.modify (·.insert real)
    let left := r.entryCap - min r.entryCap (← seen.get)
    let (names, more) ← try Ideil.Rt.IO.listDirMax dir left catch _ =>
      gaps.set true
      pure (#[], false)
    seen.modify (· + names.size)
    if more then truncated.set true
    let mut dirs : Array String := #[]
    for n in names do
      if n == ".git" || r.skipName n then continue
      let rp := if rel.isEmpty then n else rel ++ "/" ++ n
      let e ← if r.links == .inside then inspectEntry rootReal (dir / n) (gaps.set true)
        else walkEntryWith r.links rootReal (dir / n)
      if e == .skip then
        if r.links == .targets then gaps.set true
        continue
      if r.skip rp (e != .file) then continue
      match e with
      | .dir => dirs := dirs.push n
      | .linkDir t => links.modify (·.push (dir / n, rp, t, depth + 1))
      | _ =>
        if !r.keepFile n then continue
        if (← acc.get).size ≥ r.cap then
          truncated.set true
          return
        acc.modify (·.push rp)
    for n in dirs do
      let rp := if rel.isEmpty then n else rel ++ "/" ++ n
      go (dir / n) rp (Ideil.Core.Path.withSlash real ++ n) (depth + 1)
  go root "" rootReal 0
  -- the links, in the order found; `go` may add more while this runs
  let rec follow (i : Nat) : IO Unit := do
    let some (p, rp, t, d) := (← links.get)[i]? | return
    go p rp t d
    follow (i + 1)
  follow 0
  return (← acc.get, (← truncated.get) || (← gaps.get))

/-- True if `a` comes before `b` in the order of a depth-first walk that visits each folder's
entries by name, files and folders interleaved: `a/x` before `a.html` before `b` (component by
component). For callers whose answer kept that order before they went through `walkWith`. -/
def depthFirstLt (a b : String) : Bool :=
  let rec go : List String → List String → Bool
    | [], [] => false
    | [], _ :: _ => true
    | _ :: _, [] => false
    | x :: xs, y :: ys => if x == y then go xs ys else x < y
  go (a.splitOn "/") (b.splitOn "/")

/-- Files under `root` as paths relative to it, without `ignore` names, at most `cap` files and
`depthCap` directory levels. The second component reports incomplete coverage. This is the workspace
scan (Go to File, Find and Replace in Files, the sorry scan). It is `walkWith` that follows links
inside the workspace, with hidden files not included and `rules` (the ignore files) applied. -/
def walkCapped (root : System.FilePath) (ignore : List String := FileTree.ignored)
    (cap : Nat := 20000) (depthCap : Nat := 12) (rules : Array Ignore.Rule := #[]) :
    IO (Array String × Bool) :=
  walkWith root
    { skipName := (ignore.contains ·)
      skip := fun rp isDir => !rules.isEmpty && Ignore.ignored rules rp isDir
      keepFile := (!FileTree.hiddenFile ·)  -- quick open skips hidden files too
      links := .inside, cap, depthCap }

/-- `walkCapped` without the truncation flag. -/
def walk (root : System.FilePath) (ignore : List String := FileTree.ignored) (cap : Nat := 20000)
    (depthCap : Nat := 12) (rules : Array Ignore.Rule := #[]) : IO (Array String) :=
  return (← walkCapped root ignore cap depthCap rules).1

/-- The rules of quick open for `root`: `Ignore.defaults`, then the `.gitignore` and
`.git/info/exclude` of the root (`search.useIgnoreFiles` of VS Code).
`IDEIL_QUICKOPEN_IGNORED=show` lists everything. Each file is read as a control file
(`Rt.IO.readControl`: a regular file, never through a symbolic link, at most 1 MiB). Thus a
`.gitignore` of a folder that links out of the folder reads nothing outside it. -/
def quickOpenRules (root : System.FilePath) : IO (Array Ignore.Rule) := do
  if (← IO.getEnv "IDEIL_QUICKOPEN_IGNORED") == some "show" then return #[]
  let rd (f : System.FilePath) : IO String :=
    try Ideil.Rt.IO.readControlText f (1024 * 1024) catch _ => pure ""
  return Ignore.defaults ++ Ignore.parse (← rd (root / ".gitignore")) ++
    Ignore.parse (← rd (root / ".git" / "info" / "exclude"))

/-- The tree root for `file`: its Lake workspace root, else its directory (absolute). Without a
file, it is the working directory. -/
def rootFor (file? : Option System.FilePath) : IO System.FilePath := do
  let cwd ← IO.currentDir
  match file? with
  | none => return cwd
  | some f =>
    let abs := Ideil.Core.Path.absOf f cwd
    match ← (try Ideil.Project.find? abs catch _ => pure none) with
    | some w => return Ideil.Core.Path.normPath w.root
    | none => return abs.parent.getD cwd

/-! ## Recent files (`~/.config/ideil-cad/recent`, newest first, 20 paths) -/

/-- The most entries a recent list keeps (files and projects). -/
def recentMax : Nat := 20

/-- Set by the test executables (they run `IdeilGui.run` / the TUI loop in-process
and cannot set `IDEIL_RECENT=off` for themselves): no recent file is read or written. -/
initialize recentDisabled : IO.Ref Bool ← IO.mkRef false

/-- The recent-files file for an `IDEIL_RECENT` value and `$HOME`. `off` and an **empty value** turn
it off. This is different from the other settings files (`Project/ConfigDir.lean`). -/
def recentFileFor (env home : Option String) : Option System.FilePath :=
  ConfigDir.resolve env home "recent" (emptyIsOff := true)

/-- `recentFileFor` in the settings directory `dir` (`ConfigDir.dir`). -/
def recentFileIn (env : Option String) (dir : Option System.FilePath) :
    Option System.FilePath :=
  ConfigDir.resolveIn env dir "recent" (emptyIsOff := true)

/-- `IDEIL_RECENT` overrides the file (`off` turns it off, as the pty harness does). -/
def recentFile : IO (Option System.FilePath) := do
  if ← recentDisabled.get then return none
  return recentFileIn (← IO.getEnv "IDEIL_RECENT") (← ConfigDir.dir)

/-- True if `p` is in a temporary directory (`$TMPDIR`, `/tmp`, `/private/tmp`, `/var/folders`).
Such paths are test runs and scratch copies, and get no "recent" entry. -/
def isTempPath (tmpdir : Option String) (p : System.FilePath) : Bool :=
  let s := p.toString
  -- the temporary directory itself too (a launch in `/tmp`)
  let under (d : String) := !d.isEmpty &&
    (s.startsWith (Ideil.Core.Path.withSlash d) ||
      s == (if d.endsWith "/" then d.dropEnd 1 else d))
  under "/tmp" || under "/private/tmp" || under "/var/folders" || under "/private/var/folders" ||
    (tmpdir.map under).getD false

/-- The recent list of earlier sessions, without temporary paths and files that no longer exist
(this session's own opens stay listed, `addRecent`). -/
def readRecent : IO (Array System.FilePath) := do
  let some f ← recentFile | return #[]
  try
    let some t ← ConfigDir.readText? f ConfigDir.smallCap "the recent files start empty"
      | return #[]
    let tmp ← IO.getEnv "TMPDIR"
    let xs := ((t.splitOn "\n").filter (!·.isEmpty)).toArray.map System.FilePath.mk
    let xs ← xs.filterM fun p => do
      if isTempPath tmp p then return false
      try Ideil.Rt.IO.fileExists p catch _ => return false
    return xs.extract 0 recentMax
  catch _ => return #[]

/-- `p` first, without duplicates, at most `recentMax`. -/
def pushRecent (xs : Array System.FilePath) (p : System.FilePath) : Array System.FilePath :=
  (#[p] ++ xs.filter (· != p)).extract 0 recentMax

/-- Writes a path list (one on each line) to `f`. Errors are ignored. -/
def writeList (f : System.FilePath) (xs : Array System.FilePath) : IO Unit := do
  discard <| ConfigDir.writeText f ("\n".intercalate (xs.toList.map (·.toString)) ++ "\n")

/-- Write the recent-files list as given (for `addRecent`, and to forget an entry). -/
def writeRecent (xs : Array System.FilePath) : IO Unit := do
  if let some f ← recentFile then writeList f xs

/-- Records an opened file (absolute path), and returns the new list. Errors are ignored. -/
def addRecent (xs : Array System.FilePath) (p : System.FilePath) :
    IO (Array System.FilePath) := do
  let xs := pushRecent xs p
  writeRecent xs
  return xs

/-! ## Recent projects (`~/.config/ideil-cad/projects`, newest first, 20 folders) -/

/-- The recent-projects file. `IDEIL_RECENT` also controls it. `off` turns it off, and a path puts
it next to that file (its sibling `projects`). `recentDisabled` (the test executables) also turns it
off. -/
def projectsFileFor (env home : Option String) : Option System.FilePath :=
  (recentFileFor env home).map fun f => (f.parent.getD ".") / "projects"

/-- The recent-projects file in use (`none`: off, or `recentDisabled` is set). -/
def projectsFile : IO (Option System.FilePath) := do
  if ← recentDisabled.get then return none
  return (recentFileIn (← IO.getEnv "IDEIL_RECENT") (← ConfigDir.dir)).map fun f =>
    (f.parent.getD ".") / "projects"

/-- The recent projects of earlier sessions: existing directories only, no temporary paths, at
most `recentMax`. -/
def readProjects : IO (Array System.FilePath) := do
  let some f ← projectsFile | return #[]
  try
    let some t ← ConfigDir.readText? f ConfigDir.smallCap "the recent projects start empty"
      | return #[]
    let tmp ← IO.getEnv "TMPDIR"
    let xs := ((t.splitOn "\n").filter (!·.isEmpty)).toArray.map System.FilePath.mk
    let xs ← xs.filterM fun p => do
      if isTempPath tmp p then return false
      try Ideil.Rt.IO.isDir p catch _ => return false
    return xs.extract 0 recentMax
  catch _ => return #[]

/-- Writes the recent-projects list as given. Temporary paths are not included in the file. -/
def writeProjects (xs : Array System.FilePath) : IO Unit := do
  if let some f ← projectsFile then
    let tmp ← IO.getEnv "TMPDIR"
    writeList f (xs.filter (!isTempPath tmp ·))

/-- Records a workspace folder (absolute), and returns the new list. Errors are ignored. -/
def addProject (xs : Array System.FilePath) (p : System.FilePath) :
    IO (Array System.FilePath) := do
  let xs := pushRecent xs p
  writeProjects xs
  return xs

/-- The workspace root for folder `d`: its Lake workspace (`Workspace.find?`, which starts at `d`
itself), else `d`. The result is absolute and normalized. -/
def rootOfDir (d : System.FilePath) : IO System.FilePath := do
  let abs := Ideil.Core.Path.absOf d (← IO.currentDir)
  match ← (try Ideil.Project.find? abs catch _ => pure none) with
  | some w => return Ideil.Core.Path.normPath w.root
  | none => return abs

/-- True if an Explorer delete goes to a Trash, for an `IDEIL_TRASH` value `t`. The delete goes to
these places:

* `<dir>` (tests): that directory;
* `off` (the test harnesses, because the Trash of the user is under HOME): nowhere, deleted
  permanently;
* else the `/usr/bin/trash` of macOS, when there is one. -/
def trashAvailableWith (t : Option String) : IO Bool := do
  match t with
  | some "off" => return false
  | some d => if d.isEmpty then System.FilePath.pathExists "/usr/bin/trash" else return true
  | none => System.FilePath.pathExists "/usr/bin/trash"

/-- `trashAvailableWith` for the process environment's `IDEIL_TRASH`. -/
def trashAvailable : IO Bool := do trashAvailableWith (← IO.getEnv "IDEIL_TRASH")

/-- The `n`-th name that an item called `name` can take in a Trash folder, as the Trash of macOS
keeps two items of one name. It is `name` itself first (`n = 1`), then `name 2`, `name 3`, …, with
the number before the extension (`a.lean`, `a 2.lean`). A name that starts with its only dot
(`.hidden`) has no extension. -/
def trashName (name : String) (n : Nat) : String :=
  if n ≤ 1 then name else
  let f : System.FilePath := name
  match f.fileStem, f.extension with
  | some stem, some ext => s!"{stem} {n}.{ext}"
  | _, _ => s!"{name} {n}"

/-- The most names that `trashWith` tries in a Trash folder before it stops. -/
def trashNameTries : Nat := 10000

/-- Moves `p` to the Trash (`t`: the `IDEIL_TRASH` value). It moves `p` into that directory under
the first free name (`trashName`: an item already there is never replaced). Else it uses the
`/usr/bin/trash` of macOS. It never deletes anything permanently. Without a Trash
(`trashAvailableWith`), or when the move fails, this throws, and `p` stays where it was. -/
def trashWith (t : Option String) (p : System.FilePath) : IO Unit := do
  if !(← trashAvailableWith t) then throw (IO.userError "there is no Trash")
  if let some d := t.filter (!·.isEmpty) then
    let name := p.fileName.getD "item"
    for n in [1:trashNameTries + 1] do
      let dst := (d : System.FilePath) / trashName name n
      -- taken by anything, a dangling link included: the move is exclusive, so a name taken
      -- meanwhile is never replaced
      if (← try discard <| Ideil.Rt.IO.lstat dst; pure true catch _ => pure false) then continue
      try Ideil.Rt.IO.renameExclusive p dst; return
      catch e => match e with
        | .alreadyExists .. => continue
        | _ => throw e
    throw (IO.userError s!"the Trash folder {d} has no free name for {name}")
  let trash : Ideil.Rt.IO.SpawnArgs :=
    { cmd := "/usr/bin/trash", args := #[p.toString], stdin := .null }
  let some o ← Ideil.Rt.IO.runUngated trash
      (timeoutMs? := some 30000) (pollMs := 20)
    | throw (IO.userError "trash timed out")
  if o.exitCode != 0 then throw (IO.userError s!"trash: {(o.stdout ++ o.stderr).trimAscii}")

/-- `trashWith` for the process environment's `IDEIL_TRASH`. -/
def trash (p : System.FilePath) : IO Unit := do trashWith (← IO.getEnv "IDEIL_TRASH") p

/-- Moves `p` to the Trash when there is one (`trashAvailableWith`, where `t` is the `IDEIL_TRASH`
value). Else it deletes `p` permanently with `Ideil.Rt.IO.removeAll`, which never follows a symbolic
link out of it. The result is `true` when it went to a Trash. This is for callers that asked the
user for either. The Delete of the Explorer asks again before a permanent delete when the Trash
fails (`trashWith`). -/
def moveToTrashWith (t : Option String) (p : System.FilePath) : IO Bool := do
  if !(← trashAvailableWith t) then Ideil.Rt.IO.removeAll p; return false
  trashWith t p
  return true

end Ideil.Project.Tree
