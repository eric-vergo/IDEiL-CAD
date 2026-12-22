/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Lean.Data.Json
import Lean.Elab.ParseImportsFast
import Ideil.Engine.CadInstall
import Ideil.Engine.SrcPath
import Ideil.Engine.Types
import Ideil.Project.Workspace
import Ideil.Project.ConfigDir
import Ideil.Project.DefaultTarget
import Ideil.Project.LakeTurns
import Ideil.Rt.IO
import Ideil.Rt.Permit
import Ideil.Core.Path
import Ideil.Project.JsonCap

/-!
# Per-file search paths and the project record

`searchPath ws file` asks Lake which `.olean` roots the imports of the file are in. The engines
(`Ideil.Project.createEmbedded` and related functions) and the Build panel use the answer. The
lookup runs Lake in the workspace root (`lakeFor`: the `lake` of the workspace toolchain):

1. `lake --no-build setup-file <file>`. On Lake 5.0.0-src (Lean 4.36.0), it prints
   `{"importArts": {"<Mod>": [["/abs/.../Mod.olean", ...]]}, "dynlibs": [...], ...}`. The search
   path is the set of `lib/lean` roots of those oleans (the olean path without the path suffix of
   the module). A module whose `.olean` Lake names in its artifact cache (named by its content, so
   not at the module's path) gives no root: it is kept with its files (`SetupResult.importArts`),
   and the engines import it from them. So is a module whose file in a build folder the search path
   can miss, because an older file of it is in the folder of another package
   (`SetupResult.exact`). `--no-build` makes it exit immediately (code 3) when an
   import is out of date. Thus a project that was never built reports "run build", and does not hang
   in a long build. A lookup can give Lake the header to answer for (`setup-file <file> <header>`),
   which is then not read from the file. This is for a text that is not saved, or that has no file
   yet. A file with a `module` header has a second question beside the first (`setupFileAt`),
   because Lake does not name every module behind such a header.
2. `lake env printenv` (`lakeEnv`) can run beside `setup-file` once Lake has written the
   manifest (`tryLakeStart`). This gives the `LEAN_PATH` of Lake (the library
   directory of each package: the project-wide roots) and `LEAN_SRC_PATH` (for go-to-definition,
   `SetupResult.srcPath`). When `setup-file` fails, `LEAN_PATH` replaces its roots.
3. `setup-file` lists only the roots of the imports of *this file*. For a file that imports only
   Mathlib, the search path does not have the `.lake/build/lib/lean` of the project. A later file
   of the project (that imports a module of the project) then fails with `unknown module prefix` in
   that worker. Thus IDEiL adds the library directories of the workspace (`projectLibDirs`). These
   are each `.lake/build/lib/lean` that exists, of the root and of each package that Lake uses
   (`packageDirs`). This applies for any first file. `searchPathOf` puts the folders in the order
   of Lake.

## The project record

The first lookup in a workspace also fills its `ProjectRecord`: the project-wide roots, the source
path, and if the project has precompiled libraries. `startSetup` lets a later file of the same
project start its engine immediately from that record. `checkFile` then runs the `setup-file` of the
file behind it, at utility class. `lateVerdict` tells what its answer means for the engine that
runs: nothing, a late warning, or one restart with the setup of the file itself.

A project with precompiled libraries starts from the record only for an engine that cannot load
the plugins of Lake (the static worker, `Ideil.Engine.Embedded.Plugins`). For an engine that can,
a missing library changes what elaboration does (`docs/design/engine-pool-and-lake.md`).

When `setup-file` reports imports that are not built, the warning names the first module that is
not built (`firstUnbuilt?`). It also tells how to build it (`notBuiltMessage`): Build (F7) when a
plain `lake build` builds it, else `lake build <Module>` (`Ideil.Project.DefaultTarget`). The same
text comes late, through `checkFile`, for a file whose engine started from the project record.

IDEiL keeps the `options` of `setup-file` (`SetupResult.options`). These are the `leanOptions` of
the lakefile for the package and library of the file. The engines elaborate with them, as the
server of Lean does. The Lake runs of the lookup use `lookupThreads` threads, unless
`LEAN_NUM_THREADS` is set.

IDEiL caches answers for each (workspace root, file) and records for each root, in the process of
the app only. A kept answer lets the engine of the file start at once, and is never the last word on
its imports: `checkFile` asks Lake behind that engine too, because a source can have changed since
the answer. IDEiL keeps the settings of the workspace with them (`stampOf`): the `watchedFiles` of
the root and of each package that Lake has on local disk, and the package overrides of the root
(`overridesFile`), each with its time, its size and a hash of its text. A change of one of them runs
Lake again, and so does a change of the header of the file. An answer that names files outside the
search path is not kept (`SetupResult.keeps`), because only Lake knows which files belong to the
last build. `invalidate` forgets a workspace after
a build. A lookup has one deadline
(`timeoutMs`), including the wait for a writer or a separate run of `lake env printenv` to create
the manifest. Call these functions from a background task, never from the UI thread.

## Files over the app's CAD library

A module over the CAD library that comes with the app is built with the app's private Lake
(`cad-entry`). That one records more inputs of a build than Lake does: the installed library, and
the compiled code that runs while a module below a measurement is compiled. Lake itself knows
nothing of them. It can take such a module as out of date when it is not, and as up to date when it
is not. Thus for a file whose header names the library (`cad`), the answer is that of the private
Lake alone, which is asked without a build (`cad-entry --settings`). For each other file Lake is
asked first, and the private Lake only when Lake finds an import out of date.
-/

namespace Ideil.Project

open Lean

/-- The stamp of one watched file: modification time (seconds, nanoseconds) and size in bytes. It is
`none` for a missing file, so the creation or removal of a file is also a change. -/
abbrev FileStamp := Option (Nat × Nat × Nat)

/-- One file of a workspace's settings as `settingsScan` found it. -/
structure SettingsFile where
  /-- The file. -/
  path : System.FilePath
  /-- Its modification time and size (`none`: it does not exist). -/
  stamp : FileStamp
  /-- A 64-bit hash of its text (not a cryptographic one). It is `0` for a file that does not exist
  or was not read (`settingsTextCap`, `settingsBytesCap`, not a regular file). -/
  text : UInt64
  deriving Repr, Inhabited, BEq

/-- What the Lake lookup found for one file: the search path and the extras for the engines. -/
structure SetupResult where
  /-- The settings files as the lookup of an engine read them, also when it ended with a warning
  (`computeFull`). The command line compares them again before publishing a verdict or export, and
  the CAD view before it shows a scene. -/
  stamp : Array SettingsFile := #[]
  /-- Directories to put before the sysroot on the search path. -/
  searchPath : Array System.FilePath := #[]
  /-- The shared libraries that `setup-file` lists for the imports of the file. These are the
  libraries of precompiled modules, and the extern libraries that they use. The engine loads them
  before it elaborates (`--dynlib` for the worker). -/
  dynlibs : Array System.FilePath := #[]
  /-- The shared libraries of precompiled modules that `setup-file` lists as plugins (Lake 5 lists
  them there, not under `dynlibs`). The engines give them to the import, as the server of Lean does
  (`--plugin` for the worker). They also mark the project as precompiled
  (`ProjectRecord.precompiled`). -/
  plugins : Array System.FilePath := #[]
  /-- The options that `setup-file` reports for the file (the `leanOptions` of the lakefile for its
  package and library), as a compact JSON object (`{}`: none). The engines elaborate with them, as
  the server of Lean does (`--options` for the worker). -/
  options : String := "{}"
  /-- `setup-file`, `cached`, `printenv`, `project` (the project record), or `none`. -/
  source : String := "none"
  /-- Problem for the user (for example "imports not built: A.B; run build (F7)"). -/
  warning? : Option String := none
  /-- The `LEAN_SRC_PATH` of Lake (the source directories of the package and its dependencies) for
  go-to-definition (`Ideil.Engine.SrcPath`). It is `#[]` when Lake failed. -/
  srcPath : Array System.FilePath := #[]
  /-- The modules whose build products `setup-file` names (`importArts`) somewhere else than the
  search path surely leads to, each with Lake's two groups of files (`[[olean, olean.server?,
  olean.private?], [ir.sig, ir?]]`). There are two kinds:

  * a module that Lake takes from its artifact cache: the files are in the cache, named by their
    content, and the build folder holds only its `.ilean`;
  * a module of which two build folders hold an `.olean`, or whose package the search path finds in
    another folder first (`SetupResult.exact`). Lake leaves the old file when a module moves to
    another package.

  The engines import such a module from these files (`Lean.importModules`'s `arts`), as the server
  of Lean does, and import every other module by the search path, which leads to the files that
  Lake names. -/
  importArts : Array (String × Array (Array System.FilePath)) := #[]
  /-- When Lake gave no answer: the modules that it would build again (`lakeUnbuilt`). Lake does not
  name the modules that import one of them. -/
  outOfDate : Array String := #[]
  /-- When Lake gave no answer: the modules whose imports it could not read (`lakeUnread`). -/
  unread : Array String := #[]
  /-- Modules that Lake actually checked at their ordinary search-path locations, without those of
  `importArts`. An unlisted module found beside one of them need not be current. -/
  pathModules : Array (String × System.FilePath) := #[]
  deriving Repr, Inhabited, BEq

/-- True if a later opening of the file can start with this answer, without a question to Lake.

A search path holds for each build, because Lake writes a module that it builds to the same place.
The files of Lake's artifact cache (`importArts`) are those of one build. Each is named by its
content, so the next build of the module names others and leaves these as they are. An engine that
starts with them imports the earlier build, and no file that it read ever changes. -/
def SetupResult.keeps (r : SetupResult) : Bool := r.importArts.isEmpty

/-- `r` for engines whose search path has the folders `dirs`, which include those of `r`. A module
of `pathModules` goes to `importArts`, with its files of `named`, when an import by the search path
could read another file: another folder comes first for its package, or holds an `.olean` of the
module too. -/
def SetupResult.exact (r : SetupResult) (dirs : Array System.FilePath)
    (named : Array (String × Array (Array System.FilePath))) : IO SetupResult := do
  let finder ← Engine.SrcPath.Finder.of dirs
  let mut arts := r.importArts
  let mut paths := #[]
  for (m, olean) in r.pathModules do
    let mod := m.toName
    let dir := Engine.SrcPath.oleanRoot mod olean
    if (← finder.leads mod dir) && !(← finder.another mod dir) then paths := paths.push (m, olean)
    else arts := arts.push (m, ((named.find? (·.1 == m)).map (·.2)).getD #[#[olean]])
  return { r with importArts := arts, pathModules := paths }

/-- True if the search path `dirs` leads to each file of `r.pathModules`. -/
def SetupResult.ledBy (r : SetupResult) (dirs : Array System.FilePath) : IO Bool := do
  let finder ← Engine.SrcPath.Finder.of dirs
  r.pathModules.allM fun (m, olean) =>
    finder.leads m.toName (Engine.SrcPath.oleanRoot m.toName olean)

-- The `.olean` that the answer names for each module.
private def SetupResult.named (r : SetupResult) : Std.HashMap Lean.Name System.FilePath := Id.run do
  let mut named : Std.HashMap Lean.Name System.FilePath := {}
  for (m, olean) in r.pathModules do named := named.insert m.toName olean
  for (m, groups) in r.importArts do
    if let some olean := groups[0]?.bind (·[0]?) then named := named.insert m.toName olean
  return named

/-- True if `r` names each module that `part` names, with the same `.olean`. -/
def SetupResult.agrees (r part : SetupResult) : IO Bool := do
  let all := r.named
  part.named.toArray.allM fun (m, olean) => do
    let some file := all[m]? | return false
    return file == olean ||
      (← Ideil.Rt.IO.physicalPath file) == (← Ideil.Rt.IO.physicalPath olean)

/-- Why the answer does not account for each module of `loaded`, or `none` when it does. It accounts
for a module that it names when the file it names is the one that was loaded, by its physical path.
Lake says nothing about a module that it does not name. It can be one that no library has any more,
whose old compiled file is still in a folder of the search path. Only a module that came from the
libraries of the app needs no name. When Lake names it, it is a module of the project.

The other direction counts too: a module that Lake names and that the import did not load from a
file outside the toolchain. It has the name of one of the toolchain (`Lake`, for example), and the
engine took that one, because the module of the project was not built then. -/
def SetupResult.unaccounted? (r : SetupResult) (loaded : Engine.LoadedModules) :
    IO (Option String) := do
  let named := r.named
  let finder ← Engine.SrcPath.Finder.of #[]
  let missing (m : String) : String :=
    s!"Lake does not name the imported module {m}, so its compiled file can be an old one"
  let other (m : String) (file olean : System.FilePath) : String :=
    s!"the module {m} was imported from {file}, and Lake names {olean}"
  for (folder, modules) in loaded.folders do
    let folder ← finder.physical folder
    for m in modules do
      let some olean := named[m.toName]? | return some (missing m)
      if Engine.SrcPath.atModulePath m.toName olean then
        if (← finder.physical (Engine.SrcPath.oleanRoot m.toName olean)) == folder then continue
      let file := Lean.modToFilePath folder m.toName "olean"
      unless (← Ideil.Rt.IO.physicalPath olean) == (← Ideil.Rt.IO.physicalPath file) do
        return some (other m file olean)
  for (m, file) in loaded.files do
    let some olean := named[m.toName]? | return some (missing m)
    unless (← Ideil.Rt.IO.physicalPath olean) == (← Ideil.Rt.IO.physicalPath file) do
      return some (other m file olean)
  for (m, file) in loaded.app do
    let some olean := named[m.toName]? | continue
    unless (← Ideil.Rt.IO.physicalPath olean) == (← Ideil.Rt.IO.physicalPath file) do
      return some (other m file olean)
  unless loaded.imported do return none
  let all : Std.HashSet String := (loaded.files ++ loaded.app).foldl (·.insert ·.1)
    (loaded.folders.foldl (fun s (_, ms) => s.insertMany ms) {})
  for (m, olean) in named do
    unless all.contains (toString m) do
      return some s!"the module {m} was not imported from {olean}, which Lake names"
  return none

/-- True if each `.olean` that the answer leads to is there. A build with the cache on, for example
in a terminal whose environment turns it on, can take a module from the cache and remove its files
from the build folder. Lake puts them back when it is asked. -/
def SetupResult.filesThere (r : SetupResult) : IO Bool :=
  r.pathModules.allM (Ideil.Rt.IO.fileExists ·.2)

/-- How often (ms) a Lake lookup that runs asks again if its permit is still valid. -/
def trustRecheckMs : Nat := 250

/-- How a subprocess with a deadline ended (`runWithTimeout`). The three are never folded into
one: a caller says which of them happened. -/
inductive RunEnd where
  /-- It exited: the exit code, its standard output and its standard error. -/
  | exited (code : UInt32) (out err : String)
  /-- It still ran at the deadline, and IDEiL killed it. -/
  | timedOut
  /-- A refusal stopped the lookup. A running child loses its permit and IDEiL kills it.
  A queued request can also find that the project needs dependencies. -/
  | stopped (why : String)
  deriving Repr, Inhabited, BEq

/-- Runs a subprocess with a deadline, and tells how it ended (`RunEnd`). It starts through
`Ideil.Rt.Permit.spawn`. `p` is the proof that the code of the workspace can run (Lake elaborates
its lakefile). Each Lake lookup of this module takes this proof.

When the child runs, IDEiL asks `p` every `trustRecheckMs` if it is still valid
(`Ideil.Rt.Permit.stillHeld`). A permit of the trust decision ends when workspace trust is taken
back. A permit of the invocation of the engine program itself does not end, unless it was made to
end with the wait for its answer (`Ideil.Rt.Permit.withEnd`). When the permit is not valid, and at
the deadline, IDEiL kills the child and all that it started (`Ideil.Rt.IO.killTree`). The child also
ends with this process, however that ends (`Ideil.Rt.IO.SpawnArgs.ownGroup`): an engine's worker
that asks Lake is killed when its file is closed or trust is taken back. `input?` is what the child
can read from its standard input. -/
def runWithTimeout {e : Ideil.Rt.Permit.For} (p : Ideil.Rt.Permit e)
    (cfg : Ideil.Rt.IO.SpawnArgs) (timeoutMs : Nat) (input? : Option String := none) :
    IO RunEnd := do
  let stdin := if input?.isSome then .piped else .null
  let c ← p.spawn { cfg with stdin, stdout := .piped, stderr := .piped, ownGroup := true }
  if let (some input, some to) := (input?, c.stdin?) then
    -- (beside the wait: a child that does not read must not hold the lookup)
    discard <| IO.asTask (prio := .dedicated) do
      try to.writeAll input.toUTF8 finally to.close
  let outT ← Ideil.Rt.IO.drainTask c.stdout?
  let errT ← Ideil.Rt.IO.drainTask c.stderr?
  let t0 ← Ideil.Rt.IO.monoMs
  let mut code? : Option UInt32 := none
  let mut cut : RunEnd := .timedOut
  let mut asked := t0
  repeat
    if let some s ← c.tryWait then
      code? := some s
      break
    let now ← Ideil.Rt.IO.monoMs
    if now ≥ t0 + timeoutMs then break
    -- the permit no longer stands (Stop Trusting since the start): the lookup ends now
    if now ≥ asked + trustRecheckMs then
      asked := now
      if let some why ← p.stillHeld then
        cut := .stopped why
        break
    IO.sleep 20
  let some code := code?
    | try Ideil.Rt.IO.killTree c.pid.toNat catch _ => pure ()
      try discard c.wait catch _ => pure ()
      return cut
  let out := match ← IO.wait outT with | .ok s => s | .error _ => ""
  let err := match ← IO.wait errT with | .ok s => s | .error _ => ""
  return .exited code out err

-- The files that Lake names for each module of `SetupResult.pathModules`, in its two groups.
private abbrev Named := Array (String × Array (Array System.FilePath))

-- The answer of `parseSetupFile`, and the files of its modules.
private def parseSetup (out : String) : Except String (SetupResult × Named) := do
  -- Lake may print log lines before the JSON object
  let jsonLine := ((out.splitOn "\n").filter (·.startsWith "{")).getLastD ""
  let j ← JsonCap.parse jsonLine
  let mut roots : Array System.FilePath := #[]
  let mut displaced : Array (String × Array (Array System.FilePath)) := #[]
  let mut pathModules := #[]
  let mut named := #[]
  let add (roots : Array System.FilePath) (p : System.FilePath) :=
    if roots.contains p then roots else roots.push p
  let strs (fs : Array Json) : Array System.FilePath :=
    fs.filterMap fun | .str s => some s | _ => none
  if let .ok (.obj arts) := j.getObjVal? "importArts" then
    for ⟨mod, v⟩ in arts.toArray do
      let name := mod.toName
      let groups : Array (Array System.FilePath) := match v with
        | .arr gs => gs.map fun | .arr fs => strs fs | f => strs #[f]
        | _ => #[]
      for f in groups.flatten do
        if f.toString.endsWith ".olean" then
          if Engine.SrcPath.atModulePath name f then
            roots := add roots (Engine.SrcPath.oleanRoot name f)
            pathModules := pathModules.push (mod, f)
            named := named.push (mod, groups)
          else displaced := displaced.push (mod, groups)
  if let .ok paths := j.getObjVal? "paths" then
    if let .ok (.arr ps) := paths.getObjVal? "oleanPath" then
      for p in ps do
        if let .str s := p then roots := add roots s
  let dynlibs : Array System.FilePath := match j.getObjVal? "dynlibs" with
    | .ok (.arr ds) => ds.filterMap fun | .str s => some s | _ => none
    | _ => #[]
  -- `{"path": "<lib>"}` objects (a bare string is taken too)
  let plugins : Array System.FilePath := match j.getObjVal? "plugins" with
    | .ok (.arr ps) => ps.filterMap fun
      | .str s => some s
      | p => (p.getObjValAs? String "path").toOption.map (·: String → System.FilePath)
    | _ => #[]
  let options ← match j.getObjVal? "options" with
    | .ok o => do
      let _ ← fromJson? (α := Lean.LeanOptions) o
      pure o.compress
    | .error _ => pure "{}"
  return ({ searchPath := roots, dynlibs, plugins, options, source := "setup-file",
            importArts := displaced, pathModules }, named)

/-- Parses `lake setup-file` JSON (the shape of Lake 5). It also accepts the older `paths.oleanPath`
shape. The search path is the set of roots of the `.olean` files of `importArts` that are at their
module's path (`Engine.SrcPath.atModulePath`); a module whose `.olean` is elsewhere (Lake's artifact
cache) is kept with its files (`SetupResult.importArts`) and gives no root. -/
def parseSetupFile (out : String) : Except String SetupResult := (·.1) <$> parseSetup out

private def lastLines (s : String) (n : Nat := 3) : String :=
  let ls := (s.splitOn "\n").filter (!·.trimAscii.isEmpty)
  "; ".intercalate (ls.drop (ls.length - n))

/-- The search-path entries of a value in the style of `PATH` (`:`-separated, with empty entries
dropped). -/
def splitPathList (v : String) : Array System.FilePath :=
  ((v.splitOn System.SearchPath.separator.toString).filter (!·.isEmpty)).toArray.map
    (·: String → System.FilePath)

/-- `LEAN_PATH` and `LEAN_SRC_PATH` from the output of `printenv` without arguments (one
`NAME=value` on each line). Lake adds the library of its own toolchain to `LEAN_PATH`. This library
(`LEAN_SYSROOT`) and `sysLib` (the `lib/lean` of IDEiL's toolchain) are not in the result: each
engine finds the core modules in the toolchain that it runs, also in a project on another one. Lake
names the library by its physical path, also when a link leads to the toolchain, so both spellings
are left out. A build folder of the project that is a link into the toolchain has a third one, and
stays. The result is `none` when the output has no `LEAN_PATH` line. -/
def parseEnvDump (out : String) (sysLib : System.FilePath) :
    IO (Option (Array System.FilePath × Array System.FilePath)) := do
  let lines := out.splitOn "\n"
  let val (k : String) : Option String :=
    (lines.find? (·.startsWith (k ++ "="))).map fun l => (l.drop (k.length + 1)).toString
  match val "LEAN_PATH" with
  | none => return none
  | some lp =>
    let lakeLib? : Option System.FilePath :=
      (val "LEAN_SYSROOT").map fun (d : System.FilePath) => d / "lib" / "lean"
    let libs := #[sysLib] ++ lakeLib?.toArray
    let libs := libs ++ (← libs.mapM Ideil.Rt.IO.physicalPath)
    return some ((splitPathList lp).filter (!libs.contains ·),
      ((val "LEAN_SRC_PATH").map splitPathList).getD #[])

/-- The threads that the lookups of Lake run with (`LEAN_NUM_THREADS`), unless the user set that
variable. With one thread for each core, the up-to-date check of Lake on a large import graph
sometimes uses most of its time in the kernel. An example is the graph of Mathlib. For `setup-file`,
this was up to 42 s of system time for 1.5 s of user time, on 24 cores. Four threads keep its wall
time, and limit the rest. -/
def lookupThreads : Nat := 4

/-- The environment overrides of the lookup's Lake runs: `LEAN_NUM_THREADS` = `lookupThreads`
when the variable is not set. -/
def lookupEnv : IO (Array (String × Option String)) := do
  if (← IO.getEnv "LEAN_NUM_THREADS").isSome then return #[]
  return #[("LEAN_NUM_THREADS", some (toString lookupThreads))]

/-- The environment of a Lake run of the lookups with the `lake` at `lake`. It is the environment of
its toolchain (`toolchainEnvFor`: nothing inherited sends it to a different Lean), and
`lookupEnv`. -/
def lakeRunEnv (lake : System.FilePath) : IO (Array (String × Option String)) :=
  return toolchainEnvFor lake ++ (← lookupEnv)

/-- The directory name Lake gives a manifest package: the manifest stores
the package's `Name` escaped (`«verso-slides»`), Lake clones it to `packagesDir / name.toString
(escape := false)` (`verso-slides`). A name that does not parse as a `Name` is kept as written. -/
def lakePackageDirName (name : String) : String :=
  match name.toName with
  | .anonymous => name
  | n => n.toString (escape := false)

/-- The name that tells the package `name` of a manifest from others: what Lean reads it as, and the
text as one component when Lean reads no name in it. -/
private def nameKey (name : String) : Lean.Name :=
  match name.toName with
  | .anonymous => .str .anonymous name
  | n => n

/-- The directory candidates of one manifest entry. The first is that of Lake: `dir` when the entry
has one and is not of the type `git`, else `packagesDir / <unescaped name> / subDir?`. Then comes
the name as written. For a path package that Lake copies (`copy`), the first is the copy under
`packagesDir`, and then comes `dir`. The result is `none` for an entry that the check does not
understand (no name and no `dir`). -/
def manifestEntryDirs (root pkgDir : System.FilePath) (p : Json) : Option (Array System.FilePath) :=
  let abs (p : System.FilePath) : System.FilePath := if p.isAbsolute then p else root / p
  let sub (b : System.FilePath) : System.FilePath :=
    match (p.getObjValAs? String "subDir" <|> p.getObjValAs? String "subDir?").toOption with
    | some sd => b / sd
    | none => b
  let copied := (p.getObjValAs? Bool "copy").toOption == some true
  let dir := if (p.getObjValAs? String "type").toOption == some "git" then none
    else (p.getObjValAs? String "dir").toOption
  match dir, (p.getObjValAs? String "name").toOption with
  | some d, some n =>
    some (if copied then #[abs (pkgDir / lakePackageDirName n), abs d] else #[abs d])
  | some d, none => some #[abs d]
  | none, some n =>
    let lk := lakePackageDirName n
    some (if lk == n then #[sub (abs (pkgDir / n))]
      else #[sub (abs (pkgDir / lk)), sub (abs (pkgDir / n))])
  | none, none => none

/-- One package of a workspace, from an entry of its `lake-manifest.json` or of its package
overrides. -/
structure PackageEntry where
  /-- The name without escapes (`lakePackageDirName`). It is empty for an entry without a name. -/
  name : String
  /-- The directory candidates, that of Lake first (`manifestEntryDirs`). -/
  dirs : Array System.FilePath
  /-- Lake downloads the package when its directory is missing: it is not a path package. -/
  fetched : Bool
  /-- The entry is one of the package overrides (`overridesFile`). -/
  override : Bool := false
  /-- The name as Lake reads it, which tells two packages apart: `«a.b»` is one component and not
  `a.b`, while `«a-b»` is `a-b`. It is `.anonymous` for an entry without a name. -/
  lakeName : Lean.Name := .anonymous
  /-- The lakefile of the package, under its folder, when the entry names one. -/
  configFile? : Option String := none
  deriving Repr, Inhabited, BEq

/-- **The packages that Lake uses** in the workspace at `root`, from the texts of its
`lake-manifest.json` and of its package overrides (`overridesFile`, `""` without them).

An override takes the place of the entry of the manifest with the same name, whichever package
requires it. One with a new name is added. The last of two overrides with one name counts. The
folder of an override is relative to `root` too, and the packages directory of a Git package is that
of the manifest (`packagesDir`, by default `.lake/packages`). A text that is not JSON has no
entries. -/
def manifestEntries (root : System.FilePath) (manifest : String) (overrides : String := "") :
    Array PackageEntry := Id.run do
  let read (text : String) : Json := (JsonCap.parse text).toOption.getD .null
  let manifest := read manifest
  let pkgDir : System.FilePath := match manifest.getObjValAs? String "packagesDir" with
    | .ok d => d | .error _ => ".lake/packages"
  let entries (j : Json) (override : Bool) : Array PackageEntry :=
    match j.getObjVal? "packages" with
    | .ok (.arr ps) => ps.filterMap fun p =>
      -- (before version 0.7.0 the entry is the one field `path` or `git` of an object)
      let p := ["path", "git"].findSome? (fun k => match p.getObjVal? k with
        | .ok (.obj o) => some (.obj o)
        | _ => none) |>.getD p
      let name := (p.getObjValAs? String "name").toOption.map lakePackageDirName
      (manifestEntryDirs root pkgDir p).map fun dirs =>
        { name := name.getD "", dirs, override,
          lakeName := (p.getObjValAs? String "name").toOption.map nameKey |>.getD .anonymous,
          configFile? := (p.getObjValAs? String "configFile").toOption,
          fetched := match (p.getObjValAs? String "type").toOption with
            | some kind => kind != "path"
            | none => (p.getObjValAs? String "dir").toOption.isNone }
    | _ => #[]
  let mut seen : Std.HashSet Lean.Name := {}
  let mut out := #[]
  -- (from the last override on: an earlier one with the same name does not count)
  for e in (entries (read overrides) true).reverse do
    if !seen.contains e.lakeName then
      out := out.push e
      unless e.lakeName.isAnonymous do seen := seen.insert e.lakeName
  return out.reverse ++ (entries manifest false).filter (!seen.contains ·.lakeName)

/-- The package directories of the workspace at `root`, from the texts of `lake-manifest.json` and
of the package overrides (`manifestEntries`). For a remote package, it is `packagesDir`/name, with
its `subDir`. For a path package, it is `dir`. This is the directory that Lake uses (the unescaped
name). -/
def manifestPackageDirs (root : System.FilePath) (manifest : String) (overrides : String := "") :
    Array System.FilePath :=
  (manifestEntries root manifest overrides).filterMap (·.dirs[0]?)

/-! ## The engine's workspace, and no implicit fetch -/

/-- The local directories a lakefile `require`s: `require x from "dir"` (Lean) or
`path = "dir"` (TOML), relative to `root` (a manifest not written yet still names them here). -/
def lakefilePathRequires (root : System.FilePath) (text : String) :
    Array System.FilePath := Id.run do
  let mut out : Array System.FilePath := #[]
  for l in text.splitOn "\n" do
    let l := l.trimAscii.toString
    let rest? : Option String :=
      if l.startsWith "require " then
        match l.splitOn "from \"" with
        | _ :: r :: _ => some r
        | _ => none
      else if l.startsWith "path" && (l.drop 4).trimAscii.toString.startsWith "=" then
        match l.splitOn "\"" with
        | _ :: r :: _ => some (r ++ "\"")
        | _ => none
      else none
    if let some r := rest? then
      let d := (r.takeWhile (· != '"')).toString
      if !d.isEmpty then
        let dp : System.FilePath := d
        out := out.push (if dp.isAbsolute then dp else root / dp)
  return out

/-- `includesPackage` reads at most this many bytes of a `lake-manifest.json`, because it runs
before the folder is trusted. There, a larger manifest counts as none. It is also the limit for a
file of package overrides (`readOverrides`). -/
def manifestProbeBytes : Nat := 1024 * 1024

/-- The physical path of the folder in which the workspace `ws` has its fetched packages, by the
text `manifest` of its manifest: its `packagesDir`, else `.lake/packages`. The folder is outside
the workspace when a symbolic link leads out of it. -/
def packagesFolder (ws : Workspace) (manifest : String) : IO System.FilePath :=
  let dir : System.FilePath :=
    match JsonCap.parse manifest >>= (·.getObjValAs? String "packagesDir") with
    | .ok d => d | .error _ => ".lake/packages"
  Ideil.Rt.IO.physicalPath (ws.root / dir)

/-- Lake's file of **package overrides** for the workspace at `root`,
`.lake/package-overrides.json`. It has entries of the form of a manifest, and each says where Lake
takes one package from, in place of what the manifest says (`manifestEntries`). Lake reads only that
of the workspace itself, not that of a dependency. -/
def overridesFile (root : System.FilePath) : System.FilePath :=
  root / ".lake" / "package-overrides.json"

/-- The text of the package overrides of the workspace at `root`, or why Lake is not run with them.
The result is `""` without the file. As Lake does, the function follows a symbolic link. It reads
only a regular file of at most `manifestProbeBytes` that is a JSON object. For any other file, IDEiL
cannot know which folders Lake would use, or if it would download a package. Thus no Lake runs for
the workspace then, and the reason is shown (`lakeRequestProblem?`). -/
def readOverrides (root : System.FilePath) : IO (Except String String) := do
  let file := overridesFile root
  let refuse (why : String) : IO (Except String String) :=
    return .error s!"cannot use Lake's package overrides: {file} {why}"
  match ← Ideil.Rt.IO.readUser file manifestProbeBytes with
  | .absent => return .ok ""
  | .refused (.tooLarge ..) => refuse s!"is over {Ideil.Rt.IO.sizeText manifestProbeBytes}"
  | .refused r =>
    -- (a link that leads to nothing is no file for Lake)
    if !(← Ideil.Rt.IO.fileExists file) then return .ok "" else refuse r.text
  | .ok bytes _ =>
    match JsonCap.parseBytes bytes with
    | .ok (.obj _) => return .ok (Ideil.Rt.IO.decodeLossy bytes)
    | .ok _ => refuse "holds no JSON object"
    | .error why => refuse s!"does not read as JSON ({why})"

/-- The directories of the packages that Lake uses in the workspace at `root`, as its manifest and
its package overrides say (`manifestPackageDirs`). A file that cannot be read has no entries. -/
def packageDirs (root : System.FilePath) : IO (Array System.FilePath) := do
  let manifest ← try Ideil.Rt.IO.readFile (root / "lake-manifest.json") catch _ => pure ""
  return manifestPackageDirs root manifest ((← readOverrides root).toOption.getD "")

/-- True if the workspace `outer` already includes the package `inner`. That is, the folder of
`inner` is that of a package of its manifest or of a path package of its lakefile, or it is under
its `packagesDir` (`packagesFolder`). When the package overrides of `outer` name the package, their
folder counts, and not the one that the manifest or the lakefile names. The folders are compared by
their physical paths (`Ideil.Rt.IO.physicalPath`), whatever the spelling in the files, and also when
a symbolic link of `outer` leads to a folder outside it. IDEiL reads the three files with
`Ideil.Rt.IO.readControl` (bounded, never a FIFO or a link). -/
def includesPackage (outer inner : Workspace) : IO Bool := do
  let manifest ← Ideil.Rt.IO.readControlText outer.manifest manifestProbeBytes
  -- the packages directory only (`.lake/packages`), not all of `.lake` (build output, test copies)
  let packages ← packagesFolder outer manifest
  if Ideil.Core.Path.within packages.toString inner.realRoot.toString then return true
  let overrides ← Ideil.Rt.IO.readControlText (overridesFile outer.root) manifestProbeBytes
  let entries := manifestEntries outer.root manifest overrides
  let dirs ← match entries.find? fun e => e.override && e.name == lakePackageDirName inner.name with
    -- (the lakefile can still name the folder that this one replaces)
    | some e => pure (e.dirs.extract 0 1)
    | none => do
      let lakefile ←
        Ideil.Rt.IO.readControlText outer.lakefile lakefileProbeBytes (truncate := true)
      pure (entries.filterMap (·.dirs[0]?) ++ lakefilePathRequires outer.root lakefile)
  dirs.anyM fun d => return (← Ideil.Rt.IO.physicalPath d) == inner.realRoot

/-- The Lake workspace that the engine (and `lake build`) uses for `file`. It is the nearest
enclosing workspace (`find?`). An enclosing workspace replaces it, as long as that one includes it
(`includesPackage`). Examples are a path dependency such as `Noperthedron/` of Noperthedron, or a
package under its `.lake/packages`.

This is the workspace that `lake env` and the Lean server use from the root. Thus IDEiL never
resolves the manifest of the nested package itself (no second `.lake/packages`). A nested project
that the enclosing one does not include keeps its own workspace.

The enclosing workspace is looked for first on the path to `file` as it is spelled, and then on the
physical path of the package (`Workspace.realRoot`). In each case it is the nearest one, and it
counts only when it includes the package. Thus a package that a project reaches by a symbolic link
(a shared packages folder, a path dependency) has the settings of that project, and a package in the
folder of its project has them by each path that leads to it.

With `toolchain := false`, IDEiL does not look for the toolchain of the workspace found (`find?`).
This is for callers that use only the root (the trust check). -/
partial def engineWorkspace? (file : System.FilePath) (toolchain : Bool := true) :
    IO (Option Workspace) := do
  let some ws ← (try find? file toolchain catch _ => pure none) | return none
  let start ← folderOf file
  -- the nearest workspace on the spelled path from `dir` upwards that is not at `inner`
  let rec onPath? (dir inner : System.FilePath) : IO (Option Workspace) := do
    let some (d, lf) ← lakeFolder? dir | return none
    let real ← Ideil.Rt.IO.physicalPath d
    if real != inner then return some (← workspaceAt d real lf (toolchain := false))
    let some above := d.parent | return none
    if above == d then return none else onPath? above inner
  -- `dir?`: where the spelled path goes on above the workspaces found on it
  let rec up (ws : Workspace) (dir? : Option System.FilePath) (fuel : Nat) : IO Workspace := do
    if fuel == 0 then return ws
    let spelled? ← dir?.bindM (onPath? · ws.realRoot)
    if let some outer := spelled? then
      if ← includesPackage outer ws then return ← up outer outer.root.parent (fuel - 1)
    let some parent := ws.realRoot.parent | return ws
    if parent == ws.realRoot then return ws
    let some (real, lf) ← lakeFolder? parent | return ws
    if spelled?.any (·.realRoot == real) then return ws
    let outer ← workspaceAt (← spelledIn start real) real lf (toolchain := false)
    if ← includesPackage outer ws then up outer dir? (fuel - 1) else return ws
  -- (a path without a link is its physical path, and is looked at once)
  let top ← up ws (if (← Ideil.Rt.IO.physicalPath start) == start then none else some start) 16
  if top.realRoot == ws.realRoot then return some ws
  -- the enclosing workspace was found without its toolchain
  unless toolchain do return some top
  let (toolchain?, origin) ← toolchainAt top.realRoot
  return some { top with toolchain?, origin }

/-- The words of the lakefiles in the folders `dirs`: their longest parts without a blank, a quote
or a bracket. The name of a package that one of them requires is such a word. -/
def lakefileWords (dirs : Array System.FilePath) : IO (Std.HashSet String) := do
  let mut words := {}
  for d in dirs do
    for f in [d / "lakefile.lean", d / "lakefile.toml"] do
      let text ← Ideil.Rt.IO.readControlText f lakefileProbeBytes (truncate := true)
      for w in text.splitToList fun c => c.isWhitespace || "\"'«»()[]{},;@/".contains c do
        words := words.insert w
  return words

/-- The dependencies that Lake must download before it can answer for `ws`. These are the packages
of the manifest whose directory is missing. They also include `lake-manifest.json` itself when the
lakefile has a `require` but Lake did not write a manifest yet. An empty result means that Lake
can run offline (`setup-file`, `env`).

A package that the overrides move counts with its new place. It is missing only when Lake would
download it there: Lake itself says that the folder of a path package does not exist. An override
for a package that the manifest does not name counts when a lakefile names the package. When the
overrides cannot be read, the result is empty, because no Lake runs then (`lakeRequestProblem?`). -/
def missingDeps (ws : Workspace) : IO (Array String) := do
  let manifest? ← try some <$> Ideil.Rt.IO.readFile ws.manifest catch _ => pure none
  match manifest? with
  | none =>
    let lakefile ← try Ideil.Rt.IO.readFile ws.lakefile catch _ => pure ""
    let reqs := (lakefile.splitOn "\n").any fun l =>
      let l := l.trimAscii.toString
      l.startsWith "require " || l.startsWith "[[require]]"
    return if reqs then #["lake-manifest.json"] else #[]
  | some m =>
    let .ok overrides ← readOverrides ws.root | return #[]
    let known : Std.HashSet String := .ofArray ((manifestEntries ws.root m).map (·.name))
    -- missing only when no candidate directory exists (Lake's unescaped name, or the
    -- name as written); an entry the check does not understand never blocks the engine
    let absent ← (manifestEntries ws.root m overrides).filterM fun e =>
      return (e.fetched || !e.override) && !(← e.dirs.anyM Ideil.Rt.IO.isDir)
    let isNew (e : PackageEntry) : Bool := e.override && !known.contains e.name
    let words ← if absent.any isNew
      then lakefileWords (#[ws.root] ++ manifestPackageDirs ws.root m overrides) else pure {}
    return absent.filterMap fun e =>
      if isNew e && !words.contains e.name then none
      else e.dirs[0]?.map fun d => d.fileName.getD d.toString

/-- The message for `missingDeps` (the "not built" message path): nothing is fetched implicitly. -/
def missingDepsMessage (ws : Workspace) (miss : Array String) : String :=
  let shown := ", ".intercalate (miss.toList.take 3) ++
    (if miss.size > 3 then s!", +{miss.size - 3}" else "")
  s!"dependencies not downloaded in {ws.root.fileName.getD ws.root.toString} ({shown}): \
    Build (F7) fetches them"

/-- The `lake` that the lookups run instead of that of the workspace toolchain (`none`: the
`bin/lake` of the toolchain). Only tests set it, to put a stand-in there that logs. -/
builtin_initialize lakeOverride : IO.Ref (Option System.FilePath) ← IO.mkRef none

/-- The `lake` that answers for `ws`: `lakeOverride`, else that of the workspace toolchain
(`binDir`, never the default channel of elan). Throws the message of `Workspace.toolchainProblem?`
when the toolchain of the workspace cannot be used. Lake never runs under a toolchain other than
that of the project, because it rebuilds the project, and its packages, with that Lean. -/
def lakeFor (ws : Workspace) : IO System.FilePath := do
  if let some why ← ws.toolchainProblem? then throw (IO.userError why)
  if let some l ← lakeOverride.get then return l
  return (← binDir (some ws)) / "lake"

/-- Why a request selected for `ws` and executable `lake` can no longer run or supply an
answer. Re-read the project, including elan's choice when the project has no pin. Its folder must
still lead to the same physical path, and its package overrides must be readable (`readOverrides`).
Check the permission to run last, after the file lookups. -/
def lakeRequestProblem? {e : Ideil.Rt.Permit.For} (p : Ideil.Rt.Permit e)
    (ws : Workspace) (lake : System.FilePath) (build : Bool := false) :
    IO (Option String) := do
  try
    let changed := some s!"Lake project changed in {ws.root}"
    let some now ← find? ws.root | return changed
    if now.root != ws.root || now.lakefile != ws.lakefile ||
        now.realRoot != (← Ideil.Rt.IO.physicalPath ws.realRoot) then return changed
    if let some why ← now.toolchainProblem? then return some why
    let exe ← if build then pure ((← binDir (some now)) / "lake") else lakeFor now
    if now.toolchain? != ws.toolchain? || now.origin != ws.origin || exe != lake then
      return some s!"project toolchain changed in {ws.root} to {now.toolchain?.getD ""}"
    if let .error why ← readOverrides ws.root then return some why
    p.stillHeld
  catch err => return some (toString err)

/-- Try to start a Lake command. The result is the action to run when it ends, or `none` if
another command can still be writing the first manifest. On macOS the lock is always on the
workspace directory, even when it cannot be listed or a save replaces the lakefile. Only
background tasks set `probe` to read a manifest during a build. Set `snapshot` if the caller
needs the final newline of the write for an exact comparison of the file. -/
def tryLakeStart (ws : Workspace) (probe : Bool := false) (snapshot : Bool := false) :
    IO (Option (IO Unit)) := do
  let dir := ws.root / "."
  let release? ← if System.Platform.isOSX then do
      -- Darwin open(2), kind 6: O_SEARCH | O_EXLOCK | O_NONBLOCK. A search-only descriptor
      -- holds the same lock as a readable one. Closing it releases the lock.
      let fd ← Ideil.Rt.IO.sysOpen dir.toString 6
      if fd == UInt64.ofNat (2 ^ 64 - 1) then pure none
      else pure (some (Ideil.Rt.IO.Fd.close ⟨fd⟩))
    else do
      let h ← try IO.FS.Handle.mk dir .read catch err =>
        let .permissionDenied .. := err | throw err
        let fd ← Ideil.Rt.IO.Fd.openUser ws.lakefile
        try
          unless (← fd.stat).kind == .file do throw err
          IO.FS.Handle.mk s!"/dev/fd/{fd.fd}" .read
        finally fd.close
      if ← h.tryLock then pure (some h.unlock) else pure none
  if let some release := release? then
    if !(← Ideil.Rt.IO.fileExists ws.manifest) then return some release
    release
    return some (pure ())
  -- A first build can keep running long after it wrote the manifest. A complete object
  -- lets other commands through. Lake itself decides whether the contents are valid.
  unless probe do return none
  if let .ok bytes ← Ideil.Rt.IO.readControl ws.manifest manifestProbeBytes then
    if snapshot && bytes[bytes.size - 1]? != some 10 then return none
    if let .ok (.obj _) := JsonCap.parseBytes bytes then return some (pure ())
  return none

/-- The `.lake/build/lib/lean` of every package that Lake uses (`packageDirs`) and of the workspace,
those that exist, in the order of Lake's `LEAN_PATH`: the last package first, the workspace last. -/
def projectLibDirs (ws : Workspace) : IO (Array System.FilePath) := do
  let lib (d : System.FilePath) : System.FilePath := d / ".lake" / "build" / "lib" / "lean"
  let cands := (← packageDirs ws.root).reverse.map lib ++ #[lib ws.root]
  cands.filterM fun d => Ideil.Rt.IO.isDir d

/-- `ps` followed by the entries of `extra` it does not contain yet. -/
def appendNew (ps extra : Array System.FilePath) : Array System.FilePath :=
  extra.foldl (init := ps) fun acc p => if acc.contains p then acc else acc.push p

/-- **The search path of a project**, the only place that makes one: Lake's `LEAN_PATH` when it is
known (`lake`), then the folders of the files that Lake names (`roots`), those of `libs`
(`projectLibDirs`) in the order of `libs`. The order decides for a module that Lake did not name.
A module that Lake names is imported from the file that it names (`SetupResult.exact`). -/
def searchPathOf (lake roots libs : Array System.FilePath) : Array System.FilePath :=
  appendNew (appendNew lake (roots.filter (!libs.contains ·))) libs

/-! ## Running Lake -/

/-- The warning when `setup-file` reports imports that are not built (its exit code 3) and the
module cannot be named. -/
def notBuiltWarning : String := "imports not built: run build (F7)"

/-- The warning for imports that are not built, which names module `m?` (`firstUnbuilt?`). It gives
Build (F7) when `lake build` builds the module (`inDefault? = some true`). It gives
`lake build <m>` when the module is outside the default target, or when that is not known.
`private?` is given when the stock Lake, which both of these run, cannot bring the imports up to
date: it is then the command for a shell that does, or why there is none. -/
def notBuiltMessage (m? : Option String) (inDefault? : Option Bool)
    (private? : Option (Except String String) := none) : String :=
  let named := match m? with
    | some m => s!"imports not built: {m}; "
    | none => "imports not built: "
  match private?, m?, inDefault? with
  | some (.ok command), _, _ => s!"{named}run in a terminal: {command}"
  | some (.error why), _, _ => named ++ why
  | none, none, _ => notBuiltWarning
  | none, some m, inDefault? =>
    -- (Lake names a job of one facet `M:c.o`. `lake build` takes it as `+M:c.o` when `M` is a
    -- module. The facets that a library has are asked for as they are named.)
    let ofModule := match m.splitOn ":" with
      | [_, facet] => !["static", "static.export", "shared"].contains facet
      | _ => false
    if ofModule then named ++ s!"run lake build +{m}" else
    match inDefault? with
    | some true => named ++ "run build (F7)"
    | some false => s!"imports not built: {m} is outside the default target; run lake build {m}"
    | none => named ++ s!"run lake build {m}"

/-- True if `bin` is the program folder of an installed app, `…/Contents/MacOS`. Only such an app
can prepare its private Lake (`cad-entry --lake`). -/
def installedPrograms (bin : System.FilePath) : Bool :=
  bin.fileName == some "MacOS" && (bin.parent.bind (·.fileName)) == some "Contents"

/-- The command for a shell that brings the imports of `file` up to date with the private Lake of
the app whose launcher stands in `bin`, for the toolchain `tool`. Only an installed app can prepare
that Lake (`installedPrograms`). -/
def privateCommand (bin tool root file : System.FilePath) : Except String String :=
  let quoted (path : System.FilePath) := "'" ++ path.toString.replace "'" "'\\''" ++ "'"
  if installedPrograms bin then
    .ok s!"cd {quoted root} && {quoted (bin / "cad-entry")} --lake {quoted tool} lean {quoted file}"
  else .error "only the private Lake of an installed IDEiL builds it"

/-- The `M` of each `✖ [i/n] <verb> M` line in the output of Lake, in order, each one time. -/
def lakeFailed (verb out : String) : Array String := Id.run do
  let mut ms := #[]
  for l in out.splitOn "\n" do
    let l := l.trimAscii.toString
    unless l.startsWith "✖" do continue
    match l.splitOn s!"] {verb} " with
    | [_, m] =>
      let m := (m.trimAscii.toString.splitOn " ").headD ""
      if !m.isEmpty && !ms.contains m then ms := ms.push m
    | _ => pure ()
  return ms

/-- The modules that Lake reports out of date in the output of a `--no-build` run. -/
def lakeUnbuilt (out : String) : Array String := lakeFailed "Building" out

/-- The modules whose imports Lake could not read: the source is gone, or it has a bad import. -/
def lakeUnread (out : String) : Array String := lakeFailed "Running" out

/-- The first module that the file at `file` imports that is not built. It is the first of its
direct imports that the output of Lake (`lakeOut`, `lakeUnbuilt`) reports out of date. Else it is
the first module that Lake reports. Else, when Lake names none, it is the first direct import with
no `.olean` in the library directories of the project (`projectLibDirs`) or of the toolchain. The
libraries of the app (`CadView`, `LeanKernel`) are not looked for there: a project has them only
when it holds their source. The direct imports are those of `header?` when Lake was asked about
that header. -/
def firstUnbuilt? (ws : Workspace) (file : System.FilePath) (lakeOut : String)
    (header? : Option ModuleHeader := none) : IO (Option String) := do
  let imps ← match header? with
    | some h => pure (h.imports.map (·.module.toString (escape := false)))
    | none => do
      let text ← try Ideil.Rt.IO.readFile file catch _ => pure ""
      DefaultTarget.importsOf text file.toString
  let reported := lakeUnbuilt lakeOut
  if let some m := imps.find? reported.contains then return some m
  if let some m := reported[0]? then return some m
  let tcLib := (← binDir (some ws)).parent.map (· / "lib" / "lean")
  let libs := (← projectLibDirs ws) ++ tcLib.toArray
  for m in imps do
    let top := (m.splitOn ".").headD m
    if top == "CadView" || top == "LeanKernel" then
      unless (← Ideil.Rt.IO.fileExists (ws.root / s!"{top}.lean")) ||
          (← Ideil.Rt.IO.isDir (ws.root / top)) do continue
    let built ← libs.anyM fun d =>
      Ideil.Rt.IO.fileExists ((DefaultTarget.moduleFile d m).withExtension "olean")
    if !built then return some m
  return none

/-- What a warning says instead of the stock command when the private Lake says in `lakeOut` that
the stock Lake cannot bring the imports of `file` up to date (`CadInstall.privateLakeHint`): the
command of the private Lake of the app whose launcher stands in `bin?`, or why there is none. The
result is `none` when the usual words are right: the private Lake said nothing, or Build (F7) of an
installed app brings the module up to date. It does when a plain build compiles the module
(`inDefault?`), because it then runs the private Lake too (`Ideil.Project.buildLake`), unless the
import is out of date for this file alone (`CadInstall.privateFileHint`). -/
def privateAdvice? (lakeOut : String) (inDefault? : Option Bool) (bin? : Option System.FilePath)
    (tool root file : System.FilePath) : Option (Except String String) := do
  let lines := lakeOut.splitOn "\n"
  guard (lines.contains Engine.CadInstall.privateLakeHint)
  let some bin := bin? | return .error "only IDEiL's private Lake builds it"
  guard !(installedPrograms bin && inDefault? == some true &&
    !lines.contains Engine.CadInstall.privateFileHint)
  return privateCommand bin tool root file

/-- The warning for the imports of `file` that are not built (`notBuiltMessage`). It names the
module (`firstUnbuilt?`), and tells if F7 builds it (`DefaultTarget.inDefault?`, for a module of the
root package only). When the stock Lake cannot bring them up to date and F7 does not either, it
gives the command of the private Lake (`privateAdvice?`). -/
def notBuiltFor (ws : Workspace) (file : System.FilePath) (lakeOut : String)
    (header? : Option ModuleHeader := none) : IO String := do
  let m? ← try firstUnbuilt? ws file lakeOut header? catch _ => pure none
  let inDef ← match m? with
    | some m =>
      if ← Ideil.Rt.IO.fileExists (DefaultTarget.moduleFile ws.root m) then
        try DefaultTarget.inDefault? ws m catch _ => pure none
      else pure none
    | none => pure none
  let tool : System.FilePath := (← ConfigDir.canonical (← Ideil.Rt.sysroot).toString)
  let bin? := (← (Engine.CadInstall.Layout.ofApp tool).toBaseIO).toOption.map (·.bin)
  return notBuiltMessage m? inDef (privateAdvice? lakeOut inDef bin? tool ws.root file)

/-- The start of `lookupTimeoutMessage`. -/
def lookupTimeoutLead : String :=
  "Lake's lookup of this file (lake setup-file) took longer than its "

/-- The warning when `lake setup-file` did not answer in `timeoutMs`. It tells what took too long
and its limit (the machine is busy, or Lake waits on something). -/
def lookupTimeoutMessage (timeoutMs : Nat) : String :=
  s!"{lookupTimeoutLead}{timeoutMs / 1000} s limit"

/-- True if a project warning is that of `lookupTimeoutMessage` (the editor then offers the retry).
-/
def isLookupTimeout (w : String) : Bool := w.startsWith lookupTimeoutLead

/-- The start of `lookupStoppedMessage`. -/
def lookupStoppedLead : String :=
  "Lake's lookup of this file (lake setup-file) was stopped before it answered: "

/-- The warning when IDEiL stopped `lake setup-file` because of a refusal (`why`), such as
workspace trust taken back. It is never the text of the timeout. -/
def lookupStoppedMessage (why : String) : String := lookupStoppedLead ++ why

/-- True if a project warning is that of `lookupStoppedMessage`. -/
def isLookupStopped (w : String) : Bool := w.startsWith lookupStoppedLead

/-- True if `s` contains `sub`. -/
private def hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1

/-- True if the text of a lakefile turns `precompileModules` on, or declares an `extern_lib`. The
files that import such a package load its shared libraries. IDEiL ignores comment lines, and a
comment after `--` or ` #`. -/
def lakefilePrecompiles (text : String) : Bool :=
  (text.splitOn "\n").any fun l =>
    let l := l.trimAscii.toString
    let code := (((l.splitOn "--").headD "").splitOn " #").headD ""
    !l.startsWith "#" &&
      ((hasSub code "precompileModules" && hasSub code "true") ||
        l.startsWith "extern_lib" || l.startsWith "[[extern_lib]]")

/-- The workspace has precompiled libraries. That is, `lakefilePrecompiles` holds for the lakefile
of the root, or for the lakefile of a package that Lake uses (`packageDirs`). -/
def workspacePrecompiles (ws : Workspace) : IO Bool := do
  let dirs := #[ws.root] ++ (← packageDirs ws.root)
  let files := dirs.flatMap fun d => #[d / "lakefile.lean", d / "lakefile.toml"]
  files.anyM fun f => do
    let t ← try Ideil.Rt.IO.readFile f catch _ => pure ""
    return lakefilePrecompiles t

/-- True if the text of a lakefile turns Lake's artifact cache on (`enableArtifactCache`, with
`true` on the line). Then Lake can name build products in its cache for the imports of a file
(`SetupResult.importArts`). Comment lines are ignored, as in `lakefilePrecompiles`. -/
def lakefileCaches (text : String) : Bool :=
  (text.splitOn "\n").any fun l =>
    let l := l.trimAscii.toString
    let code := (((l.splitOn "--").headD "").splitOn " #").headD ""
    !l.startsWith "#" && hasSub code "enableArtifactCache" && hasSub code "true"

/-- True if Lake reads the value `v` of a variable as "on" (`Lake.envToBool?`). -/
def envOn (v : String) : Bool := ["y", "yes", "t", "true", "on", "1"].contains v.toLower

/-- Lake's artifact cache is on for the workspace: its lakefile turns it on (`lakefileCaches`), or
the environment that Lake inherits from IDEiL does (`LAKE_ARTIFACT_CACHE`, `envOn`). -/
def workspaceCaches (ws : Workspace) : IO Bool := do
  if (← IO.getEnv "LAKE_ARTIFACT_CACHE").any envOn then return true
  #[ws.root / "lakefile.lean", ws.root / "lakefile.toml"].anyM fun f => do
    let t ← try Ideil.Rt.IO.readFile f catch _ => pure ""
    return lakefileCaches t

/-! ## The project record -/

/-- The files of the package in folder `root` whose change makes Lake's answers stale:
`lakefile.lean`, `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`. The folder of a
workspace itself has one more (`overridesFile`). -/
def watchedFiles (root : System.FilePath) : Array System.FilePath :=
  #[root / "lakefile.lean", root / "lakefile.toml", root / "lake-manifest.json",
    root / "lean-toolchain"]

/-- The stamp of `p` (`FileStamp`). -/
def fileStamp (p : System.FilePath) : IO FileStamp := do
  try
    let s ← Ideil.Rt.IO.stat p
    return some (s.mtimeSec, s.mtimeNsec, s.size)
  catch _ => return none

/-- `settingsScan` examines at most this many package folders for the settings of a workspace. These
are the folder of the workspace itself, and the first 63 that its manifest and lakefiles put on
local disk. A scan that finds more says that it is not complete (`SettingsScan.gap?`). -/
def settingsPackageCap : Nat := 64

/-- `settingsScan` reads at most this many bytes of one settings file. A larger file is told apart
by its modification time and size alone, and the scan says that it is not complete. -/
def settingsTextCap : Nat := 1024 * 1024

/-- `settingsScan` reads at most this many bytes of settings files for one workspace in one scan.
The files after that are told apart by their modification time and size alone, and the scan says
that it is not complete. -/
def settingsBytesCap : Nat := 8 * 1024 * 1024

/-- What `settingsScan` found: the files, and whether it read all that it must read to tell every
change of them apart (`gap?`). -/
structure SettingsScan where
  /-- The files, in the order of the scan. -/
  files : Array SettingsFile := #[]
  /-- Why the scan is not complete, when it is not. A change in what it did not read can go unseen,
  so a check is not confirmed as current with these settings. -/
  gap? : Option String := none
  deriving Repr, Inhabited, BEq

/-- Why `settingsScan` did not read the text of the settings file `p` that exists, from the answer
`r` of the reader (`Ideil.Rt.IO.readControl`). The reason names the file as `shown` and gives the
reader's cause: a symbolic link, another kind of file, an error at the open (a file without read
permission), or a file that went away. -/
def unreadWhy (shown : String) (p : System.FilePath) (r : Ideil.Rt.IO.ControlRead) : String :=
  match r with
  | .refused why =>
    -- the reader's reason starts with the path in full; an error of the system names it again
    -- on a second line
    let cause := if why.startsWith p.toString then (why.drop p.toString.length).toString
      else s!": {why}"
    s!"{shown}{(cause.splitOn "\n").headD cause}, not read"
  | .absent => s!"{shown} went away during the scan, not read"
  | .ok _ => s!"{shown} was read"

/-- **The settings of the workspace at `root`**: the files that decide what Lake gives a file of the
project. They are the `watchedFiles` of the folder of the workspace itself, and its package
overrides (`overridesFile`). They are also the `watchedFiles` of the folder of each package that
Lake has on local disk for it. These packages are the following:

* each package of the `lake-manifest.json` of the root and of its package overrides
  (`manifestEntries`). This is the `dir` of a path package, or the clone of a Git package under the
  packages directory, `.lake/packages`. An override takes the place of the manifest's entry;
* each folder that a lakefile names in a `require` by path (`lakefilePathRequires`), followed
  through the lakefiles of those packages. Thus a dependency of a dependency counts, with or without
  a manifest.

IDEiL examines each file one time: its stamp, and a hash of its text. Two paths of packages are one
folder when their physical paths are equal (`Ideil.Rt.IO.physicalPath`). The scan is bounded:
`settingsPackageCap` folders, `settingsTextCap` bytes of a file, and `settingsBytesCap` bytes in
total. Each file is read with the bounded control-file reader (`Ideil.Rt.IO.readControl`: never a
FIFO or a link). Lake does not run, and nothing is downloaded. A package that is not on disk has
four missing files.

The result says if the scan is complete (`SettingsScan.gap?`). It is not complete when it left a
folder out (past the cap of folders), or did not read the text of a file that exists (over the cap
of one file, past the cap of all the bytes, a link or another kind of file that the reader refuses).
The reason names the first such case. A file whose text was not read is told apart by its time and
size alone, and the folders left out are not looked at, so a change there can go unseen. -/
def settingsScan (root : System.FilePath) : IO SettingsScan := do
  let norm (p : System.FilePath) : String := (Ideil.Core.Path.normPathRooted p).toString
  -- a file as a reason names it: by its path under the workspace's folder, else in full
  let named (p : System.FilePath) : String :=
    let r := norm root ++ "/"
    let q := norm p
    if q.startsWith r then (q.drop r.length).toString else q
  let mut dirs : Array System.FilePath := #[root]
  let mut seen : Array System.FilePath := #[← Ideil.Rt.IO.physicalPath root]
  let mut out : Array SettingsFile := #[]
  let mut budget := settingsBytesCap
  let mut gap? : Option String := none
  let mut manifest := ""
  let mut overrides := ""
  -- the lakefiles with a name of their own, each with the physical path of its package's folder
  let mut named' : Array (System.FilePath × String) := #[]
  for i in [0:settingsPackageCap] do
    let some d := dirs[i]? | break
    let mut found : Array System.FilePath := #[]
    let k ← Ideil.Rt.IO.physicalPath d
    let configs := named'.filterMap fun (folder, config) =>
      if folder == k && !(watchedFiles d).contains (d / config) then some (d / config) else none
    let own := if i == 0 then #[overridesFile d] else configs
    for p in watchedFiles d ++ own do
      let stamp ← fileStamp p
      let some (_, _, size) := stamp | do
        out := out.push { path := p, stamp, text := 0 }
        continue
      -- what is not read is told apart by its time and size alone: the scan is then not complete
      let text? ← if size > settingsTextCap then do
          if gap?.isNone then
            gap? := some s!"{named p} is over {Ideil.Rt.IO.sizeText settingsTextCap}, not read"
          pure none
        else if size > budget then do
          if gap?.isNone then
            gap? := some s!"settings files over {Ideil.Rt.IO.sizeText settingsBytesCap} in all, \
              not read"
          pure none
        else match ← Ideil.Rt.IO.readControl p settingsTextCap with
          | .ok b => pure (some (Ideil.Rt.IO.decodeLossy b))
          | r => do
            if gap?.isNone then gap? := some (unreadWhy (named p) p r)
            pure none
      if text?.isSome then budget := budget - size
      let text := text?.getD ""
      out := out.push { path := p, stamp, text := if text?.isSome then hash text else 0 }
      match p.fileName with
      | some "lake-manifest.json" => if i == 0 then manifest := text
      | some "package-overrides.json" => overrides := text
      | some "lean-toolchain" => pure ()
      | _ => found := found ++ lakefilePathRequires d text
    -- the root's manifest names every package Lake resolved, with its folder, and the overrides
    -- give some of them another one
    if i == 0 then
      found := found ++ manifestPackageDirs d manifest overrides
      for e in manifestEntries d manifest overrides do
        if let (some config, some dir) := (e.configFile?, e.dirs[0]?) then
          named' := named'.push (← Ideil.Rt.IO.physicalPath dir, config)
    for f in found do
      let k ← Ideil.Rt.IO.physicalPath f
      if !seen.contains k then
        if dirs.size < settingsPackageCap then
          seen := seen.push k
          dirs := dirs.push f
        else if gap?.isNone then
          gap? := some s!"more than {settingsPackageCap} package folders"
  return { files := out, gap? }

/-- The settings of the workspace at `root` as `settingsScan` finds them, in its order (the path,
stamp and hash of the text of each file). The cached answers of Lake for the workspace are kept
under this key. IDEiL uses a kept answer only when this is equal. Thus a settings file rewritten
with the same size and modification time is a change, because its text hash is different. An
example is a copy with `cp -p` or `rsync -a`. -/
def stampOf (root : System.FilePath) : IO (Array SettingsFile) :=
  return (← settingsScan root).files

/-- What a later file of a project uses to start its engine without a question to Lake. IDEiL keeps
it for each workspace root in the process of the app (never on disk). It is valid when the
settings of the workspace (`settingsScan`) are what they were, text included (`stampOf`). -/
structure ProjectRecord where
  /-- The workspace root (the key, with `realRoot`). -/
  root : System.FilePath
  /-- The physical path of `root` when Lake answered (`Workspace.realRoot`). A symbolic link that
  leads to another project since then does not get the record. -/
  realRoot : System.FilePath
  /-- The settings confirmed when Lake answered, including any initial manifest. -/
  stamp : Array SettingsFile
  /-- The project-wide `.olean` roots: Lake's `LEAN_PATH` (every package's library directory)
  and the existing `projectLibDirs`, plus roots late per-file answers added (`merge`). -/
  leanPath : Array System.FilePath
  /-- Lake's `LEAN_SRC_PATH`. -/
  srcPath : Array System.FilePath
  /-- True if the project has precompiled libraries (`workspacePrecompiles`, or a per-file answer
  listed shared libraries or plugins). Then a later file does not start from the record. -/
  precompiled : Bool
  /-- True if an answer of Lake for a file of the project named build products outside the search
  path (`SetupResult.importArts`), or Lake's artifact cache is on for the workspace
  (`workspaceCaches`). The setup of the record has no such products, and the import of a later file
  would read other files than the ones Lake names for it. Then a later file does not start from the
  record. -/
  cacheArts : Bool := false
  /-- The options of the file whose lookup made the record (`SetupResult.options`). A later file
  starts with them, and its own answer restarts it when its options are different. -/
  options : String := "{}"
  deriving Repr, Inhabited, BEq

namespace ProjectRecord

/-- The setup a later file starts with: the project-wide roots, source path and options, no
shared libraries. -/
def setup (r : ProjectRecord) : SetupResult :=
  { stamp := r.stamp, searchPath := r.leanPath, srcPath := r.srcPath, options := r.options,
    source := "project" }

/-- True if `r` can serve `file` of the workspace at `root` whose settings are `stamp`. These must
all be true:

* the same root;
* unchanged files;
* `file` inside the root;
* no precompiled libraries, unless `servePrecompiled`. An engine that cannot load the plugins of
  Lake elaborates such a file in the same way, with or without its own answer;
* no build products outside the search path (`cacheArts`), for any engine. -/
def serves (r : ProjectRecord) (root : System.FilePath) (stamp : Array SettingsFile)
    (file : System.FilePath) (servePrecompiled : Bool := false) : Bool :=
  r.root == root && r.stamp == stamp && Ideil.Core.Path.isUnder file root &&
    (!r.precompiled || servePrecompiled) && !r.cacheArts

/-- `r` after a file's own late answer: its roots are added, shared libraries or plugins in it
mark the project as precompiled, and build products outside the search path mark it too
(`cacheArts`). An answer with a warning changes nothing. -/
def merge (r : ProjectRecord) (late : SetupResult) : ProjectRecord :=
  if late.warning?.isSome then r
  else { r with leanPath := appendNew r.leanPath late.searchPath,
                precompiled := r.precompiled || !late.dynlibs.isEmpty || !late.plugins.isEmpty,
                cacheArts := r.cacheArts || !late.importArts.isEmpty }

end ProjectRecord

/-- A file's own answer, cached with the settings of its workspace (`stampOf`). -/
private structure CacheEntry where
  root : System.FilePath
  file : System.FilePath
  /-- The physical paths of `root` and `file` when Lake was asked. A symbolic link that leads to
  another project or file since then does not get the answer. -/
  real : System.FilePath × System.FilePath
  /-- The header of `file` before Lake was asked (`headerOf`). -/
  header : String
  result : SetupResult

-- The header of the text `text` of `file`, for the comparison with the one that Lake was asked
-- about. A header that does not read is one of its own.
private def headerKey (file : System.FilePath) (text : String) : IO String := do
  match ← (parseImports' text file.toString).toBaseIO with
  | .ok h => return (toJson h).compress
  | .error _ => return "no header"

-- The header of the file on disk, for the comparison with that of a kept answer.
private def headerOf (file : System.FilePath) : IO String := do
  let .ok text ← (Ideil.Rt.IO.readFile file).toBaseIO | return "no file"
  headerKey file text

private builtin_initialize cache : IO.Ref (Array CacheEntry) ← IO.mkRef #[]

private builtin_initialize records : IO.Ref (Array ProjectRecord) ← IO.mkRef #[]

/-- The record for `ws`, when its settings are what they were, text included (else `none`). -/
def record? (ws : Workspace) : IO (Option ProjectRecord) := do
  let stamp ← stampOf ws.root
  return (← records.get).find? fun r =>
    r.root == ws.root && r.realRoot == ws.realRoot && r.stamp == stamp

/-- Keeps `r` as the record of its workspace, and replaces the previous one. A project seen one time
as precompiled stays so when the settings do not change. -/
def putRecord (r : ProjectRecord) : IO Unit :=
  records.modify fun rs =>
    let old? := rs.find? fun o =>
      o.root == r.root && o.realRoot == r.realRoot && o.stamp == r.stamp
    let r := { r with precompiled := r.precompiled || (old?.map (·.precompiled)).getD false,
                      cacheArts := r.cacheArts || (old?.map (·.cacheArts)).getD false }
    (rs.filter (·.root != r.root)).push r

/-- The answer kept for `file` itself in `ws`, when the settings are what they were, text included,
and the header of the file on disk too (`file` absolute). An answer that names files outside the
search path is never one (`SetupResult.keeps`). -/
def kept? (ws : Workspace) (file : System.FilePath) : IO (Option SetupResult) := do
  let stamp ← stampOf ws.root
  let real := (ws.realRoot, ← Ideil.Rt.IO.physicalPath file)
  let e? := (← cache.get).find? fun e =>
    e.root == ws.root && e.file == file && e.real == real && e.result.stamp == stamp
  let some e := e? | return none
  return if e.header == (← headerOf file) then some e.result else none

/-- The answer kept for `file` (`kept?`), when each `.olean` that it leads to is there
(`SetupResult.filesThere`). -/
def cached? (ws : Workspace) (file : System.FilePath) : IO (Option SetupResult) := do
  let some r ← kept? ws file | return none
  return if ← r.filesThere then some r else none

-- `real`, `header`: the physical path and the header of `file` before Lake was asked. An earlier
-- answer for the file goes in each case.
private def putCache (ws : Workspace) (file real : System.FilePath) (header : String)
    (r : SetupResult) : IO Unit :=
  cache.modify fun c =>
    let c := c.filter fun e => !(e.root == ws.root && e.file == file)
    if r.keeps then c.push { root := ws.root, file, real := (ws.realRoot, real), header,
                              result := r }
    else c

/-! ## First publication -/

/-- A change invalidates the answer even when the toolchain and package name agree. -/
private def settingsChanged (ws : Workspace) : String :=
  s!"project settings changed in {ws.root} during Lake lookup"

/-- Dispatch under the original deadline. The manifest can name new dependencies after a
wait or a first write. Check them and the selected project before each start. -/
private def runLakeLookup {e : Ideil.Rt.Permit.For} (p : Ideil.Rt.Permit e)
    (ws : Workspace) (cfg : Ideil.Rt.IO.SpawnArgs) (deadline : Nat)
    (settingsDriver? : Option String := none) (input? : Option String := none) : IO RunEnd := do
  let miss ← missingDeps ws
  if !miss.isEmpty then return .stopped (missingDepsMessage ws miss)
  if let some why ← lakeRequestProblem? p ws cfg.cmd then return .stopped why
  let left := deadline - (← Ideil.Rt.IO.monoMs)
  if left == 0 then return .timedOut
  let cmd := settingsDriver?.getD cfg.cmd
  let result ← runWithTimeout p { cfg with cmd } left input?
  if let .exited .. := result then
    if let some why ← lakeRequestProblem? p ws cfg.cmd then return .stopped why
  return result

private def runEnv {e : Ideil.Rt.Permit.For} (p : Ideil.Rt.Permit e)
    (ws : Workspace) (lake : System.FilePath) (deadline : Nat) : IO RunEnd := do
  runLakeLookup p ws
    { cmd := lake.toString, args := #["env", "printenv"], cwd := some ws.root,
      env := ← lakeRunEnv lake }
    deadline

/-- The settings before any command whose answer we use. A project that writes no root
manifest can already have an environment answer under unchanged settings. -/
private structure Lookup where
  stamp : Array SettingsFile
  deadline : Nat
  env? : Option String := none

/-- Wait before taking the settings snapshot. If this request must create the manifest,
discard the creating command's output. It cannot tell which version a second save replaced.
Keep the lock through the commands when the project writes no root manifest. The question is about
`document`, and waits for its turn (`LakeTurns.withTurn`) with the lock, never the other way round.
That time does not count for its limit. `use` gets the permit that ends with the question. -/
private def withLookup {α : Type} {e : Ideil.Rt.Permit.For} (p : Ideil.Rt.Permit e)
    (ws : Workspace) (lake document : System.FilePath) (timeoutMs : Nat) (fail : String → IO α)
    (use : Ideil.Rt.Permit e → Lookup → IO α) : IO α := do
  let deadline := (← Ideil.Rt.IO.monoMs) + timeoutMs
  let mut release? := none
  let mut waited := false
  repeat
    if let some why ← p.stillHeld then return ← fail (lookupStoppedMessage why)
    if (← Ideil.Rt.IO.monoMs) ≥ deadline then return ← fail (lookupTimeoutMessage timeoutMs)
    release? ← try tryLakeStart ws (probe := waited) (snapshot := true) catch err =>
      return ← fail s!"cannot lock Lake project {ws.root}: {err}"
    if release?.isSome then break
    if waited then IO.sleep 20
    waited := true
  let some release := release? | return ← fail (lookupTimeoutMessage timeoutMs)
  let locked ← Ideil.Rt.IO.monoMs
  try LakeTurns.withTurn p document (fail <| lookupStoppedMessage ·) fun p => do
    let deadline := deadline + ((← Ideil.Rt.IO.monoMs) - locked)
    let use := use p
    let stamp ← stampOf ws.root
    if stamp.any (fun f => f.path == ws.manifest && f.stamp.isSome) then
      return ← use { stamp, deadline }
    match ← runEnv p ws lake deadline with
    | .timedOut => return ← fail (lookupTimeoutMessage timeoutMs)
    | .stopped why => return ← fail (lookupStoppedMessage why)
    | .exited 0 out _ =>
      let after ← stampOf ws.root
      if stamp == after then return ← use { stamp, deadline, env? := some out }
      -- No answer survives creation. Refuse unrelated edits even in this preparation step.
      for f in stamp do
        if f.path != ws.manifest && !after.contains f then return ← fail (settingsChanged ws)
      return ← use { stamp := after, deadline }
    | .exited c out err =>
      return ← fail s!"lake env failed ({c}): {lastLines (out ++ "\n" ++ err)}"
  finally release

private def envAt {e : Ideil.Rt.Permit.For} (p : Ideil.Rt.Permit e)
    (ws : Workspace) (lake : System.FilePath) (q : Lookup) (server := false) :
    IO (Option (Array System.FilePath × Array System.FilePath)) := do
  let result ← match q.env? with
    | some out => pure (RunEnd.exited 0 out "")
    | none => runEnv p ws lake q.deadline
  match result with
  | .exited 0 out _ => return ← parseEnvDump out ((← Ideil.Rt.sysroot) / "lib" / "lean")
  | .stopped why => if server then throw (IO.userError why)
  | .timedOut => if server then throw (IO.userError "lake env exceeded its time limit")
  | .exited .. => pure ()
  return none

/-- The library and source paths from `lake env printenv`, or `none` when Lake fails.
With `server`, propagate a refusal, timeout or failure to prepare the manifest. The server of
the editor's toolchain (`own`) only needs the manifest, so it skips the path lookup. -/
def lakeEnv {e : Ideil.Rt.Permit.For} (p : Ideil.Rt.Permit e)
    (ws : Workspace) (lake : System.FilePath) (timeoutMs : Nat) (server : Bool := false)
    (own : Bool := false) : IO (Option (Array System.FilePath × Array System.FilePath)) := do
  let fail := fun why => if server then throw (IO.userError why) else pure none
  withLookup p ws lake ws.root timeoutMs fail fun p q => do
    let miss ← missingDeps ws
    if !miss.isEmpty then return ← fail (missingDepsMessage ws miss)
    if let some why ← lakeRequestProblem? p ws lake then return ← fail why
    if own then return none
    let paths ← envAt p ws lake q server
    if (← stampOf ws.root) != q.stamp then return ← fail (settingsChanged ws)
    return paths

-- A diagnostic for stale imports, never evidence of a successful lookup.
private def untracked? (err : String) : Option String :=
  (err.splitOn "\n").find? (·.startsWith "cannot replay CAD output with untracked import ")

/-- The longest header that a lookup gives to Lake on the command line, in bytes of its JSON. It is
one argument, for which Linux has a limit of 128 KiB. Lake reads a longer one from its standard
input. -/
def headerArgCap : Nat := 120 * 1024

/-- The program of the app that is its private Lake (`cad-entry`), for a project whose Lake is
`lake`, after the toolchain that it works for. The result is `none` when no engine of this app
measures: it has no CAD library, or the toolchain is not the one that the library was made for. It
is an error when an engine would, and the private Lake cannot be asked. -/
def cadDriver? (lake : System.FilePath) :
    IO (Option (Except String (System.FilePath × System.FilePath))) := do
  let some root ← ConfigDir.realPath? (← Ideil.Rt.sysroot).toString | return none
  let tool := System.FilePath.mk root
  let .ok layout ← (Engine.CadInstall.Layout.ofApp tool).toBaseIO | return none
  unless (← (Engine.CadInstall.verifyToolPrograms tool).toBaseIO).isOk do return none
  let driver := layout.bin / "cad-entry"
  unless (← ConfigDir.realPath? driver.toString) == some driver.toString do
    return some (.error s!"IDEiL's program {driver}, which checks the imports of a CAD file, \
      is missing")
  unless (← ConfigDir.realPath? lake.toString) == some (tool / "bin" / "lake").toString do
    return some (.error s!"the project's Lake {lake} is not that of IDEiL's toolchain {tool}, \
      which checks the imports of a CAD file")
  return some (.ok (tool, driver))

-- `cad`: the file imports the app's CAD library, so the answer is that of the private Lake
-- alone. For another file, the private Lake is asked only when Lake finds an import out of date:
-- a module of the project can be over the library. The project's Lake stays the checked tool for
-- the entire lookup and its deadline.
private def askLake {e : Ideil.Rt.Permit.For} (p : Ideil.Rt.Permit e)
    (ws : Workspace) (lake file : System.FilePath) (timeoutMs : Nat) (q : Lookup)
    (qos : Ideil.Rt.IO.SpawnQos := .inherit) (header? : Option ModuleHeader := none)
    (cad : Bool := false) : IO (SetupResult × Named) := do
  let warn (why : String) : SetupResult × Named := ({ warning? := some why }, #[])
  let json? := header?.map fun h => (toJson h).compress
  let long? := json?.filter (·.utf8ByteSize > headerArgCap)
  let header := if long?.isSome then #["-"] else json?.toArray
  let env ← lakeRunEnv lake
  let run (first : Array String) (driver? : Option System.FilePath := none) : IO RunEnd :=
    runLakeLookup p ws
      { cmd := lake.toString, args := first ++ #[file.toString] ++ header,
        cwd := some ws.root, qos, env }
      q.deadline (driver?.map (·.toString)) (long?.map (· ++ "\n"))
  let own := run #["--no-build", "setup-file"]
  let r ← if cad then
      match ← cadDriver? lake with
      | none => own
      | some (.error why) => return warn why
      | some (.ok (tool, driver)) => run #["--settings", tool.toString] (some driver)
    else do
      let r ← own
      let .exited 3 .. := r | pure r
      let .ok (some (.ok (tool, driver))) ← (cadDriver? lake).toBaseIO | pure r
      match ← (run #["--settings", tool.toString] (some driver)).toBaseIO with
      | .ok r' => match r' with
        | .exited 0 .. | .stopped .. | .timedOut => pure r'
        | .exited 3 _ err =>
          pure (if (untracked? err).isSome || !(lakeUnbuilt err).isEmpty then r' else r)
        | _ => pure r
      | .error _ => pure r
  match r with
  | .exited 0 out _ =>
    match parseSetup out with
    | .ok answer => return answer
    | .error e => return warn s!"lake setup-file: bad output ({e})"
  | .exited 3 out err =>
    let text := out ++ "\n" ++ err
    let (r, named) := warn (← match untracked? err with
      | some why => pure s!"imports not built: {why}"
      | none => notBuiltFor ws file text header?)
    return ({ r with outOfDate := lakeUnbuilt text, unread := lakeUnread text }, named)
  | .exited c out err =>
    let text := out ++ "\n" ++ err
    let (r, named) := warn s!"lake setup-file failed ({c}): {lastLines (out ++ err)}"
    return ({ r with outOfDate := lakeUnbuilt text, unread := lakeUnread text }, named)
  | .timedOut => return warn (lookupTimeoutMessage timeoutMs)
  | .stopped why => return warn (lookupStoppedMessage why)

-- `r` with the modules that only `all` names. The import by an engine loads no more of such a
-- module than its compiled code, and never the private part of its data.
private def withOthers (r all : SetupResult × Named) : SetupResult × Named :=
  let own := r.1.named
  let new (m : String) : Bool := !own.contains m.toName
  let shared (groups : Array (Array System.FilePath)) := groups.modify 0 (·.take 2)
  ({ r.1 with
      searchPath := r.1.searchPath ++ all.1.searchPath.filter (!r.1.searchPath.contains ·)
      pathModules := r.1.pathModules ++ all.1.pathModules.filter (new ·.1)
      importArts := r.1.importArts ++
        (all.1.importArts.filter (new ·.1)).map fun (m, groups) => (m, shared groups) },
    r.2 ++ (all.2.filter (new ·.1)).map fun (m, groups) => (m, shared groups))

-- The answer of Lake, which names every module behind the imports. For a header without `module`,
-- one question gives that. For one with it, Lake names only the modules that `public`, `meta` and
-- `import all` lead to, and an engine also loads the compiled code of the others. Asked for the
-- same imports without `module`, Lake names them all, so that is a second question beside the first
-- (`withOthers`). The two answers count only when they give the same file for each module.
private def setupFileAt {e : Ideil.Rt.Permit.For} (p : Ideil.Rt.Permit e)
    (ws : Workspace) (lake file : System.FilePath) (timeoutMs : Nat) (q : Lookup)
    (qos : Ideil.Rt.IO.SpawnQos := .inherit) (header? : Option ModuleHeader := none)
    (cad : Bool := false) : IO (SetupResult × Named) := do
  let ask (header? : Option ModuleHeader) := askLake p ws lake file timeoutMs q qos header? cad
  let saved : IO ModuleHeader := do parseImports' (← Ideil.Rt.IO.readFile file) file.toString
  let read? ← if header?.isSome then pure header? else pure (← saved.toBaseIO).toOption
  let some h := read?.filter (·.isModule) | return ← ask header?
  let whole ← IO.asTask (prio := .dedicated) (ask (some { h with isModule := false }))
  let r ← (ask header?).toBaseIO
  let all ← IO.ofExcept (← IO.wait whole)
  let r ← IO.ofExcept r
  if r.1.warning?.isSome then return r
  if all.1.warning?.isSome then return all
  unless ← all.1.agrees r.1 do
    return ({ warning? := some s!"compiled files of {ws.root} changed while Lake answered" }, #[])
  return withOthers r all

-- `runSetupFile`, before the files are compared with the search path.
private def askSetup {e : Ideil.Rt.Permit.For} (p : Ideil.Rt.Permit e)
    (ws : Workspace) (lake file : System.FilePath) (timeoutMs : Nat)
    (qos : Ideil.Rt.IO.SpawnQos := .inherit) (header? : Option ModuleHeader := none)
    (cad : Bool := false) : IO (SetupResult × Named) := do
  withLookup p ws lake file timeoutMs (fun w => pure ({ warning? := some w }, #[])) fun p q => do
    let (r, named) ← setupFileAt p ws lake file timeoutMs q qos header? cad
    if r.warning?.isSome then return (r, #[])
    if (← stampOf ws.root) != q.stamp then return ({ warning? := some (settingsChanged ws) }, #[])
    return ({ r with stamp := q.stamp }, named)

/-- `lake --no-build setup-file <file>` after manifest preparation. The result has the
`.olean` roots and shared libraries of the imports of the file, or a warning. The warnings
are for missing builds, failures, timeouts, refusals, changed settings and bad output.

* `qos` is the scheduling class of Lake (`.utility` for the check behind a fast start).
* `header?` is the header that Lake answers for, instead of the one of the file on disk. The file
  need not exist then.
* `cad` says that the header names the CAD library of the app. The answer is then that of the
  app's private Lake (see the module docstring). -/
def runSetupFile {e : Ideil.Rt.Permit.For} (p : Ideil.Rt.Permit e)
    (ws : Workspace) (lake file : System.FilePath) (timeoutMs : Nat)
    (qos : Ideil.Rt.IO.SpawnQos := .inherit) (header? : Option ModuleHeader := none)
    (cad : Bool := false) : IO SetupResult := do
  let (r, named) ← askSetup p ws lake file timeoutMs qos header? cad
  r.exact (searchPathOf #[] r.searchPath (← projectLibDirs ws)) named

/-- Lake's judgement of the build of the one module `m` of the workspace `ws`, without a build
(`lake --no-build build +m`): `some true` when it is up to date, `some false` when Lake would build
it or a module that it imports again. The result is `none` when Lake knows no such module or gives
no answer. The root of an executable is a module that only this question finds. -/
def moduleCurrent? {e : Ideil.Rt.Permit.For} (p : Ideil.Rt.Permit e)
    (ws : Workspace) (lake : System.FilePath) (m : String) (timeoutMs : Nat)
    (qos : Ideil.Rt.IO.SpawnQos := .inherit) : IO (Option Bool) :=
  withLookup p ws lake ws.root timeoutMs (fun _ => pure none) fun p q => do
    let r ← runLakeLookup p ws
      { cmd := lake.toString, args := #["--no-build", "build", "+" ++ m], cwd := some ws.root, qos
        env := ← lakeRunEnv lake } q.deadline
    if (← stampOf ws.root) != q.stamp then return none
    match r with
    | .exited 0 .. => return some true
    | .exited 3 .. => return some false
    | .exited _ out err =>
      let text := out ++ "\n" ++ err
      return if (lakeUnbuilt text ++ lakeUnread text).isEmpty then none else some false
    | _ => return none

/-! ## Lookups -/

/-- How long (ms) IDEiL waits for Lake's answer about a file. Lake reads the trace of each import
for it, which takes tens of seconds for a project with all of Mathlib on a busy machine, and a file
without an answer has no CAD result. So the limit only ends a Lake that hangs or waits: Stop
Trusting ends a lookup before it, and so do a newer header and a close for the question before an
import (`confirmImport`). -/
def lookupLimitMs : Nat := 600000

/-- The full lookup for `file`, not cached, and the project record that it fills. It runs
`setup-file` and one `lake env printenv` side by side once the workspace has a manifest.
The result is these parts:

* the roots of the file, followed by the library directories of the project (`projectLibDirs`);
* the `LEAN_SRC_PATH` of Lake.

`LEAN_PATH` replaces the roots when `setup-file` fails. No Lake runs when dependencies are missing
(`setup-file` and `lake env` clone them), or when the toolchain cannot be used. The result has the
settings that the lookup read in each case, so a later change of them is seen, and nothing else
counts as one. `header?` and `cad` are as in `runSetupFile`. -/
def computeFull {e : Ideil.Rt.Permit.For} (p : Ideil.Rt.Permit e)
    (ws : Workspace) (file : System.FilePath) (timeoutMs : Nat := lookupLimitMs)
    (header? : Option ModuleHeader := none) (cad : Bool := false) :
    IO (SetupResult × Option ProjectRecord) := do
  let fail (stamp : Array SettingsFile) (why : String) :
      IO (SetupResult × Option ProjectRecord) := return ({ stamp, warning? := some why }, none)
  let before ← stampOf ws.root
  let miss ← missingDeps ws
  if !miss.isEmpty then return ← fail before (missingDepsMessage ws miss)
  if let some why ← ws.toolchainProblem? then return ← fail before why
  let lake ← lakeFor ws
  let file ← absolutize file
  withLookup p ws lake file timeoutMs (fail before) fun p q => do
    let env ← IO.asTask (prio := .dedicated) (envAt p ws lake q)
    let (r, named) ← setupFileAt p ws lake file timeoutMs q (header? := header?) (cad := cad)
    let env? := match ← IO.wait env with
      | .ok e => e
      | .error _ => none
    -- Either lookup may have finished before the other lost its permit or toolchain.
    if let some why ← lakeRequestProblem? p ws lake then
      return ← fail q.stamp (lookupStoppedMessage why)
    let libs ← projectLibDirs ws
    let r : SetupResult := match r.warning?, env? with
      | none, _ => r
      | some w, some (lp, _) => { searchPath := lp, source := "printenv", warning? := some w }
      | some w, none => { warning? := some w }
    let srcPath := (env?.map (·.2)).getD #[]
    let precompiled := !r.dynlibs.isEmpty || !r.plugins.isEmpty || (← workspacePrecompiles ws)
    let path := searchPathOf ((env?.map (·.1)).getD #[]) r.searchPath libs
    let r ← r.exact path named
    let cacheArts := !r.importArts.isEmpty || (← workspaceCaches ws)
    let stamp := q.stamp
    if (← stampOf ws.root) != stamp then
      return ← fail stamp (r.warning?.getD (settingsChanged ws))
    let rec? : Option ProjectRecord := env?.map fun (lp, sp) =>
      { root := ws.root, realRoot := ws.realRoot, stamp, leanPath := searchPathOf lp #[] libs,
        srcPath := sp, precompiled, cacheArts, options := r.options }
    return ({ r with stamp, searchPath := path, srcPath }, rec?)

/-- The uncached full lookup's result (`computeFull`). -/
def computeSearchPath {e : Ideil.Rt.Permit.For} (p : Ideil.Rt.Permit e)
    (ws : Workspace) (file : System.FilePath) (timeoutMs : Nat := lookupLimitMs)
    (header? : Option ModuleHeader := none) (cad : Bool := false) : IO SetupResult :=
  (·.1) <$> computeFull p ws file timeoutMs header? cad

/-- The search path of `file` in `ws`, from its own lookup (`computeFull`). Lake is asked each time.
The answer is kept for the next engine of the file (`kept?`). The lookup also fills the project
record. A result with a warning (for example not built yet) is not kept, nor one that names files
outside the search path (`SetupResult.keeps`). This runs Lake, so call it from a background task,
never from the UI thread. `header?` and `cad` are as in `runSetupFile`. The kept answers are those
for the files on disk, so a lookup with a header leaves none. -/
def searchPath {e : Ideil.Rt.Permit.For} (p : Ideil.Rt.Permit e)
    (ws : Workspace) (file : System.FilePath) (timeoutMs : Nat := lookupLimitMs)
    (header? : Option ModuleHeader := none) (cad : Bool := false) : IO SetupResult := do
  let file ← absolutize file
  let real ← Ideil.Rt.IO.physicalPath file
  let header ← headerOf file
  let (r, rec?) ← computeFull p ws file timeoutMs header? cad
  if let some rec := rec? then putRecord rec
  if header?.isNone && r.warning?.isNone then putCache ws file real header r
  return r

/-- The setup that an engine for `file` starts with, and if it is one from before. `true` means that
the `setup-file` of the file did not run, and `checkFile` must run behind the engine: only Lake can
tell if the source of an import changed since then and is not built. The setup is the first of
these:

* the kept answer of the file itself, when there is one (`true`);
* the record, when it serves the file (`ProjectRecord.serves`, with `servePrecompiled` for an
  engine that cannot load plugins), no dependency is missing, and no answer is kept for the file
  (`true`).
  A kept answer that cannot be used leads to an `.olean` that is gone: only Lake can put it back,
  and an engine that starts from the record would not find it;
* the full lookup (`searchPath`), which fills the record. A lookup with a header (`header?`, with
  `cad` as in `runSetupFile`) is always this one (`false`). -/
def startSetup {e : Ideil.Rt.Permit.For} (p : Ideil.Rt.Permit e)
    (ws : Workspace) (file : System.FilePath) (timeoutMs : Nat := lookupLimitMs)
    (servePrecompiled : Bool := false) (header? : Option ModuleHeader := none)
    (cad : Bool := false) : IO (SetupResult × Bool) := do
  let file ← absolutize file
  if header?.isNone then
    let kept? ← kept? ws file
    if let some r := kept? then
      if ← r.filesThere then return ({ r with source := "cached" }, true)
    if let some rec ← record? ws then
      if kept?.isNone && rec.serves ws.root rec.stamp file servePrecompiled &&
          (← missingDeps ws).isEmpty then
        return (rec.setup, true)
  return (← searchPath p ws file timeoutMs header? cad, false)

/-- The limit for a question to Lake that runs behind the engine of a file without the CAD library,
and that the marks of the file wait for. Over Mathlib, Lake can need more than half a minute on a
machine that is busy. The two questions of a `module` header (`setupFileAt`) run beside each other
under this one limit. After it, the file has no mark, and the message says that Restart Engine asks
again. -/
def behindTimeoutMs : Nat := 180000

/-- The limit for a question behind an engine that the marks of the file wait for. With `cad` (the
file has the CAD library of the app) it is that of the other lookups, because a CAD result waits
for it too. -/
def behindLimitMs (cad : Bool) : Nat := if cad then lookupLimitMs else behindTimeoutMs

/-- The check of the file itself behind an engine that started from a kept answer or from the
record: `setup-file` in the scheduling class `qos`. An answer without a warning is cached for the
file (`SetupResult.keeps`). As for a full lookup, it gets the library directories of the project and
the source path of the record. It is also merged into the record (`ProjectRecord.merge`). `header?`
and `cad` are as in `runSetupFile`, and an answer for a header is not kept. -/
def checkFile {e : Ideil.Rt.Permit.For} (p : Ideil.Rt.Permit e)
    (ws : Workspace) (file : System.FilePath) (timeoutMs : Nat := lookupLimitMs)
    (header? : Option ModuleHeader := none) (cad : Bool := false)
    (qos : Ideil.Rt.IO.SpawnQos := .utility) : IO SetupResult := do
  let file ← absolutize file
  let real ← Ideil.Rt.IO.physicalPath file
  let header ← headerOf file
  let (r, named) ← askSetup p ws (← lakeFor ws) file timeoutMs (qos := qos)
    (header? := header?) (cad := cad)
  if r.warning?.isSome then return r
  let rec? ← record? ws
  let libs ← projectLibDirs ws
  if (← stampOf ws.root) != r.stamp then return { warning? := some (settingsChanged ws) }
  let path := searchPathOf ((rec?.map (·.leanPath)).getD #[]) r.searchPath libs
  let r ← r.exact path named
  let r := { r with searchPath := path, srcPath := (rec?.map (·.srcPath)).getD #[] }
  if header?.isNone then putCache ws file real header r
  if let some rec := rec? then putRecord (rec.merge r)
  return r

/-! ## A late answer -/

/-- What a file's late answer means for its engine, which started with another setup. -/
inductive LateVerdict where
  /-- The engine lacks nothing. Nothing visible occurs. -/
  | same
  /-- The answer is a warning (imports not built, Lake failed): it is shown, late. -/
  | warn (w : String)
  /-- The file uses `.olean` roots or shared libraries that the engine did not start with. The
  engine restarts one time with the setup of the file itself, and the status line gives the reason.
  -/
  | restart (why : String)
  deriving Repr, Inhabited, BEq

/-- The status-line reason for a restart: `roots` folders and `libs` libraries were missing, and
(`options`) the file's own options differ from those it started with, or (`arts`) the build
files that Lake names for its imports differ. -/
def restartReason (roots libs : Nat) (options : Bool := false) (arts : Bool := false) : String :=
  let part (n : Nat) (one many : String) : List String :=
    if n == 0 then [] else [s!"{n} {if n == 1 then one else many}"]
  let what := ", ".intercalate
    (part roots ".olean folder" ".olean folders" ++
      part libs "precompiled library" "precompiled libraries")
  let missing := s!"engine restarted: this file needs {what} its quick start did not have"
  let others := (if options then ["Lake options"] else []) ++
    (if arts then ["compiled files"] else [])
  if others.isEmpty then missing
  else if what.isEmpty then
    s!"engine restarted: this file's {" and ".intercalate others} differ from its quick start's"
  else s!"{missing}, and other {" and ".intercalate others}"

/-- `lateVerdict started late`: the verdict for an engine that started with `started`. The paths are
compared as they are (`judge` makes them canonical first). Only what the engines use counts: the
roots, the shared libraries (`dynlibs` and `plugins`), the options and the build products that Lake
names outside the search path (`importArts`: a file in the artifact cache is named by its content,
so other files are another build, and a module with two files is imported from the one that is
named). -/
def lateVerdict (started late : SetupResult) : LateVerdict :=
  match late.warning? with
  | some w => .warn w
  | none =>
    let roots := late.searchPath.filter (!started.searchPath.contains ·)
    let libs := (late.dynlibs ++ late.plugins).filter
      (!(started.dynlibs ++ started.plugins).contains ·)
    let opts := late.options != started.options
    let arts := late.importArts != started.importArts
    if roots.isEmpty && libs.isEmpty && !opts && !arts then .same
    else .restart (restartReason roots.size libs.size opts arts)

/-- `lateVerdict` with the physical path of each folder and library (`Ideil.Rt.IO.physicalPath`), so
that `/tmp/p` and `/private/tmp/p` are one folder. An engine whose search path leads to another file
than Lake names for a module lacks that file (`SetupResult.ledBy`). -/
def judge (started late : SetupResult) : IO LateVerdict := do
  let real (ps : Array System.FilePath) : IO (Array System.FilePath) :=
    ps.mapM Ideil.Rt.IO.physicalPath
  let c (r : SetupResult) : IO SetupResult := do
    return { r with searchPath := ← real r.searchPath, dynlibs := ← real r.dynlibs,
                    plugins := ← real r.plugins }
  match lateVerdict (← c started) (← c late) with
  | .same =>
    if ← late.ledBy started.searchPath then return .same
    return .restart (restartReason 0 0 (arts := true))
  | v => return v

/-- Forget the cached answers and the record of the workspace at `root`, for each spelling of its
folder (after a build, the next lookup asks Lake again). -/
def invalidate (root : System.FilePath) : IO Unit := do
  let real ← Ideil.Rt.IO.physicalPath root
  cache.modify (·.filter fun e => e.root != root && e.real.1 != real)
  records.modify (·.filter fun r => r.root != root && r.realRoot != real)

end Ideil.Project
