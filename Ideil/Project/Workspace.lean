/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Lean.Util.Path
import Ideil.Rt.IO
import Ideil.Rt.Sysroot
import Ideil.Project.ElanToolchain
import Ideil.Engine.External.Limits
import Ideil.Lang.Toml

/-!
# Lake workspace detection

`find? file` walks up from the directory of the file to the nearest directory that holds
`lakefile.lean` or `lakefile.toml`. The walk follows the physical path of that directory
(`Ideil.Rt.IO.physicalPath`), so a file has one workspace for each spelling of the path to it. Only
the name of the file itself is not followed when it is a symbolic link: a link to a file belongs to
the directory that holds the link. When the physical path goes through no workspace, the walk
follows the path as it is spelled. Thus a folder of sources outside each project belongs to the
project that reaches it by a link, as for Lake. `find?` reads `lean-toolchain` there. It resolves
the name as elan resolves it (`ElanToolchain.resolveName`: the short form `v4.34.1`, a channel such
as `stable`). A workspace without that file takes the toolchain that elan uses for its folder
(`Ideil.Project.ElanToolchain.forDir`: the default of elan, an override, a `lean-toolchain` above
it). This is what `lake build` in a terminal and VS Code do. `Workspace.origin` records where the
toolchain came from. A caller that uses only the root (the trust check) gives
`toolchain := false`, and gets none of that.

`find?` reads each file with `Ideil.Rt.IO.readControl` (a regular file, never through a symbolic
link, without blocking, bounded). It runs on the UI thread, before the folder is trusted. Thus a
crafted `lean-toolchain` or lakefile (a FIFO, a link to a device, a very large file) cannot stall
or exhaust it.

Lake itself is not linked. All that is specific to Lake goes through the `lake` subprocess
(`Ideil.Project.Setup`, `Ideil.Project.Build`).

## Main definitions

* `Workspace`, `find?`: a Lake workspace and its detection.
* `ToolchainOrigin`: the toolchain is the `lean-toolchain` of the workspace, the choice of elan
  for a folder without one, or none.
* `toolchainBin?`, `binDir`: the `bin/` of the toolchain that a workspace asks for.
* `parseToolchain`, `toolchainDir?`, `Workspace.toolchainProblem?`: a `lean-toolchain` that names
  no usable toolchain, and the one directory under `toolchains/` of one that does.
* `Workspace.blueprint?`, `versoMarker?`: the Verso blueprint of the workspace, if there is one.
* `Workspace.latexBlueprint?`, `latexBlueprintAt?`, `LatexBlueprint.texFiles`: a LaTeX blueprint
  in the layout of leanblueprint (recognized, never built).

## Toolchain

A workspace on IDEiL's Lean release uses the same validated root as the engine, including
for Lake. Other releases use their installation under elan. `Workspace.toolchainProblem?`
refuses an unresolved or missing project toolchain. The engine can then serve the file outside
the project, but the Lake lookups and the builds cannot use that fallback.

## References

* `docs/design/engine-pool-and-lake.md`: why Lake runs as a subprocess.
-/

namespace Ideil.Project

/-- The toolchain IDEiL is pinned to. -/
def ideilToolchain : String := "leanprover/lean4:v4.36.0"

/-- Where a workspace's toolchain (`Workspace.toolchain?`) comes from. -/
inductive ToolchainOrigin where
  /-- The workspace's own `lean-toolchain` file (also a record made without `find?`). -/
  | file
  /-- No `lean-toolchain`: the toolchain elan picks for the folder, for `reason` (`elan's
  default`, `elan's override for /x`, `the lean-toolchain of /x`, `ELAN_TOOLCHAIN`). -/
  | elan (reason : String)
  /-- No `lean-toolchain`, and elan names no toolchain for the folder (`why`). -/
  | unresolved (why : String)
  /-- The workspace's `lean-toolchain` is there but is not read (`why`: not a regular file, larger
  than `Ideil.Rt.IO.controlFileMax`). -/
  | unreadable (why : String)
  /-- IDEiL did not look for the toolchain (`find? (toolchain := false)`, for callers that use only
  the root). Each use of it refuses (`Workspace.toolchainProblem?`). -/
  | notRead
  deriving Repr, Inhabited, BEq

/-- A Lake workspace: the directory that holds a lakefile, and what was read there. Two of them are
equal when they are one directory with the same toolchain (`Workspace.instBEq`). -/
structure Workspace where
  /-- Absolute directory that holds the lakefile. It is spelled as in the path that the workspace
  was found for (`spelledIn`), or it is the physical path when that path does not go through it. -/
  root : System.FilePath
  /-- `lakefile.lean` or `lakefile.toml`. -/
  lakefile : System.FilePath
  /-- Package name from the lakefile (best effort, else the directory name). -/
  name : String
  /-- The toolchain that `lean-toolchain` names, resolved as elan resolves it
  (`ElanToolchain.resolveName`). A text that names no toolchain is kept as written, trimmed.
  Without the file, it is the toolchain that elan picks for the folder (`origin`). It is `none`
  when there is neither, or when it is not read (`origin`). -/
  toolchain? : Option String
  /-- Where `toolchain?` comes from. -/
  origin : ToolchainOrigin := .file
  /-- The physical path of `root` when the workspace was found (`Ideil.Rt.IO.physicalPath`): the
  directory itself, for each spelling of `root`. A record made without `find?` has `root` here. -/
  realRoot : System.FilePath := root
  deriving Repr, Inhabited

namespace Workspace

/-- Two workspaces are equal when they are the same directory (`realRoot`) with the same lakefile
and the same toolchain from the same place. The spelling of `root` does not count, nor does `name`,
which can come from that spelling. Thus `/tmp/p` and `/private/tmp/p` are one workspace, and a
symbolic link that leads to a different directory than before gives a different one. -/
instance instBEq : BEq Workspace where
  beq a b := a.realRoot == b.realRoot && a.lakefile.fileName == b.lakefile.fileName &&
    a.toolchain? == b.toolchain? && a.origin == b.origin

/-- The path of the `lake-manifest.json` of the workspace (the file possibly does not exist). -/
def manifest (w : Workspace) : System.FilePath := w.root / "lake-manifest.json"

/-- The project's toolchain differs from IDEiL's (shown in the status bar). -/
def foreignToolchain? (w : Workspace) : Option String :=
  match w.toolchain? with
  | some t => if t == ideilToolchain || t.isEmpty then none else some t
  | none => none

/-- Short form for the status bar: `leanprover/lean4:v4.36.0` → `v4.36.0`. -/
def shortToolchain (t : String) : String :=
  match t.splitOn ":" with
  | [_, v] => v
  | _ => t

/-- Why elan chose the toolchain of the workspace (`ToolchainOrigin.elan`), for the messages. It is
empty when the workspace names the toolchain itself. -/
def elanReason (w : Workspace) : String :=
  match w.origin with
  | .elan r => r
  | _ => ""

end Workspace

/-- `p` as an absolute path (a relative one is taken from the current directory), without empty, `.`
and `..` components. The other components stay as they are spelled, also a symbolic link. IDEiL
follows a `..` as the system does: after a link, it leaves the directory that the link leads to.
Thus the parents of the result are the directories that hold the file, and `proj/../A.lean` is not
in `proj`. A path with a `..` after something that is not a directory leads nowhere, and is only
made absolute. -/
def absolutize (p : System.FilePath) : IO System.FilePath := do
  let abs ← if p.isAbsolute then pure p else pure ((← IO.currentDir) / p)
  let parts := abs.components.drop 1
  unless parts.any fun c => c.isEmpty || c == "." || c == ".." do return abs
  -- the components kept so far, the last one first
  let mut kept : List String := []
  let path (cs : List String) : System.FilePath := "/" ++ "/".intercalate cs.reverse
  for c in parts do
    if c.isEmpty || c == "." then continue
    if c != ".." then
      kept := c :: kept
      continue
    let dir := path kept
    unless ← Ideil.Rt.IO.isDir dir do return abs
    if ← Ideil.Rt.IO.isLink dir then
      kept := ((← Ideil.Rt.IO.physicalPath dir).components.drop 1).reverse
    kept := kept.drop 1
  return path kept

/-- IDEiL reads at most this many bytes of a lakefile for the package name (`parsePackageName`). The
name comes before the first table or declaration. -/
def lakefileProbeBytes : Nat := 64 * 1024

/-- The package name of a lakefile whose text is `text`. A `lakefile.toml` is read as Lake reads it
(`Ideil.Lang.Toml.read?`): the string `name` of its root table, `none` when the reader refuses the
text or the root has no such string. A text as long as the probe (`lakefileProbeBytes`), which can
be the start of a longer file, is read up to its last line break when the whole of it is refused:
a root key such as the name comes before the first table header, and a start that the reader
accepts gives the name that the whole file has when Lake accepts it. A `lakefile.lean` gives the
`x` of its line `package x` or `package «x»`. -/
def parsePackageName (lakefile : System.FilePath) (text : String) : Option String := Id.run do
  if lakefile.extension == some "toml" then
    let name (t : String) : Option String :=
      (Ideil.Lang.Toml.read? t).bind fun root => (Ideil.Lang.Toml.find? root "name").bind (·.str?)
    if let some n := name text then return some n
    if text.utf8ByteSize < lakefileProbeBytes then return none
    let lines := text.splitOn "\n"
    return name ("\n".intercalate lines.dropLast ++ "\n")
  let unq (s : String) : String :=
    ((s.trimAscii.toString.dropWhile (fun c => c == '"' || c == '«')).toString.takeWhile
      (fun c => c != '"' && c != '»' && c != ' ' && c != '\n')).toString
  for l in text.splitOn "\n" do
    let l := l.trimAscii.toString
    if l.startsWith "package " then
      return some (unq (l.drop 8).toString)
  return none

/-- elan's directory name for a toolchain spec. -/
def elanDirName (t : String) : String :=
  (t.replace "/" "--").replace ":" "---"

/-- The toolchain that a `lean-toolchain` file names (its text, trimmed), or why it names none. The
text must be one line of letters, digits and `._:/+-` that does not start with `.`. The forms of
elan are `leanprover/lean4:v4.36.0`, `v4.36.0`, `stable`, `nightly-2026-01-01` and a linked name.
A name that starts with `.` (`.`, `..`) makes the directory of elan for it a path out of
`toolchains/`, not a directory in it. -/
def parseToolchain (text : String) : Except String String :=
  let t := text.trimAscii.toString
  let ok (c : Char) := c.isAlphanum || "._:/+-".contains c
  if t.isEmpty then .error "lean-toolchain is empty"
  else if t.contains '\n' then .error "lean-toolchain has more than one line"
  else if t.length > 200 || !t.all ok then
    .error s!"lean-toolchain does not name a toolchain: `{(t.take 40).toString}`"
  else if t.startsWith "." then
    .error s!"lean-toolchain names a path, not a toolchain: `{(t.take 40).toString}`"
  else .ok t

/-- True if `d` is one path component that stays where it is put. Such a component is not empty, not
`.` or `..`, and has no `/` and no NUL. -/
def isOneComponent (d : String) : Bool :=
  !d.isEmpty && d != "." && d != ".." && !d.contains '/' && !d.contains '\u0000'

/-- The directory under elan's `toolchains/` for the text of a `lean-toolchain` file: `none`
unless `parseToolchain` accepts it and its `elanDirName` is one path component. -/
def toolchainDir? (text : String) : Option String :=
  match parseToolchain text with
  | .error _ => none
  | .ok t =>
    let d := elanDirName t
    if isOneComponent d then some d else none

/-- The toolchain of the workspace at `dir` and where it comes from (`Workspace.toolchain?`,
`Workspace.origin`). It is its `lean-toolchain`, read with `Ideil.Rt.IO.readControl` and resolved
as elan resolves it. Else it is the choice of elan for the folder. -/
def toolchainAt (dir : System.FilePath) : IO (Option String × ToolchainOrigin) := do
  match ← Ideil.Rt.IO.readControl (dir / "lean-toolchain") with
  | .ok b =>
    -- read lossily: a file of any bytes is a (malformed) toolchain, never an exception
    let text := (Ideil.Rt.IO.decodeLossy b).trimAscii.toString
    match parseToolchain text with
    | .ok t => return (some (← ElanToolchain.resolveName t), .file)
    | .error _ => return (some text, .file)
  | .refused why => return (none, .unreadable why)
  | .absent =>
    -- no `lean-toolchain`: the toolchain elan picks for the folder, as `lake build` in a
    -- terminal uses it (read only: elan is never run)
    match ← ElanToolchain.forDir dir with
    | .ok (t, reason) => return (some t, .elan reason)
    | .error why => return (none, .unresolved why)

/-- The directory with the physical path `real` as it is spelled in the absolute path `path`: the
nearest of `path` and its parents that leads to `real`. It is `real` itself when there is none, for
example when a symbolic link in `path` leads into that directory from another place. -/
def spelledIn (path real : System.FilePath) : IO System.FilePath := do
  let mut d := path
  for _ in [0:64] do
    if d == real || (← Ideil.Rt.IO.physicalPath d) == real then return d
    let some up := d.parent | break
    if up == d then break
    d := up
  return real

/-- The directory of `path` as an absolute path (`absolutize`): `path` itself when it is a directory
(or a symbolic link to one), else the directory that holds it. -/
def folderOf (path : System.FilePath) : IO System.FilePath := do
  let abs ← absolutize path
  if ← abs.isDir then return abs
  return abs.parent.getD (← IO.currentDir)

/-- The nearest of `dir` and its parents that holds a lakefile, with the name of the lakefile. The
parents are those of `dir` as it is spelled. A symbolic link in `dir` is not resolved for them. -/
def lakeFolder? (dir : System.FilePath) : IO (Option (System.FilePath × String)) := do
  let mut d := dir
  for _ in [0:64] do
    for lf in ["lakefile.lean", "lakefile.toml"] do
      if ← (d / lf).pathExists then return some (d, lf)
    let some up := d.parent | break
    if up == d then break
    d := up
  return none

/-- The Lake workspace in the directory with the physical path `realRoot`, spelled `root`, whose
lakefile has the name `lakefile`. With `toolchain := false`, IDEiL does not look for the toolchain
(`ToolchainOrigin.notRead`). -/
def workspaceAt (root realRoot : System.FilePath) (lakefile : String) (toolchain : Bool := true) :
    IO Workspace := do
  let text ← Ideil.Rt.IO.readControlText (realRoot / lakefile) lakefileProbeBytes
    (truncate := true)
  let (toolchain?, origin) ← if toolchain then toolchainAt realRoot
    else pure (none, ToolchainOrigin.notRead)
  return { root, lakefile := root / lakefile, toolchain?, origin, realRoot,
           name := (parsePackageName lakefile text).getD (realRoot.fileName.getD "") }

/-- The nearest enclosing Lake workspace of `file` (a directory: itself or an ancestor), or `none`.
The search starts at the physical path of the directory that holds `file` and follows the parents of
that path. Thus the letter case, an accent, `/tmp` and a symbolic link to a directory make no
difference: one file in one place has one workspace. A `file` that is itself a symbolic link to a
file is not followed. It belongs to the directory that holds the link.

When that directory is in no workspace, the search follows the parents of the path as it is spelled.
Thus a folder outside each project that a project reaches by a symbolic link belongs to that
project, as it does for Lake. The code of such a file comes from another place than the project, so
workspace trust asks about the two (`Ideil.Project.Trust.codeSubjects`).

With `toolchain := false`, IDEiL does not look for the toolchain (`ToolchainOrigin.notRead`). This
is for callers that use only the root. -/
def find? (file : System.FilePath) (toolchain : Bool := true) : IO (Option Workspace) := do
  let start ← folderOf file
  if let some (dir, lf) ← lakeFolder? (← Ideil.Rt.IO.physicalPath start) then
    return some (← workspaceAt (← spelledIn start dir) dir lf toolchain)
  let some (dir, lf) ← lakeFolder? start | return none
  return some (← workspaceAt dir (← Ideil.Rt.IO.physicalPath dir) lf toolchain)

/-- The installed tools for the project's release. For IDEiL's release use the validated
root of the engine, even when a different installation occupies the pinned elan directory.
Other releases may use their own tools but never the manager as a tool. -/
def toolchainBin? (w : Workspace) : IO (Option System.FilePath) := do
  let some t := w.toolchain? | return none
  if t == ideilToolchain then
    return (← Ideil.Rt.findSysroot).toOption.map (· / "bin")
  let some d := toolchainDir? t | return none
  let some home ← Ideil.Rt.elanHome? | return none
  let bin := home / "toolchains" / d / "bin"
  let .ok lean ← (Ideil.Rt.IO.stat (bin / "lean")).toBaseIO | return none
  if ← Ideil.Rt.isLauncher bin "lean" lean then return none
  if let .ok lake ← (Ideil.Rt.IO.stat (bin / "lake")).toBaseIO then
    if ← Ideil.Rt.isLauncher bin "lake" lake then return none
  return some bin

/-- Why the toolchain of the workspace cannot be used. The result is `none` when it can be used: the
toolchain of IDEiL, or one installed under elan. The reasons are these:

* the file is malformed or not read, or names a toolchain that is not installed;
* without the file, elan names no toolchain for the folder, or one that is not installed;
* always, for a workspace found without its toolchain (`ToolchainOrigin.notRead`).

Builds and Lake lookups refuse to run on a toolchain other than that of the project, because that
rebuilds each package with it. -/
def Workspace.toolchainProblem? (w : Workspace) : IO (Option String) := do
  match w.origin with
  | .unresolved why => return some (Ideil.Engine.External.Limits.noToolchain why)
  | .unreadable why => return some s!"cannot resolve the toolchain of {w.root}: {why}"
  | .notRead => return some s!"the toolchain of {w.root} was not looked up"
  | _ => pure ()
  if w.toolchain?.getD ideilToolchain == ideilToolchain then
    if let .error why ← Ideil.Rt.findSysroot then return some (Ideil.Rt.sysrootMissing why)
  let some text := w.toolchain? | return none
  if let .elan reason := w.origin then
    if text == ideilToolchain || (← toolchainBin? w).isSome then return none
    return some (Ideil.Engine.External.Limits.elanNotInstalled text reason)
  match parseToolchain text with
  | .error why =>
    return some s!"cannot resolve the toolchain of {w.root}: {why}"
  | .ok t =>
    if t == ideilToolchain then return none
    if (← toolchainBin? w).isSome then return none
    return some s!"cannot resolve the toolchain `{t}` of {w.root}: not installed \
      (elan toolchain install {t})"

/-- The variables through which the server of Lean and Lake pick a toolchain, a worker, a `lake` or
search paths other than their own. These are `LEAN_SYSROOT`, `LEAN_WORKER_PATH`, `LAKE`,
`LAKE_HOME`, `LAKE_OVERRIDE_LEAN`, `LEAN`, `LEAN_GITHASH`, `LEAN_PATH` and `LEAN_SRC_PATH`.
`toolchainEnv` keeps each of them from the environment of IDEiL away from a process run for a
project. -/
def toolchainVars : Array String :=
  #["LEAN_SYSROOT", "LEAN_WORKER_PATH", "LAKE", "LAKE_HOME", "LAKE_OVERRIDE_LEAN", "LEAN",
    "LEAN_GITHASH", "LEAN_PATH", "LEAN_SRC_PATH"]

/--  The environment overrides of a Lean or Lake process run for a project on a toolchain. The root
of the toolchain (the folder that holds `bin/` and `lib/lean/`) is `root`:

* `LEAN_SYSROOT` is `root`. Thus the server of Lean starts its file workers and their
  `lake setup-file` from that toolchain.
* each other variable of `toolchainVars` is unset. Thus nothing inherited from the environment of
  IDEiL sends the process, or a worker that it starts, to a different toolchain.

A caller adds `LEAN_PATH` and `LEAN_SRC_PATH` when it has those of the project. In
`Ideil.Rt.IO.SpawnArgs.env`, a value that is set wins over an unset. -/
def toolchainEnv (root : System.FilePath) : Array (String × Option String) :=
  toolchainVars.map fun k => (k, if k == "LEAN_SYSROOT" then some root.toString else none)

/-- `toolchainEnv` for the toolchain of the program `exe` (`<root>/bin/lean`, `<root>/bin/lake`). -/
def toolchainEnvFor (exe : System.FilePath) : Array (String × Option String) :=
  toolchainEnv ((exe.parent.bind (·.parent)).getD "/")

/-- `bin/` used for this workspace: the project's toolchain if installed, else ours. Lake is never
run from the fallback: `Ideil.Project.lakeFor` and the builds refuse a workspace with a
`Workspace.toolchainProblem?`. -/
def binDir (w? : Option Workspace) : IO System.FilePath := do
  if let some w := w? then
    if let some b ← toolchainBin? w then return b
  return (← Ideil.Rt.sysroot) / "bin"

/-! ## Blueprints: Verso and LaTeX -/

/-- A Verso blueprint in a workspace (`Workspace.blueprint?`). -/
structure BlueprintInfo where
  /-- The workspace root (`lake exe vbp build` runs there). -/
  root : System.FilePath
  /-- The marker that detected it: `BlueprintMain.lean` / `VbpMain.lean` at the root, or
  `lake-manifest.json` when only the manifest names `VersoBlueprint`. -/
  mainFile : System.FilePath
  /-- Where `vbp build` writes the site: `<root>/_out/site/html-multi`. -/
  outDir : System.FilePath
  deriving Repr, Inhabited, BEq

/-- Where `vbp build` writes the multi-page site. -/
def blueprintOutDir (root : System.FilePath) : System.FilePath :=
  root / "_out" / "site" / "html-multi"

/-- The marker of a Verso blueprint in the project at `root`: `BlueprintMain.lean` or
`VbpMain.lean` at the root, else `lake-manifest.json` when it names `"VersoBlueprint"`. A
`blueprint/` folder alone is not one: a LaTeX blueprint (`latexBlueprintAt?`) has one too. -/
def versoMarker? (root : System.FilePath) : IO (Option System.FilePath) := do
  for f in ["BlueprintMain.lean", "VbpMain.lean"] do
    if ← Ideil.Rt.IO.fileExists (root / f) then return some (root / f)
  let manifest := root / "lake-manifest.json"
  if ← Ideil.Rt.IO.fileExists manifest then
    let text ← try Ideil.Rt.IO.readFile manifest catch _ => pure ""
    if (text.splitOn "\"VersoBlueprint\"").length > 1 then return some manifest
  return none

/-- The workspace's Verso blueprint, if any (`versoMarker?`). -/
def Workspace.blueprint? (w : Workspace) : IO (Option BlueprintInfo) := do
  let some m ← versoMarker? w.root | return none
  return some { root := w.root, mainFile := m, outDir := blueprintOutDir w.root }

/-- A LaTeX blueprint in the layout of leanblueprint (`latexBlueprintAt?`). IDEiL does not build it.
Its TeX is what the LaTeX column of a generated site reads. -/
structure LatexBlueprint where
  /-- The workspace root. -/
  root : System.FilePath
  /-- The blueprint folder: `<root>/blueprint`. -/
  dir : System.FilePath
  /-- Where its TeX lives: `<root>/blueprint/src`, or the folder itself when it has no `src/`. -/
  srcDir : System.FilePath
  /-- The file that identified it: one of `latexMarkers`, or a TeX file with a `\lean{…}`. -/
  marker : System.FilePath
  deriving Repr, Inhabited, BEq

/-- The files of leanblueprint's layout in `blueprint/src/` (any one identifies the folder). -/
def latexMarkers : Array String := #["web.tex", "plastex.cfg", "content.tex"]

/-- At most this many TeX files are read when no marker file names the layout. -/
def latexScanFiles : Nat := 64

/-- TeX files larger than this are not read for a `\lean{` macro. -/
def latexScanBytes : Nat := 4 * 1024 * 1024

/-- The `.tex` files under `dir` (and one level of folders below it), sorted, at most `limit`.
Symbolic links to folders are not followed. -/
def texFilesIn (dir : System.FilePath) (limit : Nat := 10000) : IO (Array System.FilePath) := do
  let names ← try Ideil.Rt.IO.listDir dir catch _ => pure #[]
  let mut out := #[]
  let mut subs := #[]
  for n in names do
    let p := dir / n
    if n.endsWith ".tex" then out := out.push p
    else if !n.startsWith "." then
      if ← Ideil.Rt.IO.isRealDir p then subs := subs.push p
  for d in subs do
    for n in ← (try Ideil.Rt.IO.listDir d catch _ => pure #[]) do
      if n.endsWith ".tex" then out := out.push (d / n)
  return out.extract 0 limit

/-- True if TeX `text` uses the `\lean{…}` macro of leanblueprint. -/
def hasLeanMacro (text : String) : Bool := (text.splitOn "\\lean{").length > 1

/-- The LaTeX blueprint of the project at `root`, if there is one. This is a `blueprint/` folder in
the layout of leanblueprint, with one of these:

* one of `latexMarkers` in its `src/` (or in the folder itself);
* else a TeX file there with a `\lean{…}` macro (`texFilesIn`, at most `latexScanFiles` files of
  at most `latexScanBytes`).

It only reads files. Nothing of the project runs. -/
def latexBlueprintAt? (root : System.FilePath) : IO (Option LatexBlueprint) := do
  let dir := root / "blueprint"
  unless ← Ideil.Rt.IO.isRealDir dir do return none
  let srcDir := if ← Ideil.Rt.IO.isRealDir (dir / "src") then dir / "src" else dir
  for m in latexMarkers do
    if ← Ideil.Rt.IO.fileExists (srcDir / m) then
      return some { root, dir, srcDir, marker := srcDir / m }
  for f in ← texFilesIn srcDir latexScanFiles do
    let small ← try pure (decide ((← Ideil.Rt.IO.stat f).size ≤ latexScanBytes))
      catch _ => pure false
    if !small then continue
    let text ← try Ideil.Rt.IO.readFile f catch _ => pure ""
    if hasLeanMacro text then return some { root, dir, srcDir, marker := f }
  return none

/-- The LaTeX blueprint of the workspace, if there is one (`latexBlueprintAt?`). A workspace can
have both a Verso blueprint and a LaTeX one. Blueprint: Build builds the Verso one. -/
def Workspace.latexBlueprint? (w : Workspace) : IO (Option LatexBlueprint) :=
  latexBlueprintAt? w.root

/-- The TeX files of a LaTeX blueprint (`texFilesIn` its `srcDir`), sorted. -/
def LatexBlueprint.texFiles (b : LatexBlueprint) : IO (Array System.FilePath) :=
  texFilesIn b.srcDir

end Ideil.Project
