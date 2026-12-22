/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean.Data.Name
import Lean.Data.NameMap
import Lean.Util.Path
import Ideil.Rt.IO
import Ideil.Rt.Sysroot

/-!
# Module → source file, and module → compiled file

Go-to-definition uses the `.lean` file of a module. Lean's own `documentUriFromModule?`
searches `LEAN_SRC_PATH` and `IO.appDir/../src/lean`. For IDEiL, that is its own `bin` directory, so
each toolchain target is lost. Thus, `resolve?` searches roots that IDEiL selects:

1. `LEAN_SRC_PATH` from the environment;
2. the `lake env printenv LEAN_SRC_PATH` of the workspace (`SetupResult.srcPath`);
3. when Lake gave nothing: the workspace root and `.lake/packages/*`;
4. the `src/lean/lake` and `src/lean` of the sysroot.

`roots` puts the roots in that order. `IO.appDir` is never used.

A `Finder` tells which folders of a search path hold the compiled file of a module, or Lake's record
of its build. Lake keeps the old ones when a module moves to another package or is taken away. An
import by the search path reads the file of the first folder that has the first component of the
module's name, whichever file Lake means.
-/

namespace Ideil.Engine.SrcPath

open System

/-- The first root that contains `mod` as a `.lean` file. The function tries each root alone with
`SearchPath.findModuleWithExt`. The function does not give it all the roots at one time. With all
the roots, that function stops at the first root that only has a directory with the name of the
package (`findWithExt`). -/
def resolve? (roots : Array FilePath) (mod : Lean.Name) : IO (Option FilePath) := do
  for r in roots do
    if let some p ← Lean.SearchPath.findModuleWithExt [r] "lean" mod then return some p
  return none

/-- Entries of a `:`-separated path variable, empty ones dropped. -/
def splitPath (s : String) : Array FilePath :=
  ((s.trimAscii.toString.splitOn SearchPath.separator.toString).filter (!·.isEmpty)).toArray.map
    (·: String → FilePath)

/-- The workspace root and every `ws.root/.lake/packages/*` directory. -/
def workspaceFallback (root : FilePath) : IO (Array FilePath) := do
  let mut out := #[root]
  let pkgs := root / ".lake" / "packages"
  if ← pkgs.isDir then
    let entries ← pkgs.readDir
    for e in entries.qsort (·.fileName < ·.fileName) do
      if ← e.path.isDir then out := out.push e.path
  return out

/-- Project part of the roots: Lake's `LEAN_SRC_PATH` when it printed one (relative
entries are relative to the workspace root), else `workspaceFallback`. -/
def projectRoots (root : FilePath) (lakeSrcPath : Array FilePath) : IO (Array FilePath) := do
  if lakeSrcPath.isEmpty then workspaceFallback root
  else return lakeSrcPath.map fun p => if p.isAbsolute then p else root / p

/-- The full search order: `LEAN_SRC_PATH` from the environment, then `project` (see `projectRoots`,
and `#[]` outside a workspace), then the sources of the sysroot. -/
def roots (project : Array FilePath := #[]) : IO (Array FilePath) := do
  let env := match ← IO.getEnv "LEAN_SRC_PATH" with
    | some s => splitPath s
    | none => #[]
  let sys ← Ideil.Rt.sysroot
  let mut out : Array FilePath := #[]
  for p in env ++ project ++ #[sys / "src" / "lean" / "lake", sys / "src" / "lean"] do
    unless out.contains p do out := out.push p
  return out

/-! ## The compiled files of a module -/

/-- True if `olean` is where a search path entry leads for module `mod`: its path ends with the
module's own (`A/B.olean` for `A.B`, by whole components). A file in Lake's artifact cache is named
by its content and is not. -/
def atModulePath (mod : Lean.Name) (olean : FilePath) : Bool :=
  let rel := "/".intercalate (mod.components.map (·.toString (escape := false))) ++ ".olean"
  olean.toString.endsWith ("/" ++ rel)

/-- The search path entry of an `.olean` that is at the path of module `mod`: `A/B/C.olean` taken
away. -/
def oleanRoot (mod : Lean.Name) (olean : FilePath) : FilePath := Id.run do
  let mut p := olean
  for _ in mod.components do
    p := p.parent.getD p
  return p

/-- The folders of a search path, or of the sources of a project, with what was found out about
them. -/
structure Finder where
  /-- The physical path of each folder, in the order of the search path. A folder in two spellings
  is there one time. -/
  dirs : Array FilePath
  /-- The folders that hold a package, by the first component of a module and the extension of the
  files (`holders`). -/
  held : IO.Ref (Lean.NameMap (Array FilePath))
  /-- The physical path of each folder that was asked about, by its spelling. -/
  real : IO.Ref (Array (FilePath × FilePath))

namespace Finder

/-- The finder of the search path `dirs`. -/
def of (dirs : Array FilePath) : IO Finder := do
  let mut out := #[]
  for d in dirs do
    let r ← Ideil.Rt.IO.physicalPath d
    unless out.contains r do out := out.push r
  return { dirs := out, held := ← IO.mkRef {}, real := ← IO.mkRef #[] }

/-- The physical path of `dir`. -/
def physical (f : Finder) (dir : FilePath) : IO FilePath := do
  if let some (_, r) := (← f.real.get).find? (·.1 == dir) then return r
  let r ← Ideil.Rt.IO.physicalPath dir
  f.real.modify (·.push (dir, r))
  return r

/-- The folders that have a folder or a file (with the extension `ext`) for the first component of
`mod`, in their order. An import takes the first of them, also when the module is not in it
(`Lean.SearchPath.findRootWithExt`). -/
def holders (f : Finder) (mod : Lean.Name) (ext : String := "olean") : IO (Array FilePath) := do
  let root := mod.getRoot
  let key := root.str ext
  if let some ds := (← f.held.get).find? key then return ds
  let pkg := root.toString (escape := false)
  let ds ← f.dirs.filterM fun d => do
    if ← (d / pkg).isDir then return true
    ((d / pkg).addExtension ext).pathExists
  f.held.modify (·.insert key ds)
  return ds

/-- True if the search path leads to the file of `mod` that is in the folder `dir`. -/
def leads (f : Finder) (mod : Lean.Name) (dir : FilePath) : IO Bool := do
  return (← f.holders mod)[0]? == some (← f.physical dir)

/-- True if a folder other than `dir` holds an `.olean` of `mod`. -/
def another (f : Finder) (mod : Lean.Name) (dir : FilePath) : IO Bool := do
  let ds ← f.holders mod
  if ds.size ≤ 1 then return false
  let dir ← f.physical dir
  ds.anyM fun d => do
    if d == dir then return false
    (Lean.modToFilePath d mod "olean").pathExists

/-- True if one of the folders, those of sources, holds the `.lean` file of `mod`. -/
def hasSource (f : Finder) (mod : Lean.Name) : IO Bool := do
  (← f.holders mod "lean").anyM fun d => (Lean.modToFilePath d mod "lean").pathExists

/-- The files of `mod` with the extension `ext` in all folders, in their order. -/
def files (f : Finder) (mod : Lean.Name) (ext : String) : IO (Array FilePath) := do
  ((← f.holders mod ext).map (Lean.modToFilePath · mod ext)).filterM (·.pathExists)

end Finder

/-- Where Lake writes the compiled files of a package by default, in the folder of the package. -/
def buildFolder : String := "/.lake/build/lib/lean"

/-- True if `dir` is the folder where Lake writes the compiled files of a package by default. -/
def isBuildFolder (dir : FilePath) : Bool :=
  dir.toString.endsWith buildFolder

/-- The folder of `builds` where Lake writes the compiled file of `mod`, by where the source of `mod`
is: of the packages in whose folder the source is, the innermost one. `sources` has the folders of
the sources of the project. The result is `none` when that does not tell: when no folder or more
than one has the source, or when the build folder is not the default one (`isBuildFolder`). -/
def ownFolder? (sources builds : Finder) (mod : Lean.Name) : IO (Option FilePath) := do
  let held ← sources.dirs.filterM fun d => (Lean.modToFilePath d mod "lean").pathExists
  let #[source] := held | return none
  let package (dir : FilePath) : String := (dir.toString.dropEnd buildFolder.length).toString
  let around := (builds.dirs.filter isBuildFolder).filter fun d =>
    (source.toString ++ "/").startsWith (package d ++ "/")
  return around.foldl (init := none) fun best? d =>
    if best?.all fun b => b.toString.length < d.toString.length then some d else best?

end Ideil.Engine.SrcPath
