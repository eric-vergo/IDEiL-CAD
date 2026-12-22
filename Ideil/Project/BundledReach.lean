/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean.Elab.ParseImportsFast
import Ideil.Project.Bundled
import Ideil.Project.BlueprintCache

/-!
# Do a project's imports reach a library?

`search` follows the `import` lines of the sources of a project's modules, in the project's source
folders and those of its packages, until it meets a module of a library of the app. Two parts of the
editor ask this of the sources, without a run of Lake:

* **The built-in engine.** The editor's own process links the CAD scene format, the modules of the
  layer `Scene` of the package `cadview` (`scripts/product-check.sh`,
  `docs/design/bundled-libraries.md`). The built-in engine runs a file's imports in that process.
  When the file's project has its own copy of the package (`Bundled.provides`) and the file's
  imports reach it, the interpreter could meet the editor's compiled declarations under the names of
  the project's own; the built-in engine refuses such a file (`EngineBridge.embeddedCadRefusal?`).
* **Build (F7).** The Lake of a toolchain cannot compile a module over a library of the app; the
  app's private Lake can (`Ideil.Project.buildLake`).

Lean's own modules (`Init`, `Lean`, `Std`, `Lake`) import no library of the app and are not
followed. A module whose source is not found, or whose name could name a file outside a source
folder, is not followed. The search stops at `maxModules` modules, without an answer.
-/

namespace Ideil.Project.Bundled

open System

/-- The module roots of Lean's own library, which import no library of the app. -/
def leanRoots : Array String := #["Init", "Lean", "Std", "Lake"]

/-- The most modules that `search` looks at before it gives up. -/
def maxModules : Nat := 20000

/-- The most bytes of a source that `search` reads for its header. -/
def headerBytes : Nat := 256 * 1024

/-- The folders that hold the sources of the modules of the workspace `ws`: its folder, the source
folders that its lakefile names, and the folders of the packages that Lake uses (`packageDirs`). -/
def sourceDirs (ws : Workspace) : IO (Array FilePath) := do
  let lakefile ← try Ideil.Rt.IO.readControlText ws.lakefile lakefileProbeBytes (truncate := true)
    catch _ => pure ""
  let (_, srcDirs) := lakefileDecls ws.lakefile lakefile
  return #[ws.root] ++ srcDirs.map (ws.root / ·) ++ (← packageDirs ws.root)

/-- The source file of the module `m` relative to a source folder: `A/B/C.lean` for `A.B.C`;
`none` for a name with a component that is empty or holds a `/`, a `\` or a guillemet, so that the
file is always inside the folder. -/
def sourceOf (m : String) : Option FilePath :=
  let cs := m.splitOn "."
  if cs.any fun c => c.isEmpty || c.any fun ch => ch == '/' || ch == '\\' || ch == '«' || ch == '»'
  then none
  else some (FilePath.mk ("/".intercalate cs ++ ".lean"))

/-- The modules that the source `p` imports, or `none` when nothing has this name. A link is read as
the file it leads to, as Lake reads it, and what is no regular file imports nothing. The header is
read by Lean's own parser from at most `headerBytes` bytes. One that this parser refuses, for
example since the text is cut inside a comment, is read as far as `BlueprintCache.parseImports`
can. -/
def sourceImports? (p : FilePath) : IO (Option (Array String)) := do
  let read (p : FilePath) := Ideil.Rt.IO.readControl p headerBytes (truncate := true)
  let bytes ← match ← read p with
    | .absent => return none
    | .ok bytes => pure bytes
    | .refused _ =>
      let some real ← ConfigDir.realPath? p.toString | return some #[]
      let .ok bytes ← read real | return some #[]
      pure bytes
  let text := Ideil.Rt.IO.decodeLossy bytes
  match ← (Lean.parseImports' text p.toString).toBaseIO with
  | .ok header => return some (header.imports.map (·.module.toString (escape := false)))
  | .error _ => return some (BlueprintCache.parseImports text)

/-- What `search` found. -/
inductive Reach where
  /-- No module on the way is one of a library. -/
  | nothing
  /-- `importer?` imports the module `m` of a library (`none`: the search started at `m`). -/
  | library (m : String) (importer? : Option String)
  /-- The search stopped at `maxModules` modules. -/
  | gaveUp
  deriving Repr, BEq, Inhabited

/-- Looks for a module whose root is in `roots`, from the modules `starts` along the imports of the
sources in `dirs`, the nearest first (see the module docstring). Beside each start stands what
imports it, if anything does. -/
def search (dirs : Array FilePath) (roots : Array String)
    (starts : Array (String × Option String)) : IO Reach := do
  let mut queue := starts
  let mut seen : Std.HashSet String := {}
  -- For each first component of a module's name, the folders that hold sources of that name. Most
  -- modules of a large library are then found with one look.
  let mut homes : Std.HashMap String (Array FilePath) := {}
  let mut i := 0
  while i < queue.size do
    let (m, importer?) := queue[i]!
    i := i + 1
    if seen.contains m then continue
    seen := seen.insert m
    if seen.size > maxModules then return .gaveUp
    let root := (m.splitOn ".").headD m
    if roots.contains root then return .library m importer?
    if leanRoots.contains root then continue
    let some rel := sourceOf m | continue
    unless homes.contains root do
      homes := homes.insert root (← dirs.filterM (holdsSource · root))
    for d in homes.getD root #[] do
      if let some imports ← sourceImports? (d / rel) then
        queue := queue ++ imports.map (·, some m)
        break
  return .nothing

/-- True if the imports `imports` reach a module whose root is in `roots`, through the sources
in `dirs` (`search`). A search that gave up counts as true: the careful answer. -/
def reaches (dirs : Array FilePath) (roots : Array String) (imports : Array String) : IO Bool :=
  return (← search dirs roots (imports.map (·, none))) != .nothing

end Ideil.Project.Bundled
