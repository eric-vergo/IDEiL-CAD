/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Project.Bundled
import Ideil.Project.BlueprintCache

/-!
# Does a file's import reach a library?

The editor's own process links the CAD scene format, the modules of the layer `Scene` of the
package `cadview` (`scripts/product-check.sh`, `docs/design/bundled-libraries.md`). The built-in
engine runs a file's imports in that process. When the file's project has its own copy of the
package (`Bundled.provides`) and the file's imports reach it, the interpreter could meet the
editor's compiled declarations under the names of the project's own; the built-in engine refuses
such a file (`EngineBridge.embeddedCadRefusal?`).

`reaches` follows the `import` lines of the file's header and of the sources of the modules it
imports, in the project's source folders and those of its packages, until it meets a root of the
library. Lean's own modules (`Init`, `Lean`, `Std`, `Lake`) import no library of the app and are
not followed. A module whose source is not found, or whose name could name a file outside a
source folder, is not followed. More than `maxModules` modules
count as reaching the library: the answer is then the careful one.
-/

namespace Ideil.Project.Bundled

open System

/-- The module roots of Lean's own library, which import no library of the app. -/
def leanRoots : Array String := #["Init", "Lean", "Std", "Lake"]

/-- The most modules that `reaches` reads before it answers that the library is reached. -/
def maxModules : Nat := 20000

/-- The most bytes of a source that `reaches` reads for its header. -/
def headerBytes : Nat := 256 * 1024

/-- The folders that hold the sources of the modules of the workspace `ws`: its folder, the source
folders that its lakefile names, and the folders of the packages of its manifest. -/
def sourceDirs (ws : Workspace) : IO (Array FilePath) := do
  let manifest ← try Ideil.Rt.IO.readFile ws.manifest catch _ => pure ""
  let lakefile ← try Ideil.Rt.IO.readControlText ws.lakefile lakefileProbeBytes (truncate := true)
    catch _ => pure ""
  let (_, srcDirs) := lakefileDecls ws.lakefile lakefile
  return #[ws.root] ++ srcDirs.map (ws.root / ·) ++ manifestPackageDirs ws.root manifest

/-- The source file of the module `m` relative to a source folder: `A/B/C.lean` for `A.B.C`;
`none` for a name with a component that is empty or holds a `/`, a `\` or a guillemet, so that the
file is always inside the folder. -/
def sourceOf (m : String) : Option FilePath :=
  let cs := m.splitOn "."
  if cs.any fun c => c.isEmpty || c.any fun ch => ch == '/' || ch == '\\' || ch == '«' || ch == '»'
  then none
  else some (FilePath.mk ("/".intercalate cs ++ ".lean"))

/-- True if the imports `imports` reach a module whose root is in `roots`, through the sources
in `dirs` (see the module docstring). -/
def reaches (dirs : Array FilePath) (roots : Array String) (imports : Array String) : IO Bool := do
  let mut queue := imports
  let mut seen : Std.HashSet String := {}
  let mut i := 0
  while i < queue.size do
    let m := queue[i]!
    i := i + 1
    if seen.contains m then continue
    seen := seen.insert m
    if seen.size > maxModules then return true
    let root := (m.splitOn ".").headD m
    if roots.contains root then return true
    if leanRoots.contains root then continue
    let some rel := sourceOf m | continue
    for d in dirs do
      let p := d / rel
      if ← Ideil.Rt.IO.fileExists p then
        let text ← try Ideil.Rt.IO.readControlText p headerBytes (truncate := true)
          catch _ => pure ""
        queue := queue ++ BlueprintCache.parseImports text
        break
  return false

end Ideil.Project.Bundled
