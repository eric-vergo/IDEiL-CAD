/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Project.BundledReach
import Ideil.Project.DefaultTarget
import Ideil.Project.Setup
import Ideil.Project.Tree

/-!
# Which Lake runs a build

Build (F7) runs the Lake of the project's toolchain. That Lake cannot compile a module over a
library that comes with the app (`import CadView`): it does not know where the app has the compiled
modules, and it would not see when an update of the app changes them. The private Lake of an
installed app does both (`cad-entry --lake`, `docs/design/bundled-libraries.md`). It does what the
toolchain's Lake does with every other module, but the app prepares it first, a copy of some hundred
MB in its cache folder. So a build uses it only when a module that it compiles needs it.

`overLibrary?` finds that out from the sources, before Lake runs. It starts at the modules that the
build names, else at those of the default targets (`DefaultTarget`), and follows their imports
(`Bundled.search`). When the default targets of the lakefile cannot all be read, it starts at each
Lean file of the project. A project that has its own copy of a library needs none of the app's
(`Bundled.provides`). The search can be wrong in both directions without damage. When it says yes
without need, the private Lake builds what the toolchain's would. When it says no in spite of a
need, Lake reports the import that it does not find.

## Main definitions

* `overLibrary?`: the module of an app library that a build needs, and what imports it.
* `BuildLake`, `buildLake`: the Lake that runs a build, and the reason.
-/

namespace Ideil.Project

open System

/-- What a build in `ws` compiles first, each module with what imports it: the modules `targets`, or
without any those of the default targets, or, when these cannot all be read, the imports of each
Lean file of the project. -/
def buildStarts (ws : Workspace) (targets : Array String) :
    IO (Array (String × Option String)) := do
  if !targets.isEmpty then return targets.map (·, none)
  if let some d ← DefaultTarget.patterns? ws then
    if d.complete then return (← DefaultTarget.startModules ws.root d.pats).map (·, none)
  let (files, _) ← Tree.walkWith ws.root
    { skipName := (·.startsWith "."), keepFile := (·.endsWith ".lean"), links := .files
      depthCap := 64 }
  let mut starts := #[]
  for file in files do
    let imports := (← Bundled.sourceImports? (ws.root / file)).getD #[]
    starts := starts ++ imports.map (·, some file)
  return starts

/-- The first module of a library in `libs` that a build in `ws` needs, and what imports it. The
build compiles the modules `targets`, or the default targets (`buildStarts`). The result is `none`
when nothing leads to a library, or when the project has its own copy of it. -/
def overLibrary? (ws : Workspace) (libs : Array Bundled.Library) (targets : Array String) :
    IO (Option (String × String)) := do
  let given ← libs.filterM fun lib => return !(← Bundled.provides (some ws) #[] lib)
  if given.isEmpty then return none
  let starts ← buildStarts ws targets
  match ← Bundled.search (← Bundled.sourceDirs ws) (given.flatMap (·.roots)) starts with
  | .library m (some importer) => return some (m, importer)
  | _ => return none

/-- The Lake that runs a build. -/
inductive BuildLake where
  /-- The Lake of the project's toolchain. -/
  | toolchain
  /-- The app's private Lake, `driver --lake tool …`, for the reason `why`. -/
  | app (driver tool : FilePath) (why : String)
  /-- The Lake of the project's toolchain, although a module needs the app's: `why`. -/
  | short (why : String)
  deriving Repr, BEq, Inhabited

/-- True if the running program belongs to an installed app that has libraries, the only one that
can prepare a private Lake (`installedPrograms`). -/
def canPrepareLake : IO Bool := do
  let layout ← (Engine.CadInstall.Layout.ofApp (← Ideil.Rt.sysroot)).toBaseIO
  return layout.toOption.any (installedPrograms ·.bin)

/-- The Lake for a build of `targets` (none: the default targets) in the project `ws`, whose
toolchain has the Lake `lake` (see the module docstring). It reads the sources of the project, so
it does not belong on the UI thread. -/
def buildLake (ws : Workspace) (lake : FilePath) (targets : Array String) : IO BuildLake := do
  unless ← canPrepareLake do return .toolchain
  let some home ← Bundled.locate | return .toolchain
  let some (m, importer) ← overLibrary? ws home.libs targets | return .toolchain
  let why := s!"{importer} imports {m}, which comes with IDEiL"
  match ← cadDriver? lake with
  | none => return .toolchain
  | some (.error problem) => return .short s!"{why}. {problem}"
  | some (.ok (tool, driver)) => return .app driver tool why

end Ideil.Project
