/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Project.BlueprintAnchors

/-!
# IDEiL's own source

The API reference of the manual links each module and declaration to its source with an
`ideil:source/<path>:<line>:<col>` link. `<path>` is relative to the repository root, such as
`Ideil/Core/Buffer.lean`. When the user clicks the link in a web tab, it opens that file read-only
at that line. This module tells where the source of IDEiL is, and which files such a link can
open.

## Main definitions

* `locate`: the source tree, in this order:
  1. `IDEIL_SOURCE`: `off` turns the links off (`none`), and any other value is the directory;
  2. next to the executable that runs, in a bundle (`IDEiL-CAD.app/Contents/MacOS/IDEiL` →
     `Contents/Resources/src`, which `scripts/bundle-app.sh` fills, with its `MANIFEST`);
  3. the checkout that a binary in `.lake/build/bin` was built from (three levels up).
  A directory counts only when it holds `Ideil.lean` and `lakefile.lean`.
* `relOk`: the paths that a link can name. A path must be relative, have no `..` part, not start
  with `~`, and have no backslash or NUL. It must be a `.lean`, `.c`, `.m` or `.h` file.
* `resolve`: the file of a link. It must obey `relOk`, be under the source tree after symbolic
  links are resolved (`BlueprintAnchors.within`), and exist. Any other path gives `none`.

These are the same rules as for the `lean:source` links of a blueprint
(`BlueprintAnchors.resolveSource`), with a different root. The links of a project open files of the
project and its packages. The links of this module open files of the source of IDEiL and nothing
else. Both act only on a link that the user clicked (the navigation check of the web view,
`c/ideil_gui_webview5.m`).
-/

namespace Ideil.Project.OwnSource

open Ideil.Rt.IO

/-- The file types that a link into the source of IDEiL can open: Lean, C and Objective-C. -/
def extensions : List String := [".lean", ".c", ".m", ".h"]

/-- True if `rel` is a path that a link into the source of IDEiL can name (see the module
docstring). -/
def relOk (rel : String) : Bool :=
  !rel.isEmpty && !rel.startsWith "/" && !rel.startsWith "~" && !rel.contains '\\' &&
    !rel.contains '\x00' && !(rel.splitOn "/").contains ".." &&
    extensions.any (fun e => rel.endsWith e)

/-- True if `dir` is an IDEiL source tree (it holds `Ideil.lean` and `lakefile.lean`). -/
def isTree (dir : System.FilePath) : IO Bool := do
  return (← fileExists (dir / "Ideil.lean")) && (← fileExists (dir / "lakefile.lean"))

/-- The candidate source trees next to an executable at `exe`: the bundle's resources, then the
checkout of `.lake/build/bin`. -/
def candidates (exe : System.FilePath) : List System.FilePath :=
  let dir := exe.parent.getD "."
  [dir / ".." / "Resources" / "src", dir / ".." / ".." / ".."]

/-- IDEiL's source tree, or `none` (see the module docstring). -/
def locate : IO (Option System.FilePath) := do
  if let some v ← getEnv "IDEIL_SOURCE" then
    if v == "off" then return none
    return if ← isTree v then some v else none
  let exe ← try IO.appPath catch _ => pure "."
  for c in candidates exe do
    -- the real path: tabs, the status bar and messages show `…/Resources/src/…`, not `MacOS/..`
    if ← isTree c then return some (← ConfigDir.canonical c.toString)
  return none

/-- The file a link's path `rel` opens under the source tree `root`, or `none` (see the module
docstring). -/
def resolve (root : System.FilePath) (rel : String) : IO (Option System.FilePath) := do
  if !relOk rel then return none
  let p := root / rel
  if (← fileExists p) && (← BlueprintAnchors.within root p) then return some p
  return none

end Ideil.Project.OwnSource
