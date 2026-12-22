/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Engine.Types
import Ideil.Project.Setup

/-!
# A symbolic link that leads out of a project

A file has the settings of the project in which its folder really lies (`find?`,
`engineWorkspace?`). A project can reach this folder by a symbolic link: `mono/p/Shared` leads to
`mono/shared`, and the lakefile of `mono` decides. The modules of `mono/p` are then not found, and
the message of Lean does not say why. `linkNote?` names the link and the two projects, and
`withLinkNote` adds this to the first import that fails.
-/

namespace Ideil.Project

/-- True if `path` itself is a symbolic link. -/
def isLink (path : System.FilePath) : IO Bool := do
  match ← path.symlinkMetadata.toBaseIO with
  | .ok m => return (m.type matches .symlink)
  | .error _ => return false

/-- Why `file` does not have the settings of the project that its path goes through. The link is the
nearest one on the path that is in a project other than that of the file (`engineWorkspace?`). The
result is `none` when there is no such link. -/
def linkNote? (file : System.FilePath) : IO (Option String) := do
  let some ws ← engineWorkspace? file (toolchain := false) | return none
  let mut d ← folderOf file
  for _ in [0:64] do
    let some up := d.parent | break
    if up == d then break
    if ← isLink d then
      if let some place ← engineWorkspace? up (toolchain := false) then
        if place.realRoot != ws.realRoot then
          return some s!"the path of this file goes through the link {d}, which leads to \
            {← Ideil.Rt.IO.physicalPath d}. The file has the settings of the project {ws.root}, \
            where that folder lies, and not those of {place.root}. An import finds the modules of \
            {ws.root} and of its dependencies only"
    d := up
  return none

/-- True if the message `msg` of a diagnostic says that an import was not found: Lean's `unknown
module prefix`, or a missing object file of a module. -/
def importNotFound (msg : String) : Bool :=
  let has (s : String) := (msg.splitOn s).length > 1
  has "unknown module prefix '" || (has "object file '" && has " of module ")

/-- `eng` with the note of its document (`linkNote?`) after its diagnostics, when an error says that
an import was not found. The note has the severity `info` and the range of the first such error. The
links are read one time for each document that is opened, and only after an import failed. -/
def withLinkNote (eng : Engine.Engine) (file : System.FilePath) : IO Engine.Engine := do
  let doc ← IO.mkRef (file, (none : Option (Option String)))
  let note : IO (Option String) := do
    let (f, known?) ← doc.get
    if let some known := known? then return known
    let n? ← (try linkNote? f catch _ => pure none)
    doc.modify fun (g, k?) => if g == f then (g, some n?) else (g, k?)
    return n?
  return { eng with
    openDoc := fun f t => do doc.set (f, none); eng.openDoc f t
    diagnostics := do
      let ds ← eng.diagnostics
      let some d := ds.find? fun d => d.severity == .error && importNotFound d.message | return ds
      let some n ← note | return ds
      return ds.push { range := d.range, severity := .info, message := n } }

end Ideil.Project
