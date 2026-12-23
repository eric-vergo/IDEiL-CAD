/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean.Elab.ParseImportsFast
import CadEntry.Driver
import Ideil.Core.Path
import Ideil.Engine.CadInstall

/-!
# Imports without a Lake job

Lake builds and checks the modules that a workspace declares. Any other import is a compiled file
on the search path that no trace records. The driver asks here whose file it is. The answer comes
from the file that the search path really gives, with links resolved: a file in the library of the
verified toolchain is the toolchain's, a file of the bundled modules is the installation's, and
every other file is the project's. A name cannot decide this, because an earlier entry of the search
path can supply any name.
-/

open System Lean Ideil.Engine.CadInstall

namespace CadEntry.Imports

open Driver (Supplied)

/-- The imports in the header of a source file, which Lake has read or will read whole. -/
private def header (file : FilePath) : IO (Array Name) := do
  let .ok bytes ← Ideil.Rt.IO.readControl (← IO.FS.realPath file) (512 * 1024 * 1024)
    | throw (IO.userError s!"cannot read {file}")
  let some text := String.fromUTF8? bytes | throw (IO.userError s!"invalid UTF-8 in {file}")
  return (← parseImports' text file.toString).imports.map (·.module)

/-- The imports that a compiled module records. They live in the mapped file, which stays mapped
until this short process ends. -/
private def compiledImports (file : FilePath) : IO (Array Name) := do
  let stat ← Ideil.Rt.IO.stat file
  unless stat.kind == .file && stat.size ≤ 512 * 1024 * 1024 do
    throw (IO.userError s!"cannot read {file}")
  return (← readModuleData file).1.imports.map (·.module)

/-- One search path of a workspace, with the folders of the toolchain and the installation. -/
private structure Places where
  layout : Layout
  path : Lean.SearchPath
  /-- The modules that the workspace declares. -/
  declared : Name → Bool
  /-- The real library folders of the toolchain and the installation. -/
  own : Array FilePath
  /-- The real folders of the bundled modules, when the compiler adds them. -/
  bundled : Array FilePath
  /-- The roots that only these folders can supply, for the root and for everything below it. -/
  closed : NameSet
  /-- Those of `closed` that the folders of the bundled modules supply. -/
  installed : NameSet
  /-- The answers so far. -/
  known : IO.Ref (NameMap Supplied)

/-- The roots of some library folders, or `none` when an earlier entry of the search path or a
declaration of the workspace can supply one of them. -/
private def closedRoots? (path : Lean.SearchPath) (declared : Name → Bool) (dirs : Array FilePath) :
    IO (Option NameSet) := do
  let mut roots := {}
  for dir in dirs do
    let (entries, more) ← Ideil.Rt.IO.listDirMax dir 4096
    if more then return none
    for entry in entries do
      let file : FilePath := entry
      let some stem := file.fileStem | continue
      unless file.extension == some "olean" do continue
      let root := Name.mkSimple stem
      let some found ← path.findRootWithExt "olean" root | return none
      if declared root || (← IO.FS.realPath found) != dir then return none
      roots := roots.insert root
  return some roots

private def Places.make (layout : Layout) (bundled : Bool) (path : Lean.SearchPath)
    (declared : Name → Bool) : IO Places := do
  let path := path ++ layout.libraryPath bundled
  let tool ← IO.FS.realPath (layout.tool / "lib" / "lean")
  let names := if bundled then #["cadview", "leancad", "sketch"] else #[]
  let installed ← names.mapM fun name : String => IO.FS.realPath (layout.modules / name)
  let mut closed : NameSet := {}
  let mut fromInstallation : NameSet := {}
  if let some roots ← closedRoots? path declared #[tool] then
    closed := roots
    -- The bundled modules import the toolchain's and each other, never the other way round.
    if let some more ← closedRoots? path declared installed then
      closed := closed ++ more
      fromInstallation := more
  return { layout, path, declared, closed, installed := fromInstallation, bundled := installed,
           own := installed.push tool, known := ← IO.mkRef {} }

private def merge (a b : Supplied) : Supplied where
  gap? := a.gap? <|> b.gap?
  unchecked? := a.unchecked? <|> b.unchecked?
  left? := a.left? <|> b.left?
  library? := a.library? <|> b.library?
  needs := b.needs.foldl (fun ns n => if ns.contains n then ns else ns.push n) a.needs
  measures := a.measures || b.measures

/-- The traces that show that a build of Lake wrote this compiled file or a part of it, beside it
or beside the file that it links to. Lake names the trace of a file that it builds after the whole
file, and the traces of a module after the module. -/
private def lakeTraces (found real : FilePath) : IO (Array FilePath) := do
  let mut traces := #[]
  for file in [found, real] do
    let stem := file.withExtension ""
    for ext in ["trace", "olean.trace", "olean.server.trace", "olean.private.trace", "ir.trace",
        "ir.sig.trace"] do
      let trace := stem.addExtension ext
      if ← trace.pathExists then
        -- One file can be found twice, under a link or under another spelling.
        let trace ← IO.FS.realPath trace
        unless traces.contains trace do traces := traces.push trace
  return traces

/-- Follow the compiled imports of a module, each module once. A file that cannot be read could
import the command. -/
private partial def Places.follow (p : Places) (name : Name) : IO Supplied := do
  let measures := name.getRoot == `CadView
  if p.closed.contains name.getRoot then
    return { measures, library? := if p.installed.contains name.getRoot then some name else none }
  if let some known := (← p.known.get).find? name then return known
  -- Compiled modules have no import cycle. An entry stops one all the same.
  p.known.modify (·.insert name {})
  let mut all : Supplied := { measures }
  let mut own := false
  let mut left? := none
  let file? : IO (Option (FilePath × FilePath)) := do
    (← p.path.findModuleWithExt "olean" name).mapM fun found =>
      return (found, ← IO.FS.realPath found)
  if let some (found, file) := (← file?.toBaseIO).toOption.join then
    let within (dir : FilePath) := Ideil.Core.Path.within dir.toString file.toString
    own := p.own.any within
    let mut ofLibrary := p.bundled.any within
    unless own do
      ofLibrary ← p.layout.isBundled name file
      own := ofLibrary
    if ofLibrary then all := { all with library? := some name }
    unless own do
      let traces ← lakeTraces found file
      unless traces.isEmpty do left? := some (name, file, traces)
    match ← (compiledImports file).toBaseIO with
    | .ok names => for name in names do all := merge all (← p.follow name)
    | .error _ => all := { all with measures := true }
  if p.declared name then
    all := { needs := #[name], measures := all.measures }
  else unless own do
    let other := all.gap? <|> all.needs[0]? <|> all.library?
    all := { gap? := some name, unchecked? := all.unchecked? <|> other.map (name, ·),
             left? := left? <|> all.left?, measures := all.measures }
  p.known.modify (·.insert name all)
  return all

/-- The imports as the compiler of a verified installation finds them. `bundled` tells whether it
adds the bundled modules to its search path. -/
def reader (layout : Layout) (bundled : Bool) : Driver.Imports where
  header
  library := identity
  privateOnly := privateLakeHint
  fileOnly := privateFileHint
  supplied path declared := return (← Places.make layout bundled path declared).follow

end CadEntry.Imports
