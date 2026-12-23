/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Lean.Setup
import Ideil.Core.Hex
import Ideil.Engine.CadPins
import Ideil.Engine.RuntimePins
import Ideil.Rt.SharedRuntime

/-!
# The installed CAD command and its dependencies

The private compiler entry and the engines compare the distribution with the hashes
compiled into them. Neither uses a program or a plugin selected by a workspace.
-/

namespace Ideil.Engine.CadInstall

open System Lean

/-- Fixed locations inside an independently trusted installation. -/
structure Layout where
  /-- The toolchain of this installation. -/
  tool : FilePath
  /-- The folder of the bundled compiled modules. -/
  modules : FilePath
  /-- The folder of the two plugins. -/
  plugins : FilePath
  /-- The folder of the measuring program. -/
  bin : FilePath

/-- Resolve the application layout from the bundled library directory. The terminal
editor has a library link into the application, and no adjacent private launcher. -/
def Layout.ofApp (tool : FilePath) : IO Layout := do
  let some bin := (← IO.appPath).parent | throw (IO.userError "missing program folder")
  let parent := bin.parent.getD bin
  let modules ← IO.FS.realPath <| match bin.fileName with
    | some "MacOS" => parent / "Resources" / "lean-libs"
    | some "bin" => parent / "lean-libs"
    | _ => bin / "lean-libs"
  let up := modules.parent.getD modules
  let app := up.parent.getD up
  let plugins := if up.fileName == some "Resources" then app / "Frameworks" else up / "lib"
  let programs := if up.fileName == some "Resources" then app / "MacOS" else up / "bin"
  return ⟨tool, modules, plugins, programs⟩

/-- The two plugins in load order. -/
def Layout.libraries (layout : Layout) : Array FilePath :=
  #["libleancad_LeanKernel.dylib", "libcadview_CadView.dylib"].map
    (fun n : String => layout.plugins / n)

private def decode (s : String) : Option ByteArray := do
  guard (s.length == 64)
  let chars := s.toList.toArray
  let mut bytes := ByteArray.empty
  for i in [0:32] do
    let hi ← Ideil.Core.Hex.hexVal? chars[2*i]!
    let lo ← Ideil.Core.Hex.hexVal? chars[2*i+1]!
    bytes := bytes.push (16*hi + lo).toUInt8
  return bytes

/-- The SHA-256 of the ordered file list of this command, with the runtime files. -/
def identity : String :=
  let rt := SharedRuntime.buildPins.map fun p => (p.name, p.bytes, p.sha256)
  Ideil.Rt.sha256Bytes (toJson (CadPins.files ++ rt)).compress.toUTF8

/-- The trace identity of one private Lake build. The random salt separates invocations.
The editor can reconstruct the identity for a settings lookup in the same project with
the same compiler. It grants no permission to replay a report. -/
def buildKey (tool root : FilePath) (config salt : String) : String :=
  let fields := #[identity, Lean.githash, tool.toString, root.toString, config, salt]
  "ideil-cad-" ++ salt ++ "-" ++ Ideil.Rt.sha256Bytes (toJson fields).compress.toUTF8

/-- Extract only the fixed-width random salt. The remaining bytes are checked against
the actual project, distribution and toolchain by reconstructing `buildKey`. -/
def buildSalt? (key : String) : Option String := do
  guard (key.utf8ByteSize == 139)
  let ["ideil", "cad", salt, hash] := key.splitOn "-" | none
  for field in [salt, hash] do
    guard (field.length == 64 && field.toList.all (fun c => (Ideil.Core.Hex.hexVal? c).isSome))
  return salt

/-- The line of the private lookup of a file's settings when some import can be brought up to date
by the private Lake alone: the stock Lake cannot compile a module over a bundled module, and writes
no trace of the compiled code that the private Lake asks for. -/
def privateLakeHint : String := "cad: only the private Lake brings these imports up to date"

/-- The line beside `privateLakeHint` when an import is out of date for the file alone: the file, or
a module between it and the import, can measure, so the private Lake asks for the trace of the
compiled code below. A build in which nothing measures over the import leaves it as it is. -/
def privateFileHint : String := "cad: only a run of the private Lake on this file does"

/-- The 32 bytes for the measurement protocol. A missing digest cannot identify a build. -/
def identityBytes : ByteArray := (decode identity).getD {}

/-- The expected size and digest of the measuring program. -/
def measurePin : Nat × String :=
  ((CadPins.files.find? (·.1 == "bin/cad-measure")).map Prod.snd).getD (0, "")

private def contents (p : FilePath) (pin : Nat × String) : IO ByteArray := do
  unless pin.1 > 0 && pin.1 ≤ 512 * 1024 * 1024 && pin.2.length == 64 do
    throw (IO.userError "invalid distribution record")
  let .ok b ← Ideil.Rt.IO.readControl p pin.1 | throw (IO.userError s!"missing {p}")
  unless b.size == pin.1 && Ideil.Rt.sha256Bytes b == pin.2 do
    throw (IO.userError s!"different file at {p}")
  return b

/-- Check the Lean and Lake executables against the distribution's own record. -/
def verifyToolPrograms (tool : FilePath) : IO Unit := do
  for (n, pin) in CadPins.files do
    if n.startsWith "tool/" then discard <| contents (tool / (n.drop 5).toString) pin

/-- Check the protected modules and programs before any project plugins load.
The caller owns the private installation for the lifetime of its children. -/
def Layout.verifyTool (d : Layout) (shared : Bool) (privateCompiler := false) : IO Unit := do
  unless identityBytes.size == 32 && measurePin.1 > 0 do
    throw (IO.userError "missing CAD identity")
  if (← Ideil.Rt.IO.environ).any (fun (n, _) => n.startsWith "DYLD_" &&
      !(privateCompiler && n == "DYLD_LIBRARY_PATH")) then
    throw (IO.userError "unverified loader environment")
  if shared then
    unless SharedRuntime.buildPins.size == SharedRuntime.libNames.size do
      throw (IO.userError "missing runtime identity")
    for lib in SharedRuntime.buildPins do
      discard <| contents (d.tool / "lib" / "lean" / lib.name) (lib.bytes, lib.sha256)
  verifyToolPrograms d.tool

/-- Check the module set separately so that a missing plugin permits ordinary imports. -/
def Layout.verifyModules (d : Layout) : IO Unit := do
  let mut folders := #[d.modules]
  let mut modules : Array FilePath := #[]
  for (n, pin) in CadPins.files do
    if n.startsWith "lean-libs/" then
      let path := d.modules / (n.drop 10).toString
      discard <| contents path pin
      modules := modules.push path
      let mut parent := path.parent
      for _ in [0:path.components.length] do
        let some dir := parent | break
        if folders.contains dir then break
        folders := folders.push dir
        parent := dir.parent
  for dir in folders do
    unless ← Ideil.Rt.IO.isRealDir dir do throw (IO.userError s!"invalid module directory {dir}")
    let (names, more) ← Ideil.Rt.IO.listDirMax dir (folders.size + modules.size + 2)
    if more then throw (IO.userError s!"unexpected module files in {dir}")
    for entry in names do
      if dir == d.modules && #["libraries.txt.hash", "libraries.txt.trace"].contains entry
          then continue
      unless folders.contains (dir / entry) || modules.contains (dir / entry) do
        throw (IO.userError s!"unexpected module file {dir / entry}")

/-- Check each native image before the first compilation with CAD support. -/
def Layout.verifyPlugins (d : Layout) : IO Unit := do
  for (n, pin) in CadPins.files do
    if n.startsWith "lib/" then discard <| contents (d.plugins / (n.drop 4).toString) pin

/-- Verify all files that an engine of this kind may load. -/
def Layout.verify (d : Layout) (shared : Bool) (privateCompiler := false) : IO Unit := do
  d.verifyTool shared privateCompiler
  d.verifyModules
  if shared then d.verifyPlugins

/-- Check that the compiler has the required size and digest. -/
def verifyCompiler (file : FilePath) : IO Unit := do
  let some (_, pin) := CadPins.files.find? (·.1 == "tool/bin/lean")
    | throw (IO.userError "missing compiler identity")
  discard <| contents file pin

/-- Check the measuring program before allowing a replay of a managed build. -/
def Layout.canReplay (d : Layout) : IO Bool := do
  return (← (contents (d.bin / "cad-measure") measurePin).toBaseIO).isOk

/-- A private executable copy from the same buffer that passed the byte check. -/
def Layout.stage (d : Layout) (dir : FilePath) : IO FilePath := do
  let bytes ← contents (d.bin / "cad-measure") measurePin
  let path := dir / "cad-measure"
  Ideil.Rt.IO.withFd (Ideil.Rt.IO.Fd.openPrivate path) (·.writeAll bytes)
  IO.setAccessRights path { user := { read := true, execution := true } }
  return path

/-- The library folders that the private compiler searches after a project's own. It leaves out
bundled modules that failed their check. -/
def Layout.libraryPath (d : Layout) (bundled : Bool) : Lean.SearchPath :=
  (if bundled then [d.modules / "cadview", d.modules / "leancad", d.modules / "sketch"]
    else []) ++
    [d.tool / "lib" / "lean"]

/-- The only roots that may supply the control code and its imported definitions. -/
def Layout.roots (d : Layout) : Array (Name × FilePath) :=
  let standard := d.tool / "lib" / "lean"
  #[ (`CadView, d.modules / "cadview"), (`LeanKernel, d.modules / "leancad"),
    (`Lean, standard), (`Init, standard), (`Std, standard) ]

/-- Check whether a file has the recorded contents of the bundled module of this name. -/
def Layout.isBundled (d : Layout) (name : Name) (file : FilePath) : IO Bool := do
  let some (_, dir) := d.roots.find? (·.1 == name.getRoot) | return false
  let expected := modToFilePath dir name "olean"
  for (n, pin) in CadPins.files do
    if n.startsWith "lean-libs/" && d.modules / (n.drop 10).toString == expected then
      return (← (contents file pin).toBaseIO).isOk
  return false

/-- No explicit artifact or search root may redirect a protected import.
An artifact record for a project module remains unchanged. -/
def Layout.resolves (d : Layout) (sp : Lean.SearchPath) (arts : NameMap ImportArtifacts) :
    IO Bool := do
  for (root, dir) in d.roots do
    let some found ← sp.findRootWithExt "olean" root | return false
    unless (← IO.FS.realPath found) == (← IO.FS.realPath dir) do return false
  for (name, files) in arts do
    let some (_, dir) := d.roots.find? (·.1 == name.getRoot) | continue
    let expected := modToFilePath dir name "olean"
    unless files.toArrays == #[#[expected]] do return false
  return true

end Ideil.Engine.CadInstall
