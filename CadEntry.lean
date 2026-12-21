/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import Ideil.Engine.CadInstall

/-!
# Private compiler and Lake entries

The original shell processes arguments and imports. For an eligible compilation the
first plugin installs the CAD callback while the shell is still initializing. The
launcher retains the lock and the private setup snapshot for exactly one compiler.
-/

open System Lean Ideil.Engine.CadInstall

private abbrev Env := Array (String × Option String)

private def invoke (file : FilePath) (args : Array String) (env : Env) : IO UInt32 := do
  let child ← IO.Process.spawn { cmd := file.toString, args, env }
  child.wait

private def readBytes (file : FilePath) (limit := 512 * 1024 * 1024) : IO ByteArray := do
  let .ok data ← Ideil.Rt.IO.readControl file limit | throw (IO.userError s!"cannot read {file}")
  return data

private def copyFile (src dst : FilePath) (executable := false) : IO Unit := do
  if let some parent := dst.parent then IO.FS.createDirAll parent
  let data ← readBytes src
  Ideil.Rt.IO.withFd (Ideil.Rt.IO.Fd.openPrivate dst) (·.writeAll data)
  IO.setAccessRights dst { user := { read := true, execution := executable } }
  unless (← readBytes dst) == data do throw (IO.userError s!"copy failed for {src}")

private def links (root tc : FilePath) : Array (FilePath × FilePath) :=
  #[(root / "toolchain", tc), (root / "lib", tc / "lib"), (root / "include", tc / "include"),
    (root / "cad-compiler" / "lib", tc / "lib")] ++
  #["clang", "ld64.lld", "leanc", "leanir", "llvm-ar"].map fun name : String =>
    (root / "bin" / name, tc / "bin" / name)

private def notices := #["IDEiL-Apache-2.0.txt", "Lean-4-Apache-2.0.txt",
  "Lean-4-bundled-LICENSES.txt", "GNU-GPL-3.0.txt", "mimalloc-MIT.txt", "libuv-MIT.txt",
  "leancad-Apache-2.0.txt", "leancad-MIT.txt"]

private def checkMode (paths : Array FilePath) (mode : String) : IO Unit := do
  for path in paths do
    unless (← IO.FS.realPath path) == path do
      throw (IO.userError s!"unexpected link in {path}")
  let out ← IO.Process.output {
      cmd := "/usr/bin/stat", inheritEnv := false,
      args := #["-f", "%Lp"] ++ paths.map (·.toString) }
  unless out.exitCode == 0 && out.stdout == String.join (List.replicate paths.size (mode ++ "\n"))
      do throw (IO.userError "unexpected private distribution permissions")

private def checkPrefix (root : FilePath) : IO Layout := do
  let bin := root / "bin"
  checkMode #[root, bin] "700"
  let tc ← IO.FS.realPath (root / "toolchain")
  unless (← Ideil.Rt.IO.readControlText (root / "toolchain.path")) == tc.toString do
    throw (IO.userError "different toolchain")
  for (file, expected) in links root tc do
    unless (← Ideil.Rt.IO.isLink file) && (← IO.FS.realPath file) == expected do
      throw (IO.userError s!"unverified compiler link {file}")
  let aliases := #[bin / "lean", bin / "lake"]
  checkMode aliases "500"
  let hash ← Ideil.Rt.IO.readControlText (root / "launcher.sha256") 64
  for alias in aliases do
    unless Ideil.Rt.sha256Bytes (← readBytes alias) == hash do
      throw (IO.userError s!"unverified alias {alias}")
  let d : Layout := ⟨tc, root / "lean-libs", root / "plugins", bin⟩
  d.verifyTool true true
  return d

private def inventory (file : FilePath) : IO Unit := do
  let some text := String.fromUTF8? (← readBytes file (1024 * 1024))
    | throw (IO.userError "invalid CAD inventory")
  let doc ← IO.ofExcept (Json.parse text)
  let runtime := Ideil.Engine.SharedRuntime.buildPins.map fun p => (p.name, p.bytes, p.sha256)
  let rows := Ideil.Engine.CadPins.files ++ runtime
  unless (doc.getObjVal? "files").toOption == some (toJson rows) &&
      (doc.getObjVal? "identity").toOption == some (toJson identity) &&
      (doc.getObjVal? "measure").toOption == some (toJson measurePin) do
    throw (IO.userError "installed CAD files differ from the compiled records")

private def fill (src : Layout) (root res : FilePath) : IO Unit := do
  let bin := root / "bin"
  let base := root / "cad-compiler"
  for dir in #[bin, base, base / "launch"] do Ideil.Rt.IO.mkdir dir 0o700
  let alias := src.bin / "cad-entry"
  Ideil.Rt.IO.writePrivate (root / "launcher.sha256") (Ideil.Rt.sha256Bytes (← readBytes alias))
  Ideil.Rt.IO.writePrivate (root / "toolchain.path") src.tool.toString
  for name in #["lean", "lake"] do copyFile alias (bin / name) true
  copyFile (src.bin / "cad-measure") (bin / "cad-measure") true
  copyFile (src.tool / "bin" / "lean") (base / "bin" / "lean") true
  for name in notices do copyFile (res / "licenses" / name) (root / "licenses" / name)
  for (name, original) in #[("Lean-4-Apache-2.0.txt", "LICENSE"),
      ("Lean-4-bundled-LICENSES.txt", "LICENSES")] do
    unless (← readBytes (root / "licenses" / name)) == (← readBytes (src.tool / original)) do
      throw (IO.userError "different compiler notices")
    copyFile (src.tool / original) (base / original)
  for file in src.libraries do copyFile file (root / "plugins" / file.fileName.get!) true
  for (n, _) in Ideil.Engine.CadPins.files do
    if n.startsWith "lean-libs/" then copyFile (res / n) (root / n)
  for (file, target) in links root src.tool do
    let out ← IO.Process.output {
      cmd := "/bin/ln", inheritEnv := false,
      args := #["-s", target.toString, file.toString] }
    unless out.exitCode == 0 do throw (IO.userError s!"cannot create {file}")
  let d ← checkPrefix root
  d.verifyModules
  d.verifyPlugins
  verifyCompiler (base / "bin" / "lean")
  unless ← d.canReplay do throw (IO.userError "different measurement program")

private def distribute (file destination tc : FilePath) : IO UInt32 := do
  let some bin := file.parent | throw (IO.userError "missing installation")
  let some contents := bin.parent | throw (IO.userError "missing installation")
  unless bin.fileName == some "MacOS" && contents.fileName == some "Contents" &&
      destination.isAbsolute && tc.isAbsolute do
    throw (IO.userError "expected installed launcher and absolute paths")
  let some parent := destination.parent | throw (IO.userError "missing parent directory")
  let some name := destination.fileName | throw (IO.userError "missing folder name")
  if name == "." || name == ".." then throw (IO.userError "expected new directory")
  let root := (← IO.FS.realPath parent) / name
  let tool ← IO.FS.realPath tc
  for path in #[contents.parent.getD contents, tool] do
    if root.toString.startsWith (path.toString ++ "/") then
      throw (IO.userError "choose a new directory outside the application and toolchain")
  if root.toString.contains ':' || root.toString.contains '=' then
    throw (IO.userError "directory name cannot contain ':' or '='")
  let res := contents / "Resources"
  let src : Layout := ⟨tool, res / "lean-libs", contents / "Frameworks", bin⟩
  src.verify true
  inventory (res / "cad-inventory.json")
  unless ← src.canReplay do throw (IO.userError "different measurement program")
  Ideil.Rt.IO.mkdir root 0o700
  try
    fill src root res
    return 0
  catch e =>
    Ideil.Rt.IO.removeAll root
    throw e

private def lakeArgs (args : Array String) (compiler : FilePath) : Array String := Id.run do
  let mut value := false
  for i in [0:args.size] do
    let arg := args[i]!
    if value then
      value := false
    else if arg.startsWith "-" then
      value := #["-d", "-f", "-o", "-K", "--package", "--platform", "--toolchain",
        "--service", "--scope", "--repo", "--only", "--config", "--from-export",
        "--challenge-from-export", "--solution-from-export"].contains arg
    else
      if arg == "env" && args[i+1]? == some "lean" then
        return args.set! (i+1) compiler.toString
      break
  return args

private def lake (layout : Layout) (args : Array String) (managed : Bool) : IO UInt32 := do
  let some root := layout.bin.parent | throw (IO.userError "missing compiler root")
  let compiler := layout.bin / "lean"
  let pin ← Ideil.Rt.sha256File compiler.toString
  let scope := if managed && (← layout.canReplay) then "managed" else "ordinary"
  let fields := #[identity, pin, scope, root.toString, (← IO.getEnv "LEAN_PATH").getD ""]
  let privateBuild := Ideil.Rt.sha256Bytes (toJson fields).compress.toUTF8
  let env := #[("DYLD_LIBRARY_PATH", none), ("LEAN_SYSROOT", some root.toString),
    ("LAKE_OVERRIDE_LEAN", some "true"), ("LEAN_GITHASH", some privateBuild)]
  invoke (layout.tool / "bin" / "lake") (lakeArgs args compiler) env

private structure Compilation where
  setup : Option (Nat × String × FilePath) := none
  source : Bool := false

-- Forward unknown grammars, server modes and incremental snapshots without a grant.
private def parse (args : Array String) : Option Compilation := do
  let mut c : Compilation := {}
  let mut value := false
  for i in [0:args.size] do
    let a := args[i]!
    if value then
      value := false
      continue
    if a == "--run" then
      guard (!c.source && args[i+1]?.isSome)
      return { c with source := true }
    if a == "--setup" || a.startsWith "--setup=" then
      guard c.setup.isNone
      value := a == "--setup"
      let j := if value then i+1 else i
      let head := if value then "" else "--setup="
      let path ← args[j]?
      c := { c with setup := some (j, head, (path.drop head.length).toString) }
    else if #["-o","-i","-b","-c","-R","-j","-T","-M","-s","-t","-D","-E",
        "--root","--threads","--timeout","--memory","--tstack","--trust","--error",
        "--plugin","--load-dynlib","-p","-l"].contains a then
      value := true
    else if #["--json","-q","--quiet","--profile","--stats"].contains a then
      continue
    else if a.startsWith "-" then
      guard (#["--plugin=", "--load-dynlib=", "--root=", "--threads=", "--timeout=",
        "--memory=", "--tstack=", "--trust=", "--error=", "-D", "-j", "-T", "-M",
        "-s", "-t", "-E", "-R", "-o", "-i", "-b", "-c"].any (a.startsWith ·))
    else
      guard (!c.source && a.endsWith ".lean")
      c := { c with source := true }
  guard (c.source && !value)
  return c

private def prepare (layout : Layout) (sp : Lean.SearchPath) (args : Array String)
    (c : Compilation) (dir : FilePath) : IO (Option (Array String)) := do
  let mut arts := {}
  let mut argv := args
  if let some (i, head, path) := c.setup then
    let .ok b ← Ideil.Rt.IO.readControl path (16*1024*1024) | return none
    let file := dir / "setup.json"
    Ideil.Rt.IO.withFd (Ideil.Rt.IO.Fd.openPrivate file) (·.writeAll b)
    IO.setAccessRights file { user := { read := true } }
    let setup ← ModuleSetup.load file
    arts := setup.importArts
    argv := args.set! i (head ++ file.toString)
  unless ← layout.resolves sp arts do return none
  let libs := layout.libraries
  if libs.any (·.toString.contains '=') then return none
  return some (#[s!"--plugin={libs[0]!}",
    s!"--plugin={libs[1]!}=initialize_cadview_CadStartup"] ++ argv)

private def compiler (layout : Layout) (args : Array String) (modules managed : Bool) :
    IO UInt32 := do
  let some root := layout.bin.parent | throw (IO.userError "missing compiler root")
  let roots := if modules then [layout.modules / "cadview", layout.modules / "leancad"] else []
  let sp ← Lean.addSearchPathFromEnv (roots ++ [layout.tool / "lib" / "lean"])
  let env := #[("DYLD_LIBRARY_PATH", none), ("LEAN_SYSROOT", none), ("LEAN_PATH", some sp.toString)]
  let ordinary := invoke (layout.tool / "bin" / "lean") args env
  unless managed do return ← ordinary
  let some c := parse args | return ← ordinary
  let base := root / "cad-compiler"
  let driver := base / "bin" / "lean"
  let parent := base / "launch"
  unless ← Ideil.Rt.IO.isRealDir parent do return ← ordinary
  let dir := parent / s!"stage-{← IO.Process.getPID}"
  let .ok _ ← (Ideil.Rt.IO.mkdir dir 0o700).toBaseIO | return ← ordinary
  let start : IO UInt32 := do
    let result ← (prepare layout sp args c dir).toBaseIO
    let some argv := result.toOption.join | return ← ordinary
    let .ok _ ← (layout.stage dir).toBaseIO | return ← ordinary
    let p := dir / "grant"
    let h ← IO.FS.Handle.mk p .write
    h.lock
    let child ← IO.Process.spawn { cmd := driver.toString, args := argv, env }
    let target := parent / toString child.pid
    let beforeReady (act : IO Unit) : IO Unit := do
      try act catch e =>
        try child.kill catch _ => pure ()
        discard child.wait
        throw e
    beforeReady (Ideil.Rt.IO.mkdir target 0o700)
    try
      beforeReady do
        Ideil.Rt.IO.rename (dir / "cad-measure") (target / "cad-measure")
        h.write (s!"{child.pid} {measurePin.1} {measurePin.2} ".toUTF8 ++ identityBytes)
        h.flush
        Ideil.Rt.IO.rename p (target / "ready")
      let status ← child.wait
      h.unlock
      return status
    finally Ideil.Rt.IO.removeAll target
  try start finally Ideil.Rt.IO.removeAll dir

/-- Run one compiler or Lake invocation from the verified private installation. -/
def main (args : List String) : IO UInt32 := do
  let file ← IO.appPath
  if file.fileName == some "cad-entry" then
    let ["--prepare", root, tool] := args
      | throw (IO.userError "usage: cad-entry --prepare NEW_DIRECTORY TOOLCHAIN")
    return ← distribute file root tool
  unless file.fileName == some "lean" || file.fileName == some "lake" do
    throw (IO.userError "unknown private compiler alias")
  let some root := file.parent.bind (·.parent) | throw (IO.userError "missing private layout")
  let layout ← checkPrefix root
  let modules := (← layout.verifyModules.toBaseIO).isOk
  let driver := root / "cad-compiler" / "bin" / "lean"
  let check : IO Unit := do
    let base := root / "cad-compiler"
    checkMode #[base, base / "launch"] "700"
    verifyCompiler driver
    checkMode #[driver] "500"
    layout.verifyPlugins
  let managed := modules && (← check.toBaseIO).isOk
  if file.fileName == some "lake" then lake layout args.toArray managed
  else compiler layout args.toArray modules managed
