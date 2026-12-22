/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Ideil.Engine.CadInstall
import Ideil.Engine.CadPrepared
import Ideil.Core.Path
import Ideil.Lang.Lex
import CadEntry.Driver
import CadEntry.Imports
import Ideil.Project.JsonCap
import Ideil.Project.CacheDir
import Lake.Toml.Load

/-!
# Private compiler and Lake entries

The original shell processes arguments and imports. For an eligible compilation the
first plugin installs the CAD callback while the shell is still initializing. The
launcher retains the lock and the private setup snapshot for exactly one compiler.
-/

open System Lean Ideil.Engine.CadInstall
open Ideil.Engine.CadPrepared (aside clean folderName hold? originName runningPrograms?)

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
  "leancad-Apache-2.0.txt", "leancad-MIT.txt", "Lake-adaptations.txt"]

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
    let stat ← Ideil.Rt.IO.stat alias
    unless stat.kind == .file && stat.size ≤ 512 * 1024 * 1024 &&
        (← Ideil.Rt.sha256File alias.toString) == hash do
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

-- Effective module path, setup file and digest of the snapshot passed to Lean.
private structure Startup where
  path : String
  setup : String
  hash : String
  used : Bool
  deriving ToJson, FromJson

-- Installation and workspace stamp, Lake trace key and successful compiler startups.
private abbrev Receipt := String × String × Array Startup

private def replayLimit := 128

private def digest (fields : Array String) : String :=
  Ideil.Rt.sha256Bytes (toJson fields).compress.toUTF8

-- Only a standalone declarative package has a predictable search path. Other
-- workspaces can share traces for unrelated builds without executing project code here.
private def configuration (dir path : FilePath) (overrides : Bool) :
    IO (Option (String × String × Bool)) := do
  let cwd ← IO.currentDir
  let lean ← (dir / "lakefile.lean").pathExists
  let .ok b ← Ideil.Rt.IO.readControl path (1024 * 1024) | return none
  let some text := String.fromUTF8? b | return none
  let stable ← if path.extension == some "toml" && !lean && !overrides then do
      let .ok cfg ← (Lake.Toml.loadToml (Parser.mkInputContext text path.toString)).toBaseIO
        | pure false
      pure (!cfg.contains `require && !cfg.contains `bootstrap)
    else pure false
  let stamp := digest #[cwd.toString, dir.toString, path.toString, text, toString stable]
  return some (text, stamp, stable)

-- Ignore quoted examples and nested comments. A hash following another token
-- (e.g. in a local option scope) is a symbol in the editor's lexer.
private def hasCommand (text : String) : Bool := Id.run do
  let mut state := Ideil.Lang.Lex.State.normal
  for line in text.splitOn "\n" do
    let (spans, next) := Ideil.Lang.Lex.scanLine state line
    state := next
    unless line.contains "#cad" do continue
    let chars := line.toList.toArray
    for span in spans do
      if span.kind != .hashCommand && span.kind != .symbol then continue
      let i := span.start
      if chars[i]? == some '#' && chars[i+1]? == some 'c' &&
          chars[i+2]? == some 'a' && chars[i+3]? == some 'd' &&
          !(chars[i+4]?.any Lean.isIdRest) then return true
  return false

-- This hint only selects a trace. Every ordinary setup actively withdraws
-- authorization. A generated command missed here gets an unconfirmed result.
-- The driver checks the imports of a measurement without this hint.
private def needsPrivateTrace (file : FilePath) : IO Bool := do
  let .ok b ← Ideil.Rt.IO.readControl file (8 * 1024 * 1024) | return false
  if (Ideil.Rt.bytesFind b "#cad".toUTF8 0).toNat >= b.size then return false
  let some text := String.fromUTF8? b | return false
  return hasCommand text

-- The compiler leaves an incomplete row before it even attempts startup. Only a
-- successful startup can supply the effective search path and private setup digest.
private def beginStartup (base : FilePath) (key : String) : IO (Option FilePath) := do
  unless (buildSalt? key).isSome && (← Ideil.Rt.IO.isRealDir base) do return none
  let dir := base / ("active-" ++ key)
  unless ← Ideil.Rt.IO.isRealDir dir do return none
  let row := dir / Ideil.Rt.sha256Bytes (← IO.getRandomBytes 32)
  Ideil.Rt.IO.writePrivate row ""
  return some row

private def finishStartup (row : FilePath) (sp : Lean.SearchPath) (path copy : FilePath)
    (used : Bool) : IO Unit := do
  let bytes ← readBytes copy (16 * 1024 * 1024)
  let record : Startup := ⟨sp.toString, path.toString, Ideil.Rt.sha256Bytes bytes, used⟩
  Ideil.Rt.IO.writePrivate row (toJson record).compress

private def current (d : Layout) (rows : Array Startup) : IO Bool := do
  if rows.isEmpty || rows.size > replayLimit then return false
  let mut size := 0
  for ⟨path, setup, hash, _⟩ in rows do
    unless ← d.resolves (System.SearchPath.parse path) {} do return false
    let .ok b ← Ideil.Rt.IO.readControl setup (16 * 1024 * 1024) | return false
    size := size + b.size
    if size > 64 * 1024 * 1024 || Ideil.Rt.sha256Bytes b != hash then return false
  return true

-- A writer consumes the receipt before starting. A no-build job can only
-- inspect it and must leave nothing behind if Lake exits directly on stale input.
private def claim (d : Layout) (slot tmp dir : FilePath) (text stamp : String)
    (stable noBuild : Bool) :
    IO (Option Receipt) := do
  unless noBuild do Ideil.Rt.IO.renameExclusive slot tmp
  try
    let receipt ← Ideil.Rt.IO.readControlText (if noBuild then slot else tmp) (1024 * 1024)
    let .ok r := Json.parse receipt >>= fromJson? (α := Receipt) | return none
    let (saved, key, rows) := r
    if !stable && rows.any (·.used) then return none
    let some salt := buildSalt? key | return none
    unless saved == stamp && key == buildKey d.tool dir text salt && (← current d rows) do
      return none
    return some r
  finally unless noBuild do Ideil.Rt.IO.remove tmp

private def publish (d : Layout) (slot active : FilePath) (r : Receipt)
    (allowCad : Bool) : IO Unit := do
  let (names, more) ← Ideil.Rt.IO.listDirMax active replayLimit
  if more then return
  let (stamp, key, previous) := r
  if !allowCad && previous.any (·.used) then return
  let mut rows := previous
  for name in names do
    let text ← Ideil.Rt.IO.readControlText (active / name) 8192
    let .ok row := Json.parse text >>= fromJson? (α := Startup) | return
    if !allowCad && row.used then return
    rows := (rows.filter (·.setup != row.setup)).push row
  unless ← current d rows do return
  let text := (toJson (stamp, key, rows)).compress
  if text.utf8ByteSize > 1024 * 1024 then return
  Ideil.Rt.IO.writePrivate (active / "receipt") text
  Ideil.Rt.IO.renameExclusive (active / "receipt") slot

private def selectTrace (key : String) : CadEntry.Driver.Select := fun file _ => do
  return if (← (needsPrivateTrace file).toBaseIO).toOption == some true then some key else none

-- An editor setup never replays a measurement or starts a private compiler.
-- Read just the extra input for this module, within the current project. Lake
-- must still find the complete input trace up to date, for every dependency.
private def settingsKey? (tool dir trace : FilePath) (text : String) : IO (Option String) := do
  let real ← IO.FS.realPath trace
  unless Ideil.Core.Path.within dir.toString real.toString do return none
  let .ok bytes ← Ideil.Rt.IO.readControl real (4 * 1024 * 1024) | return none
  let .ok j := Ideil.Project.JsonCap.parsePruned bytes (· == "inputs") | return none
  let .ok rows := j.getObjVal? "inputs" >>= Json.getArr? | return none
  for row in rows do
    let .arr #[.str label, _] := row | continue
    let some salt := buildSalt? label | continue
    let key := buildKey tool dir text salt
    if key == label then return some key
  return none

private def settings (tool : FilePath) : CadEntry.Driver.Begin := fun dir path overrides _ => do
  let cfg := (← (configuration dir path overrides).toBaseIO).toOption.join
  let err ← IO.getStderr
  let select : CadEntry.Driver.Select := fun file trace => do
    if !(← needsPrivateTrace file) then return none
    let some (text, _, _) := cfg | do
      err.putStrLn "cannot confirm private CAD input: unreadable project settings or over 1 MiB"
      return none
    return (← (settingsKey? tool dir trace text).toBaseIO).toOption.join
  return (select, fun _ => pure ())

private def beginBuild (layout : Layout) (managed : Bool) : CadEntry.Driver.Begin :=
    fun dir path overrides noBuild => do
  let some root := layout.bin.parent | throw (IO.userError "missing compiler root")
  let compiler := layout.bin / "lean"
  let pin ← Ideil.Rt.sha256File compiler.toString
  let scope := if managed && (← layout.canReplay) then "managed" else "ordinary"
  let fields := #[identity, pin, scope, root.toString, (← IO.getEnv "LEAN_PATH").getD ""]
  let nonce := Ideil.Rt.sha256Bytes (← IO.getRandomBytes 32)
  let fresh := (selectTrace (digest (fields.push nonce)), fun _ : UInt32 => (pure () : IO Unit))
  let some (text, config, stable) :=
      (← (configuration dir path overrides).toBaseIO).toOption.join | return fresh
  unless scope == "managed" && (← IO.getEnv "IDEIL_CAD_STOCK").isNone do return fresh
  let base := root / "cad-compiler"
  let stamp := digest (fields.push config)
  -- Sixteen bounded slots. A collision costs a compilation.
  let slot := base / ("replay-" ++ (config.take 1).toString)
  let tmp := base / ("claim-" ++ nonce)
  let prior := (← (claim layout slot tmp dir text stamp stable noBuild).toBaseIO).toOption.join
  let (_, key, rows) := prior.getD (stamp, buildKey layout.tool dir text nonce, #[])
  if noBuild then return (selectTrace key, fun _ => pure ())
  let active := base / ("active-" ++ key)
  let .ok _ ← (Ideil.Rt.IO.mkdir active 0o700).toBaseIO | return fresh
  let finish := fun rc : UInt32 => do
    try
      discard (publish layout slot active (stamp, key, rows) (stable && rc == 0)).toBaseIO
    finally Ideil.Rt.IO.removeAll active
  return (selectTrace key, finish)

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
    (c : Compilation) (dir : FilePath) :
    IO (Option (Array String × Option FilePath)) := do
  let mut arts := {}
  let mut row := none
  let mut argv := args
  if let some (i, head, path) := c.setup then
    let .ok b ← Ideil.Rt.IO.readControl path (16*1024*1024) | return none
    let file := dir / "setup.json"
    Ideil.Rt.IO.withFd (Ideil.Rt.IO.Fd.openPrivate file) (·.writeAll b)
    IO.setAccessRights file { user := { read := true } }
    let setup ← ModuleSetup.load file
    if let some key := setup.options.values.get? `weak.ideilCadTrace then
      let .ofString key := key | return none
      if key.isEmpty then return none
      let some root := layout.bin.parent | return none
      row ← beginStartup (root / "cad-compiler") key
    arts := setup.importArts
    argv := args.set! i (head ++ file.toString)
  unless ← layout.resolves sp arts do return none
  let libs := layout.libraries
  if libs.any (·.toString.contains '=') then return none
  return some (#[s!"--plugin={libs[0]!}",
    s!"--plugin={libs[1]!}=initialize_cadview_CadStartup"] ++ argv, row)

private def compiler (layout : Layout) (args : Array String) (modules managed : Bool) :
    IO UInt32 := do
  let some root := layout.bin.parent | throw (IO.userError "missing compiler root")
  let base := root / "cad-compiler"
  let sp ← Lean.addSearchPathFromEnv (layout.libraryPath modules)
  let env := #[("DYLD_LIBRARY_PATH", none), ("LEAN_SYSROOT", none), ("LEAN_PATH", some sp.toString)]
  let ordinary := invoke (layout.tool / "bin" / "lean") args env
  -- Lake supplies its own LEAN_PATH on build jobs, so append the verified modules
  -- here even for an ordinary wrapper. The stock flag can only remove a grant.
  if (← IO.getEnv "IDEIL_CAD_STOCK").isSome then return ← ordinary
  unless managed do return ← ordinary
  let some c := parse args | return ← ordinary
  let driver := base / "bin" / "lean"
  let parent := base / "launch"
  unless ← Ideil.Rt.IO.isRealDir parent do return ← ordinary
  let dir := parent / s!"stage-{← IO.Process.getPID}"
  let .ok _ ← (Ideil.Rt.IO.mkdir dir 0o700).toBaseIO | return ← ordinary
  let start : IO UInt32 := do
    let result ← (prepare layout sp args c dir).toBaseIO
    let some (argv, row) := result.toOption.join | return ← ordinary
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
      if let (some file, some (_, _, path)) := (row, c.setup) then
        let used ← (target / "used").pathExists
        if status == 0 && (used || (← (target / "approved").pathExists)) then
          discard (finishStartup file sp path (dir / "setup.json") used).toBaseIO
      return status
    finally Ideil.Rt.IO.removeAll target
  try start finally Ideil.Rt.IO.removeAll dir

-- Prepare the private Lake `name` in the cache folder. It is prepared aside and moved into place,
-- so that a run that ends early leaves no part of it under this name.
private def prepareLake (file cache : FilePath) (name : String) (tool : FilePath) : IO Unit := do
  let err ← IO.getStderr
  err.putStrLn s!"Preparing IDEiL's private Lake in {cache / name}, once for this installation."
  let fresh ← aside cache name
  if ← fresh.pathExists then Ideil.Rt.IO.removeAll fresh
  discard <| distribute file fresh tool
  try
    Ideil.Rt.IO.writePrivate (fresh / originName) (← IO.FS.realPath file).toString
    IO.FS.rename fresh (cache / name)
  catch e =>
    Ideil.Rt.IO.removeAll fresh
    -- Another run can have been first.
    unless ← (cache / name / "bin" / "lake").pathExists do throw e
  -- What earlier installations left. A failure here is no reason to stop the command.
  let some running ← runningPrograms? | return
  for old in (← (clean cache name running).toBaseIO).toOption.getD #[] do
    err.putStrLn s!"Removed {cache / old}, which no installation uses."

-- The private Lake of this installation, for Build in the editor and for the command that a warning
-- of the editor advises. One folder serves each installation and toolchain, in the app's caches.
private def cachedLake (file toolchain : FilePath) (args : List String) : IO UInt32 := do
  let tool ← IO.FS.realPath toolchain
  let some cache := Ideil.Project.CacheDir.dirFor "cad-lake" none (← IO.getEnv "IDEIL_CONFIG")
      (← IO.getEnv "HOME") (← IO.getEnv "XDG_CACHE_HOME") System.Platform.isOSX
      (← IO.getEnv "IDEIL_HOME")
    | throw (IO.userError "no folder for the private Lake: set IDEIL_HOME")
  IO.FS.createDirAll cache
  let cache ← IO.FS.realPath cache
  let launcher ← Ideil.Rt.sha256File file.toString
  let name := folderName launcher tool.toString
  let root := cache / name
  let lake := root / "bin" / "lake"
  -- Another installation can clear a folder away between its preparation and the hold.
  let mut held := none
  for _ in [0:3] do
    held ← hold? root
    if held.isSome then break
    prepareLake file cache name tool
  let some hold := held | throw (IO.userError s!"cannot keep the private Lake in {root}")
  unless (← Ideil.Rt.sha256File lake.toString) == launcher do
    throw (IO.userError s!"{lake} is not the program of this installation; remove {root}")
  let child ← IO.Process.spawn { cmd := lake.toString, args := args.toArray }
  let status ← child.wait
  discard <| hold.unlock.toBaseIO
  return status

/-- Run one compiler or Lake invocation from the verified private installation. -/
def main (args : List String) : IO UInt32 := do
  let file ← IO.appPath
  if file.fileName == some "cad-entry" then
    if let "--settings" :: root :: source :: header := args then
      let tool ← IO.FS.realPath root
      verifyToolPrograms tool
      return ← CadEntry.Driver.run tool tool (["--no-build", "setup-file", source] ++ header)
        (settings tool) (settings tool) (CadEntry.Imports.reader (← Layout.ofApp tool) true)
    if let "--lake" :: tool :: rest := args then return ← cachedLake file tool rest
    let ["--prepare", root, tool] := args
      | throw (IO.userError "usage: cad-entry --prepare NEW_DIRECTORY TOOLCHAIN\n\
          usage: cad-entry --lake TOOLCHAIN LAKE_ARGUMENTS")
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
  if file.fileName == some "lake" then
    CadEntry.Driver.run root layout.tool args (beginBuild layout managed) (settings layout.tool)
      (CadEntry.Imports.reader layout modules)
  else compiler layout args.toArray modules managed
