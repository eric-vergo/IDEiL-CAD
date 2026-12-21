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

private def lakeArgs (args : Array String) (compiler : FilePath) : Array String := Id.run do
  let mut value := false
  for i in [:args.size] do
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

private def lake (layout : Layout) (args : Array String) : IO UInt32 := do
  let some root := layout.bin.parent | throw (IO.userError "missing compiler root")
  let compiler := layout.bin / "lean"
  let pin ← Ideil.Rt.sha256File compiler.toString
  let driver := root / "cad-compiler" / "bin" / "lean"
  verifyCompiler driver
  let scope := if ← layout.canReplay then "managed" else "ordinary"
  let privateBuild := Ideil.Rt.sha256Bytes (identity ++ pin ++ scope ++ root.toString).toUTF8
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
  for i in [:args.size] do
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

private def compiler (layout : Layout) (args : Array String) : IO UInt32 := do
  let some root := layout.bin.parent | throw (IO.userError "missing compiler root")
  let sp ← Lean.addSearchPathFromEnv [layout.modules / "cadview", layout.modules / "leancad",
    layout.tool / "lib" / "lean"]
  let env := #[("DYLD_LIBRARY_PATH", none), ("LEAN_SYSROOT", none), ("LEAN_PATH", some sp.toString)]
  let ordinary := invoke (layout.tool / "bin" / "lean") args env
  let some c := parse args | return ← ordinary
  let base := root / "cad-compiler"
  let driver := base / "bin" / "lean"
  let parent := base / "launch"
  unless ← Ideil.Rt.IO.isRealDir parent do return ← ordinary
  verifyCompiler driver
  let dir := parent / s!"stage-{← IO.Process.getPID}"
  Ideil.Rt.IO.mkdir dir 0o700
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
  let some root := file.parent.bind (·.parent) | throw (IO.userError "missing private layout")
  let tool ← IO.FS.realPath (root / "toolchain")
  let layout : Layout := ⟨tool, root / "lean-libs", root / "plugins", root / "bin"⟩
  layout.verify true true
  for path in #[root / "lib", root / "cad-compiler" / "lib"] do
    unless (← IO.FS.realPath path) == (← IO.FS.realPath (tool / "lib")) do
      throw (IO.userError "unverified compiler library directory")
  if file.fileName == some "lake" then lake layout args.toArray
  else compiler layout args.toArray
