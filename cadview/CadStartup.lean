/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import CadView.Cad.Dispatch

/-!
# The first plugin of the private compiler

Only the launcher writes the private installation's launch directory. It starts one compiler
per invocation and owns the lock through exit. A stock compiler or a direct plugin import
has no lease. The command uses no environment variable to find a launch or a program.
-/

open Lean Elab Command CadView.Cad

private def acquire : IO (Option (System.FilePath × ByteArray × IO Bool)) := do
  unless ← IO.initializing do return none
  let some root := (← IO.appPath).parent.bind (·.parent) | return none
  unless root.fileName == some "cad-compiler" do return none
  let pid ← IO.Process.getPID
  let dir := root / "launch" / toString pid
  let path := dir / "ready"
  -- The parent receives the child PID only after spawn. Await its atomic rename.
  for _ in [:500] do
    if ← path.pathExists then break
    IO.sleep 2
  unless ← path.pathExists do return none
  let h ← IO.FS.Handle.mk path .read
  IO.FS.rename path (dir / "taken")
  let bytes ← h.read 256
  let id := s!"{pid} {Measure.programIdentity.1} {Measure.programIdentity.2} ".toUTF8
  unless bytes.size == id.size + 32 && bytes.extract 0 id.size == id do return none
  let live : IO Bool := do
    if pid != (← IO.Process.getPID) then return false
    if ← h.tryLock (exclusive := false) then
      h.unlock
      return false
    return true
  unless ← live do return none
  return some (dir, bytes.extract id.size bytes.size, live)

initialize
  if let some (dir, build, live) := (← acquire.toBaseIO).toOption.join then
    installCadBridge fun _ env _ => do
      -- A dynamic workspace may reuse a trace only if no command consulted this host.
      -- Move the launcher's evidence before the first access, including ordinary results.
      let used := dir / "used"
      let recorded := (← (IO.FS.rename (dir / "approved") used).toBaseIO).isOk ||
        (← used.pathExists)
      let home := (env.getModuleIdxFor? `CadView.Cad.installCadBridge).bind fun i =>
        env.allImportedModuleNames[i.toNat]?
      let eligible := home == some `CadView.Cad.Dispatch
      let paths := if eligible then some (pure (dir / "cad-measure", dir, pure ())) else none
      return (1, build, paths, (fun _ f => do
        let current := recorded && (← live.toBaseIO).toOption.getD false
        f current (eligible && current)), none)
    let entries := (← commandElabAttribute.tableRef.get).findD `CadView.Cad.cad []
    unless entries.length == 1 && entries.all (·.isBuiltin) do
      throw (IO.userError "CAD startup failed")
    -- A replay requires evidence that the private plugin installed the callback.
    IO.FS.rename (dir / "taken") (dir / "approved")
