/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Core.AppIdentity
import Ideil.Rt.IO
import Ideil.Rt.TestHooks

/-!
# The standalone web viewer for the terminal `ideil`

`Blueprint: Open` in the terminal shows the site in `ideil-gui --viewer -`: one native window, one
web view, no editor. The address of the site, with its token, goes to the viewer on its standard
input (one line). It never goes on its command line, which other accounts of the Mac can read.

The viewer writes one line for each event on its stdout (`kind\tid\targ`). These are the web tab
events: `jump` for a `lean:` link or its `Lean` button, and `closed` when its window closes. This
module starts the viewer with a pipe on its stdout. It gives the lines to the terminal shell
(`AppJob.viewerNext`, one job for each line).

`available` tells if a window can come into view. These must all be true:

* `IDEIL_VIEWER` is not `off` (`force`: tests, with no check other than the binary);
* there is no `SSH_CONNECTION`;
* `launchctl managername` is `Aqua` (a GUI login session);
* an `ideil-gui` binary exists. It is the `guiBin` hook of the test build (`IDEIL_GUI_BIN`), else
  the binary next to the executable that runs, else this app installed in `/Applications`
  (`Ideil.AppIdentity.bundle`; never an app of another name).

Else the caller uses the browser instead.
-/

namespace Ideil.Project.Viewer

open Ideil.Rt.IO

/-- The places where `binary?` looks for the viewer when the test build's hook is not set, in
order: `ideil-gui` next to the executable `here` (when it is known), then the executable of this
app installed in `/Applications` (`Ideil.AppIdentity.bundle`, never an app of another name). -/
def candidates (here : Option System.FilePath) : List System.FilePath :=
  (here.bind (·.parent) |>.map (· / "ideil-gui") |>.toList) ++
    [("/Applications" : System.FilePath) / Ideil.AppIdentity.bundle / "Contents" / "MacOS" /
      Ideil.AppIdentity.executable]

/-- The viewer binary. It is the `guiBin` hook of the test build (`IDEIL_GUI_BIN`,
`Ideil.Rt.TestHooks`), else the first of `candidates` for this executable that exists. The product
does not read the hook. -/
def binary? : IO (Option System.FilePath) := do
  if let some p ← Ideil.Rt.TestHooks.get .guiBin then
    if p.isEmpty then return none
    return if ← fileExists p then some p else none
  let here ← try some <$> IO.appPath catch _ => pure none
  for c in candidates here do
    if ← fileExists c then return some c
  return none

/-- True if a window server is reachable for this user (see the module doc). -/
def available : IO Bool := do
  let v ← getEnv "IDEIL_VIEWER"
  if v == some "off" then return false
  if (← binary?).isNone then return false
  -- tests: a fake viewer (the `guiBin` hook) without the checks
  if v == some "force" then return true
  if ((← getEnv "SSH_CONNECTION").getD "") != "" then return false
  let out ← try
      let c ← spawnUngated { cmd := "/bin/launchctl", args := #["managername"], stderr := .null }
      let b ← match c.stdout? with | some f => f.readToEnd | none => pure .empty
      if let some f := c.stdout? then f.close
      discard <| c.wait
      pure (decodeLossy b)
    catch _ => pure ""
  return out.trimAscii.toString == "Aqua"

/-- The viewer that runs, and the line reader of its stdout. -/
initialize current : IO.Ref (Option (Child × LineReader)) ← IO.mkRef none

/-- Starts the viewer on `url` (IDEiL first closes a viewer that runs), with the address on its
standard input (see the module doc). The result is `false` when it did not start. -/
def launch (url : String) : IO Bool := do
  let some bin ← binary? | return false
  if let some (c, _) ← current.get then c.kill 15
  try
    let c ← spawnUngated { cmd := bin.toString, args := #["--viewer", "-"], stdin := .piped,
                           stderr := .null, env := #[("IDEIL_GUI_STDERR", none)] }
    if let some i := c.stdin? then
      i.writeAll (url ++ "\n").toUTF8
      i.close
    let some out := c.stdout? | return false
    current.set (some (c, ← LineReader.new out))
    return true
  catch _ => return false

/-- The next event line of the viewer (blocks). The result is `none` when the viewer ended (it is
then reaped). -/
def next : IO (Option String) := do
  let some (c, r) ← current.get | return none
  match ← r.next with
  | some l => return some l
  | none =>
    discard <| c.wait
    if let some f := c.stdout? then f.close
    current.modify fun x => if (x.map (·.1.pid)) == some c.pid then none else x
    return none

/-- Close the viewer (the terminal quits). -/
def stop : IO Unit := do
  if let some (c, _) ← current.get then c.kill 15
  current.set none

end Ideil.Project.Viewer
