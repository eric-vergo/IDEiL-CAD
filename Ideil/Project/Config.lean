/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Rt.IO
import Ideil.UI.Config
import Ideil.UI.Commands
import Ideil.Project.ConfigDir

/-!
# UI config file

`~/.config/ideil-cad/config` holds a `UIConfig` (`Ideil/UI/Config.lean`): pane widths, the panel
height and which panes are shown. `IDEIL_CONFIG` overrides the path. With `IDEIL_CONFIG=off`, IDEiL
reads and writes nothing (the default of the pty harness). IDEiL reads the file synchronously at
start (`initialState`). The job `Cmd.io (.saveConfig cfg)` of the shell writes it, and the
reducer sends this job 2 s after the last change. The module also keeps the list of recently used
commands of the palette, in a sibling file.

## Main definitions

* `path`, `load`, `save`: the config file.
* `commandsPath`, `loadCommands`, `saveCommands`: the recently used commands.
-/

namespace Ideil.Project.Config

open Ideil.UI

/-- The file in the settings directory `dir` (`ConfigDir.dir`). The result is `none` with
`IDEIL_CONFIG=off` or no directory. -/
def pathIn (env : Option String) (dir : Option System.FilePath) : Option System.FilePath :=
  ConfigDir.resolveIn env dir "config"

/-- The file to read and save in the default directory of `$HOME`. The result is `none` with
`IDEIL_CONFIG=off` or no `HOME`. -/
def pathFor (env home : Option String) : Option System.FilePath :=
  ConfigDir.resolve env home "config"

/-- Set by the test executables (they cannot set `IDEIL_CONFIG=off` for themselves): no config
file is read or written. -/
initialize disabled : IO.Ref Bool ← IO.mkRef false

/-- The config file in use, from the environment (`none`: off, or `disabled` is set). -/
def path : IO (Option System.FilePath) := do
  if ← disabled.get then return none
  return pathIn (← IO.getEnv "IDEIL_CONFIG") (← ConfigDir.dir)

/-- `none`: no config file in use (`off`). `some none`: in use, but not there or not readable. -/
def load : IO (Option (Option UIConfig)) := do
  let some f ← path | return none
  return some ((← ConfigDir.readText? f ConfigDir.smallCap "the default layout is used").map
    UIConfig.ofText)

/-- Writes `c`. The result is `false` when there is no file (`off`) or the write failed. It also
returns the path that it used (for the message), or `""` with `off`. -/
def save (c : UIConfig) : IO (Bool × String) := do
  let some f ← path | return (false, "")
  return (← ConfigDir.writeText f c.toText, f.toString)

/-! ## The palette's recently used commands

`~/.config/ideil-cad/commands` is the sibling of the config file (`IDEIL_CONFIG=<dir>/config` →
`<dir>/commands`). It holds one `Command.key` on each line, newest first, at most 10. `IDEIL_CONFIG`
(`off`: neither file) and `disabled` (the test mains) control it. It has no environment variable
of its own. -/

/-- The commands file beside `config` (`none`: config files off). -/
def commandsPathFor (config : System.FilePath) : System.FilePath :=
  match config.parent with
  | some d => d / "commands"
  | none => "commands"

/-- The commands file in use (`none`: config files are off). -/
def commandsPath : IO (Option System.FilePath) := do
  return (← path).map commandsPathFor

/-- Parse the file: known keys only, no duplicates, at most 10. -/
def parseCommands (text : String) : Array String := Id.run do
  let mut out : Array String := #[]
  for l in text.splitOn "\n" do
    let k := l.trimAscii.toString
    if out.size < 10 && (Ideil.UI.Command.ofKey? k).isSome && !out.contains k then out := out.push k
  return out

/-- The list saved in `f` (`#[]` when absent or unreadable). -/
def loadCommandsFrom (f : System.FilePath) : IO (Array String) := do
  let t? ← ConfigDir.readText? f ConfigDir.smallCap "the palette lists no recent commands"
  return (t?.map parseCommands).getD #[]

/-- Writes `keys` to `f`, one on each line. The result is `false` when the write failed. -/
def saveCommandsTo (f : System.FilePath) (keys : Array String) : IO Bool := do
  ConfigDir.writeText f (String.join (keys.toList.map (· ++ "\n")))

/-- The saved list (`#[]` when off, absent or unreadable). -/
def loadCommands : IO (Array String) := do
  let some f ← commandsPath | return #[]
  loadCommandsFrom f

/-- Writes `keys`. The result is `false` when the file is off or the write failed. -/
def saveCommands (keys : Array String) : IO Bool := do
  let some f ← commandsPath | return false
  saveCommandsTo f keys

end Ideil.Project.Config
