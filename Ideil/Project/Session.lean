/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Rt.IO
import Ideil.UI.SessionText
import Ideil.Project.ConfigDir

/-!
# Session files

There is one file for each workspace root under `~/.config/ideil-cad/sessions/`, named by the hex of
the hash of the root string. It holds a `Session` (`Ideil/UI/SessionText.lean`).
`IDEIL_SESSION=<dir>` overrides the directory. With `IDEIL_SESSION=off`, IDEiL reads and writes
nothing. This is the default of the pty harness, the GUI drive script and the test bundle. The
test executables set `disabled`. IDEiL reads the file synchronously at start (`initialState`) and
in the `AppJob.loadSession` of the shell. `AppJob.saveSession` writes it synchronously, so that
the save before a quit is complete.
-/

namespace Ideil.Project.Session

open Ideil.UI

/-- The sessions directory in the settings directory `dir` (`ConfigDir.dir`). The result is `none`
with `IDEIL_SESSION=off` or no directory. -/
def dirIn (env : Option String) (dir : Option System.FilePath) : Option System.FilePath :=
  ConfigDir.resolveIn env dir "sessions"

/-- The sessions directory in the default directory of `$HOME`. The result is `none` with
`IDEIL_SESSION=off` or no `HOME`. -/
def dirFor (env home : Option String) : Option System.FilePath :=
  ConfigDir.resolve env home "sessions"

/-- Set by the test executables: no session file is read or written. -/
initialize disabled : IO.Ref Bool ← IO.mkRef false

/-- A test sets it (the apps never do): this directory, even when `disabled` is set. -/
initialize testDir : IO.Ref (Option System.FilePath) ← IO.mkRef none

/-- The sessions directory in use, from the environment (`none`: off, or `disabled` is set).
`testDir` overrides both. -/
def dir : IO (Option System.FilePath) := do
  if let some d ← testDir.get then return some d
  if ← disabled.get then return none
  return dirIn (← IO.getEnv "IDEIL_SESSION") (← ConfigDir.dir)

/-- The file name of `root`'s session: the hex digits of `root.hash` (a `UInt64`). -/
def fileName (root : String) : String := String.ofList (Nat.toDigits 16 root.hash.toNat)

/-- `root`'s session file in `d`. -/
def fileIn (d : System.FilePath) (root : String) : System.FilePath := d / fileName root

/-- The spelling that is the key of a session. It is the real path of `root` (`realpath(3)`). Thus
`/tmp/rok4` and `/private/tmp/rok4`, or a symlinked folder and its target, name one session. When
that fails (a folder that is gone), it is `root` as given. IDEiL does not find a session file named
after a spelling that is not canonical under the canonical name. -/
def canonical (root : String) : IO String := ConfigDir.canonical root

/-- `root`'s session file (`none`: sessions off), keyed on `canonical root`. -/
def fileFor (root : System.FilePath) : IO (Option System.FilePath) := do
  let some d ← dir | return none
  return some (fileIn d (← canonical root.toString))

/-- The reason why the last load ignored a session file (`""`: it did not). `takeIgnored` reads and
clears it. -/
initialize lastIgnored : IO.Ref String ← IO.mkRef ""

/-- The reason the last load ignored a session file (`""`: it did not), which this call clears. -/
def takeIgnored : IO String := lastIgnored.modifyGet fun r => (r, "")

/-- The session in `f` for `root`, read through the bounded reader (`ConfigDir.read`, at most
`ConfigDir.sessionCap` bytes). The result is `none` when the file is not there, cannot be read, is
of a different version, or is for a different root. The same folder with a different spelling is
the same root (`canonical`).

IDEiL moves a file that cannot be read or is of a different version to `<file>.bad`. Thus the next
save does not overwrite it, and the message comes one time. Its reason is kept in `lastIgnored`. A
file that is not a regular file, or is over the cap, stays where it is, with its reason. -/
def loadFrom (f : System.FilePath) (root : String) : IO (Option Session) := do
  try
    let t ← match ← ConfigDir.read f ConfigDir.sessionCap with
      | .absent => return none
      | .refused why => lastIgnored.set why; return none
      | .notText _ => pure "\x00"
      | .ok t => pure t
    let some s := Session.ofText t | do
      try Ideil.Rt.IO.rename f (f.toString ++ ".bad") catch _ => pure ()
      lastIgnored.set s!"{Session.ignoreReason t} (kept as {f.fileName.getD ""}.bad)"
      return none
    if s.root == root then return some s
    -- the file was saved under another spelling of the same folder
    return if (← canonical s.root) == (← canonical root) then some s else none
  catch _ => return none

/-- Writes `sess` to `f`. The result is `false` when the write failed. -/
def saveTo (f : System.FilePath) (sess : Session) : IO Bool := do
  ConfigDir.writeText f sess.toText

/-- `root`'s session from the sessions directory (`none`: sessions off, or see `loadFrom`). -/
def load (root : System.FilePath) : IO (Option Session) := do
  let some f ← fileFor root | return none
  loadFrom f root.toString

/-- Writes `sess`. The result is `(false, "")` when the file is off. Else it tells if the write
worked, and gives the file. -/
def save (sess : Session) : IO (Bool × String) := do
  let some f ← fileFor sess.root | return (false, "")
  return (← saveTo f sess, f.toString)

/-- Drops the tabs whose file does not exist now (the active index follows). The result is their
count. -/
def prune (sess : Session) : IO (Session × Nat) := do
  let mut tabs : Array SessionTab := #[]
  -- the active tab's new index; when it is gone, the surviving tab before it (or the first)
  let mut active := 0
  for i in [0:sess.tabs.size] do
    let t := sess.tabs[i]!
    if ← Ideil.Rt.IO.fileExists t.path then
      if i ≤ sess.active then active := tabs.size
      tabs := tabs.push t
  return ({ sess with tabs, active := if tabs.isEmpty then 0 else min active (tabs.size - 1) },
          sess.tabs.size - tabs.size)

/-- `AppJob.loadSession`: the pruned session and the number of tabs dropped. -/
def loadPruned (root : System.FilePath) : IO (Option Session × Nat) := do
  match ← load root with
  | none => return (none, 0)
  | some s => let (s, n) ← prune s; return (some s, n)

end Ideil.Project.Session
