/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Engine.CadInstall
import Ideil.Rt.IO

/-!
# The private Lakes in the app's cache folder

`cad-entry --lake TOOLCHAIN …` runs the private Lake of its installation. That Lake is a folder with
copies of the launcher, of the compiler and of the bundled modules, some hundred MB. The launcher
prepares it one time for each installation and toolchain, in the folder `cad-lake` of the app's
cache. This module has the rules of that folder: its names (`folderName`), how a run holds its
private Lake (`hold?`), and what a preparation clears away (`clean`).

An installation is one build of the app: its launcher with the libraries that the launcher records.
After an update the launcher prepares a new private Lake, and the old one stays behind. `clean`
removes it when all of these hold. So it touches nothing that the app did not make, and nothing that
is in use:

* it is a real folder directly in the cache folder, its name has the form that `folderName` gives,
  and it holds the record of a launcher;
* it is not the private Lake that the caller runs;
* the launcher that it was made from is gone, or another program stands in its place. An app that is
  still installed keeps its private Lake;
* no run holds it, and no program runs from it.

A preparation works in a folder that has its process id after the name. `clean` removes such a
folder when that process is gone.
-/

namespace Ideil.Engine.CadPrepared

open System

/-- The name of the folder of the private Lake that the launcher with the SHA-256 `launcher`
prepares for the toolchain at the real path `tool`. -/
def folderName (launcher tool : String) : String :=
  let run := Ideil.Rt.sha256Bytes s!"{launcher}\n{tool}".toUTF8
  s!"{CadInstall.identity.take 16}-{run.take 16}"

/-- What a name in the cache folder stands for. -/
inductive Entry where
  /-- A private Lake (`folderName`). -/
  | lake
  /-- A folder that the process `pid` works in. -/
  | part (pid : Nat)
  deriving Repr, BEq, Inhabited

private def isHex (n : Nat) (s : String) : Bool :=
  s.length == n && s.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')

/-- What the name `name` stands for: `<16 hex digits>-<16 hex digits>`, or the same with
`.<process id>` after it, else `none`. -/
def entry? (name : String) : Option Entry := do
  let (base, entry) ← match name.splitOn "." with
    | [base] => some (base, Entry.lake)
    | [base, pid] => if pid.all Char.isDigit then (base, .part ·) <$> pid.toNat? else none
    | _ => none
  let [library, run] := base.splitOn "-" | none
  guard (isHex 16 library && isHex 16 run)
  return entry

/-- The folder that this process works in before it is the private Lake `name`, or after. -/
def aside (cache : FilePath) (name : String) : IO FilePath :=
  return cache / s!"{name}.{← IO.Process.getPID}"

/-- The file of a private Lake with the path of the launcher that it was made from. -/
def originName : String := "launcher.path"

/-- Take a shared hold of the private Lake `root` for a run, or `none` when it is not there. The
hold lasts as long as the process has the handle open and does not unlock it. `clean` leaves a
folder that is held. -/
def hold? (root : FilePath) : IO (Option IO.FS.Handle) := do
  let .ok folder ← (IO.FS.Handle.mk root .read).toBaseIO | return none
  -- (on a volume without locks `clean` gets none either, and removes nothing)
  discard <| (folder.lock (exclusive := false)).toBaseIO
  -- It can have gone while this run waited.
  return if ← (root / "bin" / "lake").pathExists then some folder else none

/-- True if the folder `root` is a private Lake whose launcher is no longer installed (see the
module docstring). One that names no launcher is not from this version of the app. -/
def isEarlier (root : FilePath) : IO Bool := do
  let hash ← Ideil.Rt.IO.readControlText (root / "launcher.sha256") 64
  unless isHex 64 hash do return false
  let origin ← Ideil.Rt.IO.readControlText (root / originName) 4096
  let .ok stat ← (Ideil.Rt.IO.stat origin).toBaseIO | return true
  return stat.kind != .file || (← Ideil.Rt.sha256File origin) != hash

/-- The paths of the programs that run, or `none` when the system does not tell. -/
def runningPrograms? : IO (Option (Array String)) := do
  let ps : Ideil.Rt.IO.SpawnArgs := { cmd := "/bin/ps", args := #["-axww", "-o", "comm="] }
  let .ok (some out) ← (Ideil.Rt.IO.runUngated ps (some 5000)).toBaseIO | return none
  return if out.exitCode == 0 then some (out.stdout.splitOn "\n").toArray else none

/-- Remove the private Lake `name`, unless a run holds it. -/
private def removeUnheld (cache : FilePath) (name : String) : IO Bool := do
  let folder ← IO.FS.Handle.mk (cache / name) .read
  unless ← folder.tryLock do return false
  try
    -- Out of the way first, so that no run finds a part of it.
    let away ← aside cache name
    Ideil.Rt.IO.rename (cache / name) away
    Ideil.Rt.IO.removeAll away
    return true
  finally folder.unlock

/-- Remove from the folder `cache` the private Lakes of earlier installations, and what preparations
left that did not come to their end (see the module docstring). `current` is the name of the private
Lake that the caller runs, and `running` has the paths of the programs that run. The result is the
names of the folders removed. A folder that cannot be judged or removed stays. -/
def clean (cache : FilePath) (current : String) (running : Array String) :
    IO (Array String) := do
  let mut gone := #[]
  for name in (← Ideil.Rt.IO.listDirMax cache 4096).1 do
    let some entry := entry? name | continue
    let root := cache / name
    unless name != current && (← Ideil.Rt.IO.isRealDir root) do continue
    let act : IO Bool := match entry with
      | .part pid => do
        if ← Ideil.Rt.IO.processExists pid then return false
        Ideil.Rt.IO.removeAll root
        return true
      | .lake => do
        if running.any (·.startsWith (root.toString ++ "/")) then return false
        unless ← isEarlier root do return false
        removeUnheld cache name
    if (← act.toBaseIO).toOption == some true then gone := gone.push name
  return gone

end Ideil.Engine.CadPrepared
