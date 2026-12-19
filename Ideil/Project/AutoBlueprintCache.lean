/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean.Data.Name
import Ideil.Project.CacheDir
import Ideil.Rt.IO

/-!
# Where the auto-blueprint data is kept

The cache directory of `Ideil.Project.AutoBlueprint`. It is separate from the extractor, so that
the test mains can switch it off (`disabled`) without a link to the elaborator of Lean.

The directory comes from the first rule that applies:

* `IDEIL_AUTOBP=<dir>`, or `off` (no files: the data stays in memory);
* if that is unset, `IDEIL_HOME=<dir>` → `<dir>/autobp/` (`off` → off);
* else `IDEIL_CONFIG=off` → off, and `IDEIL_CONFIG=<file>` → `<its directory>/autobp/`;
* else `~/Library/Caches/ideil-cad/autobp/` on macOS (`$XDG_CACHE_HOME/ideil-cad/autobp/` on
  other systems).

In the directory, there is one folder for each project. A hash of the real path of the project
root gives the name of the folder (`projectDir`).
-/

namespace Ideil.Project.AutoBlueprint

open Lean System

/-- Set by the test executables: nothing is read from or written to a cache directory. -/
initialize disabled : IO.Ref Bool ← IO.mkRef false

/-- The cache directory (`none`: memory only). See the module docstring. The rule is that of
`Ideil.Project.CacheDir.dirFor`. `env` is `IDEIL_AUTOBP`, `ideilHome` is `IDEIL_HOME`, `config` is
`IDEIL_CONFIG` and `xdg` is `XDG_CACHE_HOME`. -/
def dirFor (env config home xdg : Option String) (mac : Bool) (ideilHome : Option String := none) :
    Option FilePath :=
  CacheDir.dirFor "autobp" env config home xdg mac ideilHome

/-- The cache directory of this process (`none`: memory only, also when `disabled` is set). -/
def dir : IO (Option FilePath) := do
  if ← disabled.get then return none
  return dirFor (← IO.getEnv "IDEIL_AUTOBP") (← IO.getEnv "IDEIL_CONFIG")
    (← Ideil.Rt.IO.homeDir?)
    (← IO.getEnv "XDG_CACHE_HOME") System.Platform.isOSX (← IO.getEnv "IDEIL_HOME")

/-- 16 hex digits of `h`. -/
def hex (h : UInt64) : String :=
  let s := String.ofList (Nat.toDigits 16 h.toNat)
  "".pushn '0' (16 - s.length) ++ s

/-- The folder of the project with canonical root `canon` in cache directory `d`. -/
def projectDir (d : FilePath) (canon : String) : FilePath := d / hex (hash canon)

/-- A module's file name in the project folder's `modules/`. -/
def moduleFileName (m : Name) : String := m.toString (escape := false) ++ ".json"

end Ideil.Project.AutoBlueprint
