/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Core.AppIdentity

/-!
# Where IDEiL keeps a cache

The rule that the caches of IDEiL share (`IDEIL_AUTOBP` of the auto-blueprint, `IDEIL_LIBRARY` of
the Library). The directory comes from the first rule that applies:

* the variable of the cache itself, `<dir>`, or `off` (no files);
* if that is unset, `IDEIL_HOME=<dir>` → `<dir>/<sub>/` (`off` → off);
* else `IDEIL_CONFIG=off` → off, and `IDEIL_CONFIG=<file>` → `<its directory>/<sub>/`;
* else `~/Library/Caches/ideil-cad/<sub>/` on macOS (`$XDG_CACHE_HOME/ideil-cad/<sub>/` on other
  systems); the folder name is `Ideil.AppIdentity.folder`.

Thus a run with a scratch `IDEIL_HOME` or config file keeps its caches next to them. Only a run
of the user gets to the cache folder of the platform.
-/

namespace Ideil.Project.CacheDir

open System

/-- The cache directory named `sub` in the platform's cache folder of the app (`none`: no home): the
folder `Ideil.AppIdentity.folder` in `~/Library/Caches` on macOS (`mac`), else in `XDG_CACHE_HOME`
(`xdg`) when it is set and not empty, else in `~/.cache`. -/
def platformDir (sub : String) (home xdg : Option String) (mac : Bool) : Option FilePath :=
  let app := Ideil.AppIdentity.folder
  if mac then home.map fun h => (h : FilePath) / "Library" / "Caches" / app / sub
  else match xdg with
    | some x =>
      if x.isEmpty then home.map fun h => (h : FilePath) / ".cache" / app / sub
      else some ((x : FilePath) / app / sub)
    | none => home.map fun h => (h : FilePath) / ".cache" / app / sub

/-- The cache directory named `sub` (`none`: no files). See the module docstring. `env` is the
variable of the cache itself, `ideilHome` is `IDEIL_HOME`, `config` is `IDEIL_CONFIG` and `xdg` is
`XDG_CACHE_HOME`. -/
def dirFor (sub : String) (env config home xdg : Option String) (mac : Bool)
    (ideilHome : Option String := none) : Option FilePath :=
  match env with
  | some "off" => none
  | some d => if d.isEmpty then fallback else some d
  | none => fallback
where
  /-- Without the cache's own variable: `IDEIL_HOME`'s, else `fromConfig`. -/
  fallback : Option FilePath :=
    match ideilHome with
    | some "off" => none
    | some h => if h.isEmpty then fromConfig else some ((h : FilePath) / sub)
    | none => fromConfig
  /-- Without `IDEIL_HOME`: next to `IDEIL_CONFIG`'s file, else `platform`. -/
  fromConfig : Option FilePath :=
    match config with
    | some "off" => none
    | some c => if c.isEmpty then platform else some (((c : FilePath).parent.getD ".") / sub)
    | none => platform
  /-- The platform's cache folder (`platformDir`). -/
  platform : Option FilePath := platformDir sub home xdg mac

end Ideil.Project.CacheDir
