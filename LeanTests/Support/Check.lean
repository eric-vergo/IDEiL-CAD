/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Project.Config
import Ideil.Project.Tree
import Ideil.Project.ThemeFile
import Ideil.Project.Session
import Ideil.Project.ScratchFile
import Ideil.Project.BlueprintCache
import Ideil.Project.AutoBlueprintCache
import Ideil.Project.Library
import Ideil.Project.Recovery
import Ideil.Project.Trust
import LeanTests.Support.Units

/-!
# Shared checking helpers

What every test module and test main shares for checking.

* `Check`: the callback a test module's `run` receives (`name`, `ok`, `detail`).
* `Result` and `count`: the pass/fail counter of the test mains (`ideil-test`, `ideil-gui-test`,
  `ideil-engine-test`); each main keeps its own failure line format.
* `IDEIL_TEST_NAMES` (any value): every passing check also prints `PASS: <name>` on stdout, so two
  trees can be compared check by check (`… | grep '^PASS: ' | sort | diff`). Unset (the default),
  only the counts and failures are printed.
* `disableHomeFiles`: the test mains never read or write the user's files under
  `~/.config/ideil-cad/`.
* `trustFixtureRoots`: the test mains' workspace trust, a scratch trust file naming the fixture
  roots (`/tmp`, `$TMPDIR`, the working directory), as `scripts/home-isolate.sh` names them for
  the suites it starts; a test of trust itself sets its own mode (`Ideil.Project.Trust.override`).
-/

namespace LeanTests.Support

/-- The pass / fail counters of a test main. -/
structure Result where
  /-- The number of checks that passed. -/
  passed : Nat := 0
  /-- The number of checks that failed. -/
  failed : Nat := 0

/-- `PASS: <name>` on stdout when `IDEIL_TEST_NAMES` is set. -/
def notePass (name : String) : IO Unit := do
  if (← IO.getEnv "IDEIL_TEST_NAMES").isSome then IO.println s!"PASS: {name}"

/-- Count one check in `r`; a failure prints `failLine ()` on stderr. While a timing unit runs in
the timing stage the check is held back instead (`LeanTests.Support.holding`), and counted or
reported not comparable when the unit ends. -/
def count (r : IO.Ref Result) (name : String) (ok : Bool) (failLine : Unit → String) : IO Unit := do
  checksSeen.modify (· + 1)
  let work : IO Unit := do
    if ok then
      notePass name
      r.modify fun x => { x with passed := x.passed + 1 }
    else
      r.modify fun x => { x with failed := x.failed + 1 }
      IO.eprintln (failLine ())
  match ← holding.get with
  | some hs => holding.set (some (hs.push { name, ok, replay := work }))
  | none => work

/-- The same on a `(passed, failed)` pair (the unit test's theme and highlighting blocks). -/
def countPair (r : IO.Ref (Nat × Nat)) (name : String) (ok : Bool) (failLine : Unit → String) : IO
  Unit := do
  checksSeen.modify (· + 1)
  if ok then
    notePass name
    r.modify fun (p, f) => (p + 1, f)
  else
    r.modify fun (p, f) => (p, f + 1)
    IO.eprintln (failLine ())

/-- `FAIL: <name>` and, when there is one, the detail on the next line, indented (the stub suite's
format). -/
def failIndented (name detail : String) : String :=
  s!"FAIL: {name}{if detail.isEmpty then "" else "\n  " ++ detail}"

/-- This test main's scratch folder (`scratchRoot`), once made. -/
initialize scratchRef : IO.Ref (Option System.FilePath) ← IO.mkRef none

/-- This test main's scratch folder: one `ideil-<n>-<k>` folder under `$TMPDIR`
(`Rt.IO.createTempDir`, mode 0700), made at the first call and the same afterwards. The main
removes it when it ends (`withScratch`). -/
def scratchRoot : IO System.FilePath := do
  if let some d ← scratchRef.get then return d
  let d ← Ideil.Rt.IO.createTempDir 0o700
  scratchRef.set (some d)
  return d

/-- Removes this test main's scratch folder (`scratchRoot`) and all it holds, when one was made;
nothing else. -/
def removeScratch : IO Unit := do
  if let some d ← scratchRef.get then
    try Ideil.Rt.IO.removeAll d catch _ => pure ()
    scratchRef.set none

/-- `act`, then this test main's scratch folder removed (`removeScratch`), also when a check of
`act` failed or `act` threw. A test main that uses `disableHomeFiles` or `trustFixtureRoots` runs
its body in it, so a run leaves no folder in `$TMPDIR` (a killed process leaves its one folder). -/
def withScratch {α : Type} (act : IO α) : IO α := do
  try act finally removeScratch

/-- Workspace trust for a test main: `Ideil.Project.Trust.override` set to a trust file in the
main's scratch folder (`scratchRoot`) that names the fixture roots (`/tmp`, `$TMPDIR` and the
working directory, the checkout, each by its real path), so a test that opens a fixture runs its
engine and git as before and no check reads or writes the user's `~/.config/ideil-cad/trust`. -/
def trustFixtureRoots : IO Unit := do
  let tmp? := (← IO.getEnv "TMPDIR").filter (!·.isEmpty)
  let roots := #["/tmp"] ++ tmp?.toArray ++ #[(← IO.currentDir).toString]
  let mut text := ""
  for r in roots do
    let c ← Ideil.Project.ConfigDir.canonical r
    text := Ideil.UI.TrustStore.add text c
  let f := (← scratchRoot) / "trust"
  IO.FS.writeFile f text
  Ideil.Project.Trust.override.set (some (.store (some f)))
  kept "the trust mode (Ideil.Project.Trust.override)" do
    return toString (repr (← Ideil.Project.Trust.override.get))

/-- The test mains never touch the user's settings files: config, recent list, theme, sessions,
scratch history, blueprint fingerprints, trust records (`trustFixtureRoots`); crash-recovery
copies go to the main's scratch folder (`scratchRoot`). -/
def disableHomeFiles : IO Unit := do
  Ideil.Project.Config.disabled.set true  -- never the user's ~/.config/ideil-cad/config
  Ideil.Project.Tree.recentDisabled.set true  -- nor its recent list
  Ideil.Project.ThemeFile.disabled.set true  -- nor its theme.conf
  Ideil.Project.Session.disabled.set true  -- nor its sessions/
  Ideil.Project.ScratchFile.disabled.set true  -- nor its scratch history
  Ideil.Project.BlueprintCache.disabled.set true  -- nor blueprint fingerprint records
  Ideil.Project.AutoBlueprint.disabled.set true  -- nor auto-blueprint data
  Ideil.Project.Library.disabled.set true  -- nor the Library's downloads
  -- nor its recover/ folder
  Ideil.Project.Recovery.dirOverride.set (some ((← scratchRoot) / "recover"))
  kept "the settings files switched off (Ideil.Project.*.disabled, Recovery.dirOverride)" do
    return toString [← Ideil.Project.Config.disabled.get, ← Ideil.Project.Tree.recentDisabled.get,
      ← Ideil.Project.ThemeFile.disabled.get, ← Ideil.Project.Session.disabled.get,
      ← Ideil.Project.ScratchFile.disabled.get, ← Ideil.Project.BlueprintCache.disabled.get,
      ← Ideil.Project.AutoBlueprint.disabled.get, ← Ideil.Project.Library.disabled.get] ++
      s!" {(← Ideil.Project.Recovery.dirOverride.get).isSome}"
  trustFixtureRoots  -- nor its trust file: the fixture roots are trusted

end LeanTests.Support
