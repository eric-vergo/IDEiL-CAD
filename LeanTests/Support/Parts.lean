/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean.Data.Json
import LeanTests.Support.Check

/-!
# Units in parts, each in a process of its own

Lean keeps each import until its process ends. The first import of a module maps its compiled files,
and each later one copies them to the memory of the process: about 2 GB for `Lean` or for `CadView`,
and 0.4 GB for `Init` or for `CadView.Scene.Basic`. The embedded engine imports in the process that
creates it, so many checks of that engine in one process would take tens of gigabytes.

`runParts` runs each part of a unit in a new process of the test program, which ends with the part.
**A part has at most three imports of `Lean` or of `CadView`**, so its process stays below 8 GB. The
new process finds the part by two names: that of the unit in `IDEIL_TEST_UNITS`
(`LeanTests.Support.Units`), with which its main comes to the same `runParts`, and that of the part
in `IDEIL_TEST_PART`. It writes a line for each check, and the process that started it counts these
checks as its own. The last line has the number of the checks, so a line that is lost and a process
that ends too early are a failed check.
-/

namespace LeanTests.Support

open Lean (Json fromJson? toJson)
open Ideil.Rt.IO (LineReader spawnUngated)

/-- What the process of a part tells the process that started it, one line for each value. -/
private inductive Said where
  /-- A check. -/
  | check (name : String) (ok : Bool) (detail : String)
  /-- The end of the part, with the number of its checks. `apart` is the number of the checks that
  are not among them because they were not comparable (`notComparable`). -/
  | done (checks apart : Nat)
  deriving Lean.ToJson, Lean.FromJson

/-- The start of each line of a `Said`. The rest of the output of a part is not read. -/
private def mark : String := "part: "

/-- Runs a part in this process, for the process that reads its output (`startPart`). Then this
process ends, without the rest of its main. -/
private def servePart (part : Check → IO Unit) : IO Unit := do
  let out ← IO.getStdout
  let say (s : Said) : IO Unit := do
    out.putStr s!"{mark}{(toJson s).compress}\n"
    out.flush
  let checks ← IO.mkRef 0
  part fun name ok detail => do
    checks.modify (· + 1)
    say (.check name ok detail)
  say (.done (← checks.get) (← notComparable.get))
  removeScratch
  IO.Process.exit 0

/-- Runs the part `name` of `unit` in a new process, and gives its checks to `check`. One more check
is that the process came to the end of the part, and that no line was lost. -/
private def startPart (unit : Lean.Name) (check : Check) (name : String) : IO Unit := do
  let child ← spawnUngated {
    cmd := (← IO.appPath).toString
    env := #["SHARD", "CLAIMS", "COSTS", "RERUN", "UNIT_TIMES"].map (s!"IDEIL_TEST_{·}", none) ++
      #[("IDEIL_TEST_UNITS", some unit.toString), ("IDEIL_TEST_PART", some name)]
    stderr := .inherit }
  let mut checks := 0
  let mut done := false
  if let some out := child.stdout? then
    let lines ← LineReader.new out
    repeat
      let some line ← lines.next | break
      let some said := line.dropPrefix? mark | continue
      match (Json.parse said.toString >>= fromJson? : Except String Said) with
      | .ok (.check what ok detail) =>
        checks := checks + 1
        check what ok detail
      | .ok (.done n apart) =>
        done := n == checks
        notComparable.modify (· + apart)
        break
      | .error _ => break
    out.close
  let code ← child.wait
  check s!"{unit}, {name}: its process gives each check, and ends after the last one"
    (done && code == 0) s!"{checks} checks, exit code {code}"

/-- Runs the parts of a unit in their order, each in a process of its own. `unit` is the name of the
unit in the main, that is the name of the function that calls this (`decl_name%`). In the process of
a part nothing runs after this, so a unit calls it before its other checks. -/
def runParts (unit : Lean.Name) (check : Check) (parts : List (String × (Check → IO Unit))) :
    IO Unit := do
  match ← IO.getEnv "IDEIL_TEST_PART" with
  | some name =>
    let some part := parts.lookup name | throw (IO.userError s!"{unit} has no part {name}")
    servePart part
  | none => for (name, _) in parts do startPart unit check name

end LeanTests.Support
