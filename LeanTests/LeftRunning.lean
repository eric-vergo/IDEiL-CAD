/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanTests.FreshImports

/-!
# Computations that go on after a check

Run from `LeanTests/Engine.lean`'s `main` (`ideil-engine-test`, alone with `--left-running`).
Nothing stops a computation of leancad. It goes on in the process of the engine after the wait of
its `#cad` command, and when the command is gone. So does a loop of an `#eval`. The checks hold what
IDEiL does then (`docs/design/cad-command.md`, "Cost"):

1. **The engines** (`engines`) check the rest of the file, and tell if the present text still has
   the command (`Engine.EngineStatus.computing`).
2. **The engine program** (`program`) gives its answer and ends.

The watchdog of the supervised engine, and what the editor says, have tests of their own
(`stuckDecide` in `LeanTests/Engine.lean`, `tests/pty/test_crash.py`). The checks with an embedded
engine run in a process of their own (`LeanTests.Support.runParts`).
-/

namespace LeanTests.LeftRunning

open Ideil.Engine
open LeanTests.DocumentIdentity (mentions settled withEngine)
open LeanTests.FreshImports (eachFolder volumes)
open LeanTests.Support (Check runParts waitCheck waitUntil withTempDir)

/-- What the warning of a `#cad` command says that did not wait for its solid to the end. -/
def notFinished : String := "leancad has not finished this solid after 100 ms"

/-- A file whose first solid takes seconds, and its command does not wait for it: the height is the
greatest common divisor of two numbers with millions of digits. `solid` false leaves the command
out. The volume of the second solid is 1. -/
def late (solid : Bool := true) (below : String := "") : String :=
  "import CadView\nopen LeanKernel Solid\n" ++
    "def late (n : Nat) : Nat := Nat.gcd (n * 3 ^ 50000000) (n * 5 ^ 34000000)\n" ++
    (if solid then "set_option cad.timeout 100 in\n" ++
      "#cad block (vec 0 0 0) (vec 2 3 (Surd.ofRat (late 4 : Rat)))\n" else "") ++
    s!"#cad block (vec 0 0 0) (vec 1 1 1)\n{below}"

/-- Both engines, while the first solid of `late` is computed: after the file is opened, with text
typed below, after a restart, and when the command is deleted. -/
def engines (check : Check) : IO Unit := eachFolder fun kind make tmp => do
  let file := tmp / "Late.lean"
  IO.FS.writeFile file late
  withEngine make file fun eng _ => do
    let computing : IO Computing := return (← eng.status).computing
    let shows (what : String) (solid : Bool) (want : Computing) : IO Unit := do
      let ms ← settled eng
      -- (Lean lets the last command go shortly after the file is checked)
      waitUntil (return (← computing) == want) 5000
      let now ← computing
      check s!"{kind}: {what}"
        (now == want && volumes ms == ["1"] && mentions ms notFinished == solid)
        s!"{repr now} {ms}"
    eng.openDoc file late
    shows "the file is checked while leancad computes a solid of its text" true { present := 1 }
    eng.update 1 (late (below := "-- typed\n"))
    shows "text is typed below: the solid is still one of the present text" true { present := 1 }
    eng.restart
    -- (a restart ends the process of the supervised engine's worker, and not the editor's own)
    let past := if kind == "embedded" then 1 else 0
    shows "a restart: the solid is computed again" true { present := 1, past }
    eng.update 2 (late (solid := false))
    shows "the command is deleted: no text has the solid any more" false { past := past + 1 }
    waitCheck check s!"{kind}: the status tells when the computations have ended"
      (return !(← computing).any) 240000

/-- The engine program (the embedded engine) for the text `text`: its exit code and its output, or
nothing when it does not end within 90 s. -/
def answer? (text : String) (timeoutMs : Nat) : IO (Option (UInt32 × String)) :=
  withTempDir fun tmp => do
    let file := (← IO.FS.realPath tmp) / "Endless.lean"
    IO.FS.writeFile file text
    let some dir := (← IO.appPath).parent | throw (IO.userError "this program has no folder")
    let r? ← Ideil.Rt.IO.runUngated (timeoutMs? := some 90000) {
      cmd := (dir / "ideil-engine").toString
      args := #["--engine", "embedded", "--timeout", toString timeoutMs, "--diags", file.toString] }
    return r?.map fun r => (r.exitCode, r.stdout ++ r.stderr)

/-- The engine program with code that never ends: a solid, and an `#eval`. -/
def program (check : Check) : IO Unit := do
  let r? ← answer? (timeoutMs := 60000) <| "import CadView\nopen LeanKernel Solid\n" ++
    "def count : Nat → Nat → Nat\n  | 0, a => a\n  | n + 1, a => count n (a + n % 3)\n" ++
    "set_option cad.timeout 100 in\n" ++
    "#cad block (vec 0 0 0) (vec 2 3 (Surd.ofRat (count 1000000000000 1 : Rat)))\n" ++
    "#cad block (vec 0 0 0) (vec 1 1 1)\n"
  check "program: it gives the messages of the file and ends while leancad computes a solid"
    (r?.any fun (code, out) => code == 0 && mentions #[out] notFinished && volumes #[out] == ["1"])
    s!"{r?}"
  let r? ← answer? (timeoutMs := 3000) <|
    "partial def loop (n : Nat) : Nat := loop (n + 1)\n#eval loop 0\n"
  check "program: it ends at its time limit while an #eval loops"
    (r?.any fun (code, out) => code == 2 && mentions #[out] "engine timeout after 3000 ms") s!"{r?}"

/-- Every check. -/
def run (check : Check) : IO Unit := do
  runParts decl_name% check [("engines", engines)]
  program check

end LeanTests.LeftRunning
