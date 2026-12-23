/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import Lean

/-!
# CAD diagnostics over repeated imports in one compiler process

Run under the private compiler with the argument `managed`, or with stock Lean and no
arguments. Each document begins with a cold zero-wait miss. Repeated commands in the
same document hit the candidate and measurement caches. Reimporting must miss again.
-/

open Lean

private def block := "#cad block (vec 0 0 0) (vec 2 3 4)"

private def clipped (n : Nat) : String :=
  s!"#cad block (vec 0 0 0) (vec 1 1 1) ∩ halfSpace \
    (vec (-(degrees {n}).2) (degrees {n}).1 0) 0"

private def waitNone := "set_option cad.timeout 0 in\n"

private def document (height : Nat) := String.intercalate "\n" [
  "import CadView",
  "open LeanKernel Solid set_option cad.bounds false",
  waitNone ++ block,
  block,
  waitNone ++ block,
  "set_option cad.evaluate false in\n#cad ball (vec 0 0 0) 3",
  s!"def sample : Solid := block (vec 0 0 0) (vec 2 3 {height})",
  "@[cad_proves sample] theorem corner : sample.holds (vec 0 0 0) = true := by decide +kernel",
  "#cad sample",
  clipped 90,
  waitNone ++ clipped 90,
  clipped 20,
  "#cad block (vec 0 0 0) (vec 3 2 1) ∪ ball (vec 0 0 0) 0",
  "set_option cad.boundsDepth 17 in\n#cad sample",
  "set_option cad.scanBudget 0 in\n#cad sample",
  "#cad (Except.ok sample : Res Solid)",
  "opaque side : Surd := 4",
  "#cad block (vec 0 0 0) (vec 2 3 side)",
  "inductive Shade where | red | blue deriving DecidableEq, Ord, BEq",
  "def width : Rat := if compare Shade.red Shade.blue == .lt then 2 else 1",
  "#cad block (vec 0 0 0) (vec (Surd.ofRat width) 1 1)"
]

private def check (ok : Bool) (why : String) : IO Unit :=
  unless ok do throw (IO.userError why)

private def count (s part : String) : Nat := (s.splitOn part).length - 1

private def verify (managed : Bool) (height : Nat) (messages : MessageLog) : IO Unit := do
  let output := String.intercalate "\n" (← messages.toList.mapM fun m => do m.toString)
  IO.println output
  check (count output "has not finished this solid after 0 ms" == 1) "cold or warm memo"
  let reports := (output.splitOn "\n").filter (·.startsWith "volume ")
  check (reports.length == 9 && count output "boundary 6 plane" == 8) "lost a report"
  check (count output "Theorems linked to this solid" == 1 && output.contains "corner") "link"
  check (count output "17:37: error: leancad refused this part" == 1) "refusal"
  check (count output "depth of at most 16" == 1) "depth"
  check (count output "more definitions than #cad" == 1) "scan"
  check (count output "marks the angle 20" == 1) "rounded angle"
  check (count output "volume about 0.181985, approximate" == 1) "clipped volume"
  check (count output "side is an opaque constant" == 1) "independent reason"
  check (count output "volume about 113." == 0 && !output.contains "volume 36·π") "disabled"
  let exact := "exact, not proved"
  if managed then
    check (count output "volume 24, exact, not proved" == (if height == 4 then 4 else 2))
      "ordinary block or same input after edit"
    check (count output "volume 30, exact, not proved" == (if height == 5 then 2 else 0))
      "changed volume"
    check (count output "volume 2, exact, not proved" == 1) "derived order"
    check (count output "volume 1, exact, not proved" == 2) "right angle"
    check (count output "volume about 24.000000, approximate" == 1) "opaque value"
    check (output.contains "could not confirm that this recipe") "opaque binding"
  else
    check (!output.contains exact && count output "could not confirm the origin" == 9)
      "unmanaged measurement"

private unsafe def elaborate (managed : Bool) (height : Nat) : IO Unit := do
  enableInitializersExecution
  let ctx := Parser.mkInputContext (document height) "Sample.lean"
  let (header, state, messages) ← Parser.parseHeader ctx
  let (env, messages) ← Elab.processHeader header {} messages ctx (mainModule := `Sample)
  let s ← Elab.IO.processCommands ctx state (Elab.Command.mkState env messages {})
  verify managed height s.commandState.messages

/-- Check two edits and a return to the first text. No workspace files are required. -/
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let managed := args == ["managed"]
  for height in [4, 5, 4] do elaborate managed height
  IO.println "CAD import diagnostics passed"
