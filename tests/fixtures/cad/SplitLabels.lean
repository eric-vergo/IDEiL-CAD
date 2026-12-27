/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
-/
import Std

/-! # The first cube in Bodies.lean has two guaranteed intervals and an unproved sum. -/

/-- Read the first split cube by its diagnostic position. Each bound belongs to its own row. -/
def checkCube (file : String) : IO Unit := do
  let messages := (← IO.FS.readFile file).splitOn "\n"
  let [message] := messages.filter (fun m => m.startsWith "21:6" && m.contains " info: ")
    | throw (IO.userError s!"{file}: expected one report on the split cube")
  let [_, text] := message.splitOn " info: " | throw (IO.userError message)
  let total :: inside :: outside :: _ := text.splitOn "⏎" | throw (IO.userError message)
  let half := "32, exact, not proved (32.00000000000 ± 0.00000000001, guaranteed)"
  unless total == "2 bodies, volume 64, exact, not proved (64.00000000000 ± 0.00000000001, \
      computed bounds, not proved)" &&
      inside == "  halves.inside: " ++ half && outside == "  halves.outside: " ++ half do
    throw (IO.userError s!"{file}: unexpected labels on the split cube\n{message}")

/-- Check each diagnostic stream separately. -/
def main (files : List String) : IO Unit := do
  if files.isEmpty then throw (IO.userError "missing split cube diagnostics")
  files.forM checkCube
