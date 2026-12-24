/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Project.CadScene
import LeanTests.Support.Check
import LeanTests.Support.Permits

/-!
# Changes of the features of a part, through the CAD worker

Run by the lane `cadedits` of `tests/engine/run.sh` (`ideil-engine-test --cad-edits FOLDER`). A part
is written into the folder and opened as the CAD view opens it (`Session.openFor`). Each change is
asked of the worker process, written into the text and given back to it; then the solids of the new
text are drawn. Some line endings of the part are CRLF, and it has characters outside ASCII.

`LeanTests.FeatureWrite` and the fixture `FeatureWrite.lean` check what the changes write.
-/

namespace LeanTests.CadEdits

open Ideil.Core.Cad (FeatureEdit Make MakeArg applyEdits)
open Ideil.Engine Ideil.Project.CadWorker LeanTests.Support

/-- The part. -/
def part : String := "import CadView\nopen LeanKernel Solid\n\n\
  /-- The plate — 4 × 2. -/\r\n\
  def base : Res Solid := .ok (block (vec 0 0 0) (vec 4 2 1)) -- α\n\n\
  def drilled : Res Solid := do return (← base) \\ cylinder (vec 1 1 (-1)) (vec 1 1 2) (1 / 4)\n\n\
  #cad drilled\n"

/-- The arguments of a cylinder with the radius `r`. -/
def cylinder (x r : String) : Array MakeArg := #[
  { param := "p", text := s!"vec {x} 1 (-1)" }, { param := "q", text := s!"vec {x} 1 2" },
  { param := "r", text := r }]

/-- A bore of `input`. -/
def bore (input x r : String) : Make :=
  { op := "cylinder", stem := "bore", decl := "LeanKernel.Solid.cylinder", sign := "\\", input
    args := cylinder x r }

/-- The changes, each of the text that the one before it left, with a text that it must write. -/
def steps : List (String × FeatureEdit × String) := [
  ("insert", .insert (bore "drilled" "3" "1 / 4") "second" "drilled" .one, "#cad second"),
  ("change", .change "drilled" (bore "base" "1" "1 / 3"),
    "(← base) \\ cylinder (vec 1 1 (-1)) (vec 1 1 2) (1 / 3)"),
  ("rename", .rename "base" "plate", "def plate : Res Solid := .ok ("),
  ("delete", .delete "drilled" true, "(← plate) \\ cylinder (vec 3 1 (-1)) (vec 3 1 2)")]

/-- Runs the changes in the folder `dir` and prints the counts; `0` when all pass. -/
def main (dir : System.FilePath) : IO UInt32 := do
  let r ← IO.mkRef ({} : Result)
  let check := fun name ok detail => count r name ok fun _ => s!"FAIL {name} ({detail})"
  let file := dir / "Part.lean"
  IO.FS.writeFile file part
  let s ← Session.openFor file 0 part none fun _ => LeanTests.Support.permit .engine
  try
    let mut now := part
    for ((name, edit, wants), i) in steps.zipIdx do
      match ← s.edits edit with
      | .error e => check s!"cadedits: {name}" false e
      | .ok es =>
        now := applyEdits (now.splitOn "\n").toArray es.edits
        check s!"cadedits: {name}: the text"
          ((now.splitOn wants).length == 2 && (now.splitOn "4 × 2. -/\r\n").length == 2) now
        s.update (i + 1) now none
        match ← s.solids with
        | .error e => check s!"cadedits: {name}: the solids" false e
        | .ok (_, solids) =>
          let some solid := solids[0]? | check s!"cadedits: {name}: a solid" false now
          match ← s.fetch (.scene solid.decl 40) with
          | .error e => check s!"cadedits: {name}: the scene" false e
          | .ok a => s.release a; check s!"cadedits: {name}: the scene" true ""
    match ← s.edits (.delete "nothing" true) with
    | .error e => check "cadedits: a feature that is not there" ((e.splitOn "nothing").length > 1) e
    | .ok _ => check "cadedits: a feature that is not there" false "it was accepted"
  catch e => check "cadedits: no exception" false (toString e)
  finally s.close
  let r ← r.get
  IO.println s!"cadedits: {r.passed} passed, {r.failed} failed"
  return if r.failed == 0 then 0 else 1

end LeanTests.CadEdits
