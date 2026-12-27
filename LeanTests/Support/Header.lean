/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean.Environment
import LeanTests.Initializers
import LeanTests.Support.Check

/-!
# Units that elaborate a user's file

Many checks of the CAD layout elaborate the text of a document, as the CAD worker does, and look at
what the view makes of it. They need the environment that the imports of the document give. A unit
gets it from `inHeader`. The test program imports the modules one time (`header`), and all units of
the process share them.

A function of such checks has the type `Environment → IO (Array String)`. It gives its failures and
calls `tried` for each check, so that the test program counts them. It has a unit of its own, which
is one line:

`def folds (check : Check) : IO Unit := inHeader check "folds" foldFailures`

It never runs in a `run_cmd`: each build of a module below it would then run the checks again, in
the interpreter. `scripts/gen-registry.py --check` refuses that, and a function without a unit.
-/

namespace LeanTests.Support

open Lean (Environment Import)

/-- The checks of the function that `inHeader` runs now: the name of each, and whether it held. -/
initialize triedChecks : IO.Ref (Array (String × Bool)) ← IO.mkRef #[]

/-- Notes that the check `name` ran, and whether it held. The failure itself is for the array that
the function gives. -/
def tried (name : String) (ok : Bool) : IO Unit :=
  triedChecks.modify (·.push (name, ok))

/-- What the documents of the units import: the command `#cad` with the kernel, and `#sketch`. -/
def headerImports : Array Import := #[{ module := `CadView }, { module := `SketchView }]

/-- The environment of `header`, once it is made. -/
initialize headerRef : IO.Ref (Option Environment) ← IO.mkRef none

/-- The folders of the compiled modules that `headerImports` lead to, from the root of the checkout,
where the test program runs. Lake built them for the test program, which links the same modules. -/
def headerFolders : Lean.SearchPath :=
  [".", "cadview", "sketch", ".lake/packages/leancad"].map fun package =>
    System.FilePath.mk package / ".lake" / "build" / "lib" / "lean"

/-- The environment of a document that imports `headerImports`. The process makes it one time, since
Lean keeps each import until the process ends. -/
def header : IO Environment := do
  if let some env ← headerRef.get then return env
  Lean.initSearchPath (← Lean.findSysroot) headerFolders
  enableInits
  let env ← Lean.importModules headerImports {} (loadExts := true)
  headerRef.set (some env)
  return env

/-- Runs `failures` in `header`. Each check that it tried and that held is one check of the unit,
and so is each failure. A function that tried nothing has failed: a run that stops before its first
check says nothing about the app. -/
def inHeader (check : Check) (title : String) (failures : Environment → IO (Array String)) :
    IO Unit := do
  triedChecks.set #[]
  let bad ← failures (← header)
  let ran ← triedChecks.get
  for (name, ok) in ran do
    if ok then check s!"{title}: {name}" true ""
  for b in bad do
    let ls := b.splitOn "\n"
    check s!"{title}: {ls.headD ""}" false ("\n  ".intercalate (ls.drop 1))
  -- (a check that did not hold and gave no failure would else be lost)
  let lost := (ran.filter (!·.2)).size - bad.size
  check s!"{title}: the checks ran, and each that did not hold is told" (!ran.isEmpty && lost == 0)
    s!"{ran.size} checks, {lost} failures not told"

end LeanTests.Support
