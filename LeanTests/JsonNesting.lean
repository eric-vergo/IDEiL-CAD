/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Core.JsonDepth
import Ideil.Project.AutoBlueprint
import Ideil.Project.BlueprintCache
import Ideil.Project.BlueprintManifest
import Ideil.Project.CodeSite
import Ideil.Project.CodeSiteStatements
import Ideil.Project.Ilean
import Ideil.Project.JsonCap
import Ideil.Project.Setup
import Ideil.Project.WorkspaceSymbols
import LeanTests.Support.Check
import LeanTests.Support.TempDir

/-!
# JSON from a project: IDEiL's nesting cap

Run from `LeanTests/Gui.lean`'s `main` (`ideil-gui-test`; alone with
`IDEIL_TEST_UNITS=JsonNesting.run`). Every JSON file IDEiL reads from a project or its build
products is judged by `Ideil.Core.JsonDepth` before a parser runs. Each reader gets a text nested
eight million levels deep (16 MB, far past the cap)
and answers at once, as for a malformed file, with nothing parsed; a text nested as deep as the cap
is still read, and the real files' depth (at most ten) is far below it.
-/

namespace LeanTests.JsonNesting

open LeanTests.Support (Check withTempDir)
open Ideil.Project

/-- An array nested `n` deep (`[[…]]`). -/
def nested (n : Nat) : String :=
  String.ofList (List.replicate n '[') ++ String.ofList (List.replicate n ']')

/-- `nested n` as the value of `key` in an object, so a reader that looks for the key finds it
inside the nest's object. -/
def nestedIn (key : String) (n : Nat) : String := s!"\{\"{key}\": {nested n}}"

/-- The depth of every test text: far past the cap. -/
def deep : Nat := 8000000

/-- The longest a refused file may take to be answered (ms): the scan stops at the first level past
the cap; the rest is reading and decoding the 16 MB, with room for a loaded machine. -/
def quickMs : Nat := 2000

/-- Runs `act`, and checks under `name` that it answered within `quickMs` and that `ok` holds of
its answer. -/
def quick {α : Type} (check : Check) (name : String) (act : IO α) (ok : α → Bool) : IO Unit := do
  let (a, took) ← LeanTests.Support.timeOf act
  check s!"JSON cap: {name}: refused" (ok a) ""
  LeanTests.Support.loadBoundTime check s!"JSON cap: {name}: refused at once" took
    (.ofMs quickMs)

/-- The scan itself, and the readers of the module docstring. -/
def run (check : Check) : IO Unit := withTempDir fun tmp => do
  let tooDeep := nested deep
  let within := Ideil.Core.JsonDepth.textWithin
  let cap := Ideil.Core.JsonDepth.maxDepth
  let refusal := Ideil.Core.JsonDepth.refusal
  check "JSON cap: the scan refuses past the cap and reads at the cap; quoted brackets do not count"
    (!within tooDeep && within (nested cap) && !within (nested (cap + 1)) &&
     within s!"[\"{String.ofList (List.replicate 2000 '[')}\\\"\"]") ""
  check "JSON cap: the refusal is one message, before any parser"
    ((match JsonCap.parse tooDeep with | .error e => e == refusal | .ok _ => false) &&
     (JsonCap.parse (nested cap)).isOk) ""
  -- the `.ilean` files: references and workspace symbols
  let lib := tmp / "lib"
  IO.FS.createDirAll lib
  let f := lib / "Deep.ilean"
  IO.FS.writeFile f (nestedIn "decls" deep)
  let m : Ilean.ModuleFile :=
    { module := `Deep, ilean := f, source := tmp / "Deep.lean", pkgDir := tmp, package := "p" }
  quick check "an .ilean file (references)"
    (try discard (Ilean.load m); pure "" catch e => pure (toString e))
    (fun e => (e.splitOn refusal).length > 1)
  quick check "an .ilean file (the parse of the uses search)"
    (pure (Ilean.parse (nestedIn "decls" deep))) (!·.isOk)
  quick check "an .ilean file (workspace symbols)" (WorkspaceSymbols.readFile m)
    (fun e => e.skipped && e.decls.isEmpty)
  -- the Verso blueprint's manifest and HTML cache
  quick check "a blueprint manifest (a node)"
    (pure (BlueprintManifest.nodeOf (nestedIn "graphs" deep) "x")) (·.isNone)
  quick check "a blueprint manifest (the graph's nodes)"
    (pure (BlueprintManifest.graphNodeDecls (nestedIn "graphs" deep))) (·.isEmpty)
  quick check "a blueprint manifest and HTML cache (statements)"
    (pure (CodeSiteStatements.fromManifest (nestedIn "graphs" deep) (nestedIn "html" deep)))
    (·.isEmpty)
  quick check "a built site's TeX prelude"
    (pure (CodeSiteStatements.versoPrelude
      s!"window.bpTexPreludeTable = Object.assign(\{}, window.bpTexPreludeTable || \{}, \
        {nestedIn "default" deep});")) (·.isEmpty)
  -- the code-site cache and the project's own files
  let site := tmp / "site"
  IO.FS.createDirAll site
  IO.FS.writeFile (site / "site.json") (nestedIn "format" deep)
  quick check "the code-site cache's record" (CodeSite.loadRecord site) (·.isNone)
  quick check "lake-manifest.json (path packages, blueprint)"
    (pure (BlueprintCache.pathPackages (nestedIn "packages" deep))) (·.isEmpty)
  quick check "lake-manifest.json (path packages, generated site)"
    (pure (AutoBlueprint.pathPackages tmp (nestedIn "packages" deep))) (·.isEmpty)
  quick check "lake-manifest.json (package entries)"
    (pure (manifestEntries tmp (nestedIn "packages" deep))) (·.isEmpty)
  quick check "package-overrides.json (package entries)"
    (pure (manifestEntries tmp "{}" (nestedIn "packages" deep))) (·.isEmpty)
  quick check "Lake's setup-file answer" (pure (parseSetupFile (nestedIn "paths" deep))) (!·.isOk)

end LeanTests.JsonNesting
