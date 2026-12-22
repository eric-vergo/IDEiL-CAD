/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanTests.DocumentIdentity
import LeanTests.LakeReuse

/-!
# An import that Lake takes from its artifact cache

Run from `LeanTests/Engine.lean`'s `main` (`ideil-engine-test`, alone with `--cached-imports`).
A file of Lake's artifact cache is named by its content. A new build of a module names other files
there and leaves the old ones as they are. Thus an engine with the files of an earlier answer of
Lake imports the earlier build, and no file that it read changes. The checks use the real `lake`,
real builds in a terminal, and both engines:

1. **Opened again** (`reopened`): a file is closed, its import is built again, and the file is
   opened again. Its engine starts with what Lake names then.
2. **An earlier answer** (`earlier`): the import is built again after Lake answered and before the
   engine imports, or before an edit of the header imports again. The engine says that its inputs
   changed.
3. **An older file put back** (`putBack`): Lake puts the files of the cache back into the build
   folder with their old modification time, after the engine imported others. The engine says that
   its inputs changed.
4. **Files taken away** (`cleared`): the cache is on in the terminal only, whose build takes the
   import from the cache and removes its files from the build folder. A file opened again gets the
   new build, not a missing import.

`records` holds the rule that compares Lake's record of a build with the files of an import.
-/

namespace LeanTests.CachedImports

open Ideil.Engine Ideil.Project
open LeanTests.DocumentIdentity (kinds mentions settled)
open LeanTests.LakeReuse (withLake)
open LeanTests.Support (Check withTempDir)

/-- The document. Its messages name the axioms that `top` rests on, also through `base`. -/
def main : String :=
  "import A\n\ntheorem top (n : Nat) : n + 0 = n := base n\n\n#print axioms top\n"

/-- The import, with a proof or with `sorry`. -/
def base (proved : Bool) : String :=
  s!"theorem base (n : Nat) : n + 0 = n := {if proved then "by simp" else "sorry"}\n"

/-- The messages say that `top` rests on a `sorry`. -/
def onSorry (ms : Array String) : Bool := mentions ms "sorryAx"

/-- The messages give the axioms of `top`, and `sorryAx` is not one of them. -/
def sound (ms : Array String) : Bool := mentions ms "'top' depends on axioms: [propext]"

/-- A `lake` in `dir` that runs the one of the toolchain with the cache in `dir/cache`. `on` sets
`LAKE_ARTIFACT_CACHE`, as a user can do in one terminal. -/
def lakeIn (dir : System.FilePath) (on : Bool := false) : IO System.FilePath := do
  let real := (← Ideil.Rt.sysroot) / "bin" / "lake"
  let lake := dir / (if on then "lake-on" else "lake")
  let set := if on then "export LAKE_ARTIFACT_CACHE=true" else "unset LAKE_ARTIFACT_CACHE"
  IO.FS.writeFile lake s!"#!/bin/sh\nexport LAKE_CACHE_DIR='{dir / "cache"}'\n{set}\n\
    exec '{real}' \"$@\"\n"
  IO.setAccessRights lake { user := { read := true, write := true, execution := true } }
  return lake

/-- What a check gets: a project whose `Main.lean` imports `A`. -/
structure Case where
  /-- The name of the engine. -/
  kind : String
  /-- `Main.lean`. -/
  file : System.FilePath
  /-- A new engine for `Main.lean`. Lake's kept answers are not dropped first. -/
  make : IO (Engine × ProjectInfo)
  /-- Writes `A` with or without a proof, and builds all in a terminal. -/
  build : (proved : Bool) → IO Unit

/-- `act` for each of the two engines. The lakefile turns the cache on when `on`, and the
environment of the terminal does when `terminal`. -/
def eachKind (on terminal : Bool) (act : Case → IO Unit) : IO Unit := do
  for (kind, make) in kinds do
    withTempDir fun tmp => do
      let tmp ← IO.FS.realPath tmp
      let root := tmp / "p"
      let file := root / "Main.lean"
      IO.FS.createDirAll root
      IO.FS.writeFile (root / "lakefile.toml") <| "name = \"p\"\ndefaultTargets = [\"P\"]\n" ++
        (if on then "enableArtifactCache = true\n" else "") ++
        "\n[[lean_lib]]\nname = \"P\"\nroots = [\"A\", \"Main\"]\n"
      IO.FS.writeFile (root / "lean-toolchain") s!"{ideilToolchain}\n"
      IO.FS.writeFile file main
      let lake ← lakeIn tmp
      let shell ← lakeIn tmp (on := terminal)
      let build (proved : Bool) : IO Unit := do
        IO.FS.writeFile (root / "A.lean") (base proved)
        let r ← IO.Process.output { cmd := shell.toString, args := #["build"], cwd := some root }
        unless r.exitCode == 0 do throw (IO.userError s!"lake build: {r.stdout}{r.stderr}")
      withLake lake do
        -- (the embedded engine imports a few times only)
        Embedded.importCount.set 0
        try act { kind, file, make := make file, build } finally invalidate root

/-- `act` with a new engine that has `Main.lean` open, and its messages. -/
def Case.opened {α : Type} (c : Case) (act : Engine → ProjectInfo → Array String → IO α) :
    IO α := do
  let (eng, info) ← c.make
  try
    eng.openDoc c.file main
    act eng info (← settled eng)
  finally eng.shutdown

/-- A file that is closed and opened again, also when an engine of another file takes it. -/
def reopened (check : Check) : IO Unit := eachKind true false fun c => do
  c.build true
  c.opened fun _ info ms => check s!"{c.kind}: the import comes from the cache, with its proof"
    (sound ms && info.setup?.any (!·.importArts.isEmpty)) s!"{ms}"
  c.build false
  c.opened fun eng info ms => do
    check s!"{c.kind}: opened again after the import was built with `sorry`: the new build"
      (onSorry ms) s!"{(info.setup?.map (·.source))} {ms}"
    let i ← eng.inputs .all
    check s!"{c.kind}: opened again: its inputs are those of the new build"
      (i matches .unchanged _) s!"{repr i}"
    -- (the engine now has the setup before this build: the answer for its file must say so)
    c.build true
    let later ← info.recheck (← LeanTests.Support.permit .engine) c.file
    let late? ← match later.check? with
      | some t => pure (← IO.wait t).toOption
      | none => pure none
    let verdict := late?.map (lateVerdict (info.setup?.getD {}))
    check s!"{c.kind}: another build: the answer behind the engine asks for a restart"
      (verdict matches some (.restart _)) s!"{repr verdict}"

/-- An import that is made with an answer of Lake from before the last build. -/
def earlier (check : Check) : IO Unit := eachKind true false fun c => do
  c.build true
  let (eng, _) ← c.make
  try
    c.build false
    eng.openDoc c.file main
    let ms ← settled eng
    let i ← eng.inputs .all
    check s!"{c.kind}: the import was built between the answer of Lake and the import"
      (onSorry ms || i == .changed "A") s!"{repr i} {ms}"
  finally eng.shutdown
  c.build true
  c.opened fun eng _ ms => do
    let i ← eng.inputs .all
    check s!"{c.kind}: the inputs of the first import are confirmed"
      (sound ms && i matches .unchanged _) s!"{repr i} {ms}"
    c.build false
    eng.update 1 ("\n" ++ main)
    let ms ← settled eng
    let i ← eng.inputs .all
    check s!"{c.kind}: the import was built, and an edit of the header imports again"
      (onSorry ms || i == .changed "A") s!"{repr i} {ms}"

/-- The files that the engine read are replaced by older ones before it is first asked. -/
def putBack (check : Check) : IO Unit := eachKind false true fun c => do
  c.build false
  let olean := (c.file.parent.getD "") / ".lake" / "build" / "lib" / "lean" / "A.olean"
  let time : IO IO.FS.SystemTime := return (← olean.metadata).modified
  let first ← time
  c.build true
  c.opened fun eng info ms => do
    c.build false
    -- (the Lake of the editor puts the files into the build folder: it has no cache of its own)
    let some ws := info.ws? | throw (IO.userError "no workspace")
    discard <| computeSearchPath (← LeanTests.Support.permit .engine) ws c.file
    let i ← eng.inputs .all
    check s!"{c.kind}: an older file of the cache is put back after the import"
      (sound ms && (← time) == first && i == .changed "A") s!"{repr i} {ms}"

/-- The terminal has the cache, and the editor has not. -/
def cleared (check : Check) : IO Unit := eachKind false true fun c => do
  let olean := (c.file.parent.getD "") / ".lake" / "build" / "lib" / "lean" / "A.olean"
  c.build false
  c.build true
  c.opened fun _ _ ms => check s!"{c.kind}: cache in the terminal: the first build" (sound ms)
    s!"{ms}"
  c.build false
  let gone := !(← olean.pathExists)
  c.opened fun _ info ms =>
    check s!"{c.kind}: cache in the terminal: opened again after the files were taken away"
      (gone && onSorry ms) s!"{gone} {(info.setup?.map (·.source))} {ms}"

/-- What Lake's record of a build says of the files that an import read
(`Embedded.recordNames?`). -/
def records (check : Check) : IO Unit := do
  let arts (oleans code : Array System.FilePath) : Lean.ImportArtifacts := .ofArrays #[oleans, code]
  let says (record : String) (oleans : Array System.FilePath)
      (code : Array System.FilePath := #[]) : Option Bool :=
    Embedded.recordNames? record `D.A (arts oleans code)
  let plain := "{\"outputs\": {\"o\": [\"1.olean\"], \"i\": \"9.ilean\"}}"
  let parts := "{\"outputs\": {\"o\": [\"1.olean\", \"2.olean.server\", \"3.olean.private\"], \
    \"rs\": \"4.ir.sig\", \"r\": \"5.ir\"}}"
  check "records: the files of the build that the record is of"
    (says plain #["/c/1.olean"] == some true && says plain #["/c/7.olean"] == some false) ""
  check "records: a `module` file, with all its parts or with those that a `module` import reads"
    (says parts #["/c/1.olean", "/c/2.olean.server", "/c/3.olean.private"]
        #["/c/4.ir.sig", "/c/5.ir"] == some true &&
      says parts #["/c/1.olean", "/c/2.olean.server"] #["/c/4.ir.sig"] == some true) ""
  check "records: another private part, or other compiled code, is another build"
    (says parts #["/c/1.olean", "/c/2.olean.server", "/c/7.olean.private"] == some false &&
      says parts #["/c/1.olean"] #["/c/7.ir.sig"] == some false &&
      says parts #["/c/1.olean"] #["/c/4.ir.sig", "/c/7.ir"] == some false) ""
  check "records: compiled code that the record does not name is right only in its place"
    (says plain #["/c/1.olean"] #["/b/D/A.ir.sig", "/b/D/A.ir"] == some true &&
      says plain #["/c/1.olean"] #["/c/4.ir.sig"] == some false) ""
  check "records: a text that does not name the files says nothing"
    (["", "{", "[]", "{\"outputs\": null}", "{\"outputs\": {\"o\": [1]}}",
      "".pushn '[' 100000].all fun t => says t #["/c/1.olean"] == none) ""

/-- All checks of the module. -/
def run (check : Check) : IO Unit := do
  records check
  reopened check
  earlier check
  putBack check
  cleared check

end LeanTests.CachedImports
