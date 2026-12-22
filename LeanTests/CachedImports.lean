/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanTests.DocumentIdentity
import LeanTests.LakeReuse
import LeanTests.Support.Parts

/-!
# Imports whose files are not where the search path leads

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

Lake leaves the compiled file of a module that moves to another package, so two build folders hold
one. These checks have such a module, whose proof became `sorry` with the move:

5. **A module that moved** (`moved`): into a package and out of it, with a name that sorts before or
   after the others. The engine imports the file that Lake names. An engine that starts from the
   project record, or whose header got the import after Lake's answer, does not confirm its inputs.
6. **A module that was taken away** (`takenAway`): only its old compiled file is there. An engine
   whose header got the import after Lake's answer does not confirm its inputs, and Lake's answer
   does not count, because it does not name the module.
7. **The files of an answer** (`exact`) and **another header** (`otherHeader`): what is imported
   from the file that Lake names, and an answer that is not kept for a file with other imports.
8. **A module that moved, with the cache on** (`movedCached`, `folders`): the folder of the source
   tells which of two records of Lake is the module's. When it does not, nothing is confirmed.
9. **A source that is edited and not built** (`notBuilt`): an engine that starts from the answer
   kept for its file, or that goes on with the setup that it has, gets Lake's word behind it.
10. **The account of an import** (`accounted`, `account`): Lake's answer counts only when it names
   each module that the import loaded, with the file that was loaded.
11. **A module with the name of one of the toolchain** (`sameName`): Lake names the project's own
   one, which was not built when the engine imported the other.
12. **An answer that took too long** (`tooLate`): the file gets no mark, and the next answer counts.

`records` holds the rule that compares Lake's record of a build with the files of an import. The
checks with an engine run in processes of their own (`LeanTests.Support.runParts`), because a
process keeps the memory of each import that its embedded engine makes.
-/

namespace LeanTests.CachedImports

open Ideil.Engine Ideil.Project
open LeanTests.DocumentIdentity (kinds mentions settled)
open LeanTests.LakeReuse (withLake)
open LeanTests.Support (Check runParts withTempDir)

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
`LAKE_ARTIFACT_CACHE`, as a user can do in one terminal. The module that the file `dir/left-out`
names is taken out of each answer (`importArts` of `setup-file`). -/
def lakeIn (dir : System.FilePath) (on : Bool := false) : IO System.FilePath := do
  let real := (← Ideil.Rt.sysroot) / "bin" / "lake"
  let lake := dir / (if on then "lake-on" else "lake")
  let set := if on then "export LAKE_ARTIFACT_CACHE=true" else "unset LAKE_ARTIFACT_CACHE"
  IO.FS.writeFile lake <| s!"#!/bin/sh\nexport LAKE_CACHE_DIR='{dir / "cache"}'\n{set}\n\
    [ -s '{dir / "left-out"}' ] || exec '{real}' \"$@\"\n\
    out=$('{real}' \"$@\"); code=$?; m=$(cat '{dir / "left-out"}')\n" ++
    "printf '%s\\n' \"$out\" | \
      sed -E \"s/,?\\\"$m\\\":\\[\\[[^]]*\\](,\\[[^]]*\\])*\\]//; s/\\{,/{/\"\nexit $code\n"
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

/-- The verdict of Lake's answer about the import that `eng` made of `text`, as the editor asks for
it once the check is over. `number?` replaces the number of that import. -/
def Case.answered (c : Case) (eng : Engine) (info : ProjectInfo) (text : String)
    (number? : Option Nat := none) : IO (Option LateVerdict) := do
  let made : Imported := { engine := eng, number? := number? <|> (← eng.status).imported? }
  let later ← info.recheck (← LeanTests.Support.permit .engine) c.file (text? := some text)
    (made? := some made)
  if let some t := later.check? then discard <| IO.wait t
  if let some t := later.account? then discard <| IO.wait t
  later.lateVerdict? (some c.file)

/-- The verdict says that Lake does not name the module `m`. -/
def unnamed (v? : Option LateVerdict) (m : String) : Bool :=
  match v? with
  | some (.warn why) => why.startsWith s!"Lake does not name the imported module {m},"
  | _ => false

/-- Which times say that a file can have been written since the import started. -/
def times (check : Check) : IO Unit := do
  let s := 1000000000
  let start := 100 * s + 400000000
  for (what, mtime, ctime, since) in [("before", 99 * s + 1, 100 * s + 1, false),
      ("at the start", start, 1, true), ("moved in, with an old time", 1, start + 1, true),
      ("a volume of whole seconds, in the same second", 100 * s, 100 * s, true),
      ("a volume of whole seconds, two seconds before", 98 * s, 98 * s, false),
      ("an old time of whole seconds, moved in before", 7 * s, 99 * s + 1, false)] do
    check s!"times: {what}" (Embedded.writtenSince start mtime ctime == since) ""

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

/-- `act` for each engine in a project with a package `dep` by path. It gets a function that builds
all in a terminal, with the module `name` in the package or in the project. `Main.lean` rests on
`name` through `Mid.lean`. -/
def eachMove (name : String) (act : Case → (System.FilePath → Bool → Bool → IO Unit) → IO Unit)
    (on : Bool := false) : IO Unit := do
  for (kind, make) in kinds do
    withTempDir fun tmp => do
      let tmp ← IO.FS.realPath tmp
      let (root, dep) := (tmp / "p", tmp / "dep")
      let file := root / "Main.lean"
      for d in [root, dep] do
        IO.FS.createDirAll d
        IO.FS.writeFile (d / "lean-toolchain") s!"{ideilToolchain}\n"
      IO.FS.writeFile (dep / "Apart.lean") "def apart := 1\n"
      IO.FS.writeFile (root / "Fine.lean") "import Apart\n\ntheorem fine : apart = 1 := rfl\n"
      IO.FS.writeFile (root / "Mid.lean") s!"import {name}\nimport Apart\n"
      IO.FS.writeFile file (main.replace "import A" "import Mid")
      let lake ← lakeIn tmp
      let own := s!"\n[[lean_lib]]\nname = \"{name}\"\n"
      let state (dir : System.FilePath) (inside proved : Bool) : IO Unit := do
        for d in [root, dep] do
          if ← (d / s!"{name}.lean").pathExists then IO.FS.removeFile (d / s!"{name}.lean")
        IO.FS.writeFile (dir / s!"{name}.lean") (base proved)
        IO.FS.writeFile (root / "lakefile.toml") <| "name = \"p\"\ndefaultTargets = [\"P\"]\n" ++
          (if on then "enableArtifactCache = true\n" else "") ++ "\n[[require]]\nname = \"dep\"\n\
          path = \"../dep\"\n\n[[lean_lib]]\nname = \"P\"\n\
          roots = [\"Main\", \"Mid\", \"Fine\"]\n" ++ (if inside then "" else own)
        IO.FS.writeFile (dep / "lakefile.toml") <| "name = \"dep\"\n" ++
          (if on then "enableArtifactCache = true\n" else "") ++
          "\n[[lean_lib]]\nname = \"Apart\"\n" ++ (if inside then own else "")
        let r ← IO.Process.output { cmd := lake.toString, args := #["build"], cwd := some root }
        unless r.exitCode == 0 do throw (IO.userError s!"lake build: {r.stdout}{r.stderr}")
      withLake lake do
        Embedded.importCount.set 0
        try act { kind, file, make := make file, build := fun _ => pure () } state
        finally invalidate root

/-- The answer of an engine that Lake did not tell which file is the module's. -/
def unsure (i : InputsState) (why : Lean.Name → String) (m : Lean.Name) : Bool :=
  i == .incomplete (why m)

/-- A module that moves between the project and a package, and leaves its compiled file. `cases` has
the name of the module, and true when it moves into the package. -/
def moved (cases : List (String × Bool)) (check : Check) : IO Unit := do
  for (name, inside) in cases do
    let what := s!"{name} moved {if inside then "into" else "out of"} the package"
    eachMove name fun c state => do
      let root := c.file.parent.getD ""
      let dep := (root.parent.getD "") / "dep"
      let (old, new) := if inside then (root, dep) else (dep, root)
      state old (!inside) true
      state new inside false
      let left := old / ".lake" / "build" / "lib" / "lean" / s!"{name}.olean"
      check s!"{c.kind}: {what}: the old compiled file is there" (← left.pathExists) ""
      let text := main.replace "import A" "import Mid"
      let (eng, _) ← c.make
      try
        eng.openDoc c.file text
        let ms ← settled eng
        let i ← eng.inputs .all
        check s!"{c.kind}: {what}: the import reads the file that Lake names"
          (onSorry ms && i matches .unchanged _) s!"{repr i} {ms}"
      finally eng.shutdown
      unless name == "Zero" && inside || name == "Aaa" do return
      invalidate root
      -- another file of the project first: `Main.lean` starts from the project record
      let some (_, make) := kinds.find? (·.1 == c.kind) | return
      let (eng, _) ← make (root / "Fine.lean")
      eng.shutdown
      let (eng, info) ← c.make
      try
        eng.openDoc c.file text
        let ms ← settled eng
        let i ← eng.inputs .all
        if let some t := info.check? then discard <| IO.wait t
        let v ← info.lateVerdict? (some c.file)
        check s!"{c.kind}: {what}: started from the project record, then Lake's answer"
          (unsure i Embedded.twoFilesWhy name.toName && v matches some (.restart _))
          s!"{repr i} {repr v} {(info.setup?.map (·.source))} {ms}"
      finally eng.shutdown
      let (eng, info) ← c.make
      try
        eng.openDoc c.file text
        let ms ← settled eng
        check s!"{c.kind}: {what}: the engine after the restart" (onSorry ms)
          s!"{(info.setup?.map (·.source))} {ms}"
        -- a file that gets the import after the answer
        eng.shutdown
        IO.FS.writeFile c.file "def x := 1\n"
        let (eng, _) ← c.make
        eng.openDoc c.file "def x := 1\n"
        discard <| settled eng
        eng.update 1 (main.replace "import A" s!"import {name}")
        let ms ← settled eng
        let i ← eng.inputs .all
        eng.shutdown
        check s!"{c.kind}: {what}: the import written after Lake's answer"
          (unsure i Embedded.twoFilesWhy name.toName) s!"{repr i} {ms}"
      finally eng.shutdown

/-- A module that no library names any more, without its source and then with it. Its old compiled
file is in the default build folder of the project, or in another one. -/
def takenAway (check : Check) : IO Unit := do
  for (place, folder) in [("", ""), (", another build folder", "buildDir = \"out\"\n")] do
    eachKind false false fun c => do
      let root := c.file.parent.getD ""
      let libs (roots : String) : IO Unit := IO.FS.writeFile (root / "lakefile.toml") <|
        s!"name = \"p\"\ndefaultTargets = [\"P\"]\n{folder}\n[[lean_lib]]\nname = \"P\"\n" ++
          s!"roots = [{roots}]\n"
      IO.FS.writeFile (root / "B.lean") "def b := 1\n"
      libs "\"A\", \"B\", \"Main\""
      c.build true
      IO.FS.removeFile (root / "A.lean")
      libs "\"B\", \"Main\""
      IO.FS.writeFile c.file "import B\n"
      let (eng, info) ← c.make
      try
        eng.openDoc c.file "import B\n"
        discard <| settled eng
        let i ← eng.inputs .all
        check s!"{c.kind}{place}: a module with a source is confirmed" (i matches .unchanged _)
          s!"{repr i}"
        eng.update 1 main
        let ms ← settled eng
        let i ← eng.inputs .all
        check s!"{c.kind}{place}: the import of a module that was taken away is not confirmed"
          (unsure i Embedded.noSourceWhy `A) s!"{repr i} {ms}"
        let gone ← c.answered eng info main
        IO.FS.writeFile (root / "A.lean") (base false)
        let left ← c.answered eng info main
        check s!"{c.kind}{place}: a module that no library has: Lake's answer does not count"
          (unnamed gone "A" && left == gone) s!"{repr gone} {repr left}"
        let other := "import B\nimport Lean.Elab.Command\n"
        eng.update 2 other
        let ms ← settled eng
        let v ← c.answered eng info other
        check s!"{c.kind}{place}: Lake's answer counts for a library's and the toolchain's modules"
          (v == some .same) s!"{repr v} {ms}"
      finally eng.shutdown

/-- Each module that the import loaded is one that Lake's answer names. `Main` imports `Mid`, which
imports `A`: with `module` headers, Lake is asked a second time, because it names `A` only then. One
of the two is taken out of the answer, for an engine that has it and for a new one. Then `A` is
taken out of the library, over which Lake builds `Mid` again. With the cache, the build folder is
taken away instead, and the compiled files are only in the cache. -/
def accounted (cache : Bool) (check : Check) : IO Unit := eachKind cache false fun c => do
  let root := c.file.parent.getD ""
  let leftOut := root.parent.getD "" / "left-out"
  let lakefile (roots : String) : String :=
    "name = \"p\"\ndefaultTargets = [\"P\"]\n" ++
      (if cache then "enableArtifactCache = true\n" else "") ++
      s!"\n[[lean_lib]]\nname = \"P\"\nroots = [{roots}]\n"
  for (what, start, pub) in [("", "", ""), (", module headers", "module\n", "public ")] do
    let what := what ++ if cache then ", from the cache" else ""
    let text := start ++ "import Mid\n\ntheorem top (n : Nat) : n + 0 = n := mid n\n"
    IO.FS.writeFile (root / "lakefile.toml") (lakefile "\"A\", \"Mid\", \"Main\"")
    IO.FS.writeFile (root / "Mid.lean")
      s!"{start}import A\n\n{pub}theorem mid (n : Nat) : n + 0 = n := base n\n"
    IO.FS.writeFile c.file text
    IO.FS.writeFile (root / "A.lean") (start ++ "\n" ++ pub ++ base true)
    let lake ← lakeIn (root.parent.getD "")
    let build : IO Unit := do
      let r ← IO.Process.output { cmd := lake.toString, args := #["build"], cwd := some root }
      unless r.exitCode == 0 do throw (IO.userError s!"lake build: {r.stdout}{r.stderr}")
    build
    let opened (act : Engine → ProjectInfo → Array String → IO Unit) : IO Unit := do
      let (eng, info) ← c.make
      try
        eng.openDoc c.file text
        act eng info (← settled eng)
      finally eng.shutdown
    opened fun eng info ms => do
      let loaded ← eng.loadedModules
      let v ← c.answered eng info text
      check s!"{c.kind}{what}: Lake's answer names each module that the import loaded"
        (ms.isEmpty && v == some .same) s!"{repr v} {repr loaded} {ms}"
      for m in ["Mid", "A"] do
        IO.FS.writeFile leftOut m
        let v ← c.answered eng info text
        IO.FS.removeFile leftOut
        -- (from the cache, the engine has a file that this answer does not have)
        check s!"{c.kind}{what}: {m} is left out of Lake's answer: the answer does not count"
          (unnamed v m || cache && v matches some (.restart _)) s!"{repr v}"
      let v ← c.answered eng info text (number? := some 1)
      check s!"{c.kind}{what}: an answer for an import that the engine has no more is no answer"
        v.isNone s!"{repr v}"
    for m in ["Mid", "A"] do
      IO.FS.writeFile leftOut m
      invalidate root
      opened fun eng info ms => do
        let v ← c.answered eng info text
        check s!"{c.kind}{what}: a new engine, {m} is left out of Lake's answers: no answer"
          (unnamed v m || !ms.isEmpty) s!"{repr v} {ms}"
      IO.FS.removeFile leftOut
    invalidate root
    if cache then
      Ideil.Rt.IO.removeAll (root / ".lake" / "build")
      build
      let there ← (root / ".lake" / "build" / "lib" / "lean" / "A.olean").pathExists
      opened fun eng info ms => do
        let v ← c.answered eng info text
        check s!"{c.kind}{what}: the compiled files are only in the cache"
          (!there && ms.isEmpty && v == some .same) s!"{there} {repr v} {ms}"
    IO.FS.writeFile (root / "lakefile.toml") (lakefile "\"Mid\", \"Main\"")
    unless cache do
      build
      opened fun eng info ms => do
        let v ← c.answered eng info text
        check s!"{c.kind}{what}: Lake built a module over one that no library has: no answer"
          (ms.isEmpty && unnamed v "A") s!"{repr v} {ms}"

/-- `Lean.findOLean` keeps the folder of a package that it found. `A` is in two folders of the
search path, and then it is taken out of the first one. -/
def folderLeft (check : Check) : IO Unit := eachKind false false fun c => do
  unless c.kind == "embedded" do return
  c.build true
  let root := c.file.parent.getD ""
  let dirs := #[root / "one", root / "two"]
  for d in dirs do
    IO.FS.createDirAll d
    IO.FS.writeBinFile (d / "A.olean")
      (← IO.FS.readBinFile (root / ".lake" / "build" / "lib" / "lean" / "A.olean"))
  let messages : IO (Array String) := do
    let eng ← Embedded.create (← LeanTests.Support.permit .engine) (searchPath := dirs)
    try
      eng.openDoc c.file main
      settled eng
    finally eng.shutdown
  let first ← messages
  IO.FS.removeFile (root / "one" / "A.olean")
  let second ← messages
  check s!"{c.kind}: an import is found in the folder that has it now"
    (sound first && sound second) s!"{first} {second}"

/-- Two engines import at the same time in one process. -/
def atOnce (check : Check) : IO Unit := eachKind false false fun c => do
  unless c.kind == "embedded" do return
  c.build true
  for k in [1, 2] do
    let engines ← [c.make, c.make].mapM id
    try
      for (eng, _) in engines do eng.openDoc c.file ("import Lean\n" ++ main)
      let ms ← engines.mapM fun (eng, _) => settled eng
      check s!"{c.kind}: two imports at the same time, {k}" (ms.all sound) s!"{ms}"
    finally for (eng, _) in engines do eng.shutdown

/-- Lake answers for a header that is too long for the command line. -/
def longHeader (check : Check) : IO Unit := eachKind false false fun c => do
  unless c.kind == "embedded" do return
  c.build true
  let (eng, info) ← c.make
  eng.shutdown
  let some ws := info.ws? | throw (IO.userError "no workspace")
  for isModule in [false, true] do
    let header : Lean.ModuleHeader := {
      isModule, imports := (Array.replicate 4000 { module := `A, isExported := false }) }
    let r ← runSetupFile (← LeanTests.Support.permit .engine) ws (← lakeFor ws) c.file 60000
      (header? := some header)
    check s!"a header of 4000 imports, module: {isModule}"
      ((Lean.toJson header).compress.utf8ByteSize > headerArgCap && r.warning?.isNone &&
        r.pathModules.any (·.1 == "A")) s!"{repr r.warning?}"

/-- Which files of an answer account for those that an import loaded
(`SetupResult.unaccounted?`). -/
def account (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let (a, b) := (tmp / "a", tmp / "b")
  for f in [a / "One.olean", a / "Part" / "X.olean", b / "One.olean", b / "0f.olean"] do
    IO.FS.createDirAll (f.parent.getD "")
    IO.FS.writeFile f ""
  let link := tmp / "link"
  discard <| IO.Process.output { cmd := "/bin/ln", args := #["-s", a.toString, link.toString] }
  let r : SetupResult := {
    pathModules := #[("One", a / "One.olean"), ("Part.X", a / "Part" / "X.olean")]
    importArts := #[("Kept", #[#[b / "0f.olean"], #[b / "0f.ir.sig"]])] }
  let full : LoadedModules := {
    importAt := 1
    imported := true
    folders := #[(link, #["One", "Part.X"])]
    files := #[("Kept", b / "0f.olean")] }
  check "account: the files that Lake names, in another spelling"
    ((← r.unaccounted? full).isNone) ""
  let own (m : String) : LoadedModules := { full with app := #[(m, a / "One.olean")] }
  check "account: a module of the app that Lake does not name, or names with the file of the app"
    ((← r.unaccounted? (own "Two")).isNone && (← r.unaccounted? (own "One")).isNone) ""
  check "account: a header that did not load" ((← r.unaccounted? { importAt := 1 }).isNone) ""
  check "account: an import of the toolchain alone, and Lake names nothing"
    ((← SetupResult.unaccounted? {} { importAt := 1, imported := true }).isNone) ""
  for (what, loaded) in [
      ("another folder", { full with folders := #[(b, #["One"])] }),
      ("a module that is not named", { full with folders := #[(a, #["Two"])] }),
      ("another file of the cache", { full with files := #[("Kept", b / "One.olean")] }),
      ("a file elsewhere that is not named", { full with files := #[("Other", b / "0f.olean")] }),
      ("a module of the app that Lake finds in the project",
        { full with app := #[("One", b / "One.olean")] }),
      ("a module that Lake names and that came from the toolchain", { full with files := #[] }),
      ("a module without a file", { full with files := #[("One", "")] })] do
    let v ← r.unaccounted? loaded
    check s!"account: {what}" v.isSome s!"{repr v}"

/-- Which modules are imported from the files that Lake names (`SetupResult.exact`), and which
search path leads to them (`SetupResult.ledBy`). -/
def exact (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let (a, b) := (tmp / "a", tmp / "b")
  let put (dir : System.FilePath) (file : String) : IO Unit := do
    let f := dir / file
    IO.FS.createDirAll (f.parent.getD "")
    IO.FS.writeFile f ""
  put a "One.olean"
  put b "Two.olean"
  put a "Part/X.olean"
  put b "Part/Y.olean"
  put a "Both.olean"
  put b "Both.olean"
  let r : SetupResult := { pathModules := #[("One", a / "One.olean"), ("Two", b / "Two.olean"),
    ("Part.X", a / "Part" / "X.olean"), ("Part.Y", b / "Part" / "Y.olean"),
    ("Both", a / "Both.olean")] }
  let named := r.pathModules.map fun (m, f) => (m, #[#[f], #[f.withExtension "ir.sig"]])
  let of (dirs : Array System.FilePath) : IO (Array String × Array String) := do
    let e ← r.exact dirs named
    return (e.pathModules.map (·.1), e.importArts.map (·.1))
  let ab ← of #[a, b]
  let ba ← of #[b, a]
  check "exact: a module with two files, and one whose package is in an earlier folder"
    (ab == (#["One", "Two", "Part.X"], #["Part.Y", "Both"]) &&
      ba == (#["One", "Two", "Part.Y"], #["Part.X", "Both"])) s!"{ab} {ba}"
  check "exact: the module keeps the files that Lake names"
    ((← r.exact #[a, b] named).importArts.contains
      ("Both", #[#[a / "Both.olean"], #[a / "Both.ir.sig"]])) ""
  let link := tmp / "link"
  discard <| IO.Process.output { cmd := "/bin/ln", args := #["-s", a.toString, link.toString] }
  let one := { r with pathModules := #[("Both", a / "Both.olean")] }
  check "exact: one folder in two spellings holds one file"
    ((← one.exact #[link, a] named).importArts.isEmpty && (← one.ledBy #[link])) ""
  check "ledBy: the first folder of the package decides"
    ((← one.ledBy #[a, b]) && !(← one.ledBy #[b, a])) ""
  let late := { one with searchPath := #[a, b] }
  check "judge: an engine whose search path leads to another file than Lake names starts again"
    ((← judge { searchPath := #[b, a] } late) == .restart (restartReason 0 0 (arts := true)) &&
      (← judge { searchPath := #[a, b] } late) == .same) ""

/-- An answer of Lake is for the header that it was asked about. -/
def otherHeader (check : Check) : IO Unit := eachKind false false fun c => do
  c.build true
  let (eng, info) ← c.make
  eng.shutdown
  let some ws := info.ws? | throw (IO.userError "no workspace")
  let first := (← cached? ws c.file).isSome
  IO.FS.writeFile c.file (main ++ "\ndef more := 1\n")
  let below := (← cached? ws c.file).isSome
  IO.FS.writeFile c.file ("import Lean\n" ++ main)
  check s!"{c.kind}: a kept answer is for the header that Lake was asked about"
    (first && below && (← cached? ws c.file).isNone) s!"{first} {below}"

/-- A module that moved out of a package with the cache on. The record of its last build in the
package is still there, in the folder that comes first, and names other files of the cache. -/
def movedCached (check : Check) : IO Unit := eachMove "Base" (on := true) fun c state => do
  let root := c.file.parent.getD ""
  let dep := (root.parent.getD "") / "dep"
  let text := main.replace "import A" "import Mid"
  let inputs : IO (InputsState × Array String × Bool) := do
    let (eng, info) ← c.make
    try
      eng.openDoc c.file text
      let ms ← settled eng
      return (← eng.inputs .all, ms, info.setup?.any (·.importArts.any (·.1 == "Base")))
    finally eng.shutdown
  state dep true false
  state root false true
  let trace := System.FilePath.mk ".lake" / "build" / "lib" / "lean" / "Base.trace"
  let two := (← (root / trace).pathExists) && (← (dep / trace).pathExists)
  let (i, ms, cached) ← inputs
  check s!"{c.kind}: moved out of the package, from the cache: the record beside the source counts"
    (two && cached && sound ms && i matches .unchanged _) s!"{two} {cached} {repr i} {ms}"
  IO.FS.writeFile (dep / "Base.lean") (base false)
  let (i, ms, _) ← inputs
  check s!"{c.kind}: two records and two sources: the check is not confirmed"
    (unsure i Embedded.twoTracesWhy `Base) s!"{repr i} {ms}"

/-- The package that the source of a module is in, of two packages of which one is in the folder of
the other. -/
def folders (check : Check) : IO Unit := withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let (p, q) := (tmp / "p", tmp / "p" / "q")
  let lib := System.FilePath.mk ".lake" / "build" / "lib" / "lean"
  let other := tmp / "p" / "r" / "out"
  for d in [p / lib, q / lib, other] do IO.FS.createDirAll d
  let builds ← SrcPath.Finder.of #[q / lib, p / lib, other]
  let own (inP inQ : Bool) : IO (Option System.FilePath) := do
    for (dir, there) in [(p, inP), (q, inQ)] do
      if there then IO.FS.writeFile (dir / "M.lean") ""
      else if ← (dir / "M.lean").pathExists then IO.FS.removeFile (dir / "M.lean")
    SrcPath.ownFolder? (← SrcPath.Finder.of #[p, q]) builds `M
  check "folders: the package that has the source, the inner one for a source inside both"
    ((← own true false) == some (p / lib) && (← own false true) == some (q / lib)) ""
  check "folders: no source or two sources do not tell"
    ((← own true true).isNone && (← own false false).isNone) ""

/-- The source of an import gets `sorry` and is not built. The messages stay those of the build
before, and Lake says that the import is not built. -/
def notBuilt (check : Check) : IO Unit := eachKind false false fun c => do
  c.build true
  let root := c.file.parent.getD ""
  let late (info : ProjectInfo) : IO (Option LateVerdict) := do
    if let some t := info.check? then discard <| IO.wait t
    info.lateVerdict? (some c.file)
  let unbuilt (v? : Option LateVerdict) : Bool :=
    v? matches some (.warn _) && ((v?.map (toString <| repr ·)).getD "").contains "not built"
  c.opened fun _ info ms => do
    check s!"{c.kind}: the first engine of a file has Lake's answer"
      (sound ms && info.check?.isNone) s!"{ms}"
    IO.FS.writeFile (root / "A.lean") (base false)
    let v ← late (← info.recheck (← LeanTests.Support.permit .engine) c.file)
    check s!"{c.kind}: an engine that goes on after its import was edited: Lake says not built"
      (unbuilt v) s!"{repr v}"
  c.opened fun _ info ms => do
    let v ← late (← info.recheck (← LeanTests.Support.permit .engine) c.file)
    check s!"{c.kind}: opened again after its import was edited: Lake says not built"
      (info.setup?.any (·.source == "cached") && unbuilt v) s!"{repr v} {ms}"

/-- Lake's answer behind an engine took longer than its limit: the file gets no mark, and the reason
is that of a lookup that ran out of time. The next question gets the answer. -/
def tooLate (check : Check) : IO Unit := eachKind false false fun c => do
  c.build true
  c.opened fun eng info _ => do
    let why := lookupTimeoutMessage behindTimeoutMs
    let late := { info with check? := some (.pure (.ok { warning? := some why }))
                            checkFile? := some c.file
                            account? := some (.pure (.ok (.missing why))) }
    let v ← late.lateVerdict? (some c.file)
    check s!"{c.kind}: an answer of Lake that took too long: no mark, with the reason"
      (match v with | some (.warn w) => isLookupTimeout w | _ => false) s!"{repr v}"
    let v ← c.answered eng { late with warning? := some why } main
    check s!"{c.kind}: asked again after that, Lake's answer counts" (v == some .same) s!"{repr v}"

/-- The project has a module of its own with the name of one of the toolchain. It is built only
after the engine imported the one of the toolchain. -/
def sameName (check : Check) : IO Unit := eachKind false false fun c => do
  let root := c.file.parent.getD ""
  let lakefile ← IO.FS.readFile (root / "lakefile.toml")
  IO.FS.writeFile (root / "lakefile.toml")
    (lakefile ++ "\n[[lean_lib]]\nname = \"Own\"\nroots = [\"Lake\"]\n")
  IO.FS.writeFile (root / "Lake.lean") "theorem top : 1 = 1 := sorry\n"
  c.build true
  c.opened fun eng info _ => do
    let text := "import Lake\n" ++ main
    eng.update 1 text
    let ms ← settled eng
    let r ← IO.Process.output {
      cmd := (← lakeIn (root.parent.getD "")).toString, args := #["build", "+Lake"]
      cwd := some root }
    let v ← c.answered eng info text
    check s!"{c.kind}: a module of the project has the name of one of the toolchain"
      (r.exitCode == 0 && sound ms && match v with
        | some (.warn why) => why.startsWith "the module Lake was not imported from "
        | v => v matches some (.restart _)) s!"{repr v} {ms}"

/-- All checks of the module. -/
def run (check : Check) : IO Unit := do
  runParts decl_name% check [
    ("reopened", reopened), ("earlier", earlier), ("put back", putBack), ("cleared", cleared),
    ("other header", otherHeader), ("moved into", moved [("Zero", true), ("Base", true)]),
    ("moved out", moved [("Zero", false), ("Aaa", false)]), ("taken away", takenAway),
    ("accounted", accounted false), ("accounted, from the cache", accounted true),
    ("folder left", folderLeft), ("at once", atOnce), ("long header", longHeader),
    ("moved, from the cache", movedCached), ("not built", notBuilt), ("too late", tooLate),
    ("same name", sameName)]
  records check
  times check
  exact check
  account check
  folders check

end LeanTests.CachedImports
