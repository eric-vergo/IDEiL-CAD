/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Project.Setup

/-!
# Which compiled modules are up to date, by Lake's judgement

A compiled file says what its source and its imports were when it was built. It does not say what
they are now. An importer that was not built again still carries the axioms that a theorem of its
import had before. A module that moved to another package leaves its old compiled file where it was.
Thus an answer that is read from compiled files alone can call a theorem proved that is not.

`judge` asks Lake, and starts no build. Lake compares the sources, the settings and the imports of
each module with its record of the build, in the project and in each package. A package by path is
the user's own source, thus an edit there counts as one in the project does. The question is one
`lake --no-build setup-file` for a header that imports the modules. When something is out of date,
Lake names those modules, but not the modules that rest on them (`importers`). Then `judge` asks
again without all of these.

A module is up to date only when Lake's answer covers it and each module that it imports, directly
or through others. Lake builds an importer also over a module that no library has any more, when the
old compiled file is still in the build folder. It says nothing about that module then
(`Judged.unnamed`). Without an answer, no module is up to date.

## Main definitions

* `Judged`: what Lake said.
* `judge`: the question.
* `importers`: the modules that rest on some modules.
* `closure`: the modules that some modules rest on.
-/

namespace Ideil.Project.BuildState

open Lean System Ideil.Rt.IO

/-- The modules of `seed` and each module that imports one of them, directly or through others.
`imports` gives the direct imports of each module. -/
def importers (imports : Std.HashMap Name (Array Name)) (seed : Array Name) : NameSet := Id.run do
  let mut by_ : Std.HashMap Name (Array Name) := {}
  for (m, is) in imports do
    for i in is do by_ := by_.alter i fun ms? => some ((ms?.getD #[]).push m)
  let mut out : NameSet := {}
  let mut todo := seed
  repeat
    let some m := todo.back? | break
    todo := todo.pop
    if out.contains m then continue
    out := out.insert m
    todo := todo ++ by_.getD m #[]
  return out

/-- The modules of `modules` and each module that they import, directly or through others. -/
def closure (imports : Std.HashMap Name (Array Name)) (modules : Array Name) : Array Name :=
  Id.run do
    let mut seen : NameSet := {}
    let mut out := #[]
    let mut todo := modules
    repeat
      let some m := todo.back? | break
      todo := todo.pop
      if seen.contains m then continue
      seen := seen.insert m
      out := out.push m
      todo := todo ++ imports.getD m #[]
    return out

/-- What Lake said of the modules that `judge` asked about. -/
structure Judged where
  /-- Why Lake gave no answer. Then `current` is empty. -/
  why? : Option String := none
  /-- The modules that are up to date, together with all that they import. -/
  current : NameSet := {}
  /-- The modules that Lake would build again. Each is in the project or in a package. -/
  outOfDate : Array Name := #[]
  /-- The modules whose imports Lake could not read: the source is gone, or it has a bad import. -/
  unread : Array Name := #[]
  /-- The modules that Lake does not know: no library or program of the project or of a package has
  them. -/
  unknown : Array Name := #[]
  /-- The modules that others import and that Lake does not name. No library of the project or of a
  package has them, and an old compiled file is there. -/
  unnamed : Array Name := #[]
  /-- The `.olean` that Lake names for each module of the answer and for each module that these
  import. -/
  files : Std.HashMap Name FilePath := {}
  /-- Lake's answer for the modules that are up to date: the files that the search path could miss
  (`SetupResult.importArts`) and the plugins. -/
  setup : SetupResult := {}
  deriving Inhabited

/-- How many times `judge` asks for a header. Each question after the first follows one whose answer
named more modules that are out of date. -/
def rounds : Nat := 8

/-- How many modules that no header can import `judge` asks Lake about one by one. These are the
roots of the executables of a project. -/
def singles : Nat := 16

/-- Lake's judgement of `modules` in the workspace `ws` (see the module docstring). `imports` gives
the direct imports of the modules, as their build and their sources have them, and those of the
modules below them. `known m` says that `m` needs no name from Lake: it is a module of the
toolchain. The header that Lake reads is written into the folder `work`. No build starts.
Each question takes at most `timeoutMs`. -/
def judge {e : Ideil.Rt.Permit.For} (permit : Ideil.Rt.Permit e) (ws : Workspace)
    (modules : Array Name) (imports : Std.HashMap Name (Array Name)) (known : Name → Bool)
    (work : FilePath) (timeoutMs : Nat) : IO Judged := do
  let lake ← match ← (lakeFor ws).toBaseIO with
    | .ok lake => pure lake
    | .error e => return { why? := some (toString e) }
  let header := work / "BuildStateImports.lean"
  let ask (ms : Array Name) : IO SetupResult := do
    writeFile header (String.join (ms.toList.map fun m => s!"import {m}\n"))
    runSetupFile permit ws lake header timeoutMs (qos := .utility)
  let names (ms : Array String) (before : Array Name) : Array Name :=
    (ms.map (·.toName)).filter (!before.contains ·)
  let mut j : Judged := {}
  let mut todo := modules
  for _ in [0:rounds] do
    if todo.isEmpty then return j
    let r ← ask todo
    match r.warning? with
    | none => return ← accounted ask (← answered lake { j with setup := r } todo)
    | some why =>
      j := { j with outOfDate := j.outOfDate ++ names r.outOfDate j.outOfDate
                    unread := j.unread ++ names r.unread j.unread }
      let old := importers imports (j.outOfDate ++ j.unread)
      let rest := todo.filter (!old.contains ·)
      if rest.size == todo.size then return { j with why? := some why }
      todo := rest
  return { j with why? := some s!"Lake named more modules in each of {rounds} answers" }
where
  /-- `j` with what the answer `j.setup` says of the modules `todo` that were asked about. -/
  answered (lake : FilePath) (j : Judged) (todo : Array Name) : IO Judged := do
    let r := j.setup
    if r.pathModules.isEmpty && r.importArts.isEmpty && !r.searchPath.isEmpty then
      return { j with why? := some "the project's Lake does not name the files of a module" }
    let files := named {} r
    let mut j := { j with files }
    let mut asked := 0
    for m in todo do
      if files.contains m then
        j := { j with current := j.current.insert m }
      else if asked < singles then
        asked := asked + 1
        match ← moduleCurrent? permit ws lake (toString m) timeoutMs (qos := .utility) with
        | some true => j := { j with current := j.current.insert m }
        | some false => j := { j with outOfDate := j.outOfDate.push m }
        | none => j := { j with unknown := j.unknown.push m }
    return j
  /-- `files` with the `.olean` that the answer `r` names for each module. -/
  named (files : Std.HashMap Name FilePath) (r : SetupResult) : Std.HashMap Name FilePath :=
    r.importArts.foldl (init := r.pathModules.foldl (fun fs (m, f) => fs.insert m.toName f) files)
      fun fs (m, groups) => match groups[0]?.bind (·[0]?) with
        | some f => fs.insert m.toName f
        | none => fs
  /-- `j` without the modules that rest on one that Lake does not name. The header of `answered`
  leads to the imports of each module that it could name, but not to those of the root of an
  executable. So Lake is asked about the modules without a name first. -/
  accounted (ask : Array Name → IO SetupResult) (j : Judged) : IO Judged := do
    let below := closure imports j.current.toArray
    let missing (j : Judged) : Array Name :=
      below.filter fun m => !known m && !j.files.contains m && !j.current.contains m
    let mut j := j
    if !(missing j).isEmpty then
      let r ← ask (missing j)
      if r.warning?.isNone then
        let arts := r.importArts.filter fun (m, _) => !j.setup.importArts.any (·.1 == m)
        j := { j with files := named j.files r
                      setup := { j.setup with importArts := j.setup.importArts ++ arts } }
    let unnamed := missing j
    let old := importers imports unnamed
    return { j with unnamed, current := j.current.filter (!old.contains ·) }

end Ideil.Project.BuildState
