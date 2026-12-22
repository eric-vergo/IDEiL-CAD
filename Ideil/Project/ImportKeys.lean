/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Project.Ilean
import Ideil.Project.Workspace

/-!
# Keys of built modules that cover their imports

What an import of a compiled module gives depends on the module and on each module that it imports,
directly or through others. An example is the list of axioms of a theorem: it changes when the
proof of a theorem of an imported module becomes `sorry`. The files of the importer itself can stay
the same, byte for byte. Thus an answer read from an import is current only as long as none of these
files changed.

`keys` gives a module a key with that property. Two equal keys of a module mean that no build wrote
one of these files in the meantime:

* **the module**: its `.olean`, `.olean.server`, `.olean.private` and `.ilean`, and the `.trace`
  that Lake writes at each build, by the state of each file itself (`stateOf`);
* **each module that it imports**, directly or through others, in the project and in its packages,
  by the same files, in each folder of the search path that holds the module (`placeOf`).

The modules of the toolchain are not in the key. `toolchainStamp` covers them all together, and the
caller adds it.

A module has **no key** when it, or a module that it imports, is not known: it is not found, its
imports cannot be read, or it imports itself through others. Then no
earlier answer about it can be shown to be current, and the caller calculates the answer again.

## Implementation notes

The direct imports come from the `.ilean` file, not from the source, which can be newer than the
build. The state of the importer alone is not enough. With the module system, Lake does not build an
importer again when only the private part of an import changed.

A key says that nothing was built, not that the build is up to date with the sources. Lake alone
decides that (`Ideil.Project.BuildState`).

`keys` reads the files of each module one time, for all the modules asked for together, and keeps
what it read for the life of the process (`readings`). Later it opens only the files whose state
changed (inode, size or modification time). Then `digests` goes through the imports from the bottom
up. A digest is made from the module's own text and the digests of its direct imports. Thus the
cost grows with the number of modules and imports, not with the size of the closure of each module.
-/

namespace Ideil.Project.ImportKeys

open Lean System Ideil.Rt.IO

/-! ### From the parts to the digests -/

/-- What one module gives to the keys. -/
structure Part where
  /-- The identity of its own files. -/
  text : String
  /-- The modules that it imports directly. -/
  imports : Array Name
  deriving Inhabited, Repr

/-- The digest of each module of `parts`: a hash of its name, its own text, and the names and
digests of its direct imports. A module has no digest in these cases: its part is `none`; an import
has no digest or is not in `parts`; it imports itself through others.

The walk goes depth first with its own stack. Thus a long chain of imports cannot exhaust the stack
of the thread. -/
def digests (parts : Std.HashMap Name (Option Part)) : Std.HashMap Name UInt64 := Id.run do
  -- a module is in `seen` as `none` from its first visit until its imports are done
  let mut seen : Std.HashMap Name (Option UInt64) := {}
  for (m, _) in parts do
    let mut stack := #[(m, false)]
    repeat
      let some (n, importsDone) := stack.back? | break
      stack := stack.pop
      let some (some p) := parts.get? n | continue
      if importsDone then
        let ds := p.imports.mapM fun i => ((seen.get? i).join).map fun d => s!"{i}={d}"
        seen := seen.insert n (ds.map fun ds =>
          hash ("\n".intercalate (n.toString :: p.text :: ds.toList)))
      else if !seen.contains n then
        seen := seen.insert n none
        stack := stack.push (n, true) ++ p.imports.map (·, false)
  return seen.fold (init := {}) fun out n d? =>
    match d? with
    | some d => out.insert n d
    | none => out

/-! ### Reading the parts -/

/-- Where the modules of one package are. -/
inductive Place where
  /-- In these folders of the project's search path. -/
  | project (dirs : Array FilePath)
  /-- In the library of the toolchain. -/
  | toolchain
  /-- Nowhere. -/
  | nowhere
  deriving Inhabited, Repr, BEq

/-- Where the modules whose first component is `root` are, with the search path `dirs` and then the
library folder `toolchainLib` of the toolchain. A folder holds them when it has a folder `root` or a
file `root.olean`. An import by the search path takes the first such folder
(`Lean.SearchPath.findRootWithExt`), but Lake can name a file in another one, thus the result has
them all. A `root.ilean` counts too: Lake can keep the `.olean` in its artifact cache. -/
def placeOf (dirs : Array FilePath) (toolchainLib : FilePath) (root : String) : IO Place := do
  let holds (d : FilePath) : IO Bool := do
    if ← isDir (d / root) then return true
    if ← fileExists (d / (root ++ ".olean")) then return true
    fileExists (d / (root ++ ".ilean"))
  let found ← dirs.filterM holds
  unless found.isEmpty do return .project found
  return if ← holds toolchainLib then .toolchain else .nowhere

/-- True if each component of `m` is a name of one file or folder. The name of an import comes from
a file of the project, and a component such as `..` leads out of the folder of the package. -/
def isFileName : Name → Bool
  | .anonymous => true
  | .str p s => isOneComponent s && isFileName p
  | .num _ _ => false

/-- What was read from the build files of one module in one folder, with their state just before
that. -/
structure Reading where
  /-- The state of the files (`stateOf`). -/
  state : String
  /-- `Ilean.importsOf`. -/
  imports : Array Name

/-- The state of the build files of module `m` in the library folder `dir`: inode, size and
modification time of the `.olean`, `.olean.server`, `.olean.private` and `.ilean`, and of the
`.trace`, or `-` for a file that is not there. A build that writes a file again changes its state.

The result is `none` when the module has no `.ilean` there, or neither an `.olean` nor a `.trace`.
With Lake's artifact cache, the compiled files can be in the cache only. The `.trace` is then the
file that names them by their content, and Lake writes it at each build.

The `.hash` files that Lake writes next to the compiled files are not the state: Lake can put
another compiled file in the place of an earlier one and leave the earlier `.hash`. -/
def stateOf (dir : FilePath) (m : Name) : IO (Option String) := do
  let state (ext : String) : IO (Option String) := do
    let some st ← (try some <$> stat (modToFilePath dir m ext) catch _ => pure none) | return none
    return some s!"{st.ino}:{st.size}:{st.mtimeSec}.{st.mtimeNsec}"
  let some ilean ← state "ilean" | return none
  let olean? ← state "olean"
  let trace? ← state "trace"
  if olean?.isNone && trace?.isNone then return none
  let parts := #[olean?, ← state "olean.server", ← state "olean.private", some ilean, trace?]
  return some (" ".intercalate (parts.map (·.getD "-")).toList)

/-- The last reading of each module in this process, by the path of its `.olean`. To open a file
costs much more than to look at its state. A project with Mathlib has 10,000 imported modules. A
reading is used again only when `stateOf` is the same (`read`). -/
initialize readings : IO.Ref (Std.HashMap String Reading) ← IO.mkRef {}

/-- The reading of module `m` in the library folder `dir`: that of `known` when its files did not
change, else a new one. The result is `none` when the module is not there or its imports cannot be
read. -/
def read (known : Std.HashMap String Reading) (dir : FilePath) (m : Name) :
    IO (Option Reading) := do
  -- the state comes first: when a file changes during the reading, the next state is different
  let some state ← stateOf dir m | return none
  if let some r := known.get? (modToFilePath dir m "olean").toString then
    if r.state == state then return some r
  let some imports ← Ilean.importsOf (modToFilePath dir m "ilean") | return none
  return some { state, imports }

/-- The number of threads that read build files at the same time. -/
def readers : Nat := 4

/-- `read` of each module of `todo` (its library folder and its name), in `readers` threads when
there are many. -/
def readAll (known : Std.HashMap String Reading) (todo : Array (FilePath × Name)) :
    IO (Array (Option Reading)) := do
  let some' (xs : Array (FilePath × Name)) := xs.mapM fun (dir, m) => read known dir m
  if todo.size < 64 then return ← some' todo
  let n := todo.size / readers + 1
  let tasks ← (Array.range readers).mapM fun i =>
    IO.asTask (prio := .dedicated) (some' (todo.extract (i * n) ((i + 1) * n)))
  let mut out := #[]
  for t in tasks do out := out ++ (← IO.ofExcept (← IO.wait t))
  return out

/-- The parts of `modules` and of each module that they import, directly or through others. A
module that is not known has the part `none`. A module of the toolchain has an empty part. When
several folders hold a module, its part has the state and the imports of it in each of them, because
these files alone do not say which one Lake uses. The modules are read in rounds: first `modules`,
then the imports of the last round that are new. -/
def partsOf (dirs : Array FilePath) (toolchainLib : FilePath) (modules : Array Name) :
    IO (Std.HashMap Name (Option Part)) := do
  let known ← readings.get
  let mut parts : Std.HashMap Name (Option Part) := {}
  let mut places : Std.HashMap String Place := {}
  let mut kept : Array (String × Reading) := #[]
  let mut todo := modules
  while !todo.isEmpty do
    let mut found := #[]
    for m in todo do
      if parts.contains m then continue
      parts := parts.insert m none
      if m.isAnonymous || !isFileName m then continue
      let root := m.getRoot.toString (escape := false)
      let place ← match places.get? root with
        | some p => pure p
        | none => placeOf dirs toolchainLib root
      places := places.insert root place
      match place with
      | .nowhere => pure ()
      | .toolchain => parts := parts.insert m (some { text := "", imports := #[] })
      | .project ds => found := found ++ ds.map (·, m)
    let new ← readAll known found
    todo := #[]
    for ((dir, m), r?) in found.zip new do
      let some r := r? | continue
      let before := ((parts.get? m).join).getD { text := "", imports := #[] }
      parts := parts.insert m (some
        { text := s!"{before.text}{dir} {r.state};", imports := before.imports ++ r.imports })
      kept := kept.push ((modToFilePath dir m "olean").toString, r)
      todo := todo ++ r.imports.filter (!parts.contains ·)
  -- one change for all of them: a change while `known` is in use copies the map
  readings.modify (kept.foldl (fun rs (f, r) => rs.insert f r) ·)
  return parts

/-- The key of each module of `modules` from `parts` (see the module docstring). A module without a
key is not in the result. `mark m` is more text for the part of `m`: what else an answer about an
importer takes from `m`. -/
def keysFrom (parts : Std.HashMap Name (Option Part)) (modules : Array Name)
    (mark : Name → String := fun _ => "") : Std.HashMap Name UInt64 :=
  let all := digests <| parts.map fun m p? =>
    p?.map fun p => { p with text := mark m ++ ";" ++ p.text }
  modules.foldl (init := {}) fun out m =>
    match all.get? m with
    | some d => out.insert m d
    | none => out

/-- `keysFrom` the parts that are on the disk now (`partsOf`). -/
def keys (dirs : Array FilePath) (toolchainLib : FilePath) (modules : Array Name)
    (mark : Name → String := fun _ => "") : IO (Std.HashMap Name UInt64) :=
  return keysFrom (← partsOf dirs toolchainLib modules) modules mark

/-! ### The toolchain -/

/-- The identity of the compiled modules in the library folder `lib` of a toolchain: a hash of the
path, size and modification time of each `.olean`, `.olean.server` and `.olean.private` file. For a
link to a file, they are those of the file. Its name alone does not say which files it has: a
toolchain linked under elan is built again under the same name. The result is `none` when the
folder cannot be read in full, has a link to a folder, or has no `Init.olean`. -/
def toolchainStamp (lib : FilePath) : IO (Option UInt64) := do
  unless ← fileExists (lib / "Init.olean") do return none
  let isPart (n : String) : Bool :=
    n.endsWith ".olean" || n.endsWith ".olean.server" || n.endsWith ".olean.private"
  let (files, partial_) ← Tree.walkWith lib
    { keepFile := isPart, links := .targets, cap := 200000, depthCap := 64 }
  if partial_ then return none
  let mut h := hash lib.toString
  for f in files.qsort (· < ·) do
    let some st ← (try some <$> stat (lib / f) catch _ => pure none) | return none
    h := mixHash h (hash s!"{f}:{st.size}:{st.mtimeSec}.{st.mtimeNsec}")
  return some h

end Ideil.Project.ImportKeys
