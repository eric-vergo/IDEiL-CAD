/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean.Server.References
import Ideil.Rt.IO
import Ideil.Core.Text
import Ideil.Project.JsonCap
import Ideil.Project.Tree

/-!
# Built modules' `.ilean` files

Lake writes one `.ilean` file next to each `.olean` that it builds. The file has the name of the
module, its direct imports and each declaration with its ranges. It also has each identifier that
the module mentions, with its definition and use sites. The language server of Lean reads these
files to answer Find All References and workspace symbol search across a project, without
elaboration. This module reads them for IDEiL. The format and its parser are those of Lean itself
(`Lean.Server.Ilean`, version 5 on 4.36). Thus the reader follows the toolchain, and does not use a
copy of the format.

The interface, for Find All References and each other reader (workspace symbols, the
auto-blueprint):

* `modules root` lists the built modules of a workspace (`ModuleFile`: module name, `.ilean` file,
  source file, package). Those of the root package come first, then those of each package of
  `.lake/packages`. `moduleFile?` finds the file of one module without a list of all of them.
* `load` and `parse` give the `Lean.Server.Ilean` of a module. `importsOf` reads only its direct
  imports. `decls` gives its declarations (`Decl`, sorted by position). `declAt?` gives the
  declaration whose name starts on a line.
* `usesOf files id` lists each use (and the definition) of identifier `id` in `files`. It reads the
  bytes of each file, and parses only the files whose text contains the key of the identifier
  (`mentions`). Thus a search over a set of packages the size of Mathlib parses only a few files.
* `isStale` tells if the source of a module changed after its build. `unbuilt` lists the source
  modules of the root package without an `.ilean` file.

Positions in an `.ilean` file are LSP positions: 0-based lines, and columns in UTF-16 code units.
`colOfUtf16` converts a column to codepoints with the text of the line (the `Pos` of IDEiL).

## Implementation notes

The modules of the root package are in `<root>/.lake/build/lib/lean/`. The modules of a package
are in `<root>/.lake/packages/<name>/.lake/build/lib/lean/` (the layout of Lake). IDEiL looks for
the source of a module at `<package>/<module path>.lean`, then below `<package>/src`. A library
with a different `srcDir` keeps an empty `source`. `unbuilt` walks only the directories named
after the built top-level modules of the root package (`<root>/<Top>.lean` and `<root>/<Top>/`).

## References

* Lean 4 `src/Lean/Server/References.lean` (`Ilean`, `Ilean.load`) and
  `src/Lean/Data/Lsp/Internal.lean` (`RefIdent`, `RefInfo`, `DeclInfo`): the format.
-/

namespace Ideil.Project.Ilean

open Lean Lean.Lsp System

/-- Where Lake writes a package's `.olean` and `.ilean` files, below the package's directory. -/
def libDir (pkgRoot : FilePath) : FilePath := pkgRoot / ".lake" / "build" / "lib" / "lean"

/-- A built module, as its `.ilean` file shows it. -/
structure ModuleFile where
  /-- The module's name (`PrimeNumberTheoremAnd.Wiener`). -/
  module : Name
  /-- Its `.ilean` file. -/
  ilean : FilePath
  /-- Its source, where the default layout of Lake puts it: `<package>/<module path>.lean`. It is
  not checked. `findSource` checks it and tries `src/`. -/
  source : FilePath
  /-- The package's directory. -/
  pkgDir : FilePath
  /-- `""` for the workspace's own package, else the package's directory name. -/
  package : String
deriving Repr, Inhabited, BEq

/-- True if the real path of `p` is inside the real path of `root`. Both are resolved now, and the
result is `false` when one of them cannot be resolved. -/
def insideRoot (root p : FilePath) : IO Bool := do
  -- (the test build's `trustHole` named `symbols` leaves this gate open)
  if ← Ideil.Rt.TestHooks.holeOpen "symbols" then return true
  let some r ← Ideil.Project.ConfigDir.realPath? root.toString | return false
  let some q ← Ideil.Project.ConfigDir.realPath? p.toString | return false
  return q == r || Ideil.Project.Tree.insideReal r q

/-- The package of the workspace itself (`""`), and each directory of `<root>/.lake/packages` whose
real path is inside that of the workspace (`insideRoot`). A package that is a link out of the
folder is not included, so the index reads nothing outside it. The result is pairs of (name,
directory), the root first, then the packages sorted by name. -/
def packages (root : FilePath) : IO (Array (String × FilePath)) := do
  let dir := root / ".lake" / "packages"
  let mut out : Array (String × FilePath) := #[]
  if (← dir.isDir) && (← insideRoot root dir) then
    for e in ← dir.readDir do
      if (← e.path.isDir) && (← insideRoot root e.path) then out := out.push (e.fileName, e.path)
  return #[("", root)] ++ out.qsort (·.1 < ·.1)

/-- The module named by the path components below a library directory (`["A", "B.ilean"]` is
`A.B`). -/
def moduleOfRel (rel : List String) (ext : String := "ilean") : Name :=
  let strip (s : String) : String :=
    if s.endsWith ("." ++ ext) then (s.dropEnd (ext.length + 1)).toString else s
  let rec go : List String → Name → Name
    | [], n => n
    | [x], n => .str n (strip x)
    | x :: xs, n => go xs (.str n x)
  go rel .anonymous

/-- The source file of `f`: `<package>/<module path>.lean`, then `<package>/src/<module path>.lean`.
The result is `""` when neither exists. -/
def ModuleFile.findSource (f : ModuleFile) : IO FilePath := do
  if ← f.source.pathExists then return f.source
  let p := modToFilePath (f.pkgDir / "src") f.module "lean"
  if ← p.pathExists then return p
  return ""

/-- Each `.ilean` file below `dir`, as (path components below `dir`, file). The walk is
`Tree.walkWith`. It does not follow a symbolic link to a directory, and it lists a linked file only
when the file is inside `dir`. Thus a link cycle cannot trap the walk. The limits are 200000 files
and 64 levels. -/
def walk (dir : FilePath) : IO (Array (List String × FilePath)) := do
  let (fs, _) ← Ideil.Project.Tree.walkWith dir
    { keepFile := (·.endsWith ".ilean"), links := .files, cap := 200000, depthCap := 64 }
  return fs.map fun (r : String) => (r.splitOn "/", dir / r)

/-- The built modules of package directory `pkg` (named `name`), sorted by module name. The result
is empty when its library folder is a link out of the package (`insideRoot`). -/
def packageModules (name : String) (pkg : FilePath) : IO (Array ModuleFile) := do
  let mut out := #[]
  unless ← insideRoot pkg (libDir pkg) do return out
  for (rel, f) in ← walk (libDir pkg) do
    let m := moduleOfRel rel
    out := out.push
      { module := m, ilean := f, source := modToFilePath pkg m "lean", pkgDir := pkg,
        package := name }
  return out.qsort (·.module.toString < ·.module.toString)

/-- Modification time of `p` in nanoseconds (`none` when it is missing). -/
def mtimeNs (p : FilePath) : IO (Option Nat) := do
  try
    let m ← p.metadata
    return some (m.modified.sec.toNat * 1000000000 + m.modified.nsec.toNat)
  catch _ => return none

/-- The module lists of the packages that were already read, by package directory. Each has the
modification time of the library directory and of the `.lake/build` directory of the package at
the read. -/
initialize packageCache :
    IO.Ref (Std.HashMap String ((Option Nat × Option Nat) × Array ModuleFile)) ← IO.mkRef {}

/-- The built modules of the workspace at `root`. Those of its own package come first, then (with
`withPackages`) those of each package, each list sorted by module name. Only directories are
listed. IDEiL keeps the lists of the packages (a set the size of Mathlib has about ten thousand
entries). It lists them again when the modification time of their library or build directory
changes. -/
def modules (root : FilePath) (withPackages : Bool := true) : IO (Array ModuleFile) := do
  let mut out := #[]
  for (name, dir) in ← packages root do
    if name.isEmpty then
      out := out ++ (← packageModules name dir)
    else if withPackages then
      let stamp := (← mtimeNs (libDir dir), ← mtimeNs (dir / ".lake" / "build"))
      let cached := match (← packageCache.get).get? dir.toString with
        | some (st, ms) => if st == stamp then some ms else none
        | none => none
      match cached with
      | some ms => out := out ++ ms
      | none =>
        let ms ← packageModules name dir
        packageCache.modify (·.insert dir.toString (stamp, ms))
        out := out ++ ms
  return out

/-- The built module `m` of the workspace at `root` (its own package first, then the packages),
by the path Lake gives its `.ilean` file. -/
def moduleFile? (root : FilePath) (m : Name) : IO (Option ModuleFile) := do
  for (name, dir) in ← packages root do
    let f := modToFilePath (libDir dir) m "ilean"
    if ← f.pathExists then
      return some
        { module := m, ilean := f, source := modToFilePath dir m "lean", pkgDir := dir,
          package := name }
  return none

/-- Parses the text of an `.ilean` file. A text with a nesting deeper than IDEiL reads
(`Core.JsonDepth.maxDepth`) is refused before the parser of Lean runs (`JsonCap.parse`). -/
def parse (text : String) : Except String Server.Ilean := do
  fromJson? (← JsonCap.parse text)

/-- Reads and parses the `.ilean` file of `f`, inside the nesting cap of IDEiL
(`JsonCap.parseBytes`). Throws when the file cannot be read, is malformed or is nested too deep. -/
def load (f : ModuleFile) : IO Server.Ilean := do
  let bytes ← Ideil.Rt.IO.readBytes f.ilean
  match JsonCap.parseBytes bytes >>= fromJson? with
  | .ok i => return i
  | .error e => throw (IO.userError s!"{f.ilean}: {e}")

/-- The names in the `directImports` of an `.ilean` file. Each element is an array that starts with
the name of the module. The result is `none` when an element has a different form. -/
def importNames? (j : Json) : Option (Array Name) := do
  let .arr xs := j | none
  xs.mapM fun x => do
    let .arr ys := x | none
    let some (Json.str s) := ys[0]? | none
    let n := s.toName
    if n.isAnonymous then none else some n

/-- How many bytes of an `.ilean` file `importsOf` reads first. The imports come after the
declarations and before the references, which are most of the file. In the 8731 files of Mathlib,
they start in the first 18 KiB. -/
def importsProbe : Nat := 32768

/-- The direct imports of the module of the `.ilean` file `f`. Only the start of the file is read
when the imports are there, and its references are not parsed. The result is `none` when the file
cannot be read or does not give its imports (the format of an old toolchain). -/
def importsOf (f : FilePath) : IO (Option (Array Name)) := do
  let read (cap : Nat) (truncate : Bool) : IO (Option (Array Name)) := do
    let .ok bytes _ ← Ideil.Rt.IO.readUser f cap truncate | return none
    let .ok (some j) := JsonCap.member? bytes "directImports" | return none
    return importNames? j
  if let some r ← read importsProbe true then return some r
  read Ideil.Rt.IO.userFileMax false

/-! ### Declarations -/

/-- A declaration of a module (positions as in the file: 0-based lines, UTF-16 columns). -/
structure Decl where
  /-- The declaration's full name. -/
  name : String
  /-- The whole declaration. -/
  range : Lsp.Range
  /-- Its name. -/
  selection : Lsp.Range
deriving Inhabited, BEq

/-- The declarations of `i`, sorted by position. -/
def decls (i : Server.Ilean) : Array Decl :=
  let ds : Array Decl := i.decls.foldl (init := #[]) fun acc n d =>
    acc.push { name := n, range := d.range, selection := d.selectionRange }
  ds.qsort fun a b =>
    a.selection.start.line < b.selection.start.line ||
      (a.selection.start.line == b.selection.start.line &&
        a.selection.start.character < b.selection.start.character)

/-- The declaration whose name starts on `line`. Of more than one, the result is the one that starts
nearest to UTF-16 column `col`. -/
def declAt? (i : Server.Ilean) (line col : Nat) : Option Decl :=
  let on := (decls i).filter (·.selection.start.line == line)
  let dist (d : Decl) : Nat :=
    let c := d.selection.start.character
    if c ≥ col then c - col else col - c
  on.foldl (init := none) fun best d =>
    match best with
    | some b => if dist d < dist b then some d else some b
    | none => some d

/-! ### Identifiers and their uses -/

/-- The text by which `id` is a key of the `references` object of an `.ilean` file. It is the JSON
string of its compact form, quoted and escaped as the file writes it. -/
def keyText (id : RefIdent) : String := (Json.str id.toJson.compress).compress

/-- True if `hay` contains `pat` (the search of Horspool). The search skips bytes by the shift of
the last byte of the window, so a long key reads only a fraction of the file. -/
def bytesContain (hay pat : ByteArray) : Bool := Id.run do
  let m := pat.size
  let n := hay.size
  if m == 0 then return true
  if n < m then return false
  let mut shift : Array Nat := Array.replicate 256 m
  for k in [0:m - 1] do
    shift := shift.setIfInBounds (pat[k]?.getD 0).toNat (m - 1 - k)
  -- every shift is at least 1, so the window moves at most `n` times
  let mut i := 0
  for _ in [0:n] do
    if i + m > n then break
    -- the window compared from its end
    let mut j := m
    for _ in [0:m] do
      if j == 0 || hay[i + j - 1]? != pat[j - 1]? then break
      j := j - 1
    if j == 0 then return true
    i := i + shift.getD (hay[i + m - 1]?.getD 0).toNat m
  return false

/-- The `.ilean` text of `f` mentions `id` (a byte search for `keyText id`). The result is false
when the file cannot be read. -/
def mentions (f : ModuleFile) (id : RefIdent) : IO Bool := do
  let bytes ← try Ideil.Rt.IO.readBytes f.ilean catch _ => return false
  return bytesContain bytes (keyText id).toUTF8

/-- A use (or the definition) of an identifier in a built module. -/
structure Use where
  /-- The module. -/
  file : ModuleFile
  /-- Where (0-based lines, UTF-16 columns). -/
  range : Lsp.Range
  /-- The definition site, not a use. -/
  isDefinition : Bool := false
  /-- The declaration the use is in (`none` for the definition itself). -/
  parentDecl? : Option String := none
deriving Inhabited

/-- The uses of `id` recorded in `i` (module `f`), the definition first, then by position. -/
def usesIn (f : ModuleFile) (i : Server.Ilean) (id : RefIdent) : Array Use :=
  match i.references.get? id with
  | none => #[]
  | some r =>
    let defs := (r.definition?.map fun l =>
      #[{ file := f, range := l.range, isDefinition := true : Use }]).getD #[]
    let us := r.usages.map fun l =>
      ({ file := f, range := l.range, parentDecl? := l.parentDecl? } : Use)
    let us := us.qsort fun a b =>
      a.range.start.line < b.range.start.line ||
        (a.range.start.line == b.range.start.line &&
          a.range.start.character < b.range.start.character)
    defs ++ us

/-- Each use (and the definition) of `id` in `files`, file by file in their order. Only the files
whose text contains the key of the identifier are parsed. A file that cannot be read or is
malformed is skipped. -/
def usesOf (files : Array ModuleFile) (id : RefIdent) : IO (Array Use) := do
  let key := (keyText id).toUTF8
  let mut out := #[]
  for f in files do
    let bytes ← try Ideil.Rt.IO.readBytes f.ilean catch _ => continue
    unless bytesContain bytes key do continue
    let some text := String.fromUTF8? bytes | continue
    match parse text with
    | .ok i => out := out ++ usesIn f i id
    | .error _ => continue
  return out

/-! ### Positions, freshness, unbuilt modules -/

/-- The codepoint column of UTF-16 column `c` of `line` (past the end: the line's length plus the
rest). -/
def colOfUtf16 (line : String) (c : Nat) : Nat := Ideil.Core.Text.colOfUtf16 line c

/-- The UTF-16 column of codepoint column `c` of `line` (past the end: the line's UTF-16 length
plus the rest). -/
def utf16OfCol (line : String) (c : Nat) : Nat :=
  let cs := line.toList
  let pre := cs.take c
  pre.foldl (fun u ch => u + (if ch.val > 0xFFFF then 2 else 1)) 0 + (c - min c cs.length)

/-- The source of the module changed after its `.ilean` was written (its positions can be different
now). The result is false when one of the files is missing. -/
def isStale (f : ModuleFile) : IO Bool := do
  let src ← f.findSource
  if src.toString.isEmpty then return false
  match ← mtimeNs src, ← mtimeNs f.ilean with
  | some s, some i => return s > i
  | _, _ => return false

/-- Every `.lean` file below `dir` outside hidden folders, as (path components below `dir`,
file). The walk is `Tree.walkWith`, as for `walk`. -/
def walkLean (dir : FilePath) : IO (Array (List String × FilePath)) := do
  let (fs, _) ← Ideil.Project.Tree.walkWith dir
    { skipName := (·.startsWith "."), keepFile := (·.endsWith ".lean"), links := .files
      cap := 200000, depthCap := 64 }
  return fs.map fun (r : String) => (r.splitOn "/", dir / r)

/-- The source modules of the root package that have no `.ilean` file, sorted by module name. These
are the `.lean` files of `<root>/<Top>.lean` and below `<root>/<Top>/`, for each top-level module
`Top` of the built modules `built`. `built` holds those of the root package, as `modules` lists
them. -/
def unbuilt (root : FilePath) (built : Array ModuleFile) : IO (Array Name) := do
  let own := built.filter (·.package.isEmpty)
  let names : Std.HashSet Name := own.foldl (init := {}) fun s f => s.insert f.module
  let tops := own.foldl (init := (#[] : Array String)) fun acc f =>
    let t := f.module.getRoot.toString (escape := false)
    if acc.contains t then acc else acc.push t
  let mut out := #[]
  for t in tops do
    let file := root / (t ++ ".lean")
    if (← file.pathExists) && !names.contains (Name.mkSimple t) then
      out := out.push (Name.mkSimple t)
    for (rel, _) in ← walkLean (root / t) do
      let m := moduleOfRel (t :: rel) "lean"
      if !names.contains m then out := out.push m
  return out.qsort (·.toString < ·.toString)

end Ideil.Project.Ilean
