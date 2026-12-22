/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Std.Data.HashSet
import Lean.Elab.ParseImportsFast
import Ideil.Project.Workspace
import Ideil.Rt.IO
import Ideil.Project.Tree
import Ideil.Lang.LeanTokens
import Ideil.Lang.Toml

/-!
# What a plain `lake build` builds

Build (F7) runs `lake build`, which builds the default targets of the workspace. These are the
libraries and executables named by `defaultTargets` (`lakefile.toml`) or marked
`@[default_target]` (`lakefile.lean`). The build includes their root modules, the modules that
their globs match, and all the modules that those import. F7 does not build a module outside that
set. Thus a message about such a module must name `lake build <Module>` instead
(`Ideil.Project.notBuiltMessage`).

IDEiL reads the lakefile, but never runs it. `parseToml` and `parseLean` recognize the usual
forms: a library with `roots` or `globs`, an executable with `root`. A library or an executable
with none of these has its own name as its root. `parseToml` reads the TOML text as Lake reads it
(`Ideil.Lang.Toml.read?`: quoted and dotted keys, escapes, a `#` or a bracket inside a string,
multi-line strings, inline tables). The import closure (`closure`) follows only the source files
of the root package. It reads headers with the fast header parser of Lean
(`Lean.parseImports'`, the one that Lake uses).

`parseLean` reads the tokens of the code of a `lakefile.lean` (`Ideil.Lang.LeanTokens`). Thus the
text of a string literal or of a comment is never read as a declaration or as a bracket. A file
that it cannot read with confidence gives `none` (`inDefault?`). Then callers name the explicit
command, which is correct in all cases. A file can also have default targets that IDEiL cannot
follow, for example a `target` declaration, whose build can build each module. Then the answer is
not complete (`Defaults.complete`): a module that the read targets get to is built by `lake
build`, and for each other module there is no answer. "Outside the default target" is said only
when all the default targets were read.

## Main definitions

* `Pat`, `Pat.matches`: a root module or a glob of a default target.
* `Defaults`: the patterns that were read, and whether they are all.
* `parseToml`, `parseLean`, `patterns?`: the default targets of a lakefile.
* `startModules`: the modules that a set of patterns names.
* `closure`: the modules of the root package that a set of patterns gets to through imports.
* `inDefault?`: if `lake build` builds a module.
-/

namespace Ideil.Project.DefaultTarget

open System
open Ideil.Lang.LeanTokens (Tok tokens?)

/-- A module pattern of a default target: a root module (`one`), or the modules below one (`sub`).
`self` is true when the module itself also counts, as for `andSubmodules` of Lake. -/
inductive Pat where
  /-- Exactly this module. -/
  | one (m : String)
  /-- The modules below `m`, and `m` itself when `self`. -/
  | sub (m : String) (self : Bool)
  deriving Repr, BEq, Inhabited

/-- True if the pattern matches module `m`. -/
def Pat.matches (p : Pat) (m : String) : Bool :=
  match p with
  | .one r => r == m
  | .sub r self => (self && r == m) || m.startsWith (r ++ ".")

/-- `"Foo"` / `«Foo»` / `` `Foo `` without its quotes, guillemets and backtick. -/
def unquote (s : String) : String :=
  (((s.trimAscii.toString.replace "\"" "").replace "«" "").replace "»" "").replace "`" ""
    |>.trimAscii.toString

/-- A TOML glob string of a library (Lake's `Glob`): `"A.*"` (`A` and below), `"A.+"` (below `A`),
else exactly the module `A`; `none` unless the module is a plain name (`Ideil.Lang.Toml.plainName`),
which Lake reads as itself. -/
def tomlGlob? (g : String) : Option Pat :=
  let (base, pat) :=
    if g.endsWith ".*" then ((g.dropEnd 2).toString, fun b => Pat.sub b true)
    else if g.endsWith ".+" then ((g.dropEnd 2).toString, fun b => Pat.sub b false)
    else (g, Pat.one)
  if Ideil.Lang.Toml.plainName base then some (pat base) else none

/-- A target of a lakefile: its name and module patterns (`roots`, `globs` or `root`). The patterns
are `none` when it states none. A library then has its own name as its root. -/
structure Target where
  /-- The target's name. -/
  name : String
  /-- Its patterns, when it states any. -/
  pats? : Option (Array Pat) := none
  /-- True when it has a `srcDir`: its modules are then not below the root of the package. -/
  moved : Bool := false
  /-- True when it has a field that is not one of `plainFields`. -/
  more : Bool := false
  deriving Repr, Inhabited

/-- The patterns of a target (a target that states none is its own root module). -/
def Target.pats (t : Target) : Array Pat := t.pats?.getD #[.one t.name]

/-- What IDEiL read of the default targets of a lakefile: the module patterns of the default
libraries and executables that it read, and whether they are all that a plain `lake build` builds.
When `complete` is false, a module that the patterns get to is built by `lake build`, but a module
that they do not get to can be built too. -/
structure Defaults where
  /-- The patterns of the default targets that were read. -/
  pats : Array Pat
  /-- True when no other default target can exist. -/
  complete : Bool
  deriving Repr, BEq, Inhabited

/-- The fields of a library or an executable that do not change which modules a build of it
builds: its options, its arguments for the compiler and the linker, and its names. A default
target with a field outside this list and outside `roots`, `globs` and `root` (`needs`,
`extraDepTargets`, `defaultFacets`, a field of a later Lake) can build more than its modules, so
the default targets are then not all known. -/
def plainFields : List String :=
  ["name", "leanOptions", "moreLeanArgs", "weakLeanArgs", "moreLeancArgs", "weakLeancArgs",
    "moreLinkArgs", "weakLinkArgs", "moreServerOptions", "precompileModules", "platformIndependent",
    "buildType", "backend", "supportInterpreter", "exeName", "libName", "libPrefixOnWindows",
    "allowImportAll"]

/-- The fields of a package with which a build of a default target builds other targets too. -/
def widerPackageFields : List String := ["needs", "extraDepTargets"]

/-- The target of a table of `lean_lib` (`exe` false) or `lean_exe` (`exe` true) of a
`lakefile.toml`, as Lake reads it: its `name`, and of a library the modules it builds, which are
its `globs` (an array of globs, or one glob) when it has them, else its `roots` (an array of names:
Lake's `globs` are the `roots` by default), of an executable its `root` (one name). A key that Lake
does not read for that kind of target (`root` of a library, `roots` and `globs` of an executable)
changes no module, and with every other key outside `plainFields` it makes the target `more`; a
`srcDir` makes it `moved`. `none` when a value read is not of its type, or a name or a module is not
a plain name (`Ideil.Lang.Toml.plainName`), the `roots` of a library with `globs` included. -/
def tomlTarget? (t : Array (String × Ideil.Lang.Toml.Value)) (exe : Bool) : Option Target := do
  let name ← (Ideil.Lang.Toml.find? t "name").bind (·.str?)
  guard (Ideil.Lang.Toml.plainName name)
  let mut tgt : Target := { name }
  let mut roots : Option (Array Pat) := none
  let mut globs : Option (Array Pat) := none
  for (k, v) in t do
    if k == "name" then continue
    else if k == "roots" && !exe then
      let rs ← v.strings?
      guard (rs.all Ideil.Lang.Toml.plainName)
      roots := some (rs.map .one)
    else if k == "globs" && !exe then
      let gs ← match v with
        | .str g => some #[g]
        | v => v.strings?
      globs := some (← gs.mapM tomlGlob?)
    else if k == "root" && exe then
      let r ← v.str?
      guard (Ideil.Lang.Toml.plainName r)
      roots := some #[.one r]
    else if k == "srcDir" then tgt := { tgt with moved := true }
    else if !plainFields.contains k then tgt := { tgt with more := true }
  return { tgt with pats? := globs <|> roots }

/-- The default targets of the root table `root` of a `lakefile.toml`: the strings of
`defaultTargets`, and each table of the arrays `lean_lib` and `lean_exe` (`tomlTarget?`).

The result is `none` when the package has no `defaultTargets`, when one of them is not a plain name
or is not a library or executable of the file, when two targets share a name, when a target cannot
be read (`tomlTarget?`), when the package has a `srcDir`, or when no default target was read.

The result is not `complete` when a default target has a `srcDir` (it is then not read) or a
field outside `plainFields` (`needs`), or when the package has a field of
`widerPackageFields`. -/
def parseRoot (root : Array (String × Ideil.Lang.Toml.Value)) : Option Defaults := Id.run do
  if (Ideil.Lang.Toml.find? root "srcDir").isSome then return none
  let mut complete := !widerPackageFields.any fun k => (Ideil.Lang.Toml.find? root k).isSome
  let some ds := (Ideil.Lang.Toml.find? root "defaultTargets").bind (·.strings?) | return none
  unless ds.all Ideil.Lang.Toml.plainName do return none
  let mut targets : Array Target := #[]
  for (kind, exe) in [("lean_lib", false), ("lean_exe", true)] do
    match Ideil.Lang.Toml.find? root kind with
    | none => pure ()
    | some (.arr vs) =>
      for v in vs do
        let .table t := v | return none
        let some tgt := tomlTarget? t exe | return none
        targets := targets.push tgt
    | some _ => return none
  let names := targets.map (·.name)
  unless names.toList.eraseDups.length == names.size do return none
  let mut out := #[]
  let mut found := false
  for d in ds do
    let some t := targets.find? (·.name == d) | return none
    if t.more then complete := false
    if t.moved then complete := false
    else
      out := out ++ t.pats
      found := true
  return if found then some { pats := out, complete } else none

/-- The default targets of a `lakefile.toml` (`parseRoot`), read with Lake's own reading of TOML
(`Ideil.Lang.Toml.read?`), whatever form the file gives them (array tables, an array of inline
tables, quoted or dotted keys, escapes in the strings, comments anywhere). `none` when the file is
not one that Lake reads, or that the reader reads with confidence. -/
def parseToml (text : String) : Option Defaults :=
  (Ideil.Lang.Toml.read? text).bind parseRoot

/-- The words that start a command of a lakefile. A line that starts with one of them, at the
indentation of a declaration's fields or to their left, ends the declaration. -/
def commandWords : List String :=
  ["lean_lib", "lean_exe", "package", "require", "target", "extern_lib", "script", "input_file",
    "input_dir", "library_facet", "module_facet", "package_facet", "post_update", "def", "abbrev",
    "instance", "structure", "inductive", "class", "theorem", "example", "opaque", "axiom", "open",
    "namespace", "section", "end", "meta", "else", "private", "protected", "partial", "unsafe",
    "noncomputable", "set_option", "attribute", "variable", "universe", "mutual", "local",
    "scoped", "export", "macro", "macro_rules", "syntax", "elab", "elab_rules", "notation",
    "run_cmd", "run_elab", "run_meta", "initialize", "builtin_initialize", "deriving", "import"]

/-- The words that start a command which can declare targets that the text does not show. -/
def generatingWords : List String :=
  ["macro", "macro_rules", "syntax", "elab", "elab_rules", "notation", "run_cmd", "run_elab",
    "run_meta", "initialize", "builtin_initialize"]

/-- True if a field `name := …` starts at token `k`, at bracket depth `d`. -/
def fieldAt (ts : Array Tok) (k d : Nat) : Bool :=
  (ts[k]?.any fun t => t.kind == .ident && t.depth == d) &&
    (ts[k + 1]?.any fun t => t.isSym ":=" && t.depth == d)

/-- A value without the separator (`;` or `,`) that ends it. -/
def dropSeparator (v : Array Tok) (d : Nat) : Array Tok :=
  if v.back?.any fun t => (t.isSym ";" || t.isSym ",") && t.depth == d then v.pop else v

/-- The fields of a `where` block whose first token is at `k` (after the `where`), each with the
tokens of its value, and the index of the first token after the block. The fields start their
lines at one column, or follow a `;`. A line that starts to the right of that column continues a
value. The block ends at the end of the file, or at a line that starts at that column or to its
left with `@[`, `#` or a command word (`commandWords`). `none` for each other layout. -/
def whereFields? (ts : Array Tok) (k : Nat) : Option (Array (String × Array Tok) × Nat) :=
  Id.run do
  unless fieldAt ts k 0 do
    -- no field: the block is empty when the next command starts a line
    return if ts[k]?.all (·.first) then some (#[], k) else none
  let col := ts[k]!.col
  let mut fields := #[]
  let mut k := k
  -- each step reads one field
  for _ in [0:ts.size] do
    let mut m := k + 2
    let mut last := false
    for _ in [m:ts.size] do
      let u := ts[m]!
      if u.depth == 0 && u.first && u.col ≤ col then
        if fieldAt ts m 0 then
          if u.col == col then break else return none
        else if u.isSym "@[" || u.isSym "#" || (u.kind == .ident && commandWords.contains u.text)
        then
          last := true
          break
        else return none
      if u.depth == 0 && fieldAt ts m 0 && (ts[m - 1]?.any fun p => p.isSym ";" && p.depth == 0)
      then break
      m := m + 1
    fields := fields.push (unquote ts[k]!.text, dropSeparator (ts.extract (k + 2) m) 0)
    if last || m ≥ ts.size then return some (fields, m)
    k := m
  return none

/-- The fields of a structure instance `{ … }` whose `{` is token `k`, at depth 0, each with the
tokens of its value, and the index of the first token after the `}`. Each field follows the `{`
or a `,`, or starts its line. `none` when the instance starts with something else (`{ c with …
}`). -/
def braceFields? (ts : Array Tok) (k : Nat) : Option (Array (String × Array Tok) × Nat) :=
  Id.run do
  let mut stop := k + 1
  for _ in [stop:ts.size] do
    if ts[stop]!.depth == 0 then break
    stop := stop + 1
  if stop == k + 1 then return some (#[], stop + 1)
  unless fieldAt ts (k + 1) 1 do return none
  let mut fields := #[]
  let mut k := k + 1
  for _ in [0:ts.size] do
    let mut m := k + 2
    for _ in [m:stop] do
      if fieldAt ts m 1 && (ts[m]!.first || (ts[m - 1]?.any fun p => p.isSym "," && p.depth == 1))
      then break
      m := m + 1
    fields := fields.push (unquote ts[k]!.text, dropSeparator (ts.extract (k + 2) m) 1)
    if m ≥ stop then return some (fields, stop + 1)
    k := m
  return none

/-- The fields of the declaration whose name is token `k - 1`: those of its `where` block or of
its structure instance, and no field when the next command follows. The second value is the
index of the first token after the declaration. `none` when the layout cannot be read. -/
def declFields? (ts : Array Tok) (k : Nat) : Option (Array (String × Array Tok) × Nat) :=
  match ts[k]? with
  | none => some (#[], k)
  | some t =>
    if t.depth != 0 then none
    else if t.isIdent "where" then whereFields? ts (k + 1)
    else if t.isSym "{" then braceFields? ts k
    else if t.first then some (#[], k)
    else none

/-- The elements of an array literal `#[a, b]` that is the whole value `v`, each as its tokens. -/
def arrayElems? (v : Array Tok) : Option (Array (Array Tok)) := Id.run do
  let some first := v[0]? | return none
  let some last := v.back? | return none
  unless first.isSym "#[" && last.isSym "]" && last.depth == first.depth do return none
  let d := first.depth + 1
  let mut out := #[]
  let mut cur := #[]
  for t in v.extract 1 (v.size - 1) do
    if t.depth < d then return none
    if t.isSym "," && t.depth == d then
      out := out.push cur
      cur := #[]
    else cur := cur.push t
  -- a comma can follow the last element
  if !cur.isEmpty then out := out.push cur
  return if out.any (·.isEmpty) then none else some out

/-- The pattern of a glob term: `` .submodules `A `` (below `A`), `` .andSubmodules `A `` (`A` and
below), `` .one `A `` or `` `A `` (exactly `A`), with `Glob.` or `Lake.Glob.` in the place of the
dot, in parentheses or not. `none` for each other term. -/
def leanGlob? (e : Array Tok) : Option Pat :=
  let e := if e.size ≥ 2 && (e[0]?.any (·.isSym "(")) && (e.back?.any (·.isSym ")")) then
    e.extract 1 (e.size - 1) else e
  match e.back? with
  | some n =>
    if n.kind != .name then none else
    let name := unquote n.text
    let ctor := (e.pop.map (·.text)).foldl (· ++ ·) ""
    if ctor.isEmpty || [".one", "Glob.one", "Lake.Glob.one"].contains ctor then some (.one name)
    else if [".submodules", "Glob.submodules", "Lake.Glob.submodules"].contains ctor then
      some (.sub name false)
    else if [".andSubmodules", "Glob.andSubmodules", "Lake.Glob.andSubmodules"].contains ctor then
      some (.sub name true)
    else none
  | none => none

/-- The patterns that the fields of a default library or executable `name` state (`roots`,
`globs`, `root`), or its own name as a root module when it states none. `none` when a value is
not a literal that this module reads, or when the target has a `srcDir` (its modules are then not
below the root of the package). -/
def targetPats? (name : String) (fields : Array (String × Array Tok)) : Option (Array Pat) :=
  Id.run do
  let mut pats? : Option (Array Pat) := none
  for (f, v) in fields do
    if f == "srcDir" then return none
    else if f == "roots" then
      let some es := arrayElems? v | return none
      let mut ps := pats?.getD #[]
      for e in es do
        match e with
        | #[n] => if n.kind == .name then ps := ps.push (.one (unquote n.text)) else return none
        | _ => return none
      pats? := some ps
    else if f == "root" then
      match v with
      | #[n] =>
        if n.kind == .name then pats? := some ((pats?.getD #[]).push (.one (unquote n.text)))
        else return none
      | _ => return none
    else if f == "globs" then
      let some es := arrayElems? v | return none
      let mut ps := pats?.getD #[]
      for e in es do
        let some p := leanGlob? e | return none
        ps := ps.push p
      pats? := some ps
  return some (pats?.getD #[.one name])

/-- True if the token names the attribute that marks a default target: the last component of the
name, without `«»`, is `default_target` (or `defaultTarget`, its name in old versions of Lake). -/
def isDefaultAttr (t : Tok) : Bool :=
  t.kind == .ident &&
    ["default_target", "defaultTarget"].contains (((unquote t.text).splitOn ".").getLastD "")

/-- The default targets of a `lakefile.lean`, read from its tokens (`Ideil.Lang.LeanTokens`), so
text in comments and in string literals changes nothing. A default target is a `lean_lib` or a
`lean_exe` that follows `@[default_target]` at the start of a line, with `roots := #[…]`, `globs
:= #[…]` and `root := …` in its `where` block or its structure instance.

The result is `none` when the file cannot be read with confidence: the tokens cannot be told
(`tokens?`), the layout of a declaration is not one of the forms above, the package has a
`srcDir`, or no default library or executable was read.

The result is not `complete` when the file can have default targets that were not read:

* a default target of another kind (`target`, `extern_lib`), which can build each module;
* a default library or executable that is not at the start of a line, or that follows `then`,
  `else` or `in`, or that comes after the `then do` or `else do` of a `meta if`;
* a default library or executable with a `srcDir`, with a value that is not a literal, or with a
  field outside `plainFields` (`needs`, `extraDepTargets`), and a package with a field of
  `widerPackageFields`: the build of a default target then builds other targets too;
* `default_target` in another place (the command `attribute`);
* a command that defines syntax or runs code (`generatingWords`, and each command that starts
  with `#`). -/
def parseLean (text : String) : Option Defaults := Id.run do
  let some ts := tokens? text | return none
  let mut pats := #[]
  let mut found := false
  let mut complete := true
  let mut metaIf := false
  let mut metaDo := false
  let mut i := 0
  -- each step moves on by one token or more
  for _ in [0:ts.size] do
    let some t := ts[i]? | break
    let mut next := i + 1
    if t.isSym "@[" && t.depth == 0 then
      -- the attribute groups before one declaration
      let mut j := i
      let mut marked := false
      for _ in [i:ts.size] do
        unless ts[j]?.any fun u => u.isSym "@[" && u.depth == 0 do break
        let mut k := j + 1
        for _ in [k:ts.size] do
          let u := ts[k]!
          if u.depth == 0 then break
          if isDefaultAttr u then
            -- an attribute of its own: `@[default_target]`, `@[a, default_target]`
            if u.depth == 1 && (ts[k - 1]!.isSym "@[" || ts[k - 1]!.isSym ",") &&
                (ts[k + 1]?.any fun v => v.isSym "]" || v.isSym ",") then marked := true
            else complete := false
          k := k + 1
        j := k + 1
      if marked then
        let conditional := metaDo || !(t.first && t.col == 0) ||
          (i > 0 && ["then", "else", "do", "in"].contains ts[i - 1]!.text)
        let kind := (ts[j]?.map (·.text)).getD ""
        let name? := (ts[j + 1]?.filter fun u => u.kind == .ident && u.depth == 0).map (·.text)
        match (ts[j]?.any fun u => u.kind == .ident && u.depth == 0 &&
            (kind == "lean_lib" || kind == "lean_exe")), name? with
        | true, some name =>
          let some (fields, stop) := declFields? ts (j + 2) | return none
          match (if conditional then none else targetPats? (unquote name) fields) with
          | some ps =>
            pats := pats ++ ps
            found := true
            -- a field that can make the target build more than its modules
            if fields.any fun (f, _) => !(plainFields ++ ["roots", "globs", "root"]).contains f
            then complete := false
          | none => complete := false
          next := stop
        | _, _ =>
          complete := false
          next := j
    else if isDefaultAttr t then complete := false
    else if t.isSym "#" && t.depth == 0 && t.first then
      -- a command that runs code (`#eval`), which can declare targets
      complete := false
    else if t.kind == .ident && t.depth == 0 then
      if t.first && t.col == 0 && generatingWords.contains t.text then complete := false
      if t.text == "meta" && (ts[i + 1]?.any (·.isIdent "if")) then metaIf := true
      if metaIf && t.text == "do" && i > 0 && ["then", "else"].contains ts[i - 1]!.text then
        -- the commands of a `meta if … then do`: where they end cannot be told
        metaDo := true
        complete := false
      if t.text == "package" && t.first then
        let some (fields, _) := declFields? ts (i + 2) | return none
        if fields.any (·.1 == "srcDir") then return none
        if fields.any (widerPackageFields.contains ·.1) then complete := false
    i := next
  return if found then some { pats, complete } else none

/-- The default targets of the lakefile of the workspace, from `parseToml` or `parseLean` (`none`:
not readable or not recognized). -/
def patterns? (ws : Workspace) : IO (Option Defaults) := do
  let text ← try Ideil.Rt.IO.readFile ws.lakefile catch _ => return none
  return if ws.lakefile.extension == some "toml" then parseToml text else parseLean text

/-- `A.B.C` → `<root>/A/B/C.lean`. -/
def moduleFile (root : FilePath) (m : String) : FilePath :=
  ((m.splitOn ".").foldl (fun (d : FilePath) (c : String) => d / c) root).addExtension "lean"

/-- The direct imports of the Lean file `text`, from the header parser of Lean. The result is `#[]`
for a header that it cannot parse. -/
def importsOf (text : String) (fileName : String := "") : IO (Array String) := do
  try
    let h ← Lean.parseImports' text fileName
    return h.imports.map (·.module.toString (escape := false))
  catch _ => return #[]

/-- The modules below module `m` of the root package at `root`. These are the `.lean` files under
`<root>/A/B/` for `A.B`, outside hidden folders, at most `limit`. The walk is
`Ideil.Project.Tree.walkWith`. It does not follow a symbolic link to a folder, and it lists a
linked file only when the file is inside that folder. The limit is 64 levels. -/
def modulesBelow (root : FilePath) (m : String) (limit : Nat := 20000) : IO (Array String) := do
  let dir := (m.splitOn ".").foldl (fun (d : FilePath) (c : String) => d / c) root
  let (fs, _) ← Ideil.Project.Tree.walkWith dir
    { skipName := (·.startsWith "."), keepFile := (·.endsWith ".lean"), links := .files
      cap := limit, depthCap := 64 }
  return (fs.qsort Ideil.Project.Tree.depthFirstLt).map fun r =>
    s!"{m}.{(((r.dropEnd 5).toString).replace "/" ".")}"

/-- The modules that `pats` name in the root package at `root`: the root modules, and the modules
that a glob matches (`modulesBelow`, at most `limit` for each). -/
def startModules (root : FilePath) (pats : Array Pat) (limit : Nat := 20000) :
    IO (Array String) := do
  let mut ms := #[]
  for p in pats do
    match p with
    | .one m => ms := ms.push m
    | .sub m self =>
      if self then ms := ms.push m
      ms := ms ++ (← modulesBelow root m limit)
  return ms

/-- The modules of the root package at `root` that `pats` get to through imports. These are the
modules that they name (`startModules`), and the modules that those import. The header of each file
is read one time. Modules without a file under `root` are not followed. There are at most `limit`
modules. -/
partial def closure (root : FilePath) (pats : Array Pat) (limit : Nat := 20000) :
    IO (Std.HashSet String) := do
  let mut seen : Std.HashSet String := {}
  let mut todo ← startModules root pats limit
  while !todo.isEmpty && seen.size < limit do
    let m := todo.back!
    todo := todo.pop
    if seen.contains m then continue
    let f := moduleFile root m
    unless ← Ideil.Rt.IO.fileExists f do continue
    seen := seen.insert m
    let text ← try Ideil.Rt.IO.readFile f catch _ => pure ""
    for i in ← importsOf text f.toString do
      if !seen.contains i then todo := todo.push i
  return seen

/-- `some true` if `lake build` in `ws` builds module `m`: a pattern of a default target matches
it, or the imports of the root package get to it from such a module (`closure`). `some false` if
not, which needs all the default targets (`Defaults.complete`). The result is `none` when the
default targets of the lakefile cannot be read, or when `m` is not among the modules of those that
were read and other default targets can exist. -/
def inDefault? (ws : Workspace) (m : String) : IO (Option Bool) := do
  let some d ← patterns? ws | return none
  if d.pats.any (·.matches m) || (← closure ws.root d.pats).contains m then return some true
  return if d.complete then some false else none

end Ideil.Project.DefaultTarget
