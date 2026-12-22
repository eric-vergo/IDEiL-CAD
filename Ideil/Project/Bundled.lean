/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Engine.Types
import Ideil.Engine.Embedded.Plugins
import Ideil.Lang.Toml
import Ideil.Project.Setup
import Ideil.Project.Workspace
import Ideil.Project.JsonCap
import Ideil.Rt.IO
import Ideil.Rt.CheckedWrite

/-!
# Libraries that come with the app

The app carries some Lean libraries, compiled, for the imports of any file: a file that says
`import LeanKernel` elaborates against the CAD kernel that ships with IDEiL, with no project
set-up and no network. The lakefile lists them (`bundledLibs`, one line each) and its target
`lean-libs` builds them: the compiled modules of each library in a folder `lean-libs/<package>/`,
a plugin (its shared library) for each, and the list `lean-libs/libraries.txt` that this module
reads. The list has one line for each library:

    <package> <plugin file> <root>[,<root>…] <package it needs>[,…]

with `-` for no plugin and for no package. The roots are the first components of the library's
modules (`LeanKernel`), and a needed package is that of another library of the list.

## Where the app has them

`locate` looks beside the program that runs (`IO.appPath`, never a path that a project or
the environment gives), in this order, and takes the first folder that holds the list:

1. for a program in a folder `MacOS`: `../Resources/lean-libs` (the app bundle), with the plugins
   in `Contents/Frameworks`;
2. for a program in a folder `bin`: `../lean-libs` (the build folder of Lake, `.lake/build/bin`),
   with the plugins in `.lake/build/lib`;
3. `lean-libs` beside the program (the terminal editor beside the bundle, through a link into it).

The folder's real path decides where its plugins are: `../../Frameworks` of a folder in
`Contents/Resources`, else `../lib`.

## The rules

A library is offered to a file (`offer`) when all of these hold:

* the file is elaborated by IDEiL's own engines (embedded or supervised) on IDEiL's toolchain.
  Compiled modules belong to one toolchain, so a project on another toolchain (a release, a
  release candidate or a nightly other than IDEiL's) gets none (`Refusal.toolchain`), and the
  external engine gets none (`Refusal.external`);
* the project does not provide the library itself (`provides`): no package of the workspace or
  of its lakefile's `require`s has its name, and no folder of the project's search path, of its
  packages' build folders or of their sources holds one of its roots. The project's copy is then
  the one that the file imports (`Refusal.ownCopy`);
* every library of the list that it needs is offered. A library compiled against the app's
  copy of another one cannot be imported beside the project's copy of that one
  (`Refusal.needs`).

An offered library's folder goes on the search path after the project's own folders
(`Offer.searchPathAfter`), so a project never has one of its own modules replaced. Its plugin is a
`Ideil.Engine.Embedded.RootedPlugin`: an import loads it, after the project's plugins and after
the plugins of the libraries that it needs, only when the header imports a module of the library
or of a library that needs it (`Ideil.Engine.Embedded.pluginsFor`). A process that cannot host
plugins leaves it out (`Ideil.Engine.Embedded.takePlugins`), and the library runs interpreted.

When the import of a refused library fails, `withNotes` adds a note to the import's error that
gives the reason and what to do (`Refusal.note`).

## Main definitions

* `Library`, `parseList`: a line of the list.
* `Home`, `locateIn`, `locate`: where the app has its libraries.
* `Refusal`, `decide`: which libraries a file is offered, and why not.
* `lakefileDecls`: the packages that a lakefile requires and the source folders it names.
* `provides`: a project has its own copy of a library.
* `Offer`, `offerFor`, `Offer.searchPathAfter`: the search path and plugins that an engine adds.
* `withNotes`: the reason of a refusal on the failed import.

## References

* `docs/design/bundled-libraries.md`: the design and the alternatives.
* `docs/design/engine-worker.md`: the plugins and the shared-runtime worker.
-/

namespace Ideil.Project.Bundled

open System

/-- One library that comes with the app: a line of `libraries.txt`. -/
structure Library where
  /-- The Lake package that holds it, which is also the name of its folder. -/
  package : String
  /-- The file name of its plugin, or `none` when it has none. -/
  plugin? : Option String := none
  /-- The first components of its modules: the names an `import` of it starts with. -/
  roots : Array String
  /-- The packages of the other libraries of the list that it needs. -/
  needs : Array String := #[]
  deriving Repr, BEq, Inhabited

/-- The file name of the list in the folder of the libraries. -/
def listName : String := "libraries.txt"

/-- The largest list that `locateIn` reads, in bytes. -/
def listCap : Nat := 64 * 1024

/-- True if `s` can be one component of a path: not empty, not `.` or `..`, and without
`/`, `\` or NUL. Each name of the list is used as a folder or file name under the folder of the
libraries, so a name that is not one component is refused. -/
def isComponent (s : String) : Bool :=
  !s.isEmpty && s != "." && s != ".." && !s.any (fun c => c == '/' || c == '\\' || c == '\x00')

/-- The library of one line of the list (`<package> <plugin> <roots> <needs>`, the parts parted by
spaces, a list parted by commas, `-` for none). The result is `none` for a line that is not of
this form, or that has a name that is not one path component (`isComponent`). -/
def parseLine (line : String) : Option Library := do
  let parts := (line.trimAscii.toString.splitOn " ").filter (!·.isEmpty)
  let [package, plugin, roots, needs] := parts | none
  let field (s : String) : Array String :=
    if s == "-" then #[] else ((s.splitOn ",").filter (!·.isEmpty)).toArray
  let plugin? := if plugin == "-" then none else some plugin
  let roots := field roots
  let needs := field needs
  guard (isComponent package && plugin?.all isComponent && !roots.isEmpty &&
    roots.all isComponent && needs.all isComponent)
  return { package, plugin?, roots, needs }

/-- The libraries of the text of a list, in its order. Lines that are empty or start with `#` are
skipped, and so is a line that `parseLine` refuses. -/
def parseList (text : String) : Array Library :=
  (text.splitOn "\n").foldl (init := #[]) fun acc l =>
    let t := l.trimAscii.toString
    if t.isEmpty || t.startsWith "#" then acc
    else match parseLine t with
      | some lib => acc.push lib
      | none => acc

/-- Where the app has its libraries. -/
structure Home where
  /-- The folder of the libraries (its real path): one folder for each package, and the list. -/
  dir : FilePath
  /-- The folder of their plugins. -/
  natives : FilePath
  /-- The libraries of the list. -/
  libs : Array Library
  deriving Repr, Inhabited

/-- The folder of the compiled modules of `lib`: the search path entry that leads to them. -/
def Home.oleans (h : Home) (lib : Library) : FilePath := h.dir / lib.package

/-- The plugin of `lib`, when it has one. -/
def Home.pluginOf? (h : Home) (lib : Library) : Option FilePath := (h.natives / ·) <$> lib.plugin?

/-- The folders that `locateIn` tries for a program in `dir`, in order (see the module
docstring). -/
def candidates (dir : FilePath) : Array FilePath :=
  let up := dir.parent.getD dir
  (if dir.fileName == some "MacOS" then #[up / "Resources" / "lean-libs"] else #[]) ++
  (if dir.fileName == some "bin" then #[up / "lean-libs"] else #[]) ++ #[dir / "lean-libs"]

/-- The folder of the plugins for the folder of the libraries whose real path is `real`:
`Contents/Frameworks` for a folder in `Contents/Resources` (the bundle), else `lib` beside it (the
build folder of Lake). -/
def nativesOf (real : FilePath) : FilePath :=
  let up := real.parent.getD real
  if up.fileName == some "Resources" then (up.parent.getD up) / "Frameworks" else up / "lib"

/-- The libraries of the app for a program in the folder `dir`: the first folder of
`candidates dir` that holds a list, read with a cap (`listCap`). The result is `none` when
no folder holds one. -/
def locateIn (dir : FilePath) : IO (Option Home) := do
  for c in candidates dir do
    unless ← Ideil.Rt.IO.isDir c do continue
    let .ok real ← (Ideil.Rt.IO.sysRealPath c.toString).toBaseIO | continue
    let real : FilePath := real
    match ← Ideil.Rt.IO.readControl (real / listName) listCap with
    | .ok bytes =>
      let text := String.fromUTF8? bytes |>.getD ""
      return some { dir := real, natives := nativesOf real, libs := parseList text }
    | _ => continue
  return none

private builtin_initialize homeRef : IO.Ref (Option (Option Home)) ← IO.mkRef none

/-- The libraries of the app beside the program that runs (`locateIn` of the folder of
`IO.appPath`), looked up one time for each process. -/
def locate : IO (Option Home) := do
  if let some h ← homeRef.get then return h
  let dir? ← try pure ((← IO.appPath).parent) catch _ => pure none
  let h ← match dir? with
    | some dir => locateIn dir
    | none => pure none
  homeRef.set (some h)
  return h

/-- Why a library of the app is not offered to a file. -/
inductive Refusal where
  /-- The project has its own copy of the library (`provides`). -/
  | ownCopy
  /-- The library needs that of the package `pkg`, which is not offered. -/
  | needs (pkg : String)
  /-- The file is on the toolchain `name`, not on IDEiL's. -/
  | toolchain (name : String)
  /-- The file has the external engine (`lean --server`), which IDEiL gives no library. -/
  | external
  deriving Repr, BEq, Inhabited

/-- For each library of `libs`, in order, `none` when it is offered, or why not.
`provided pkg` is true when the project has its own copy of the library of package `pkg`, and
`all?` is a refusal that applies to every library (another toolchain, the external engine).
A library is refused when a library that it needs is refused or is not in `libs`, through
any number of steps. -/
def decide (libs : Array Library) (provided : String → Bool) (all? : Option Refusal := none) :
    Array (Library × Option Refusal) := Id.run do
  let first : Array (Library × Option Refusal) := libs.map fun l =>
    (l, if let some r := all? then some r else if provided l.package then some .ownCopy else none)
  let mut out := first
  -- each round refuses at least one more library, or nothing changes
  for _ in [0:libs.size] do
    let refused (p : String) : Bool :=
      !out.any (fun (l, r) => l.package == p && r.isNone)
    out := out.map fun (l, r) =>
      if r.isSome then (l, r) else (l, (l.needs.find? refused).map .needs)
  return out

/-- The package names of the text of a `lake-manifest.json` (its `packages[].name`). -/
def manifestNames (manifest : String) : Array String :=
  match JsonCap.parse manifest with
  | .error _ => #[]
  | .ok j => match j.getObjVal? "packages" with
    | .ok (.arr ps) => ps.filterMap fun p => (p.getObjValAs? String "name").toOption
    | _ => #[]

/-- True if the folder `d` of a search path leads to the module root `root`, as Lean finds a module
(`Lean.SearchPath.findRootWithExt`): `d/root` is a folder or `d/root.olean` exists. -/
def leadsTo (d : FilePath) (root : String) : IO Bool := do
  return (← Ideil.Rt.IO.isDir (d / root)) || (← Ideil.Rt.IO.fileExists (d / s!"{root}.olean"))

/-- True if the folder `d` of a package holds the source of the module root `root`: `d/root.lean`
or a folder `d/root` with something in it. A module of the project that is not built yet still
counts. An empty folder holds no module, also one with only the `.DS_Store` that the Finder writes.
A folder that cannot be listed counts. Two names tell: one folder holds one `.DS_Store` at most. -/
def holdsSource (d : FilePath) (root : String) : IO Bool := do
  if ← Ideil.Rt.IO.fileExists (d / s!"{root}.lean") then return true
  unless ← Ideil.Rt.IO.isDir (d / root) do return false
  try
    return (← Ideil.Rt.IO.listDirMax (d / root) 2).1.any (· != ".DS_Store")
  catch _ => return true

/-- The relative folder of a `srcDir` value `s`, when `s` is a relative path and each of its
components is one path component (`isComponent`, `.` parts left out): a folder inside the
package. -/
def srcDirOf? (s : String) : Option FilePath :=
  let parts := (s.splitOn "/").filter fun p => !p.isEmpty && p != "."
  if !s.startsWith "/" && !parts.isEmpty && parts.all isComponent then
    some (FilePath.mk ("/".intercalate parts))
  else none

/-- The packages that the lakefile `lakefile` with the text `text` requires, and the source folders
(`srcDir`) that it names, relative to its folder (`srcDirOf?`). A `lakefile.toml` is read with
`Ideil.Lang.Toml.read?`: the `name` of each `[[require]]`, and the `srcDir` of the root and of
each `[[lean_lib]]`. A `lakefile.lean` is read line by line: the name after `require`
(`require x`, `require «x»`, `require "scope" / "x"`), and the string after each `srcDir :=`. The
reading is a best effort: a text that the TOML reader refuses gives nothing. -/
def lakefileDecls (lakefile : FilePath) (text : String) : Array String × Array FilePath := Id.run do
  if lakefile.extension == some "toml" then
    let some root := Ideil.Lang.Toml.read? text | return (#[], #[])
    let tables (k : String) : Array (Array (String × Ideil.Lang.Toml.Value)) :=
      match Ideil.Lang.Toml.find? root k with
      | some (.arr vs) => vs.filterMap fun | .table kvs => some kvs | _ => none
      | _ => #[]
    let strOf (t : Array (String × Ideil.Lang.Toml.Value)) (k : String) : Option String :=
      (Ideil.Lang.Toml.find? t k).bind (·.str?)
    let names := (tables "require").filterMap (strOf · "name")
    let dirs := (#[root] ++ tables "lean_lib").filterMap fun t => (strOf t "srcDir").bind srcDirOf?
    return (names, dirs)
  let unq (s : String) : String :=
    ((s.trimAscii.toString.dropWhile (fun c => c == '"' || c == '«')).toString.takeWhile
      (fun c => c != '"' && c != '»' && c != ' ' && c != '@')).toString
  let quoted (s : String) : Option String :=
    match s.splitOn "\"" with
    | _ :: v :: _ :: _ => some v
    | _ => none
  let mut names := #[]
  let mut dirs := #[]
  for l in text.splitOn "\n" do
    let l := l.trimAscii.toString
    if l.startsWith "require " then
      let rest := (l.drop 8).trimAscii.toString
      let name := if rest.startsWith "\"" then
          match rest.splitOn "/" with
          | _ :: n :: _ => unq n
          | _ => unq rest
        else unq rest
      unless name.isEmpty do names := names.push name
    match l.splitOn "srcDir" with
    | _ :: r :: _ =>
      let r := r.trimAscii.toString
      if r.startsWith ":=" then
        if let some d := (quoted r).bind srcDirOf? then dirs := dirs.push d
    | _ => pure ()
  return (names, dirs)

/-- True if the project of workspace `ws` has its own copy of `lib`. `searchPath` is the search path
that the project gives its file (Lake's answer, or empty). It holds when one of these holds:

* the workspace's package, a package of its manifest or of its package overrides, or a package that
  its lakefile requires (`lakefileDecls`; a manifest that Lake did not write yet) has the name of
  `lib`'s package;
* a folder of `searchPath`, or the build folder of the workspace or of one of its packages
  (`projectLibDirs`), leads to a root of `lib` (`leadsTo`);
* the folder of the workspace, a source folder that its lakefile names (`srcDir`), or the folder
  of one of its packages holds the source of a root of `lib` (`holdsSource`).

A manifest, a lakefile or package overrides that cannot be read count as naming nothing. A loose
file (no workspace) provides nothing. -/
def provides (ws? : Option Workspace) (searchPath : Array FilePath) (lib : Library) : IO Bool := do
  let some ws := ws? | return false
  let manifest ← try Ideil.Rt.IO.readFile ws.manifest catch _ => pure ""
  let overrides := (← readOverrides ws.root).toOption.getD ""
  let lakefile ← Ideil.Rt.IO.readControlText ws.lakefile lakefileProbeBytes (truncate := true)
  let (requires, srcDirs) := lakefileDecls ws.lakefile lakefile
  if ws.name == lib.package || requires.contains lib.package ||
      (manifestNames manifest ++ manifestNames overrides).contains lib.package then
    return true
  let built := appendNew searchPath (← projectLibDirs ws)
  let sources := #[ws.root] ++ srcDirs.map (ws.root / ·) ++
    manifestPackageDirs ws.root manifest overrides
  for root in lib.roots do
    for d in built do
      if ← leadsTo d root then return true
    for d in sources do
      if ← holdsSource d root then return true
  return false

/-- What an engine adds for the libraries of the app. -/
structure Offer where
  /-- The folders of the offered libraries, for the search path after the project's own. -/
  searchPath : Array FilePath := #[]
  /-- The plugins of the offered libraries, each after those of the libraries that it needs, each
  with the roots whose import loads it (`Ideil.Engine.Embedded.pluginsFor`). -/
  plugins : Array Ideil.Engine.Embedded.RootedPlugin := #[]
  /-- The packages of the offered libraries. -/
  offered : Array String := #[]
  /-- The libraries that are not offered, each with the reason. -/
  refused : Array (Library × Refusal) := #[]
  deriving Repr, Inhabited

/-- The search path of a file whose project gives it `own`: the folders of `own`, then those of the
offer `o` that are not among them. A module of the project is thus never replaced by one of the
app. -/
def Offer.searchPathAfter (o : Offer) (own : Array FilePath) : Array FilePath :=
  appendNew own o.searchPath

/-- The roots whose import needs the plugin of `lib`, among the libraries `ok`: those of `lib` and
of each library of `ok` that needs it, through any number of steps. -/
def triggerRoots (ok : Array Library) (lib : Library) : Array String := Id.run do
  let mut users : Array Library := #[lib]
  -- each round adds at least one more library, or nothing changes
  for _ in [0:ok.size] do
    for l in ok do
      if !users.any (·.package == l.package) &&
          l.needs.any (fun n => users.any (·.package == n)) then
        users := users.push l
  return users.foldl (init := #[]) fun rs l =>
    l.roots.foldl (init := rs) fun rs r => if rs.contains r then rs else rs.push r

/-- The offer of `decide`'s answer `ds` from the libraries of `h`: the folder of each offered
library in the order of the list, and its plugin (when the file is there) after the plugins of the
libraries that it needs, with the roots whose import loads it (`triggerRoots`). -/
def Home.offerOf (h : Home) (ds : Array (Library × Option Refusal)) : IO Offer := do
  let ok := ds.filterMap fun (l, r) => if r.isNone then some l else none
  -- the plugins in an order in which each comes after those it needs
  let mut order : Array Library := #[]
  for _ in [0:ok.size] do
    for l in ok do
      if !order.any (·.package == l.package) &&
          l.needs.all (fun n => order.any (·.package == n)) then
        order := order.push l
  let mut plugins := #[]
  for l in order do
    if let some p := h.pluginOf? l then
      if ← Ideil.Rt.IO.fileExists p then
        plugins := plugins.push { path := p, roots := triggerRoots ok l }
  return { searchPath := ok.map h.oleans, plugins, offered := ok.map (·.package),
           refused := ds.filterMap fun (l, r) => r.map (l, ·) }

/-- The offer for a file of workspace `ws?` (`none`: a loose file) whose project gives it the search
path `searchPath`, from the libraries that the app has (`locate`). `all?` refuses every library
(another toolchain, the external engine). The offer is empty when the app has no libraries. -/
def offerFor (ws? : Option Workspace) (searchPath : Array FilePath := #[])
    (all? : Option Refusal := none) : IO Offer := do
  let some h ← locate | return {}
  let mut provided : Array String := #[]
  if all?.isNone then
    for l in h.libs do
      if ← provides ws? searchPath l then provided := provided.push l.package
  h.offerOf (decide h.libs provided.contains all?)

/-- What the user reads when the import of `lib` fails and `r` is why IDEiL did not offer its own
copy: the reason, and what to do. `toolchain` is IDEiL's toolchain. -/
def Refusal.note (r : Refusal) (lib : Library) (toolchain : String := ideilToolchain) : String :=
  let root := lib.roots[0]?.getD lib.package
  let what := s!"{root} (package {lib.package}) comes with IDEiL"
  match r with
  | .ownCopy =>
    s!"{what}, but this project has its own {root}, so the file imports the project's copy: \
      build the project so that its copy is found"
  | .needs pkg =>
    s!"{what}, but it needs IDEiL's own {pkg}, which this file does not get (this project has \
      its own {pkg}): add {lib.package} to the project's lakefile"
  | .toolchain name =>
    let uses := if name.isEmpty then "IDEiL cannot read the toolchain of this project"
      else s!"this project uses {name}"
    s!"{what} for {toolchain} only (compiled modules belong to one toolchain), and {uses}: \
      add {lib.package} to the project's lakefile"
  | .external =>
    s!"{what}, for IDEiL's own engines only; this file has the external engine (lean \
      --server): open it with the supervised engine (IDEIL_ENGINE=supervised, the default)"

/-- True if the message `msg` of a diagnostic says that an import under the module root `root`
was not found: Lean's `unknown module prefix '<root>'`, or a missing object file of a module
`<root>` or `<root>.…`. -/
def mentions (msg root : String) : Bool :=
  let has (s : String) := (msg.splitOn s).length > 1
  has s!"unknown module prefix '{root}'" || has s!" of module {root} " ||
    has s!" of module {root}." || msg.endsWith s!" of module {root}"

/-- The notes for the diagnostics `ds`: for each library of `refused` whose import an error of `ds`
reports as not found (`mentions`), one diagnostic of severity `info` at the range of the first
such error, with the reason (`Refusal.note`). A library gets at most one note. -/
def notesFor (refused : Array (Library × Refusal)) (ds : Array Engine.Diagnostic) :
    Array Engine.Diagnostic :=
  refused.filterMap fun (lib, r) =>
    (ds.find? fun d => d.severity == .error && lib.roots.any (mentions d.message ·)).map fun d =>
      { range := d.range, severity := .info, message := r.note lib }

/-- `eng` with the notes of `refused` after its diagnostics (`notesFor`). The engine is unchanged
when nothing is refused. -/
def withNotes (refused : Array (Library × Refusal)) (eng : Engine.Engine) : Engine.Engine :=
  if refused.isEmpty then eng
  else { eng with diagnostics := do
    let ds ← eng.diagnostics
    return ds ++ notesFor refused ds }

end Ideil.Project.Bundled
