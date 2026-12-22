/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Project.AutoBlueprint
import Ideil.Project.CodeSite
import LeanTests.Support.Check
import LeanTests.Support.TempDir

/-!
# The auto-blueprint extractor

Run from `LeanTests/Engine.lean`'s `main` (`ideil-engine-test`):

1. **Pure** (`pure'`, in every run): the cache directory's rules, the axiom classes and their order
   (the verso-blueprint fork's), the Verso documents, the path packages of a manifest, the
   script route's text; the keys of the cache (`digests`, `keys`: made-up build files).
2. **The fixture** (`fixture`, `ideil-engine-test --auto-blueprint` alone: it builds Lake
   projects. The lane runs in a second process with an artifact cache of Lake of its own,
   `inOwnCache`, and ends with a check that the folders of the toolchains got no new file):
   a copy of `tests/fixtures/autobp` built with IDEiL's toolchain;
   - restricted mode refuses the request and starts nothing;
   - a trusted run through the worker: the declarations, kinds, statuses (`sorry` here, depending
     on a `sorry`, an axiom, a compiler-trusted axiom), private declarations, an edge only through
     an auxiliary lemma, a `module` file's bodies, docstrings, positions, the `.ilean` uses, the
     two modules that declare one name;
   - the cache: a second run starts nothing; a rebuilt module is read again, the others not; a
     source module without build output is reported;
   - the script route under the other installed toolchains (4.34.1, 4.36.0-rc2), each skipped,
     named, when it is not installed.
3. **Plugins** (`plugins`, in the same lane): a copy of `tests/fixtures/autobp-plugin`, whose
   precompiled library's initialiser runs only natively: the extraction runs on the
   shared-runtime worker with the library as a plugin, and the built-in engine (an
   `ideil-engine --auto-blueprint` child with `IDEIL_WORKER_RUNTIME=builtin`) fails on it.
4. **Statements** (`statements`, in the same lane): a copy of `tests/fixtures/codesite-stmt`, the
   informal statements of the generated site (`CodeSiteStatements.gather`): the leanblueprint
   TeX wins over an attribute and a docstring, an attribute over a docstring, a docstring only
   with math; the TeX macros as the prelude; TeX outside the blueprint folder (an `\input` and a
   symbolic link) never read; a hostile statement's HTML escaped; the data's `statement` and
   `texPrelude` fields; the files read recorded, so a generated site is stale once a TeX statement
   is edited (a stand-in generator).
5. **The Comparator challenges** (`challenge`, in the same lane): a copy of
   `tests/fixtures/codesite-challenge`, two challenges in the folder layout (`Comparator/Main/`,
   `Comparator/Second/`) whose challenge library is not a default target, with a stand-in
   generator: the challenges are the real folders with a challenge's name holding
   `Challenge.lean`; both statements edited after the theorem's name and the default targets
   built, generation builds both challenges before the generator compares them; each challenge,
   not its solution, is left out of the data (both declare the theorem); one challenge that does
   not build leaves the other compared and the message names it; when none builds none is
   compared and every band says why; Comparator files off the layout (a folder with another name,
   the single-challenge layout) stop the generation before anything is built, the message naming
   the rule and, for the single-challenge layout, the fork's migration command; a data file that
   cannot be written stops the generation; a restricted folder builds nothing; a generation killed
   while it holds the project's lock (an `ideil-engine --code-site` child) leaves it free: the
   next one starts at once.
6. **Module docstrings** (`moduleDocs`, in the same lane): a copy of
   `tests/fixtures/codesite-moddoc`, whose module docstring holds text that looks like inline HTML
   and Verso's display math: with a real generator (`realGenerator?`) the site is generated, the
   text shown as text and the math as a formula; a generator that fails is named with its last
   output line.
7. **The real generator's layout check** (`realLayoutCheck`, in the same lane): the challenge
   fixture passes it; moved back to the single-challenge layout it is refused before anything is
   built, the message naming rule L1 and the fork's migration command; the fork's migration, run
   as Blueprint: Migrate Comparator Layout… runs it, lists the moves in its dry run without
   making them, then makes them, and the layout check passes.
8. **Imports** (`imports`, in the same lane): a copy of `tests/fixtures/autobp-imports`, where a
   theorem rests on a theorem of another module, in files with a `module` header and in ordinary
   files. The import's proof becomes `sorry` and then a proof again, each time built. After each
   build the command `ideil-engine --auto-blueprint` gives the statuses that hold now (compared one
   time with a run that has no cache), the docstring of an import is the new one, a module that does
   not import the changed ones is not read again, and the generated site is stale until it is
   generated again. Entries of another format are not used.
   This is done with IDEiL's toolchain and with 4.29.0-rc7 (skipped, named, when it is not
   installed), where the compiled file of an ordinary importer does not change.
9. **A build during the extraction** (`buildMeanwhile`, in the same lane): the data read while a
   build writes files is not used again, and calls nothing proved that rests on them.
10. **Out of date** (`outOfDate`, in the same lane): small projects, in ordinary files and in files
   with a `module` header, where the proof of `base` becomes `sorry` and the compiled files do not
   tell. No answer calls `top` proved, which rests on `base`: when only the import was built, when a
   package by path was edited and not built, when Lake's answer cannot be had, when the module of
   `base` moved into a git package, and when Lake took the compiled file from its artifact cache or
   from an unpacked build and left the earlier `.hash` beside it. A module that is gone is not in
   the data, also when a renamed module declares the same names. The root of an executable is judged
   as each other module is.
-/

namespace LeanTests.AutoBlueprint

open LeanTests.Support (Check)
open Ideil.Project Ideil.Project.AutoBlueprint
open Ideil.Project.AutoBlueprintCore (Node)

/-- elan's home (`Ideil.Rt.elanHome?`), or a folder that does not exist. -/
def elanHome : IO System.FilePath := return (← Ideil.Rt.elanHome?).getD "/nonexistent-elan"

/-! ## Lake's artifact cache -/

/-- What is in the folder of each toolchain of elan, and all that is below its folder `lake`. Lake
has its artifact cache there when `LAKE_CACHE_DIR` names no other folder. -/
def toolchainEntries : IO (Array String) := do
  let mut out := #[]
  let all := (← elanHome) / "toolchains"
  unless ← all.isDir do return out
  for t in ← all.readDir do
    if ← t.path.isDir then
      for e in ← t.path.readDir do
        out := out.push e.path.toString
        if e.fileName == "lake" && (← e.path.isDir) then
          out := out ++ (← e.path.walkDir).map (·.toString)
  return out

/-- Runs this program again with the arguments `--auto-blueprint-in DIR`, where `DIR` is Lake's
artifact cache for that process and all that it starts: a new folder, which is removed at the end.
Lean cannot set a variable of its own process, and the product starts Lake inside the program. -/
def inOwnCache : IO UInt32 := LeanTests.Support.withTempDir fun tmp => do
  let store := (tmp / "lake-cache").toString
  let child ← IO.Process.spawn {
    cmd := (← IO.appPath).toString, args := #["--auto-blueprint-in", store]
    env := #[("LAKE_CACHE_DIR", some store), ("LAKE_ARTIFACT_CACHE", none)] }
  child.wait

/-- Runs `act`, then checks that it left nothing new in the folders of the toolchains. -/
def leavesToolchains (check : Check) (act : IO Unit) : IO Unit := do
  let before ← toolchainEntries
  act
  let new := (← toolchainEntries).filter (!before.contains ·)
  check "autobp: nothing new in the folders of the toolchains" new.isEmpty s!"{new.toList.take 5}"

/-- `check` with an empty detail by default. -/
def ck (check : Check) (name : String) (ok : Bool) (detail : String := "") : IO Unit :=
  check name ok detail

/-! ## 1. Pure -/

/-- The pure checks. -/
def pure' (check : Check) : IO Unit := do
  ck check "autobp dirFor: IDEIL_AUTOBP=<dir> / off"
    (dirFor (some "/c") none (some "/h") none true == some "/c" &&
      dirFor (some "off") none (some "/h") none true == none)
  ck check "autobp dirFor: IDEIL_HOME, IDEIL_CONFIG, the macOS cache folder"
    (dirFor none none (some "/h") none true (some "/ih") ==
        some (("/ih" : System.FilePath) / "autobp") &&
      dirFor none (some "/x/config") (some "/h") none true ==
        some (("/x" : System.FilePath) / "autobp") &&
      dirFor none (some "off") (some "/h") none true == none &&
      dirFor none none (some "/h") none true ==
        some (("/h" : System.FilePath) / "Library" / "Caches" / "ideil-cad" / "autobp"))
  ck check "autobp axiom classes: the fork's four, sorry first, the standard three last"
    (AutoBlueprintCore.axiomClass ``sorryAx == "sorry" &&
      AutoBlueprintCore.axiomClass ``propext == "standard" &&
      AutoBlueprintCore.axiomClass `foo._native.native_decide.ax_1_1 == "compiler-trusted" &&
      AutoBlueprintCore.axiomClass `my_axiom == "other" &&
      AutoBlueprintCore.sortAxioms #[``propext, `x._native.d.ax_1, `my_axiom, ``sorryAx,
          ``propext] == #[``sorryAx, `my_axiom, `x._native.d.ax_1, ``propext])
  let node (n : Lean.Name) (status : String) (uses : Array Lean.Name) : AutoBlueprintCore.Node :=
    { name := n, display := n, kind := "theorem", status
      uses := uses.map fun u => { name := u, kind := "proof" } }
  let entry (m : Lean.Name) (nodes : Array AutoBlueprintCore.Node) : Entry :=
    { key := "", module := m, package := "", source := "", refs := #[]
      data := { module := m, nodes } }
  let spread := spreadSorry #[entry `M #[node `a "proved" #[`b], node `b "proved" #[`c, `d]],
    entry `N #[node `c "sorry-here" #[], node `d "proved" #[], node `e "unverified" #[`c],
      node `f "depends-on-sorry" #[], node `g "proved" #[`f]]]
  ck check "autobp rests on sorry: no declaration above a `sorry` of the data is called proved"
    (spread.flatMap (·.data.nodes.map (·.status)) == #["depends-on-sorry", "depends-on-sorry",
        "sorry-here", "proved", "unverified", "depends-on-sorry", "depends-on-sorry"] &&
      (spread[0]!.data.nodes[0]!.axioms.map (·.name)) == #[``sorryAx])
    s!"{spread.map (·.data.nodes.map (·.status))}"
  let mk (n : Lean.Name) (imports : Array Lean.Name) : Mod :=
    { file := { module := n, ilean := "", source := "", pkgDir := "", package := "" }
      package := "", imports, declared := #[], ilean := none }
  let docs := closeOver #[mk `A #[`Mathlib], mk `B #[`VersoBlueprint], mk `C #[`B],
    mk `D #[`A]] fun n => isVersoModule n
  ck check "autobp documents: a module importing Verso, and one importing such a module"
    (docs.contains `B && docs.contains `C && !docs.contains `A && !docs.contains `D &&
      isVersoModule `VersoManual.Doc && !isVersoModule `Mathlib.Data)
  let manifest := "{\"packages\":[{\"type\":\"git\",\"name\":\"mathlib\"},\
    {\"type\":\"path\",\"name\":\"Lib\",\"dir\":\"./Lib\"}]}"
  ck check "autobp path packages: only the manifest's path entries, below the root"
    (pathPackages "/r" manifest == #[{ name := "Lib", dir := ("/r" : System.FilePath) / "Lib" }])
  ck check "autobp script route: the extractor's own text with a main"
    (coreSource.startsWith "/-\nReleased under Apache 2.0" &&
      (scriptText.splitOn "def formatTag").length == 2 &&
      (scriptText.splitOn "unsafe def main").length == 2)

/-- Made-up build files of module `m` in the library folder `lib`: its `.ilean` with the direct
imports `imports`, an `.olean` that holds `h`, and an `.olean.private` that holds `priv`. Beside the
`.olean` is a `.hash` file, always the same one. A declaration is named `directImports`, as the
member read. -/
def fakeModule (lib : System.FilePath) (m : Lean.Name) (imports : Array Lean.Name) (h : String)
    (priv : Option String := none) : IO Unit := do
  let f (ext : String) := Lean.modToFilePath lib m ext
  if let some d := (f "ilean").parent then IO.FS.createDirAll d
  let is := ",".intercalate (imports.map fun i => s!"[\"{i}\",false,false,false]").toList
  IO.FS.writeFile (f "ilean") ("{\"decls\":{\"directImports\":[0,0,0,0,0,0,0,0]}," ++
    s!"\"directImports\":[{is}],\"module\":\"{m}\",\"references\":" ++ "{},\"version\":5}")
  IO.FS.writeFile (f "olean") h
  IO.FS.writeFile (f "olean.hash") "0"
  if let some p := priv then IO.FS.writeFile (f "olean.private") p

/-- The keys of the cache (`ImportKeys`), on parts given here and on made-up build files. -/
def keys (check : Check) : IO Unit := LeanTests.Support.withTempDir fun tmp => do
  -- the digests alone
  let part (t : String) (is : Array Lean.Name) : Option ImportKeys.Part := some ⟨t, is⟩
  let of (ps : List (Lean.Name × Option ImportKeys.Part)) :=
    ImportKeys.digests (Std.HashMap.ofList ps)
  let diamond (t : String) := of [(`A, part "a" #[`B, `C]), (`B, part "b" #[`D]),
    (`C, part "c" #[]), (`D, part t #[])]
  let (d1, d2) := (diamond "1", diamond "2")
  ck check "autobp keys: a change two imports away changes each importer and no other module"
    (d1.size == 4 && d2.size == 4 && d1[`A]? != d2[`A]? && d1[`B]? != d2[`B]? &&
      d1[`D]? != d2[`D]? && d1[`C]? == d2[`C]?)
  let holes := of [(`A, part "a" #[`B]), (`B, part "b" #[`Gone]), (`C, part "c" #[`N]),
    (`N, none), (`X, part "x" #[`Y]), (`Y, part "y" #[`X]), (`Z, part "z" #[`X, `Ok]),
    (`Ok, part "ok" #[])]
  ck check "autobp keys: none for an unknown import, an unknown part, a cycle, and their importers"
    (holes.toList.map (·.1) == [`Ok]) s!"{holes.toList}"
  let n := 100000
  let chain := of ((`M0, part "0" #[]) ::
    (List.range n).map fun i => (.mkSimple s!"M{i + 1}", part "" #[.mkSimple s!"M{i}"]))
  ck check "autobp keys: a chain of 100000 imports" (chain.size == n + 1)
  -- the files: a project module `Top` over `Mid`, which imports a module of a package
  let (root, tc) := (tmp / "proj", tmp / "tc")
  let lib := Ilean.libDir root
  let dep := Ilean.libDir (root / ".lake" / "packages" / "dep")
  IO.FS.createDirAll (tc / "Lean")
  IO.FS.writeFile (tc / "Init.olean") ""
  fakeModule dep `Dep.Far #[`Init] "f1"
  fakeModule dep `Dep.Near #[`Dep.Far, `Lean.Data.Json] "n1" (priv := some "p1")
  fakeModule lib `Mid #[`Dep.Near] "m1"
  fakeModule lib `Top #[`Init, `Mid] "t1"
  fakeModule lib `Side #[`Init] "s1"
  let mods := #[`Top, `Side]
  let get := ImportKeys.keys #[lib, dep] tc mods
  let k1 ← get
  let again ← get
  fakeModule dep `Dep.Far #[`Init] "f2"
  let k2 ← get
  fakeModule dep `Dep.Far #[`Init] "f1"
  ck check "autobp keys: a rebuilt module of a package changes the keys above it, and only those, \
      also when its .hash file stays"
    (k1.size == 2 && again[`Top]? == k1[`Top]? && k2.size == 2 && k2[`Top]? != k1[`Top]? &&
      k2[`Side]? == k1[`Side]?) s!"{k1.toList} {k2.toList}"
  -- each other file of an import, written again or written for the first time
  for ext in ["olean.private", "olean.server", "trace", "trace", "ilean"] do
    let f := Lean.modToFilePath dep `Dep.Near ext
    let before ← get
    let text ← try IO.FS.readFile f catch _ => pure ""
    IO.FS.writeFile f (if ext == "ilean" then text ++ " " else text ++ "2")
    let after ← get
    ck check s!"autobp keys: the .{ext} of an import is in the key"
      (after.size == 2 && after[`Top]? != before[`Top]? && after[`Side]? == before[`Side]?)
  -- a compiled file that is in Lake's artifact cache only: the build record stands for it
  let olean := Lean.modToFilePath dep `Dep.Near "olean"
  IO.FS.rename olean (tmp / "aside")
  let away ← get
  IO.FS.writeFile (Lean.modToFilePath dep `Dep.Near "trace") "another build"
  let away2 ← get
  IO.FS.rename (tmp / "aside") olean
  ck check "autobp keys: an import whose compiled file is only in the cache has the build record"
    (away.size == 2 && away2.size == 2 && away[`Top]? != away2[`Top]?)
  -- a second folder with a file of the import: no order of the folders decides
  let other := Ilean.libDir (root / ".lake" / "packages" / "other")
  fakeModule other `Dep.Near #[`Init] "o1"
  let twice := ImportKeys.keys #[lib, dep, other] tc mods
  let t1 ← twice
  fakeModule other `Dep.Near #[`Init] "o2"
  let t2 ← twice
  fakeModule dep `Dep.Far #[`Init] "f3"
  let t3 ← twice
  ck check "autobp keys: a module in two folders has the files and the imports of both"
    (t1.size == 2 && t2[`Top]? != t1[`Top]? && t3[`Top]? != t2[`Top]?)
  -- the project's own folder comes before the toolchain's
  fakeModule lib `Lean.Mine #[`Init] "1"
  fakeModule lib `Uses #[`Lean.Mine] "u"
  let uses := ImportKeys.keys #[lib, dep] tc #[`Uses]
  let u1 ← uses
  fakeModule lib `Lean.Mine #[`Init] "2"
  let u2 ← uses
  Ideil.Rt.IO.removeAll (lib / "Lean")
  ck check "autobp keys: a module of the project under a name of the toolchain is the project's"
    (u1.size == 1 && u2.size == 1 && u1[`Uses]? != u2[`Uses]?) s!"{u1.toList} {u2.toList}"
  -- what the caller adds to a module counts for its importers
  let marked (t : String) := ImportKeys.keys #[lib, dep] tc mods fun m =>
    if m == `Mid then t else ""
  let (n1, n2) := (← marked "own", ← marked "")
  ck check "autobp keys: the mark of an import is in the key of its importers"
    (n1[`Top]? != n2[`Top]? && n1[`Side]? == n2[`Side]?)
  -- many modules: read in several threads, each with its own files
  let many := (Array.range 200).map fun i => Lean.Name.mkStr `Many s!"M{i}"
  for m in many do fakeModule lib m #[`Init] "1"
  let all := ImportKeys.keys #[lib] tc many
  let a1 ← all
  fakeModule lib `Many.M150 #[`Init] "2"
  let a2 ← all
  let parts ← ImportKeys.partsOf #[lib] tc many
  let mut mixed := #[]
  for m in many do
    let state := (← ImportKeys.stateOf lib m).getD "?"
    unless ((parts.get? m).join).any (fun p => (p.text.splitOn state).length == 2) do
      mixed := mixed.push m
  ck check "autobp keys: many modules, one built again: only its own key changes"
    (a1.size == 200 && mixed.isEmpty &&
      many.all fun m => (a1[m]? == a2[m]?) == (m != `Many.M150)) s!"{mixed}"
  -- what is not known gives no key, for the importers alone
  let without (what : String) (hide : IO Unit) (put : IO Unit) : IO Unit := do
    hide
    let k ← get
    put
    ck check s!"autobp keys: none above {what}" (k.toList.map (·.1) == [`Side] && (← get).size == 2)
      s!"{k.toList}"
  let hidden (m : Lean.Name) (ext : String) :=
    let f := Lean.modToFilePath dep m ext
    without s!"an import without its {ext}" (IO.FS.rename f (tmp / "aside"))
      (IO.FS.rename (tmp / "aside") f)
  hidden `Dep.Far "olean"
  hidden `Dep.Far "ilean"
  without "an import whose .ilean is cut"
    (IO.FS.writeFile (Lean.modToFilePath dep `Dep.Far "ilean") "{\"decls\":{},\"directImp")
    (fakeModule dep `Dep.Far #[`Init] "f1")
  without "an import that no folder has" (fakeModule dep `Dep.Far #[`Nowhere.At] "f1")
    (fakeModule dep `Dep.Far #[`Init] "f1")
  without "an import whose name leads out of its folder"
    (fakeModule dep `Dep.Far #[(`Dep).str ".." |>.str "x"] "f1")
    (fakeModule dep `Dep.Far #[`Init] "f1")
  -- the file that a name with `..` would lead to
  fakeModule (dep.parent.getD "") `x #[`Init] "x"
  fakeModule dep `Dep.Far #[(`Dep).str ".." |>.str ".." |>.str "x"] "f1"
  let outside ← get
  ck check "autobp keys: a name that leads out of the folder to a file is not followed"
    (outside.toList.map (·.1) == [`Side]) s!"{outside.toList}"
  fakeModule dep `Dep.Far #[`Init] "f1"
  -- an import list whose elements have another form than IDEiL knows
  let form (is : String) : IO (Option (Array Lean.Name)) := do
    IO.FS.writeFile (tmp / "form.ilean") ("{\"decls\":{},\"directImports\":[" ++ is ++ "]}")
    Ilean.importsOf (tmp / "form.ilean")
  ck check "autobp keys: an element of another form makes the imports unknown"
    ((← form "[\"A\",false]") == some #[`A] &&
      (← ["[\"A\",false],\"B\"", "[\"A\",false],{\"module\":\"B\"}", "[\"A\",false],[1]",
        "[\"A\",false],[]", "[\"A\",false],[\"\"]"].allM fun is => return (← form is).isNone))
  -- long: more declarations than the part of the file read first
  let names := (List.range 6000).map fun i => s!"\"declaration_{i}\":[0,0,0,0,0,0,0,0]"
  let far := Lean.modToFilePath dep `Dep.Far "ilean"
  IO.FS.writeFile far ("{\"decls\":{" ++ ",".intercalate names ++
    "},\"directImports\":[[\"Init\",false,false,false],[\"Dep.Near2\",false,false,false]]}")
  ck check "autobp keys: the imports of a long .ilean file"
    ((← Ilean.importsOf far) == some #[`Init, `Dep.Near2] &&
      (← IO.FS.readFile far).utf8ByteSize > Ilean.importsProbe)
  -- the toolchain: its files, not its name
  let s1 ← ImportKeys.toolchainStamp tc
  IO.FS.writeFile (tc / "Lean" / "X.olean.private") "1"
  let s2 ← ImportKeys.toolchainStamp tc
  ck check "autobp keys: a toolchain's changed library changes its stamp; no library, no stamp"
    (s1.isSome && s2.isSome && s1 != s2 && (← ImportKeys.toolchainStamp (tmp / "none")).isNone)
  IO.FS.writeFile (tc / "Lean" / "X.olean.private") "2"
  let s3 ← ImportKeys.toolchainStamp tc
  IO.FS.writeFile (tc / "Lean" / "X.olean.private") "22"
  let s4 ← ImportKeys.toolchainStamp tc
  ck check "autobp keys: a file of the toolchain built again, of the same size or of another"
    (s2 != s3 && s3 != s4 && s2 != s4 && s4.isSome && (← ImportKeys.toolchainStamp tc) == s4)
  -- a library made of links, as a toolchain linked to a build of Lean can have
  let (made, linked) := (tmp / "made", tmp / "linked")
  IO.FS.createDirAll (made / "Lean")
  IO.FS.createDirAll linked
  IO.FS.writeFile (made / "Init.olean") "1"
  let link (a b : System.FilePath) : IO Unit := do
    discard <| IO.Process.output { cmd := "ln", args := #["-s", a.toString, b.toString] }
  link (made / "Init.olean") (linked / "Init.olean")
  let l1 ← ImportKeys.toolchainStamp linked
  IO.FS.writeFile (made / "Init.olean") "2"
  let l2 ← ImportKeys.toolchainStamp linked
  link (made / "Lean") (linked / "Lean")
  ck check "autobp keys: a linked file of the toolchain counts as its target; no stamp with a \
      linked folder"
    (l1.isSome && l2.isSome && l1 != l2 && (← ImportKeys.toolchainStamp linked).isNone)
  -- the stamp is in each key, and no key is there without it
  let b1 : Built := { start? := some "a;", parts := { (`A, some { text := "", imports := #[] }) } }
  let withStart (s? : Option String) := ({ b1 with start? := s? }).keys #[`A]
  ck check "autobp keys: the toolchain is in the key, and an unknown one gives none"
    ((withStart (some "a;"))[`A]? != (withStart (some "b;"))[`A]? && (withStart none).isEmpty)
  let toolAt (lib : System.FilePath) : IO (Option String) := do
    let p : Plan := { code := #[], documents := #[], skipped := #[], unbuilt := #[]
                      candidates := #[], searchPath := #[] }
    return (← builtOf ("t", some lib) p).start?
  let g1 ← toolAt tc
  IO.FS.writeFile (tc / "Init.olean") "again"
  ck check "autobp keys: a toolchain built again changes the start of each key"
    (g1.isSome && (← toolAt tc).isSome && g1 != (← toolAt tc))

/-- What the keys of the built project at `root` cost (`ideil-engine-test --autobp-keys ROOT`): for
each of three rounds, the time of the stamp of the toolchain and that of all the keys. The first
round opens the build files, the others only look at their state. It writes nothing. -/
def keysCost (root : System.FilePath) : IO UInt32 := do
  let root ← projectRoot root
  let p ← plan root
  let tc ← AutoBlueprint.toolchainOf (← try find? root catch _ => pure none)
  let some lib := tc.2 | IO.println s!"{tc.1} is not installed"; return 1
  for _ in [0:3] do
    let t0 ← IO.monoMsNow
    discard <| ImportKeys.toolchainStamp lib
    let t1 ← IO.monoMsNow
    let keys := (← AutoBlueprint.builtOf tc p).keys (p.code.map (·.file.module))
    let t2 ← IO.monoMsNow
    IO.println s!"{keys.size} keys in {t2 - t1} ms, of which the stamp of {tc.1} takes \
      {t1 - t0} ms"
  let parts ← ImportKeys.partsOf p.searchPath lib (p.code.map (·.file.module))
  IO.println s!"{p.code.size} modules, {parts.size} with their imports"
  return 0

/-! ## 2. The fixture -/

/-- `lake build` in `dir` with toolchain `t`'s own Lake (full path, never elan's default);
`false` when the toolchain is not installed or the build failed. -/
def build (t : String) (dir : System.FilePath) : IO Bool := do
  let lake := (← elanHome) / "toolchains" / elanDirName t / "bin" / "lake"
  unless ← lake.pathExists do return false
  let o ← IO.Process.output { cmd := lake.toString, args := #["build"], cwd := some dir }
  if o.exitCode != 0 then IO.eprintln s!"lake build ({t}) in {dir}:\n{o.stdout}\n{o.stderr}"
  return o.exitCode == 0

/-- A copy of the fixture `name` (`tests/fixtures/<name>`) in `dir` with toolchain `t`. -/
def copyFixture (dir : System.FilePath) (t : String) (name : String := "autobp") : IO Unit := do
  let o ← IO.Process.output
    { cmd := "cp", args := #["-R", s!"tests/fixtures/{name}/.", dir.toString] }
  if o.exitCode != 0 then throw (IO.userError s!"cp: {o.stderr}")
  IO.FS.writeFile (dir / "lean-toolchain") (t ++ "\n")

/-- The node named `n` in `es`. -/
def node? (es : Array Entry) (n : String) : Option Node :=
  es.findSome? fun e => e.data.nodes.find? (·.name.toString == n)

/-- The status of node `n`, `""` when there is none. -/
def statusOf (es : Array Entry) (n : String) : String := ((node? es n).map (·.status)).getD ""

/-- Whether node `n` uses `m` with edge kind `k`. -/
def uses (es : Array Entry) (n m k : String) : Bool :=
  (node? es n).any fun x => x.uses.any fun u => u.name.toString == m && u.kind == k

/-- The checks on a built copy of the fixture (see the module docstring). -/
def fixture (check : Check) : IO Unit := LeanTests.Support.withTempDir fun tmp => do
  let proj := tmp / "proj"
  IO.FS.createDirAll proj
  copyFixture proj ideilToolchain
  let built ← build ideilToolchain proj
  ck check "autobp fixture: built with IDEiL's toolchain" built
  unless built do return
  let cache := tmp / "cache"
  -- restricted mode: nothing runs
  let old ← Trust.override.get
  let empty := tmp / "trust-empty"
  IO.FS.writeFile empty ""
  Trust.override.set (some (.store (some empty)))
  let (r0, e0) ← try run proj {} (some (some cache)) finally Trust.override.set old
  ck check "autobp restricted: refused, no data, nothing written"
    (r0.refused && !r0.ok && e0.isEmpty && r0.route.isEmpty &&
      (r0.message.splitOn "Restricted mode").length == 2 && !(← cache.pathExists))
    s!"{repr r0}"
  -- trusted: through a worker
  let (s, es) ← run proj {} (some (some cache))
  ck check "autobp worker run: ok, every module read by the worker"
    (s.ok && s.route.startsWith "worker (" && s.extracted == 4 && s.cached == 0 &&
      s.unbuilt.isEmpty)
    s!"{repr s}"
  ck check "autobp counts: 19 declarations, 8 statement and 6 proof edges"
    (s.declarations == 19 && s.statementEdges == 8 && s.proofEdges == 6 && s.sorryHere == 1 &&
      s.dependsOnSorry == 1) s!"{repr s}"
  ck check "autobp skipped: the second module declaring a name, and its importer"
    (s.skipped.map (·.1) == #[`AutoBpFix.Dup2, `AutoBpFix.Dup3] &&
      (s.skipped[0]!.2.splitOn "dupName").length == 2) s!"{repr s.skipped}"
  ck check "autobp status: sorry here, depending on a sorry, an axiom, proved"
    (statusOf es "open_question" == "sorry-here" && statusOf es "uses_open" == "depends-on-sorry" &&
      statusOf es "my_axiom" == "axiom" && statusOf es "uses_axiom" == "proved" &&
      uses es "uses_open" "open_question" "proof")
  ck check "autobp axioms: the project's axiom as other, native_decide's as compiler-trusted"
    ((node? es "uses_axiom").any
        (·.axioms.any fun a => a.name == `my_axiom && a.«class» == "other") &&
      (node? es "by_native").any (·.axioms.any (·.«class» == "compiler-trusted")) &&
      (node? es "open_question").any (·.axioms.any (·.«class» == "sorry")))
  let hidden := (node? es "_private.AutoBpFix.Sorry.0.hidden").any fun n =>
    n.isPrivate && n.display == `hidden && n.signature.startsWith "hidden :"
  ck check "autobp private: a node under its private name, shown and printed as written"
    (hidden && uses es "uses_hidden" "_private.AutoBpFix.Sorry.0.hidden" "proof")
  ck check "autobp helpers: an edge reached only through an auxiliary lemma"
    (uses es "first" "two_ne" "proof" && uses es "first" "safeHead" "proof")
  ck check "autobp kinds: inductive, structure, class, instance; companions are not nodes"
    ((node? es "Tree").any (·.kind == "inductive") &&
      (node? es "Point").any (·.kind == "structure") &&
      (node? es "HasSize").any (·.kind == "class") &&
      (node? es "instHasSizeTree").any (·.kind == "instance") &&
      ["Tree.node", "Tree.rec", "Tree.casesOn", "Point.x", "Point.mk", "HasSize.size"].all
        fun n => (node? es n).isNone)
  ck check "autobp module file: bodies read, statement edges, simp attribute"
    (statusOf es "Tree.size_pos" == "proved" && uses es "Tree.size_pos" "Tree.size" "statement" &&
      (node? es "Point.origin_x").any (·.attrs.contains "simp"))
  ck check "autobp docstring and position (0-based line, UTF-16 column)"
    ((node? es "open_question").any fun n =>
      n.doc.any (·.startsWith "Not proved yet.") &&
        n.selection.any fun r => r.start.line == 3 && r.start.character == 8)
  let sorryE := es.find? (·.module == `AutoBpFix.Sorry)
  ck check "autobp uses from the .ilean file"
    (sorryE.any fun e => e.source == "AutoBpFix/Sorry.lean" &&
      e.refs.any fun r => r.name == "open_question" && r.range.start.line == 5 &&
        r.parent == some "uses_open") s!"{repr (sorryE.map (·.refs))}"
  -- the source excerpts' highlighting: what each declaration's source mentions, and the hovers
  ck check "autobp occurrences: the declaration's own name and the constants its source mentions"
    ((node? es "Tree.size_pos").any fun n =>
      n.occurrences.any (fun o => o.name == `Tree.size_pos && o.isDef) &&
        n.occurrences.any (fun o => o.name == `Tree.size && !o.isDef) &&
        n.occurrences.any (fun o => o.name == `Tree) &&
        n.occurrences.all fun o => n.range.any fun r => r.start.line ≤ o.range.start.line &&
          o.range.start.line ≤ r.end.line)
    s!"{repr ((node? es "Tree.size_pos").map (·.occurrences))}"
  let basicE := es.find? (·.module == `AutoBpFix.Basic)
  ck check "autobp hovers: each mentioned constant once, with its signature and docstring"
    (basicE.any fun e =>
      let hs := e.data.hovers
      hs.any (fun h => h.name == `Tree.size && (h.signature.splitOn "Tree → Nat").length > 1 &&
          h.doc.any (·.startsWith "The number of nodes and leaves.")) &&
        hs.any (fun h => h.name == `Nat) &&
        (hs.map (·.name.toString)).toList.eraseDups.length == hs.size)
    s!"{repr (basicE.map (·.data.hovers.map (·.name)))}"
  let pdir := projectDir cache (← ConfigDir.canonical proj.toString)
  let index ← ConfigDir.readText? (pdir / "index.json")
  ck check "autobp cache: index and module files written"
    (index.any (fun t => (t.splitOn indexTag).length == 2) &&
      (← (pdir / "modules" / "AutoBpFix.Sorry.json").pathExists))
  -- the cache: nothing starts when nothing changed
  let (s2, es2) ← run proj {} (some (some cache))
  ck check "autobp cache: a second run reads no module"
    (s2.ok && s2.route == "cache" && s2.extracted == 0 && s2.cached == 4 &&
      s2.declarations == 19 && statusOf es2 "uses_open" == "depends-on-sorry") s!"{repr s2}"
  -- a changed module is read again, the others are not
  let src := proj / "AutoBpFix" / "Sorry.lean"
  let text ← IO.FS.readFile src
  IO.FS.writeFile src (text.replace "n + 0 = n := by sorry" "n + 0 = n := by simp")
  let rebuilt ← build ideilToolchain proj
  let (s3, es3) ← run proj {} (some (some cache))
  ck check "autobp cache: the rebuilt module read again, the unchanged ones kept"
    (rebuilt && s3.ok && s3.route.startsWith "worker (" && s3.extracted ≥ 1 && s3.cached ≥ 2 &&
      statusOf es3 "open_question" == "proved" && statusOf es3 "uses_open" == "proved")
    s!"{repr s3}"
  IO.FS.writeFile (proj / "AutoBpFix" / "Later.lean") "theorem later : True := trivial\n"
  let (s4, _) ← run proj {} (some (some cache))
  ck check "autobp unbuilt: a source module without build output is reported"
    (s4.ok && s4.unbuilt == #[`AutoBpFix.Later] && s4.extracted == 0) s!"{repr s4}"
  -- the script route under the other installed toolchains
  let names := (es.foldl (fun acc e => acc ++ e.data.nodes.map (·.name.toString)) #[]).qsort (· < ·)
  for t in ["leanprover/lean4:v4.34.1", "leanprover/lean4:v4.36.0-rc2"] do
    let lake := (← elanHome) / "toolchains" / elanDirName t / "bin" / "lake"
    unless ← lake.pathExists do
      IO.println s!"skipped: autobp script route under {t} (not installed)"
      continue
    let d := tmp / s!"proj-{elanDirName t}"
    IO.FS.createDirAll d
    copyFixture d t
    let ok ← build t d
    let (st, et) ← run d {} (some none)
    let namesT := (et.foldl (fun acc e => acc ++ e.data.nodes.map (·.name.toString)) #[]).qsort
      (· < ·)
    ck check s!"autobp script route under {t}: the same declarations and statuses"
      (ok && st.ok && st.route == s!"lean --run ({t})" && namesT == names &&
        statusOf et "open_question" == "sorry-here" && uses et "first" "two_ne" "proof" &&
        (node? et "Tree.size_pos").any (·.occurrences.any (·.name == `Tree.size)))
      s!"{repr st} {namesT}"

/-! ## 3. Plugins -/

/-- The checks on a built copy of the plugin fixture (see the module docstring). -/
def plugins (check : Check) : IO Unit := LeanTests.Support.withTempDir fun tmp => do
  let proj := tmp / "plug"
  IO.FS.createDirAll proj
  copyFixture proj ideilToolchain "autobp-plugin"
  let built ← build ideilToolchain proj
  ck check "autobp plugins: the fixture built (a precompiled library)" built
  unless built do return
  let (s, es) ← run proj {} (some none)
  let shared := s.route.startsWith "worker (shared runtime, " && !s.route.endsWith " 0 plugins)"
  ck check "autobp plugins: the shared-runtime worker imports with the project's plugins"
    (s.ok && shared && (node? es "answer_pos").isSome && (node? es "answer_ne_zero").isSome &&
      uses es "answer_ne_zero" "answer_pos" "proof") s!"{repr s}"
  -- the built-in engine interprets the initialiser, which needs the library's compiled code; the
  -- engine is not a test build (it ignores `IDEIL_TRUST`), so the project is trusted in a scratch
  -- settings folder's `trust` file, where the shipped engine reads its records
  let real ← ConfigDir.canonical proj.toString
  let home := tmp / "home"
  IO.FS.createDirAll home
  IO.FS.writeFile (home / "trust") (Ideil.UI.TrustStore.add "" real)
  let exe ← Ideil.Engine.Supervised.findWorker
  let env := #[("IDEIL_WORKER_RUNTIME", some "builtin"), ("IDEIL_HOME", some home.toString),
    ("IDEIL_AUTOBP", some "off")]
  let o ← IO.Process.output
    { cmd := exe, args := #["--auto-blueprint", proj.toString, "--force"], env }
  ck check "autobp plugins: the built-in engine cannot run the initialiser (what plugins give)"
    (o.exitCode == 2 && (o.stdout.splitOn "route: worker (built-in)").length == 2 &&
      (o.stdout.splitOn "native implementation").length > 1) s!"{o.exitCode} {o.stdout}"

/-- A stand-in for the site generator: it writes a Project Stats page with a headline card per
Comparator challenge (`Comparator/<Name>/Challenge.lean`) that, when it compares (no
`--no-comparator`, no `--challenge-not-built`), shows the challenge's statement as its source states
it now and the `.hash` Lake recorded for the compiled challenge it would compare; told the
challenges were not built, that and the reason; without the comparison, the paragraph a page
without a headline shows. Its `comparator-check` refuses the single-challenge layout with the
generator's sentence and a rule line, and a folder `Comparator/Bad name` with another rule's line,
as the generator's check does. Its arguments go to `args.txt` beside it. -/
def standInGenerator (dir : System.FilePath) : IO Ideil.Project.SiteGenerator.Generator := do
  let sh := dir / "gen.sh"
  IO.FS.writeFile sh s!"#!/bin/sh
if [ \"$1\" = comparator-check ]; then
  n=0; lines=''
  if [ -e Comparator/Challenge.lean ] || [ -e comparator.json ]; then
    n=$((n+1)); lines=\"$lines
  Comparator/Challenge.lean: rule L1 (one folder per challenge): the single-challenge layout\"
  fi
  if [ -e 'Comparator/Bad name' ]; then
    n=$((n+1)); lines=\"$lines
  Comparator/Bad name: rule L3 (challenge folder names): rename Bad name\"
  fi
  [ $n -eq 0 ] && exit 0
  head=\"vbp comparator-check: the project's Comparator files do not follow the layout\"
  echo \"$head; $n problems:$lines\" >&2
  exit 1
fi
echo \"$*\" > '{dir}/args.txt'
out=''; root=''; why=''
while [ $# -gt 0 ]; do
  case \"$1\" in --output) out=\"$2\"; shift;; --root) root=\"$2\"; shift;;
    --challenge-not-built) why=\"$2\"; shift;; esac; shift
done
mkdir -p \"$out/html-multi/Project-Stats\"
echo '<html></html>' > \"$out/html-multi/index.html\"
card=''
for c in \"$root\"/Comparator/*/Challenge.lean; do
  [ -e \"$c\" ] || continue
  name=\"$(basename \"$(dirname \"$c\")\")\"
  case \"$(cat '{dir}/args.txt')\" in
  *--no-comparator*) card='<p class=\"bp_stats_headline_hint\">No headline result.</p>' ;;
  *--challenge-not-built*)
    card=\"$card<p class=\\\"bp_stats_headline_unavailable\\\" data-challenge=\\\"$name\\\">\"
    card=\"$card Not compared: The challenge module has not been built. ($why)</p>\" ;;
  *) st=\"$(grep '^theorem' \"$c\")\"
     h=\"$(cat \"$root/.lake/build/lib/lean/Comparator/$name/Challenge.olean.hash\" 2>/dev/null)\"
     card=\"$card<div class=\\\"bp_stats_theorem\\\" data-challenge=\\\"$name\\\"\"
     card=\"$card data-olean=\\\"$h\\\"><pre>$st</pre></div>\" ;;
  esac
done
echo \"<html><body>$card</body></html>\" > \"$out/html-multi/Project-Stats/index.html\"
"
  discard <| IO.Process.output { cmd := "chmod", args := #["+x", sh.toString] }
  return { cmd := sh, origin := .variable }

/-! ## 4. Statements -/

/-- The checks on a built copy of the statements fixture (see the module docstring). -/
def statements (check : Check) : IO Unit := LeanTests.Support.withTempDir fun tmp => do
  let proj := tmp / "stmt"
  IO.FS.createDirAll proj
  copyFixture proj ideilToolchain "codesite-stmt"
  let built ← build ideilToolchain proj
  ck check "statements: the fixture built" built
  unless built do return
  -- a TeX file reached through a link out of the blueprint folder is not read either
  discard <| IO.Process.output { cmd := "ln", args := #["-s", (proj / "outside.tex").toString,
    (proj / "blueprint" / "src" / "chapters" / "link.tex").toString] }
  let (s, es) ← run proj {} (some none)
  ck check "statements: extracted" s.ok s!"{repr s}"
  let g ← Ideil.Project.CodeSiteStatements.gather proj es
  let st (n : String) := g.statements.get? s!"StmtFix.{n}"
  let src (n : String) : String := ((st n).map (·.source.name)).getD "none"
  ck check "statements: the TeX blueprint wins over an attribute and a docstring"
    ((st "tex_thm").any fun x => x.source.name == "tex" && x.title == some "One and one" &&
      (x.text.splitOn "$\\R$").length == 2 && (x.text.splitOn "*everyone*").length == 2 &&
      x.proof == some "By computation.") s!"{repr (st "tex_thm")}"
  ck check "statements: an attribute's statement, title and proof win over a docstring"
    ((st "attr_def").any fun x => x.source.name == "attribute" && x.title == some "Doubling" &&
      (x.text.splitOn "$$d(x) = 2x.$$").length == 2 && x.proof == some "Immediate.")
    s!"{repr (st "attr_def")}"
  ck check "statements: a docstring with math is a statement, one without is not"
    (src "doc_thm" == "docstring" && src "plain_thm" == "none") s!"{src "plain_thm"}"
  ck check "statements: TeX outside the blueprint folder (an input, a link) is never read"
    ((st "plain_thm").isNone && !g.statements.contains "StmtFix.not_a_declaration") ""
  ck check "statements: a hostile statement's HTML is escaped, its script link dropped"
    ((st "hostile").any fun x => (x.text.splitOn "\\<script\\>").length == 2 &&
      (x.text.splitOn "javascript").length == 1 && (x.text.splitOn "\\textdollar{}").length == 2)
    s!"{repr (st "hostile")}"
  ck check "statements: the counts per source"
    (g.counts.tex == 1 && g.counts.attr == 2 && g.counts.docstring == 1 && g.counts.manifest == 0)
    s!"{repr g.counts}"
  ck check "statements: the TeX macros as KaTeX definitions"
    ((g.prelude.splitOn "\\def\\R{\\mathbb{R}}").length == 2 &&
      (g.prelude.splitOn "\\def\\twice{\\operatorname{twice}}").length == 2) g.prelude
  let data := (Ideil.Project.CodeSite.dataJson "t" s es g).compress
  ck check "statements: the generator's data has the statement and the prelude"
    ((data.splitOn "\"source\":\"tex\"").length == 2 &&
      (data.splitOn "\"texPrelude\":\"\\\\def\\\\R").length == 2) ""
  -- what the statements were read from is recorded, and an edit of a TeX statement is seen
  let content ← ConfigDir.canonical (proj / "blueprint" / "src" / "content.tex").toString
  ck check "statements: the files read are the TeX files and the Verso blueprint's manifest"
    (g.read.any (·.toString == content) &&
      g.read.any (·.fileName == some "blueprint-manifest.json") &&
      !g.read.any (·.fileName == some "outside.tex")) s!"{g.read}"
  let gen ← standInGenerator tmp
  let cache := tmp / "cache"
  let r ← CodeSite.generate proj (gen? := some gen) (cache? := some cache)
  let folder ← CodeSite.folderIn cache proj
  let fresh ← CodeSite.check proj (some folder) (gen? := some gen)
  IO.sleep 20
  let tex := proj / "blueprint" / "src" / "content.tex"
  IO.FS.writeFile tex ((← IO.FS.readFile tex) ++ "\n% edited\n")
  let stale ← CodeSite.check proj (some folder) (gen? := some gen)
  ck check "statements: a generated site is stale once a TeX statement is edited"
    (r.ok && fresh == none &&
      stale == some (.statementsChanged "content.tex"))
    s!"{repr r} {repr fresh} {repr stale}"

/-! ## 5. The Comparator challenge -/

/-- `lake build <args>` in `dir` with IDEiL's toolchain's own Lake; whether it succeeded. -/
def lakeIn (dir : System.FilePath) (args : Array String) : IO Bool := do
  let lake := (← elanHome) / "toolchains" / elanDirName ideilToolchain / "bin" / "lake"
  let o ← IO.Process.output { cmd := lake.toString, args := #["build"] ++ args, cwd := some dir }
  return o.exitCode == 0

/-- The Project Stats page of the site `r` generated (`""` when there is none). -/
def statsOf (r : CodeSite.Result) : IO String := do
  let some d := r.dir? | return ""
  try IO.FS.readFile (d / "Project-Stats" / "index.html") catch _ => return ""

/-- The checks on a built copy of the challenge fixture (see the module docstring). -/
def challenge (check : Check) : IO Unit := LeanTests.Support.withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let proj := tmp / "chal"
  IO.FS.createDirAll proj
  copyFixture proj ideilToolchain "codesite-challenge"
  let main := `Comparator.Main.Challenge
  let second := `Comparator.Second.Challenge
  let built := (← lakeIn proj #[]) && (← lakeIn proj #[main.toString, second.toString])
  ck check "challenge: the fixture and its two challenges built" built
  unless built do return
  let gen ← standInGenerator tmp
  let cache := tmp / "cache"
  let src := proj / "Comparator" / "Main" / "Challenge.lean"
  let src2 := proj / "Comparator" / "Second" / "Challenge.lean"
  let lib := proj / ".lake" / "build" / "lib" / "lean" / "Comparator"
  let hashFile := lib / "Main" / "Challenge.olean.hash"
  let hashFile2 := lib / "Second" / "Challenge.olean.hash"
  -- what is a challenge: a real folder with a challenge's name holding Challenge.lean
  IO.FS.createDirAll (proj / "Comparator" / "Bad name")
  IO.FS.writeFile (proj / "Comparator" / "Bad name" / "Challenge.lean") ""
  IO.FS.createDirAll (proj / "Comparator" / "Empty")
  let found := (← CodeSite.challengesOf proj).map (·.name)
  Ideil.Rt.IO.removeAll (proj / "Comparator" / "Bad name")
  Ideil.Rt.IO.removeAll (proj / "Comparator" / "Empty")
  ck check "challenge: the challenges are the folders Comparator/<Name>/ with a Challenge.lean"
    (found == #["Main", "Second"] && ComparatorLayout.isChallengeName "Main2" &&
      !ComparatorLayout.isChallengeName "main" && !ComparatorLayout.isChallengeName "Bad name" &&
      !ComparatorLayout.isChallengeName "Ünicode" &&
      !ComparatorLayout.isChallengeName (String.ofList (List.replicate 65 'A')) &&
      ComparatorLayout.challengeModuleOf "Main" == main &&
      ComparatorLayout.solutionModuleOf "Main" == `Comparator.Main.Solution &&
      (← CodeSite.challengeSources proj) == #[src, src2]) s!"{found}"
  -- both statements edited after the theorem's name; the default build leaves the challenges
  let h1 ← IO.FS.readFile hashFile
  let g1 ← IO.FS.readFile hashFile2
  IO.FS.writeFile src ((← IO.FS.readFile src).replace "chal_thm : 1 = 1" "chal_thm : 2 = 2")
  IO.FS.writeFile src2 ((← IO.FS.readFile src2).replace "second_thm : 2 = 2" "second_thm : 3 = 3")
  let defaultBuilt ← lakeIn proj #[]
  let h1' ← IO.FS.readFile hashFile
  let r ← CodeSite.generate proj (gen? := some gen) (cache? := some cache)
  let h2 ← IO.FS.readFile hashFile
  let g2 ← IO.FS.readFile hashFile2
  let page ← statsOf r
  let args ← (try IO.FS.readFile (tmp / "args.txt") catch _ => pure "")
  ck check "challenge: generating builds every edited challenge before the generator compares"
    (defaultBuilt && h1' == h1 && r.ok && h2 != h1 && g2 != g1 &&
      (page.splitOn s!"data-olean=\"{h2}\"").length == 2 &&
      (page.splitOn s!"data-olean=\"{g2}\"").length == 2 &&
      (page.splitOn "chal_thm : 2 = 2").length == 2 &&
      (page.splitOn "second_thm : 3 = 3").length == 2 &&
      (args.splitOn "--no-comparator").length == 1 &&
      (args.splitOn "--challenge-not-built").length == 1)
    s!"{repr r} {page} {args}"
  -- each challenge and its solution declare one theorem: the challenges are the ones left out
  let data ← IO.FS.readFile ((← CodeSite.folderIn cache proj) / "code-site.json")
  let skipped := (← AutoBlueprint.plan proj).skipped
  let why (m : Lean.Name) := (skipped.find? (·.1 == m)).map (·.2)
  ck check "challenge: of each challenge and its solution, the challenge is left out, not counted"
    (why main == some "a Comparator challenge, sorry by design: \
        Comparator.Main.Solution states its theorems" &&
      why second == some "a Comparator challenge, sorry by design: \
        Comparator.Second.Solution states its theorems" &&
      (data.splitOn "\"module\":\"Comparator.Main.Solution\"").length == 2 &&
      (data.splitOn "\"module\":\"Comparator.Second.Solution\"").length == 2 &&
      (data.splitOn "sorry-here").length == 1 && (data.splitOn "sorryAx").length == 1)
    s!"{repr skipped} {data.take 600}"
  -- the files of a challenge's earlier build left where its source no longer is (a challenge moved
  -- into its folder): not the project's code
  for ext in ["olean", "ilean"] do
    IO.FS.writeBinFile (lib / s!"Old.{ext}")
      (← IO.FS.readBinFile (lib / "Main" / s!"Challenge.{ext}"))
  let plan2 ← AutoBlueprint.plan proj
  for ext in ["olean", "ilean"] do IO.FS.removeFile (lib / s!"Old.{ext}")
  ck check "challenge: a compiled Comparator module whose source is gone is left out, named"
    (plan2.skipped.any (· == (`Comparator.Old, "a compiled Comparator module whose source file is \
        gone")) && !plan2.code.any (·.file.module == `Comparator.Old) &&
      plan2.code.any (·.file.module == `Comparator.Main.Solution)) s!"{repr plan2.skipped}"
  -- one challenge that does not build: every challenge compared, the generator holds that one
  -- to its source (its band says it was not compared), and the message names it
  IO.FS.writeFile src2
    ((← IO.FS.readFile src2).replace "second_thm : 3 = 3" "second_thm : 3 = = 3")
  let r1 ← CodeSite.generate proj (gen? := some gen) (cache? := some cache)
  let args1 ← (try IO.FS.readFile (tmp / "args.txt") catch _ => pure "")
  ck check "challenge: one challenge that does not build leaves the other compared"
    (r1.ok && (args1.splitOn "--challenge-not-built").length == 1 &&
      (args1.splitOn "--no-comparator").length == 1 &&
      (r1.message.splitOn "not built, so not compared on its band: \
        Comparator.Second.Challenge: lake build failed").length == 2 &&
      (r1.message.splitOn "Comparator.Main.Challenge:").length == 1) s!"{repr r1} {args1}"
  -- no challenge that builds: no comparison, and every band says why
  IO.FS.writeFile src ((← IO.FS.readFile src).replace "chal_thm : 2 = 2" "chal_thm : 2 = = 2")
  let r2 ← CodeSite.generate proj (gen? := some gen) (cache? := some cache)
  let page2 ← statsOf r2
  let args2 ← (try IO.FS.readFile (tmp / "args.txt") catch _ => pure "")
  ck check "challenge: when no challenge builds none is compared, and the page says why"
    (r2.ok && (r2.message.splitOn "the headline was not compared").length == 2 &&
      (args2.splitOn "--challenge-not-built Comparator.Main.Challenge: lake build failed").length
        == 2 &&
      (args2.splitOn "; Comparator.Second.Challenge: lake build failed").length == 2 &&
      (page2.splitOn "Not compared: The challenge module has not been built. \
        (Comparator.Main.Challenge: lake build failed").length == 3 &&
      (page2.splitOn "proved").length == 1) s!"{repr r2} {page2}"
  -- a generator that does not know `--challenge-not-built` is run again with `--no-comparator`
  let old := tmp / "old-gen.sh"
  IO.FS.writeFile old ("#!/bin/sh\ncase \"$*\" in *--challenge-not-built*)\n" ++
    "  echo \"unknown code-site option '--challenge-not-built'\"; exit 2 ;; esac\n" ++
    s!"exec '{gen.cmd}' \"$@\"\n")
  discard <| IO.Process.output { cmd := "chmod", args := #["+x", old.toString] }
  let r2o ← CodeSite.generate proj (gen? := some { gen with cmd := old }) (cache? := some cache)
  let args2o ← (try IO.FS.readFile (tmp / "args.txt") catch _ => pure "")
  ck check "challenge: a generator without --challenge-not-built leaves the comparison out"
    (r2o.ok && (args2o.splitOn "--no-comparator").length == 2 &&
      (r2o.message.splitOn "the headline was not compared").length == 2) s!"{repr r2o} {args2o}"
  -- the generator's data cannot be written: no generation on an earlier one's data
  let folder ← CodeSite.folderIn cache proj
  IO.FS.removeFile (folder / "code-site.json")
  IO.FS.createDirAll (folder / "code-site.json" / "x")
  let r3 ← CodeSite.generate proj (gen? := some gen) (cache? := some cache)
  ck check "challenge: a data file that cannot be written stops the generation"
    (!r3.ok && (r3.message.splitOn "could not be written").length == 2) s!"{repr r3}"
  Ideil.Rt.IO.removeAll (folder / "code-site.json")
  -- Comparator files off the layout: the generator's check stops the generation before anything
  -- is built or extracted; the single-challenge layout's message names the rule and the fork's
  -- migration command, any other names the first broken rule and how many
  -- (a failed build removed the challenge's outputs: the generation must not build it again)
  let readHash := fun (_ : Unit) => do try IO.FS.readFile hashFile catch _ => pure "absent"
  let before ← readHash ()
  IO.FS.createDirAll (proj / "Comparator" / "Bad name")
  let rb ← CodeSite.generate proj (gen? := some gen) (cache? := some cache)
  IO.FS.writeFile (proj / "Comparator" / "Challenge.lean") "theorem legacy : True := sorry\n"
  let rl ← CodeSite.generate proj (gen? := some gen) (cache? := some cache)
  IO.FS.removeFile (proj / "Comparator" / "Challenge.lean")
  Ideil.Rt.IO.removeAll (proj / "Comparator" / "Bad name")
  ck check "challenge: Comparator files off the layout stop the generation, the rule named"
    (!rb.ok && !rl.ok && (← readHash ()) == before &&
      (rb.message.splitOn "do not follow the layout (1 problem; the Build panel lists them): \
        Comparator/Bad name: rule L3").length == 2 &&
      (rl.message.splitOn "Comparator/Challenge.lean is in the single-challenge Comparator \
        layout").length == 2 &&
      (rl.message.splitOn "rule L1").length == 2 &&
      (rl.message.splitOn ComparatorLayout.migrateCommand).length == 2)
    s!"{repr rb} {repr rl}"
  -- restricted: nothing is built
  let old ← Trust.override.get
  let empty := tmp / "trust-empty"
  IO.FS.writeFile empty ""
  Trust.override.set (some (.store (some empty)))
  let rr ← try CodeSite.buildChallenge proj main finally Trust.override.set old
  ck check "challenge: in a restricted folder the challenge is not built"
    (rr matches .notBuilt `Comparator.Main.Challenge _) s!"{repr rr}"
  -- a generation killed while it holds the project's lock: the next one starts at once. The
  -- killed one is an `ideil-engine --code-site` child, which reads trust from its settings
  -- folder and runs the project's own generator: here one that never ends
  IO.FS.writeFile src ((← IO.FS.readFile src).replace "chal_thm : 2 = = 2" "chal_thm : 1 = 1")
  IO.FS.writeFile src2
    ((← IO.FS.readFile src2).replace "second_thm : 3 = = 3" "second_thm : 2 = 2")
  let bin := proj / ".lake" / "packages" / "VersoBlueprint" / ".lake" / "build" / "bin"
  IO.FS.createDirAll bin
  -- (its layout check answers at once: the generation goes on to the generator)
  IO.FS.writeFile (bin / "vbp")
    "#!/bin/sh\ncase \"$1\" in comparator-check) exit 0 ;; esac\nsleep 120\n"
  discard <| IO.Process.output { cmd := "chmod", args := #["+x", (bin / "vbp").toString] }
  let home := tmp / "kill-home"
  IO.FS.createDirAll home
  let real ← ConfigDir.canonical proj.toString
  IO.FS.writeFile (home / "trust") (Ideil.UI.TrustStore.add "" real)
  let cache2 := tmp / "cache2"
  let folder2 ← CodeSite.folderIn cache2 proj
  let exe ← Ideil.Engine.Supervised.findWorker
  let env := #[("IDEIL_HOME", some home.toString), ("IDEIL_TRUST", none),
    ("IDEIL_AUTOBP", some cache2.toString)]
  let child ← IO.Process.spawn
    { cmd := exe, args := #["--code-site", proj.toString], env
      stdin := .null, stdout := .null, stderr := .null }
  -- the killed run reaches its generator (the lock taken, the challenge built, the data written)
  let mut reached := false
  for _ in [0:1200] do
    if (← (folder2 / "code-site.json").pathExists) && (← (folder2 / CodeSite.ownerName).pathExists)
    then
      reached := true
      break
    if (← child.tryWait).isSome then break
    IO.sleep 100
  let holder ← CodeSite.ownerOf? folder2
  let kids ← Ideil.Rt.IO.descendants child.pid.toNat
  if (← child.tryWait).isNone then
    try child.kill catch _ => pure ()
  discard <| child.wait
  Ideil.Rt.IO.killAll kids
  let told ← IO.mkRef false
  let t0 ← IO.monoMsNow
  let rk ← CodeSite.generate proj (gen? := some gen) (cache? := some cache2)
    (onBusy := fun _ => do told.set true; pure false)
  let took := (← IO.monoMsNow) - t0
  ck check "challenge: a generation killed while it holds the lock leaves it free: the next starts"
    (reached && (holder.map (·.pid)) == some child.pid.toNat && rk.ok && !(← told.get) &&
      rk.busy?.isNone) s!"{reached} {repr holder} {repr rk} {took} ms"

/-! ## 6. Module docstrings, and a generator that fails -/

/-- A real generator for the checks that need one: the generator IDEiL ships, as
`scripts/generator-build.sh` left it in this checkout (`generator/.lake/build/lib`, run by this
build's launcher on IDEiL's toolchain), else the shared Rokicki project's `vbp`; `none` when neither
is built (those checks are then skipped, named). -/
def realGenerator? : IO (Option Ideil.Project.SiteGenerator.Generator) := do
  let here ← IO.currentDir
  let lib := here / "generator" / ".lake" / "build" / "lib" / Ideil.Project.SiteGenerator.libName
  let launcher := here / ".lake" / "build" / "bin" / "ideil-engine-rt"
  let runtime := (← elanHome) / "toolchains" / elanDirName ideilToolchain / "lib" / "lean"
  if (← lib.pathExists) && (← launcher.pathExists) && (← runtime.pathExists) then
    return some { cmd := launcher, pre := #[runtime.toString, lib.toString], origin := .app }
  let vbp : System.FilePath := "/tmp/rok6/.lake/packages/VersoBlueprint/.lake/build/bin/vbp"
  if ← vbp.pathExists then return some { cmd := vbp, origin := .project }
  return none

/-- The real generator's check of the Comparator layout (`realGenerator?`; skipped, named, when
none is built), on a copy of the challenge fixture moved back to the single-challenge layout: the
generation stops before anything is built, the message line names rule L1 and the fork's
migration command, and the Build panel gets the generator's own lines, which name the rule and
its migration command too; on the fixture as it is the check passes. Then the migration as
Blueprint: Migrate Comparator Layout… runs it (`CodeSite.migrateWith`): the dry run lists the
moves and changes nothing, the migration makes them, and the layout check passes after it. -/
def realLayoutCheck (check : Check) : IO Unit := LeanTests.Support.withTempDir fun tmp => do
  let some gen ← realGenerator?
    | ck check "comparator layout, real generator: SKIP (no generator built)" true
  let tmp ← IO.FS.realPath tmp
  let proj := tmp / "legacy"
  IO.FS.createDirAll proj
  copyFixture proj ideilToolchain "codesite-challenge"
  let lines ← IO.mkRef (#[] : Array String)
  let permit ← Ideil.Rt.Permit.ask .blueprint proj
  let fine ← CodeSite.layoutProblems? permit gen proj
  let c := proj / "Comparator"
  IO.FS.rename (c / "Main" / "Challenge.lean") (c / "Challenge.lean")
  IO.FS.rename (c / "Main" / "Solution.lean") (c / "Solution.lean")
  IO.FS.rename (c / "Main" / "comparator.json") (proj / "comparator.json")
  Ideil.Rt.IO.removeAll (c / "Main")
  let r ← CodeSite.generate proj (gen? := some gen) (cache? := some (tmp / "cache"))
    (onLine := fun l => lines.modify (·.push l))
  let ls ← lines.get
  let has (t : String) := ls.any fun l => (l.splitOn t).length > 1
  ck check "comparator layout, real generator: the single-challenge layout is refused with the \
      rule and the fork's migration command; the folder layout passes"
    (fine.isNone && !r.ok && (r.message.splitOn "rule L1").length == 2 &&
      (r.message.splitOn ComparatorLayout.migrateCommand).length == 2 &&
      has "rule L1 (one folder per challenge)" && has "comparator-migrate" &&
      !(← (proj / ".lake").pathExists)) s!"{repr r} {ls}"
  -- the fork's migration, as Blueprint: Migrate Comparator Layout… runs it: the dry run lists
  -- the moves and changes nothing; the migration makes them, and the layout check then passes
  let legacyFiles := #[c / "Challenge.lean", c / "Solution.lean", proj / "comparator.json"]
  let (dryOk, dry) ← CodeSite.migrateWith permit gen proj false
  let unchanged ← legacyFiles.allM (·.pathExists)
  let names (t : String) := dry.any fun l => (l.splitOn t).length > 1
  ck check "comparator migration, real generator: the dry run lists the moves and changes nothing"
    (dryOk && unchanged && names "Comparator/Main/Challenge.lean" &&
      names "Comparator/Main/Solution.lean" && !(← (c / "Main").pathExists)) s!"{dry}"
  let (applied, out) ← CodeSite.migrateWith permit gen proj true
  let moved ← #[c / "Main" / "Challenge.lean", c / "Main" / "Solution.lean",
    c / "Main" / "comparator.json"].allM (·.pathExists)
  let gone ← legacyFiles.allM fun f => return !(← f.pathExists)
  let after ← CodeSite.layoutProblems? permit gen proj
  ck check "comparator migration, real generator: the moves are made and the layout check passes"
    (applied && moved && gone && after.isNone) s!"{out} {after}"

/-- The checks on a built copy of the module docstrings fixture (see the module docstring). -/
def moduleDocs (check : Check) : IO Unit := LeanTests.Support.withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let proj := tmp / "moddoc"
  IO.FS.createDirAll proj
  copyFixture proj ideilToolchain "codesite-moddoc"
  let built ← lakeIn proj #[]
  ck check "module docs: the fixture built" built
  unless built do return
  -- a generator that fails: the message names its last output line
  let bad := tmp / "bad.sh"
  IO.FS.writeFile bad ("#!/bin/sh\necho 'reading the data'\nsleep 0.3\n" ++
    "echo 'no module in the data: X' >&2\nexit 1\n")
  discard <| IO.Process.output { cmd := "chmod", args := #["+x", bad.toString] }
  let rb ← CodeSite.generate proj (gen? := some { cmd := bad, origin := .variable })
    (cache? := some (tmp / "cache-bad"))
  ck check "module docs: a generator that fails is named with its last output line"
    (!rb.ok && (rb.message.splitOn "exited with code 1: no module in the data: X").length == 2)
    rb.message
  match ← realGenerator? with
  | none => ck check "module docs: SKIP (no generator built in this checkout or at /tmp/rok6)" true
  | some g =>
    let r ← CodeSite.generate proj (gen? := some g) (cache? := some (tmp / "cache"))
    let chapter ← match r.dir? with
      | some d => (try IO.FS.readFile (d / "ModDocFix" / "index.html") catch _ => pure "")
      | none => pure ""
    let has (t : String) := (chapter.splitOn t).length > 1
    ck check s!"module docs: HTML-like text shown as text, Verso's display math a formula ({g.cmd})"
      (r.ok && has "List&lt;Nat&gt;" && has "a&lt;b and c&gt;d" && has "&lt;br&gt;" &&
        !has "<b>bold</b>" && !has "$$<code>" && has "\\rho = \\sum")
      s!"{repr r} {chapter.length}"

/-! ## 8. Imports -/

/-- What the data says of each declaration: its name, its status and its axioms, sorted. -/
def verdicts (es : Array Entry) : Array String :=
  (es.flatMap fun e => e.data.nodes.map fun n =>
    s!"{n.display} {n.status} {n.axioms.map (·.name)}").qsort (· < ·)

/-- `ideil-engine --auto-blueprint proj` with the cache `cache` and the settings folder `home`,
which trusts the project: its exit code, what it printed, and the entries that it dumped. -/
def command (proj home cache : System.FilePath) (env : Array (String × Option String) := #[]) :
    IO (UInt32 × String × Array Entry) := do
  IO.FS.createDirAll home
  IO.FS.writeFile (home / "trust")
    (Ideil.UI.TrustStore.add "" (← ConfigDir.canonical proj.toString))
  let dump := home / "dump.json"
  let o ← IO.Process.output {
    cmd := ← Ideil.Engine.Supervised.findWorker
    args := #["--auto-blueprint", proj.toString, "--dump", dump.toString]
    env := #[("IDEIL_HOME", some home.toString), ("IDEIL_TRUST", none),
      ("IDEIL_AUTOBP", some cache.toString)] ++ env }
  let text ← try IO.FS.readFile dump catch _ => pure ""
  let es := (Lean.Json.parse text >>= Lean.fromJson?).toOption.getD #[]
  return (o.exitCode, o.stdout ++ o.stderr, es)

/-- The checks on a copy of the imports fixture built with toolchain `t` (see the module
docstring). -/
def importsWith (check : Check) (t : String) : IO Unit :=
    LeanTests.Support.withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let proj := tmp / "imp"
  IO.FS.createDirAll proj
  copyFixture proj t "autobp-imports"
  let (cache, home) := (tmp / "cache", tmp / "home")
  let folder ← CodeSite.folderIn cache proj
  let gen ← standInGenerator tmp
  let bases := #[proj / "Imports" / "Base.lean", proj / "Imports" / "PlainBase.lean"]
  let edit (rs : List (String × String)) : IO Unit := do
    for f in bases do
      IO.FS.writeFile f (rs.foldl (fun s (a, b) => s.replace a b) (← IO.FS.readFile f))
  let cached := AutoBlueprint.run proj {} (some (some cache))
  let mut first : Array String := #[]
  for (step, sorry_) in [("proved", false), ("sorry in the imports", true),
      ("proved again", false)] do
    let again := step != "proved"
    if again then
      edit [if sorry_ then ("by simp", "sorry") else (":= sorry", ":= by simp"),
        ("The first text.", "The second text.")]
    let built ← build t proj
    let stale ← CodeSite.check proj (some folder) (gen? := some gen)
    let (code, out, es) ← command proj home cache
    let above := if sorry_ then "depends-on-sorry" else "proved"
    let own := if sorry_ then "sorry-here" else "proved"
    let status (n : String) := ((es.flatMap (·.data.nodes)).find? (·.display.toString == n)).map
      (·.status)
    ck check s!"autobp imports ({t}), {step}: the status of what rests on an import"
      (built && code == 0 && ["base", "plain_base"].all (status · == some own) &&
        ["inner", "plain_top", "plain_far"].all (status · == some above) &&
        ["outer", "alone"].all (status · == some "proved")) s!"{built} {out}\n{verdicts es}"
    if sorry_ then
      let (_, forced) ← run proj { force := true } (some none)
      ck check s!"autobp imports ({t}), {step}: the statuses and axioms of a run without a cache"
        (verdicts es == verdicts forced) s!"{verdicts es}\n{verdicts forced}"
    if again then
      ck check s!"autobp imports ({t}), {step}: the module that imports nothing changed is kept"
        ((out.splitOn "(extracted 6, cached 1)").length == 2) out
      ck check s!"autobp imports ({t}), {step}: the generated site is stale, its modules named"
        (stale.any fun | .rebuilt names => (names.splitOn "Imports").length > 1 | _ => false)
        s!"{repr stale}"
    else first := verdicts es
    if step == "proved again" then
      ck check s!"autobp imports ({t}), {step}: the statuses and axioms of the first build"
        (verdicts es == first) s!"{verdicts es}\n{first}"
    let doc := if again then "The second text." else "The first text."
    ck check s!"autobp imports ({t}), {step}: the docstring of an import, as its hover shows it"
      ((es.find? (·.module == `Imports.PlainTop)).any fun e => e.data.hovers.any fun h =>
        h.name == `plain_base && h.doc.any (·.startsWith doc)) out
    let (s, _) ← cached
    let site ← CodeSite.generate proj (gen? := some gen) (cache? := some cache)
    let fresh ← CodeSite.check proj (some folder) (gen? := some gen)
    ck check s!"autobp imports ({t}), {step}: nothing changed since: no module read, a fresh site"
      (s.ok && s.route == "cache" && s.extracted == 0 && site.ok && fresh.isNone)
      s!"{repr s} {repr site} {repr fresh}"
  -- the same entries under the tag of another format, their keys left as they are
  for f in ← (folder / "modules").readDir do
    IO.FS.writeFile f.path
      ((← IO.FS.readFile f.path).replace s!"\"format\":\"{moduleTag}\"" "\"format\":\"other\"")
  let (other, _) ← cached
  ck check s!"autobp imports ({t}): entries of another format are read again"
    (other.ok && other.cached == 0 && other.extracted == 7) s!"{repr other}"

/-- `importsWith` for IDEiL's toolchain and for one whose ordinary compiled files do not say which
axioms their theorems rest on. -/
def imports (check : Check) : IO Unit := do
  for t in [ideilToolchain, "leanprover/lean4:v4.29.0-rc7"] do
    if ← ((← elanHome) / "toolchains" / elanDirName t / "bin" / "lake").pathExists then
      importsWith check t
    else IO.println s!"skipped: autobp imports under {t} (not installed)"

/-! ## 9. A build during the extraction -/

/-- A toolchain linked under elan whose `lean` first writes the compiled file of an import again, as
a build that ends during the extraction does, and then runs IDEiL's `lean`. The data read must not
be taken for current. Its `lake` is IDEiL's. -/
def buildMeanwhile (check : Check) : IO Unit := LeanTests.Support.withTempDir fun tmp => do
  let tmp ← IO.FS.realPath tmp
  let proj := tmp / "imp"
  IO.FS.createDirAll proj
  copyFixture proj ideilToolchain "autobp-imports"
  let built ← build ideilToolchain proj
  let real := (← elanHome) / "toolchains" / elanDirName ideilToolchain
  let tcs := tmp / "elan" / "toolchains"
  let linked := tcs / "linked"
  IO.FS.createDirAll (linked / "bin")
  let link (a b : System.FilePath) : IO Unit := do
    discard <| IO.Process.output { cmd := "ln", args := #["-s", a.toString, b.toString] }
  link real (tcs / elanDirName ideilToolchain)
  link (real / "lib") (linked / "lib")
  link (real / "bin" / "lake") (linked / "bin" / "lake")
  let file := Lean.modToFilePath (Ilean.libDir proj) `Imports.PlainBase "olean"
  let old ← file.metadata
  let lean := linked / "bin" / "lean"
  IO.FS.writeFile lean s!"#!/bin/sh\ncase \"$1\" in --run) cp '{file}' '{file}.new'; \
    mv -f '{file}.new' '{file}';; esac\nexec '{real / "bin" / "lean"}' \"$@\"\n"
  discard <| IO.Process.output { cmd := "chmod", args := #["+x", lean.toString] }
  IO.FS.writeFile (proj / "lean-toolchain") "linked\n"
  let env := #[("ELAN_HOME", some (tmp / "elan").toString), ("LEAN_SYSROOT", none)]
  let (code, _, es) ← command proj (tmp / "home") (tmp / "cache") env
  let written := (← file.metadata).modified != old.modified
  let key (m : Lean.Name) := ((es.find? (·.module == m)).map (·.key)).getD "no entry"
  ck check "autobp a build during the extraction: the data above the rebuilt module gets no key"
    (built && code == 0 && written &&
      [`Imports.PlainBase, `Imports.PlainTop, `Imports.PlainFar].all (key · == "") &&
      (key `Imports.Alone).startsWith moduleTag && (key `Imports.Top).startsWith moduleTag)
    s!"{built} {code} {written} {es.map fun e => (e.module, e.key)}"
  ck check "autobp a build during the extraction: nothing above the rebuilt module is proved"
    (["plain_top", "plain_far"].all (statusOf es · == "unverified")) s!"{verdicts es}"

/-! ## 10. Out of date -/

/-- The text of one more library of a lakefile. -/
def libText (name : String) (globs : Bool := true) : String :=
  s!"\n[[lean_lib]]\nname = \"{name}\"\n" ++ if globs then s!"globs = [\"{name}.+\"]\n" else ""

/-- One small project of `outOfDate`, in ordinary files or in files with a `module` header, with a
package `dep` beside it. -/
structure Small where
  /-- The project. -/
  root : System.FilePath
  /-- The package. -/
  dep : System.FilePath
  /-- Files with a `module` header. -/
  header : Bool
  /-- The variables of Lake's runs. -/
  env : Array (String × Option String) := #[]

/-- Writes the file `rel` of the folder `dir`. -/
def writeIn (dir : System.FilePath) (rel text : String) : IO Unit := do
  let f := dir / rel
  if let some d := f.parent then IO.FS.createDirAll d
  IO.FS.writeFile f text

/-- The module `rel` of `dir` with the theorem `base`, proved by `tac`. -/
def Small.base (p : Small) (dir : System.FilePath) (rel tac : String) : IO Unit :=
  writeIn dir rel ((if p.header then "module\n\npublic " else "") ++
    s!"theorem base (n : Nat) : n + 0 = n := by {tac}\n")

/-- The module `P.B` with `top`, which rests on `base` of the module `m`, and `P.C` with `fine`,
which rests on nothing. -/
def Small.top (p : Small) (m : String) : IO Unit := do
  let h := if p.header then "module\n\n" else ""
  writeIn p.root "P/B.lean" (h ++ s!"import {m}\n\ntheorem top (n : Nat) : n + 0 = n := base n\n")
  writeIn p.root "P/C.lean" (h ++ "theorem fine (a b : Nat) : a + b = b + a := Nat.add_comm a b\n")

/-- The lakefile and the toolchain of `dir`. -/
def Small.lakefile (_p : Small) (dir : System.FilePath) (name text : String)
    (settings : String := "") : IO Unit := do
  writeIn dir "lean-toolchain" (ideilToolchain ++ "\n")
  writeIn dir "lakefile.toml" (s!"name = \"{name}\"\n{settings}" ++ text)

/-- `lake <args>` in `dir`: true if it ends with 0. -/
def Small.lake (p : Small) (args : Array String) (dir? : Option System.FilePath := none) :
    IO Bool := do
  let exe := (← elanHome) / "toolchains" / elanDirName ideilToolchain / "bin" / "lake"
  let o ← IO.Process.output { cmd := exe.toString, args, cwd := some (dir?.getD p.root)
                              env := #[("GIT_ALLOW_PROTOCOL", some "file")] ++ p.env }
  if o.exitCode != 0 then IO.eprintln s!"lake {args} in {dir?.getD p.root}:\n{o.stdout}{o.stderr}"
  return o.exitCode == 0

/-- The status of `top` that `ideil-engine --auto-blueprint` gives, that of `fine`, what it printed,
and the entries. -/
def Small.ask (p : Small) : IO (String × String × String × Array Entry) := do
  let tmp := p.root.parent.getD p.root
  let (_, out, es) ← command p.root (tmp / "home") (tmp / "cache") p.env
  let status (n : String) := (((es.flatMap (·.data.nodes)).find? (·.display.toString == n)).map
    (·.status)).getD "none"
  return (status "top", status "fine", out, es)

/-- `act` on a new project in ordinary files, and on one in files with a `module` header. -/
def small (act : Small → String → IO Unit) : IO Unit := do
  for header in [false, true] do
    LeanTests.Support.withTempDir fun tmp => do
      let tmp ← IO.FS.realPath tmp
      act { root := tmp / "p", dep := tmp / "dep", header }
        (if header then "module files" else "ordinary files")

/-- The checks with a build that is older than a source (see the module docstring). `store` is
Lake's artifact cache of this process (`inOwnCache`). -/
def outOfDate (check : Check) (store : System.FilePath) : IO Unit := do
  let exe := (← elanHome) / "toolchains" / elanDirName ideilToolchain / "bin" / "lake"
  unless ← exe.pathExists do
    IO.println "skipped: autobp out of date (IDEiL's toolchain is not under elan)"
    return
  -- only the import is built again; the importer keeps the axioms of the earlier proof. A file with
  -- a `module` header keeps none, and the extraction finds the `sorry` itself
  small fun p kind => do
    let weaker := if p.header then "depends-on-sorry" else "unverified"
    p.lakefile p.root "p" (libText "P")
    p.base p.root "P/A.lean" "omega"
    p.top "P.A"
    let built ← p.lake #["build", "P"]
    let (t0, _, o0, _) ← p.ask
    p.base p.root "P/A.lean" "sorry"
    let alone ← p.lake #["build", "P.A"]
    let (t1, f1, o1, _) ← p.ask
    let (t2, _, o2, _) ← p.ask
    ck check s!"autobp out of date ({kind}): an importer that was not built is not proved, also \
        from the cache"
      (built && alone && t0 == "proved" && t1 == weaker && f1 == "proved" &&
        t2 == weaker && (o2.splitOn "route: cache").length == 2) s!"{t0} {t1} {t2}\n{o0}{o1}"
    ck check s!"autobp out of date ({kind}): the message names the module and the command"
      ((o1.splitOn "P.B (run lake build P.B)").length == 2) o1
    let whole ← p.lake #["build", "P"]
    let (t3, _, o3, _) ← p.ask
    ck check s!"autobp out of date ({kind}): built, it depends on sorry"
      (whole && t3 == "depends-on-sorry") s!"{t3}\n{o3}"
    -- edited, not built: the source of the project itself
    p.base p.root "P/A.lean" "omega"
    let (t4, f4, _, es4) ← p.ask
    ck check s!"autobp out of date ({kind}): an edit of the project that is not built"
      (t4 == "depends-on-sorry" && f4 == "proved" && statusOf es4 "base" == "sorry-here") t4
    -- a lakefile that Lake cannot read: no answer, nothing is proved
    p.lakefile p.root "p" "\nnot a lakefile\n"
    let (t5, f5, o5, _) ← p.ask
    ck check s!"autobp out of date ({kind}): without an answer of Lake nothing is proved"
      (t5 != "proved" && f5 == "unverified" &&
        (o5.splitOn "Lake did not say which modules are up to date").length == 2) s!"{f5}\n{o5}"
  -- a package by path is the user's own source, as the project is
  small fun p kind => do
    let tmp := p.root.parent.getD p.root
    p.lakefile p.dep "dep" (libText "D")
    p.lakefile p.root "p" ("\n[[require]]\nname = \"dep\"\npath = \"../dep\"\n" ++ libText "P")
    p.base p.dep "D/Base.lean" "omega"
    p.top "D.Base"
    let built ← p.lake #["build", "P"]
    let gen ← standInGenerator tmp
    let cache := tmp / "cache"
    let folder ← CodeSite.folderIn cache p.root
    let site : IO (Array String) := do
      let r ← CodeSite.generate p.root (gen? := some gen) (cache? := some cache)
      let j ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile (folder / "code-site.json")))
      let mut out := #[r.message]
      for m in (j.getObjValAs? (Array Lean.Json) "modules").toOption.getD #[] do
        for d in (m.getObjValAs? (Array Lean.Json) "declarations").toOption.getD #[] do
          out := out.push s!"{(d.getObjValAs? String "name").toOption.getD ""} \
            {(d.getObjValAs? String "status").toOption.getD ""}"
      for m in (j.getObjValAs? (Array Lean.Json) "skipped").toOption.getD #[] do
        out := out.push s!"left out {(m.getObjValAs? String "module").toOption.getD ""}"
      return out
    -- (a `module` file declares its theorems private: `_private.P.B.0.top`)
    let has (lines : Array String) (l : String) : Bool :=
      lines.any fun x => x == l || (x.startsWith "_private." && x.endsWith ("." ++ l))
    let first ← site
    let fresh ← CodeSite.check p.root (some folder) (gen? := some gen)
    p.base p.dep "D/Base.lean" "sorry"
    let edited ← CodeSite.check p.root (some folder) (gen? := some gen)
    let (t1, f1, o1, _) ← p.ask
    let second ← site
    ck check s!"autobp out of date ({kind}): a package by path edited and not built, in the data"
      (built && t1 == "unverified" && f1 == "proved" &&
        (o1.splitOn "run lake build P.B").length == 2) s!"{t1} {f1}\n{o1}"
    ck check s!"autobp out of date ({kind}): a package by path edited and not built, in the site"
      (has first "top proved" && fresh.isNone && edited == some .inputsChanged &&
        has second "top unverified" && has second "fine proved" &&
        second.contains "left out P.B" && (second[0]!.splitOn "lake build P.B").length == 2)
      s!"{first} {repr fresh} {repr edited} {second}"
    -- the edit taken back: Lake finds the build up to date, and so does the next answer
    p.base p.dep "D/Base.lean" "omega"
    let (t2, _, o2, _) ← p.ask
    ck check s!"autobp out of date ({kind}): the edit taken back" (t2 == "proved") s!"{t2}\n{o2}"
  -- the module of `base` moves into a git package; its old compiled file stays in the project
  small fun p kind => do
    let own := libText "Base" false
    p.lakefile p.root "p" (libText "P" ++ own)
    p.base p.root "Base.lean" "omega"
    p.top "Base"
    let built ← p.lake #["build", "P"]
    let (t0, _, _, _) ← p.ask
    IO.FS.removeFile (p.root / "Base.lean")
    p.lakefile p.dep "dep" own
    p.base p.dep "Base.lean" "sorry"
    let git (args : Array String) : IO String := do
      let o ← IO.Process.output { cmd := "git", args := #["-C", p.dep.toString,
        "-c", "user.name=t", "-c", "user.email=t@example.invalid", "-c", "commit.gpgsign=false"]
          ++ args }
      return o.stdout.trimAscii.toString
    for args in [#["init", "-q", "."], #["add", "-A"], #["commit", "-qm", "one"]] do
      discard <| git args
    p.lakefile p.root "p" (s!"\n[[require]]\nname = \"dep\"\ngit = \"file://{p.dep}\"\n\
      rev = \"{← git #["rev-parse", "HEAD"]}\"\n" ++ libText "P")
    let moved := (← p.lake #["update"]) && (← p.lake #["build", "P"])
    let old ← (Ilean.libDir p.root / "Base.olean").pathExists
    let (t1, _, o1, es1) ← p.ask
    ck check s!"autobp out of date ({kind}): a module that moved into a git package"
      (built && moved && old && t0 == "proved" && t1 == "depends-on-sorry" &&
        (node? es1 "base").isNone && (o1.splitOn "skipped: Base (").length == 2) s!"{t1}\n{o1}"
  -- a renamed module: the old compiled file declares the same name
  small fun p kind => do
    p.lakefile p.root "p" (libText "P")
    p.base p.root "P/A.lean" "omega"
    p.top "P.A"
    let built ← p.lake #["build", "P"]
    IO.FS.removeFile (p.root / "P" / "A.lean")
    p.base p.root "P/D.lean" "sorry"
    p.top "P.D"
    let again ← p.lake #["build", "P"]
    let (t1, _, o1, es) ← p.ask
    ck check s!"autobp out of date ({kind}): a renamed module is in the data, the old one is not"
      (built && again && t1 == "depends-on-sorry" && statusOf es "base" == "sorry-here" &&
        es.any (·.module == `P.D) && !es.any (·.module == `P.A)) s!"{t1}\n{o1}"
  -- a module that no library has any more: Lake builds its importer over the old compiled file
  small fun p kind => do
    p.lakefile p.root "p" (libText "P" ++ libText "Base" false)
    p.base p.root "Base.lean" "omega"
    p.top "Base"
    let built ← p.lake #["build", "P"]
    let (t0, _, _, _) ← p.ask
    p.lakefile p.root "p" (libText "P")
    p.base p.root "Base.lean" "sorry"
    let again ← p.lake #["build", "P"]
    let (t1, f1, o1, es1) ← p.ask
    ck check s!"autobp out of date ({kind}): an importer of a module that no library has any more"
      (built && again && t0 == "proved" && t1 == "unverified" && f1 == "proved" &&
        (node? es1 "base").isNone &&
        (o1.splitOn "a module that no library has (Base)").length == 2) s!"{t0} {t1} {f1}\n{o1}"
  -- the root of an executable: no import names it to Lake, nor what it alone imports
  small fun p kind => do
    p.lakefile p.dep "dep" (libText "D")
    writeIn p.dep "D/Extra.lean" ((if p.header then "module\n\npublic " else "") ++
      "theorem extra : 1 + 1 = 2 := rfl\n")
    p.lakefile p.root "p" ("\n[[require]]\nname = \"dep\"\npath = \"../dep\"\n" ++ libText "P" ++
      "\n[[lean_exe]]\nname = \"tool\"\nroot = \"Tool\"\n")
    p.base p.root "P/A.lean" "omega"
    p.top "P.A"
    let imp := if p.header then "module\n\nimport P.A\nimport D.Extra\n\npublic "
      else "import P.A\nimport D.Extra\n\n"
    writeIn p.root "Tool.lean" (imp ++ "theorem tool_top (n : Nat) : n + 0 = n := base n\n\n" ++
      (if p.header then "public " else "") ++ "def main : IO Unit := pure ()\n")
    let built ← p.lake #["build", "P", "Tool"]
    let (_, _, o0, es0) ← p.ask
    p.base p.root "P/A.lean" "sorry"
    let (_, _, o1, es1) ← p.ask
    ck check s!"autobp out of date ({kind}): the root of an executable"
      (built && statusOf es0 "tool_top" == "proved" && statusOf es1 "tool_top" == "unverified")
      s!"{o0}\n{o1}"
  -- Lake puts a compiled file back from its artifact cache, or unpacks one, beside an older `.hash`
  for way in ["cache", "unpack"] do
    small fun p kind => do
      let tmp := p.root.parent.getD p.root
      if ← store.pathExists then Ideil.Rt.IO.removeAll store
      let on := "enableArtifactCache = true\n"
      let settings := if way == "cache" then on else ""
      p.lakefile p.dep "dep" (libText "D") settings
      p.lakefile p.root "p" ("\n[[require]]\nname = \"dep\"\npath = \"../dep\"\n" ++ libText "P")
        settings
      p.top "D.Base"
      let mut ok := true
      if way == "cache" then
        p.base p.dep "D/Base.lean" "sorry"
        ok := ok && (← p.lake #["build", "P"])
      else
        -- the same package built elsewhere, its outputs packed
        let far := tmp / "far" / "dep"
        let other := (tmp / "far-artifacts").toString
        let there := { p with env := #[("LAKE_CACHE_DIR", some other)] }
        p.lakefile far "dep" (libText "D") on
        p.base far "D/Base.lean" "sorry"
        ok := ok && (← there.lake #["build", "D", "-o", (tmp / "map.jsonl").toString] far)
        ok := ok && (← there.lake #["cache", "stage", (tmp / "map.jsonl").toString,
          (tmp / "stage").toString] far)
      p.base p.dep "D/Base.lean" "omega"
      ok := ok && (← p.lake #["build", "P"])
      let gen ← standInGenerator tmp
      let cache := tmp / "cache"
      let folder ← CodeSite.folderIn cache p.root
      let (t0, _, o0, _) ← p.ask
      let site ← CodeSite.generate p.root (gen? := some gen) (cache? := some cache)
      let fresh ← CodeSite.check p.root (some folder) (gen? := some gen)
      p.base p.dep "D/Base.lean" "sorry"
      if way == "unpack" then
        ok := ok && (← p.lake #["cache", "unstage", (tmp / "stage").toString] p.dep)
      ok := ok && (← p.lake #["build", "P"])
      -- the sources as the site knew them, so only the compiled files can tell
      let some rec_ ← CodeSite.loadRecord folder | ok := false
      ConfigDir.writeText (folder / "site.json")
        (Lean.toJson { rec_ with inputs := ← CodeSite.inputsOf p.root }).compress |> discard
      let stale ← CodeSite.check p.root (some folder) (gen? := some gen)
      let (t1, _, o1, _) ← p.ask
      ck check s!"autobp out of date ({kind}, {way}): a compiled file that Lake put in place"
        (ok && site.ok && t0 == "proved" && t1 == "depends-on-sorry") s!"{ok} {t0} {t1}\n{o0}{o1}"
      ck check s!"autobp out of date ({kind}, {way}): the site is stale"
        (fresh.isNone && stale matches some (.rebuilt _)) s!"{repr fresh} {repr stale}"

end LeanTests.AutoBlueprint
