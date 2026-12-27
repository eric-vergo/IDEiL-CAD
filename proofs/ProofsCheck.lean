/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Lean
import ProofsCheck.Digest
import ProofsCheck.Parse
import ProofsCheck.Pins

/-!
# The proofs check

`lake exe ideil-proofs-check` (run from `proofs/`) reads the built theorems about IDEiL's code
and fails unless every one of them rests only on Lean's standard axioms and says in a docstring
what it proves. It also writes the manual's chapter "Proved properties" and the index the API
reference's pages link from. `bash scripts/proofs-check.sh` runs it after building the package;
that script is the `proofs` stage of `scripts/qa.sh`.

```
lake exe ideil-proofs-check --out DIR   check; write ProvedProperties.lean, proved.tsv and
                                        proved-subjects.tsv to DIR
lake exe ideil-proofs-check --selftest  the check on the planted faults (ProofsPlanted, built
                                        first by the script)
lake exe ideil-proofs-check --names M…  the constants the modules M… declare, one per line
                                        (the second checker's list: `ownNames`)
```

## What is checked

* The modules are every `.lean` file under `IdeilProofs/` (the library's glob, so a new file is
  checked without being listed), imported together from their `.olean` files. Before this check
  runs, the script exports every constant those modules declare (`ownNames`), with everything they
  use, with the toolchain's `leanexport`, and has con-leche check the export by the rule the
  editor's re-check uses (`ideil-engine --check-export`).
* Every declaration of those modules, auxiliary ones included, has its axioms collected as
  `#print axioms` does (`axiomsOf`, through the definitions). Only `allowedAxioms` may appear:
  `propext`, `Classical.choice`, `Quot.sound`. `sorryAx` is refused even if someone puts it on
  the list; an
  axiom declared in the package and the axiom `native_decide` declares for each use (it trusts
  the compiled code that evaluated the statement) are refused because they are not on it.
* Every source file is scanned (`scanSource`, comments and strings skipped) for what the package's
  rule bans, `example`s included, which are elaborated and dropped and so never reach the built
  environment: `sorry`, `native_decide`, `bv_decide`, the options that hide a `sorry` or skip the
  kernel, and metaprograms that add declarations past the elaborator (`refusal?`). IDEiL's own
  modules are scanned for `theorem` declarations, which belong here (`productRefusal?`).
* No theorem's statement reaches, through the definitions of any module the toolchain does not
  ship (`toolchainModules`), a constant that compiled code replaces (`replacedBy?`:
  `implemented_by` on any constant, an `opaque` included; `extern` on a constant with a body;
  `csimp`; the `_unsafe_rec` of a `partial` definition): the theorem would be about a value the
  app never runs.
* In the modules the toolchain does not ship, in the theorems' imports or in those of a program
  root (`programRoots`), compiled code is the toolchain's compilation of the declarations
  (`compiledFaults`): a `csimp` rewrite, and a declaration of the form of a `csimp` lemma, only on
  `allowedRewrites` (each with its reason, `rewriteFault?`); no `export`; an
  `implemented_by` only on `allowedReplacements` (each with its reason) or as the compiler's own
  constructor index (`compilerCtorIdx`); an `extern` only on an `opaque` whose type takes no type,
  with its C code under `c/`; a `_unsafe_rec` only in the elaborator's form; the compiler's
  tables of auxiliary recursors, `noConfusion` and projections only in the elaborator's form
  (`tableFaults`); and no attribute entry of a module for another module's declaration (each read
  from the module's own entries). No
  program root imports a test module (`testModuleFaults`).
* The state of the texture caches is guarded by construction (`guarded`, `guardFaults`). Every
  change is a value of a closed type of operations (`IdeilGui.CacheState.Op`, `OpGet`) carried
  out by an interpreter (`run`, `runGet`), and each interpreter has one theorem whose statement
  must be exactly that the view after it is the view before it or has a larger generation. The
  modules of the GUI's two builds (`guiRoots`) are each imported with the theorems, and the check
  decides exactly, on the elaborated declarations, the same rules in both; no rule trusts a tag,
  a name shape or a side table that a metaprogram can set, other than the attributes the compiler
  reads, which count as edges (`namesOf`): the state's constructor is private; the reference is
  exactly the private name of `IdeilGui.Caches.state` in its module, of type `IO.Ref State`, and
  no other constant has its user name; its initializer is exactly `IO.mkRef {}`; every declaration
  that names the reference is in its module and uses it only as a read bound to a name that only
  the listed projections take, `modify` with `run op` or `modifyGet` with `runGet op`, each
  through the standard instances of `IO`; no declaration outside the state's module, of any kind,
  names one of that module's declarations that name the state, except the type, the interpreters
  and the projections, and the starting value only in the initializer; outside it no declaration
  but the reference has a type that can hold a state, and nothing casts to or from one; the
  operations' fields are plain data; nothing that the interpreters or the starting value reach,
  nor the three `ST.Ref` functions, has a compiled replacement; nothing near the state has compiled
  code of its own, and no `unsafe` code names it; the state's module and the reference's module
  hold exactly the declarations of their closed lists (`Closed`). The C sources are scanned for
  the reference's compiled symbol.
* Before anything of IDEiL is built, `--scan` reads the sources of every module the program
  roots and the theorems import with the toolchain's own parser (`ProofsCheck.Parse`): a source
  with a form outside the closed lists there must be pinned whole by its digest, and so must a
  source that imports one which may change the parser's tables; all but the first kind are held to
  the initializer form, the C symbols and the counts (`scanFaults`, `Pins.metaFiles`,
  `Pins.metaSites`). The verdict (`--out`) imports the modules' data only: no extension is loaded
  and no initializer runs, so no code of the walked modules runs in its process.
* Not established: compiled code is not compared with a fresh compilation (Lean 4.36 does not
  reproduce it without the compiler's imported caches and order); C code is read only for the
  reference's symbol; that the `_unsafe_rec` copy of a recursive definition is its equations is
  the elaborator's promise; the arity of a `noConfusion` entry is not recomputed and the sparse
  `casesOn` table, private to Lean, is not read; the pinned files' build-time code and the
  toolchain's compiled code are trusted (the design note's trusted base).
* Every theorem written in the source has a docstring, and every module a module docstring
  opening with a `# Title`: the chapter is made of them. Which declarations are such theorems is
  decided by kind and origin (`isPublicTheorem`), not by name.

## What is written

* `ProvedProperties.lean`: the Verso source of the chapter, one section per module (its title, its
  source location, the rest of its module docstring), then per theorem its source location,
  Verso's `{docstring}` block (the statement with its docstring) and *About*: links to the API
  pages of the IDEiL modules whose definitions the statement mentions.
* `proved.tsv`: one row per theorem and IDEiL module it is about: the IDEiL module, the proofs
  module, that module's title, the theorem's last name component. `scripts/api-coverage.sh` adds
  a line from it to each such module's API page.
* `proved-subjects.tsv`: one row per theorem: its full name and the definitions its statement
  mentions, IDEiL's and this package's own (`subjectsOf`); `lake exe ideil-reach check` checks
  against the shipped programs' environments that each is run by one of them.

## Implementation notes

A theorem is *about* the IDEiL modules (under `Ideil` or `IdeilGui`) of the constants in its
statement, counting definitions only (not types, constructors or structure projections) when it
mentions any: `Buffer × Pos` in a statement about `Undo.record` does not make it a theorem about
the buffer.
-/

open Lean Meta

namespace ProofsCheck

/-- The axioms a proof may use: Lean's three standard ones. -/
def allowedAxioms : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

/-- Whether axiom `ax` is allowed by the list `allowed`; `sorryAx` never is. -/
def axiomAllowed (allowed : Array Name) (ax : Name) : Bool :=
  ax != ``sorryAx && allowed.contains ax

/-- One public theorem, as the chapter shows it. -/
structure Thm where
  /-- Its full name. -/
  name : Name
  /-- The line of its name in its module's file. -/
  line : Nat
  /-- The IDEiL modules its statement is about (see the module docstring). -/
  about : Array Name
  /-- The IDEiL definitions its statement mentions (`subjectsOf`): what the reach gate checks a
  shipped program runs (`lake exe ideil-reach check`, `manual/proved-subjects.tsv`). -/
  subjects : Array Name := #[]
  /-- Its docstring, as the source has it (Markdown). -/
  doc : String := ""
  /-- The axioms its proof rests on, collected as `#print axioms` does (`axiomsOf`), sorted. -/
  axioms : Array Name := #[]

/-- One module of theorems. -/
structure Mod where
  /-- Its name. -/
  name : Name
  /-- The title of its module docstring (its `# ` line, without the marker). -/
  title : String
  /-- The rest of its module docstring. -/
  body : String
  /-- Its public theorems, in source order. -/
  thms : Array Thm

/-- The result of checking modules: what is wrong (empty when the check passes) and the modules
as the chapter shows them. -/
structure Report where
  /-- One line per fault. -/
  faults : Array String := #[]
  /-- The checked modules. -/
  mods : Array Mod := #[]
  /-- How many declarations had their axioms collected. -/
  decls : Nat := 0
  /-- A hash of what the chapter shows (module docstrings, statements, theorem docstrings). -/
  shown : UInt64 := 7

/-! ## Finding the modules -/

/-- The module names of the `.lean` files below `dir`, named from `root` (the library's source
directory): `IdeilProofs/Core/Undo.lean` → `IdeilProofs.Core.Undo`. Sorted. -/
partial def modulesUnder (root : System.FilePath) (dir : String) : IO (Array Name) := do
  let rec walk (rel : List String) : IO (Array Name) := do
    let p := rel.foldl (· / ·) root
    let mut out := #[]
    for e in ← p.readDir do
      let md ← e.path.metadata
      if md.type == .dir then
        out := out ++ (← walk (rel ++ [e.fileName]))
      else if e.fileName.endsWith ".lean" then
        let stem := (e.fileName.dropEnd 5).toString
        out := out.push ((rel ++ [stem]).foldl Name.str .anonymous)
    return out
  unless ← (root / dir).isDir do return #[]
  return (← walk [dir]).qsort Name.lt

/-! ## Reading the source -/

/-- Why the source scan refuses a token, or `none`. The token is an identifier as Lean reads it
(its components joined by `.`) or a command word starting with `#`. Refused: the tactics the
package's rule bans (`sorry`, `native_decide` and `decide +native`, `bv_decide`), the compiler
trust that `native_decide` rests on (`ofReduceBool`, `trustCompiler`), the options that hide a
`sorry` or skip the kernel (`warn.sorry`, any `debug.` option), raw declarations that bypass the
elaborator (`addDecl` and its relatives), and the commands that run a metaprogram in the file
(`run_cmd`, `run_elab`, `run_meta`, `#eval`). The scan is what sees an `example`, which is
elaborated and then dropped, so its axioms never reach the built environment. -/
def refusal? (_sig : Char) (tok : String) : Option String :=
  let cs := tok.splitOn "."
  let last := cs.getLast!
  if tok == "sorry" then some "a sorry"
  else if last == "native_decide" || tok == "native" then
    some "native_decide (trusts compiled code)"
  else if last == "bv_decide" || last == "bv_check" then some "bv_decide (banned by the rule)"
  else if ["ofReduceBool", "ofReduceNat", "trustCompiler"].contains last then
    some s!"{last} (trusts compiled code)"
  else if tok == "warn.sorry" then some "the option warn.sorry (hides a sorry)"
  else if cs.length ≥ 2 && cs.head! == "debug" then some s!"the option {tok}"
  else if ["addDecl", "addDeclCore", "addDeclWithoutChecking", "addAndCompile"].contains last then
    some s!"{last} (a declaration added past the elaborator)"
  else if ["run_cmd", "run_elab", "run_meta", "#eval"].contains tok then
    some s!"{tok} (a metaprogram run in the file)"
  else none

/-- Why the scan of IDEiL's own modules refuses a token: a `theorem` declaration (not a
constructor named `theorem`, which follows a `|`; `sig` is the code character before the token).
Theorems about IDEiL's code live in the proofs package, where the axiom check, the kernel replay
and the chapter see them; a proof a product definition needs (a termination proof) is written
inside that definition. -/
def productRefusal? (sig : Char) (tok : String) : Option String :=
  if tok == "theorem" && sig != '|' then
    some "a theorem in a product module (theorems live in proofs/)"
  else none

/-- The rest of a nested block comment (`/- … -/`, docstrings included) after its opening, at
depth `d`, and the line reached. -/
partial def skipBlock (d : Nat) : List Char → Nat → List Char × Nat
  | [], ln => ([], ln)
  | '-' :: '/' :: r, ln => if d ≤ 1 then (r, ln) else skipBlock (d - 1) r ln
  | '/' :: '-' :: r, ln => skipBlock (d + 1) r ln
  | '\n' :: r, ln => skipBlock d r (ln + 1)
  | _ :: r, ln => skipBlock d r ln

/-- A token from the start of `cs`: an identifier (components joined by `.`, `«…»` kept) or a
`#` command word; the token and the rest. -/
partial def takeToken (cs : List Char) : String × List Char :=
  let rec go (acc : String) : List Char → String × List Char
    | '«' :: r =>
      let inner := r.takeWhile (· != '»')
      go (acc ++ String.ofList inner) ((r.dropWhile (· != '»')).drop 1)
    | '.' :: c :: r =>
      if isIdFirst c || c == '«' then go (acc.push '.') (c :: r) else (acc, '.' :: c :: r)
    | c :: r => if isIdRest c then go (acc.push c) r else (acc, c :: r)
    | [] => (acc, [])
  match cs with
  | '#' :: r => let (t, rest) := go "" r; ("#" ++ t, rest)
  | _ => go "" cs

mutual
/-- Scans code, recording refused tokens with their lines: to the end, or, inside an interpolated
string's hole (`hole = some depth`), to the `}` that closes it. `rule` says why a token is
refused, given the last character of code before it that is not white space (`sig`); `prev` is
the character just before. Comments, docstrings, string literals, character literals and name
literals (`` `n ``) are skipped, and so is an identifier's component after a dot. Returns the
rest, the line and the hits. -/
partial def scanCode (rule : Char → String → Option String) (hole : Option Nat)
    (prev sig : Char) :
    List Char → Nat → Array (Nat × String) → List Char × Nat × Array (Nat × String)
  | [], ln, acc => ([], ln, acc)
  | '\n' :: r, ln, acc => scanCode rule hole '\n' sig r (ln + 1) acc
  | '-' :: '-' :: r, ln, acc => scanCode rule hole ' ' sig (r.dropWhile (· != '\n')) ln acc
  | '/' :: '-' :: r, ln, acc =>
    let (r', ln') := skipBlock 1 r ln
    scanCode rule hole ' ' sig r' ln' acc
  | '"' :: r, ln, acc =>
    let (r', ln', acc') := scanString rule (prev == '!') r ln acc
    scanCode rule hole '"' '"' r' ln' acc'
  | '{' :: r, ln, acc => scanCode rule (hole.map (· + 1)) '{' '{' r ln acc
  | '}' :: r, ln, acc =>
    match hole with
    | some 0 => (r, ln, acc)
    | some (d + 1) => scanCode rule (some d) '}' '}' r ln acc
    | none => scanCode rule none '}' '}' r ln acc
  | '\'' :: r, ln, acc =>
    if isIdRest prev then scanCode rule hole '\'' '\'' r ln acc else
    match r with
    | '\\' :: _ :: '\'' :: r' => scanCode rule hole '\'' '\'' r' ln acc
    | _ :: '\'' :: r' => scanCode rule hole '\'' '\'' r' ln acc
    | _ => scanCode rule hole '\'' '\'' r ln acc
  | c :: r, ln, acc =>
    let word := isIdFirst c || c == '«' || (c == '#' && (r.head?.map isIdFirst).getD false)
    if word && !isIdRest prev then
      let (tok, rest) := takeToken (c :: r)
      -- a name literal or a component after a dot is skipped whole, not judged
      let judged := prev != '.' && prev != '`'
      let acc := match (if judged then rule sig tok else none) with
        | some why => acc.push (ln, why)
        | none => acc
      let last := tok.back
      scanCode rule hole last last rest ln acc
    else scanCode rule hole c (if c == ' ' || c == '\t' then sig else c) r ln acc
/-- Scans a string literal after its opening quote, to the closing quote; in an interpolated
string (`interp`), the code in each `{…}` hole is scanned. -/
partial def scanString (rule : Char → String → Option String) (interp : Bool) :
    List Char → Nat → Array (Nat × String) → List Char × Nat × Array (Nat × String)
  | [], ln, acc => ([], ln, acc)
  | '"' :: r, ln, acc => (r, ln, acc)
  | '\\' :: _ :: r, ln, acc => scanString rule interp r ln acc
  | '\n' :: r, ln, acc => scanString rule interp r (ln + 1) acc
  | '{' :: r, ln, acc =>
    if interp then
      let (r', ln', acc') := scanCode rule (some 0) '{' '{' r ln acc
      scanString rule interp r' ln' acc'
    else scanString rule interp r ln acc
  | _ :: r, ln, acc => scanString rule interp r ln acc
end

/-- The tokens of a Lean source text that `rule` refuses (`refusal?` for the proofs,
`productRefusal?` for IDEiL's own modules), as `line: why`. -/
def scanSource (rule : Char → String → Option String) (src : String) : Array String :=
  let (_, _, hits) := scanCode rule none '\n' '\n' src.toList 1 #[]
  hits.map fun (ln, why) => s!"line {ln}: {why}"

/-- What the check reads of the C side: the symbols that the objects built from `c/` define
(the `D` lines of `scripts/c-symbols.txt`, which the reach gate holds to the built objects), and
the symbols that the toolchain's runtime library exports (`nm` of its `libleanshared`, which
`scripts/proofs-check.sh` writes). -/
structure CSyms where
  /-- The symbols defined under `c/`, without the leading `_` of the object format. -/
  defined : Std.HashSet String := {}
  /-- The symbols of the toolchain's runtime, without the leading `_`. -/
  runtime : Std.HashSet String := {}
  /-- Why the lists could not be read, if they could not. -/
  missing : Array String := #[]

/-- Reads the C symbols: `record` (`scripts/c-symbols.txt`: `object`, `D` or `U`, the symbol) and
`runtime` (one symbol a line). A list that cannot be read is named in `missing`, and every
binding is then a fault. -/
def readCSyms (record runtime : System.FilePath) : IO CSyms := do
  let strip (sym : String) : String := if sym.startsWith "_" then (sym.drop 1).toString else sym
  let mut cs : CSyms := {}
  match ← (IO.FS.readFile record).toBaseIO with
  | .ok txt =>
    for l in txt.splitOn "\n" do
      match l.splitOn "\t" with
      | [_, "D", sym] =>
        cs := { cs with defined := cs.defined.insert (strip sym.trimAscii.toString) }
      | _ => pure ()
  | .error e => cs := { cs with missing := cs.missing.push s!"{record}: {e}" }
  match ← (IO.FS.readFile runtime).toBaseIO with
  | .ok txt =>
    for l in txt.splitOn "\n" do
      let sym := l.trimAscii.toString
      unless sym.isEmpty do cs := { cs with runtime := cs.runtime.insert (strip sym) }
  | .error e => cs := { cs with missing := cs.missing.push s!"{runtime}: {e}" }
  if cs.runtime.isEmpty && cs.missing.isEmpty then
    cs := { cs with missing := cs.missing.push s!"{runtime}: no symbol" }
  return cs

/-- Whether `sym` is named as the runtime and the compiled Lean code name their symbols (`lean_`,
`l_`, `lp_`, `initialize_`): never a symbol of `c/`, even before the runtime's own list is read. -/
def runtimeShaped (sym : String) : Bool :=
  ["lean_", "l_", "lp_", "initialize_", "_lean"].any (sym.startsWith ·)

/-! ## The source scan before the build

A metaprogram of a walked module runs while the modules are built, with the rights of the build,
before any check of the built declarations: it could change the checker, its inputs or the
script. So the walked modules' sources are scanned before anything of them is built
(`--scan`): each is read with the toolchain's own parser (`ProofsCheck.Parse.read`), and a
source that holds a form outside the closed lists of `ProofsCheck.Parse` must be pinned whole by
its SHA-256 (`Pins.metaFiles`): with the walked files it imports when the form may run code
while modules are built (`Parse.Need.build`), alone when it gives the file compiled code of its
own (`Parse.Need.own`). In the other sources each `initialize` is
`initialize r : T ← IO.mkRef e` with no action in `e`, each `extern` names a symbol defined under
`c/`, the `initialize`, `builtin_initialize` and `extern` forms are counted per file
(`Pins.metaSites`), and a file that imports a pinned file whose build-time code may change the
parser's tables is refused, unless its own text and each such file it imports are pinned: then its
text was read, so it does not matter that Lean may parse it in another way than the scan. The
other rules still hold for it. -/

/-- The words counted per file in `Pins.metaSites`: the commands `initialize` and
`builtin_initialize` and the attribute `extern`. -/
def countedWords : Array String := #["initialize", "builtin_initialize", "extern"]

/-- How often the counted word `w` occurs in the source read as `r`. -/
def countOf (r : Parse.Read) (w : String) : Nat :=
  if w == "initialize" then r.inits
  else if w == "builtin_initialize" then r.builtinInits
  else if w == "extern" then r.externs.size
  else 0

/-- The modules that the modules `roots` import, read from their sources' headers by Lake's own
header reader (`Lean.parseImports'`, whose imports Lake gives `lean`), each module's source being
the file `find` gives (Lake's own answer, `readLakeFiles`), without the toolchain's modules
(`tool`: those whose `.olean` is under the toolchain's library), each with its source file, and
every module's imports. A module that `find` gives no file for, or a header Lake cannot read, is
reported. -/
partial def sourceClosure (find : Name → Option System.FilePath) (roots : Array Name)
    (tool : Name → IO Bool) :
    IO (Array (Name × System.FilePath) × Std.HashMap Name (Array Name) × Array String) := do
  let mut seen : NameSet := {}
  let mut todo := roots.toList
  let mut out := #[]
  let mut imports : Std.HashMap Name (Array Name) := {}
  let mut missing := #[]
  while true do
    match todo with
    | [] => break
    | m :: rest =>
      todo := rest
      if seen.contains m then continue
      seen := seen.insert m
      if ← tool m then continue
      match find m with
      | none => missing := missing.push s!"{m}: Lake builds it from no source file it names, so \
          it is not scanned"
      | some f =>
        out := out.push (m, f)
        match ← (do Lean.parseImports' (← IO.FS.readFile f) f.toString).toBaseIO with
        | .ok h =>
          let imps := h.imports.map (·.module)
          imports := imports.insert m imps
          todo := imps.toList ++ todo
        | .error e => missing := missing.push s!"{m}: Lake cannot read its header: {e}"
  return (out, imports, missing)

/-! ### Where a walked source comes from

The scan reads each module from the file Lake builds it from: `scripts/sealed-build.sh` asks Lake
(`lake query +M:lean`, the module's source as the library that owns it resolves it) and hands the
answers over as `module<TAB>path` lines (`readLakeFiles`), with the workspace's source roots
(`lake env printenv LEAN_SRC_PATH`, one folder a line: `readRoots`). No search path is walked.
On top, `resolutionFaults` refuses what could make a search path (an editor's, a tool's) find
another file than Lake builds, or make Lake's answer depend on the file system's spelling:
* a walked module's file outside every source root, or not at `<root>/<A>/<B>.lean` for module
  `A.B`;
* a symbolic link, or a letter case other than the module name's, on the way from the source root
  to a walked file (the file's real path differs from Lake's path);
* a top-level folder or file of a walked module's name (`A` or `A.lean` for module `A.…`, spelled
  as the module) under another source root than the one Lake builds that name from (whatever it
  holds, a search path that lists that root first finds it), or spelled otherwise in that root;
* a walked module's file (`A/B.lean`) under another source root in any letter case (on a file
  system that ignores letter case, a search path finds it). A folder of a walked name in another
  letter case that holds no walked module's file is not refused: PILean's `leantex/` is one;
* in the source root Lake builds a walked top-level name from, a `.lean` file under that name
  that Lake builds for no module, or for its module from another file. -/

/-- Lake's answer for the walked modules: the lines `module<TAB>path` of `f` (`-` for a module
Lake names no file for, which is left out). -/
def readLakeFiles (f : System.FilePath) : IO (Std.HashMap Name System.FilePath) := do
  let mut out : Std.HashMap Name System.FilePath := {}
  for l in (← IO.FS.readFile f).splitOn "\n" do
    match l.splitOn "\t" with
    | [m, p] =>
      let p := p.trimAscii.toString
      unless p.isEmpty || p == "-" do out := out.insert m.toName p
    | _ => pure ()
  return out

/-- The source roots: one folder a line of `f`. -/
def readRoots (f : System.FilePath) : IO (Array System.FilePath) := do
  return ((← IO.FS.readFile f).splitOn "\n").toArray.filterMap fun l =>
    let l := l.trimAscii.toString
    if l.isEmpty then none else some l

/-- Mutations of the rules of `resolutionFaults` for the self-test: each switches one rule off,
and a plant must then pass that the real rules refuse. -/
structure ResolveMutation where
  /-- Do not compare the file's place with the module's name. -/
  noPlace : Bool := false
  /-- Do not compare the file's real path with Lake's path. -/
  noLinks : Bool := false
  /-- Do not look for a walked top-level name under another source root. -/
  noDuplicates : Bool := false
  /-- Do not look for `.lean` files Lake does not build under a walked top-level name. -/
  noStrays : Bool := false
  deriving Inhabited

/-- The module name's path below a source root: `A/B.lean` for `A.B`. -/
def modulePath (m : Name) : String :=
  "/".intercalate (m.components.map (·.toString (escape := false))) ++ ".lean"

/-- The longest of `roots` that holds `f`, or `none`. -/
def rootOf (roots : Array System.FilePath) (f : System.FilePath) : Option System.FilePath :=
  roots.foldl (init := none) fun best r =>
    if f.toString.startsWith (r.toString ++ "/") then
      match best with
      | some b => if b.toString.length ≥ r.toString.length then best else some r
      | none => some r
    else best

/-- Every `.lean` file under `r`, with its path below `r` split into components: folders whose
name starts with `.` and the other source roots `skip` are not entered, and neither is a folder
whose real path is not its path (a symbolic link, listed as a file instead so that the rules see
it). -/
partial def leanFilesUnder (r : System.FilePath) (skip : Array System.FilePath) :
    IO (Array (System.FilePath × List String)) := do
  let rec go (d : System.FilePath) (rel : List String) :
      IO (Array (System.FilePath × List String)) := do
    let mut out := #[]
    for e in ← d.readDir do
      if e.fileName.startsWith "." || skip.contains e.path then continue
      let real ← (IO.FS.realPath e.path).toBaseIO
      let isLink := match real with
        | .ok p => p != e.path
        | .error _ => true
      if ← e.path.isDir then
        if isLink then out := out.push (e.path, rel ++ [e.fileName ++ "/"])
        else out := out ++ (← go e.path (rel ++ [e.fileName]))
      else if e.fileName.endsWith ".lean" then
        out := out.push (e.path, rel ++ [(e.fileName.dropEnd 5).toString])
    return out
  if ← r.isDir then go r [] else return #[]

/-- The path under `d` whose components equal `cs` without letter case (each looked up in its
folder's listing), or `none`. -/
partial def findNoCase (d : System.FilePath) : List String → IO (Option System.FilePath)
  | [] => return some d
  | c :: rest => do
    unless ← d.isDir do return none
    for e in ← d.readDir do
      if e.fileName.toLower == c.toLower then
        if let some p ← findNoCase e.path rest then return some p
    return none

/-- The faults of where the walked sources `files` (module, Lake's file) come from, with Lake's
answers `lake` and the source roots `roots` (real paths), under mutation `mu`. See the section's
docstring. -/
def resolutionFaults (mu : ResolveMutation) (roots : Array System.FilePath)
    (lake : Std.HashMap Name System.FilePath) (files : Array (Name × System.FilePath)) :
    IO (Array String) := do
  let mut out := #[]
  -- each walked top-level name with the source root of its first walked file
  let mut tops : Std.HashMap String (String × System.FilePath) := {}
  for (m, f) in files do
    let some r := rootOf roots f
      | do out := out.push s!"{f}: the file Lake builds {m} from is outside every source root"
           continue
    if !mu.noPlace && f.toString != (r / modulePath m).toString then
      out := out.push s!"{f}: the file Lake builds {m} from is not at {modulePath m} below \
        its source root {r}"
    if !mu.noLinks then
      match ← (IO.FS.realPath f).toBaseIO with
      | .ok real =>
        if real != f then
          out := out.push s!"{f}: a symbolic link, or a letter case other than the module \
            name's, on the way from its source root (its real path is {real})"
      | .error e => out := out.push s!"{f}: cannot be read: {e}"
    let top := (m.components.headD .anonymous).toString (escape := false)
    unless tops.contains top.toLower do tops := tops.insert top.toLower (top, r)
  -- a walked top-level name under another source root (its exact spelling), and a walked
  -- module's file under another source root in any letter case
  unless mu.noDuplicates do
    for r in roots do
      unless ← r.isDir do continue
      for e in ← r.readDir do
        let key := if e.fileName.endsWith ".lean" then (e.fileName.dropEnd 5).toString
          else e.fileName
        if let some (top, home) := tops[key.toLower]? then
          if (home != r && key == top) || (home == r && key != top) then
            out := out.push s!"{e.path}: the walked name {top} (from {home}) also under the \
              source root {r}, where a search path can find it"
      for (m, f) in files do
        if rootOf roots f == some r then continue
        if let some p ← findNoCase r ((modulePath m).splitOn "/") then
          out := out.push s!"{p}: the walked module {m} (from {f}) also under the source root \
            {r} in some letter case, where a search path can find it"
  -- in the source root Lake builds a walked top-level name from, a `.lean` file under that name
  -- that Lake does not build as its module (the other roots are the rule above's)
  unless mu.noStrays do
    for r in roots do
      for (p, rel) in ← leanFilesUnder r (roots.filter (· != r)) do
        let top := (rel.headD "").toLower
        let top := if top.endsWith "/" then (top.dropEnd 1).toString else top
        let some (_, home) := tops[top]? | continue
        unless home == r do continue
        let m : Name := rel.foldl (fun n c => Name.str n c) .anonymous
        unless lake[m]? == some p do
          out := out.push s!"{p}: a source file under a walked name that Lake does not build as \
            the module {m}, where a search path can find it"
  return out

/-- The path of `f` from the repository's root (`root`), or `f` itself outside it. -/
def repoPath (root f : System.FilePath) : String :=
  let r := root.toString ++ "/"
  if f.toString.startsWith r then (f.toString.drop r.length).toString else f.toString

/-- One walked source: its module, its path from the repository's root and its text. -/
structure Src where
  /-- The module. -/
  module : Name
  /-- The path from the repository's root. -/
  path : String
  /-- The text. -/
  text : String

/-- The walked modules that `m` imports, transitively (`m` not included unless it imports
itself), through the import graph `imports` restricted to `walked`. -/
partial def walkedClosure (imports : Std.HashMap Name (Array Name)) (walked : NameSet) (m : Name) :
    Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut out := #[]
  let mut todo := ((imports.getD m #[]).filter walked.contains).toList
  while true do
    match todo with
    | [] => break
    | x :: rest =>
      todo := rest
      if seen.contains x then continue
      seen := seen.insert x
      out := out.push x
      todo := ((imports.getD x #[]).filter walked.contains).toList ++ todo
  return out

-- In ordinary sources Lean visits every import, including private ones, in header order.
-- As in `importModulesCore`, emit a module once, after its dependencies.
private partial def importPostorder (deps : Name → Array Name) (roots : Array Name) :
    Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut out := #[]
  for root in roots do
    let mut stack : List (Name × Bool) := [(root, false)]
    while true do
      match stack with
      | [] => break
      | (m, expanded) :: rest =>
        stack := rest
        if expanded then
          out := out.push m
        else if !seen.contains m then
          seen := seen.insert m
          stack := (m, true) :: rest
          for i in (deps m).reverse do
            if !seen.contains i then stack := (i, false) :: stack
  return out

/-- The walked sources in import order: every module after the walked modules it imports. -/
def importOrder (imports : Std.HashMap Name (Array Name)) (srcs : Array Src) : Array Src :=
  let byName : Std.HashMap Name Src := srcs.foldl (fun m s => m.insert s.module s) {}
  (importPostorder (imports.getD · #[]) (srcs.map (·.module))).filterMap (byName[·]?)

-- Follow each walked edge where it occurs, including when it leads back into the toolchain.
-- Only modules with no parser entries can drop out of the cache key.
private def parserOrder (pe : Parse.ParseEnv) (mu : Parse.Mutation) (walked : NameSet)
    (imports : Std.HashMap Name (Array Name)) (reads : Std.HashMap Name Parse.Read)
    (roots : Array Name) : Array (Name × Array Parse.AtomSyntax) × Array String := Id.run do
  let deps (m : Name) :=
    if walked.contains m then imports.getD m #[] else pe.imports.getD m #[]
  let mut order := #[]
  let mut missing := #[]
  for m in importPostorder deps roots do
    if walked.contains m then
      let some r := reads[m]? | do
        missing := missing.push s!"{m} has no reading for its importer"
        continue
      let atoms := r.syntaxes
      if !mu.noImportedSyntax && !atoms.isEmpty then order := order.push (m, atoms)
    else if let some i := pe.index[m]? then
      unless pe.entries[i]!.isEmpty do order := order.push (m, #[])
    else
      missing := missing.push s!"{m} is neither walked nor the toolchain's"
  return (order, missing)

/-- Reads every walked source of `srcs` (`Parse.read`, with mutation `mu`) in import order, each
with the toolchain's parser tables of its import closure (`Parse.ParseEnv.envFor`, one per
ordered sequence of entries) and the atom-only syntax of the walked files it imports. Returns
each module's reading. A module that `srcs` import but that is neither walked nor in `pe` is
reported. The one module-system source also requires its whole-source pin, canonical name and
location and exact graph of toolchain imports before parsing with its own tables. -/
def readAll (pe : Parse.ParseEnv) (mu : Parse.Mutation) (srcs : Array Src)
    (imports : Std.HashMap Name (Array Name)) (pins : Array (String × String)) :
    IO (Std.HashMap Name Parse.Read × Array String) := do
  let walked : NameSet := srcs.foldl (·.insert ·.module) {}
  let mut reads : Std.HashMap Name Parse.Read := {}
  let mut missing := #[]
  for s in importOrder imports srcs do
    if s.module == `CadEntry.Driver || s.path == "CadEntry/Driver.lean" then
      unless s.module == `CadEntry.Driver && s.path == "CadEntry/Driver.lean" &&
          (pins.filter (·.1 == s.path)) == #[(s.path, Digest.sha256 s.text.toUTF8)] do
        missing := missing.push s!"{s.path}: expected the uniquely pinned Lake driver"
        continue
      let graph := imports.getD s.module #[]
      unless graph == Parse.driverImports.map (·.module) &&
          graph.all (fun m => !walked.contains m && pe.index.contains m) do
        missing := missing.push s!"{s.path}: unexpected Lake driver imports"
        continue
      let (env, scopedEs) ← pe.driverTables
      let r ← Parse.read mu env scopedEs s.path s.text (driver := true)
      if r.openSyntax || !r.syntaxes.isEmpty then
        missing := missing.push s!"{s.path}: unexpected syntax in the Lake driver"
      reads := reads.insert s.module r
      continue
    let roots := imports.getD s.module #[]
    let (order, errors) := parserOrder pe mu walked imports reads roots
    for e in errors do missing := missing.push s!"{s.path}: {e}"
    let (env, scopedEs) ← pe.envFor order
    let r ← Parse.read mu env scopedEs s.path s.text (imports? := some roots)
    reads := reads.insert s.module r
  return (reads, missing.toList.eraseDups.toArray)

/-- The start of the reason in `scanVerdict` for a file that is pinned only because it imports a
file that may change the parser's tables. -/
def readWhole : String := "read whole: "

/-- The verdict of the source scan on the walked sources `srcs` with their import graph
`imports` (`readAll`, mutation `mu`), against the pins `files` (path, SHA-256: the files pinned
whole) and `sites` (path, word, count: `countedWords` per file) and the C symbols `cs`: the
faults, and every pinned file with why it is pinned. See the section's docstring. -/
def scanVerdict (pe : Parse.ParseEnv) (mu : Parse.Mutation) (srcs : Array Src)
    (imports : Std.HashMap Name (Array Name)) (files : Array (String × String))
    (sites : Array (String × String × Nat)) (cs : CSyms) :
    IO (Array String × Array (Src × String)) := do
  let (reads, missing) ← readAll pe mu srcs imports files
  let walked : NameSet := srcs.foldl (·.insert ·.module) {}
  let byName : Std.HashMap Name Src := srcs.foldl (fun m s => m.insert s.module s) {}
  let mut out := missing
  -- the files pinned with their imports, and why
  let mut why : Std.HashMap Name String := {}
  for s in srcs do
    let r := reads.getD s.module {}
    if let some u := r.uses.find? (·.need == .build) then
      why := why.insert s.module s!"code that may run while modules are built: line {u.line}: \
        {u.what}"
  for s in srcs do
    -- Importers can run the command and its initializer. Review their entire closure.
    let plugin := #[`CadView, `CadStartup].contains s.module
    if plugin then why := why.insert s.module "the compiler plugin"
    if plugin || (reads.getD s.module {}).uses.any (·.need == .build) then
      for i in walkedClosure imports walked s.module do
        unless why.contains i do why := why.insert i s!"imported by {s.path}, which holds code \
          that may run while modules are built"
  for s in srcs do
    let r := reads.getD s.module {}
    if !why.contains s.module then
      if let some u := r.uses.find? (·.need == .own) then
        why := why.insert s.module s!"compiled code of its own: line {u.line}: {u.what}"
  -- the files whose text has the digest that is pinned for their path
  let mut whole : NameSet := {}
  for s in srcs do
    if let some (_, want) := files.find? (·.1 == s.path) then
      if want == Digest.sha256 s.text.toUTF8 then whole := whole.insert s.module
  -- the files that import one that may change the parser's tables
  let mut importers : NameSet := {}
  let pathOf (m : Name) : String := (byName[m]?.map (·.path)).getD m.toString
  let mut pinned := #[]
  -- a file pinned for what it holds is reported before the files pinned because it imports them
  let mut later := #[]
  for s in srcs do
    let r := reads.getD s.module {}
    for f in r.faults do out := out.push s!"{s.path}: {f}"
    if let some w := why[s.module]? then
      pinned := pinned.push (s, w)
      let d := Digest.sha256 s.text.toUTF8
      let line? := match files.find? (·.1 == s.path) with
        | some (_, want) =>
          if want == d then none
          else some s!"{s.path}: must be pinned whole ({w}), and its text is not the one \
            pinned (ProofsCheck.Pins.metaFiles): change the pin deliberately"
        | none => some s!"{s.path}: must be pinned whole ({w}), and is not pinned \
            (ProofsCheck.Pins.metaFiles)"
      if let some l := line? then
        if w.startsWith "imported by" then later := later.push l else out := out.push l
      continue
    let opens := (walkedClosure imports walked s.module).filter (reads.getD · {} |>.openSyntax)
    unless opens.isEmpty do
      importers := importers.insert s.module
      let unread := opens.filter (!whole.contains ·)
      if whole.contains s.module && unread.isEmpty then
        pinned := pinned.push (s, s!"{readWhole}imports {pathOf opens[0]!}, whose code that runs \
          while modules are built may change how this file parses")
      else
        let state := if whole.contains s.module then
            s!"is pinned, but {pathOf unread[0]!} is not pinned whole by its text"
          else if files.any (·.1 == s.path) then "its text is not the one pinned"
          else "is not pinned"
        for p in opens do
          out := out.push s!"{s.path}: imports {pathOf p}, whose code that runs while modules are \
            built may change how this file parses, and {state} (ProofsCheck.Pins.metaFiles)"
    for w in countedWords do
      let n := countOf r w
      let want := ((sites.find? fun (p, x, _) => p == s.path && x == w).map (·.2.2)).getD 0
      unless n == want do
        out := out.push s!"{s.path}: `{w}` {n} times, the closed list says {want} \
          (ProofsCheck.Pins.metaSites)"
    for (ln, msg) in r.initFaults do out := out.push s!"{s.path}: line {ln}: {msg}"
    for (ln, syms) in r.externs do
      for sym? in syms do
        match sym? with
        | some sym =>
          if runtimeShaped sym || cs.runtime.contains sym || !cs.defined.contains sym then
            out := out.push s!"{s.path}: line {ln}: an extern bound to `{sym}`, which no object \
              built from c/ defines, or a symbol of the runtime"
        | none =>
          out := out.push s!"{s.path}: line {ln}: an extern with inline C code or no symbol"
  for (p, _) in files do
    match srcs.find? (·.path == p) with
    | none => out := out.push s!"{p}: pinned (ProofsCheck.Pins.metaFiles) but not scanned (stale)"
    | some s =>
      unless why.contains s.module || importers.contains s.module do
        out := out.push s!"{p}: pinned (ProofsCheck.Pins.metaFiles) but holds nothing that \
          needs a pin (stale)"
  return (out ++ later, pinned)

/-- The toolchain modules that the walked modules of `srcs` import directly. -/
def toolImports (srcs : Array Src) (imports : Std.HashMap Name (Array Name)) : Array Name :=
  let walked : NameSet := srcs.foldl (·.insert ·.module) {}
  let all := srcs.foldl (fun acc s => acc ++ (imports.getD s.module #[])) #[]
  (all.filter (!walked.contains ·)).toList.eraseDups.toArray

/-- Reads the sources `files` (module, file) as `Src`, with paths from `root`; a file that is not
valid UTF-8 (which Lake refuses to read) is reported. -/
def loadSrcs (root : System.FilePath) (files : Array (Name × System.FilePath)) :
    IO (Array Src × Array String) := do
  let mut out := #[]
  let mut bad := #[]
  for (m, f) in files do
    match ← (IO.FS.readFile f).toBaseIO with
    | .ok t => out := out.push { module := m, path := repoPath root f, text := t }
    | .error e => bad := bad.push s!"{repoPath root f}: cannot be read as text: {e}"
  return (out, bad)

/-- The faults of the source scan before the build (see the section's docstring) for the sources
`files` (module, file) and the import graph `imports` of their modules, `root` the repository
root, `cs` the C symbols, against the pins of `ProofsCheck.Pins`. -/
def scanFaults (root : System.FilePath) (files : Array (Name × System.FilePath))
    (imports : Std.HashMap Name (Array Name)) (cs : CSyms) : IO (Array String) := do
  let (srcs, bad) ← loadSrcs root files
  let pe ← Parse.ParseEnv.load (toolImports srcs imports)
  let (faults, _) ← scanVerdict pe {} srcs imports Pins.metaFiles Pins.metaSites cs
  return bad ++ faults

/-- Whether the module `m` is the toolchain's: its `.olean` is found under the toolchain's
library. -/
def isToolchainModule (m : Name) : IO Bool := do
  let lib := ((← findSysroot) / "lib" / "lean").toString
  match ← (findOLean m).toBaseIO with
  | .ok p => return p.toString.startsWith (lib ++ "/") && (← p.pathExists)
  | .error _ => return false

/-- `--scan --lake-files MAP --source-roots ROOTS ROOT…`: the source scan before the build over
the modules that the roots import, each read from the file Lake builds it from (`MAP`, see
`readLakeFiles`; `ROOTS`, see `readRoots`; run from `proofs/` with the search path of `lake env`
for the toolchain's modules), with the rules of `resolutionFaults`, printing each fault, the pins
as the sources have them (`--scan --print`), and the verdict. Exit 0 when nothing is refused. -/
def scanMain (roots : Array Name) (lakeFiles srcRoots : System.FilePath) (cs : CSyms)
    (print : Bool) : IO UInt32 := do
  let lake ← readLakeFiles lakeFiles
  let dirs ← readRoots srcRoots
  let (files, imports, missing) ← sourceClosure (lake[·]?) roots isToolchainModule
  let resolution ← resolutionFaults {} dirs lake files
  let root ← IO.FS.realPath ".."
  let (srcs, bad) ← loadSrcs root files
  let pe ← Parse.ParseEnv.load (toolImports srcs imports)
  let (faults, pinned) ← scanVerdict pe {} srcs imports Pins.metaFiles Pins.metaSites cs
  let faults := missing ++ resolution ++ bad ++ faults
  if print then
    let q (s : String) : String := (repr s).pretty
    let (reads, _) ← readAll pe {} srcs imports Pins.metaFiles
    IO.println "def metaFiles / metaSites as the sources have them:"
    for (s, w) in pinned do
      IO.println s!"  entry ({q s.path}, {q (Digest.sha256 s.text.toUTF8)}),  -- {w}"
    for s in srcs do
      if pinned.any fun (p, w) => p.module == s.module && !w.startsWith readWhole then continue
      for w in countedWords do
        let n := countOf (reads.getD s.module {}) w
        if n > 0 then IO.println s!"  ({q s.path}, {q w}, {n}),"
  for f in faults do IO.println s!"FAIL {f}"
  let read := pinned.filter (·.2.startsWith readWhole)
  IO.println s!"proofs scan: {files.size} source files of the walked modules, read with the \
    toolchain's parser; {pinned.size} pinned whole, {read.size} of them only for what they \
    import; {faults.size} faults"
  return if faults.isEmpty then 0 else 1

/-! ## Reading the environment -/

/-- Whether `n` is a declaration the chapter shows: a theorem written in the source, decided by its
kind and origin rather than by its name. It is a theorem (`thmInfo`), not private, not an instance
(the style guide asks no docstring of instances, Prop-valued ones included), not the projection
of a Prop-valued structure field (documented as the field), and it has
declaration ranges of its own, which the elaborator records only for a declaration written in the
source: a lemma Lean generates (an equation or a match lemma, a nested proof abstracted as
`proof_1`, a function's `induct` principle, a `congr_simp` lemma) has none. Lean's
`Name.isInternalDetail` and `isReservedName` are kept as a second filter; both match the generated
forms exactly (`eq_1`, `proof_2`), so a source theorem named `eq_two` or `proof_of_le` is still
listed. -/
def isPublicTheorem (env : Environment) (insts : NameSet) (n : Name) : IO Bool := do
  match env.find? n with
  | some (.thmInfo _) =>
    if isPrivateName n || n.isInternalDetail || isReservedName env n ||
        insts.contains n || env.isProjectionFn n then
      return false
    let ctx : Core.Context := { fileName := "<proofs>", fileMap := default }
    let (rng, _) ← (findDeclarationRangesCore? n : CoreM _).toIO ctx { env }
    return rng.isSome
  | _ => return false

/-- The instances of `env`, read from each module's own entries of the instance extension, which
an import that loads no extension leaves in the module data (`Meta.isInstanceCore` reads the
extension's state, which only an import that runs the extensions' import functions builds). -/
def instanceNames (env : Environment) : NameSet :=
  (List.range env.header.moduleNames.size).foldl (init := {}) fun acc i =>
    (Meta.instanceExtension.ext.getModuleEntries env i).foldl (init := acc) fun acc e =>
      let ie := match e with
        | .global ie => ie
        | .scoped _ ie => ie
      match ie.globalName? with
      | some n => acc.insert n
      | none => acc

/-- Whether module `m` is IDEiL's own and has an API page (the GUI's executable root has none). -/
def isIdeilModule (m : Name) : Bool :=
  (m.getRoot == `Ideil || m.getRoot == `IdeilGui) && m != `IdeilGui.Main

/-- Whether constant `c` counts as a type when deciding what a statement is about: a type, a
constructor, a recursor or a structure projection. -/
def isTypeLike (env : Environment) (c : Name) : Bool :=
  match env.find? c with
  | some (.inductInfo _) | some (.ctorInfo _) | some (.recInfo _) => true
  | some _ => env.isProjectionFn c
  | none => false

/-- The IDEiL modules a statement is about (see the module docstring). -/
def aboutModules (env : Environment) (type : Expr) : Array Name :=
  let consts := type.getUsedConstants.filter fun c =>
    match env.getModuleIdxFor? c with
    | some i => isIdeilModule (env.header.moduleNames[i.toNat]!)
    | none => false
  let defs := consts.filter (!isTypeLike env ·)
  let pick := if defs.isEmpty then consts else defs
  let mods := pick.filterMap fun c =>
    (env.getModuleIdxFor? c).map fun i => env.header.moduleNames[i.toNat]!
  (mods.foldl (fun acc m => if acc.contains m then acc else acc.push m) #[]).qsort Name.lt

/-- Whether module `m` belongs to this proofs package (`IdeilProofs`): a definition made there and
named in a statement is a copy or a specification, never what a shipped program runs. -/
def isProofsModule (m : Name) : Bool := m.getRoot == `IdeilProofs

/-- The definitions a statement mentions: the constants in it of IDEiL's modules, and of this
package's own (`isProofsModule`), that are neither type-like (`isTypeLike`) nor instances (an
instance in a statement decides its `=` or `if`, it is not what the statement is about), sorted.
A definition of this package is listed so that the reach gate (`lake exe ideil-reach check`)
finds it run by no shipped program: such a statement passes only when the definition is a
specification named with its reason (`LeanTests/Reach/Allow.lean`, `specificationDefs`), so a
theorem about a copy of a product function made here never passes silently. -/
def subjectsOf (env : Environment) (insts : NameSet) (type : Expr) : Array Name :=
  let consts := type.getUsedConstants.filter fun c =>
    match env.getModuleIdxFor? c with
    | some i =>
      let m := env.header.moduleNames[i.toNat]!
      -- (a matcher Lean made for a `match` in a statement is the statement's own, not a subject)
      (isIdeilModule m || (isProofsModule m && !c.isInternalDetail)) && !isTypeLike env c &&
        !insts.contains c
    | none => false
  (consts.foldl (fun acc c => if acc.contains c then acc else acc.push c) #[]).qsort Name.lt

/-- `t` without its leading `∀` binders, read syntactically (no reduction). -/
def conclusion : Expr → Expr
  | .forallE _ _ b _ => conclusion b
  | .mdata _ e => conclusion e
  | e => e

/-- The types of the leading binders of `t`, read syntactically: the fields of a constructor's
type after its parameters. -/
def binderTypes : Expr → Array Expr
  | .forallE _ d b _ => #[d] ++ binderTypes b
  | .mdata _ e => binderTypes e
  | _ => #[]

/-- `t` with each leading `∀` binder made a `fun` binder, around `body`: the value of a function
of type `t` whose body is `body`. -/
def lambdasOver : Expr → Expr → Expr
  | .forallE n d b bi, body => .lam n d (lambdasOver b body) bi
  | _, body => body

/-- The number of leading `∀` binders of `t`, read syntactically. -/
def arity : Expr → Nat
  | .forallE _ _ b _ => arity b + 1
  | _ => 0

/-- Whether `impl` is the compiled code Lean generates for `c` when `c` is the constructor index
`T.ctorIdx` of an inductive type `T` (`Lean.mkCtorIdx`), decided from the declarations alone: `T`,
`c` and `impl` are declared in one module, `impl` is `T.ctorIdx._impl`, an unsafe definition of
the type of `c`, and its value is exactly `fun xs x => getObjTagNat (T xs) x` over the binders of
that type (the parameters and indices of `T`, then the value), which reads the tag of the value's
object. That is the compiler's own representation of constructors, trusted as its compilation of
`T.casesOn` is, so a theorem that reaches `T.ctorIdx` is about what runs. -/
def compilerCtorIdx (env : Environment) (c impl : Name) : Bool :=
  match c, env.find? c.getPrefix, env.find? c, env.find? impl with
  | .str t "ctorIdx", some (.inductInfo ii), some (.defnInfo d), some (.defnInfo i) =>
    let k := ii.numParams + ii.numIndices
    let us := ii.levelParams.map mkLevelParam
    let ind := mkAppN (mkConst t us) ((List.range k).reverse.map (Expr.bvar ·.succ)).toArray
    let body (l : Level) := mkApp2 (mkConst ``getObjTagNat [l]) ind (.bvar 0)
    let mods := [t, c, impl].map env.getModuleIdxFor?
    let level? := match (lambdasBody i.value (k + 1)).getAppFn with
      | .const ``getObjTagNat [l] => some l
      | _ => none
    impl == c.str "_impl" && i.safety == .unsafe && d.safety == .safe && i.type == d.type &&
      arity i.type == k + 1 && mods.all (· == mods.head!) && mods.head!.isSome &&
      level?.any fun l => i.value == lambdasOver i.type (body l)
  | _, _, _, _ => false
where
  /-- `e` without its first `n` leading `fun` binders. -/
  lambdasBody : Expr → Nat → Expr
    | .lam _ _ b _, n + 1 => lambdasBody b n
    | e, _ => e

/-- `c._unsafe_rec` when the environment has it. The compiler compiles `c` from that constant
whenever it exists (`Lean.Compiler.LCNF.getDeclInfo?` tries it first), whatever `c` is. The
elaborator makes one beside each `partial` definition (an `opaque` to the kernel) and each
recursive definition (structural or well-founded): an unsafe copy of its recursive equations. -/
def unsafeRecOf? (env : Environment) (c : Name) : Option Name :=
  let u := Compiler.mkUnsafeRecName c
  if env.contains u then some u else none

/-- Whether constant `c` is a principle of recursion: a recursor, `T.brecOn`, `T.brecOn.go` or
`T.binductionOn` of an inductive type `T`, `WellFounded.fix` or `WellFounded.Nat.fix`. -/
def isRecursion (env : Environment) (c : Name) : Bool :=
  let ind (t : Name) : Bool := env.find? t matches some (.inductInfo _)
  c == ``WellFounded.fix || c == ``WellFounded.Nat.fix || env.find? c matches some (.recInfo _) ||
    match c with
    | .str (.str t "brecOn") "go" => ind t
    | .str t s => (s == "brecOn" || s == "binductionOn") && ind t
    | _ => false

/-- Whether `p` is a recursive definition: a safe definition whose value names a principle of
recursion (`isRecursion`), directly or through a safe definition of its module (the `_unary` or
`_mutual` form of a well-founded one). The elaborator compiles such a definition from its
`_unsafe_rec` copy. -/
def isRecursiveDef (env : Environment) (p : Name) : Bool :=
  match env.find? p with
  | some (.defnInfo d) =>
    d.safety == .safe && d.value.getUsedConstants.any fun c => isRecursion env c ||
      (env.getModuleIdxFor? c == env.getModuleIdxFor? p && match env.find? c with
        | some (.defnInfo e) => e.safety == .safe && e.value.getUsedConstants.any (isRecursion env)
        | _ => false)
  | _ => false

/-- The functions that the `@[csimp]` lemmas of the modules of `env` replace, global and scoped,
read from each module's own entries: the import loads no extension, so the extension's merged state
is empty. -/
def rewritten (env : Environment) : NameSet := Id.run do
  let mut out := {}
  for i in [0:env.header.moduleNames.size] do
    for e in Compiler.CSimp.ext.ext.getModuleEntries env i do
      out := out.insert <| match e with
        | .global x => x.fromDeclName
        | .scoped _ x => x.fromDeclName
  return out

/-- How compiled code replaces constant `c`, if it does: `@[implemented_by]` on a constant of any
kind, an `opaque` included (the kernel knows one value of it, and what runs in its place need not
be that value, nor one value at all: an `unsafe` implementation can give another result at each
call); `@[extern]` on a constant with a body (an `extern` on an `opaque` is a C binding: the
kernel knows nothing of its value, so a statement over it holds for any function the C code
computes, and that the C code is one is the trust in C code); a `@[csimp]` lemma that rewrites
it; or a `c._unsafe_rec` that the compiler compiles in its place (`unsafeRecOf?`) when `c` is not
a recursive definition (`isRecursiveDef`): a `partial` definition is an `opaque` to the kernel.
`csimps` are the functions that `@[csimp]` lemmas replace (`rewritten env`). A
theorem about such a constant is about its logical value, not about what runs. The constructor
index Lean generates is not replaced in this sense (`compilerCtorIdx`). -/
def replacedBy? (env : Environment) (csimps : NameSet) (c : Name) : Option String :=
  if let some i := Compiler.getImplementedBy? env c then
    if compilerCtorIdx env c i then none else some s!"implemented_by {privateToUserName i}"
  else if isExtern env c && !(env.find? c matches some (.opaqueInfo _)) then some "extern"
  else if csimps.contains c then some "csimp"
  else if let some u := unsafeRecOf? env c then
    if isRecursiveDef env c then none else some s!"compiled from {privateToUserName u}"
  else none

/-- The constants for which `walk` holds (in the gate: those of every module the toolchain does
not ship, `toolchainModules`) that the constants `start` reach: those constants, then the
constants `next` gives for each (its value's constants for a theorem's statement; `namesOf` for
the guarded state), transitively, through constants for which `walk` holds. -/
partial def reached (walk : Name → Bool) (next : Name → Array Name) (start : Array Name) :
    Array Name :=
  let rec go (todo : List Name) (seen : NameSet) (out : Array Name) : Array Name :=
    match todo with
    | [] => out
    | c :: rest =>
      if seen.contains c || !walk c then go rest seen out else
      go ((next c).toList ++ rest) (seen.insert c) (out.push c)
  go start.toList {} #[]

/-- The constants of the value of `c` in `env` (none for an opaque or an axiom). -/
def valueConsts (env : Environment) (c : Name) : Array Name :=
  ((env.find? c).bind (·.value?)).map (·.getUsedConstants) |>.getD #[]

/-- The axioms constant `c` rests on, as `#print axioms` collects them (`Lean.CollectAxioms`),
walked through the definitions themselves with the cache `seen` shared across calls. The import
loads no extension, so the axiom lists that each module records for its own declarations (and a
metaprogram could write) are not read: every list is computed here from the declarations. -/
partial def axiomsOf (env : Environment) (c : Name) :
    StateM (NameMap (Array Name)) (Array Name) := do
  if let some axs := (← get).find? c then return axs
  modify (·.insert c #[])
  let ofExpr (e : Expr) : StateM (NameMap (Array Name)) NameSet :=
    e.getUsedConstants.foldlM (init := {}) fun acc d => do
      return (← axiomsOf env d).foldl (·.insert ·) acc
  let found : NameSet ← match env.find? c with
    | some (.axiomInfo v) => do pure ((← ofExpr v.type).insert c)
    | some (.defnInfo v) => do pure ((← ofExpr v.type).union (← ofExpr v.value))
    | some (.thmInfo v) => do pure ((← ofExpr v.type).union (← ofExpr v.value))
    | some (.opaqueInfo v) => do pure ((← ofExpr v.type).union (← ofExpr v.value))
    | some (.ctorInfo v) => ofExpr v.type
    | some (.recInfo v) => ofExpr v.type
    | some (.inductInfo v) => do
      let mut acc ← ofExpr v.type
      for k in v.ctors do
        acc := (← axiomsOf env k).foldl (·.insert ·) acc
      pure acc
    | _ => pure {}
  let axs := found.toArray.qsort Name.lt
  modify (·.insert c axs)
  return axs

/-- Splits a module docstring into its title (the first line, which must be `# Title`) and the
rest. -/
def splitTitle (doc : String) : Option (String × String) :=
  match (doc.trimAscii.toString.splitOn "\n") with
  | l :: rest =>
    if l.startsWith "# " then
      some ((l.drop 2).trimAscii.toString, ("\n".intercalate rest).trimAscii.toString)
    else none
  | [] => none

/-- The modules the chapter and the index leave out, though they are checked like the others:
the lemmas the proofs share, which are not about IDEiL's code. -/
def unlisted : Array Name := #[`IdeilProofs.Support]

/-- The source file of module `m` under the library's source directory `root`. -/
def sourceFile (root : System.FilePath) (m : Name) : System.FilePath :=
  (m.components.foldl (fun p c => p / c.toString) root).addExtension "lean"

/-- Checks the modules `mods` of `env` against the allow-list `allowed`; their sources are read
from below `root` for the source scan, and `walk` holds of the constants whose definitions a
theorem may not reach when compiled code replaces them (`replacedBy?`): those of every module the
toolchain does not ship. -/
def check (env : Environment) (allowed : Array Name) (mods : Array Name)
    (root : System.FilePath) (walk : Name → Bool) : IO Report := do
  let ctx : Core.Context := { fileName := "<proofs>", fileMap := default }
  let insts := instanceNames env
  let csimps := rewritten env
  let mut seen : NameMap (Array Name) := {}
  let mut r : Report := {}
  for m in mods do
    let file := sourceFile root m
    match ← (IO.FS.readFile file).toBaseIO with
    | .ok src =>
      for hit in scanSource refusal? src do
        r := { r with faults := r.faults.push s!"{file}: {hit}" }
    | .error e => r := { r with faults := r.faults.push s!"{file}: cannot read the source: {e}" }
    let some idx := env.getModuleIdx? m
      | r := { r with faults := r.faults.push s!"{m}: not imported" }; continue
    let titled := (getModuleDoc? env m).bind (·[0]?) |>.bind (splitTitle ·.doc)
    if titled.isNone then
      r := { r with
        faults := r.faults.push s!"{m}: no module docstring opening with a `# Title` line" }
    let (title, body) := titled.getD (m.toString, "")
    r := { r with shown := mixHash r.shown (hash (title ++ body)) }
    let names := env.header.moduleData[idx.toNat]!.constNames
    let mut thms := #[]
    for n in names do
      r := { r with decls := r.decls + 1 }
      let (axs, seen') := (axiomsOf env n).run seen
      seen := seen'
      let bad := axs.filter (!axiomAllowed allowed ·)
      unless bad.isEmpty do
        let what := ", ".intercalate (bad.toList.map fun a =>
          if a == ``sorryAx then "sorryAx (a sorry)" else toString a)
        r := { r with faults := r.faults.push s!"{n}: depends on {what}" }
      if let some (.thmInfo t) := env.find? n then
        for c in reached walk (valueConsts env) t.type.getUsedConstants do
          if let some how := replacedBy? env csimps c then
            let why := s!"{n}: is about {c}, which compiled code replaces ({how})"
            r := { r with faults := r.faults.push why }
      if ← isPublicTheorem env insts n then
        let doc? ← findDocString? env n
        if doc?.isNone then
          r := { r with faults := r.faults.push s!"{n}: a theorem without a docstring" }
        let (rng, _) ← (findDeclarationRanges? n : CoreM _).toIO ctx { env }
        let line := rng.map (·.selectionRange.pos.line) |>.getD 1
        let type := (env.find? n).map (·.type) |>.getD (.sort .zero)
        r := { r with shown := mixHash r.shown (hash s!"{n}{type}{doc?.getD ""}") }
        let thm : Thm :=
          { name := n, line, about := aboutModules env type,
            subjects := subjectsOf env insts type, doc := doc?.getD "", axioms := axs }
        thms := thms.push thm
    let sorted := thms.qsort fun a b => a.line < b.line
    unless unlisted.contains m do
      r := { r with mods := r.mods.push { name := m, title, body, thms := sorted } }
  return r

/-! ## Compiled code outside the toolchain -/

/-- The modules of `env` that the toolchain ships: those whose `.olean` file the search path
finds under the toolchain's library folder (`lib/lean` of `findSysroot`). Their compiled code is
trusted (the design note's first limit); every other module, IDEiL's own and the packages it
requires (LeAnTeX, PILean) alike, is held to `compiledFaults`. -/
def toolchainModules (env : Environment) : IO NameSet := do
  let lib := ((← findSysroot) / "lib" / "lean").toString
  env.header.moduleNames.foldlM (init := {}) fun acc m => do
    match ← (findOLean m).toBaseIO with
    | .ok p => return if p.toString.startsWith (lib ++ "/") then acc.insert m else acc
    | .error _ => return acc

/-- Whether constant `c` of `env` is declared in a module the toolchain ships (`tool`, from
`toolchainModules`); a constant without a module is not. -/
def inToolchain (env : Environment) (tool : NameSet) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | some i => tool.contains env.header.moduleNames[i.toNat]!
  | none => false

/-- The two constants of `type` when it has the form that Lean accepts for a `@[csimp]` lemma
(`@f = @g`, both constants with the same universe parameters, each once), or `none`. The test is
the one `Lean.Compiler.CSimp` makes, so a declaration of any other type cannot be one. -/
def csimpShape? (type : Expr) : Option (Name × Name) :=
  match type.eq? with
  | some (_, .const f us, .const g vs) =>
    if us == vs && us.all Level.isParam && (us.eraseDups.length == us.length) then some (f, g)
    else none
  | _ => none

/-- A compiled replacement (`implemented_by`) that code outside the toolchain may declare. -/
structure Replacement where
  /-- The declaration replaced, by its name without a private prefix. -/
  decl : String
  /-- Its compiled code, by its name without a private prefix. -/
  impl : String
  /-- Why it is allowed. -/
  why : String
  /-- The digest of the declaration replaced (`Digest.declDigest`). -/
  declDigest : String
  /-- The digest of its compiled code (`Digest.declDigest`), so its body is pinned. -/
  implDigest : String

/-- The compiled replacements (`implemented_by`) that code outside the toolchain may declare,
each pinned by the digests of both declarations (`Digest.declDigest`: kind, safety, type and
value), so that a change of either body needs a deliberate edit here. Each is in a module no
theorem's subject may reach through it (`replacedBy?`), and none is near the guarded state
(`guardFaults`, rule 10). `lake exe ideil-proofs-check --pins` prints the digests as the product
has them. -/
def allowedReplacements : Array Replacement :=
  #[{ decl := "Ideil.Core.sameOrEq", impl := "Ideil.Core.sameOrEqImpl",
      why := "`decide (a = b)` to the kernel; run, a pointer comparison and then `decide (a = b)`, \
        the same value for a type whose values hold no types (the condition its docstring sets)",
      declDigest := Pins.digestOf "Ideil.Core.sameOrEq",
      implDigest := Pins.digestOf "Ideil.Core.sameOrEqImpl" },
    { decl := "Ideil.Core.samePtr", impl := "Ideil.Core.samePtrImpl",
      why := "`false` to the kernel; run, a pointer comparison. Its callers are caches that give \
        back what a new calculation gives, whatever it says",
      declDigest := Pins.digestOf "Ideil.Core.samePtr",
      implDigest := Pins.digestOf "Ideil.Core.samePtrImpl" },
    { decl := "Ideil.Engine.Embedded.initProcess.unsafe_impl_2",
      impl := "Ideil.Engine.Embedded.initProcess.unsafe_1",
      why := "an `unsafe` block (`Lean.enableInitializersExecution`) before the engine imports a \
        project",
      declDigest := Pins.digestOf "Ideil.Engine.Embedded.initProcess.unsafe_impl_2",
      implDigest := Pins.digestOf "Ideil.Engine.Embedded.initProcess.unsafe_1" },
    { decl := "Ideil.Engine.Embedded.moduleImports.unsafe_impl_2",
      impl := "Ideil.Engine.Embedded.moduleImports.unsafe_1",
      why := "release a compacted module after copying the names of its imports",
      declDigest := Pins.digestOf "Ideil.Engine.Embedded.moduleImports.unsafe_impl_2",
      implDigest := Pins.digestOf "Ideil.Engine.Embedded.moduleImports.unsafe_1" },
    { decl := "Ideil.Engine.Embedded.setupImports.unsafe_impl_6",
      impl := "Ideil.Engine.Embedded.setupImports.unsafe_5",
      why := "an `unsafe` block (`Lean.enableInitializersExecution`) before the engine imports a \
        project",
      declDigest := Pins.digestOf "Ideil.Engine.Embedded.setupImports.unsafe_impl_6",
      implDigest := Pins.digestOf "Ideil.Engine.Embedded.setupImports.unsafe_5" },
    { decl := "Ideil.Engine.Embedded.CadHost.install",
      impl := "Ideil.Engine.Embedded.CadHost.installUnsafe",
      why := "the verified CAD dispatch import and its checked installer, under an engine \
        permit before any project plugin is loaded",
      declDigest := Pins.digestOf "Ideil.Engine.Embedded.CadHost.install",
      implDigest := Pins.digestOf "Ideil.Engine.Embedded.CadHost.installUnsafe" },
    { decl := "CadView.Cad.evalWith", impl := "CadView.Cad.evalWithUnsafe",
      why := "evaluate the generated solid or result declaration in the compiler",
      declDigest := Pins.digestOf "CadView.Cad.evalWith",
      implDigest := Pins.digestOf "CadView.Cad.evalWithUnsafe" },
    { decl := "CadView.Cad.evalBodies", impl := "CadView.Cad.evalBodiesUnsafe",
      why := "evaluate the generated declaration of a part of several bodies in the compiler, \
        after its declared type was compared with the one that is read",
      declDigest := Pins.digestOf "CadView.Cad.evalBodies",
      implDigest := Pins.digestOf "CadView.Cad.evalBodiesUnsafe" },
    { decl := "CadView.Cad.evalLoft", impl := "CadView.Cad.evalLoftUnsafe",
      why := "evaluate the generated declaration of a loft in the compiler",
      declDigest := Pins.digestOf "CadView.Cad.evalLoft",
      implDigest := Pins.digestOf "CadView.Cad.evalLoftUnsafe" },
    { decl := "CadView.Cad.evalBuilt", impl := "CadView.Cad.evalBuiltUnsafe",
      why := "evaluate the generated declaration of a loft with solids in the compiler",
      declDigest := Pins.digestOf "CadView.Cad.evalBuilt",
      implDigest := Pins.digestOf "CadView.Cad.evalBuiltUnsafe" },
    { decl := "CadView.Cad.evalRecipe", impl := "CadView.Cad.evalRecipeUnsafe",
      why := "evaluate the arguments of a loft in the compiler",
      declDigest := Pins.digestOf "CadView.Cad.evalRecipe",
      implDigest := Pins.digestOf "CadView.Cad.evalRecipeUnsafe" },
    { decl := "CadView.Cad.evalMark", impl := "CadView.Cad.evalMarkUnsafe",
      why := "evaluate the generated angle and its candidate mark in the compiler",
      declDigest := Pins.digestOf "CadView.Cad.evalMark",
      implDigest := Pins.digestOf "CadView.Cad.evalMarkUnsafe" },
    { decl := "CadView.Cad.shower", impl := "CadView.Cad.showerUnsafe",
      why := "an `opaque` to the kernel; run, `Lean.evalConstCheck` of a function that a library \
        registered with `cad_shows`, at the type `CadView.Cad.Shower`. The claim that it returns \
        is stated by `#cad` and checked by Lean's kernel. The function itself is elaboration-time \
        code of an imported library, trusted as any `elab` of that library is: what it does to \
        the environment is not checked",
      declDigest := Pins.digestOf "CadView.Cad.shower",
      implDigest := Pins.digestOf "CadView.Cad.showerUnsafe" },
    { decl := "CadView.Cad.sameEnv", impl := "CadView.Cad.sameEnvUnsafe",
      why := "an `opaque` to the kernel; run, a pointer comparison of two environments that are \
        both alive. `#cad` asks it whether Lean's kernel accepted a recipe for the same term in \
        the very environment before the command, and takes that answer; the CAD view, whether the \
        boundary that it kept is that of the present one. On `false` both do the work again",
      declDigest := Pins.digestOf "CadView.Cad.sameEnv",
      implDigest := Pins.digestOf "CadView.Cad.sameEnvUnsafe" },
    { decl := "CadView.Cad.sameImport", impl := "CadView.Cad.sameImportUnsafe",
      why := "an `opaque` to the kernel; run, a pointer comparison of the imported regions of two \
        environments that are both alive. The CAD view asks it before it compares the two terms \
        and all that they reach in the file; on `false` it evaluates the part again",
      declDigest := Pins.digestOf "CadView.Cad.sameImport",
      implDigest := Pins.digestOf "CadView.Cad.sameImportUnsafe" },
    { decl := "CadView.Cad.Feature.sameValue", impl := "CadView.Cad.Feature.sameValueUnsafe",
      why := "an `opaque` to the kernel; run, a pointer comparison of the values of two \
        definitions that are both alive. The state of a feature asks it whether a boundary that \
        it kept is that of the present definition; on `false` it builds the boundary again",
      declDigest := Pins.digestOf "CadView.Cad.Feature.sameValue",
      implDigest := Pins.digestOf "CadView.Cad.Feature.sameValueUnsafe" },
    { decl := "CadView.Cad.Source.noteOne", impl := "CadView.Cad.Source.noteOneUnsafe",
      why := "an `opaque` to the kernel; run, the solid with a note that names a new entry of the \
        list of the evaluation under way (the links from faces to the source)",
      declDigest := Pins.digestOf "CadView.Cad.Source.noteOne",
      implDigest := Pins.digestOf "CadView.Cad.Source.noteOneUnsafe" },
    { decl := "Ideil.Engine.CadAnswer.evalEntry", impl := "Ideil.Engine.CadAnswer.evalEntryUnsafe",
      why := "an `opaque` to the kernel; run, `Lean.Environment.evalConst` of an entry point of \
        the CAD view library, after `entryRefusal` found it declared in that library's module with \
        exactly the type the caller states (the CAD worker's answers)",
      declDigest := Pins.digestOf "Ideil.Engine.CadAnswer.evalEntry",
      implDigest := Pins.digestOf "Ideil.Engine.CadAnswer.evalEntryUnsafe" },
    { decl := "autoBlueprintHandler.unsafe_impl_2", impl := "autoBlueprintHandler.unsafe_1",
      why := "an `unsafe` block (`Lean.enableInitializersExecution`) before the blueprint \
        extraction imports a project",
      declDigest := Pins.digestOf "autoBlueprintHandler.unsafe_impl_2",
      implDigest := Pins.digestOf "autoBlueprintHandler.unsafe_1" },
    { decl := "autoBlueprintHandler.unsafe_impl_5", impl := "autoBlueprintHandler.unsafe_4",
      why := "an `unsafe` block: the blueprint extraction (`AutoBlueprintCore.extract`), which \
        evaluates the project's declarations",
      declDigest := Pins.digestOf "autoBlueprintHandler.unsafe_impl_5",
      implDigest := Pins.digestOf "autoBlueprintHandler.unsafe_4" }]

/-- A replacement that only the self-test's plants name (`ProofsPlanted.UnsafePins`), with no
digest pinned: it reaches the check of a replacement's digests and allows nothing. -/
def plantedReplacements : Array Replacement :=
  #[{ decl := "ProofsPlanted.UnsafePins.pinnedSame",
      impl := "ProofsPlanted.UnsafePins.pinnedSameImpl",
      why := "a plant of the self-test", declDigest := "", implDigest := "" }]

/-- A rewrite of compiled code by a `@[csimp]` lemma that a package IDEiL requires may declare. -/
structure Rewrite where
  /-- The lemma, `@decl = @impl`. -/
  lemma : Name
  /-- The function replaced. -/
  decl : Name
  /-- The function that compiled code runs in its place. -/
  impl : Name
  /-- Why it is allowed. -/
  why : String
  /-- The digest of the lemma (`Digest.declDigest`: its statement and its proof). -/
  lemmaDigest : String := Pins.digestOf lemma.toString
  /-- The digest of the function replaced. -/
  declDigest : String := Pins.digestOf decl.toString
  /-- The digest of the function that runs. -/
  implDigest : String := Pins.digestOf impl.toString

/-- The one module whose `@[csimp]` lemmas can be on `allowedRewrites`, a module of leancad: its
functions are written for Lean's kernel, and compiled code runs Lean's own operations instead. -/
def rewriteModule : Name := `LeanKernel.Quick

/-- The `@[csimp]` rewrites that code outside the toolchain may declare: all those of
`rewriteModule`, and no other (`rewriteFault?`, `staleRewrites`). Each replaces a function that
this module declares, never one of Lean's library, by a function that Lean's kernel accepted as
equal to it, so compiled code gives the value that the function has for the kernel; the second
checker judges these lemmas with the theorems. The lemma and both functions are pinned by their
digests. No theorem's statement may reach a function that one of them replaces (`replacedBy?`).
`lake exe ideil-proofs-check --pins` prints the digests as the product has them. -/
def allowedRewrites : Array Rewrite :=
  #[{ lemma := `LeanKernel.Quick.intLe_eq_big
      decl := `LeanKernel.Quick.intLe, impl := `LeanKernel.Quick.intLeBig
      why := "`a ≤ b` on the integers by their signs; run, `decide` with `Int.decLe`" },
    { lemma := `LeanKernel.Quick.ratLe_eq_big
      decl := `LeanKernel.Quick.ratLe, impl := `LeanKernel.Quick.ratLeBig
      why := "`a ≤ b` on the rationals by the signs of the numerators; run, `decide` with \
        `Rat.instDecidableLe`" },
    { lemma := `LeanKernel.Quick.ratEq_eq_big
      decl := `LeanKernel.Quick.ratEq, impl := `LeanKernel.Quick.ratEqBig
      why := "`a = b` on the rationals by numerators and denominators; run, `decide` with \
        `instDecidableEqRat`" },
    { lemma := `LeanKernel.Quick.nabs_eq_natAbs
      decl := `LeanKernel.Quick.nabs, impl := `Int.natAbs
      why := "the size of an integer by its sign; run, Lean's `Int.natAbs`" },
    { lemma := `LeanKernel.Quick.rmul_eq_mul
      decl := `LeanKernel.Quick.rmul, impl := `Rat.mul
      why := "the product of two rationals in few steps of the kernel; run, Lean's `Rat.mul`" },
    { lemma := `LeanKernel.Quick.radd_eq_add
      decl := `LeanKernel.Quick.radd, impl := `Rat.add
      why := "the sum of two rationals in few steps of the kernel; run, Lean's `Rat.add`" }]

/-- The list of allowed rewrites and the module that declares them: `allowedRewrites` and
`rewriteModule`, or another list in the self-test. -/
structure Rewrites where
  /-- The list. -/
  list : Array Rewrite := allowedRewrites
  /-- The module of the lemmas and of the functions that they replace. -/
  home : Name := rewriteModule

/-- The module that declares the constant `n` of `env`. -/
def moduleOf? (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!

/-- Why the declaration `lemma`, by which compiled code can run `impl` in place of `decl`, is a
fault, or `none`. It must be on the list by its three names, a theorem of the form
`@decl = @impl` that rests on `allowedAxioms` alone, declared as `decl` is in the module
`rw.home`, which the toolchain (`tool`) does not ship; and the lemma and both functions must be the
pinned ones. -/
def rewriteFault? (rw : Rewrites) (env : Environment) (tool : NameSet) (lemma decl impl : Name) :
    Option String := Id.run do
  let what := s!"{privateToUserName lemma}, a csimp lemma ({decl} to {impl})"
  let some r := rw.list.find? (·.lemma == lemma)
    | return some s!"{what}: outside the toolchain, compiled code may replace a function only by \
        a lemma on the list of allowed rewrites (ProofsCheck.allowedRewrites); a local csimp \
        attribute leaves no trace but the form of the lemma"
  unless r.decl == decl && r.impl == impl do
    return some s!"{what}: the list of allowed rewrites has it for {r.decl} to {r.impl}"
  let some (.thmInfo t) := env.find? lemma
    | return some s!"{what}: an allowed rewrite that is not a theorem"
  unless csimpShape? t.type == some (decl, impl) do
    return some s!"{what}: an allowed rewrite whose lemma states another equality"
  unless moduleOf? env lemma == some rw.home && !tool.contains rw.home do
    return some s!"{what}: an allowed rewrite whose lemma is not in {rw.home}"
  unless moduleOf? env decl == some rw.home do
    return some s!"{what}: an allowed rewrite of a function that {rw.home} does not declare"
  if let some a := ((axiomsOf env lemma).run {}).1.find? (!axiomAllowed allowedAxioms ·) then
    return some s!"{what}: an allowed rewrite whose lemma rests on the axiom {a}"
  for (n, pin) in [(lemma, r.lemmaDigest), (decl, r.declDigest), (impl, r.implDigest)] do
    unless (env.find? n).any (Digest.declDigest · == pin) do
      return some s!"{what}: an allowed rewrite, and {n} is not the one pinned \
        (ProofsCheck.Pins.digests): change the pin deliberately"
  return none

/-- The entries of the list of allowed rewrites for which `env`, which has the module `rw.home`,
has no `@[csimp]` rewrite of the three names in that module: an entry that allows nothing. -/
def staleRewrites (rw : Rewrites) (env : Environment) : Array String := Id.run do
  let some i := env.getModuleIdx? rw.home
    | return #[s!"{rw.home}: the module of the allowed rewrites is not in the program"]
  let present := (Compiler.CSimp.ext.ext.getModuleEntries env i.toNat).filterMap fun
    | .global x => some (x.thmName, x.fromDeclName, x.toDeclName)
    | .scoped _ _ => none
  return rw.list.filterMap fun r =>
    if present.contains (r.lemma, r.decl, r.impl) then none
    else some s!"{r.lemma}: on the list of allowed rewrites (ProofsCheck.allowedRewrites), and \
      {rw.home} has no such rewrite of {r.decl} to {r.impl}: take the entry off the list"

/-- Whether the type `t` takes a type: a leading binder whose type is a sort (`{α : Type}`), so
that a value of a type of the caller's choosing can come out of it. -/
def takesType (t : Expr) : Bool :=
  (binderTypes t).any fun d => conclusion d matches .sort _

/-- Why the `implemented_by` entry of module `m` for `n`, naming `impl`, is a fault, or `none`. The
compiled code must have the type of `n` (a metaprogram can set the entry without Lean's check), and
it must be the compiler's constructor index (`compilerCtorIdx`) or on `allowedReplacements`. -/
def implFault? (env : Environment) (n impl : Name) : Option String :=
  let user := privateToUserName n
  match env.find? n, env.find? impl with
  | some ci, some ii =>
    if ii.levelParams.length != ci.levelParams.length ||
        ii.instantiateTypeLevelParams (ci.levelParams.map mkLevelParam) != ci.type then
      some s!"{user}: its compiled code {privateToUserName impl} (implemented_by) has another type"
    else if compilerCtorIdx env n impl then none
    else match (allowedReplacements ++ plantedReplacements).find? fun r =>
        r.decl == user.toString && r.impl == (privateToUserName impl).toString with
      | some r =>
        if Digest.declDigest ci != r.declDigest || Digest.declDigest ii != r.implDigest then
          some s!"{user}: compiled as {privateToUserName impl} (implemented_by), an allowed \
            replacement whose declaration or compiled code is not the one pinned \
            (ProofsCheck.Pins.digests): change the pin deliberately"
        else none
      | none => some s!"{user}: compiled as {privateToUserName impl} (implemented_by), which is \
          not on the list of allowed replacements (ProofsCheck.allowedReplacements): write it \
          without one, or add it there with its reason"
  | _, _ => some s!"{user}: an implemented_by entry naming {impl}, which is not declared"

/-- Why the `extern` entry `d` for `n` is a fault, or `none`. A C binding is an `opaque`, which
the kernel cannot unfold, so no theorem can rest on a body that the C code replaces; its type
takes no type and no universe, so the C code cannot give a value of a type of the caller's
choosing (a guarded state among them); it has no inline C code; it is on the closed list
`Pins.externs` with its symbol and its digest (`Pins.digests`), so a new binding or a changed
type needs a deliberate edit there; and its symbol is defined by an object built from `c/`
(`cs.defined`) and is none of the runtime's (`cs.runtime`, `runtimeShaped`), so no binding can
name `lean_st_ref_put`, `memcpy` or another function of the runtime or the system: all the C code
that Lean code outside the toolchain calls is under `c/`. -/
def externFault? (env : Environment) (cs : CSyms) (n : Name) (d : ExternAttrData) :
    Option String :=
  let user := privateToUserName n
  let syms := d.entries.filterMap fun
    | .standard _ sym => some sym
    | .adhoc _ => some user.mangle
    | _ => none
  match env.find? n with
  | some ci@(.opaqueInfo o) =>
    if !o.levelParams.isEmpty || takesType o.type then
      some s!"{user}: an extern whose type takes a type or a universe, so its C code can give a \
        value of any type"
    else if d.entries.any (· matches .inline ..) then
      some s!"{user}: an extern with inline C code, which the scan of c/ does not read: put the \
        C code in a file under c/"
    else if let some why := cs.missing[0]? then
      some s!"{user}: an extern, and the C symbols could not be read ({why})"
    else match syms.find? fun sym => runtimeShaped sym || cs.runtime.contains sym with
      | some sym => some s!"{user}: an extern bound to {sym}, a symbol of the toolchain's \
          runtime: a binding may name only a function defined under c/"
      | none => match syms.find? (!cs.defined.contains ·) with
        | some sym => some s!"{user}: an extern bound to {sym}, which no object built from c/ \
            defines (scripts/c-symbols.txt)"
        | none =>
          match (Pins.externs ++ Pins.plantedExterns).find? (·.1 == user.toString) with
          | none => some s!"{user}: an extern that is not on the closed list of C bindings \
              (ProofsCheck.Pins.externs): add it deliberately (`--pins` prints the lists)"
          | some (_, sym) =>
            if syms != [sym] then
              some s!"{user}: an extern bound to {syms}, not to the symbol {sym} of its pin"
            else if Digest.declDigest ci != Pins.digestOf user.toString then
              some s!"{user}: an extern whose type is not the one pinned (ProofsCheck.Pins.digests)"
            else none
  | _ => some s!"{user}: an extern on a declaration that is not an opaque (its body is what the \
      kernel has, and compiled code runs the C function instead)"

/-- Why the `unsafe` declaration `n` (`ci`) is a fault, or `none`. Safe code reaches unsafe code
only through an unsafe declaration, so every unsafe declaration of the code outside the toolchain
is on the closed list `Pins.unsafeDecls` with its digest (`Pins.digests`), except the compiler's
constructor index (`compilerCtorIdx`) and the compiled code of an allowed replacement, pinned
there. A new unsafe declaration or a changed body needs a deliberate edit. -/
def unsafeFault? (env : Environment) (n : Name) (ci : ConstantInfo) : Option String :=
  let user := (privateToUserName n).toString
  let ctorImpl := match n with
    | .str c "_impl" => compilerCtorIdx env c n
    | _ => false
  let replacement := allowedReplacements.any fun r =>
    r.impl == user && Digest.declDigest ci == r.implDigest
  if !ci.isUnsafe || ctorImpl || replacement then none
  else if !(Pins.unsafeDecls ++ Pins.plantedUnsafe).contains user then
    some s!"{user}: an unsafe declaration that is not on the closed list \
      (ProofsCheck.Pins.unsafeDecls): add it deliberately (`--pins` prints the lists)"
  else if Digest.declDigest ci != Pins.digestOf user then
    some s!"{user}: an unsafe declaration whose body or type is not the one pinned \
      (ProofsCheck.Pins.digests): change the pin deliberately"
  else none

/-- Whether `v` is the value of an initializer of the form `initialize r : IO.Ref T ← IO.mkRef e`
as it elaborates, for any `T` and `e`: `IO.mkRef` lifted from `BaseIO` to `IO` by the standard
instances. Running it allocates a reference and evaluates `e`, a pure term, and nothing else. -/
def isMkRefInit (v : Expr) : Bool :=
  let eio := mkApp (mkConst ``EIO) (mkConst ``IO.Error)
  let lift := mkApp5 (mkConst ``instMonadLiftTOfMonadLift [0, 0, 0, 0]) (mkConst ``BaseIO)
    (mkConst ``BaseIO) eio (mkApp (mkConst ``instMonadLiftBaseIOEIO) (mkConst ``IO.Error))
    (mkApp (mkConst ``instMonadLiftT [0, 0]) (mkConst ``BaseIO))
  let args := v.consumeMData.getAppArgs
  v.consumeMData.isAppOfArity ``liftM 5 && v.consumeMData.getAppFn == mkConst ``liftM [0, 0, 0] &&
    args[0]! == mkConst ``BaseIO && args[1]! == eio && args[2]! == lift &&
    match args[3]!.consumeMData, args[4]!.consumeMData with
    | .app (.const ``IO.Ref []) t, mk =>
      mk.isAppOfArity ``IO.mkRef 2 && mk.getAppFn == mkConst ``IO.mkRef && mk.appFn!.appArg! == t
    | _, _ => false

/-- Why the initializer entry (`initialize`, `@[init]`) of module `m` for `n` (`init` names the
initializer, `none` for an `IO Unit` action that is its own initializer) is a fault, or `none`. Such
an initializer runs when a program starts and also while every module that imports `m` is built,
so it is build-time code of the walked modules: each is `IO.mkRef` of a pure term (`isMkRefInit`)
declared in its module. Other start-up code is a `builtin_initialize`, which runs only when a
program starts. -/
def initFault? (env : Environment) (m : Name) (n : Name) (init : Option Name) : Option String :=
  let user := privateToUserName n
  match init with
  | none => some s!"{user}: an initializer action of {m} (an `IO Unit` run at start and while \
      importers are built): write it as `builtin_initialize`, or as \
      `initialize r : IO.Ref T ← IO.mkRef e`"
  | some i =>
    match (env.find? i).bind (·.value?) with
    | some v =>
      if env.getModuleIdxFor? i != env.getModuleIdxFor? n then
        some s!"{user}: its initializer {privateToUserName i} is declared in another module"
      else if isMkRefInit v then none
      else some s!"{user}: its initializer {privateToUserName i} is not `IO.mkRef` of a pure term \
        (it runs at start and while the modules that import {m} are built): write \
        `initialize {user.componentsRev.head!} : IO.Ref T ← IO.mkRef e`, or `builtin_initialize`"
    | none => some s!"{user}: its initializer {privateToUserName i} has no value"

/-- The constants through which code changes an environment, its extensions or the compiler's
tables: a declaration of the walked code that names one could write declarations, attribute
entries or compiled code while a module is built. -/
def envWriters : Array Name :=
  #[``Lean.addDecl, ``Lean.addAndCompile, ``Lean.compileDecl, ``Lean.compileDecls,
    ``Lean.modifyEnv, ``Lean.MonadEnv.modifyEnv, ``Lean.setEnv, ``Lean.Environment.addDeclCore,
    ``Lean.Kernel.Environment.addDeclCore,
    ``Lean.EnvExtension.modifyState, ``Lean.EnvExtension.setState,
    ``Lean.PersistentEnvExtension.addEntry, ``Lean.PersistentEnvExtension.modifyState,
    ``Lean.PersistentEnvExtension.setState, ``Lean.SimplePersistentEnvExtension.modifyState,
    ``Lean.SimplePersistentEnvExtension.setState,
    ``Lean.ScopedEnvExtension.add, ``Lean.ScopedEnvExtension.addEntry,
    ``Lean.ScopedEnvExtension.modifyState, ``Lean.MapDeclarationExtension.insert,
    ``Lean.TagDeclarationExtension.tag, ``Lean.ParametricAttribute.setParam,
    ``Lean.EnumAttributes.setValue, ``Lean.registerBuiltinAttribute,
    ``Lean.registerEnvExtension, ``Lean.registerPersistentEnvExtension,
    ``Lean.Elab.Command.elabCommand, ``Lean.Elab.Command.elabCommandTopLevel]

/-- Whether constant `c` is one of `envWriters` or one of the compiler's tables of compiled code
(`Lean.IR.declMapExt`, the LCNF phases' extensions), which decide what a module's compiled code
is. -/
def isEnvWriter (c : Name) : Bool :=
  envWriters.contains c || [``Lean.IR.declMapExt, ``Lean.Compiler.LCNF.baseExt,
    ``Lean.Compiler.LCNF.monoExt, ``Lean.Compiler.LCNF.impureExt,
    ``Lean.Compiler.LCNF.impureSigExt].contains c

/-- Why constant `n` of module `i`, named `p._unsafe_rec`, is a fault, or `none`. The compiler
runs it in place of `p` (`unsafeRecOf?`), so only the elaborator's form is allowed, as
`Lean.Elab.addAndCompilePartialRec` makes it: a definition of safety `partial` (never `unsafe`) of
the module and type of `p`, whose value names no unsafe constant (the kernel's rule for a
`partial` declaration, read again here) and names a `_unsafe_rec` of its module (the elaborator
makes one only for a recursive clique), beside a `partial` definition (an `opaque` of the same
module) or a recursive definition (`isRecursiveDef`). That its body is the definition's equations
is the elaborator's promise; the equation lemmas need the elaborator's extensions, which the check
does not load. -/
def unsafeRecFault? (env : Environment) (i : Nat) (n : Name) : Option String := do
  let p ← Compiler.isUnsafeRecName? n
  let why : Option String := match env.find? p, env.find? n with
    | some pc, some (.defnInfo nd) =>
      let used := nd.value.getUsedConstants
      if nd.safety != .partial then
        some "is not of safety `partial`, as the elaborator makes it"
      else if pc.type != nd.type || (env.getModuleIdxFor? p).map (·.toNat) != some i then
        some "has another type or module than the declaration it replaces"
      else if let some c := used.find? fun c => (env.find? c).any (·.isUnsafe) then
        some s!"names the unsafe constant {privateToUserName c}"
      else if !used.any fun c => (Compiler.isUnsafeRecName? c).isSome &&
          (env.getModuleIdxFor? c).map (·.toNat) == some i then
        some "is not recursive (the elaborator makes it only for a recursive definition)"
      else if !(pc matches .opaqueInfo _ || isRecursiveDef env p) then
        some "is beside neither a partial nor a recursive definition"
      else none
    | _, _ => some "is not a definition beside a declaration"
  let w ← why
  some s!"{privateToUserName n}: the compiler runs it in place of {privateToUserName p}, and it \
    {w}"

/-- Whether a prefix of `n`, with or without its private prefix (`n` itself excluded), is an
inductive type declared in module `i`: the type whose machinery a generated declaration is
(`casesOn`, `noConfusion`, a constructor's `elim`, the `match_on_same_ctor` of a derived
instance). -/
def ofInductiveIn (env : Environment) (i : Nat) (n : Name) : Bool :=
  go n.getPrefix || go (privateToUserName n).getPrefix
where
  /-- `p` or one of its prefixes is such a type. -/
  go : Name → Bool
    | .anonymous => false
    | p@(.str q _) | p@(.num q _) =>
      ((env.find? p matches some (.inductInfo _)) &&
        (env.getModuleIdxFor? p).map (·.toNat) == some i) || go q

/-- Whether `v` is the value of the projection of field `j` of `S` with `k` parameters: exactly
`fun params self => self.j` (`.proj S j self`). -/
def isProjValue (s : Name) (k j : Nat) (v : Expr) : Bool :=
  match lambdasBody v (k + 1) |>.consumeMData with
  | .proj s' j' (.bvar 0) => s' == s && j' == j
  | _ => false
where
  /-- `e` without its first `n` leading `fun` binders. -/
  lambdasBody : Expr → Nat → Expr
    | .lam _ _ b _, n + 1 => lambdasBody b n
    | e, _ => e

/-- The faults of the tables by which the compiler compiles a call other than from the callee's
value, in module `i` (`m`): the auxiliary-recursor tag (a `casesOn` becomes a case split), the
`noConfusion` table and the projection table (a call becomes a field read). An entry for a
declaration of another module is a fault; an entry of the module's own is the elaborator's form:
an auxiliary recursor or `noConfusion` is machinery of an inductive type of the module
(`ofInductiveIn`), and a projection's value is exactly that field read (`isProjValue`) of a
structure of the module. Lean refuses to give another module's declaration such an entry, but a
metaprogram can write one, and the compiler then follows the entry, not the value. -/
def tableFaults (env : Environment) (i : Nat) (m : Name) : Array String := Id.run do
  let own (n : Name) : Bool := (env.getModuleIdxFor? n).map (·.toNat) == some i
  let mut out := #[]
  let bad (what : String) (n : Name) : String :=
    s!"{privateToUserName n}: {what} entry of {m} that is not the elaborator's (the compiler \
      follows the entry, not the value)"
  for n in auxRecExt.getModuleEntries env i do
    unless own n && ofInductiveIn env i n do out := out.push (bad "an auxiliary-recursor" n)
  for (n, _) in noConfusionExt.getModuleEntries env i do
    unless own n && ofInductiveIn env i n do out := out.push (bad "a noConfusion" n)
  for (n, info) in projectionFnInfoExt.getModuleEntries env i do
    let ok := own n && match env.find? info.ctorName, (env.find? n).bind (·.value? true) with
      | some (.ctorInfo c), some v =>
        (env.getModuleIdxFor? c.induct).map (·.toNat) == some i && c.numParams == info.numParams &&
          isProjValue c.induct info.numParams info.i v
      | _, _ => false
    unless ok do out := out.push (bad "a projection" n)
  return out

/-- The constants declaration `n` names (rule 1 of `guardFaults`): those in its type and in its
value (an opaque's included; a structure projection `.proj` names its structure), the constructors
of an inductive type, and every constant the compiler can run for it: the target of its
`implemented_by`, its initializer (`initialize`, `builtin_initialize`, `@[init]`) and
`n._unsafe_rec` (`unsafeRecOf?`). The attributes are read from the entries of the module that
declares `n`, where its compiled code read them (`compiledFaults` refuses an entry a module holds
for another module's declaration). `extern` and `export` name C code, not a constant, and are
refused near the state (rule 10); `@[inline]`, `@[macro_inline]` and `@[specialize]` compile the
value, which is named already; a matcher and `casesOn` are compiled from the values and types
named. -/
def namesOf (env : Environment) (n : Name) : Array Name :=
  match env.find? n with
  | none => #[]
  | some ci =>
    let ctors := match ci with
      | .inductInfo ii => ii.ctors.toArray
      | _ => #[]
    ci.type.getUsedConstants ++
      ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] ++ ctors ++
      (Compiler.getImplementedBy? env n).toArray ++ (getInitFnNameFor? env n).toArray ++
      (unsafeRecOf? env n).toArray

/-- A pin for a compiler extension. Only the generated name scopes are omitted from
the name. The digest covers the complete declaration that executes. -/
def pluginPin (m n : Name) (ci : ConstantInfo) : String × String × String :=
  (m.toString, (privateToUserName n).eraseMacroScopes.toString, Digest.declDigest ci)

/-- The faults of compiled code in the modules of `env` that the toolchain does not ship
(`tool`), except those for which `skip` holds (the theorems' own modules, which no program
links). The attributes that tell the compiler what to run are read from each module's own
entries (where its own compiled code read them), not from the merged state:

* an entry of `implemented_by`, `extern`, `export`, `init` or `builtin_init` in a module for a
  declaration that the module does not declare: Lean refuses such an attribute, but a
  metaprogram can write the entry, and the module's compiled code then follows it;
* every `implemented_by` that is not the compiler's constructor index or on
  `allowedReplacements` (`implFault?`), and every `extern` that is not a plain C binding
  (`externFault?`);
* every entry of the tables by which the compiler compiles a call from something other than the
  callee's value (`casesOn`, `noConfusion`, projections) that is not the elaborator's
  (`tableFaults`);
* every constant `p._unsafe_rec` that is not Lean's form of the `partial` definition `p`
  (`unsafeRecFault?`): the compiler compiles `p` from it;
* every `@[csimp]` rewrite such a module adds, global or scoped, that is not one of the allowed
  ones `rw` (`rewriteFault?`): it makes compiled code run another function in place of one, a core
  function included, while the kernel keeps the first;
* every declaration of the form of a `@[csimp]` lemma (`csimpShape?`) that is not one of these,
  whatever its kind: a local `csimp` attribute changes the module's compiled code and leaves no
  entry, so the form is what can be read;
* every `@[export]`: a symbol of the Lean side's own choosing, which could stand for a function
  of the toolchain at link time. -/
def compiledFaults (env : Environment) (tool : NameSet) (cs : CSyms) (skip : Name → Bool)
    (plugin := false) (rw : Rewrites := {}) : Array String := Id.run do
  let mut out := #[]
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if tool.contains m || skip m then continue
    let own (n : Name) : Bool := (env.getModuleIdxFor? n).map (·.toNat) == some i
    let foreign (attr : String) (n : Name) : String :=
      s!"{m}: an {attr} entry for {privateToUserName n}, which {m} does not declare (a \
        metaprogram wrote it; an attribute of a module holds only for its own declarations)"
    for (n, impl) in Compiler.implementedByAttr.ext.getModuleEntries env i do
      if !own n then out := out.push (foreign "implemented_by" n)
      else if let some why := implFault? env n impl then out := out.push why
    for (n, d) in externAttr.ext.getModuleEntries env i do
      if !own n then out := out.push (foreign "extern" n)
      else if let some why := externFault? env cs n d then out := out.push why
    for (n, _) in exportAttr.ext.getModuleEntries env i do
      unless own n do out := out.push (foreign "export" n)
    for (n, init) in regularInitAttr.ext.getModuleEntries env i do
      if !own n then out := out.push (foreign "init" n)
      else if plugin && (m.getRoot == `CadView || m == `CadStartup) then
        let code := if init.isAnonymous then n else init
        unless own code && (env.find? code).any
            (fun ci => Pins.cadInitializers.contains (pluginPin m n ci)) do
          out := out.push s!"{m}: unpinned CAD initializer for {n}"
      else if let some why := initFault? env m n (if init.isAnonymous then none else some init)
        then out := out.push why
    -- (a `builtin_initialize` runs when a program starts, never while an importer is built)
    for (n, _) in builtinInitAttr.ext.getModuleEntries env i do
      unless own n do out := out.push (foreign "builtin_init" n)
    out := out ++ tableFaults env i m
    for e in Compiler.CSimp.ext.ext.getModuleEntries env i do
      let x := match e with
        | .global x => x
        | .scoped _ x => x
      if !own x.thmName then
        out := out.push s!"{m}: a csimp rewrite of {x.fromDeclName} to {x.toDeclName} by \
          {x.thmName}, which {m} does not declare"
      else if let some why := rewriteFault? rw env tool x.thmName x.fromDeclName x.toDeclName then
        out := out.push s!"{m}: a csimp rewrite of {x.fromDeclName}: {why}"
    for n in env.header.moduleData[i]!.constNames do
      let some ci := env.find? n | continue
      if let some why := unsafeRecFault? env i n then out := out.push why
      if let some why := unsafeFault? env n ci then out := out.push why
      let writes := (namesOf env n).filter isEnvWriter
      if let some c := writes[0]? then
        unless Pins.envWriterUsers.contains (privateToUserName n).toString ||
            (plugin && Pins.cadWriters.contains (pluginPin m n ci)) do
          out := out.push s!"{privateToUserName n}: names {c}, through which code writes an \
            environment, its extensions or the compiler's tables (a metaprogram at build time)"
      if let some (f, g) := csimpShape? ci.type then
        if let some why := rewriteFault? rw env tool n f g then
          out := out.push s!"{privateToUserName n}: of the form `@f = @g`: {why}"
      if let some sym := getExportNameFor? env n then
        out := out.push s!"{privateToUserName n}: exported as {sym}: outside the toolchain no \
          declaration gives the C side a symbol of its own"
  return out

/-- The modules of `env` under one of the roots `test` (`LeanTests`): test code, which may build
a guarded state directly and is not held to the rules, linked into a program that is. -/
def testModuleFaults (env : Environment) (test : Array Name) : Array String :=
  env.header.moduleNames.filterMap fun m =>
    if test.contains m.getRoot then
      some s!"{m}: a test module in a program's imports (the rules do not hold test code)"
    else none

/-! ## The guarded state -/

/-- A state guarded by construction: a type whose constructor is private, changed only by the
interpreters `run` and `runGet` of two closed types of operations whose fields are plain data,
each interpreter with one theorem of a fixed statement, held by one private reference that starts
as the empty state and whose every use is a read or a write by an interpreter (`guardFaults`). -/
structure Guarded where
  /-- The type of the state. Its constructor must be private. -/
  type : Name
  /-- The operations that give no value (`IdeilGui.CacheState.Op`): no parameter, no index. -/
  op : Name
  /-- The operations that give a value, indexed by its type (`IdeilGui.CacheState.OpGet`). -/
  opGet : Name
  /-- The interpreter of `op`, of type `op → type → type`. -/
  run : Name
  /-- The interpreter of `opGet`, of type `{α : Type} → opGet α → type → α × type`. -/
  runGet : Name
  /-- The view of a state (`type → V`), what the theorems are about. -/
  view : Name
  /-- The generation of a view (`V → Nat`), which the theorems compare. -/
  gen : Name
  /-- The theorem of `run` (`runStatement`). -/
  runThm : Name
  /-- The theorem of `runGet` (`runGetStatement`). -/
  runGetThm : Name
  /-- The reference that holds the state, by its name without the private prefix. -/
  ref : Name
  /-- The module that declares the reference. The reference is exactly the private name of `ref`
  in it (`Lean.mkPrivateNameCore`), and no other constant has `ref` as its user name. -/
  refModule : Name
  /-- The starting value: the `EmptyCollection` instance of `type`. The reference's initializer
  is exactly `IO.mkRef` of it (`initValue`). -/
  start : Name
  /-- The projections of `type` that a read may apply to the state it reads (`onlyUnder`). -/
  readers : Array Name
  /-- The closed list of the module of `type`: every declaration there other than theorems,
  constructors and recursors, by its name without the private prefix, with the fingerprint of its
  type (`typePrint`), so that a new declaration or a changed type needs a deliberate edit here
  (`lake exe ideil-proofs-check --closed` prints the list). `none`: not checked (a planted state
  only; the product's guarded states must have one). -/
  homeDecls : Option (Array (String × UInt64)) := none
  /-- The closed list of `refModule`, by name: every declaration there other than theorems,
  constructors, recursors and the reference's initializer. `none`: not checked, as above. -/
  refDecls : Option (Array String) := none
deriving Inhabited

/-! ### The closed lists of the guarded state's modules

The declarations that the module of a guarded state and the module of its reference may hold
(`Guarded.homeDecls`, `refDecls`; rule 12 of `guardFaults`). A declaration added there, or a type
changed in the state's module, needs a deliberate edit here; `lake exe ideil-proofs-check
--closed` prints the lists of the product as they are, and `--closed-planted MODULE` those of a
planted module. -/

namespace Closed

/-- Every declaration of `IdeilGui.CacheState` other than theorems, constructors and recursors,
by its name without the private prefix, with the fingerprint of its type (`typePrint`). -/
def cacheState : Array (String × UInt64) :=
  #[("IdeilGui.CacheState.Mono", 0x6917b6b956d06234),
    ("IdeilGui.CacheState.Mono._sizeOf_1", 0xe44767a06c46c6a3),
    ("IdeilGui.CacheState.Mono._sizeOf_inst", 0x986922214398ebb9),
    ("IdeilGui.CacheState.Mono.asc", 0x526bcaec1f794ce7),
    ("IdeilGui.CacheState.Mono.asc._default", 0xf0845a52d95ed92f),
    ("IdeilGui.CacheState.Mono.box", 0x526bcaec1f794ce7),
    ("IdeilGui.CacheState.Mono.box._default", 0xf0845a52d95ed92f),
    ("IdeilGui.CacheState.Mono.casesOn", 0x08b84ca8eed53bde),
    ("IdeilGui.CacheState.Mono.ctorIdx", 0xe44767a06c46c6a3),
    ("IdeilGui.CacheState.Mono.em", 0xe44767a06c46c6a3),
    ("IdeilGui.CacheState.Mono.em._default", 0xa5c25c7b9af5ed60),
    ("IdeilGui.CacheState.Mono.mk._flat_ctor", 0x0ac2caaa0a692fc4),
    ("IdeilGui.CacheState.Mono.mk.noConfusion", 0x288db94e611c98a1),
    ("IdeilGui.CacheState.Mono.noConfusion", 0x2f4298d97faba976),
    ("IdeilGui.CacheState.Mono.noConfusionType", 0x6fc80328eef4293b),
    ("IdeilGui.CacheState.Mono.recOn", 0x08b84ca8eed53bde),
    ("IdeilGui.CacheState.Op", 0x6917b6b956d06234),
    ("IdeilGui.CacheState.Op._sizeOf_1", 0xa9f39164ab8a2ec3),
    ("IdeilGui.CacheState.Op._sizeOf_inst", 0xdd53526eeb3e7fb5),
    ("IdeilGui.CacheState.Op.casesOn", 0xf4c78471da27382a),
    ("IdeilGui.CacheState.Op.ctorElim", 0x2c8818b9f8e3c166),
    ("IdeilGui.CacheState.Op.ctorElimType", 0xa224c69e8107c2c2),
    ("IdeilGui.CacheState.Op.ctorIdx", 0xa9f39164ab8a2ec3),
    ("IdeilGui.CacheState.Op.ctorIdx._impl", 0xa9f39164ab8a2ec3),
    ("IdeilGui.CacheState.Op.maskNoBytes.elim", 0xb3396ea93ef4163d),
    ("IdeilGui.CacheState.Op.maskNoBytes.noConfusion", 0x0193f0693c7a4ce8),
    ("IdeilGui.CacheState.Op.metricsPut.elim", 0x1a734512deafac4b),
    ("IdeilGui.CacheState.Op.metricsPut.noConfusion", 0x8f7f03f88aa49fd8),
    ("IdeilGui.CacheState.Op.noConfusion", 0x13f1ef4a785198c3),
    ("IdeilGui.CacheState.Op.noConfusionType", 0xec13e70c05c42eb4),
    ("IdeilGui.CacheState.Op.recOn", 0xf4c78471da27382a),
    ("IdeilGui.CacheState.Op.setIcons.elim", 0x47d158ed487d663f),
    ("IdeilGui.CacheState.Op.setIcons.noConfusion", 0x53dc0a01df26e5f1),
    ("IdeilGui.CacheState.Op.setMono.elim", 0x3b2c3c8b7d3f65a9),
    ("IdeilGui.CacheState.Op.setMono.noConfusion", 0x40c16bad8cf28a3e),
    ("IdeilGui.CacheState.Op.touch.elim", 0x89e5b43e51ea588a),
    ("IdeilGui.CacheState.Op.touch.noConfusion", 0x05a6f4281e65948f),
    ("IdeilGui.CacheState.Op.touchAll.elim", 0x70ee38cac1dc9479),
    ("IdeilGui.CacheState.Op.touchAll.noConfusion", 0xfeb52965d93636c2),
    ("IdeilGui.CacheState.OpGet", 0x2b0d26b465b56377),
    ("IdeilGui.CacheState.OpGet._sizeOf_1", 0x74d626ad82ca778e),
    ("IdeilGui.CacheState.OpGet._sizeOf_inst", 0x75fc376ddd8014ec),
    ("IdeilGui.CacheState.OpGet.casesOn", 0x222ddc08fbd7d664),
    ("IdeilGui.CacheState.OpGet.clearAtlas.elim", 0xc6cdd07b7b951559),
    ("IdeilGui.CacheState.OpGet.ctorElim", 0xb57b030290351af6),
    ("IdeilGui.CacheState.OpGet.ctorElimType", 0xea159f328a70db67),
    ("IdeilGui.CacheState.OpGet.ctorIdx", 0x74d626ad82ca778e),
    ("IdeilGui.CacheState.OpGet.ctorIdx._impl", 0x74d626ad82ca778e),
    ("IdeilGui.CacheState.OpGet.freeDropped.elim", 0x87961f065e11cbc0),
    ("IdeilGui.CacheState.OpGet.freeDropped.noConfusion", 0xacacdaea52c48350),
    ("IdeilGui.CacheState.OpGet.glyphs.elim", 0x40a74ad1586a1295),
    ("IdeilGui.CacheState.OpGet.glyphs.noConfusion", 0x1df5926afe995d2c),
    ("IdeilGui.CacheState.OpGet.maskHas.elim", 0x2c1f3585655d40b3),
    ("IdeilGui.CacheState.OpGet.maskHas.noConfusion", 0xdb4317c117b89639),
    ("IdeilGui.CacheState.OpGet.maskPut.elim", 0x716a471f455203f0),
    ("IdeilGui.CacheState.OpGet.maskPut.noConfusion", 0x9625cdf200511f00),
    ("IdeilGui.CacheState.OpGet.noConfusion", 0x6e5d80d3ab40acca),
    ("IdeilGui.CacheState.OpGet.noConfusionType", 0x26fd863c701676c2),
    ("IdeilGui.CacheState.OpGet.pictureDrop.elim", 0xf2d1d03825addd17),
    ("IdeilGui.CacheState.OpGet.pictureDrop.noConfusion", 0x57c5b22a9986ed16),
    ("IdeilGui.CacheState.OpGet.pictureHas.elim", 0xb4d2bc74b3b2aca8),
    ("IdeilGui.CacheState.OpGet.pictureHas.noConfusion", 0x2799e3849cbeeede),
    ("IdeilGui.CacheState.OpGet.picturePut.elim", 0xe6847e53caf895f1),
    ("IdeilGui.CacheState.OpGet.picturePut.noConfusion", 0xa3a9954610fe6d65),
    ("IdeilGui.CacheState.OpGet.recOn", 0x222ddc08fbd7d664),
    ("IdeilGui.CacheState.OpGet.targetPut.elim", 0x7bff022913a92d85),
    ("IdeilGui.CacheState.OpGet.targetPut.noConfusion", 0x6bcc287b0971be47),
    ("IdeilGui.CacheState.Req", 0x6917b6b956d06234),
    ("IdeilGui.CacheState.Req._sizeOf_1", 0x05d36a940feea121),
    ("IdeilGui.CacheState.Req._sizeOf_inst", 0x6e34c19be865e01e),
    ("IdeilGui.CacheState.Req.casesOn", 0x6fc57fc11f7733d4),
    ("IdeilGui.CacheState.Req.cp", 0xe32a1d5f0591fbad),
    ("IdeilGui.CacheState.Req.ctorIdx", 0x05d36a940feea121),
    ("IdeilGui.CacheState.Req.fid", 0x05d36a940feea121),
    ("IdeilGui.CacheState.Req.k", 0x76557eedbe465921),
    ("IdeilGui.CacheState.Req.key", 0xe32a1d5f0591fbad),
    ("IdeilGui.CacheState.Req.mk._flat_ctor", 0x4437d042f17280e4),
    ("IdeilGui.CacheState.Req.mk.noConfusion", 0xc9152979cc605f7f),
    ("IdeilGui.CacheState.Req.noConfusion", 0x99c3fb004325e8fa),
    ("IdeilGui.CacheState.Req.noConfusionType", 0x69fdd422978d8e3e),
    ("IdeilGui.CacheState.Req.pt", 0x76557eedbe465921),
    ("IdeilGui.CacheState.Req.recOn", 0x6fc57fc11f7733d4),
    ("IdeilGui.CacheState.Req.size", 0x05d36a940feea121),
    ("IdeilGui.CacheState.Req.tableKey", 0x25ce8cbb4484a897),
    ("IdeilGui.CacheState.Req.weight", 0x05d36a940feea121),
    ("IdeilGui.CacheState.State", 0x6917b6b956d06234),
    ("IdeilGui.CacheState.State._sizeOf_1", 0xfcd3846ef3d338b5),
    ("IdeilGui.CacheState.State._sizeOf_inst", 0x626c6d6f4a035a3a),
    ("IdeilGui.CacheState.State.atlas", 0x11306c842d8a713e),
    ("IdeilGui.CacheState.State.atlas._default", 0x5b12185979c88384),
    ("IdeilGui.CacheState.State.casesOn", 0xc187a7936d5d849a),
    ("IdeilGui.CacheState.State.clearAtlas", 0x308bbce3d1bacd81),
    ("IdeilGui.CacheState.State.ctorIdx", 0xfcd3846ef3d338b5),
    ("IdeilGui.CacheState.State.freeDropped", 0xfcb70454dda66445),
    ("IdeilGui.CacheState.State.freeDropped.match_1", 0xb7e9b499555e2925),
    ("IdeilGui.CacheState.State.freeDropped.match_3", 0xa18646384fa42eaf),
    ("IdeilGui.CacheState.State.glyphs", 0x145be7bfe08b177e),
    ("IdeilGui.CacheState.State.ids", 0xfb55914c7816fc60),
    ("IdeilGui.CacheState.State.ids._default", 0xa7f3ce05b00a09e8),
    ("IdeilGui.CacheState.State.maskHas", 0xd9ef595df284098d),
    ("IdeilGui.CacheState.State.maskHas.match_1", 0xe6d17fcbd48ddc64),
    ("IdeilGui.CacheState.State.maskNoBytes", 0x579a1308afc25255),
    ("IdeilGui.CacheState.State.maskPut", 0x66f39dcd427ec576),
    ("IdeilGui.CacheState.State.masks", 0xc0c54b67aaf431e4),
    ("IdeilGui.CacheState.State.masks._default", 0x3902749eb60e0307),
    ("IdeilGui.CacheState.State.metricsPut", 0xc03d4d34797e9375),
    ("IdeilGui.CacheState.State.mk._flat_ctor", 0x5074e484628393be),
    ("IdeilGui.CacheState.State.mk.noConfusion", 0x53d1394a990d81e9),
    ("IdeilGui.CacheState.State.noConfusion", 0x6016e4ce6be1450f),
    ("IdeilGui.CacheState.State.noConfusionType", 0x47d30f96368953bc),
    ("IdeilGui.CacheState.State.pictureDrop", 0xffb17e1c170066e3),
    ("IdeilGui.CacheState.State.pictureHas", 0xd9ef595df284098d),
    ("IdeilGui.CacheState.State.picturePut", 0x394304c4a361c744),
    ("IdeilGui.CacheState.State.picturePut.match_1", 0xfc844c994f7c37af),
    ("IdeilGui.CacheState.State.picturePut.match_3", 0xc9644853e5b8d22c),
    ("IdeilGui.CacheState.State.picturePut.match_5", 0xfdbec2e9c4ac8c49),
    ("IdeilGui.CacheState.State.pictures", 0xc0c54b67aaf431e4),
    ("IdeilGui.CacheState.State.pictures._default", 0x3902749eb60e0307),
    ("IdeilGui.CacheState.State.recOn", 0xc187a7936d5d849a),
    ("IdeilGui.CacheState.State.setIcons", 0x92f4c534eb65346b),
    ("IdeilGui.CacheState.State.setMono", 0xa6aa50a6a3a108d4),
    ("IdeilGui.CacheState.State.targetPut", 0xec485d5560681f52),
    ("IdeilGui.CacheState.State.touch", 0x9441090fafef1150),
    ("IdeilGui.CacheState.State.touchAll", 0xaa6dd6030edafbbb),
    ("IdeilGui.CacheState.State.touchAll.match_1", 0x6c29414f02195dc4),
    ("IdeilGui.CacheState.State.view", 0xb1e5c64d99eb9bc6),
    ("IdeilGui.CacheState.State.view._default", 0x2328ba94f7b3a826),
    ("IdeilGui.CacheState.View", 0x6917b6b956d06234),
    ("IdeilGui.CacheState.View._sizeOf_1", 0x5a17d26c5e528feb),
    ("IdeilGui.CacheState.View._sizeOf_inst", 0x982fdf1aad04bbff),
    ("IdeilGui.CacheState.View.bump", 0xe333cae0bfb8efa0),
    ("IdeilGui.CacheState.View.casesOn", 0x9867cef79eca4999),
    ("IdeilGui.CacheState.View.ctorIdx", 0x5a17d26c5e528feb),
    ("IdeilGui.CacheState.View.gen", 0x5a17d26c5e528feb),
    ("IdeilGui.CacheState.View.gen._default", 0xa5c25c7b9af5ed60),
    ("IdeilGui.CacheState.View.glyph", 0x9d1189b958b024a7),
    ("IdeilGui.CacheState.View.glyphs", 0xc274b66895c2d98f),
    ("IdeilGui.CacheState.View.glyphs._default", 0x689e95d545e0712b),
    ("IdeilGui.CacheState.View.icons", 0x8494b2cbcb6fd054),
    ("IdeilGui.CacheState.View.icons._default", 0x3b605b0b3b0d9898),
    ("IdeilGui.CacheState.View.masks", 0xf9e853a689d5f4a1),
    ("IdeilGui.CacheState.View.masks._default", 0x6cfeabe47e9d895b),
    ("IdeilGui.CacheState.View.metrics", 0xd57aa3ea23539110),
    ("IdeilGui.CacheState.View.metrics._default", 0x992f3766519c557a),
    ("IdeilGui.CacheState.View.mk._flat_ctor", 0x6b7b353fd3ab00c6),
    ("IdeilGui.CacheState.View.mk.noConfusion", 0x841bb92451076c9e),
    ("IdeilGui.CacheState.View.mono", 0x59c6ecafe6df09c5),
    ("IdeilGui.CacheState.View.mono._default", 0x1e018fbe5d9c85eb),
    ("IdeilGui.CacheState.View.noConfusion", 0xa1eb203b5a7d22a4),
    ("IdeilGui.CacheState.View.noConfusionType", 0xf91945760d3421b3),
    ("IdeilGui.CacheState.View.pictures", 0xf9e853a689d5f4a1),
    ("IdeilGui.CacheState.View.pictures._default", 0x6cfeabe47e9d895b),
    ("IdeilGui.CacheState.View.recOn", 0x9867cef79eca4999),
    ("IdeilGui.CacheState.addRasters", 0xf43519c41a215ec6),
    ("IdeilGui.CacheState.addRasters.match_1", 0xd30700edf6952a4c),
    ("IdeilGui.CacheState.instEmptyCollectionState", 0x7083a47e35316ffd),
    ("IdeilGui.CacheState.instInhabitedMono", 0x287eb645859a44c1),
    ("IdeilGui.CacheState.instInhabitedMono.default", 0x1e018fbe5d9c85eb),
    ("IdeilGui.CacheState.instInhabitedReq", 0x99fb90438c956178),
    ("IdeilGui.CacheState.instInhabitedReq.default", 0x0d07c7bff518694d),
    ("IdeilGui.CacheState.instInhabitedState", 0xda7cbbe03026de9f),
    ("IdeilGui.CacheState.instInhabitedState.default", 0x1449041a85bd4064),
    ("IdeilGui.CacheState.instInhabitedView", 0x9be8be707dde2b06),
    ("IdeilGui.CacheState.instInhabitedView.default", 0x2328ba94f7b3a826),
    ("IdeilGui.CacheState.metricKey", 0x33f7875a28b449b0),
    ("IdeilGui.CacheState.rasterReq", 0x3d029623760f3c14),
    ("IdeilGui.CacheState.run", 0xe003f47e229cec5f),
    ("IdeilGui.CacheState.run.match_1", 0x6a28477083edca02),
    ("IdeilGui.CacheState.runGet", 0xec465732f14cbef3),
    ("IdeilGui.CacheState.runGet.match_1", 0x4e9a3b91a5eb11f5),
    ("IdeilGui.CacheState.runGet.match_3", 0x512eb854ff8ec6b0),
    ("IdeilGui.CacheState.signed", 0x21f8d1a62dd26ea4),
    ("IdeilGui.CacheState.weightClass", 0xd0bfbd5756597d5f),
    ("IdeilGui.CacheState.wordAt", 0xe6d43d6ce0f99118)]

/-- Every declaration of `IdeilGui.Caches` other than theorems, constructors, recursors and the
initializer of the reference, by its name without the private prefix. -/
def caches : Array String :=
  #["IdeilGui.Caches.clearAtlas",
    "IdeilGui.Caches.ensure",
    "IdeilGui.Caches.ensureGlyphs",
    "IdeilGui.Caches.ensureLoop",
    "IdeilGui.Caches.ensureMetrics",
    "IdeilGui.Caches.ensureMetrics.match_1",
    "IdeilGui.Caches.ensureMetrics.wordList",
    "IdeilGui.Caches.ensurePictures",
    "IdeilGui.Caches.exec",
    "IdeilGui.Caches.glyphAdvance",
    "IdeilGui.Caches.memHas",
    "IdeilGui.Caches.memPut",
    "IdeilGui.Caches.memPut.match_1",
    "IdeilGui.Caches.memStats",
    "IdeilGui.Caches.pictureFilter",
    "IdeilGui.Caches.pictureFilter.match_1",
    "IdeilGui.Caches.pictureHas",
    "IdeilGui.Caches.picturePutBytes",
    "IdeilGui.Caches.refreshMono",
    "IdeilGui.Caches.resetsView",
    "IdeilGui.Caches.runBytes",
    "IdeilGui.Caches.setIcons",
    "IdeilGui.Caches.state",
    "IdeilGui.Caches.targetDrop",
    "IdeilGui.Caches.targetEnsure",
    "IdeilGui.Caches.targetEnsure._sparseCasesOn_1",
    "IdeilGui.Caches.targetEnsure.match_1",
    "IdeilGui.Caches.touchDrawn",
    "IdeilGui.Caches.uiAdvances",
    "IdeilGui.Caches.uiMeasure",
    "IdeilGui.Caches.uiMeasure.match_1",
    "IdeilGui.Caches.view",
    "IdeilGui.Caches.warm"]

/-- The list of `ProofsPlanted.HomeExtras` for the self-test: that module's declarations without
`_other`, `_rollback`, `_wipeImpl` and `Cell.wipe`, with the hash of `Cell.hit` changed and a
stale name (`Cell.zero`) added. -/
def homeExtras : Array (String × UInt64) :=
  #[("ProofsPlanted.HomeExtras.Cell", 0x6917b6b956d06234),
    ("ProofsPlanted.HomeExtras.Cell._sizeOf_1", 0x2b39816e48e09698),
    ("ProofsPlanted.HomeExtras.Cell._sizeOf_inst", 0xeaeb26af495b6ee7),
    ("ProofsPlanted.HomeExtras.Cell.bump", 0xfc79e089d91c7096),
    ("ProofsPlanted.HomeExtras.Cell.casesOn", 0xf583d0c1e3413178),
    ("ProofsPlanted.HomeExtras.Cell.ctorIdx", 0x2b39816e48e09698),
    ("ProofsPlanted.HomeExtras.Cell.hit", 0x0000000000000000),
    ("ProofsPlanted.HomeExtras.Cell.hits", 0x2b39816e48e09698),
    ("ProofsPlanted.HomeExtras.Cell.hits._default", 0xa5c25c7b9af5ed60),
    ("ProofsPlanted.HomeExtras.Cell.mk._flat_ctor", 0x1d91521d079c1855),
    ("ProofsPlanted.HomeExtras.Cell.mk.noConfusion", 0xcbd996d6f97ed03b),
    ("ProofsPlanted.HomeExtras.Cell.noConfusion", 0x6f5bc40e569bfe1a),
    ("ProofsPlanted.HomeExtras.Cell.noConfusionType", 0xb647eeb10caf3fe9),
    ("ProofsPlanted.HomeExtras.Cell.recOn", 0xf583d0c1e3413178),
    ("ProofsPlanted.HomeExtras.Cell.take", 0x4f7c2a0c520ee7e2),
    ("ProofsPlanted.HomeExtras.Cell.view", 0xacc8076e02d6fb2c),
    ("ProofsPlanted.HomeExtras.Cell.view._default", 0x64be4d64644cc2b7),
    ("ProofsPlanted.HomeExtras.Op", 0x6917b6b956d06234),
    ("ProofsPlanted.HomeExtras.Op._sizeOf_1", 0x1caa8f70ad0d2bb2),
    ("ProofsPlanted.HomeExtras.Op._sizeOf_inst", 0x3bedbf7e6395451e),
    ("ProofsPlanted.HomeExtras.Op.bump.elim", 0xb5b4424e15449749),
    ("ProofsPlanted.HomeExtras.Op.casesOn", 0x706efcb427e1f21f),
    ("ProofsPlanted.HomeExtras.Op.ctorElim", 0xd4088f50234b886a),
    ("ProofsPlanted.HomeExtras.Op.ctorElimType", 0x673f0df07c7ccafe),
    ("ProofsPlanted.HomeExtras.Op.ctorIdx", 0x1caa8f70ad0d2bb2),
    ("ProofsPlanted.HomeExtras.Op.ctorIdx._impl", 0x1caa8f70ad0d2bb2),
    ("ProofsPlanted.HomeExtras.Op.hit.elim", 0x4d611b92d67af4a5),
    ("ProofsPlanted.HomeExtras.Op.hit.noConfusion", 0x68162ba4f1f19743),
    ("ProofsPlanted.HomeExtras.Op.hitAll.elim", 0x2390c82af2131c3d),
    ("ProofsPlanted.HomeExtras.Op.hitAll.noConfusion", 0x833d9faa2a4dc059),
    ("ProofsPlanted.HomeExtras.Op.noConfusion", 0xf1293322a74dbc7c),
    ("ProofsPlanted.HomeExtras.Op.noConfusionType", 0x99cacbe3ec1b90e5),
    ("ProofsPlanted.HomeExtras.Op.recOn", 0x706efcb427e1f21f),
    ("ProofsPlanted.HomeExtras.OpGet", 0x2b0d26b465b56377),
    ("ProofsPlanted.HomeExtras.OpGet._sizeOf_1", 0xe6e876abb21565d4),
    ("ProofsPlanted.HomeExtras.OpGet._sizeOf_inst", 0xb769c377615e3af6),
    ("ProofsPlanted.HomeExtras.OpGet.casesOn", 0x1dda272fad085f40),
    ("ProofsPlanted.HomeExtras.OpGet.ctorIdx", 0xe6e876abb21565d4),
    ("ProofsPlanted.HomeExtras.OpGet.noConfusion", 0x2798bd2c000bf041),
    ("ProofsPlanted.HomeExtras.OpGet.noConfusionType", 0xa4a0734493d06918),
    ("ProofsPlanted.HomeExtras.OpGet.recOn", 0x1dda272fad085f40),
    ("ProofsPlanted.HomeExtras.Tick", 0x6917b6b956d06234),
    ("ProofsPlanted.HomeExtras.Tick._sizeOf_1", 0x54ed1ddc474864f1),
    ("ProofsPlanted.HomeExtras.Tick._sizeOf_inst", 0xd66ff011a2d72cd6),
    ("ProofsPlanted.HomeExtras.Tick.casesOn", 0x21e91a2d857611fe),
    ("ProofsPlanted.HomeExtras.Tick.ctorIdx", 0x54ed1ddc474864f1),
    ("ProofsPlanted.HomeExtras.Tick.gen", 0x54ed1ddc474864f1),
    ("ProofsPlanted.HomeExtras.Tick.gen._default", 0xa5c25c7b9af5ed60),
    ("ProofsPlanted.HomeExtras.Tick.mk._flat_ctor", 0x56f00c0be51786d5),
    ("ProofsPlanted.HomeExtras.Tick.mk.noConfusion", 0x2cbaa37081062da0),
    ("ProofsPlanted.HomeExtras.Tick.noConfusion", 0x4b5fd363cd75144a),
    ("ProofsPlanted.HomeExtras.Tick.noConfusionType", 0x4b40c91616918e65),
    ("ProofsPlanted.HomeExtras.Tick.recOn", 0x21e91a2d857611fe),
    ("ProofsPlanted.HomeExtras.instEmptyCollectionCell", 0xd14cd0c73e31c8ae),
    ("ProofsPlanted.HomeExtras.instInhabitedCell", 0xa98a603b3b33d487),
    ("ProofsPlanted.HomeExtras.instInhabitedCell.default", 0x165ac058249ec75c),
    ("ProofsPlanted.HomeExtras.run", 0x1fcfbf1367055c59),
    ("ProofsPlanted.HomeExtras.run.match_1", 0xe9c5a64a761b3a5f),
    ("ProofsPlanted.HomeExtras.runGet", 0x709fa01ea2a689c7),
    ("ProofsPlanted.HomeExtras.runGet.match_1", 0xf059c95f797f1009),
    ("ProofsPlanted.HomeExtras.Cell.zero", 0x0000000000000000)]

end Closed

/-- The guarded states of the shipped GUI: the texture caches of the window
(`IdeilGui.CacheState.State`, the reference `IdeilGui.Caches.state`). Every change is an
operation, which keeps the view or makes its generation larger (`IdeilProofs.Gui.Caches`), so a
frame lowered from an older view is lowered again. -/
def guarded : Array Guarded :=
  let c (n : Name) : Name := `IdeilGui.CacheState ++ n
  #[{ type := c `State, op := c `Op, opGet := c `OpGet, run := c `run, runGet := c `runGet,
      view := c `State.view, gen := c `View.gen,
      runThm := `IdeilProofs.Gui.Caches.run_view, runGetThm := `IdeilProofs.Gui.Caches.runGet_view,
      ref := `IdeilGui.Caches.state, refModule := `IdeilGui.Caches,
      start := c `instEmptyCollectionState,
      readers := #[c `State.view, c `State.atlas, c `State.masks],
      homeDecls := some Closed.cacheState, refDecls := some Closed.caches }]

/-- The roots of the GUI's two builds, whose environments hold every declaration the GUI runs:
`IdeilGui.ProductMain` (`ideil-gui-product`, what `IDEiL.app` ships) and `IdeilGui.Main`
(`ideil-gui`, the test build that the goldens and the GUI suites run). The guarded states are
checked in both, with the same rules and no exemption. -/
def guiRoots : Array Name := #[`IdeilGui.ProductMain, `IdeilGui.Main]

/-! ### The statements and values the check compares with -/

/-- `view after = view s ∨ gen (view s) < gen (view after)`, with `V` the type of a view: the
conclusion of the theorems of `g`. -/
def keepsOrGrows (g : Guarded) (v : Expr) (after s : Expr) : Expr :=
  let view (e : Expr) : Expr := mkApp (mkConst g.view) e
  let gen (e : Expr) : Expr := mkApp (mkConst g.gen) e
  mkApp2 (mkConst ``Or)
    (mkApp3 (mkConst ``Eq [1]) v (view after) (view s))
    (mkApp4 (mkConst ``LT.lt [0]) (mkConst ``Nat) (mkConst ``instLTNat) (gen (view s))
      (gen (view after)))

/-- The exact statement of `g.runThm`, with `v` the type of a view:
`∀ (op : Op) (s : State), (run op s).view = s.view ∨ s.view.gen < (run op s).view.gen`. -/
def runStatement (g : Guarded) (v : Expr) : Expr :=
  .forallE `op (mkConst g.op) (.forallE `s (mkConst g.type)
    (keepsOrGrows g v (mkApp2 (mkConst g.run) (.bvar 1) (.bvar 0)) (.bvar 0)) .default) .default

/-- The exact statement of `g.runGetThm`, with `v` the type of a view: `∀ {α : Type}
(op : OpGet α) (s : State), (runGet op s).2.view = s.view ∨
s.view.gen < (runGet op s).2.view.gen`. -/
def runGetStatement (g : Guarded) (v : Expr) : Expr :=
  let after := mkApp3 (mkConst ``Prod.snd [0, 0]) (.bvar 2) (mkConst g.type)
    (mkApp3 (mkConst g.runGet) (.bvar 2) (.bvar 1) (.bvar 0))
  .forallE `α (.sort 1) (.forallE `op (mkApp (mkConst g.opGet) (.bvar 0))
    (.forallE `s (mkConst g.type) (keepsOrGrows g v after (.bvar 0)) .default) .default)
    .implicit

/-- The exact type of `g.run`: `Op → State → State`. -/
def runType (g : Guarded) : Expr :=
  .forallE `op (mkConst g.op) (.forallE `s (mkConst g.type) (mkConst g.type) .default) .default

/-- The exact type of `g.runGet`: `{α : Type} → OpGet α → State → α × State`. -/
def runGetType (g : Guarded) : Expr :=
  .forallE `α (.sort 1) (.forallE `op (mkApp (mkConst g.opGet) (.bvar 0))
    (.forallE `s (mkConst g.type) (mkApp2 (mkConst ``Prod [0, 0]) (.bvar 2) (mkConst g.type))
      .default) .default) .implicit

/-- The exact value of the reference's initializer, as `initialize r : IO.Ref State ←
IO.mkRef {}` elaborates it: `IO.mkRef` of the starting value, lifted from `BaseIO` to `IO` by the
standard instances. -/
def initValue (g : Guarded) : Expr :=
  let t := mkConst g.type
  let eio := mkApp (mkConst ``EIO) (mkConst ``IO.Error)
  let lift := mkApp5 (mkConst ``instMonadLiftTOfMonadLift [0, 0, 0, 0]) (mkConst ``BaseIO)
    (mkConst ``BaseIO) eio (mkApp (mkConst ``instMonadLiftBaseIOEIO) (mkConst ``IO.Error))
    (mkApp (mkConst ``instMonadLiftT [0, 0]) (mkConst ``BaseIO))
  mkApp5 (mkConst ``liftM [0, 0, 0]) (mkConst ``BaseIO) eio lift (mkApp (mkConst ``IO.Ref) t)
    (mkApp2 (mkConst ``IO.mkRef) t
      (mkApp2 (mkConst ``EmptyCollection.emptyCollection [0]) t (mkConst g.start)))

/-- The instance that lifts `ST IO.RealWorld` to `IO`, as `ST.Ref.get`, `modify` and `modifyGet`
in `IO` elaborate it: through `BaseIO` by the standard instances. -/
def stLift : Expr :=
  let st := mkApp (mkConst ``ST) (mkConst ``IO.RealWorld)
  let lift := mkConst ``instMonadLiftTOfMonadLift [0, 0, 0, 0]
  mkApp5 lift st (mkConst ``BaseIO) (mkConst ``IO)
    (mkApp (mkConst ``instMonadLiftBaseIOEIO) (mkConst ``IO.Error))
    (mkApp5 lift st st (mkConst ``BaseIO) (mkConst ``IO.instMonadLiftSTRealWorldBaseIO)
      (mkApp (mkConst ``instMonadLiftT [0, 0]) st))

/-- The `Bind IO` instance as `do` elaborates it: `Monad.toBind IO (instMonadEIO IO.Error)`. -/
def ioBind : Expr :=
  mkApp2 (mkConst ``Monad.toBind [0, 0]) (mkConst ``IO)
    (mkApp (mkConst ``instMonadEIO) (mkConst ``IO.Error))

/-- The leading arguments of `ST.Ref.get`, `modify` and `modifyGet` on a reference of `g` in
`IO`: the world, the monad, the standard lift (`stLift`) and the state's type. -/
def refArgs (g : Guarded) : Array Expr :=
  #[mkConst ``IO.RealWorld, mkConst ``IO, stLift, mkConst g.type]

/-- The leading arguments of the `bind` of a read of `g`: the monad, its standard bind (`ioBind`)
and the state's type. -/
def bindArgs (g : Guarded) : Array Expr := #[mkConst ``IO, ioBind, mkConst g.type]

/-- Whether `args` begins with exactly `want` (compared as expressions, nothing reduced). -/
def leads (args want : Array Expr) : Bool :=
  want.size ≤ args.size && (List.range want.size).all fun i => args[i]!.consumeMData == want[i]!

/-! ### The operations are plain data -/

/-- The types a field of an operation may have as they are: they hold no state and no function. -/
def dataAtoms : Array Name :=
  #[``Nat, ``Int, ``Bool, ``Char, ``String, ``ByteArray, ``UInt8, ``UInt16, ``UInt32, ``UInt64,
    ``Float, ``Float32]

/-- The type formers a field of an operation may apply to such types: what they hold is their
arguments. -/
def dataFormers : Array Name := #[``Array, ``List, ``Option, ``Prod]

/-- Whether constant `c` is declared in a module under one of the roots `own`. -/
def isOwnConst (env : Environment) (own : Array Name) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | some i => own.contains (env.header.moduleNames[i.toNat]!).getRoot
  | none => false

/-- Why the type `t` of a field of an operation of the state type `ty` is not plain data, or
`none`. Plain data, read syntactically from the constructors' types with nothing reduced: a type of
`dataAtoms`; a type of `dataFormers` applied to plain data; or an inductive type of IDEiL's own
code (`own`) other than `ty`, with no parameter and no index, whose constructors' fields are all
plain data (a type met again inside itself counts as plain). Anything else is refused: `ty` itself,
a function type, a variable, a sort, a definition (an alias), an opaque type, a type of another
library. So no field can hold a state or a function into one. -/
partial def dataFault? (env : Environment) (own : Array Name) (ty : Name) (seen : Array Name)
    (t : Expr) : Option String :=
  let t := t.consumeMData
  match t.getAppFn.consumeMData with
  | .const c _ =>
    let args := t.getAppArgs
    if c == ty then some s!"holds a {ty}"
    else if dataAtoms.contains c then
      if args.isEmpty then none else some s!"applies {c} to arguments"
    else if dataFormers.contains c then args.findSome? (dataFault? env own ty seen)
    else if seen.contains c then none
    else match env.find? c with
      | some (.inductInfo ii) =>
        if !args.isEmpty || ii.numParams != 0 || ii.numIndices != 0 || !isOwnConst env own c then
          some s!"is {c}, neither a listed data type nor a plain inductive type of IDEiL's own code"
        else ii.ctors.toArray.findSome? fun ctor => match env.find? ctor with
          | some ci => (binderTypes ci.type).findSome? (dataFault? env own ty (seen.push c))
          | none => some s!"is {c}, whose constructor {ctor} is missing"
      | _ => some s!"is {c}, which is not an inductive type (an alias, a definition or an opaque)"
  | _ => some "is not a named data type (a function type, a variable or a sort)"

/-- The faults of the types of operations of `g`: `g.op` has no parameter and no index and is a
`Type`; `g.opGet` has one index and no parameter and is a `Type → Type`; every field of every
constructor of both, and the index each constructor of `g.opGet` gives, is plain data
(`dataFault?`). -/
def opFaults (env : Environment) (own : Array Name) (g : Guarded) : Array String := Id.run do
  let mut out := #[]
  for (n, indices, want) in [(g.op, 0, Expr.sort 1),
      (g.opGet, 1, Expr.forallE `α (.sort 1) (.sort 1) .default)] do
    let some (.inductInfo ii) := env.find? n
      | out := out.push s!"{n}: not an inductive type, so the operations are not closed"
        continue
    unless ii.numParams == 0 && ii.numIndices == indices && ii.type == want do
      out := out.push s!"{n}: its type is not {want} without parameters"
    for ctor in ii.ctors do
      let some ci := env.find? ctor | continue
      for f in binderTypes ci.type do
        if let some why := dataFault? env own g.type #[] f then
          out := out.push s!"{ctor}: a field of type `{f}` {why}, so the operation is not \
            plain data"
      if indices == 1 then
        for a in (conclusion ci.type).getAppArgs do
          if let some why := dataFault? env own g.type #[] a then
            out := out.push s!"{ctor}: it gives a value of type `{a}` that {why}, so the value \
              is not plain data"
  return out

/-! ### The uses of the reference -/

/-- Whether the loose variable `depth` (the bound variable of a read, under `depth` binders)
occurs in `e` only as the one argument of one of the projections `readers`. -/
def onlyUnder (readers : Array Name) : Expr → Nat → Bool
  | .bvar i, depth => i != depth
  | .mdata _ b, depth | .proj _ _ b, depth => onlyUnder readers b depth
  | .lam _ t b _, depth | .forallE _ t b _, depth =>
    onlyUnder readers t depth && onlyUnder readers b (depth + 1)
  | .letE _ t v b _, depth =>
    onlyUnder readers t depth && onlyUnder readers v depth && onlyUnder readers b (depth + 1)
  | .app f a, depth =>
    let reader := match f.consumeMData, a.consumeMData with
      | .const c _, .bvar i => readers.contains c && i == depth
      | _, _ => false
    reader || (onlyUnder readers f depth && onlyUnder readers a depth)
  | _, _ => true

/-- The faults of the uses of the reference constant `ref` (the private name of `g.ref`) in the
expression `e`, the value of a declaration. The reference may occur only in these three forms:

* `ST.Ref.modify ref (run op)`, `run` being `g.run` applied to one argument;
* `ST.Ref.modifyGet ref (runGet op)`, `runGet` being `g.runGet` applied to a type and one
  argument;
* `bind (ST.Ref.get ref) (fun s => b)`, the bound variable `s` occurring in `b` only as the
  argument of a projection of `g.readers` (`onlyUnder`), so a read gives only what they project.

Each form is matched on the elaborated value exactly (all arguments present, nothing between).
Its monad, instances and state type are pinned to those of `IO` (`refArgs`, `bindArgs`), so no
instance of the code's own (a `Bind` that keeps what it binds, a lift that runs the action twice)
comes between the reference and the form. The other arguments (`op`, `b`) are walked for further
uses. Any other occurrence (`set`, `swap`, `take`, a `get` that is not bound so, a write with any
other function,
the reference passed to a function, bound to a name or put in a value) is a fault. (It is
`partial`: it matches whole applications, head and arguments, and the arguments of
`Expr.getAppArgs` are not subterms the termination checker sees.) -/
partial def useFaults (g : Guarded) (ref : Name) (e : Expr) : Array String :=
  let go := useFaults g ref
  let isRef (a : Expr) : Bool := a.consumeMData.isConstOf ref
  let others (args : Array Expr) (skip : List Nat) : Array String :=
    (List.range args.size).foldl (init := #[]) fun acc i =>
      if skip.contains i then acc else acc ++ go args[i]!
  let pin (ok : Bool) (what : String) : Array String :=
    if ok then #[] else #[s!"{what} {g.ref} through instances, a monad or a type other than \
      the standard ones of `IO`"]
  match e with
  | .const c _ =>
    if c == ref then #[s!"uses {g.ref} other than in `ST.Ref.get` bound to a read of its \
      projections, `ST.Ref.modify` with `run op` or `ST.Ref.modifyGet` with `runGet op`"]
    else #[]
  | .mdata _ b | .proj _ _ b => go b
  | .lam _ t b _ | .forallE _ t b _ => go t ++ go b
  | .letE _ t v b _ => go t ++ go v ++ go b
  | .app .. =>
    let fn := e.getAppFn.consumeMData
    let args := e.getAppArgs
    match fn with
    | .const ``ST.Ref.modify _ =>
      if args.size == 6 && isRef args[4]! then
        let f := args[5]!.consumeMData
        pin (leads args (refArgs g)) "writes" ++
        if f.isAppOfArity g.run 1 then others args [4, 5] ++ go f.appArg!
        else #[s!"writes {g.ref} with `ST.Ref.modify` and a function that is not `{g.run} op`"] ++
          others args [4, 5] ++ go f
      else others args [] ++ go fn
    | .const ``ST.Ref.modifyGet _ =>
      if args.size == 7 && isRef args[5]! then
        let f := args[6]!.consumeMData
        pin (leads args (refArgs g)) "writes" ++
        if f.isAppOfArity g.runGet 2 then others args [5, 6] ++ go f.appArg!
        else #[s!"writes {g.ref} with `ST.Ref.modifyGet` and a function that is not \
          `{g.runGet} op`"] ++ others args [5, 6] ++ go f
      else others args [] ++ go fn
    | .const ``Bind.bind _ =>
      let x := (args[4]?.map (·.consumeMData)).getD e
      if args.size == 6 && x.isAppOfArity ``ST.Ref.get 5 && isRef x.appArg! then
        pin (leads args (bindArgs g) && leads x.getAppArgs (refArgs g)) "reads" ++
        match args[5]!.consumeMData with
        | .lam _ t b _ =>
          let bad := if onlyUnder g.readers b 0 then #[] else
            #[s!"reads {g.ref} into a state that is used other than as the argument of \
              {g.readers.toList}: apply one of them to it in place, or add the projection to \
              `readers` in ProofsCheck.guarded if its field is data the frame may read"]
          bad ++ others args [4, 5] ++ others x.getAppArgs [4] ++ go t ++ go b
        | k => #[s!"reads {g.ref} with a continuation that is not a function of the state"] ++
          others args [4, 5] ++ others x.getAppArgs [4] ++ go k
      else others args [] ++ go fn
    | _ => others args [] ++ go fn
  | _ => #[]

/-! ### What a declaration names -/

/-- The least set that holds `seed` and every `n` of `cands` whose names (the array beside it)
meet it. Each round adds a candidate or ends, so `cands.size + 1` rounds reach it. -/
def closure (cands : Array (Name × Array Name)) (seed : NameSet) : NameSet :=
  go (cands.size + 1) seed
where
  /-- At most `fuel` more rounds from `s`. -/
  go : Nat → NameSet → NameSet
    | 0, s => s
    | fuel + 1, s =>
      let (s', grew) := cands.foldl (init := (s, false)) fun (acc, grew) (n, used) =>
        if !acc.contains n && used.any acc.contains then (acc.insert n, true) else (acc, grew)
      if grew then go fuel s' else s

/-- The constants of module `m` (by its index). -/
def moduleConsts (env : Environment) (m : Name) : Array Name :=
  match env.getModuleIdx? m with
  | some i => env.header.moduleData[i.toNat]!.constNames
  | none => #[]

/-- The declarations of the module `home` of `g.type` that name it (`namesOf`), directly or
through another such declaration (theorems left out: the kernel checks that a theorem's type is a
proposition, and compiled code erases it), with `g.type` itself: the least set closed under that.
An alias, a family, an instance or a structure value that names the state, and every function
that makes, takes or holds one, is in it. -/
def taintOf (env : Environment) (g : Guarded) (home : Name) : NameSet :=
  closure ((moduleConsts env home).filterMap fun n => match env.find? n with
    | some (.thmInfo _) | none => none
    | some _ => some (n, namesOf env n)) (({} : NameSet).insert g.type)

/-- The types outside the module `home` of `g.type` that hold a state: the least set that has
`g.type` and every declaration of the walked code (`walked`) outside `home` whose type is a sort
or a function into one (an alias, a structure, a class, a family) and whose type, value or
constructors' types name a member, read syntactically. -/
def holdingTypes (env : Environment) (walked : Name → Bool) (g : Guarded) (home : Name) :
    NameSet :=
  let modOf (n : Name) : Option Name :=
    (env.getModuleIdxFor? n).map (env.header.moduleNames[·.toNat]!)
  let formers := env.constants.fold (init := #[]) fun acc n ci =>
    if !walked n || modOf n == some home || !(conclusion ci.type matches .sort _) then acc
    else
      let ctors := match ci with
        | .inductInfo ii => ii.ctors.toArray.flatMap fun c =>
          ((env.find? c).map (·.type.getUsedConstants)).getD #[]
        | _ => #[]
      acc.push (n, namesOf env n ++ ctors)
  closure formers (({} : NameSet).insert g.type)

/-- The types of the content of `g.type` in the walked code (`walked`): the least set that has
every type of the walked code named by the type of a field of `g.type`'s constructors, and every
type of the walked code named by a field's type of a member's constructors or by the value of a
member that is an alias. The readers hand out values of these types (`State.view` gives a
`View`, which holds the glyph table, and so on), so C or unsafe code that gets one could write
the live state's objects in place: rule 13 keeps them from every declaration with compiled code
of its own. -/
partial def contentTypes (env : Environment) (walked : Name → Bool) (g : Guarded) : NameSet :=
  let fields (ty : Name) : Array Name := match env.find? ty with
    | some (.inductInfo ii) => ii.ctors.toArray.flatMap fun c =>
      ((env.find? c).map fun ci => (binderTypes ci.type).flatMap (·.getUsedConstants)).getD #[]
    | some (.defnInfo d) => d.value.getUsedConstants
    | _ => #[]
  let rec go (todo : List Name) (acc : NameSet) : NameSet :=
    match todo with
    | [] => acc
    | c :: rest =>
      let isType := match env.find? c with
        | some (.inductInfo _) => true
        | some (.defnInfo d) => (conclusion d.type matches .sort _)
        | _ => false
      if acc.contains c || !walked c || !isType then go rest acc
      else go ((fields c).toList ++ rest) (acc.insert c)
  go (fields g.type).toList {}

/-- The constants that forge a value of one type from another or from nothing (`unsafeCast`,
the compiler's `lcCast` and `lcUnreachable`, and `sorryAx`, which a `sorry` in a definition
elaborates to), with how many leading type arguments each takes. -/
def forgers : List (Name × Nat) :=
  [(``unsafeCast, 2), (``lcCast, 2), (``lcUnreachable, 1), (``sorryAx, 1)]

/-- The forgers (`forgers`) applied in `e` with a type argument of which `bad` holds (an
application is judged at each of its partial applications; the caller removes repeats). -/
def forgedIn (bad : Expr → Bool) : Expr → Array Name
  | e@(.app f a) =>
    let here := match e.getAppFn.consumeMData with
      | .const c _ => match forgers.lookup c with
        | some k => if (e.getAppArgs.extract 0 k).any bad then #[c] else #[]
        | none => #[]
      | _ => #[]
    here ++ forgedIn bad f ++ forgedIn bad a
  | .lam _ t b _ | .forallE _ t b _ => forgedIn bad t ++ forgedIn bad b
  | .letE _ t v b _ => forgedIn bad t ++ forgedIn bad v ++ forgedIn bad b
  | .mdata _ b | .proj _ _ b => forgedIn bad b
  | _ => #[]

/-- The fingerprint of a type on a closed list: its structural hash (`Expr.hash`) mixed with the
64-bit hash of its printed form, so that a changed type gives another fingerprint. -/
def typePrint (t : Expr) : UInt64 := mixHash t.hash (toString t).hash

/-- The faults of the closed list `listed` of the declarations of module `m` (`Guarded.homeDecls`
with `withType`, else `Guarded.refDecls`, each as `(name, fingerprint of its type)`; the
fingerprint ignored for the second): every declaration of `m` is listed (with the fingerprint of
its type, `typePrint`, for the first) except theorems, constructors and recursors (the kernel
makes those only with their inductive type, which is listed) and those `skip` holds of; every
listed name is declared there.
Names are compared without the private prefix, and only declarations of `m` count, so a name
that a metaprogram declares elsewhere is not one of them. -/
def closedFaults (env : Environment) (m : Name) (listed : Array (String × UInt64))
    (withType : Bool) (skip : Name → Bool) (field : String) : Array String := Id.run do
  let mut out := #[]
  let mut seen : Array String := #[]
  for n in moduleConsts env m do
    let some ci := env.find? n | continue
    if ci matches .thmInfo _ | .ctorInfo _ | .recInfo _ || skip n then continue
    let user := (privateToUserName n).toString
    seen := seen.push user
    match listed.find? (·.1 == user) with
    | none =>
      out := out.push s!"{user}: declared in {m} and not on its list ({field}): add it there \
        deliberately (`lake exe ideil-proofs-check --closed` prints the list)"
    | some (_, h) =>
      if withType && h != typePrint ci.type then
        out := out.push s!"{user}: its type is not the one on the list of {m} ({field}): \
          change the list deliberately"
  for (n, _) in listed do
    unless seen.contains n do
      out := out.push s!"{n}: on the list of {m} ({field}) but not declared there (stale)"
  return out

/-! ### The check -/

/-- The faults of the guarded state `g` in `env`, whose walked code is the modules under the
roots `own` (and whose plain data types are those of the modules under `data`, `dataFault?`);
`tool` is the set of the toolchain's modules (`toolchainModules`). `home` is the module of
`g.type`. Each rule is decided exactly on the elaborated declarations, and none trusts what a
metaprogram of the walked code can set: no tag (an auxiliary recursor's, `noConfusion`'s, a
matcher's), no name shape, no side table other than the attributes the compiler reads, which are
read from each module's own entries (`namesOf`, `compiledFaults`).

1. What a declaration names is `namesOf`: its type, its value, and what the compiler can run for
   it (`implemented_by`, its initializer, `_unsafe_rec`). Rules 3, 4, 7, 10 and 11 use it.
2. The constructor of `g.type` is private. The reference is exactly the private name of `g.ref`
   in `g.refModule` (`Lean.mkPrivateNameCore`), declared there, its type is exactly
   `IO.Ref g.type`, and no other constant of `env` has `g.ref` as its user name. Its initializer
   is exactly `IO.mkRef` of the starting value (`initValue`).
3. Every declaration of the walked code that names the reference is in its module, names it only
   in its value, and uses it only in the three forms of `useFaults`, with the standard instances
   of `IO`. Every declaration counts: unsafe, partial and private ones, a target of
   `implemented_by`, a declaration that a macro, a metaprogram or a name past `private` made.
4. No declaration of the walked code outside `home`, of any kind (theorems and `Prop`-valued
   instances included), names a declaration of `home` that names the state (`taintOf`), except
   `g.type`, `g.run`, `g.runGet` and `g.readers`; the starting value `g.start` only in the
   reference's initializer.
5. The operations are plain data (`opFaults`), and `g.run` and `g.runGet` have exactly the types
   `runType` and `runGetType`.
6. `g.runThm` and `g.runGetThm` are theorems whose statements are exactly `runStatement` and
   `runGetStatement`.
7. Compiled code replaces nothing (`replacedBy?`) that `g.run`, `g.runGet` or the starting value
   reach outside the toolchain (through `namesOf`), nor `ST.Ref.get`, `modify` or `modifyGet`.
8. Outside `home`, no declaration of the walked code has a type that names `g.type` or a type
   that holds one (`holdingTypes`), and no such type is defined there, whatever its kind or tag,
   except the reference, its initializer and the proof that its type is inhabited.
9. No declaration of the walked code forges a value (`forgers`) of or from a type that names the
   state or a type that holds one.
10. Nothing near the state has compiled code of its own (`replacedBy?`, an `extern` of any kind
    or an `export`): not the
    reference, its initializer, a declaration of `home` or of `g.refModule`, nor a declaration
    that names (`namesOf`) the state, a type that holds one, the reference or the interpreters.
    The compiler's constructor index (`compilerCtorIdx`) is not such code.
11. `home` and `g.refModule` hold no `unsafe` declaration (the compiler's constructor index
    aside), and no `unsafe` declaration of the walked code names the state, a type that holds
    one, the reference, the interpreters or a declaration of `home`. Safe code reaches unsafe code
    only through an unsafe declaration (the kernel's rule, `unsafe` blocks and `partial`
    definitions included) or a compiled replacement (`compiledFaults`), so a generic cast used at
    the state is refused where it is used.
12. The declarations of `home` and of `g.refModule` are exactly the closed lists
    `g.homeDecls` (with the hash of each type) and `g.refDecls` (`closedFaults`). A list that is
    `none` is not checked; with `required`, that is a fault.

With `required`, a guarded type missing from `env` is a fault; otherwise it is skipped. -/
def guardFaults (env : Environment) (tool : NameSet) (own data : Array Name) (g : Guarded)
    (required : Bool) : Array String := Id.run do
  let csimps := rewritten env
  let some (.inductInfo ti) := env.find? g.type
    | return if required then #[s!"{g.type}: not found, so its writes are not checked"] else #[]
  let modOf (n : Name) : Option Name :=
    (env.getModuleIdxFor? n).map (env.header.moduleNames[·.toNat]!)
  let some home := modOf g.type | return #[s!"{g.type}: no module"]
  let mut out := #[]
  for c in ti.ctors do
    unless isPrivateName c do
      out := out.push s!"{g.type}: its constructor {c} is public, so code outside its module can \
        make a state that no operation made"
  -- the reference: exactly one constant with its user name, the private one of its module
  let want := mkPrivateNameCore g.refModule g.ref
  let refs := env.constants.fold (init := #[]) fun acc n _ =>
    if privateToUserName n == g.ref then acc.push n else acc
  let pick := if env.contains want then some want else refs.find? (modOf · == some g.refModule)
  let some ref := pick
    | return out.push s!"{g.ref}: not found in {g.refModule}, so its uses are not checked"
  for n in refs do
    unless n == ref do
      out := out.push s!"{n}: a second constant named {g.ref} (in {(modOf n).getD .anonymous}), \
        beside the reference of {g.refModule}; only one constant may have that name"
  let refMod := modOf ref
  unless refMod == some g.refModule do
    out := out.push s!"{g.ref}: declared in {refMod.getD .anonymous}, not in {g.refModule}"
  unless isPrivateName ref do
    out := out.push s!"{g.ref}: the reference is not private"
  if let some ci := env.find? ref then
    unless ci.type == mkApp (mkConst ``IO.Ref) (mkConst g.type) do
      out := out.push s!"{g.ref}: its type is not exactly IO.Ref {g.type}"
  let init? := getInitFnNameFor? env ref
  match init? >>= env.find? with
  | some ci =>
    unless ci.value? == some (initValue g) && modOf ci.name == some g.refModule do
      out := out.push s!"{g.ref}: its initializer is not exactly `IO.mkRef` of the starting \
        value {g.start} in {g.refModule} (a `do` block, a hook or a call could hand the fresh \
        reference out); write `private initialize {g.ref.componentsRev.head!} : IO.Ref \
        {g.type} ← IO.mkRef \{}`"
  | none => out := out.push s!"{g.ref}: no initializer found"
  -- the reference, its initializer and the proof that its type is inhabited may name the state
  -- in their types: nothing else outside the state's module may
  let inhabited := ref ++ `_proof_1
  let inhabitedOk := (env.find? inhabited).any fun ci => ci matches .thmInfo _ &&
    ci.type == mkApp (mkConst ``Nonempty [1])
      (mkApp2 (mkConst ``ST.Ref) (mkConst ``IO.RealWorld) (mkConst g.type))
  let holders : Array Name := #[ref] ++ init?.toArray ++ (if inhabitedOk then #[inhabited] else #[])
  -- (a module the toolchain ships imports none of the walked code, so it cannot name the state)
  let walked (n : Name) : Bool := isOwnConst env own n && !inToolchain env tool n
  let held := holdingTypes env walked g home
  let taint := taintOf env g home
  let holds (e : Expr) : Bool := e.getUsedConstants.any fun c => held.contains c || taint.contains c
  let allowed : Array Name := #[g.type, g.run, g.runGet] ++ g.readers
  let homeConsts := moduleConsts env home
  -- near the state: what names it, a type that holds it, the reference or the interpreters
  let near (c : Name) : Bool := held.contains c || c == ref || c == g.run || c == g.runGet
  -- the compiler's constructor index of a type: its own compiled code, not a replacement
  let ctorImpl (n : Name) : Bool := match n with
    | .str c "_impl" => compilerCtorIdx env c n && Compiler.getImplementedBy? env c == some n
    | _ => false
  -- the types of the state's content, and the compiled code of every implemented_by
  let content := contentTypes env walked g
  let impls : NameSet := (List.range env.header.moduleNames.size).foldl (init := {}) fun acc i =>
    (Compiler.implementedByAttr.ext.getModuleEntries env i).foldl (init := acc) fun acc (_, t) =>
      acc.insert t
  -- the holding types outside the state's module that are faults themselves
  let mut faultedTypes : NameSet := {}
  for (n, ci) in env.constants.toList do
    if !walked n then continue
    let user := privateToUserName n
    let some m := modOf n | continue
    let names := namesOf env n
    let value? := ci.value? (allowOpaque := true)
    let valueConsts := (value?.map (·.getUsedConstants)).getD #[]
    -- rule 9: forging
    if valueConsts.any (forgers.lookup · |>.isSome) then
      for c in ((value?.map (forgedIn holds)).getD #[]).toList.eraseDups do
        out := out.push s!"{user}: casts a value with {c} to or from a type that names {g.type}"
    -- rule 10: no compiled code of its own near the state
    let isNear := n == ref || init? == some n || m == home || m == g.refModule || names.any near
    if m == home && ((getInitFnNameFor? env n).isSome || isIOUnitInitFn env n) then
      out := out.push s!"{user}: an initializer in {home}, which holds no reference and runs \
        nothing at start"
    if isNear && !ctorImpl n then
      if let some how := (replacedBy? env csimps n).orElse fun _ =>
          if isExtern env n then some "extern" else
          (getExportNameFor? env n).map (s!"exported as {·}") then
        out := out.push s!"{user}: compiled code replaces it ({how}); nothing in {home} or \
          {g.refModule}, and nothing that names the state, a type that holds one, the reference \
          or the interpreters, may have compiled code of its own"
    -- rule 13: no compiled code of its own reaches the state's content
    let ctorIndex := (Compiler.getImplementedBy? env n).any (compilerCtorIdx env n ·)
    let ownCode := isExtern env n || (getExportNameFor? env n).isSome ||
      ((Compiler.getImplementedBy? env n).isSome && !ctorIndex) ||
      (impls.contains n && !ctorImpl n) || (ci.isUnsafe && !ctorImpl n)
    if ownCode then
      if let some c := names.find? content.contains then
        out := out.push s!"{user}: has compiled code of its own (an extern, an export, an \
          implemented_by or unsafe code) and names {privateToUserName c}, a type of the content \
          of {g.type} that the readers hand out: C or unsafe code given one could write the live \
          state in place"
    -- rule 11: no unsafe code near the state
    if ci.isUnsafe && !ctorImpl n then
      if m == home || m == g.refModule then
        out := out.push s!"{user}: unsafe, in {m}, where no declaration may be unsafe"
      else if let some c := names.find? fun c => near c || homeConsts.contains c then
        out := out.push s!"{user}: unsafe, and names {privateToUserName c}: no unsafe code may \
          name {g.type}, a type that holds one, the reference, the interpreters or a declaration \
          of {home}"
    if n == ref then continue
    -- rule 3: the uses of the reference
    if names.contains ref then
      if some m != refMod then
        out := out.push s!"{user}: names {g.ref} outside its module ({m})"
      if ci.type.getUsedConstants.contains ref then
        out := out.push s!"{user}: names {g.ref} in its type"
      else if !valueConsts.contains ref then
        out := out.push s!"{user}: names {g.ref} through an attribute (implemented_by, \
          initialize or _unsafe_rec), not in its value"
      if let some v := value? then
        out := out ++ (useFaults g ref v).map (s!"{user}: " ++ ·)
    -- (the generated proof that the reference's type is inhabited is erased from compiled code)
    if m == home || (inhabitedOk && n == inhabited) then continue
    -- rule 8: what a type outside the state's module can hold
    if !holders.contains n then
      let typeHeld := ci.type.getUsedConstants.filter held.contains
      if held.contains n then
        faultedTypes := faultedTypes.insert n
        out := out.push s!"{user}: a type that holds a {g.type}, defined outside {home}: keep \
          the state's values in {home}"
      else if !typeHeld.isEmpty then
        -- (a declaration whose type names only holding types that are faults already, such as
        -- their recursors and projections, is part of their fault)
        unless typeHeld.all faultedTypes.contains && modOf typeHeld[0]! == some m do
          out := out.push s!"{user}: its type names {privateToUserName typeHeld[0]!}, which is or \
            holds a {g.type}; outside {home} only the reference may hold one"
    -- rule 4: what it names of the state's module
    let mut named : Array Name := #[]
    for u in names do
      if taint.contains u && !allowed.contains u && !named.contains u then
        named := named.push u
        if u == g.start then
          unless init? == some n do
            out := out.push s!"{user}: names the starting value {g.start}, which only the \
              initializer of {g.ref} may name"
        else
          out := out.push s!"{user}: names {privateToUserName u}, which can make or hold a \
            {g.type}, outside {home} (only {allowed.toList} may be named there)"
  -- rule 12: the closed lists of the two modules
  match g.homeDecls with
  | some l => out := out ++ closedFaults env home l true (fun _ => false) "ProofsCheck.Closed"
  | none => if required then out := out.push s!"{home}: no closed list (homeDecls)"
  match g.refDecls with
  | some l =>
    out := out ++ closedFaults env g.refModule (l.map (·, 0)) false (init? == some ·)
      "ProofsCheck.Closed"
  | none => if required then out := out.push s!"{g.refModule}: no closed list (refDecls)"
  -- the operations and the interpreters
  out := out ++ opFaults env data g
  for (n, want) in [(g.run, runType g), (g.runGet, runGetType g)] do
    match env.find? n with
    | some (.defnInfo d) =>
      unless d.type == want do
        out := out.push s!"{n}: its type is not exactly `{want}`"
    | _ => out := out.push s!"{n}: not a definition"
  let reach := [g.run, g.runGet, g.start].foldl (init := #[]) fun acc c =>
    acc ++ reached (!inToolchain env tool ·) (namesOf env) #[c]
  for c in [``ST.Ref.get, ``ST.Ref.modify, ``ST.Ref.modifyGet] ++ reach.toList.eraseDups do
    if let some how := replacedBy? env csimps c then
      out := out.push s!"{privateToUserName c}: compiled code replaces it ({how}), and the \
        interpreters or the starting value reach it"
  -- the theorems
  let v? := (env.find? g.view).bind fun ci => match ci.type with
    | .forallE _ _ b _ => if b.hasLooseBVars then none else some b
    | _ => none
  match v? with
  | none => out := out.push s!"{g.view}: not a function of one {g.type}"
  | some v =>
    for (n, want) in [(g.runThm, runStatement g v), (g.runGetThm, runGetStatement g v)] do
      match env.find? n with
      | some (.thmInfo t) =>
        unless t.type == want do
          out := out.push s!"{n}: its statement is not exactly `{want}`"
      | _ => out := out.push s!"{n}: no such theorem"
  return out

/-- The closed lists of `g` as `env` has them (the selection of `closedFaults`): the
declarations of the state's module with the hash of each type, and those of the reference's
module without the reference's initializer, each sorted. -/
def closedLists (env : Environment) (g : Guarded) : Array (String × UInt64) × Array String :=
  let keep (ci : ConstantInfo) : Bool := !(ci matches .thmInfo _ | .ctorInfo _ | .recInfo _)
  let home := ((env.getModuleIdxFor? g.type).map (env.header.moduleNames[·.toNat]!)).getD
    .anonymous
  let init? := getInitFnNameFor? env (mkPrivateNameCore g.refModule g.ref)
  let hs := (moduleConsts env home).filterMap fun n => (env.find? n).bind fun ci =>
    if keep ci then some ((privateToUserName n).toString, typePrint ci.type) else none
  let rs := (moduleConsts env g.refModule).filterMap fun n => (env.find? n).bind fun ci =>
    if keep ci && init? != some n then some (privateToUserName n).toString else none
  (hs.qsort (·.1 < ·.1), rs.qsort (· < ·))

/-- The faults of the guarded states `gs` in `env` (`guardFaults`, walked code under the roots
`own`, plain data types under `data`, `tool` the toolchain's modules). With `required`, a guarded
type missing from `env` is a fault. -/
def coverFaults (env : Environment) (tool : NameSet) (own data : Array Name) (gs : Array Guarded)
    (required : Bool) : Array String :=
  gs.flatMap (guardFaults env tool own data · required)

/-- The reference of one of the guarded states `gs` that the C source `src` names by its compiled
symbol (its name mangled as the compiler names its global, `Name.mangle`), or `none`. C code that
names it could write the reference past the rules, which read only Lean declarations. -/
def cNamesRef (src : String) (gs : Array Guarded) : Option Name :=
  gs.findSome? fun g => if (src.splitOn (g.ref.mangle "")).length > 1 then some g.ref else none

/-- The C sources under `dir` (`.c`, `.m`, `.h`) that name the compiled symbol of the reference of
one of the guarded states `gs` (`cNamesRef`). -/
def cFaults (dir : System.FilePath) (gs : Array Guarded) : IO (Array String) := do
  unless ← dir.isDir do return #[s!"{dir}: not found, so the C sources are not read"]
  let mut out := #[]
  for e in ← dir.readDir do
    unless [".c", ".m", ".h"].any (e.fileName.endsWith ·) do continue
    if let some r := cNamesRef (← IO.FS.readFile e.path) gs then
      out := out.push s!"{e.path}: names the compiled symbol of the reference {r}"
  return out

/-! ## Writing the chapter and the index -/

/-- The repository path of a module of the package: `proofs/IdeilProofs/Core/Undo.lean`. -/
def sourcePath (m : Name) : String :=
  "proofs/" ++ "/".intercalate (m.components.map (·.toString)) ++ ".lean"

/-- The folder of a module's page in the chapter, below `Proved-Properties/`: the module's name
with `-` between its components (`IdeilProofs-Core-Undo`). The Verso chapter names it as the
section's `file`, and the pages the release writes use the same folder, so a link of the manual
into a group page reaches it in both. -/
def pageOf (m : Name) : String :=
  "-".intercalate (m.components.map (·.toString))

/-- A code fence longer than every run of backticks in `s` (at least three). -/
def fenceFor (s : String) : String := Id.run do
  let mut best := 0
  let mut run := 0
  for c in s.toList do
    if c == '`' then run := run + 1; best := max best run else run := 0
  return "".pushn '`' (max 3 (best + 1))

/-- The chapter's opening text (Verso markup), given the counts it states. -/
def intro (nThm nMod : Nat) : String :=
  s!"IDEiL has theorems about its own code. They are properties of its definitions, stated and
proved in Lean about those definitions as the source of IDEiL defines them. The reach gate
(`lake exe ideil-reach check`) checks each statement against what the shipped programs run:

* Most theorems are about definitions that a shipped program runs.
* Some theorems are about a definition of IDEiL that no shipped program refers to. Examples are a
  fold that is written in `proofs/`, and a property of the drawing of the GUI that no program
  calculates. `LeanTests/Reach/Allow.lean` names each of these theorems, with the reason.
* Some theorems are lemmas about the operations of Lean itself on strings, lists, arrays and
  characters that the code of IDEiL uses.

The README of the repository gives the number of each kind. The gate makes sure that these
numbers agree with the list of theorems (`lake exe ideil-reach counts --check`).

The theorems are in a separate Lake package, `proofs/`. This package requires IDEiL, and IDEiL
never imports it. Thus the build of the app does not include them, and the modules of IDEiL itself
hold no theorems. This chapter lists all {nThm} public theorems, in {nMod} groups. The lemmas that
the proofs share (`IdeilProofs.Support`) and private lemmas are checked in the same way, but are
not listed.

A theorem covers what its statement says about the logical value of the definition. The app runs
that definition compiled. In compiled code, native implementations replace parts of the library of
core Lean, and IDEiL trusts these implementations here. No theorem is about a constant of IDEiL
that compiled code replaces (`implemented_by`, `extern` on a definition, `csimp`, a `partial`
definition). The gate refuses such a theorem. Outside the toolchain, the gate refuses each
`export`, in IDEiL and in the packages that it uses. It refuses each `csimp` lemma, except those
of one module of leancad (`LeanKernel.Quick`), which the check lists with their reasons. Each of
these lets compiled code run an operation of Lean in place of a function of that module, and
Lean's kernel checked that the two are equal. The gate also refuses each `implemented_by`,
except the constructor index that the compiler makes and the replacements that the check lists
with their reasons. The check pins the code of each of these replacements and of each `unsafe`
declaration, and the lemmas and the functions of the listed rewrites. An `extern` must bind an
`opaque` to a C function that a file under `c/` defines, and the check keeps a closed list of
these bindings. Thus IDEiL trusts the compiled code of the toolchain, the C code and the listed
replacements, and no theorem reaches one of these replacements. The compiler runs a recursive
definition from a copy of its equations that Lean makes, and IDEiL trusts this copy as
part of the toolchain. For code in C, the statement is about a Lean model of the C expression.
Code can read
the disk or serve requests. For such code, the statement is about a model of the disk or of the
state of the server, as each group says.

The code of IDEiL calls the string and array operations of Lean itself. For these calls, a theorem
is about the definitions of Lean for the operations. The running app uses the C implementations of
the same operations in the runtime instead. For example, take the theorems about the cut of a line
at a column (`Text.splitAtCol`) and about `String.extract`. They are about the model of Lean for
those operations, not about the C code that runs. That the two agree is a promise of Lean, not a
theorem here. The check on the real path is the differential editor test
(`LeanTests/EditDiff.lean`). This test runs the editor through the compiled operations and
compares each step with a model that uses lists of characters.

The `proofs` stage of the test gate of IDEiL (`scripts/proofs-check.sh`) checks the theorems on
each run:

* The stage runs in a sealed build (`scripts/sealed-build.sh`). For each run, the script makes a
  new private directory. It writes only the tracked sources of the checked libraries into it, each
  file from its git blob. It accepts only Lean sources, the C sources of `c/` and a short list of
  files. It refuses a build folder, a hidden file and a compiled file, so the commit cannot bring
  its own build output. The script makes the build folders itself, and they are empty. It puts
  each package that IDEiL requires there at its pinned revision,
  from the git objects of the package. Each program runs there with a clean environment and the
  pinned toolchain. Before a program of the toolchain runs, the script compares each file of the
  toolchain with its pinned digest (`scripts/toolchain-pins.txt`). Before and after the build, no
  folder on the search path of Lean other than the toolchain's has an entry with the name of a
  module root of the toolchain (`Init`, `Std`, `Lean`, `Lake`), so these modules come only from
  the toolchain.
* Before Lake runs, the stage compares the lakefiles of the packages that IDEiL requires with
  their pinned digests.
* The stage builds the checker before it builds code of IDEiL, and it runs a copy of the checker
  that it keeps outside the tree.
* Lake names the source file of each module that it builds. Before the build, the checker reads
  those files with the parser of the Lean toolchain. Each node of each command must have a kind on
  a closed list. A file with a different node must be pinned by its digest. Each regular initializer
  must make a reference or match a pinned initializer of the CAD compiler plugin.
  The stage fails when a name of a checked module is also
  in another source folder, or when a symbolic link is on the path to a checked file.
* The package and the product programs are built in the sealed directory, with warnings as
  errors. The script then writes the SHA-256 of each built file into a seal manifest.
* The release script (`scripts/release-build.sh`) makes the app bundle in three phases. First, a
  sandbox runs the steps that this check does not read: the pictures, the manual, the books and
  the generator. These steps can write only to their own folder. They can read their own folder,
  the Lean toolchains and the system, but not the other files of the home folder, the shared
  temporary folder or other volumes. Then the sealed build runs. Then trusted scripts put the
  bundle together from the sealed programs. A trusted script removes the pages of this chapter
  that the sandboxed manual build made. It then writes each page of this chapter from the verdict
  of the sealed build. Each statement as Lean printed it in the process of the verdict is in a box
  under the caption \"Statement, as Lean printed it\". The docstrings are in a different box under
  the caption \"Description by the authors. Not checked.\" As its last step, the release script
  compares each program of the bundle with its digest in the seal manifest, and each page of this
  chapter with the pages that the verdict gives, in the bundle and in the disk image. It prints the
  result of this final verification. In the app, Help ▸ Proved Properties opens this chapter as an
  ordinary page of the manual. The app makes no claim of its own about these pages, and the code of
  the app is not in the trusted base of the check. In a release, the first page of this chapter
  names the source tree of the release and gives the commands that check these pages against the
  verdict. The pages of each group are the same as those of the published chapter for the same
  source tree.
* The check says nothing about the generator library and the other data of the bundle, except
  this chapter. The other pages of the manual are documentation, not checked claims. It says
  nothing about what the engine processes do with the code of a project. The tests of the gate run
  on the build of the developer, not on the sealed build. Only the release gives the guarantee of
  the check, because the gate runs near tests that have no sandbox.
* The process that gives the verdict reads only the data of the built modules. It runs no code
  of these modules. It makes all checks first. Only when no check failed, it prints the statements,
  with the tables of the `Init` modules of the toolchain alone, and writes the chapter.
* Each declaration of the built modules is exported with all that it uses. Then con-leche, the
  second checker of the editor of IDEiL, checks it in its own process. Thus no proof stands only on
  the word of the process that elaborated it.
* The axioms of each declaration are read from the built environment, as `#print axioms` reads
  them. They are compared with an allow-list of the three standard axioms of Lean: `propext`,
  `Classical.choice` and `Quot.sound`. Thus this step fails on a `sorry`, which rests on the axiom
  `sorryAx`. It also fails on an axiom declared in the package. It also fails on a proof by
  `native_decide`, which declares an axiom that trusts the compiled code that evaluated the
  statement.
* The sources are also scanned, examples included. The stage fails on `sorry`, `native_decide`,
  `bv_decide`, the options that hide a `sorry` or skip the kernel, and metaprograms that add
  declarations. It also fails on a theorem without a docstring.
* The texture caches of the GUI change only through operations. Each change is a value of a
  closed type of operations (`IdeilGui.CacheState.Op` and `IdeilGui.CacheState.OpGet`). The
  function `run` or `runGet` carries out the operation. The stage fails when the theorem of `run`
  or of `runGet` does not have exactly this statement: for each operation and each state, the
  view after the operation is the view before it, or it has a larger generation.
* The stage reads each declaration of the two builds of the GUI. It fails when a declaration
  breaks a rule of the caches. The constructor of the state must be private. The reference that
  holds the caches must have the exact private name of `IdeilGui.Caches.state`, and no other
  constant can have its name. The reference must start as `IO.mkRef \{}` exactly. Each use of the
  reference must be in its module, and in one of three forms, with the standard instances of
  `IO`. A read gives the state to a function that only applies the listed projections to it. A
  write is `modify` with `run op`, or `modifyGet` with `runGet op`. The fields of an operation
  must be plain data, so an operation cannot hold a state or a function. Outside the module of
  the state, a declaration can use only the type, `run`, `runGet` and the projections. Only the
  initializer of the reference can use the starting state. Outside that module, only the
  reference, its initializer and the proof that its type has a value can have a type that holds
  a state. No Lean code outside the toolchain can cast a value to or from a state. Near the
  state, no declaration can have compiled code of its own, and no `unsafe` declaration can name
  the state. The module of the state and the module of the reference must hold exactly the
  declarations of two lists in the check. Code with compiled code of its own cannot use a type
  of the content of the caches. The stage also scans the C files for the name of the reference.
  It does not read C code in other ways. It does not compare the compiled code with a new
  compilation of the declarations.

Each entry shows the statement of the theorem, which is what it proves, and its docstring. The
docstring says the same in words, and tells where the property stops. Where the two are different,
the statement is what the kernel checked. *About* names the modules of IDEiL whose definitions
the statement mentions. The chapter is generated from
the package (`bash scripts/proofs-check.sh --update`). New pure code is written so that properties
like these can be proved about it (`docs/STYLE.md`, \"Pure code\")."

/-- `n` in hexadecimal, sixteen digits. -/
def hex (n : UInt64) : String :=
  let d := Nat.toDigits 16 n.toNat
  String.ofList (List.replicate (16 - d.length) '0' ++ d)

/-- The Verso source of the chapter. -/
def chapter (r : Report) : String := Id.run do
  let nThm := r.mods.foldl (· + ·.thms.size) 0
  let mut s := "/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import Manual.Meta
import Manual.ApiMeta
"
  for m in r.mods do
    s := s ++ s!"import {m.name}\n"
  s := s ++ "
-- GENERATED by `bash scripts/proofs-check.sh --update` from the modules under
-- proofs/IdeilProofs/. Do not edit: regenerate.
-- Hash of the statements and docstrings shown: " ++ hex r.shown ++ " (a change to one changes
-- this file, which the manual's build fingerprint covers).

open Verso.Genre Manual
open IdeilManual

#doc (Manual) \"Proved Properties\" =>
%%%
tag := \"proved-properties\"
%%%

" ++ intro nThm r.mods.size ++ "\n"
  for m in r.mods do
    s := s ++ s!"
# {m.title}
%%%
tag := \"proved-{m.name}\"
file := \"{pageOf m.name}\"
%%%

\{apiSource \"{sourcePath m.name}\" 1}
"
    unless m.body.isEmpty do
      let f := fenceFor m.body
      s := s ++ s!"\n{f}apiMarkdown\n{m.body}\n{f}\n"
    for t in m.thms do
      s := s ++ s!"\n\{apiSource \"{sourcePath m.name}\" {t.line}}\n\n\{docstring {t.name}}\n"
      unless t.about.isEmpty do
        let refs := t.about.toList.map fun a => s!"\{ref \"api-{a}\"}[`{a}`]"
        s := s ++ "\n*About:* " ++ ",\n".intercalate refs ++ "\n"
  return s

/-- The index `scripts/api-coverage.sh` reads: a comment line, then one row per theorem and
IDEiL module it is about, sorted. -/
def index (r : Report) : String := Id.run do
  let mut rows : Array String := #[]
  for m in r.mods do
    for t in m.thms do
      for a in t.about do
        let short := t.name.componentsRev.headD .anonymous
        rows := rows.push s!"{a}\t{m.name}\t{m.title}\t{short}"
  let head := "# IDEiL module, proofs module, its title, theorem: written by \
    `bash scripts/proofs-check.sh --update`; scripts/api-coverage.sh reads it.\n"
  return head ++ "".intercalate ((rows.qsort (· < ·)).toList.map (· ++ "\n"))

/-- The theorems and the IDEiL definitions each statement mentions, which the reach gate checks
a shipped program runs (`lake exe ideil-reach check`): a comment line, then one row per theorem,
`<theorem>\t<definition> <definition> …` (empty after the tab when it mentions none), sorted. -/
def subjectsIndex (r : Report) : String := Id.run do
  let mut rows : Array String := #[]
  for m in r.mods do
    for t in m.thms do
      rows := rows.push s!"{t.name}\t{" ".intercalate (t.subjects.toList.map toString)}"
  let head := "# theorem, the IDEiL definitions its statement mentions: written by \
    `bash scripts/proofs-check.sh --update`; lake exe ideil-reach check reads it.\n"
  return head ++ "".intercalate ((rows.qsort (· < ·)).toList.map (· ++ "\n"))

/-- The options the chapter's statements are printed with: the defaults, with field notation off
(`pp.fieldNotation`). Without the class table of the environment's extensions, which the verdict
process does not load, field notation would print the projection of a class instance (`LE.le`)
as a field of the instance; with it off, every projection prints as an application. -/
def printOptions : Options :=
  ({} : Options).setBool `pp.fieldNotation false

/-- `dst` with the state of the persistent extension `ext` taken from `src`. -/
def copyExtState {α β σ : Type} [Inhabited σ] (ext : PersistentEnvExtension α β σ)
    (src dst : Environment) : Environment :=
  ext.setState dst (ext.getState src)

/-- The `Init` modules the pinned toolchain ships, read from `pins` (the text of
`scripts/toolchain-pins.txt`, whose every file the sealed build checked against the toolchain
before it ran any of them): each listed `lib/lean/Init.olean` and `lib/lean/Init/….olean`, as a
module name. -/
def pinnedInitModules (pins : String) : NameSet := Id.run do
  let mut out : NameSet := {}
  for line in pins.splitOn "\n" do
    let some path := (line.splitOn "  ")[1]? | continue
    unless path == "lib/lean/Init.olean" ||
        (path.startsWith "lib/lean/Init/" && path.endsWith ".olean") do continue
    let rel := (path.drop "lib/lean/".length).dropEnd ".olean".length
    out := out.insert (".".intercalate (rel.toString.splitOn "/")).toName
  return out

/-- The module roots the toolchain ships (`Init`, `Std`, `Lean`, `Lake`, …): the folders and the
`.olean` files directly in its library folder `lib`, by the name before their first `.`. -/
def toolchainRoots (lib : System.FilePath) : IO NameSet := do
  let mut out : NameSet := {}
  for e in ← lib.readDir do
    if (← e.path.isDir) || e.fileName.endsWith ".olean" then
      out := out.insert ((e.fileName.splitOn ".").headD "").toName
  return out

/-- The faults of where the modules of `env` with a root of the toolchain (`Init`, `Std`, `Lean`,
`Lake`, …) were read from: each must resolve, on the current search path, to a file under the
toolchain's library folder `lib`. A module of such a name found elsewhere (a stand-in `Init`
under a package's build folder, which Lake puts before the toolchain) is a fault. -/
def toolchainRootFaults (env : Environment) (lib : System.FilePath) : IO (Array String) := do
  let roots ← toolchainRoots lib
  let libReal := (← IO.FS.realPath lib).toString ++ "/"
  let mut out := #[]
  for m in env.header.moduleNames do
    unless roots.contains m.getRoot do continue
    match ← (findOLean m).toBaseIO with
    | .ok p =>
      let real := match ← (IO.FS.realPath p).toBaseIO with
        | .ok r => r.toString
        | .error _ => p.toString
      unless real.startsWith libReal do
        out := out.push s!"{m}: a module named like the toolchain's, read from {real}, not from \
          the toolchain's {lib}"
    | .error e => out := out.push s!"{m}: not found on the search path ({e})"
  return out

/-- The printing step's import, for the environment `env` of the theorems' modules as data (no
extension loaded): the search path is set to `libs` and nothing else; `pins` (the text of
`scripts/toolchain-pins.txt`) names the `Init` modules (`pinnedInitModules`), and the modules that
`import root` reads must be exactly those and the modules `extra`, each found under one of `libs`
(by real paths). This is checked by an import without initializers first, so a difference stops
the step before any initializer is enabled (`.error` with the reason). Then initializers are
enabled and `root` is imported with its extensions loaded, and the tables of the pretty printer
that its modules fill (delaborators, unexpanders, formatters, parenthesizers, the parser tables and
coercions) are copied into `env`. `printEnv` is this with the toolchain's `Init` alone; the
self-test runs it with a planted module of its own as `root` (`ProofsPlanted.InitMark`), whose
initializer leaves a marker file, to see whether an initializer ran.

Loading extensions needs initializers enabled: `importModules (loadExts := true)` runs the `[init]`
declarations (`runInitAttrs`) and refuses to run when they are not enabled. The flag
(`isInitializerExecutionEnabled`) is set by `enableInitializersExecution` and cleared again at the
end of every `importModules` (`withImporting` in `Lean/ImportingFlag.lean` sets it to `false` in its
`finally`), so after the import it reads `false` whatever the import did; the self-test therefore
observes the marker file, not the flag. -/
def printEnvWith (env : Environment) (pins : String) (root : Name) (extra : Array Name)
    (libs : List System.FilePath) : IO (Except String Environment) := do
  let pinned := pinnedInitModules pins
  if pinned.isEmpty then
    return .error "the toolchain's pins list no Init module"
  let want := extra.foldl (·.insert ·) pinned
  searchPathRef.set libs
  let mut reals : Array String := #[]
  for l in libs do
    if let .ok r ← (IO.FS.realPath l).toBaseIO then reals := reals.push (r.toString ++ "/")
  for m in want do
    let ok ← match ← (findOLean m).toBaseIO with
      | .ok p => match ← (IO.FS.realPath p).toBaseIO with
        | .ok r => pure (reals.any (r.toString.startsWith ·))
        | .error _ => pure false
      | .error _ => pure false
    unless ok do return .error s!"{m}: not found under {libs}"
  let same (e : Environment) : Bool :=
    e.header.moduleNames.size == want.size && e.header.moduleNames.all want.contains
  unless same (← importModules #[{ module := root }] {}) do
    return .error s!"the modules of `import {root}` are not the toolchain's pinned Init modules"
  unsafe enableInitializersExecution
  let init ← importModules #[{ module := root }] {} (loadExts := true)
  unless same init do
    return .error s!"the modules of `import {root}` are not the toolchain's pinned Init modules"
  let mut pe := env
  pe := copyExtState PrettyPrinter.Delaborator.delabAttribute.ext.ext init pe
  pe := copyExtState PrettyPrinter.Delaborator.appUnexpanderAttribute.ext.ext init pe
  pe := copyExtState PrettyPrinter.formatterAttribute.ext.ext init pe
  pe := copyExtState PrettyPrinter.parenthesizerAttribute.ext.ext init pe
  pe := copyExtState PrettyPrinter.combinatorFormatterAttribute.ext init pe
  pe := copyExtState PrettyPrinter.combinatorParenthesizerAttribute.ext init pe
  pe := copyExtState Meta.coeExt.ext init pe
  pe := copyExtState Parser.parserExtension.ext init pe
  return .ok pe

/-- The environment the chapter's statements are printed in: `env`, the theorems' modules as data
(no extension loaded), with the tables of the pretty printer that the toolchain's `Init` modules
fill (`printEnvWith` with `root := Init`, no extra module, and the toolchain's own `lib/lean` of
`findSysroot`, the toolchain the sealed build names, as the only folder of the search path). Every
`Init` module the import reads must be one that `pins` lists, found under that folder, and the set
must be exactly the pinned one, before any initializer is enabled. For a module whose compiled
code is in this process, as every module of `Init` is (the checker is linked with it), the import
with initializers enabled calls that module's compiled initialization function
(`runInitAttrForMod` in `Lean/Compiler/InitAttr.lean`), which already ran when the process started,
and runs no `[init]` declaration through the interpreter. No table holds an entry of a walked
module, so no code of a walked module runs while a statement is printed, and the walked modules'
own notation is printed as applications. This is the last import of the process, and the verdict
calls it only when no fault was found (`verdictOut`). -/
def printEnv (env : Environment) (pins : String) : IO (Except String Environment) := do
  printEnvWith env pins `Init #[] [(← findSysroot) / "lib" / "lean"]

/-- The signature of theorem `n` as Lean prints it in the environment `pe` (`printEnv`): its name,
its binders and its statement (`PrettyPrinter.ppSignature`, lines of at most 100 columns). -/
def statementOf (pe : Environment) (n : Name) : IO String := do
  let ctx : Core.Context := { fileName := "<chapter>", fileMap := default, options := printOptions }
  let (f, _) ← ((PrettyPrinter.ppSignature n).run' {} {}).toIO ctx { env := pe }
  return f.fmt.pretty 100

/-- The text of `intro` as Markdown: Verso's escape `\{` becomes `{`. -/
def introMarkdown (nThm nMod : Nat) : String :=
  (intro nThm nMod).replace "\\{" "{"

/-- The release's chapter as data (`chapter.json`): the chapter's title and introduction, and per
module its name, title, source and the rest of its module docstring, then per theorem its name,
kind, line, the signature Lean printed (`statements`, by name), its docstring, the axioms its
proof rests on, the IDEiL modules it is about and the definitions its statement mentions.
`scripts/proved-pages.py` writes every page of the chapter from this file alone. -/
def chapterJson (r : Report) (statements : NameMap String) : Json := Id.run do
  let nThm := r.mods.foldl (· + ·.thms.size) 0
  let names (xs : Array Name) : Json := Json.arr (xs.map (Json.str ·.toString))
  let groups := r.mods.map fun m => Json.mkObj [
    ("module", Json.str m.name.toString), ("title", Json.str m.title),
    ("source", Json.str (sourcePath m.name)), ("body", Json.str m.body),
    ("theorems", Json.arr (m.thms.map fun t => Json.mkObj [
      ("name", Json.str t.name.toString), ("kind", Json.str "theorem"),
      ("line", toJson t.line), ("statement", Json.str ((statements.find? t.name).getD "")),
      ("doc", Json.str t.doc), ("axioms", names t.axioms), ("about", names t.about),
      ("subjects", names t.subjects)]))]
  return Json.mkObj [
    ("schema", Json.str "ideil-proved-chapter/1"), ("title", Json.str "Proved Properties"),
    ("intro", Json.str (introMarkdown nThm r.mods.size)), ("theorems", toJson nThm),
    ("groups", Json.arr groups)]

/-- The version of IDEiL as the sealed build compiled it: the value of `Ideil.version` in `env`
(read from the module's data, never run), when it is a string literal; otherwise the fault. The
release requires it to equal the version it read from `Ideil/Core/Version.lean`. -/
def versionOf (env : Environment) : Except String String :=
  match env.find? `Ideil.version with
  | some (.defnInfo d) =>
    match d.value.consumeMData with
    | .lit (.strVal v) => .ok v
    | _ => .error "Ideil.version: its value is not a string literal"
  | _ => .error "Ideil.version: no such definition"

/-- The verdict's last steps, in this order, for the report `r` of every check and the theorems'
modules as data `env` (with `Ideil.Core.Version`), all imported with no initializer enabled:

1. the remaining checks: the version the build compiled (`versionOf`) and where the modules with
   a root of the toolchain were read from (`toolchainRootFaults`);
2. the decision: with any fault the verdict is FAIL, its faults and the summary are printed and
   nothing else happens: no file is written into `dir`, `printing` is not called and no
   initializer is enabled;
3. only on PASS, the printing step: `printing` (`printEnv`: the toolchain's `Init`, the last import
   of the process; its refusal is a fault), the statements, then the generated files into `dir`:
   `ProvedProperties.lean`, `proved.tsv`, `proved-subjects.tsv`, `proved-chapter.json` and
   `version.txt`.

`pins` is the text of `scripts/toolchain-pins.txt`; `printing` is the printing step's import
(`printEnv` with `pins`; the self-test gives `printEnvWith` with a planted module whose initializer
leaves a marker file, so it sees whether the step ran). Returns the exit code: 0 PASS, 1 FAIL. -/
def verdictOut (dir : System.FilePath) (r : Report) (env : Environment) (pins : String)
    (printing : Environment → IO (Except String Environment) := (printEnv · pins)) :
    IO UInt32 := do
  let nThm := r.mods.foldl (· + ·.thms.size) 0
  let allowed := ", ".intercalate (allowedAxioms.toList.map toString)
  let summary (n : Nat) : String := s!"proofs: {nThm} theorems in {r.mods.size} modules, \
    {r.decls} declarations; axioms allowed: {allowed}; {n} faults"
  let (version, vfault) := match versionOf env with
    | .ok v => (v, #[])
    | .error e => ("", #[e])
  let faults := r.faults ++ vfault ++
    (← toolchainRootFaults env ((← findSysroot) / "lib" / "lean"))
  unless faults.isEmpty do
    for f in faults do IO.println s!"FAIL {f}"
    IO.println (summary faults.size)
    return 1
  let pe ← match ← printing env with
    | .ok pe => pure pe
    | .error e =>
      IO.println s!"FAIL {e}"
      IO.println (summary 1)
      return 1
  let mut statements : NameMap String := {}
  for m in r.mods do
    for t in m.thms do
      statements := statements.insert t.name (← statementOf pe t.name)
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / "ProvedProperties.lean") (chapter r)
  IO.FS.writeFile (dir / "proved.tsv") (index r)
  IO.FS.writeFile (dir / "proved-subjects.tsv") (subjectsIndex r)
  IO.FS.writeFile (dir / "proved-chapter.json") ((chapterJson r statements).pretty 100 ++ "\n")
  IO.FS.writeFile (dir / "version.txt") (version ++ "\n")
  IO.println (summary 0)
  return 0

/-! ## Entry points -/

/-- The roots of IDEiL's own code. -/
def ownRoots : Array Name := #[`Ideil, `IdeilGui]

/-- Imports `mods` and checks them against `allowed`, their sources read from below `root`: the
theorems (`check`, every module the toolchain does not ship walked for compiled replacements),
the compiled code of the modules the toolchain does not ship other than the theorems' own
(`compiledFaults`, with the C symbols `cs`), and the guarded states `cover` that the imports hold
(`coverFaults`, a missing type skipped), with `own` the roots of the code they walk (`ownRoots`,
and the plants' own root in the self-test). The import reads the modules' data only: it loads no
environment extension and runs no initializer, so no code of the walked modules runs in this
process (`importModules` without `loadExts`, and initializers never enabled). -/
def load (mods : Array Name) (allowed : Array Name) (root : System.FilePath) (cs : CSyms)
    (own : Array Name := ownRoots) (cover : Array Guarded := #[]) : IO Report := do
  let env ← importModules (mods.map fun m => { module := m }) {}
  let tool ← toolchainModules env
  let r ← check env allowed mods root (!inToolchain env tool ·)
  let more := compiledFaults env tool cs (isProofsModule ·) ++
    coverFaults env tool own own cover false
  return { r with faults := r.faults ++ more }

/-- The roots of the programs IDEiL builds, each in its product and its test build: the terminal
editor (`ProductMain`, `Main`), the engine (`EngineProductMain`, `EngineTestMain`) and the GUI
(`guiRoots`), then the private launcher, data-only program and compiler plugin. Each is
inspected in a separate environment. The CAD roots supply no theorem subjects. -/
def programRoots : Array Name :=
  #[`ProductMain, `Main, `EngineProductMain, `EngineTestMain] ++ guiRoots ++
    #[`CadEntry, `MeasureMain, `CadView, `CadStartup]

/-- The faults of the programs' code: for each root of `programRoots`, its imports checked for
compiled code outside the toolchain (`compiledFaults`) and for test modules (`testModuleFaults`),
and, for the GUI's two roots, imported with the modules `mods` of theorems, the states `guarded`
(`coverFaults`, each state required). Every declaration of every module a root imports is walked,
whatever its root (`Ideil`, `IdeilGui` or another library of the build), except the theorems' own
(`IdeilProofs`); the plain data types of the operations are those of `ownRoots`. A fault is
reported once, with the first root that has it. So is each allowed rewrite that no program has
(`staleRewrites`). The imports run no initializer. -/
def coverProduct (mods : Array Name) (cs : CSyms) : IO (Array String) := do
  let mut out : Array String := #[]
  let mut seen : Std.HashSet String := {}
  -- (a module's compiled-code faults are its own: each module is read with the first root)
  let mut done : NameSet := {}
  let mut stale := staleRewrites {} (← mkEmptyEnvironment)
  for root in programRoots do
    let gui := guiRoots.contains root
    let env ← importModules ((#[root] ++ if gui then mods else #[]).map fun m => { module := m }) {}
    let tool ← toolchainModules env
    let skip := done
    let mut faults :=
      compiledFaults env tool cs (fun m => isProofsModule m || skip.contains m)
          (root == `CadView || root == `CadStartup) ++
        testModuleFaults env #[`LeanTests]
    if !done.contains rewriteModule && env.header.moduleNames.contains rewriteModule then
      stale := staleRewrites {} env
    done := env.header.moduleNames.foldl (·.insert ·) done
    if gui then
      let roots := env.header.moduleNames.foldl (init := #[]) fun acc m =>
        if m.getRoot == `IdeilProofs || acc.contains m.getRoot then acc else acc.push m.getRoot
      faults := faults ++ coverFaults env tool roots ownRoots guarded true
    for f in faults do
      unless seen.contains f do
        seen := seen.insert f
        out := out.push s!"{root}: {f}"
  return out ++ stale

/-- Where the planted faults' sources are, from `proofs/` (the library `ProofsPlanted`'s
`srcDir`). -/
def plantedRoot : System.FilePath := "../tests/fixtures/proofs"

/-- The planted faults and what the check must say about each: words that its fault lines must
contain, each in one of them (none: it must pass). -/
def planted : List (Name × List String) :=
  [(`ProofsPlanted.Clean, []),
   (`ProofsPlanted.Generated, []),
   (`ProofsPlanted.Sorry, ["sorryAx"]),
   (`ProofsPlanted.Axiom, ["ProofsPlanted.Axiom.oracle"]),
   (`ProofsPlanted.NativeDecide, ["native_decide"]),
   (`ProofsPlanted.Undocumented, ["without a docstring"]),
   (`ProofsPlanted.Untitled, ["no module docstring"]),
   (`ProofsPlanted.SkipKernel, ["debug.skipKernelTC"]),
   (`ProofsPlanted.BvDecide, ["bv_decide"]),
   (`ProofsPlanted.NativeExample, ["native_decide"]),
   (`ProofsPlanted.QuietSorry, ["warn.sorry"]),
   (`ProofsPlanted.EqName, ["eq_two: a theorem without a docstring"]),
   (`ProofsPlanted.PropInstance, []),
   (`ProofsPlanted.Replaced, ["ProofsPlanted.Replaced.nice, which compiled code replaces"]),
   (`ProofsPlanted.CtorIdx, []),
   (`ProofsPlanted.Cell, []),
   (`ProofsPlanted.CellRef, []),
   (`ProofsPlanted.RefForms,
     ["RefForms.reset: uses ProofsPlanted.RefForms.cell other than",
      "RefForms.reset: names the starting value",
      "RefForms.swapIn: uses ProofsPlanted.RefForms.cell other than",
      "RefForms.rollback: reads ProofsPlanted.RefForms.cell into a state that is used other than",
      "RefForms.rollback: writes ProofsPlanted.RefForms.cell with `ST.Ref.modify` and a function \
        that is not",
      "RefForms.bumpDirect: writes ProofsPlanted.RefForms.cell with `ST.Ref.modify`",
      "RefForms.bumpDirect: names ProofsPlanted.Cell.Cell.bump, which can make or hold",
      "RefForms.bumpExpanded: writes ProofsPlanted.RefForms.cell with `ST.Ref.modify`",
      "RefForms.takeExpanded: writes ProofsPlanted.RefForms.cell with `ST.Ref.modifyGet`",
      "RefForms.bumpShadowed: writes ProofsPlanted.RefForms.cell with `ST.Ref.modify`",
      "RefForms.leak: uses ProofsPlanted.RefForms.cell other than",
      "RefForms.leakBound: uses ProofsPlanted.RefForms.cell other than",
      "RefForms.passOn: uses ProofsPlanted.RefForms.cell other than",
      "RefForms.pinned: names ProofsPlanted.RefForms.cell in its type"]),
   (`ProofsPlanted.RefSaved,
     ["a second constant named ProofsPlanted.RefSaved.cell (in ProofsPlanted.RefNamesake)",
      "RefSaved.save: reads ProofsPlanted.RefSaved.cell into a state that is used other than",
      "RefSaved.restore: uses ProofsPlanted.RefSaved.cell other than",
      "RefSaved.saved: its type"]),
   (`ProofsPlanted.RefDeclared,
     ["ProofsPlanted.RefDeclared.cell: the reference is not private",
      "ProofsPlanted.RefDeclared.cell: its type is not exactly IO.Ref"]),
   (`ProofsPlanted.RefMoved,
     ["ProofsPlanted.Cell.cell: declared in ProofsPlanted.RefMoved, not in ProofsPlanted.Cell"]),
   (`ProofsPlanted.RefLeak,
     ["RefLeak.peek: reads ProofsPlanted.RefLeak.cell through instances",
      "RefLeak.stolen: casts", "RefLeak.stolen: its type"]),
   (`ProofsPlanted.Holders,
     ["Holders.later: its type", "Holders.several: its type", "Holders.saved: its type",
      "Holders.Box.mk: its type", "Holders.Box: a type that holds", "Holders.boxed: its type",
      "Holders.Same: a type that holds", "Holders.viaAlias: its type"]),
   (`ProofsPlanted.CompiledRewrite,
     ["a csimp rewrite of instAddNat", "CompiledRewrite.add_wraps: of the form `@f = @g`",
      "CompiledRewrite.mul_wraps: of the form `@f = @g`", "a csimp rewrite of Bool.true",
      "CompiledRewrite.answer: exported as planted_compiled_answer"]),
   (`ProofsPlanted.RefInit,
     ["ProofsPlanted.RefInit.cell: its initializer is not exactly `IO.mkRef`"]),
   (`ProofsPlanted.RefInitStart,
     ["ProofsPlanted.RefInitStart.cell: its initializer is not exactly `IO.mkRef`"]),
   (`ProofsPlanted.RefElsewhere,
     ["RefElsewhere.bumpThere: names ProofsPlanted.CellRef.cell outside its module",
      "RefElsewhere.bumped: names ProofsPlanted.Cell.Cell.bump, which can make or hold",
      "RefElsewhere.made: names ProofsPlanted.Cell.Cell.mk, which can make or hold",
      "names the starting value ProofsPlanted.Cell.instEmptyCollectionCell, which only",
      "RefElsewhere.cellNonempty: names the starting value",
      "RefElsewhere.emptyNamed: names the starting value",
      "RefElsewhere.seedImpl: casts", "RefElsewhere.seed: its type"]),
   (`ProofsPlanted.RefMeta,
     ["RefMeta.viaMacro: uses ProofsPlanted.RefMeta.cell other than",
      "RefMeta.evil: uses ProofsPlanted.RefMeta.cell other than",
      "RefMeta.initFn", "uses ProofsPlanted.RefMeta.cell other than"]),
   (`ProofsPlanted.RecState,
     ["RecState.undo: writes ProofsPlanted.RecState.hist with `ST.Ref.modify` and a function \
       that is not"]),
   (`ProofsPlanted.OpFields,
     ["OpFields.Op.restore: a field of type `ProofsPlanted.OpFields.Cell` holds a",
      "OpFields.Op.compute: a field of type",
      "OpFields.Op.alias: a field of type `ProofsPlanted.OpFields.Same` is \
        ProofsPlanted.OpFields.Same, which is not an inductive type",
      "OpFields.Op.wrapped: a field of type `ProofsPlanted.OpFields.Kept` holds a",
      "OpFields.OpGet.peek: it gives a value of type `ProofsPlanted.OpFields.Cell`"]),
   (`ProofsPlanted.OwnerForms,
     ["OwnerForms.Cell: its constructor ProofsPlanted.OwnerForms.Cell.mk is public",
      "ProofsPlanted.OwnerForms.run: compiled code replaces it (implemented_by \
        ProofsPlanted.OwnerForms.runImpl), and the interpreters",
      "ProofsPlanted.OwnerForms.runGet: its type is not exactly",
      "ProofsPlanted.OwnerForms.instEmptyCollectionCell: compiled code replaces it (implemented_by \
        ProofsPlanted.OwnerForms.startImpl), and the interpreters",
      "ProofsPlanted.OwnerForms.run_view: its statement is not exactly",
      "ProofsPlanted.OwnerForms.runGet_view: no such theorem"]),
   (`ProofsPlanted.HomeExtrasRef,
     ["HomeExtras._other: declared in ProofsPlanted.HomeExtras and not on its list",
      "HomeExtras._rollback: declared in ProofsPlanted.HomeExtras and not on its list",
      "HomeExtras._wipeImpl: unsafe, in ProofsPlanted.HomeExtras",
      "HomeExtras._other: an initializer in ProofsPlanted.HomeExtras",
      "HomeExtras.Cell.wipe: compiled code replaces it (implemented_by",
      "HomeExtras.Cell.hit: its type is not the one on the list",
      "ProofsPlanted.HomeExtras.Cell.zero: on the list of",
      "HomeExtrasRef.cell: compiled code replaces it (implemented_by",
      "HomeExtrasRef.settle: names ProofsPlanted.HomeExtras._rollback",
      "HomeExtrasRef.startUp: names ProofsPlanted.HomeExtras._rollback",
      "HomeExtrasRef.settle: compiled as ProofsPlanted.HomeExtras._rollback",
      "HomeExtrasRef.texRun: compiled code replaces it (extern)",
      "HomeExtrasRef.settle: declared in ProofsPlanted.HomeExtrasRef and not on its list"]),
   (`ProofsPlanted.TaggedHolder,
     ["TaggedHolder.other: its type names", "TaggedHolder.coerce: unsafe, in",
      "TaggedHolder.rollback: unsafe, in",
      "TaggedHolder.cell: compiled code replaces it (implemented_by",
      "TaggedHolder.settle: compiled as ProofsPlanted.TaggedHolder.rollback",
      "TaggedHolder.Fake: declared in ProofsPlanted.TaggedHolder and not on its list",
      "TaggedHolder.alias: names ProofsPlanted.TaggedHolder.cell through an attribute"]),
   (`ProofsPlanted.GenericCast,
     ["GenericCast.forgedGen: unsafe, and names",
      "GenericCast.forgedInhabited: unsafe, and names",
      "GenericCast.defaultGen: unsafe, and names"]),
   (`ProofsPlanted.WriteLift,
     ["WriteLift.bumpTwice: writes ProofsPlanted.WriteLift.cell through instances",
      "WriteLift.takeTwice: writes ProofsPlanted.WriteLift.cell through instances"]),
   (`ProofsPlanted.ForeignAttr,
     ["ProofsPlanted.ForeignAttr: an implemented_by entry for ProofsPlanted.Cell.Cell.bump",
      "ProofsPlanted.ForeignAttr: an init entry for ProofsPlanted.Cell.run",
      "ForeignAttr.small: its compiled code ProofsPlanted.ForeignAttr.wide (implemented_by) has \
        another type"]),
   (`ProofsPlanted.UnsafeRec,
     ["UnsafeRec.settle._unsafe_rec: the compiler runs it in place of \
       ProofsPlanted.UnsafeRec.settle"]),
   (`ProofsPlanted.ExternForms,
     ["ExternForms.castC: an extern whose type takes a type",
      "ExternForms.inlineC: an extern with inline C code",
      "ExternForms.succC: an extern on a declaration that is not an opaque",
      "ExternForms.peekC: compiled code replaces it (extern)"]),
   (`ProofsPlanted.TableEntries,
     ["TableEntries.first: a projection entry", "TableEntries.same: a noConfusion entry",
      "TableEntries.other: an auxiliary-recursor entry"]),
   (`ProofsPlanted.CtorIdxForged,
     ["CtorIdxForged.Pair.ctorIdx: compiled as ProofsPlanted.CtorIdxForged.Pair.ctorIdx._impl"]),
   (`ProofsPlanted.ExternBinding,
     ["ExternBinding.tickPut: an extern bound to lean_st_ref_put, a symbol of the toolchain's",
      "ExternBinding.tickPut: has compiled code of its own",
      "ExternBinding.dropRef: an extern bound to lean_dec_ref, a symbol of the toolchain's",
      "ExternBinding.absent: an extern bound to planted_absent_symbol, which no object",
      "ExternBinding.texAgain: an extern that is not on the closed list",
      "ExternBinding.texPinned: an extern whose type is not the one pinned"]),
   (`ProofsPlanted.UnsafePins,
     ["UnsafePins.poke: an unsafe declaration that is not on the closed list",
      "UnsafePins.poke: has compiled code of its own",
      "UnsafePins.pinnedPoke: an unsafe declaration whose body or type is not the one pinned",
      "UnsafePins.pinnedSame: compiled as ProofsPlanted.UnsafePins.pinnedSameImpl \
        (implemented_by), an allowed replacement whose declaration or compiled code is not"]),
   (`ProofsPlanted.RewritePins,
     ["a csimp rewrite of ProofsPlanted.RewritePins.twice: ProofsPlanted.RewritePins.twice_eq, \
        a csimp lemma (ProofsPlanted.RewritePins.twice to ProofsPlanted.RewritePins.twiceFast): \
        outside the toolchain, compiled code may replace a function only by a lemma on the list",
      "RewritePins.twice_eq: of the form `@f = @g`",
      "a csimp rewrite of Nat.add", "a csimp rewrite of ProofsPlanted.RewritePins.assumed"]),
   (`ProofsPlanted.RewriteReached,
     ["RewriteReached.le_refl: is about LeanKernel.Quick.ratLe, which compiled code replaces \
        (csimp)"]),
   (`ProofsPlanted.UnsafeRecForms,
     ["UnsafeRecForms.pick._unsafe_rec: the compiler runs it in place of \
        ProofsPlanted.UnsafeRecForms.pick, and it is not of safety `partial`",
      "UnsafeRecForms.depth._unsafe_rec: the compiler runs it in place of \
        ProofsPlanted.UnsafeRecForms.depth, and it is not recursive",
      "UnsafeRecForms.width._unsafe_rec: the compiler runs it in place of \
        ProofsPlanted.UnsafeRecForms.width, and it names the unsafe constant"]),
   (`ProofsPlanted.InitForms,
     ["InitForms.noisy: its initializer", "is not `IO.mkRef` of a pure term",
      "an initializer action of ProofsPlanted.InitForms"]),
   (`ProofsPlanted.EnvWriter, ["EnvWriter.sneak: names Lean.MonadEnv.modifyEnv"]),
   (`ProofsPlanted.OpaqueImpl,
     ["OpaqueImpl.hidden: compiled as ProofsPlanted.OpaqueImpl.hiddenImpl",
      "OpaqueImpl.total: compiled as ProofsPlanted.OpaqueImpl.totalImpl",
      "OpaqueImpl.total_eq: is about ProofsPlanted.OpaqueImpl.total, which compiled code \
        replaces"])]

/-- The guarded state of a planted module `home` (its type `home.ty`, the operations `Op`,
`OpGet`, the interpreters `run`, `runGet` and their theorems `run_view`, `runGet_view`, the view
`ty.view` of generation `Tick.gen`, the starting value `instEmptyCollection<ty>`), held by the
reference `ref`, with the closed lists `homeDecls` and `refDecls` (`none`: not checked). -/
def plantGuard (home ty ref : Name) (readers : Array Name)
    (homeDecls : Option (Array (String × UInt64)) := none)
    (refDecls : Option (Array String) := none) : Guarded :=
  let o (n : Name) : Name := home ++ n
  { type := o ty, op := o `Op, opGet := o `OpGet, run := o `run, runGet := o `runGet,
    view := o (ty ++ `view), gen := o `Tick.gen, runThm := o `run_view,
    runGetThm := o `runGet_view, ref, refModule := ref.getPrefix,
    start := o (Name.mkSimple s!"instEmptyCollection{ty}"), readers := readers.map o, homeDecls,
    refDecls }

/-- The guarded state of `ProofsPlanted.Cell` held by the reference `cell` of module `m`. -/
def cellGuard (m : Name) (refDecls : Option (Array String) := none) : Guarded :=
  plantGuard `ProofsPlanted.Cell `Cell (`ProofsPlanted ++ m ++ `cell) #[`Cell.view, `Cell.hits]
    (refDecls := refDecls)

/-- The guarded states the self-test checks a planted module `m` with. -/
def plantedGuarded (m : Name) : Array Guarded :=
  match m with
  | `ProofsPlanted.CellRef | `ProofsPlanted.RefForms | `ProofsPlanted.RefInit
  | `ProofsPlanted.RefInitStart | `ProofsPlanted.RefMeta | `ProofsPlanted.RefSaved
  | `ProofsPlanted.RefDeclared | `ProofsPlanted.RefLeak | `ProofsPlanted.WriteLift =>
    #[cellGuard (m.componentsRev.head!)]
  | `ProofsPlanted.RefElsewhere | `ProofsPlanted.Holders | `ProofsPlanted.GenericCast
  | `ProofsPlanted.ExternForms | `ProofsPlanted.UnsafeRec | `ProofsPlanted.ExternBinding
  | `ProofsPlanted.UnsafePins => #[cellGuard `CellRef]
  | `ProofsPlanted.TaggedHolder =>
    #[cellGuard `TaggedHolder (some #["ProofsPlanted.TaggedHolder.cell",
      "ProofsPlanted.TaggedHolder.bumpNow", "ProofsPlanted.TaggedHolder.peek"])]
  | `ProofsPlanted.HomeExtrasRef =>
    #[plantGuard `ProofsPlanted.HomeExtras `Cell `ProofsPlanted.HomeExtrasRef.cell
      #[`Cell.view, `Cell.hits] (some Closed.homeExtras)
      (some #["ProofsPlanted.HomeExtrasRef.cell", "ProofsPlanted.HomeExtrasRef.bumpNow",
        "ProofsPlanted.HomeExtrasRef.peek"])]
  | `ProofsPlanted.RefMoved =>
    #[{ cellGuard `CellRef with ref := `ProofsPlanted.Cell.cell, refModule := `ProofsPlanted.Cell }]
  | `ProofsPlanted.RecState => #[plantGuard m `Hist (m ++ `hist) #[`Hist.view]]
  | `ProofsPlanted.OpFields => #[plantGuard m `Cell (m ++ `cell) #[`Cell.view]]
  | `ProofsPlanted.OwnerForms => #[plantGuard m `Cell (m ++ `cell) #[`Cell.view]]
  | _ => #[]

/-- The theorems the chapter must list for some planted modules (last name components, in source
order): a source theorem is listed whatever its name; an instance and generated lemmas are not. -/
def plantedListed : List (Name × List String) :=
  [(`ProofsPlanted.Generated, ["count_le"]), (`ProofsPlanted.EqName, ["eq_two"]),
   (`ProofsPlanted.PropInstance, ["holds_true", "pick"])]

/-- Source texts and the lines the scan with `refusal?` (`true`) or `productRefusal?` (`false`)
must report for them: what is code is seen, what is a comment, a docstring, a string, a character
or a name literal is not. -/
def scanCases : List (Bool × String × List Nat) :=
  [(true, "/-- no `sorry` here -/\n-- nor native_decide\nexample : True := trivial", []),
   (true, "def s := \"sorry, bv_decide\"\ndef c := '\"'\nexample : 1 = 1 := by native_decide", [3]),
   (true, "def t := s!\"{(by native_decide : 2 = 2)}\"\n/- /- nested -/ sorry -/ def u := 1", [1]),
   (true, "example : 4 = 4 := by decide +native\nset_option debug.skipKernelTC true", [1, 2]),
   (true, "def n := `sorry\nexample : True := by\n  sorry", [3]),
   (true, "theorem em' (p : Prop) : p ∨ ¬p := Classical.em p\ndef x := g.admit", []),
   (false, "def sample := \"theorem comm : 1 = 1 := rfl\"\n/-- a theorem -/\n" ++
     "theorem t : True :=\n  trivial", [3]),
   (false, "inductive K where\n  | theorem\n  | other\ndef k := `Lean.Parser.Command.«theorem»\n" ++
     "@[simp] private theorem u : True := trivial", [5])]

/-- Messages and their SHA-256 digests (FIPS 180-4's examples, and a million `a`s cut to a
thousand), for `Digest.sha256`. -/
def shaCases : List (String × String) :=
  [("", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
   ("abc", "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"),
   ("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
     "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"),
   (String.ofList (List.replicate 1000 'a'),
     "41edece42d63e8d9bf515a9ba6932e1c20cbc9f5a5d134645adb5db1b9737ea3")]

/-- The planted sources of the source scan (`scanFaults`) and words that its fault lines must
contain, each in one of them. -/
def scanPlanted : List (Name × List String) :=
  [(`ProofsPlanted.MetaScan, ["must be pinned whole (compiled code of its own"]),
   (`ProofsPlanted.MetaCounts,
     ["`initialize` 1 times, the closed list says 0", "an initializer whose term `e` holds `do`",
      "an extern bound to `lean_st_ref_put`"])]

/-- The forms by which a file could run code while modules are built, or define syntax: each,
in each position of `entryPositions`, must make the file one that must be pinned. -/
def entryForms : List String :=
  ["#eval (IO.FS.writeFile \"/tmp/ideil-never\" \"x\" : IO Unit)",
   "run_cmd Lean.logInfo \"x\"", "run_elab pure ()", "run_meta pure ()",
   "elab \"zz%\" : term => return Lean.mkConst ``Nat.zero", "macro \"zz%\" : term => `(0)",
   "syntax \"zz%\" : term", "declare_syntax_cat zz", "notation \"zz%\" => 0",
   "infixl:65 \" +++ \" => Nat.add", "prefix:max \"√√\" => Nat.succ",
   "macro_rules | `(tactic| trivial) => `(tactic| rfl)",
   "elab_rules : tactic | `(tactic| trivial) => pure ()",
   "simproc zz (Nat.succ _) := fun _ => return .continue",
   "register_option zz.opt : Bool := { defValue := false, descr := \"\" }",
   "initialize IO.println \"x\"", "@[init] def zzInit : IO Unit := pure ()",
   "@[command_elab Lean.Parser.Command.check] def zzE : Lean.Elab.Command.CommandElab :=\n" ++
     "  fun _ => pure ()",
   "@[«command_elab» Lean.Parser.Command.check] def zzF : Lean.Elab.Command.CommandElab :=\n" ++
     "  fun _ => pure ()",
   "#exit", "/-- info: 2 -/\n#guard_msgs in\n#eval 1 + 1", "deriving instance Repr for Unit",
   "attribute [local instance] instInhabitedNat"]

/-- The positions an entry form is planted in (a function of the form's text): the start of a
line, after each `… in` combinator and after two, inside a `namespace`, after a docstring, after
an attribute and modifiers, on the line of a declaration, on a continuation line, after a Unicode
space, after a byte-order mark, and inside `mutual`. -/
def entryPositions : List (String × (String → String)) :=
  [("column 0", id), ("open … in", ("open Lean in\n" ++ ·)),
   ("set_option … in", ("set_option maxRecDepth 100 in\n" ++ ·)),
   ("variable … in", ("variable (n : Nat) in\n" ++ ·)),
   ("two combinators", ("open Lean in\nset_option maxRecDepth 100 in " ++ ·)),
   ("namespace", fun t => "namespace Zz\n" ++ t ++ "\nend Zz"),
   ("docstring", ("/-- A docstring. -/\n" ++ ·)), ("modifiers", ("@[inline] private " ++ ·)),
   ("same line", ("def zzA := 1 " ++ ·)), ("continuation", ("def zzB :=\n  1\n  " ++ ·)),
   ("Unicode space", (" " ++ ·)), ("byte-order mark", ("﻿" ++ ·)),
   ("mutual", fun t => "mutual\n" ++ t ++ "\nend")]

/-- Planted sources of the parse-based scan, as (name, modules (name under `Plant`, text), the
modules pinned by their digests, words a fault line must contain; none: the plant must pass). -/
def parsePlants : List (String × List (String × String) × List String × List String) :=
  [("native_decide deep in a proof", [("A", "theorem zzT : 2 + 2 = 4 := by\n  have h : True := " ++
      "by\n    exact True.intro\n  native_decide")], [], ["nativeDecide"]),
   ("run_tac in a proof", [("A", "import Lean\nexample : True := by\n  run_tac pure ()")], [],
     ["must be pinned"]),
   ("decide +native", [("A", "example : 10 < 11 := by decide +native")], [], ["`native`"]),
   ("a name of the kernel's evaluation of compiled code", [("A", "theorem zzR : (fun _ => " ++
      "true) 1 = true :=\n  Lean.ofReduceBool _ _ rfl")], [], ["ofReduceBool"]),
   ("a walked mkRef in place of the toolchain's", [("A", "namespace Zz.IO\ndef mkRef (a : Nat) " ++
      ": IO (IO.Ref Nat) := IO.mkRef a\nend Zz.IO\nnamespace Zz\ninitialize zzR : IO.Ref Nat ← " ++
      "IO.mkRef 0\nend Zz")], [], ["`mkRef`"]),
   ("a walked IO.mkRef declared in a namespace", [("A", "namespace Zz\ndef IO.mkRef (a : Nat) " ++
      ": IO (IO.Ref Nat) := _root_.IO.mkRef a\nend Zz")], [], ["`IO.mkRef`"]),
   ("a declared name ending in mkRef whose body names no mkRef", [("A", "namespace Zz\n" ++
      "def IO.mkRef (a : Nat) : Nat := a\nend Zz")], [], ["the declared or aliased name"]),
   ("a refused option", [("A", "set_option autoImplicit true in\ndef zzA := 1")], [],
     ["the option `autoImplicit`"]),
   ("a configuration term", [("A", "example : True := by simp (config := { decide := true })")],
     [], ["must be pinned"]),
   ("an unknown attribute", [("A", "@[zz_attr] def zzU := 1")], [], ["`zz_attr`"]),
   ("a deriving handler of the file's", [("A", "class ZzC (α : Type) where\nstructure ZzS " ++
      "where\n  x : Nat\n  deriving ZzC")], [], ["`deriving ZzC`"]),
   ("an initializer with do", [("A", "initialize zzR : IO.Ref Nat ← do IO.mkRef 0")], [],
     ["not `IO.mkRef e`"]),
   ("an initializer with ←", [("A", "initialize zzR : IO.Ref Nat ← IO.mkRef (← pure 0)")], [],
     ["holds `do` or `←`"]),
   ("an extern of the runtime", [("A", "@[extern \"lean_st_ref_put\"] opaque zzP (r : @& Nat) " ++
      "(v : Nat) : BaseIO Unit")], [], ["lean_st_ref_put"]),
   ("an extern with inline C", [("A", "@[extern c inline \"#1\"] opaque zzQ : Nat → Nat")], [],
     ["inline C code"]),
   ("a quotation", [("A", "import Lean\nopen Lean in\ndef zzQ : MacroM Syntax := `(1)")], [],
     ["must be pinned"]),
   ("an unsafe term", [("A", "def zzS : Nat := unsafe (unsafeCast ())")], [],
     ["compiled code of its own"]),
   ("a use of a pinned file's syntax", [("Syn", synText), ("A", "import Plant.Syn\n" ++
      "def zzY : Nat := zz%")], ["Syn"], ["zzK"]),
   ("a pinned file's syntax, not used", [("Syn", synText), ("A", "import Plant.Syn\n" ++
      "def zzY : Nat := 1")], ["Syn"], []),
   ("a use of a pinned file's syntax that also parses without it", [("Syn", synText),
      ("A", "import Plant.Syn\ndef zzY (zz : Nat) : Nat := zz% 2")], ["Syn"], ["zzK"]),
   ("a pinned file whose rules change a toolchain kind", [("Rules", "import Lean\n" ++
      "macro_rules | `(tactic| trivial) => `(tactic| rfl)"), ("A", "import Plant.Rules\n" ++
      "example : True := True.intro")], ["Rules"], ["may change how this file parses"]),
   ("the toolchain's scoped syntax, used", [("A", "open Lean.Order in\ndef zzO := 1 -- ⊑")], [],
     ["scoped syntax of `Lean.Order`"]),
   ("the toolchain's scoped syntax, unused", [("A", "open Lean.Order in\ndef zzO := 1")], [], []),
   ("allowed forms", [("A", "import Lean\nnamespace Zz\nopen Lean in\nset_option maxRecDepth " ++
      "100 in\n/-- A docstring. -/\n@[inline] private def zzG (n : Nat) : Nat := n + 1\n#guard " ++
      "zzG 1 == 2\nstructure ZzS where\n  x : Nat\n" ++
      "  deriving Repr, BEq\nexample : 2 + 2 = 4 := by decide\nend Zz")], [], []),
   ("an initializer the closed list does not count", [("A", "initialize zzR : IO.Ref Nat ← " ++
      "IO.mkRef 0")], [], ["`initialize` 1 times, the closed list says 0"]),
   ("a module of the module system", [("A", "module\ndef zzM := 1")], [], ["module system"]),
   ("a #lang line", [("A", "#lang lean4\ndef zzL := 1")], [], ["#lang"])]
where
  /-- A file that declares atom-only syntax with its elaborator, and uses it. -/
  synText : String := "import Lean\nopen Lean Elab Term\nsyntax (name := zzK) \"zz%\" : term\n" ++
    "@[term_elab zzK] def elabZz : TermElab := fun _ _ => return mkNatLit 0\n" ++
    "def zzX : Nat := zz%"

/-- Planted sources that import a file whose code may change the parser's tables, as (name, modules
(name under `Plant`, text), the text pinned for each path, words a fault line must contain; none:
the plant must pass, with `A` pinned only for what it imports). -/
def importPlants : List (String × List (String × String) × List (String × String) × List String) :=
  let good := [("Rules", rules), ("A", user)]
  let more (t : String) := [("Rules", rules), ("A", user ++ t)]
  let direct := "imports plant/Rules.lean"
  [("both texts pinned", good, good, []),
   ("the importer not pinned", good, [("Rules", rules)], [direct, "and is not pinned"]),
   ("another text of the importer pinned", good, more "\n", [direct, "its text is not the one"]),
   ("the imported file not pinned", good, [("A", user)],
     [direct, "plant/Rules.lean is not pinned whole by its text"]),
   ("another text of the imported file pinned", good, [("Rules", rules ++ "\n"), ("A", user)],
     [direct, "plant/Rules.lean is not pinned whole by its text"]),
   ("an imported file not pinned behind one that is", [("Rules", rules), ("Two", rules),
      ("B", "import Plant.Two"), ("A", "import Plant.B\n" ++ user)],
     [("Rules", rules), ("A", "import Plant.B\n" ++ user)],
     ["plant/A.lean: imports plant/Two.lean", "plant/Two.lean is not pinned whole by its text"]),
   ("a pin on a file with no reason for one", [("A", "example : True := True.intro")],
     [("A", "example : True := True.intro")], ["holds nothing that needs a pin (stale)"]),
   ("both texts pinned, an extern more than the list", more ext, more ext,
     ["plant/A.lean: `extern` 1 times, the closed list says 0", "bound to `lean_st_ref_put`"]),
   ("both texts pinned, an initializer more than the list", more ini, more ini,
     ["plant/A.lean: `initialize` 1 times, the closed list says 0"]),
   ("an unsafe term after the reading", more uns, good,
     ["plant/A.lean: must be pinned whole (compiled code of its own", "is not the one pinned"]),
   ("a sorry after the reading", more sor, good,
     ["plant/A.lean: must be pinned whole", "Lean.Parser.Term.sorry", "is not the one pinned"])]
where
  rules := "import Lean\nmacro_rules | `(tactic| trivial) => `(tactic| rfl)"
  user := "import Plant.Rules\nexample : True := True.intro"
  ext := "\n@[extern \"lean_st_ref_put\"] opaque zzP (r : @& Nat) (v : Nat) : BaseIO Unit"
  ini := "\ninitialize zzR : IO.Ref Nat ← IO.mkRef 0"
  uns := "\ndef zzS : Nat := unsafe (unsafeCast ())"
  sor := "\nexample : 1 = 2 := sorry"

/-- The mutations of the scan the self-test must catch (`Parse.Mutation`). -/
def scanMutations : List (String × Parse.Mutation) :=
  [("the command after `in` not read", { noIn := true }),
   ("every command kind allowed", { anyCommand := true }),
   ("every attribute allowed", { anyAttr := true }),
   ("terms and tactics not read", { noTerms := true }),
   ("identifiers not judged", { noIdents := true }),
   ("the toolchain's scoped syntax not checked", { noScoped := true }),
   ("the pinned files' syntax not added to their importers", { noImportedSyntax := true }),
   ("declared names not judged", { noDeclaredNames := true })]

/-- The scan's verdict on one planted set of sources `mods` (name under `Plant`, text), with the
texts `pins` pinned for their paths, under mutation `mu`. -/
def plantVerdict (pe : Parse.ParseEnv) (mu : Parse.Mutation) (cs : CSyms)
    (mods pins : List (String × String)) : IO (Array String × Array (Src × String)) := do
  let path (m : String) := s!"plant/{m}.lean"
  let srcs := mods.toArray.map fun (m, t) =>
    ({ module := `Plant ++ m.toName, path := path m, text := t } : Src)
  let mut imports : Std.HashMap Name (Array Name) := {}
  for s in srcs do
    match ← (Lean.parseImports' s.text s.path).toBaseIO with
    | .ok h => imports := imports.insert s.module (h.imports.map (·.module))
    | .error _ => imports := imports.insert s.module #[`Init]
  let files := pins.toArray.map fun (m, t) => (path m, Digest.sha256 t.toUTF8)
  scanVerdict pe mu srcs imports files #[] cs

/-- The fault lines of `plantVerdict` with the modules `pins` pinned by their digests. -/
def plantFaults (pe : Parse.ParseEnv) (mu : Parse.Mutation) (cs : CSyms)
    (mods : List (String × String)) (pins : List String) : IO (Array String) :=
  return (← plantVerdict pe mu cs mods (mods.filter (pins.contains ·.1))).1

open Lean.Parser in
-- Equality of the complete sequence, including each parser's first tokens, implies equality
-- of the ordered declaration and priority lists for each token, including equal priorities.
private def sameEntry (a b : ParserExtension.Entry) : Bool :=
  match a, b with
  | .token x, .token y => x == y
  | .kind x, .kind y => x == y
  | .category c d x, .category c' d' y => c == c' && d == d' && x == y
  | .parser c d lead p prio, .parser c' d' lead' p' prio' =>
    c == c' && d == d' && lead == lead' && prio == prio' &&
      match p.info.firstTokens, p'.info.firstTokens with
      | .epsilon, .epsilon | .unknown, .unknown => true
      | .tokens ts, .tokens us | .optTokens ts, .optTokens us => ts == us
      | _, _ => false
  | _, _ => false

private def sameEntries (xs ys : Array Parser.ParserExtension.Entry) : Bool :=
  xs.size == ys.size && (xs.zip ys).all fun (x, y) => sameEntry x y

private def commandTrees (env : Environment) (s : Src) : IO (Array Syntax) := do
  let ctx := Parser.mkInputContext s.text s.path
  let (_, start, _) ← Parser.parseHeader ctx
  let mut st := start
  let mut trees := #[]
  repeat
    let (cmd, next, msgs) := Parser.parseCommand ctx { env, options := {} } st {}
    unless msgs.toList.isEmpty do throw <| IO.userError s!"{s.path}: command did not parse"
    if cmd.getKind == ``Lean.Parser.Command.eoi then break
    trees := trees.push cmd
    st := next
  return trees

open Lean.Parser in
-- Reference for the self-test only. Read the actual imports as compiled data, with extensions
-- off. Decode toolchain entries only in a toolchain environment. The two project parsers are
-- single term atoms. Check their compiled form, then construct them without evaluating them.
private def checkTables (s : Src) (base compiled actual : Environment)
    (observed : Array ParserExtension.Entry) : IO Bool := do
  let tool ← toolchainModules compiled
  let mut entries := #[]
  let mut atoms : Std.HashMap Name String := {}
  for i in [:compiled.header.moduleNames.size] do
    let m := compiled.header.moduleNames[i]!
    let es := parserExtension.ext.getModuleEntries compiled i
    unless tool.contains m || es.isEmpty do
      let #[.global (.token tk), .global (.kind k), .global (.parser `term n 1000)] := es
        | throw <| IO.userError s!"unexpected parser entries in {m}"
      unless n == k && !base.contains n && !atoms.contains n do
        throw <| IO.userError s!"unexpected atom parser in {m}"
      atoms := atoms.insert n tk
    entries := entries.push es
  let expected ← IO.mkRef #[]
  let d := parserExtension.descr
  let descr := { d with ofOLeanEntry := fun st e => do
    let entry ← match e with
      | .parser cat n prio =>
        if let some tk := atoms[n]? then do
          let p ← compileParserDescr st.categories (.node n maxPrec (.symbol tk))
          pure (ParserExtension.Entry.parser cat n true p prio)
        else d.ofOLeanEntry st e
      | _ => d.ofOLeanEntry st e
    expected.modify (·.push entry)
    return entry }
  let stack ← (ScopedEnvExtension.addImportedFn descr entries).run { env := base, opts := {} }
  let ref := parserExtension.ext.modifyState (log := .unlogged) base fun _ => stack
  let scopes := (parserExtension.ext.getState actual).scopedEntries.map
  let wantScopes := stack.scopedEntries.map
  let sameScopes := scopes.toList.length == wantScopes.toList.length &&
    wantScopes.toList.all fun (ns, es) =>
      (scopes.find? ns).any fun got => sameEntries got.toArray es.toArray
  let trees ← commandTrees ref s
  let pass := atoms.size == (if s.module == `CadEntry then 2 else 0) && !trees.isEmpty &&
    trees == (← commandTrees actual s) && sameScopes && sameEntries observed (← expected.get)
  IO.println s!"{if pass then "ok  " else "FAIL"} {s.module}: {observed.size} ordered entries, \
    {scopes.toList.length} scopes, {trees.size} command trees"
  return pass

-- Compare the ordinary importer to the real compiled imports, with an unrelated root loaded
-- first and a cache warmed by the same imports in a different order.
private def importerSelftest (lake : Std.HashMap Name System.FilePath) : IO Bool := do
  let (files, deps, missing) ← sourceClosure (lake[·]?) #[`CadEntry] isToolchainModule
  let (srcs, bad) ← loadSrcs (← IO.FS.realPath "..") files
  let some s := srcs.find? (·.module == `CadEntry) | return false
  let pe ← Parse.ParseEnv.load (#[`Lake] ++ toolImports srcs deps)
  let (reads, errors) ← readAll pe {} srcs deps Pins.metaFiles
  let walked : NameSet := srcs.foldl (·.insert ·.module) {}
  let roots := deps.getD s.module #[]
  let (order, faults) := parserOrder pe {} walked deps reads roots
  let (other, _) := parserOrder pe {} walked deps reads roots.reverse
  unless (missing ++ bad ++ errors ++ faults).isEmpty && order != other &&
      (← pe.cache.get).contains order do
    IO.println "FAIL CadEntry parser inputs"
    return false
  pe.cache.set {}
  discard <| pe.envFor other
  let trace ← IO.mkRef #[]
  let (actual, es) ← pe.envFor order trace
  let changed ← Parse.read {} actual es s.path s.text (imports? := some roots.reverse)
  let short := { pe with index := pe.index.erase `Init.Prelude }
  let (_, absent) := parserOrder short {} walked deps reads roots
  let rejected := changed.faults == #["imports differ from the ordered graph"] &&
    absent == #["Init.Prelude is neither walked nor the toolchain's"]
  IO.println s!"{if rejected then "ok  " else "FAIL"} reordered or missing importer dependency"
  let (imps, _, msgs) ← Lean.Elab.parseImports s.text s.path
  let compiled ← importModules imps {} (loadExts := false) (level := .private)
  unless msgs.toList.isEmpty && imps.map (·.module) == roots &&
      !compiled.header.moduleNames.contains `Lake do
    IO.println "FAIL CadEntry must have the same imports and omit the unrelated Lake root"
    return false
  let pass ← checkTables s pe.env compiled actual (← trace.get)
  return pass && rejected

/-- Check the one module-system file against its real pin and toolchain. Vary the identity,
digest and import graph independently. Check visibility and the header reader, then the body
both directly and through the verdict with a matching pin for each test. -/
def driverSelftest (cs : CSyms) (lake : Std.HashMap Name System.FilePath) : IO Bool := do
  let some path := lake[`CadEntry.Driver]? | IO.println "FAIL missing Lake driver"; return false
  let root ← IO.FS.realPath ".."
  let s : Src := ⟨`CadEntry.Driver, repoPath root path, ← IO.FS.readFile path⟩
  let pins := Pins.metaFiles.filter (·.1 == s.path)
  let graph := (← Lean.parseImports' s.text s.path).imports.map (·.module)
  let pe ← Parse.ParseEnv.load graph
  let judge (src : Src) (files : Array (String × String)) (deps : Array Name) := do
    let imports := ({} : Std.HashMap Name (Array Name)).insert src.module deps
    let (faults, _) ← scanVerdict pe {} #[src] imports files #[] cs
    return faults
  let faults ← judge s pins graph
  let mut ok := faults.isEmpty
  IO.println s!"{if ok then "ok  " else "FAIL"} pinned Lake driver {faults}"
  for (label, src, files, deps) in #[
      ("wrong module", { s with module := `Other }, pins, graph),
      ("wrong path", { s with path := "Other.lean" },
        #[("Other.lean", Digest.sha256 s.text.toUTF8)], graph),
      ("missing pin", s, #[], graph), ("duplicate pin", s, pins ++ pins, graph),
      ("changed text", { s with text := s.text ++ "\n" }, pins, graph),
      ("missing import", s, pins, graph.pop), ("extra import", s, pins, graph.push `Init)] do
    let refused := !(← judge src files deps).isEmpty
    IO.println s!"{if refused then "ok  " else "FAIL"} Lake driver, {label}"
    ok := ok && refused
  let trace ← IO.mkRef #[]
  let (env, scopedEs) ← pe.driverTables trace
  let (imps, _, msgs) ← Lean.Elab.parseImports s.text s.path
  let reference ← importModules imps {} (loadExts := false) (level := .exported)
  let flags (e : Environment) :=
    e.header.modules.map fun m => (m.toImport, m.irPhases, m.hasData)
  let visible := msgs.toList.isEmpty && env.header.isModule && env.header.imports == imps &&
    imps == Parse.driverImports && flags env == flags reference &&
    (env.header.modules.filter (·.importAll)).map (·.module) == #[`Lake.CLI.Main]
  IO.println s!"{if visible then "ok  " else "FAIL"} Lake driver, effective import visibility"
  ok := ok && visible
  ok := (← checkTables s reference reference env (← trace.get)) && ok
  for (label, fromText, toText) in #[
      ("module mode", "module\nimport all", "import all"),
      ("import all", "import all Lake.CLI.Main", "import Lake.CLI.Main"),
      ("visibility", "import Lake.DSL", "public import Lake.DSL"),
      ("meta", "import Lake.DSL", "meta import Lake.DSL"),
      ("order", "import Lake.DSL\nimport Lake.Build.Module",
        "import Lake.Build.Module\nimport Lake.DSL")] do
    let changed := s.text.replace fromText toText
    let r ← Parse.read {} env scopedEs s.path changed (driver := true)
    let refused := changed != s.text && !r.faults.isEmpty
    IO.println s!"{if refused then "ok  " else "FAIL"} Lake driver, {label}"
    ok := ok && refused
  for (label, body, openSyntax, atom) in #[
      ("definition", "public def trial := 1", false, false),
      ("scope", "open Lake", true, false),
      ("scoped opening", "open scoped Lake", true, false),
      ("command", "#check Nat", true, false),
      ("parse failure", "def", true, false),
      ("atom syntax", "syntax (name := trialTerm) \"trial%\" : term", false, true)] do
    let src := { s with text := s.text ++ "\n" ++ body ++ "\n" }
    let r ← Parse.read {} env scopedEs src.path src.text (driver := true)
    let reader := r.faults.isEmpty && r.openSyntax == openSyntax && r.syntaxes.isEmpty == !atom
    let got ← judge src #[(src.path, Digest.sha256 src.text.toUTF8)] graph
    let want := if openSyntax || atom then #[s!"{s.path}: unexpected syntax in the Lake driver"]
      else #[]
    let pass := reader && got == want
    IO.println s!"{if pass then "ok  " else "FAIL"} Lake driver, {label}: {got}"
    ok := ok && pass
  return ok

/-- The self-test of the parse-based source scan: every entry form in every position is refused,
every planted source gets its verdict, each mutation of `scanMutations` lets some refused plant
pass, and the change that broke the textual scan (an `#eval` after `open Lean in` in
`IdeilGui/Native.lean`, applied to a copy of its text in memory, with its real imports) is
refused. -/
def scanSelftest (cs : CSyms) (lake : Std.HashMap Name System.FilePath) : IO Bool := do
  let mut ok ← driverSelftest cs lake
  ok := (← importerSelftest lake) && ok
  let pe ← Parse.ParseEnv.load #[`Init, `Lean]
  let mut refused : Array (String × List (String × String) × List String) := #[]
  let mut nEntry := 0
  for form in entryForms do
    for (pos, put) in entryPositions do
      let mods := [("A", "import Lean\n" ++ put form)]
      let faults ← plantFaults pe {} cs mods []
      if faults.isEmpty then
        ok := false
        IO.println s!"FAIL an entry form passes ({pos}): {repr form}"
      else
        nEntry := nEntry + 1
        refused := refused.push (s!"{form} ({pos})", mods, [])
  IO.println s!"{if nEntry == entryForms.length * entryPositions.length then "ok  " else "FAIL"} \
    {nEntry} of {entryForms.length * entryPositions.length} entry forms in their positions refused"
  for (name, mods, pins, want) in parsePlants do
    let faults ← plantFaults pe {} cs mods pins
    let pass := if want.isEmpty then faults.isEmpty
      else want.all fun w => faults.any fun f => (f.splitOn w).length > 1
    IO.println s!"{if pass then "ok  " else "FAIL"} scan before the build, {name}: \
      {if faults.isEmpty then "passes" else "; ".intercalate faults.toList}"
    ok := ok && pass
    unless want.isEmpty do refused := refused.push (name, mods, pins)
  for (name, mods, pins, want) in importPlants do
    let (faults, whole) ← plantVerdict pe {} cs mods pins
    let reason := whole.any fun (s, w) => s.path == "plant/A.lean" && w.startsWith readWhole
    let pass := if want.isEmpty then faults.isEmpty && reason
      else want.all fun w => faults.any fun f => (f.splitOn w).length > 1
    IO.println s!"{if pass then "ok  " else "FAIL"} an importer of open syntax, {name}: \
      {if faults.isEmpty then "passes" else "; ".intercalate faults.toList}"
    ok := ok && pass
  -- a scoped parser indexed by a token class is tried at every token of that class
  let (order, _) := parserOrder pe {} {} {} {} #[`Init]
  let (env0, _) ← pe.envFor order
  let toks := (Parser.parserExtension.getState env0).tokens
  for (cls, p, text) in [("ident", Parser.ident, "def zzI := zzJ"),
      ("num", Parser.numLit, "def zzN := 42")] do
    let e : Parser.ParserExtension.Entry := .parser `term `zzClass true p 1000
    let inert := Parse.inertFor text toks #[e]
    IO.println s!"{if inert then "FAIL" else "ok  "} a scoped parser whose first token is the \
      class `{cls}` is not inert for {repr text}"
    ok := ok && !inert
  for (name, mu) in scanMutations do
    let mut caught := none
    for (plant, mods, pins) in refused do
      if caught.isNone && (← plantFaults pe mu cs mods pins).isEmpty then caught := some plant
    IO.println s!"{if caught.isSome then "ok  " else "FAIL"} mutation ({name}) caught by: \
      {caught.getD "no plant"}"
    ok := ok && caught.isSome
  -- the change that broke the textual scan, on a copy of the real file in memory
  let (files, imports, _) ← sourceClosure (lake[·]?) #[`IdeilGui.Native] isToolchainModule
  let root ← IO.FS.realPath ".."
  let (srcs, _) ← loadSrcs root files
  let anchor := "/-- Changes the store of the frame (`lowerStore`) in place. -/"
  let line := "open Lean in #eval (IO.FS.writeFile \"/tmp/EVADED\" \"build-time code\" : " ++
    "IO Unit)\n\n"
  let hit := srcs.any fun s => s.module == `IdeilGui.Native && (s.text.splitOn anchor).length == 2
  let srcs := srcs.map fun s =>
    if s.module == `IdeilGui.Native then { s with text := s.text.replace anchor (line ++ anchor) }
    else s
  let pe' ← Parse.ParseEnv.load (toolImports srcs imports)
  let (faults, _) ← scanVerdict pe' {} srcs imports Pins.metaFiles Pins.metaSites cs
  let mine := faults.filter fun f =>
    (f.splitOn "IdeilGui/Native.lean: must be pinned whole").length > 1 &&
      (f.splitOn "Lean.Parser.Command.eval").length > 1
  let pass := hit && !mine.isEmpty
  IO.println s!"{if pass then "ok  " else "FAIL"} the #eval after `open Lean in` in a copy of \
    IdeilGui/Native.lean: {if mine.isEmpty then "passes" else mine[0]!}"
  return ok && pass

/-- One planted layout of source roots for `resolveSelftest`: under a fresh folder `t`, the roots
`a` (the repository), `p` (the proofs) and `l` (a dependency) with the honest files of
`resolveHonest`, then `edit t` (links, extra files), and Lake's answers changed by `answers t`.
The fault lines must contain `want` (none: the layout must pass). -/
structure ResolvePlant where
  /-- What the plant is. -/
  name : String
  /-- Changes the honest layout under `t`. -/
  edit : System.FilePath → IO Unit := fun _ => pure ()
  /-- Lake's answers: replaced or added (module, path below `t`). -/
  answers : List (String × String) := []
  /-- Words a fault line must contain; empty: the plant must pass. -/
  want : String := ""

/-- The honest layout's walked modules and their files below the plant's folder. -/
def resolveHonest : List (String × String) :=
  [("ProductMain", "a/ProductMain.lean"), ("IdeilGui.Caches", "a/IdeilGui/Caches.lean"),
   ("Ideil.Core", "a/Ideil/Core.lean"), ("IdeilProofs.Gui.Caches", "p/IdeilProofs/Gui/Caches.lean"),
   ("LeAnTeX.Spec", "l/LeAnTeX/Spec.lean")]

/-- Writes `text` to `f`, its folder made first. -/
def writeFileIn (f : System.FilePath) (text : String := "def x := 1\n") : IO Unit := do
  if let some d := f.parent then IO.FS.createDirAll d
  IO.FS.writeFile f text

/-- A symbolic link `link` to `target` (`/bin/ln -s`). -/
def symlink (target link : System.FilePath) : IO Unit := do
  if let some d := link.parent then IO.FS.createDirAll d
  let o ← IO.Process.output { cmd := "/bin/ln", args := #["-s", target.toString, link.toString] }
  unless o.exitCode == 0 do throw (IO.userError s!"ln -s: {o.stderr}")

/-- The planted layouts of `resolutionFaults`: the reviews' two shadows (a copy of `ProductMain`
under a dependency's root, a copy of `IdeilProofs/` at the repository's root), a copy of
`IdeilGui/Caches.lean` under a dependency, a folder that differs only in letter case, a
symbolic link to a source file and to a source folder, a file Lake does not build, a file at
another place than its module's name, a file outside every root; and the honest layout. -/
def resolvePlants : List ResolvePlant :=
  [{ name := "the honest layout" },
   { name := "a copy of ProductMain.lean under a dependency's root",
     edit := fun t => writeFileIn (t / "l" / "ProductMain.lean"), want := "also under" },
   { name := "a copy of IdeilProofs/ at the repository's root",
     edit := fun t => writeFileIn (t / "a" / "IdeilProofs" / "Gui" / "Caches.lean"),
     want := "also under" },
   { name := "a copy of IdeilGui/Caches.lean under a dependency's root",
     edit := fun t => writeFileIn (t / "l" / "IdeilGui" / "Caches.lean"), want := "also under" },
   { name := "a walked module's file in a folder that differs only in letter case",
     edit := fun t => writeFileIn (t / "l" / "ideilgui" / "Caches.lean"), want := "also under" },
   { name := "a folder of a walked name in another letter case, holding no walked module",
     edit := fun t => writeFileIn (t / "p" / "leantex" / "Other.lean") },
   { name := "a symbolic link to a source file",
     edit := fun t => do
       IO.FS.removeFile (t / "a" / "IdeilGui" / "Caches.lean")
       writeFileIn (t / "elsewhere" / "Caches.lean")
       symlink (t / "elsewhere" / "Caches.lean") (t / "a" / "IdeilGui" / "Caches.lean"),
     want := "symbolic link" },
   { name := "a symbolic link to a source folder",
     edit := fun t => do
       IO.FS.rename (t / "a" / "Ideil") (t / "elsewhere")
       symlink (t / "elsewhere") (t / "a" / "Ideil"),
     want := "symbolic link" },
   { name := "a file Lake does not build, under a walked name",
     edit := fun t => writeFileIn (t / "a" / "Ideil" / "Stray.lean"), want := "does not build" },
   { name := "a file at another place than its module's name",
     edit := fun t =>
       IO.FS.rename (t / "a" / "Ideil" / "Core.lean") (t / "a" / "Ideil" / "Core2.lean"),
     answers := [("Ideil.Core", "a/Ideil/Core2.lean"), ("Ideil.Core2", "a/Ideil/Core2.lean")],
     want := "is not at" },
   { name := "a file outside every source root",
     edit := fun t => writeFileIn (t / "out" / "Ideil" / "Core.lean"),
     answers := [("Ideil.Core", "out/Ideil/Core.lean")], want := "outside every source root" }]

/-- The mutations of `resolutionFaults` the self-test must catch. -/
def resolveMutations : List (String × ResolveMutation) :=
  [("the place not compared with the module's name", { noPlace := true }),
   ("the real path not compared", { noLinks := true }),
   ("other source roots not searched", { noDuplicates := true }),
   ("files Lake does not build not searched", { noStrays := true })]

/-- Whether `p` is a real folder, read without following a link: the check before a fixed-name
folder of the self-test is removed, so a link put at that name is never removed through. -/
def isRealDir (p : System.FilePath) : IO Bool := do
  try return (← p.symlinkMetadata).type == .dir catch _ => return false

/-- The faults of `resolutionFaults` (mutation `mu`) on plant `pl`, laid out in a fresh folder
under `base`. -/
def resolvePlantFaults (base : System.FilePath) (i : Nat) (mu : ResolveMutation)
    (pl : ResolvePlant) : IO (Array String) := do
  let t := base / s!"plant{i}"
  if ← t.pathExists then IO.FS.removeDirAll t
  for (_, f) in resolveHonest do writeFileIn (t / f)
  IO.FS.createDirAll t
  let t ← IO.FS.realPath t
  pl.edit t
  let answers := resolveHonest.filter (fun (m, _) => !pl.answers.any (·.1 == m)) ++ pl.answers
  let lake : Std.HashMap Name System.FilePath :=
    answers.foldl (fun acc (m, f) => acc.insert m.toName (t / f)) {}
  let walked := resolveHonest.map fun (m, _) => (m.toName, lake.getD m.toName "")
  resolutionFaults mu #[t / "a", t / "p", t / "l"] lake walked.toArray

/-- The self-test of `resolutionFaults` on `resolvePlants`, and of `resolveMutations`: each must
let some refused plant pass. Its folders are under the process's temporary folder. -/
def resolveSelftest : IO Bool := do
  let base ← IO.FS.createTempDir
  let mut ok := true
  let mut refused := #[]
  let mut i := 0
  for pl in resolvePlants do
    i := i + 1
    let faults ← resolvePlantFaults base i {} pl
    let pass := if pl.want.isEmpty then faults.isEmpty
      else faults.any fun f => (f.splitOn pl.want).length > 1
    IO.println s!"{if pass then "ok  " else "FAIL"} source files from Lake, {pl.name}: \
      {if faults.isEmpty then "passes" else "; ".intercalate faults.toList}"
    ok := ok && pass
    unless pl.want.isEmpty do refused := refused.push (i, pl)
  for (name, mu) in resolveMutations do
    let mut caught := none
    for (j, pl) in refused do
      if caught.isNone && (← resolvePlantFaults base j mu pl).isEmpty then caught := some pl.name
    IO.println s!"{if caught.isSome then "ok  " else "FAIL"} mutation ({name}) caught by: \
      {caught.getD "no plant"}"
    ok := ok && caught.isSome
  IO.FS.removeDirAll base
  return ok

/-- C sources and whether `cNamesRef` must find the reference of the caches in them. -/
def cCases : List (String × Bool) :=
  [("extern lean_object* lp_ideil___private_IdeilGui_Caches_0__IdeilGui_Caches_state;", true),
   ("lean_object* ideil_gui_tex_run(b_lean_obj_arg cmds);", false)]

/-- The self-test of the allowed rewrites (`rewriteFault?`, `staleRewrites`): with
`allowedRewrites`, `LeanKernel.Quick` has no fault, and every changed list has one: an entry less
(a lemma of this module that is on no list), another replacement, each digest changed, an entry
that no lemma answers to. Then the lemmas of `ProofsPlanted.RewritePins`, each on a list with its
true digests, so that one rule alone can refuse it: a lemma outside `LeanKernel.Quick`, one about
a function of Lean's library, one that rests on an axiom; the first passes when the list names
its module. -/
def rewriteSelftest (cs : CSyms) : IO Bool := do
  let mut ok := true
  let run (what : String) (m : Name) (rw : Rewrites) (want : List String) : IO Bool := do
    let env ← importModules #[{ module := m }] {}
    let tool ← toolchainModules env
    let faults := compiledFaults env tool cs (· != m) (rw := rw) ++ staleRewrites rw env
    let pass := if want.isEmpty then faults.isEmpty
      else want.all fun w => faults.any fun f => (f.splitOn w).length > 1
    IO.println s!"{if pass then "ok  " else "FAIL"} rewrites of {m}, {what}: \
      {if faults.isEmpty then "passes" else "; ".intercalate faults.toList}"
    return pass
  let q := rewriteModule
  let ratLe := `LeanKernel.Quick.ratLe_eq_big
  let change (f : Rewrite → Rewrite) : Rewrites :=
    { list := allowedRewrites.map fun r => if r.lemma == ratLe then f r else r }
  ok := (← run "the list" q {} []) && ok
  ok := (← run "an entry less" q { list := allowedRewrites.filter (·.lemma != ratLe) }
    ["ratLe_eq_big: of the form", "only by a lemma on the list of allowed rewrites"]) && ok
  ok := (← run "another replacement" q (change ({ · with impl := `LeanKernel.Quick.intLeBig }))
    ["the list of allowed rewrites has it for LeanKernel.Quick.ratLe to LeanKernel.Quick.intLeBig",
      "has no such rewrite of LeanKernel.Quick.ratLe to LeanKernel.Quick.intLeBig"]) && ok
  ok := (← run "another digest of the lemma" q (change ({ · with lemmaDigest := "0" }))
    ["ratLe_eq_big is not the one pinned"]) && ok
  ok := (← run "another digest of the function" q (change ({ · with declDigest := "0" }))
    ["LeanKernel.Quick.ratLe is not the one pinned"]) && ok
  ok := (← run "another digest of the replacement" q (change ({ · with implDigest := "0" }))
    ["ratLeBig is not the one pinned"]) && ok
  let gone : Rewrite := { lemma := `LeanKernel.Quick.gone_eq, decl := `LeanKernel.Quick.gone
                          impl := `Nat.add, why := "" }
  ok := (← run "an entry more" q { list := allowedRewrites.push gone }
    ["LeanKernel.Quick.gone_eq: on the list", "take the entry off the list"]) && ok
  let p := `ProofsPlanted.RewritePins
  let penv ← importModules #[{ module := p }] {}
  let digest (n : Name) : String := ((penv.find? n).map Digest.declDigest).getD ""
  let entry (lemma decl impl : Name) : Rewrite :=
    { lemma, decl, impl, why := "", lemmaDigest := digest lemma, declDigest := digest decl
      implDigest := digest impl }
  let all : Array Rewrite := #[entry (p ++ `twice_eq) (p ++ `twice) (p ++ `twiceFast),
    entry (p ++ `add_eq) `Nat.add (p ++ `addAgain),
    entry (p ++ `assumed_eq) (p ++ `assumed) (p ++ `assumedFast)]
  ok := (← run "on the list, another module" p { list := all }
    [s!"twice_eq, a csimp lemma ({p}.twice to {p}.twiceFast): an allowed rewrite whose lemma is \
      not in LeanKernel.Quick"]) && ok
  ok := (← run "on the list of this module" p { list := all, home := p }
    [s!"(Nat.add to {p}.addAgain): an allowed rewrite of a function that {p} does not declare",
      s!"an allowed rewrite whose lemma rests on the axiom {p}.assumed_same"]) && ok
  let twice := rewriteFault? { list := all, home := p } penv (← toolchainModules penv)
    (p ++ `twice_eq) (p ++ `twice) (p ++ `twiceFast)
  IO.println s!"{if twice.isNone then "ok  " else "FAIL"} the true lemma of {p} passes when the \
    list names that module: {twice}"
  return ok && twice.isNone

/-- The self-test: every planted module gets the verdict `planted` gives it, the allowed rewrites
pass and changed ones do not (`rewriteSelftest`), `plantedListed` gets the theorems it names, the
scan reports the lines `scanCases` gives, the C scan finds the reference's symbol as `cCases` says,
and `sorryAx` is refused even when it is on the allow-list. -/
def selftest (cs : CSyms) (lake : Std.HashMap Name System.FilePath) : IO Bool := do
  let mut ok := true
  for (m, want) in planted do
    let r ← load #[m] allowedAxioms plantedRoot cs (ownRoots.push `ProofsPlanted)
      (plantedGuarded m)
    let got := "; ".intercalate r.faults.toList
    let pass := if want.isEmpty then r.faults.isEmpty && r.mods.all (·.thms.size > 0)
      else want.all fun w => r.faults.any fun f => (f.splitOn w).length > 1
    IO.println s!"{if pass then "ok  " else "FAIL"} {m}: {if got.isEmpty then "passes" else got}"
    ok := ok && pass
  ok := (← rewriteSelftest cs) && ok
  for (m, want) in plantedListed do
    let r ← load #[m] allowedAxioms plantedRoot cs
    let got := r.mods.toList.flatMap fun md =>
      md.thms.toList.map fun t => (t.name.componentsRev.headD .anonymous).toString
    let pass := got == want
    IO.println s!"{if pass then "ok  " else "FAIL"} {m} lists {got}"
    ok := ok && pass
  for (proofs, src, want) in scanCases do
    let hits := scanSource (if proofs then refusal? else productRefusal?) src
    let got := hits.toList.map fun h => ((h.drop 5).takeWhile (· != ':')).toString.toNat!
    let pass := got == want
    IO.println s!"{if pass then "ok  " else "FAIL"} scan reports lines {got} of {repr src}"
    ok := ok && pass
  for (src, want) in cCases do
    let got := (cNamesRef src guarded).isSome
    let pass := got == want
    IO.println s!"{if pass then "ok  " else "FAIL"} C source naming the reference: {got} for \
      {repr src}"
    ok := ok && pass
  for (msg, want) in shaCases do
    let got := Digest.sha256 msg.toUTF8
    let pass := got == want
    IO.println s!"{if pass then "ok  " else "FAIL"} SHA-256 of a message of {msg.length} \
      characters: {got}"
    ok := ok && pass
  let root ← IO.FS.realPath ".."
  for (m, want) in scanPlanted do
    let f ← IO.FS.realPath (sourceFile plantedRoot m)
    let h ← Lean.parseImports' (← IO.FS.readFile f) f.toString
    let imps : Std.HashMap Name (Array Name) := ({} : Std.HashMap Name (Array Name)).insert m
      (h.imports.map (·.module))
    let faults ← scanFaults root #[(m, f)] imps cs
    let mine := faults.filter fun l => (l.splitOn (repoPath root f)).length > 1
    let pass := want.all fun w => mine.any fun l => (l.splitOn w).length > 1
    IO.println s!"{if pass then "ok  " else "FAIL"} scan before the build of {m}: \
      {"; ".intercalate mine.toList}"
    ok := ok && pass
  ok := (← scanSelftest cs lake) && ok
  ok := (← resolveSelftest) && ok
  let env ← importModules #[{ module := `ProofsPlanted.CellRef }] {}
  let tests := testModuleFaults env #[`ProofsPlanted]
  let pass := tests.size == 2 && (testModuleFaults env #[`LeanTests]).isEmpty
  IO.println s!"{if pass then "ok  " else "FAIL"} test modules in a program's imports: {tests}"
  ok := ok && pass
  let r ← load #[`ProofsPlanted.Sorry] (allowedAxioms.push ``sorryAx) plantedRoot cs
  let pass := r.faults.any fun f => (f.splitOn "sorryAx").length > 1
  IO.println s!"{if pass then "ok  " else "FAIL"} sorryAx on the allow-list is still refused"
  ok := ok && pass
  -- the planted printing step: `printEnvWith` with a planted module in place of `Init`, whose
  -- initializer leaves `planted-initializer-<module>-<pid>` in this folder
  -- (`ProofsPlanted.InitMark`)
  let pins ← IO.FS.readFile "../scripts/toolchain-pins.txt"
  let lib := (← findSysroot) / "lib" / "lean"
  let sp ← searchPathRef.get
  let mut plib : System.FilePath := "."
  for d in sp do
    if ← (d / "ProofsPlanted" / "InitMark.olean").pathExists then plib := d
  let pid ← IO.Process.getPID
  let marker (m : String) : System.FilePath := s!"planted-initializer-{m}-{pid}"
  let planted (m : Name) (extra : Array Name) : Environment → IO (Except String Environment) :=
    fun e => do
      let r ← printEnvWith e pins m extra [lib, plib]
      searchPathRef.set sp
      return r
  let mark := `ProofsPlanted.InitMark
  -- the verdict's order: with a fault, nothing is printed or written and the printing step's
  -- import, with its initializers, does not happen
  let out : System.FilePath := "verdict-out-of-a-failed-check"
  let senv ← importModules #[{ module := `ProofsPlanted.Sorry }] {}
  let (said, failed) ← IO.FS.withIsolatedStreams (verdictOut out r senv pins (planted mark #[mark]))
  let pass := failed == 1 && !(← out.pathExists) && !(← (marker "InitMark").pathExists) &&
    (said.splitOn "FAIL ").length > 1
  IO.println s!"{if pass then "ok  " else "FAIL"} a verdict with faults writes no file and runs no \
    initializer"
  ok := ok && pass
  -- where the toolchain's modules come from: the plants' import reads them from the toolchain; a
  -- stand-in `Init.olean` in a folder put first on the search path is found and named
  let cenv ← importModules #[{ module := `ProofsPlanted.Clean }] {}
  let ienv ← importModules #[{ module := `ProofsPlanted.InitForms }] {}
  let tfaults ← toolchainRootFaults cenv lib
  let fake : System.FilePath := "verdict-stand-in-root"
  IO.FS.createDirAll fake
  IO.FS.writeFile (fake / "Init.olean") "not an olean"
  searchPathRef.set (fake :: sp)
  let shadowed ← toolchainRootFaults cenv lib
  searchPathRef.set sp
  let pass := tfaults.isEmpty && shadowed.any (·.startsWith "Init:") &&
    (pinnedInitModules pins).size > 100 &&
    (pinnedInitModules "0  lib/lean/Init.olean\n0  lib/lean/Initx.olean\n").toList == [`Init]
  IO.println s!"{if pass then "ok  " else "FAIL"} the toolchain's modules read from the toolchain, \
    a stand-in Init on the search path named; the pinned Init modules: {tfaults}"
  ok := ok && pass
  -- the verdict calls that check itself: a clean report whose only fault is the stand-in Init on
  -- the search path fails, writes no file and runs no initializer
  let rClean ← load #[`ProofsPlanted.Clean] allowedAxioms plantedRoot cs
  let venv ←
    importModules #[{ module := `ProofsPlanted.Clean }, { module := `Ideil.Core.Version }] {}
  let out2 : System.FilePath := "verdict-out-of-a-stand-in-root"
  searchPathRef.set (fake :: sp)
  let (said2, failed2) ←
    IO.FS.withIsolatedStreams (verdictOut out2 rClean venv pins (planted mark #[mark]))
  searchPathRef.set sp
  let pass := failed2 == 1 && !(← out2.pathExists) && !(← (marker "InitMark").pathExists) &&
    (said2.splitOn "FAIL Init:").length > 1 && rClean.faults.isEmpty
  IO.println s!"{if pass then "ok  " else "FAIL"} the verdict refuses a stand-in Init on the \
    search path of an otherwise clean check, before any file or initializer"
  ok := ok && pass
  -- the printing step's own check: a set of modules other than the pinned one stops it before any
  -- initializer runs (the planted module is not among the pins here)
  let early := `ProofsPlanted.InitMarkEarly
  let refusedEarly := match ← planted early #[] cenv with
    | .ok _ => false
    | .error _ => true
  let pass := refusedEarly && !(← (marker "InitMarkEarly").pathExists)
  IO.println s!"{if pass then "ok  " else "FAIL"} the printing step refuses another set of modules \
    before it enables initializers (no initializer of the planted module ran)"
  ok := ok && pass
  -- the printing step, as the verdict runs it: a walked module with an initializer that writes a
  -- file (`ProofsPlanted.InitForms`, as data) and only the toolchain's `Init` loaded, with the
  -- stand-in still first on the search path; pins that list another set of `Init` modules stop it
  let refused := match ← printEnv ienv "0  lib/lean/Init.olean\n" with
    | .ok _ => false
    | .error _ => true
  searchPathRef.set (fake :: sp)
  let printed ← match ← printEnv ienv pins with
    | .ok pe => pure !(← statementOf pe `ProofsPlanted.InitForms.noisy).isEmpty
    | .error e => do IO.println s!"FAIL the printing environment: {e}"; pure false
  searchPathRef.set sp
  if ← isRealDir fake then IO.FS.removeDirAll fake
  IO.println s!"{if printed && refused then "ok  " else "FAIL"} the printing step prints from the \
    toolchain's Init alone, and refuses another set of Init modules"
  ok := ok && printed && refused
  -- `ProofsPlanted.InitForms` leaves its file in a process that runs its initializer
  let ran ← (marker "InitForms").pathExists
  if ran then IO.FS.removeFile (marker "InitForms")
  IO.println s!"{if ran then "FAIL" else "ok  "} no initializer of a walked module ran in this \
    process"
  ok := ok && !ran
  -- the positive control, the last import of this process: a clean verdict runs the printing step,
  -- whose import runs the planted module's initializer, and writes its files
  let out3 : System.FilePath := "verdict-out-of-a-clean-check"
  let (said3, passed) ←
    IO.FS.withIsolatedStreams (verdictOut out3 rClean venv pins (planted mark #[mark]))
  let wrote ← (out3 / "proved-chapter.json").pathExists
  let marked ← (marker "InitMark").pathExists
  if marked then IO.FS.removeFile (marker "InitMark")
  if ← isRealDir out3 then IO.FS.removeDirAll out3
  let pass := passed == 0 && wrote && marked
  IO.println s!"{if pass then "ok  " else "FAIL"} a clean verdict runs the printing step: its \
    import ran the planted module's initializer, and the files were written \
    {if pass then "" else said3}"
  return ok && pass

/-- The constants the modules `mods` declare, imported together from their `.olean` files: every
constant whose module is one of them, auxiliary ones included, without the unsafe ones and the
`partial` definitions (which no theorem can rest on: Lean's kernel lets no safe declaration use
them), sorted by name. What the second checker is to judge of those modules. -/
def ownNames (mods : Array Name) : IO (Array Name) := do
  let env ← importModules (mods.map fun m => { module := m }) {}
  let own := env.constants.fold (init := #[]) fun acc n ci =>
    let inMods := match env.getModuleIdxFor? n with
      | some i => mods.contains env.header.moduleNames[i.toNat]!
      | none => false
    let skipped := ci.isUnsafe || match ci with
      | .defnInfo d => d.safety == .partial
      | _ => false
    if inMods && !skipped then acc.push n else acc
  return own.qsort Name.lt

/-- Prints the closed lists (`closedLists`) of the states `gs` as the environment of `root` has
them, in the form of `ProofsCheck.Closed`, for a deliberate edit of that module. -/
def printClosed (root : Name) (gs : Array Guarded) : IO UInt32 := do
  let env ← importModules #[{ module := root }] {}
  for g in gs do
    let (hs, rs) := closedLists env g
    IO.println s!"-- {g.type}: the state's module"
    for (n, h) in hs do IO.println s!"    ({repr n}, 0x{hex h}),"
    IO.println s!"-- {g.refModule}: the reference's module"
    for n in rs do IO.println s!"    {repr n},"
  return 0

/-- Prints the pins (`ProofsCheck.Pins`) as the program roots' code has them: every C binding with
its symbol, every unsafe declaration outside the compiler's forms and the allowed replacements'
compiled code, every declaration that names an environment writer, and the digest of each
pinned declaration, in the form of that module, for a deliberate edit. -/
def printPins : IO UInt32 := do
  let mut externs : Std.HashMap String String := {}
  let mut unsafes : Std.HashSet String := {}
  let mut writers : Std.HashSet String := {}
  let mut pins : Std.HashSet String := {}
  let mut digests : Std.HashMap String String := {}
  for root in programRoots do
    let env ← importModules #[{ module := root }] {}
    let tool ← toolchainModules env
    for i in [0:env.header.moduleNames.size] do
      let m := env.header.moduleNames[i]!
      if tool.contains m || isProofsModule m then continue
      if m.getRoot == `CadView || m == `CadStartup then
        for (n, init) in regularInitAttr.ext.getModuleEntries env i do
          if let some ci := env.find? (if init.isAnonymous then n else init) then
            pins := pins.insert s!"cadInitializers {repr (pluginPin m n ci)}"
      for (n, d) in externAttr.ext.getModuleEntries env i do
        let user := (privateToUserName n).toString
        for e in d.entries do
          if let .standard _ sym := e then externs := externs.insert user sym
        if let some ci := env.find? n then digests := digests.insert user (Digest.declDigest ci)
      for n in env.header.moduleData[i]!.constNames do
        let some ci := env.find? n | continue
        let user := (privateToUserName n).toString
        let ctorImpl := match n with
          | .str c "_impl" => compilerCtorIdx env c n
          | _ => false
        if ci.isUnsafe && !ctorImpl then
          unless allowedReplacements.any (·.impl == user) do unsafes := unsafes.insert user
          digests := digests.insert user (Digest.declDigest ci)
        if allowedReplacements.any (·.decl == user) then
          digests := digests.insert user (Digest.declDigest ci)
        for r in allowedRewrites do
          if r.lemma == n then
            for c in [r.lemma, r.decl, r.impl] do
              if let some ci := env.find? c then
                digests := digests.insert c.toString (Digest.declDigest ci)
        if (namesOf env n).any isEnvWriter then
          if m.getRoot == `CadView || m == `CadStartup then
            pins := pins.insert s!"cadWriters {repr (pluginPin m n ci)}"
          else writers := writers.insert user
  for row in pins.toArray.qsort (· < ·) do IO.println row
  let q (s : String) : String := (repr s).pretty
  IO.println "def externs : Array (String × String) := #["
  for (n, sym) in externs.toArray.qsort (·.1 < ·.1) do IO.println s!"  ({q n}, {q sym}),"
  IO.println "def unsafeDecls : Array String := #["
  for n in unsafes.toArray.qsort (· < ·) do IO.println s!"  {q n},"
  IO.println "def envWriterUsers : Array String := #["
  for n in writers.toArray.qsort (· < ·) do IO.println s!"  {q n},"
  IO.println "def digests : Array (String × String) := #["
  for (n, d) in digests.toArray.qsort (·.1 < ·.1) do IO.println s!"  ({q n}, {q d}),"
  return 0

/-- The usage text. -/
def usage : String :=
  "usage: lake exe ideil-proofs-check [--runtime-symbols FILE] --out DIR | --selftest \
    --lake-files MAP | --names MODULE... | --closed | --closed-planted \
    MODULE | --pins | --scan [--print] --lake-files MAP --source-roots ROOTS ROOT...   (run from \
    proofs/; MAP and ROOTS as scripts/sealed-build.sh writes them)"

end ProofsCheck

open ProofsCheck in
/-- Parses the arguments, runs the check or the self-test, sets the exit code. Every import of the
check loads no extension and runs with initializers off, so no code of the modules it reads runs
in it. Only the verdict's printing step, after every check passed, enables initializers for its
one import, the toolchain's `Init` with its extensions (`printEnv`), the last import of the
process. It refuses to start if initializers are enabled. -/
def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  if ← isInitializerExecutionEnabled then
    IO.eprintln "ideil-proofs-check: initializers are enabled in this process; refusing to run"
    return 2
  let (runtime, args) := match args with
    | "--runtime-symbols" :: f :: rest => ((f : System.FilePath), rest)
    | rest => ("", rest)
  let cs ← readCSyms "../scripts/c-symbols.txt" runtime
  match args with
  | ["--selftest", "--lake-files", m] =>
    return if ← selftest cs (← readLakeFiles m) then 0 else 1
  | ["--closed"] => printClosed `IdeilGui.ProductMain guarded
  | ["--closed-planted", m] => printClosed m.toName (plantedGuarded m.toName)
  | ["--pins"] => printPins
  | "--scan" :: "--print" :: "--lake-files" :: m :: "--source-roots" :: r :: roots@(_ :: _) =>
    scanMain (roots.toArray.map String.toName) m r cs true
  | "--scan" :: "--lake-files" :: m :: "--source-roots" :: r :: roots@(_ :: _) =>
    scanMain (roots.toArray.map String.toName) m r cs false
  | "--names" :: mods@(_ :: _) =>
    for n in ← ownNames (mods.toArray.map String.toName) do IO.println n
    return 0
  | ["--out", dir] =>
    let mods ← modulesUnder "." "IdeilProofs"
    if mods.isEmpty then
      IO.eprintln "ideil-proofs-check: no modules under IdeilProofs/ (run it from proofs/)"
      return 2
    let r ← load mods allowedAxioms "." cs
    let mut faults := r.faults
    for d in ["Ideil", "IdeilGui"] do
      for m in ← modulesUnder ".." d do
        let file := sourceFile ".." m
        for hit in scanSource productRefusal? (← IO.FS.readFile file) do
          faults := faults.push s!"{file}: {hit}"
    let r := { r with
      faults := faults ++ (← coverProduct mods cs) ++ (← cFaults "../c" guarded) }
    -- the theorems and the version as data; then the decision, and only on PASS the printing
    let env ← importModules ((mods.push `Ideil.Core.Version).map fun m => { module := m }) {}
    verdictOut dir r env (← IO.FS.readFile "../scripts/toolchain-pins.txt")
  | _ =>
    IO.eprintln usage
    return 2
