/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanTests.Reach.Graph

/-!
# What the theorems are about, against what the shipped programs run

The README groups theorems by the definitions their statements mention.
`bash scripts/proofs-check.sh` writes the definitions counted by `ProofsCheck.subjectsOf` for
each theorem of *Proved Properties* to `manual/proved-subjects.tsv`. An empty row of subjects
can arise from a statement about Lean's own operations or types, or about definitions outside
the scan, such as those in `CadView`. These rows are counted separately.
Here each shipped program's root (`productRoots`) is imported in a
process of its own and the constants its code can run are computed: everything `main` and the
module initializers refer to, followed through `World.uses` (values, `@[implemented_by]`
targets, unsafe twins) and `@[csimp]` replacements. A theorem is about *functions the product
runs* when its statement mentions a definition among them and every other IDEiL definition it
mentions is one written only to state the property (a reference matcher, a well-formedness
predicate, an inverse: `specificationDefs` in `LeanTests/Reach/Allow.lean`, each with its
reason). Any other theorem with a nonempty row of subjects must be named, with its reason, in
`theoremsNotRun` there. An entry of either list that nothing needs fails as stale.

## Main definitions

* `productRoots`: the root files of the programs the app ships.
* `runConstants`: what a root's code can run.
* `check`: the comparison, its table and its problems.

## Implementation notes

The reference graph is the one the reach gate itself uses (`LeanTests.Reach.World`), so "runs"
means what the compiler is given: a definition a program mentions only in a proof, or only in
the type of something it runs, counts as run; dead code that the compiler drops later counts too.
It is a statement about references in the built environments, not about which branches execute.
-/

open Lean

namespace LeanTests.Reach.Theorems

/-- The root files of the programs the app ships: the terminal UI's and the GUI's product roots
and the engine (`ideil-product`, `ideil-gui-product`, `ideil-engine`). -/
def productRoots : Array String :=
  #["ProductMain.lean", "IdeilGui/ProductMain.lean", "EngineProductMain.lean"]

/-- The file `bash scripts/proofs-check.sh` writes the theorems' definitions to. -/
def subjectsFile : System.FilePath := "manual/proved-subjects.tsv"

/-- One theorem and the IDEiL definitions its statement mentions. -/
structure Row where
  /-- The theorem's full name. -/
  thm : String
  /-- The definitions, full names. -/
  subjects : Array String

/-- The rows of `subjectsFile` (comment lines skipped). -/
def readRows : IO (Array Row) := do
  let text ← IO.FS.readFile subjectsFile
  return (text.splitOn "\n").toArray.filterMap fun l =>
    if l.isEmpty || l.startsWith "#" then none else
    match l.splitOn "\t" with
    | [t, ss] => some { thm := t, subjects := (ss.splitOn " ").toArray.filter (· != "") }
    | _ => none

/-- The constants the code of the environment `w` can run, starting from `main` and every
module initializer (`initialize` and `builtin_initialize` declarations and their actions), along
`World.uses` and the `@[csimp]` replacements. Only constants outside the toolchain are followed
(the toolchain's code cannot refer back to IDEiL's). -/
def runConstants (w : World) : Std.HashSet Name := Id.run do
  let inits : Array (Name × Name) := (World.paramsOf w.env regularInitAttr).toArray ++
    (World.paramsOf w.env builtinInitAttr).toArray
  let mut roots : Array Name := #[`main]
  for (n, f) in inits do
    roots := roots.push n
    if f != Name.anonymous then roots := roots.push f
  let csimp := w.csimpPairs
  let mut seen : Std.HashSet Name := {}
  let mut queue : Array Name := #[]
  for r in roots do
    unless seen.contains r do
      seen := seen.insert r
      queue := queue.push r
  let mut i := 0
  while h : i < queue.size do
    let n := queue[i]
    i := i + 1
    let next := ((w.env.find? n).map w.uses).getD #[] ++
      (csimp.filter (·.1 == n)).map (·.2)
    for u in next do
      if !seen.contains u && w.isSubject u then
        seen := seen.insert u
        queue := queue.push u
  return seen

/-- The child's part: of the definitions `subjectsFile` names, those the program of root module
`m` can run, one per line. -/
def reachedLines (sysroot : System.FilePath) (m : Name) : IO (Array String) := do
  let w ← World.load sysroot #[m]
  let run := runConstants w
  let rows ← readRows
  let mut out : Std.HashSet String := {}
  for r in rows do
    for sub in r.subjects do
      if run.contains sub.toName then out := out.insert sub
  return out.toArray.qsort (· < ·)

/-- How many theorems of each kind there are. -/
structure Counts where
  /-- Every theorem of the chapter. -/
  all : Nat
  /-- About definitions a shipped program runs. -/
  product : Nat
  /-- About an IDEiL definition that no shipped program runs. -/
  notRun : Nat
  /-- Statements with no definition counted by `ProofsCheck.subjectsOf`. -/
  lean : Nat
  deriving BEq, Repr

/-- Count rows with no subjects separately. Among the rest, theorems named in `allowed`
count as not run and the others as about what runs. When `compare` finds no problem, it counts
the same from the shipped programs (`check` compares the two). -/
def classify (rows : Array Row) (allowed : Array (String × String)) : Counts :=
  let lean := (rows.filter (·.subjects.isEmpty)).size
  let notRun := (rows.filter fun r => !r.subjects.isEmpty && allowed.any (·.1 == r.thm)).size
  { all := rows.size, product := rows.size - lean - notRun, notRun := notRun, lean := lean }

/-- What the comparison found: the table's lines, the problems and the counts. -/
structure Outcome where
  /-- One line per theorem not run, and the counts. -/
  table : Array String := #[]
  /-- What fails the check. -/
  problems : Array String := #[]
  /-- The counts the comparison found. -/
  counts : Counts := { all := 0, product := 0, notRun := 0, lean := 0 }

/-- Compares `rows` with the definitions the shipped programs run (`run`), the definitions
written only to state properties (`specs`: definition, reason) and the theorems allowed not to be
about what runs (`allowed`: theorem, reason). A theorem passes when its statement mentions a
definition a shipped program runs and every other definition it mentions is in `specs`; one that
mentions IDEiL definitions and does not pass must be in `allowed`. An entry of either list that
nothing needs is stale. -/
def compare (rows : Array Row) (run : Std.HashSet String)
    (specs allowed : Array (String × String)) : Outcome := Id.run do
  let mut o : Outcome := {}
  let mut product := 0
  let mut none_ := 0
  let mut specUsed : Std.HashSet String := {}
  for r in rows do
    if r.subjects.isEmpty then
      none_ := none_ + 1
      o := { o with table := o.table.push s!"no counted definition: {r.thm}" }
      if allowed.any (·.1 == r.thm) then
        let p := s!"theorems: {r.thm} is listed in LeanTests/Reach/Allow.lean (theoremsNotRun), \
          but its statement mentions no counted definition (stale)"
        o := { o with problems := o.problems.push p }
      continue
    let notRun := r.subjects.filter (!run.contains ·)
    for d in notRun do if specs.any (·.1 == d) then specUsed := specUsed.insert d
    let essential := notRun.filter fun d => !specs.any (·.1 == d)
    let passes := notRun.size < r.subjects.size && essential.isEmpty
    let listed := allowed.find? (·.1 == r.thm)
    if passes then
      product := product + 1
      if listed.isSome then
        let p := s!"theorems: {r.thm} is listed in LeanTests/Reach/Allow.lean (theoremsNotRun), \
          but a shipped program runs what it is about (stale)"
        o := { o with problems := o.problems.push p }
    else
      let what := if essential.isEmpty then notRun else essential
      let line := s!"not run by the product: {r.thm} ({", ".intercalate what.toList})"
      o := { o with table := o.table.push line }
      if listed.isNone then
        let p := s!"theorems: {r.thm} is about {", ".intercalate what.toList}, which no shipped \
          program runs, and LeanTests/Reach/Allow.lean (theoremsNotRun) does not name it"
        o := { o with problems := o.problems.push p }
  for (t, _) in allowed do
    unless rows.any (·.thm == t) do
      let p := s!"theorems: {t} is listed in LeanTests/Reach/Allow.lean but is no theorem of \
        the chapter (stale)"
      o := { o with problems := o.problems.push p }
  for (d, _) in specs do
    unless specUsed.contains d do
      let p := s!"theorems: {d} is listed in LeanTests/Reach/Allow.lean (specificationDefs) but \
        no theorem needs it there: a shipped program runs it, or no statement mentions it (stale)"
      o := { o with problems := o.problems.push p }
  let line := s!"theorems: {rows.size} in all; {product} about definitions a shipped program \
    runs, {rows.size - product - none_} not, {none_} with no counted definition"
  let counts : Counts :=
    { all := rows.size, product := product, notRun := rows.size - product - none_, lean := none_ }
  return { o with table := o.table.push line, counts := counts }

/-! ## The counts in the README -/

/-- The file that states the counts, in the block between `countsBegin` and `countsEnd`. -/
def countsFile : System.FilePath := "README.md"

/-- The line that opens the block of counts. -/
def countsBegin : String :=
  "<!-- Theorem counts: written by `lake exe ideil-reach counts --update`; the gate checks them -->"

/-- The line that closes the block of counts. -/
def countsEnd : String := "<!-- End of the theorem counts. -->"

/-- The block of counts (Markdown list items), each count with what it means. -/
def countsBlock (c : Counts) : String :=
  s!"- There are {c.all} theorems: the public theorems of `proofs/` that the manual's chapter lists,
  one row each in `manual/proved-subjects.tsv`, which `bash scripts/proofs-check.sh --update`
  writes (the lemmas the proofs share and private lemmas are checked the same way and are not
  counted). \"Proved\" here means only this: `bash scripts/proofs-check.sh`, described below,
  passes on the commit in question; the gate runs that check every time. The theorems fall into
  three groups, by the definitions their statements mention:
  - {c.product} are about functions a shipped program runs (the text buffer's edits, undo, the
    wheel's bookkeeping, the parsing of a `lean-toolchain` file, the buttons the Library offers,
    and more): the statement mentions a definition that the code of the terminal program, the app
    or the engine refers to, and every other IDEiL definition it mentions is one written only to
    state the property (named, with its reason, in `specificationDefs` of
    `LeanTests/Reach/Allow.lean`). The gate checks this against the compiled Lean environments of
    those programs' root modules (`lake exe ideil-reach check`). It is a fact about references in
    that compiled code, not about which branches run.
  - {c.notRun} are about an IDEiL definition that no shipped program refers to: for example a fold
    written in `proofs/`, a stated invariant of the GUI's drawing (`balanced`, `Valid`) that no
    program computes, or a Lean decoder of the GUI's frame bytes that only the tests run.
    `theoremsNotRun` in the same file names each of them with the reason it is kept.
  - {c.lean} mention no definition counted by `ProofsCheck.subjectsOf`. These statements can use
    Lean's own operations or types, or definitions from modules such as `CadView` that the
    scan omits.
"

/-- `text` with the block of counts replaced by `block`, or `none` when the two marker lines are
not there exactly once each, in order. -/
def withBlock (text block : String) : Option String :=
  match text.splitOn (countsBegin ++ "\n") with
  | [pre, rest] =>
    match rest.splitOn countsEnd with
    | [_, post] => some (pre ++ countsBegin ++ "\n" ++ block ++ countsEnd ++ post)
    | _ => none
  | _ => none

end LeanTests.Reach.Theorems
