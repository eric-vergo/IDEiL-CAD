/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean
import Lean.Util.Diff

/-!
# The check of the compiled library

Run by `scripts/sketch-proofs.sh gate` once the library is built, as
`lake env lean --run axioms.lean` in this folder. It reads the compiled library and fails when

* a file of `SketchProofs/` is not in the library, so that Lake did not build it;
* a declaration of the library depends on more than Lean's three standard axioms, as an unfinished
  proof (`sorryAx`) or a proof by compiled code (`Lean.ofReduceBool`) does;
* a statement (a declaration of the namespace `Sketch.Spec` that is a proposition, or one for each
  value of its parameters) has no theorem that proves it for all values of its parameters;
* a statement is outside the two files `trusted`, or the statements are not those of the record
  `statements.txt`.

The record holds the meaning of the statements: each definition of `SketchProofs/Drawing.lean` and
`SketchProofs/Statements.lean`, and each definition that these use from `sketch/`, from leancad and
from the other files, with its name, its binders, its type and its body, as Lean prints them from
the compiled library, and the theorem that proves each statement. The functions that the statements
are about (`subjects` below) are in it by name only, and the definitions of Lean and Mathlib are not
in it. A statement that is weakened, takes a new parameter or is left out is a difference, and so is
a changed definition that a statement uses. After a change that is meant, `lake env lean --run
axioms.lean record` (`scripts/sketch-proofs.sh record`) writes the record again, and the change is
then read in its diff.

The check prints the names of the declarations it read, and for each statement its theorem.
-/

open Lean Meta

/-- The three axioms that Lean's own library and Mathlib rest on. -/
def standard : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

/-- The files whose definitions a reader must trust. -/
def trusted : Array Name := #[`SketchProofs.Drawing, `SketchProofs.Statements]

/-- The functions that the statements are about. What they compute is proved here, so the record
names them without their bodies. -/
def subjects : Array Name :=
  #[`Sketch.check, `Sketch.solve, `Sketch.proposal, `Sketch.fits, `Sketch.Exact.cosSin,
    `Sketch.revolveCutter, `Sketch.extrudeCutter]

/-- The packages besides Lean and Mathlib whose definitions can be part of the meaning. -/
def packages : Array Name := #[`SketchProofs, `Sketch, `LeanKernel, `Proofs]

/-- The file that holds the record. -/
def recordFile : System.FilePath := "statements.txt"

/-- The first lines of the record. -/
def recordHead : String :=
  "-- Released under Apache 2.0 license as described in the file LICENSE.\n\
   -- Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)\n\
   -- What sketch-proofs/ states: the definitions of SketchProofs/Drawing.lean and\n\
   -- SketchProofs/Statements.lean and those they use, as Lean prints them, and the theorem of\n\
   -- each statement.\n\
   -- Written by `bash scripts/sketch-proofs.sh record`; the gate fails when it differs.\n"

/-- How the record prints: every binder with its type, every name in full, nothing left out. -/
def printing (o : Options) : Options :=
  let o := [`pp.fullNames, `pp.funBinderTypes, `pp.piBinderTypes, `pp.letVarTypes, `pp.proofs,
    `pp.deepTerms, `pp.numericTypes, `pp.coercions.types].foldl (·.setBool · true) o
  o.set `pp.maxSteps (1000000 : Nat)

/-- An expression as the record prints it, from the column `column`, its further lines indented by
`indent`. -/
def shown (e : Expr) (column indent : Nat) : MetaM String := do
  return (← ppExpr e).pretty (width := 100) (indent := indent) (column := column)

/-- What the record says of one constant, or nothing for one that Lean made itself. -/
def entry (c : ConstantInfo) : MetaM (Option String) := do
  let env ← getEnv
  let n := privateToUserName c.name
  -- a definition by recursion prints as a call of its body, which has the name `_f`
  if (n.isInternalDetail && n.getString! != "_f") || isAuxRecursor env c.name ||
      isAuxRecursor env c.name.getPrefix || isNoConfusion env c.name ||
      n.getString! matches "ctorIdx" | "noConfusionType" then return none
  let head := fun (kind : String) => do
    let start := s!"{kind} {n} : "
    return start ++ (← shown c.type start.length 4)
  match c with
  | .defnInfo d =>
    if env.isProjectionFn c.name then return none
    return some s!"{← head "def"} :=\n  {← shown d.value 2 2}"
  | .inductInfo _ => return some (← head "inductive")
  | .ctorInfo _ => return some (← head "constructor")
  | .axiomInfo _ => return some (← head "axiom")
  | .opaqueInfo _ => return some (← head "opaque")
  | _ => return none

/-- What the constants `start` use from `packages`, themselves or through others, without going into
`subjects`. -/
def meaning (env : Environment) (start : Array ConstantInfo) : Array ConstantInfo := Id.run do
  let ours := fun (n : Name) => (env.getModuleIdxFor? n).any fun i =>
    packages.contains env.header.moduleNames[i]!.getRoot
  let mut seen : NameSet := {}
  let mut todo := start
  let mut found := #[]
  while h : todo.size > 0 do
    let c := todo[todo.size - 1]
    todo := todo.pop
    let mut used := c.type.getUsedConstants ++ (c.value?.map (·.getUsedConstants)).getD #[]
    if let .inductInfo i := c then used := used ++ i.ctors.toArray
    for n in used do
      if ours n && !seen.contains n && !subjects.contains n then
        seen := seen.insert n
        if let some c := env.find? n then
          unless c matches .thmInfo _ do
            todo := todo.push c
            found := found.push c
  return found

/-- Whether the declaration is a proposition, or one for each value of its parameters. -/
def isStatement (c : ConstantInfo) : MetaM Bool :=
  forallTelescopeReducing c.type fun _ t => return (← whnf t).isProp

/-- What a theorem that proves the statement `g` says: that it holds, for all values of its
parameters. -/
def proved (g : ConstantInfo) : MetaM Expr :=
  forallTelescopeReducing g.type fun xs _ =>
    mkForallFVars xs (mkAppN (.const g.name (g.levelParams.map .param)) xs)

/-- Runs `x` on the compiled library, with no limit on its work. -/
def inMeta {α : Type} (env : Environment) (x : MetaM α) : IO α := do
  let ctx := { fileName := "", fileMap := default, options := printing {}, maxHeartbeats := 0 }
  return (← x.run'.toIO ctx { env }).1

/-- Reads the compiled library and checks it, or writes the record when the argument is `record`;
the exit status is 0 when every check passes, 2 for other arguments. -/
unsafe def main (args : List String) : IO UInt32 := do
  unless args.isEmpty || args == ["record"] do
    IO.println "axioms: the one argument it takes is `record`"
    return 2
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `SketchProofs }] {} (loadExts := true)
  let files := (← System.FilePath.walkDir "SketchProofs").filter (·.extension == some "lean")
  let modules := #[`SketchProofs] ++
    files.map fun f => (f.withExtension "").components.foldl .str .anonymous
  let mut bad := false
  for m in modules.filter fun m => !env.header.moduleNames.contains m do
    IO.println s!"axioms: {m} is not part of the library (SketchProofs.lean does not import it)"
    bad := true
  let from? := fun (c : ConstantInfo) => (env.getModuleIdxFor? c.name).map
    (env.header.moduleNames[·]!)
  let mine := env.constants.fold (init := #[]) fun (l : Array ConstantInfo) _ c =>
    if (from? c).any modules.contains then l.push c else l
  let mine := mine.qsort fun a b => a.name.lt b.name
  for (n, axs) in ← inMeta env (mine.mapM fun c => return (c.name, ← collectAxioms c.name)) do
    let more := axs.filter (!standard.contains ·)
    unless more.isEmpty do
      IO.println s!"axioms: {n} rests on {more}"
      bad := true
  let named := mine.filter (!·.name.isInternalDetail) |>.map (·.name)
  for n in named do IO.println s!"read {n}"
  let goals ← inMeta env <| mine.filterM fun c => do
    return c.name.getPrefix == `Sketch.Spec && !(c matches .thmInfo _) && (← isStatement c)
  if goals.isEmpty then
    IO.println "axioms: no statement was found in the namespace Sketch.Spec"
    bad := true
  let mut record := recordHead
  for m in trusted do
    record := record ++ s!"\n-- {m}\n"
    for c in mine.filter (from? · == some m) do
      if let some t ← inMeta env (entry c) then record := record ++ s!"\n{t}\n"
  let start := mine.filter fun c => (from? c).any trusted.contains && !(c matches .thmInfo _)
  record := record ++
    "\n-- What they use from elsewhere: sketch/, leancad and the other files of this package\n"
  for c in (meaning env start).qsort fun a b => a.name.lt b.name do
    unless (from? c).any trusted.contains do
      if let some t ← inMeta env (entry c) then record := record ++ s!"\n{t}\n"
  record := record ++ "\n-- The theorem of each statement\n\n"
  for g in goals do
    unless (from? g).any trusted.contains do
      IO.println s!"axioms: the statement {g.name} is outside the files that the record holds"
      bad := true
    let p ← inMeta env (proved g)
    match mine.find? fun c => (c matches .thmInfo _) && c.type.eqv p with
    | some t =>
      IO.println s!"{g.name} is proved by {t.name}"
      record := record ++ s!"theorem {t.name} : {← inMeta env (shown p 2 4)}\n"
    | none => IO.println s!"axioms: no theorem proves {g.name}"; bad := true
  if mine.isEmpty then bad := true
  if args == ["record"] then
    if bad then
      IO.println s!"axioms: the record is not written"
      return 1
    IO.FS.writeFile recordFile record
    IO.println s!"axioms: {recordFile} is written"
    return 0
  let old ← if ← recordFile.pathExists then IO.FS.readFile recordFile else pure ""
  unless old == record do
    IO.println s!"axioms: the statements are not those of {recordFile} (- recorded, + now):"
    let was := old.splitOn "\n" |>.toArray
    let now := record.splitOn "\n" |>.toArray
    for (a, l) in Diff.diff was now do
      unless a matches .skip do IO.println s!"{a.linePrefix} {l}"
    bad := true
  IO.println s!"axioms: {if bad then "FAIL" else "PASS"} ({mine.size} declarations, {named.size} \
    of them named above, in {modules.size} files; the others are Lean's own auxiliary ones)"
  return if bad then 1 else 0
