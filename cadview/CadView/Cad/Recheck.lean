/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean
import CadView.Cad.Weaker

/-!
# Lean's kernel checks again what a term relies on

Compiled code relies on proofs without checking them (an index proved to be in bounds, a case proved
impossible), and the compiler relies on the equation of a `@[csimp]` lemma in the same way. The
search of axioms (`CadView.Cad.unprovedProofs`) judges a proof by the axioms it rests on, but a
declaration that Lean's kernel never checked rests on the three standard axioms and can be false: a
theorem admitted while `debug.skipKernelTC` is set, or a declaration that a metaprogram adds
without the kernel's check (`Lean.Kernel.Environment.addDeclWithoutChecking`). So, before a term
is evaluated, `CadView.Cad.recheck` has Lean's kernel check again every declaration in the term's
reach outside leancad and Lean's own library, and `#cad` evaluates the term only when the kernel
accepts every one of them now.

The reach (`CadView.Cad.reachOf`) holds the constants that the kernel reads when it checks a
declaration: those of its type and of its value (a definition, a theorem, an opaque constant), of an
inductive type's type and constructors, and of a recursor's type, from the given roots and through
every constant outside leancad and Lean's own library, theorems included. leancad and Lean's own
library (`CadView.Cad.trustedConst`) are where the reach stops: their modules were checked when
they were built.

Each declaration of the reach is checked in place: the kernel's own check of a declaration
(`Lean.Kernel.Environment.addDeclCore`, which no option turns off) of the same universe parameters,
type and value under a name that the environment does not hold, in the kernel's environment of the
command, and the result is dropped. The check of one declaration takes the types and values of the
others as the environment holds them, and each of those is checked in its turn, so the whole reach
is checked once it holds no declaration that is defined through itself: a chain of declarations
that leads back to where it began is reported (`CadView.Cad.Unchecked.cycle`), as is a name of the
reach that the environment does not hold (`CadView.Cad.Unchecked.missing`); the kernel accepts
neither, but a declaration added without its check can have both. What this does for each kind of
declaration:

* a definition (also one by structural or well-founded recursion, whose value is a term of the
  recursor or of `WellFounded.fix`), a theorem, an axiom and an `opaque` constant: checked as
  they are, with the safety they have; the definitions of a `mutual` block one by one, each naming
  the others as the environment holds them;
* a `partial` definition: its opaque constant (whose value is an inhabitant of its type) is
  checked as it is, and its body, the unsafe definition that compiled code runs in its place
  (`Compiler.mkUnsafeRecName`), as a safe definition of the same value in which each call of such
  a body is a call of the constant whose place it takes (`CadView.Cad.untwin`), so with the rules
  that keep a proof true; the body that Lean adds for the compiled code of a definition by
  recursion (with the safety `partial`) the same;
* the code that Lean makes for the constructor index of an inductive type (`T.ctorIdx._impl`,
  `CadView.Cad.ctorIdxCode`), an unsafe definition that reads the tag of its argument and holds no
  proof: checked as it is, with the rules of unsafe code;
* any other unsafe code (an `unsafe` declaration of any kind, or a definition with the safety
  `partial`), which only `implemented_by` can make compiled code run: not checked, and a reason
  (`CadView.Cad.Unchecked.unsafeCode`). The kernel checks unsafe code without the rules that keep
  a proof true: an unsafe definition defined through itself, or an unsafe type that is not
  positive, proves a false statement without `sorry` or an axiom;
* an inductive type, with its constructors and recursors: not added again. Lean's kernel checks
  every inductive type when it is added, also while `debug.skipKernelTC` is set and through
  `addDeclWithoutChecking`, and makes its constructors and recursors itself; the constants that
  their types name are in the reach and checked.

The kernel's environment can hold another declaration of a name than the one that Lean elaborated
and compiled: a declaration added without the kernel's check under a name that is taken replaces
the kernel's declaration and leaves the elaborator's, and the compiled code, as they were (Lean
prints the panic "duplicate normalized declaration name"); and when the kernel refuses a
declaration, Lean keeps the elaborator's and puts an axiom of its name into the kernel's
environment, also when the error is not shown (`#guard_msgs (drop error)`). So each declaration
of the reach, also one kept as accepted, is compared with the elaborator's declaration of its name
(`CadView.Cad.sameDecl`), and a difference is a reason too
(`CadView.Cad.Unchecked.twoDeclarations`). In a module built with such a metaprogram, the
module's declarations are the kernel's and only its compiled code is the old one: no declaration
shows that, and `#cad` does not detect it (the design note, "What is not detected").

A declaration that the kernel does not accept, a cycle, a missing name, a second declaration and
unsafe code are reasons (`CadView.Cad.Unchecked`) why `#cad` does not evaluate the term. The
check of one declaration stops at the command's `maxHeartbeats` and `maxRecDepth`, and a reach of
more declarations than the budget (`cad.kernelBudget`, counted over the whole reach, checked
before or not) is not checked at all; either is a reason too, as a proof that was not checked can
be false.

What the kernel accepted is kept, by the limits it was checked under: for a declaration of an
imported module, for that import (`CadView.Cad.recheckedImports`, `CadView.Cad.registerImportRef`),
as an imported declaration does not change while its import lasts; for a declaration of the module
being elaborated, in the environment itself (`CadView.Cad.recheckedHere`), so that it holds for
the environments that grow from that one and for no other. Each entry is keyed by a hash of the
declaration and of its reach (`CadView.Cad.reachHashes`). In the environments that grow from one
environment, the kernel's declaration of a name changes only when a declaration is added without
the kernel's check under that name, and then it differs from the elaborator's, which the
comparison above refuses before anything kept is asked. A declaration is kept only with its whole
reach, when the kernel accepted all of it; what the reach holds, and so the budget, does not depend
on what is kept.

## Main definitions

* `CadView.Cad.reachOf`: the reach of a term.
* `CadView.Cad.recheck`: the kernel's check, again, of the reach.
* `CadView.Cad.Unchecked`: why a declaration is not relied on.

## Tags

CAD, kernel, proof, check
-/

namespace CadView.Cad

open Lean

/-- Why `#cad` does not rely on the declarations in the reach of a term (`recheck`). -/
inductive Unchecked where
  /-- Lean's kernel does not accept the declaration `c`, for the reason `why` (`kernelWhy`). -/
  | rejected (c : Name) (why : String)
  /-- Lean's kernel did not finish its check of `c` within the command's limits: `why` says which,
  and how to raise it. -/
  | unfinished (c : Name) (why : String)
  /-- The declaration `c` names `d`, which leads back to `c`: a declaration defined through
  itself. -/
  | cycle (c d : Name)
  /-- The declaration `c` names `d`, which the environment does not hold. -/
  | missing (c d : Name)
  /-- The reach holds `size` declarations outside leancad and Lean's own library (`more`: at
  least that many), more than the budget `budget`, so none was checked. -/
  | overBudget (size budget : Nat) (more : Bool)
  /-- The kernel's environment holds a declaration of `c` other than the one that Lean elaborated
  and compiled (`sameDecl`): a declaration added without the kernel's check under a name that is
  taken replaces the kernel's declaration and leaves the elaborator's, and the compiled code, as
  they were; a declaration that the kernel refused leaves the elaborator's and an axiom in the
  kernel's environment. -/
  | twoDeclarations (c : Name)
  /-- `c` is unsafe code (an `unsafe` declaration, or a definition with the safety `partial`)
  other than the body of a definition that compiled code runs in its place (`twinOf?`): Lean's
  kernel checks unsafe code without the rules that keep a proof true, so a proof in it can be
  false without `sorry` or an axiom (a definition defined through itself, a type that is not
  positive). -/
  | unsafeCode (c : Name)
  deriving Inhabited, BEq

/-- The most declarations outside leancad and Lean's own library in the reach of a term that `#cad`
has Lean's kernel check again (`cad.kernelBudget`). -/
def kernelBudget : Nat := 5000

/-- What Lean's kernel accepted again with its whole reach, by the limits of the check
(`maxHeartbeats` in heartbeats and `maxRecDepth`) and by the number of modules that were taken as
they were built (`stopsAt`): for each of these, each declaration with the hash of its reach
(`reachHashes`), so that an entry holds only for the declaration as it was checked, with everything
below it as it was. -/
abbrev Rechecked := Std.HashMap (Nat × Nat × Nat) (Std.HashSet (Name × UInt64))

/-- The declarations of imported modules that Lean's kernel accepted again with their whole reach
(`Rechecked`), for one import (`registerImportRef`): an imported declaration does not change while
its import lasts, and another import starts with none. -/
initialize recheckedImports : EnvExtension (ImportRef Rechecked) ← registerImportRef {}

/-- The declarations of the module being elaborated that Lean's kernel accepted again with their
whole reach (`Rechecked`), kept in the environment: it holds for the environments that grow from
the one it was kept in, and an environment that does not grow from it (an edit above, a command
elaborated without keeping what it added) does not see it. In those environments a declaration
changes only when one is added without the kernel's check under its name, which `recheck` refuses
(`Unchecked.twoDeclarations`) before it asks what is kept. -/
initialize recheckedHere : EnvExtension Rechecked ← registerEnvExtension (pure {})

/-- True if the reach of a check stops at the constant `c`: one of leancad or of Lean's own library
(`trustedConst`), or of one of the modules `taken`, which the check takes as they were built. -/
def stopsAt (env : Environment) (taken : Std.HashSet Name) (c : Name) : Bool :=
  trustedConst env c || (!taken.isEmpty && declaredWhere env taken.contains c)

/-- The reach of some constants (`reachOf`). -/
structure Reach where
  /-- Each constant met, with `false` while its walk is under way and `true` after. -/
  state : Std.HashMap Name Bool := {}
  /-- The constants of the reach outside leancad and Lean's own library, each after the constants
  of the reach that it names. -/
  order : Array Name := #[]
  /-- The cycles and the missing names that the walk found. -/
  faults : Array Unchecked := #[]
  /-- True when the walk stopped at its cap before it saw the whole reach. -/
  capped : Bool := false
  deriving Inhabited

/-- The name that stands for the inductive types of the block of an inductive type, a constructor or
a recursor `ci` in `kenv` (the first type of the block), `none` for any other constant. The
kernel adds the types, constructors and recursors of one block together, and they name each
other. -/
def blockOf (kenv : Kernel.Environment) : ConstantInfo → Option Name
  | .inductInfo v => v.all.head?
  | .recInfo v => v.all.head?
  | .ctorInfo v => match kenv.find? v.induct with
    | some (.inductInfo i) => i.all.head?
    | _ => some v.induct
  | _ => none

/-- True if the constant `ci` is neither `unsafe` nor `partial`: the kernel lets no such constant
use an `unsafe` or a `partial` one, so only these can be in a chain of definitions through which a
proof of a statement holds. -/
def safeConst (ci : ConstantInfo) : Bool :=
  !ci.isUnsafe && !ci.isPartial

/-- The constant `d` when the constant `c` of `kenv`, a definition `ci`, is named
`Compiler.mkUnsafeRecName d` and has the universe parameters and the type of the definition or
opaque constant `d` of `kenv`: the name and the type of the body that compiled code runs in the
place of `d` (the body of a `partial` definition, the code of a definition by recursion, or a
declaration of the same name and type that the file or a module makes). `none` otherwise. -/
def twinOf? (kenv : Kernel.Environment) (c : Name) (ci : ConstantInfo) : Option Name := do
  let .defnInfo v := ci | none
  let d ← Compiler.isUnsafeRecName? c
  match kenv.find? d with
  | some di@(.defnInfo _) | some di@(.opaqueInfo _) =>
    if di.levelParams == v.levelParams && di.type == v.type then some d else none
  | _ => none

/-- True if the constant `c` of `kenv`, `ci`, is the code that Lean makes for the constructor index
of an inductive type `T` (`T.ctorIdx._impl`, which `T.ctorIdx` names with `implemented_by`): an
unsafe definition with the universe parameters and the type of `T.ctorIdx` whose value reads the
tag of its last argument with `getObjTagNat` and does nothing else. It holds no proof, so no proof
that compiled code relies on comes from it. -/
def ctorIdxCode (kenv : Kernel.Environment) (c : Name) (ci : ConstantInfo) : Bool :=
  match c, ci with
  | .str idx@(.str ind "ctorIdx") "_impl", .defnInfo v =>
    v.safety == .unsafe && (kenv.find? ind matches some (.inductInfo _)) &&
      (kenv.find? idx).any (fun d => d.levelParams == v.levelParams && d.type == v.type) &&
      readsTag v.value
  | _, _ => false
where
  /-- True if `e` is `fun … x => getObjTagNat T x`. -/
  readsTag : Expr → Bool
    | .lam _ _ b _ => readsTag b || (b.isAppOfArity ``getObjTagNat 2 && b.appArg! == .bvar 0)
    | _ => false

/-- True if the constant `c` of `kenv`, `ci`, is unsafe code that is not a body run in the place
of another constant (`twinOf?`) nor Lean's code for a constructor index (`ctorIdxCode`): an
`unsafe` declaration of any kind, or a definition with the safety `partial`. -/
def unsafeCode (kenv : Kernel.Environment) (c : Name) (ci : ConstantInfo) : Bool :=
  !safeConst ci && (twinOf? kenv c ci).isNone && !ctorIdxCode kenv c ci

/-- The expression `e` with each constant `Compiler.mkUnsafeRecName d` of `kenv` that has the
universe parameters and the type of the constant `d` (`twinOf?`) replaced by `d`: the body of a
definition that compiled code runs in the place of another, with each call of such a body made a
call of the constant whose place it takes, as Lean elaborated it before it made the body. -/
def untwin (kenv : Kernel.Environment) (e : Expr) : Expr :=
  e.replace fun
    | .const n us => do
      let ci ← kenv.find? n
      let d ← twinOf? kenv n ci
      some (.const d us)
    | _ => none

/-- True if the declarations `a` and `b` are the same: kind, name, universe parameters, type,
value (of a definition, a theorem or an opaque constant) and safety. -/
def sameDecl (a b : ConstantInfo) : Bool :=
  ConstantKind.ofConstantInfo a == ConstantKind.ofConstantInfo b && a.name == b.name &&
    a.levelParams == b.levelParams && a.type == b.type &&
    a.value? (allowOpaque := true) == b.value? (allowOpaque := true) &&
    a.isUnsafe == b.isUnsafe && a.isPartial == b.isPartial

/-- The walk of `reachOf` from the constant `c` of `kenv`, which `env` places in its module:
every constant that `c` names (`ConstantInfo.getUsedConstantsAsSet`) outside leancad and Lean's own
library (`stopsAt`, which stops at the modules `taken` too), each once, recording the cycles among
constants that are neither unsafe nor partial (`safeConst`), except between members of one inductive
block (`blockOf`), and the names that `kenv` does not hold. It stops when it has met `cap`
constants. -/
partial def walkReach (env : Environment) (kenv : Kernel.Environment) (cap : Nat) (c : Name)
    (taken : Std.HashSet Name := {}) : StateM Reach Unit := do
  if (← get).state.contains c then return
  if (← get).state.size ≥ cap then
    modify fun r => { r with capped := true }
    return
  modify fun r => { r with state := r.state.insert c false }
  let some ci := kenv.find? c | return
  for d in ci.getUsedConstantsAsSet do
    if stopsAt env taken d then continue
    match (← get).state[d]? with
    | some true => pure ()
    | some false =>
      let other := kenv.find? d
      let inBlock := (blockOf kenv ci).isSome && (other.bind (blockOf kenv)) == blockOf kenv ci
      if safeConst ci && other.all safeConst && !inBlock then
        modify fun r => { r with faults := r.faults.push (.cycle c d) }
    | none =>
      if (kenv.find? d).isSome then walkReach env kenv cap d taken
      else modify fun r => { r with faults := r.faults.push (.missing c d) }
  modify fun r => { r with state := r.state.insert c true, order := r.order.push c }

/-- The reach of the constants `roots` in the environment `env`: the constants outside leancad and
Lean's own library that Lean's kernel reads when it checks them, and when it checks those, and so on
(`walkReach`), with the cycles and missing names found. The walk takes the roots in the order of
their names and stops when it has met `cap` constants. -/
def reachOf (env : Environment) (roots : Array Name) (cap : Nat) (taken : Std.HashSet Name := {}) :
    Reach :=
  let kenv := (env.setExporting false).toKernelEnv
  let roots := sortedNames (roots.filter fun c => !stopsAt env taken c && (kenv.find? c).isSome)
  (roots.forM (walkReach env kenv cap · taken)).run {} |>.2

/-- The hash of the declaration `ci` itself: its name, universe parameters, type, value (for a
definition, a theorem or an opaque constant) and whether it is unsafe. -/
def declHash (ci : ConstantInfo) : UInt64 :=
  mixHash (hash ci.name) <| mixHash (hash ci.levelParams) <| mixHash (hash ci.type) <|
    mixHash (hash (ci.value? (allowOpaque := true))) (hash ci.isUnsafe)

/-- For each constant of `order` (`Reach.order`, each after the constants of the reach that it
names), the hash of the constant with those of the constants of the reach that it names
(`declHash`): two hashes differ when the declaration or a declaration below it differs. -/
def reachHashes (env : Environment) (kenv : Kernel.Environment) (order : Array Name)
    (taken : Std.HashSet Name := {}) : Std.HashMap Name UInt64 := Id.run do
  let mut out : Std.HashMap Name UInt64 := {}
  for c in order do
    let some ci := kenv.find? c | continue
    let mut h := declHash ci
    for d in ci.getUsedConstantsAsSet do
      unless stopsAt env taken d do h := mixHash h (out.getD d 0)
    out := out.insert c h
  return out

/-- Why Lean's kernel does not accept a declaration, in words, from its exception `e`. -/
def kernelWhy : Kernel.Exception → String
  | .unknownConstant _ n => s!"it names {userName n}, which the kernel does not hold"
  | .alreadyDeclared _ n => s!"the name {userName n} is taken"
  | .declTypeMismatch .. => "its value does not have its type"
  | .declHasMVars .. | .declHasFVars .. => "it holds a hole or a free variable"
  | .funExpected .. => "it applies what is not a function"
  | .typeExpected .. => "it uses as a type what is not one"
  | .letTypeMismatch .. | .exprTypeMismatch .. | .appTypeMismatch .. =>
    "a part of it does not have the type that it is used at"
  | .invalidProj .. => "it takes a field of what has none"
  | .thmTypeIsNotProp .. => "it is a theorem whose statement is not a proposition"
  | .other msg => ((msg.splitOn "\n").head?.getD msg).trimAscii.toString
  | .deterministicTimeout => "it took more than maxHeartbeats allows"
  | .excessiveMemory => "it took more memory than the kernel allows"
  | .deepRecursion => "it went deeper than maxRecDepth allows"
  | .interrupted => "it was interrupted"

/-- The declaration that has Lean's kernel of `kenv` check the constant `ci` again under the name
`fresh`: the same universe parameters, type and value (and safety and hints for a definition),
alone in its block; for the body of a definition that compiled code runs in the place of another
(`twinOf?`), a safe definition of its value with each call of such a body made a call of the
constant whose place it takes (`untwin`), so that the kernel checks it with the rules that keep a
proof true; Lean's code for a constructor index (`ctorIdxCode`) as it is, with the rules of unsafe
code; `none` for an inductive type, a constructor, a recursor or a quotient, which the kernel makes
or checks whenever they are added. Other unsafe code is not checked (`unsafeCode`). -/
def recheckDecl (kenv : Kernel.Environment) (fresh c : Name) : ConstantInfo → Option Declaration
  | .axiomInfo v => some (.axiomDecl { v with name := fresh })
  | ci@(.defnInfo v) =>
    let v := { v with name := fresh, all := [fresh] }
    if v.safety == .safe then some (.defnDecl v)
    else if (twinOf? kenv c ci).isSome then
      some (.defnDecl { v with safety := .safe, value := untwin kenv v.value })
    else some (.mutualDefnDecl [v])
  | .thmInfo v => some (.thmDecl { v with name := fresh, all := [fresh] })
  | .opaqueInfo v => some (.opaqueDecl { v with name := fresh, all := [fresh] })
  | _ => none

/-- A name that the kernel's environment `kenv` does not hold: `_cadKernelCheck_i` with the least
index `i`. -/
def freshCheckName (kenv : Kernel.Environment) : Name := Id.run do
  let mut i := 1
  while (kenv.find? ((`_cadKernelCheck).appendIndexAfter i)).isSome do i := i + 1
  return (`_cadKernelCheck).appendIndexAfter i

/-- Has Lean's kernel check again every declaration in the reach of the constants `roots`
(`reachOf`): each declaration of the reach is first compared with the elaborator's declaration of
its name (`sameDecl`) and looked at for unsafe code (`unsafeCode`); then each one that is not kept
as accepted by the limits of this command (`recheckedImports`, `recheckedHere`) is checked in
place (`recheckDecl`) with the command's `maxHeartbeats` and `maxRecDepth` and its cancellation.
The answer is empty when the kernel accepts the whole reach, and then every declaration of the
reach is kept as accepted; else it holds why not (`Unchecked`): the cycles and missing names of the
reach, each declaration that differs from the elaborator's, the unsafe code (named at each
declaration through which the reach enters it), each declaration that the kernel does not accept or
did not finish, or, for a reach of more than `budget` declarations, that alone, with nothing
checked. The reach stops at the modules `taken` too, which are then taken as they were built; the
words for such an answer say so (`CadView.Cad.Claim.words`). -/
def recheck (roots : Array Name) (budget : Nat) (taken : Std.HashSet Name := {}) :
    CoreM (Array Unchecked) := do
  let env ← getEnv
  let opts ← getOptions
  let limits := (Core.getMaxHeartbeats opts, maxRecDepth.get opts, taken.size)
  -- the walk goes on past the budget only so far, to say how many declarations were left
  let cap := max (budget + 1) (budget * 4)
  let reach := reachOf env roots cap taken
  if reach.capped || reach.order.size > budget then
    return #[.overBudget reach.state.size budget reach.capped]
  let elabEnv := env.setExporting false
  let kenv := elabEnv.toKernelEnv
  -- each declaration as the kernel holds it is the one that Lean elaborated and compiled, kept as
  -- accepted or not
  let mut faults := reach.faults
  for c in reach.order do
    let some ci := kenv.find? c | continue
    unless (elabEnv.find? c).any (sameDecl · ci) do faults := faults.push (.twoDeclarations c)
  -- unsafe code: named for each declaration through which the reach enters it
  let unsafeConsts := reach.order.filter fun c => (kenv.find? c).any (unsafeCode kenv c)
  unless unsafeConsts.isEmpty do
    let named := reach.order.foldl (init := (∅ : NameSet)) fun acc c =>
      if unsafeConsts.contains c then acc
      else match kenv.find? c with
        | some ci => ci.getUsedConstantsAsSet.foldl (·.insert ·) acc
        | none => acc
    let entries := unsafeConsts.filter fun c => roots.contains c || named.contains c
    faults := faults ++ (if entries.isEmpty then unsafeConsts else entries).map .unsafeCode
  unless faults.isEmpty do return faults
  let importedRef := recheckedImports.getState env
  let importedDone ← match importedRef with
    | some ref => pure (((← ref.get)[limits]?).getD {})
    | none => pure {}
  let hereDone := ((recheckedHere.getState env)[limits]?).getD {}
  let hashes := reachHashes env kenv reach.order taken
  let keyOf (c : Name) : Name × UInt64 := (c, hashes.getD c 0)
  let fresh := freshCheckName kenv
  let cancelTk? := (← read).cancelTk?
  let mut out := #[]
  for c in reach.order do
    if importedDone.contains (keyOf c) || hereDone.contains (keyOf c) then continue
    let some ci := kenv.find? c | continue
    let some decl := recheckDecl kenv fresh c ci | continue
    match kenv.addDeclCore limits.1.toUSize limits.2.1.toUSize decl cancelTk? with
    | .ok _ => pure ()
    | .error .interrupted => throw (.internal interruptExceptionId)
    | .error e@.deterministicTimeout => out := out.push (.unfinished c (kernelWhy e))
    | .error e@.excessiveMemory => out := out.push (.unfinished c (kernelWhy e))
    | .error e@.deepRecursion => out := out.push (.unfinished c (kernelWhy e))
    | .error e => out := out.push (.rejected c (kernelWhy e))
  unless out.isEmpty do return out
  -- the whole reach is accepted: keep it, the imported declarations for the import and those of
  -- this module in the environment
  let (imported, here) := reach.order.partition fun c => (moduleOf? env c).isSome
  if let some ref := importedRef then
    ref.modify fun m =>
      m.insert limits (imported.foldl (·.insert <| keyOf ·) ((m[limits]?).getD {}))
  modifyEnv fun env => recheckedHere.modifyState env fun m =>
    m.insert limits (here.foldl (·.insert <| keyOf ·) ((m[limits]?).getD {}))
  return #[]

/-- The roots of the reach that `#cad` has Lean's kernel check again for a term whose definition is
`decl` (`addSolidDecl`) and whose scan is `s`: `decl`, whose type and value hold the term with
its proofs; every constant that the scan met (`Scan.proofSites`: also those that compiled code runs
in the place of others, which the term's value does not name); and the lemma of every replacement
of the scan (`Scan.replaced`), on whose equation the compiler relies. -/
def recheckRoots (decl : Name) (s : Scan) : Array Name :=
  #[decl] ++ s.proofSites.map (·.1) ++ s.replaced.map (·.thm)

end CadView.Cad
