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
* a `partial` definition: its opaque constant (whose value is an inhabitant of its type) and its
  body, the unsafe definition that compiled code runs, are each checked like any definition, the
  body with the rules of unsafe code; an `unsafe` definition the same;
* an inductive type, with its constructors and recursors: not added again. Lean's kernel checks
  every inductive type when it is added, also while `debug.skipKernelTC` is set and through
  `addDeclWithoutChecking`, and makes its constructors and recursors itself; the constants that
  their types name are in the reach and checked.

A declaration that the kernel does not accept, a cycle and a missing name are reasons
(`CadView.Cad.Unchecked`) why `#cad` does not evaluate the term. The check of one declaration
stops at the command's `maxHeartbeats` and `maxRecDepth`, and a reach of more declarations than
the budget (`cad.kernelBudget`, counted over the whole reach, checked before or not) is not
checked at all; either is a reason too, as a proof that was not checked can be false.

What the kernel accepted is kept, by the limits it was checked under: for a declaration of an
imported module, for that import (`CadView.Cad.recheckedImports`, `CadView.Cad.registerImportRef`),
as an imported declaration does not change while its import lasts; for a declaration of the module
being elaborated, in the environment itself (`CadView.Cad.recheckedHere`), so that it holds for
the environments that grow from that one and for no other, as a declaration of an environment does
not change in the environments that grow from it. A declaration is kept only with its whole reach,
when the kernel accepted all of it; what the reach holds, and so the budget, does not depend on what
is kept.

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
  deriving Inhabited, BEq

/-- The most declarations outside leancad and Lean's own library in the reach of a term that `#cad`
has Lean's kernel check again (`cad.kernelBudget`). -/
def kernelBudget : Nat := 5000

/-- What Lean's kernel accepted again with its whole reach, by the limits of the check
(`maxHeartbeats` in heartbeats and `maxRecDepth`): for each pair of limits, each declaration with
the hash of its reach (`reachHashes`), so that an entry holds only for the declaration as it was
checked, with everything below it as it was. -/
abbrev Rechecked := Std.HashMap (Nat × Nat) (Std.HashSet (Name × UInt64))

/-- The declarations of imported modules that Lean's kernel accepted again with their whole reach
(`Rechecked`), for one import (`registerImportRef`): an imported declaration does not change while
its import lasts, and another import starts with none. -/
initialize recheckedImports : EnvExtension (ImportRef Rechecked) ← registerImportRef {}

/-- The declarations of the module being elaborated that Lean's kernel accepted again with their
whole reach (`Rechecked`), kept in the environment: it holds for the environments that grow from
the one it was kept in, in which those declarations are the same, and an environment that does not
grow from it (an edit above, a command elaborated without keeping what it added) does not see it. -/
initialize recheckedHere : EnvExtension Rechecked ← registerEnvExtension (pure {})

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

/-- The walk of `reachOf` from the constant `c` of `kenv`, which `env` places in its module:
every constant that `c` names (`ConstantInfo.getUsedConstantsAsSet`) outside leancad and Lean's own
library (`trustedConst`), each once, recording the cycles among constants that are neither unsafe
nor partial (`safeConst`), except between members of one inductive block (`blockOf`), and the
names that `kenv` does not hold. It stops when it has met `cap` constants. -/
partial def walkReach (env : Environment) (kenv : Kernel.Environment) (cap : Nat) (c : Name) :
    StateM Reach Unit := do
  if (← get).state.contains c then return
  if (← get).state.size ≥ cap then
    modify fun r => { r with capped := true }
    return
  modify fun r => { r with state := r.state.insert c false }
  let some ci := kenv.find? c | return
  for d in ci.getUsedConstantsAsSet do
    if trustedConst env d then continue
    match (← get).state[d]? with
    | some true => pure ()
    | some false =>
      let other := kenv.find? d
      let inBlock := (blockOf kenv ci).isSome && (other.bind (blockOf kenv)) == blockOf kenv ci
      if safeConst ci && other.all safeConst && !inBlock then
        modify fun r => { r with faults := r.faults.push (.cycle c d) }
    | none =>
      if (kenv.find? d).isSome then walkReach env kenv cap d
      else modify fun r => { r with faults := r.faults.push (.missing c d) }
  modify fun r => { r with state := r.state.insert c true, order := r.order.push c }

/-- The reach of the constants `roots` in the environment `env`: the constants outside leancad and
Lean's own library that Lean's kernel reads when it checks them, and when it checks those, and so on
(`walkReach`), with the cycles and missing names found. The walk takes the roots in the order of
their names and stops when it has met `cap` constants. -/
def reachOf (env : Environment) (roots : Array Name) (cap : Nat) : Reach :=
  let kenv := (env.setExporting false).toKernelEnv
  let roots := sortedNames (roots.filter fun c => !trustedConst env c && (kenv.find? c).isSome)
  (roots.forM (walkReach env kenv cap)).run {} |>.2

/-- The hash of the declaration `ci` itself: its name, universe parameters, type, value (for a
definition, a theorem or an opaque constant) and whether it is unsafe. -/
def declHash (ci : ConstantInfo) : UInt64 :=
  mixHash (hash ci.name) <| mixHash (hash ci.levelParams) <| mixHash (hash ci.type) <|
    mixHash (hash (ci.value? (allowOpaque := true))) (hash ci.isUnsafe)

/-- For each constant of `order` (`Reach.order`, each after the constants of the reach that it
names), the hash of the constant with those of the constants of the reach that it names
(`declHash`): two hashes differ when the declaration or a declaration below it differs. -/
def reachHashes (env : Environment) (kenv : Kernel.Environment) (order : Array Name) :
    Std.HashMap Name UInt64 := Id.run do
  let mut out : Std.HashMap Name UInt64 := {}
  for c in order do
    let some ci := kenv.find? c | continue
    let mut h := declHash ci
    for d in ci.getUsedConstantsAsSet do
      unless trustedConst env d do h := mixHash h (out.getD d 0)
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

/-- The declaration that has Lean's kernel check the constant `ci` again under the name `fresh`:
the same universe parameters, type and value (and safety and hints for a definition), alone in its
block (for a `partial` or `unsafe` definition a block of its kind, as Lean adds them); `none`
for an inductive type, a constructor, a recursor or a quotient, which the kernel makes or checks
whenever they are added. -/
def recheckDecl (fresh : Name) : ConstantInfo → Option Declaration
  | .axiomInfo v => some (.axiomDecl { v with name := fresh })
  | .defnInfo v =>
    let v := { v with name := fresh, all := [fresh] }
    -- the kernel checks a `partial` or `unsafe` definition, which may name itself, as a block of
    -- its own kind
    if v.safety == .safe then some (.defnDecl v) else some (.mutualDefnDecl [v])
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
(`reachOf`): each one that is not kept as accepted by the limits of this command
(`recheckedImports`, `recheckedHere`) is checked in place (`recheckDecl`) with the command's
`maxHeartbeats` and `maxRecDepth` and its cancellation. The answer is empty when the kernel
accepts the whole reach, and then every declaration of the reach is kept as accepted; else it holds
why not (`Unchecked`): the cycles and missing names of the reach, each declaration that the kernel
does not accept or did not finish, or, for a reach of more than `budget` declarations, that alone,
with nothing checked. -/
def recheck (roots : Array Name) (budget : Nat) : CoreM (Array Unchecked) := do
  let env ← getEnv
  let opts ← getOptions
  let limits := (Core.getMaxHeartbeats opts, maxRecDepth.get opts)
  -- the walk goes on past the budget only so far, to say how many declarations were left
  let cap := max (budget + 1) (budget * 4)
  let reach := reachOf env roots cap
  if reach.capped || reach.order.size > budget then
    return #[.overBudget reach.state.size budget reach.capped]
  unless reach.faults.isEmpty do return reach.faults
  let kenv := (env.setExporting false).toKernelEnv
  let importedRef := recheckedImports.getState env
  let importedDone ← match importedRef with
    | some ref => pure (((← ref.get)[limits]?).getD {})
    | none => pure {}
  let hereDone := ((recheckedHere.getState env)[limits]?).getD {}
  let hashes := reachHashes env kenv reach.order
  let keyOf (c : Name) : Name × UInt64 := (c, hashes.getD c 0)
  let fresh := freshCheckName kenv
  let cancelTk? := (← read).cancelTk?
  let mut out := #[]
  for c in reach.order do
    if importedDone.contains (keyOf c) || hereDone.contains (keyOf c) then continue
    let some ci := kenv.find? c | continue
    let some decl := recheckDecl fresh ci | continue
    match kenv.addDeclCore limits.1.toUSize limits.2.toUSize decl cancelTk? with
    | .ok _ => pure ()
    | .error .interrupted => throw (.internal interruptExceptionId)
    | .error e@.deterministicTimeout => out := out.push (.unfinished c (kernelWhy e))
    | .error e@.excessiveMemory => out := out.push (.unfinished c (kernelWhy e))
    | .error e@.deepRecursion => out := out.push (.unfinished c (kernelWhy e))
    | .error e => out := out.push (.rejected c (kernelWhy e))
  unless out.isEmpty do return out
  -- the whole reach is accepted: keep it, the imported declarations for the import and those of
  -- this module in the environment
  let (imported, here) := reach.order.partition fun c => (env.getModuleIdxFor? c).isSome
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
