/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean
import CadView.Cad.Link
import CadView.Cad.Recheck

/-!
# A term of another type that `#cad` can show

`#cad` takes solids. A library can tell it how a term of another type is shown: by a solid, with a
proof that the term is this solid, or by two solids, with a proof that the term lies between them.
The package `space/` does so for a set of Mathlib (`SpaceView`). This package imports nothing of
Mathlib and knows the two statements by their names alone.

A library registers a function with the attribute `cad_shows`. What the function gives is a claim of
that library. `#cad` states the claim itself, for the very solid that it evaluates and the very
term that the user wrote (`CadView.Cad.Claim.statement`), has Lean check the proof against it, and
keeps it as a theorem of the file. The word "proved" stands before it only when all of these hold
(`CadView.Cad.judge`):

* the definitions behind the statement are the ones that this package was built for
  (`CadView.Cad.meaningDigest`, `CadView.Cad.knownMeanings`), so that another definition under
  the same name does not pass;
* the theorem rests on Lean's three standard axioms and no other, so not on `sorry`;
* Lean's kernel accepts it again, with everything that it uses outside Lean's own library, leancad
  and Mathlib (`CadView.Cad.recheck`). Mathlib is taken as it was built, and the message says so;
* no scan of a solid of the claim finds code that need not compute the value of a constant in Lean's
  logic (`CadView.Cad.otherSolid?`). The theorem is about the recipe in Lean's logic, and the solid
  that is shown comes from compiled code: with an `implemented_by` in the recipe, for example, the
  two can be different solids.

Else the claim is shown as a claim, with the reason. The claim is a message of its own. The values
of the solid and their labels are those that the same solid gets by itself, and nothing here
changes them: that a set is the solid of a recipe says nothing about the numbers that leancad
computes for the recipe.

## Main definitions

* `CadView.Cad.Claim`: what a library gives.
* `CadView.Cad.Shower`, the attribute `cad_shows`: how it gives it.
* `CadView.Cad.otherSolid?`: whether compiled code can show another solid than that of the theorem.
* `CadView.Cad.Standing`, `CadView.Cad.judge`: whether the claim is proved.
* `CadView.Cad.shownBy?`: the solids of a term, with the claim reported.

## Tags

CAD, set, theorem, claim, recipe
-/

/-- How many declarations outside Lean's own library, leancad and Mathlib `#cad` has Lean's kernel
check again for a claim about a set. -/
register_option cad.claimBudget : Nat := {
  defValue := 20000
  descr := "how many declarations outside Lean's library, leancad and Mathlib #cad has Lean's \
    kernel check again before it calls a theorem about a set proved"
}

namespace CadView.Cad

open Lean Meta Elab Term

/-- What a library gives for a term `A` that is no solid. Every solid is a closed term of type
`LeanKernel.Solid`. -/
inductive Claim where
  /-- The term is the solid `solid`: `proof` proves `LeanKernel.Solid.Represents solid A`. -/
  | is (solid proof : Expr)
  /-- The term lies between two solids: `proof` proves `LeanKernel.Solid.Sandwiches lo hi A`. -/
  | between (lo hi proof : Expr)
  deriving Inhabited

/-- How a library shows the terms of a type: `none` for a term of another type, and an error that
names what is missing for a term that it cannot show. -/
abbrev Shower := Expr → TermElabM (Option Claim)

/-- The functions registered with `cad_shows`. -/
initialize showers : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl (· ++ ·) #[]
  }

/-- `@[cad_shows]` on a function of type `CadView.Cad.Shower` has `#cad` ask it about each term that
is no solid (see the module docstring). -/
syntax (name := cad_shows) "cad_shows" : attr

initialize registerBuiltinAttribute {
  name := `cad_shows
  descr := "tells #cad how to show the terms of a type that is no type of solids"
  applicationTime := .afterCompilation
  add := fun decl _ kind => do
    unless kind == .global do throwError "cad_shows: the attribute is global"
    unless (← getConstInfo decl).type.isConstOf ``Shower do
      throwError "cad_shows: {decl} is not of type {.ofConstName ``Shower}"
    modifyEnv (showers.addEntry · decl)
}

private unsafe def showerUnsafe (n : Name) : CoreM Shower := evalConstCheck Shower ``Shower n

-- The function of the name `n`, evaluated.
@[implemented_by showerUnsafe]
private opaque shower (n : Name) : CoreM Shower

/-! ### The statement -/

/-- The name of the relation of a claim. -/
def Claim.relation : Claim → Name
  | .is .. => `LeanKernel.Solid.Represents
  | .between .. => `LeanKernel.Solid.Sandwiches

/-- The statement of a claim about the term `A`. -/
def Claim.statement (A : Expr) : Claim → Expr
  | c@(.is s _) => mkApp2 (.const c.relation []) s A
  | c@(.between lo hi _) => mkApp3 (.const c.relation []) lo hi A

/-- The proof of a claim. -/
def Claim.proof : Claim → Expr
  | .is _ p | .between _ _ p => p

/-- The solids of a claim. -/
def Claim.solids : Claim → Array Expr
  | .is s _ => #[s]
  | .between lo hi _ => #[lo, hi]

/-- A digest of what the constant `c` means in `env`: its type and value, and those of every
constant that these use, as far as leancad's kernel, Lean's own library and Mathlib. A proof has no
meaning of its own, so of a theorem the digest holds the statement. leancad's kernel is compared by
itself (`CadView.Cad.kernelDiffers?`). `none` when `env` does not hold `c`. -/
def meaningDigest (env : Environment) (c : Name) : Option UInt64 := Id.run do
  let env := env.setExporting false
  unless env.contains c do return none
  let mut seen : NameSet := {}
  let mut todo := #[c]
  let mut found := #[]
  while h : todo.size > 0 do
    let c := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains c || trustedConst env c || mathlibConst env c then continue
    seen := seen.insert c
    let some ci := env.find? c | continue
    let value? := if ci matches .thmInfo _ then none else ci.value? (allowOpaque := true)
    let mut used := ci.type.getUsedConstants ++ (value?.map (·.getUsedConstants)).getD #[]
    if let .inductInfo i := ci then used := used ++ i.ctors.toArray
    todo := todo ++ used
    found := found.push (c, mixHash (hash ci.levelParams) (mixHash (hash ci.type) (hash value?)))
  return some <| (found.qsort fun a b => a.1.lt b.1).foldl (init := 7) fun h (n, d) =>
    mixHash h (mixHash (hash n) d)

/-- The digest (`meaningDigest`) of each relation that the words of `#cad` are about, as in the
leancad that this package goes with. `scripts/space.sh gate` compares them with leancad's proofs. -/
def knownMeanings : Array (Name × UInt64) := #[
  (`LeanKernel.Solid.Represents, 15043801099594074455),
  (`LeanKernel.Solid.Sandwiches, 10018989477544204826)]

/-! ### Whether it is proved -/

/-- The modules of Mathlib, and of the packages that it needs (`mathlibRoots`), that the module
`SpaceView` of `env` imports, itself or through others. -/
def mathlibOf (env : Environment) : Std.HashSet Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut todo := #[`SpaceView]
  while h : todo.size > 0 do
    let m := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains m then continue
    let some i := env.getModuleIdx? m | continue
    seen := seen.insert m
    todo := todo ++ ((env.header.moduleData[i.toNat]?).map (·.imports.map (·.module))).getD #[]
  return seen.filter (mathlibRoots.contains ·.getRoot)

/-- A digest of the names of some modules. -/
def modulesDigest (ms : Std.HashSet Name) : UInt64 :=
  (ms.toArray.qsort Name.lt).foldl (init := 7) fun h m => mixHash h (hash m)

/-- The digest (`modulesDigest`) of the modules of Mathlib that `SpaceView` is built with.
`scripts/space.sh gate` compares it. -/
def knownMathlib : UInt64 := 15320289278978387605

/-- The modules of Mathlib that a check of a claim takes as they were built: those that
`SpaceView` is built with (`knownMathlib`), else none. A module of a project that is named like one
of Mathlib is not among them. -/
def builtMathlib (env : Environment) : Std.HashSet Name :=
  let ms := mathlibOf env
  if modulesDigest ms == knownMathlib then ms else {}

/-- Why the solid that compiled code computes for the closed recipe `e` need not be the value of `e`
in Lean's logic, or `none`: the scan of `e` (`CadView.Cad.scan`) stops at `budget`, finds a constant
that is run as other code (`CadView.Cad.Scan.otherCode`), or meets a proof on which the code relies
and which rests on `sorry` or on an axiom that is not one of Lean's three (`unprovedProofs`; the
lemma of a replacement by `@[csimp]` is one). A box or a surface given by hand is no such reason:
it is a part of the recipe. -/
def otherSolid? (e : Expr) (budget : Nat) : MetaM (Option String) := do
  let s ← scan (← getEnv) e budget (forms := ← csimpForms)
  let tail := "so the solid shown need not be the solid of the theorem"
  unless s.complete do
    return some s!"the scan of the code of a solid stopped at its budget of {budget} constants \
      (cad.scanBudget), {tail}"
  if let some w := s.otherCode[0]? then return some s!"{userName w.name} {w.why}, {tail}"
  if let some (c, _) := (← unprovedProofs s)[0]? then
    return some s!"the code of a solid relies on {userName c}, which is not proved from Lean's \
      three standard axioms, {tail}"
  return none

/-- What can be said of a claim. -/
inductive Standing where
  /-- The theorem is proved, as the module docstring says. -/
  | proved
  /-- It is a claim, for the reason `why`. -/
  | claimed (why : String)
  deriving Inhabited, BEq

/-- Whether the theorem `thm` of the claim `c` is proved, of the solids that are shown. The scan of
each solid looks at no more than `scanBudget` constants. -/
def judge (c : Claim) (thm : Name) (budget scanBudget : Nat) : MetaM Standing := do
  let env ← getEnv
  let known := knownMeanings.find? (·.1 == c.relation)
  unless known.isSome && meaningDigest env c.relation == known.map (·.2) do
    return .claimed s!"{c.relation} is not the definition of leancad's proofs that this version of \
      the CAD view goes with"
  if let some m := kernelDiffers? env then
    return .claimed s!"{m} is not the module of leancad that this version of the CAD view was \
      built with"
  let axs := (← collectAxioms thm).filter (!standardAxioms.contains ·)
  if axs.contains ``sorryAx then return .claimed "its proof uses sorry"
  if axs.any isCompiledAxiom then return .claimed "its proof rests on compiled code"
  if let some a := axs[0]? then return .claimed s!"its proof rests on the axiom {a}"
  let faults ← recheck #[thm] budget (builtMathlib env)
  if let some f := faults[0]? then
    let more := if faults.size > 1 then s!" (and {faults.size - 1} more)" else ""
    return .claimed s!"{faultText f}{more}"
  for s in c.solids do
    if let some why ← otherSolid? s scanBudget then return .claimed why
  return .proved
where
  /-- Why Lean's kernel did not accept the theorem again. -/
  faultText : Unchecked → String
    | .rejected c why => s!"Lean's kernel does not accept {c}: {why}"
    | .unfinished c why => s!"Lean's kernel did not finish its check of {c}: {why}"
    | .cycle c d => s!"{c} and {d} are defined through each other"
    | .missing c d => s!"{c} uses {d}, which the environment does not hold"
    | .overBudget size budget _ => s!"it uses at least {size} declarations outside Lean's library, \
        leancad and Mathlib, and #cad has Lean's kernel check at most {budget} again (to check \
        more: set_option cad.claimBudget <declarations> in #cad …)"
    | .twoDeclarations c => s!"the environment holds two declarations of {c}"
    | .unsafeCode c => s!"{c} is unsafe code"

/-- The words of `#cad` for the claim `c` with the theorem `thm : statement`. -/
def Claim.words (c : Claim) (standing : Standing) (thm : Name) (statement : String) : String :=
  let what := match c with
    | .is .. => "this set is the solid shown"
    | .between .. => "this set lies between the two solids shown"
  let head := match standing with
    | .proved => s!"Proved: {what}."
    | .claimed why => s!"Claimed, not proved: {what}. Why it is not called proved: {why}."
  let foot := match standing with
    | .proved => "Lean's kernel has checked this theorem again with all that it uses, except \
        Lean's own library, leancad's kernel and Mathlib, which are taken as they were built. It \
        uses no axiom but propext, Classical.choice and Quot.sound.\n"
    | .claimed _ => ""
  let numbers := match c with
    | .is .. => "It says nothing about the volume and the area that leancad computes for the \
        solid: they have their own labels."
    | .between .. => "It says nothing about the volumes and the areas that leancad computes for \
        the two solids: they have their own labels."
  s!"{head}\ntheorem {thm} : {statement}\n{foot}{numbers}"

/-- The solids by which a library shows the closed term `A`, which has no type of solids, each
with the words that stand before its values; `none` when no library shows terms of its type. With
`say` the claim is judged and reported at `t`, under the name `thm` for its theorem, with
`scanBudget` for the scan of each solid. A library that gives what is no solid or no proof is an
error. -/
def shownBy? (t : Syntax) (A : Expr) (thm : Name) (say : Bool) (scanBudget : Nat) :
    TermElabM (Option (Array (Expr × Option String))) := do
  for n in showers.getState (← getEnv) do
    let some c ← withRef t ((← shower n) A) | continue
    let solid := Lean.mkConst ``LeanKernel.Solid
    for s in c.solids do
      unless !s.hasFVar && !s.hasMVar && (← isDefEq (← inferType s) solid) do
        throwErrorAt t "#cad: {n} gave a term that is no solid{indentExpr s}"
    unless (← getEnv).contains c.relation do
      throwErrorAt t "#cad: {n} gave a claim, and the file imports no {c.relation}"
    let statement := c.statement A
    let proof ← instantiateMVars c.proof
    if proof.hasFVar || proof.hasMVar then
      throwErrorAt t "#cad: the proof that {n} gave has holes"
    unless ← withNewMCtxDepth <| isDefEq (← inferType proof) statement do
      throwErrorAt t "#cad: what {n} gave is a proof of{indentExpr (← inferType proof)}\nand not \
        of{indentExpr statement}"
    addDecl (.thmDecl { name := thm, levelParams := [], type := statement, value := proof })
    if say then
      let standing ← judge c thm (cad.claimBudget.get (← getOptions)) scanBudget
      logInfoAt t (c.words standing thm (← ppExpr statement).pretty)
    return some <| match c with
      | .is s _ => #[(s, none)]
      | .between lo hi _ => #[(lo, some "The inner solid:"), (hi, some "The outer solid:")]
  return none

end CadView.Cad
