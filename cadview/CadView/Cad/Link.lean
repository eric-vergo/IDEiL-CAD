/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Lean
import LeanKernel

/-!
# Theorems linked to a solid

`@[cad_proves s]` on a theorem links it to the solid `s`, a term of type `LeanKernel.Solid` or
`LeanKernel.Res LeanKernel.Solid` (usually the name of a definition). The link check refuses the
attribute unless the declaration is a theorem whose statement mentions `s`: the elaborated term
`s` occurs outside equalities of the form `s = s`. A `#cad` command whose term is `s` shows the
statements of the theorems linked to it.

A link is not a verdict. Whether a linked theorem is proved is what IDEiL's re-check says about it,
and the mark beside the theorem shows that. `#cad` never calls a value proved.

## Main definitions

* `CadView.Cad.mentions`: the link check.
* `CadView.Cad.linksTo`: the theorems linked to a solid.
* `CadView.Cad.axiomNote?`: what the axioms of a theorem rule out.

## Tags

CAD, theorem, link
-/

namespace CadView.Cad

open Lean Meta Elab

/-- The links of the attribute `cad_proves`: each theorem with the solid it is linked to. -/
initialize linkExt : SimplePersistentEnvExtension (Name × Expr) (Array (Name × Expr)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl (· ++ ·) #[]
  }

/-- True if `statement` contains the term `solid` outside equalities of the form `solid = solid`.
This tests only the occurrence of the term. It does not test the meaning of the statement. -/
def mentions (statement solid : Expr) : Bool :=
  (statement.findExt? fun e =>
    if e == solid then .found
    else if let some (_, lhs, rhs) := e.eq? then
      if lhs.consumeMData == solid && rhs.consumeMData == solid then .done else .visit
    else .visit).isSome

/-- The theorems that `env` links to the solid `solid` (the same term), in the order of their
links. -/
def linksTo (env : Environment) (solid : Expr) : Array Name :=
  ((linkExt.getState env).filter (·.2 == solid)).map (·.1)

/-- The three axioms that a proved statement may rest on. -/
def standardAxioms : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

/-- True if the axiom `a` stands for compiled code: Lean adds an axiom under a name with the
component `_native` for each use of `native_decide` and its kin. -/
def isCompiledAxiom (a : Name) : Bool :=
  a.components.contains `_native

/-- What the axioms `axs` of a theorem rule out, in words: `sorry`, a proof that rests on compiled
code, or another axiom. The result is `none` when the theorem rests on the three standard axioms
at most; that rules nothing out and says nothing in favour of the theorem. -/
def axiomNote? (axs : Array Name) : Option String :=
  if axs.contains ``sorryAx then some "it uses sorry, so it is not proved"
  else if axs.any isCompiledAxiom then
    some "it rests on compiled code, so it is never shown as proved"
  else match axs.find? (!standardAxioms.contains ·) with
    | some a => some s!"it rests on the axiom {a}, so it is never shown as proved"
    | none => none

/-- Whether `ty` is a type of solids, up to reducible unfolding: `some false` for
`LeanKernel.Solid`, `some true` for `LeanKernel.Res LeanKernel.Solid` (a solid or the reason it was
refused), `none` for any other type. -/
def solidKind? (ty : Expr) : MetaM (Option Bool) := do
  let ty ← whnfR (← instantiateMVars ty)
  if ty.isConstOf ``LeanKernel.Solid then return some false
  if ty.isAppOfArity ``Except 2 && ty.appArg!.isConstOf ``LeanKernel.Solid &&
      ty.appFn!.appArg!.isConstOf ``LeanKernel.Refusal then
    return some true
  return none

/-- As `solidKind?`, for a part of several bodies: `some false` for `LeanKernel.Bodies`, `some true`
for `LeanKernel.Res LeanKernel.Bodies`. -/
def bodiesKind? (ty : Expr) : MetaM (Option Bool) := do
  let ty ← whnfR (← instantiateMVars ty)
  if ty.isConstOf ``LeanKernel.Bodies then return some false
  if ty.isAppOfArity ``Except 2 && ty.appArg!.isConstOf ``LeanKernel.Bodies &&
      ty.appFn!.appArg!.isConstOf ``LeanKernel.Refusal then
    return some true
  return none

/-- True if `ty` is a type of solids (`solidKind?`) or of parts of several bodies
(`bodiesKind?`). -/
def isSolidType (ty : Expr) : MetaM Bool :=
  return (← solidKind? ty).isSome || (← bodiesKind? ty).isSome

/-- `@[cad_proves s]` links a theorem to the solid `s` (see the module docstring). -/
syntax (name := cad_proves) "cad_proves " term : attr

/-- The attribute `cad_proves`: the link check, then the link. -/
initialize registerBuiltinAttribute {
  name := `cad_proves
  descr := "links a theorem to a solid that its statement mentions"
  add := fun decl stx kind => do
    unless kind == .global do throwError "cad_proves: a link is global"
    let some (.thmInfo info) := (← getEnv).find? decl
      | throwError "cad_proves: {decl} is not a theorem, so it cannot be linked to a solid"
    let solid ← MetaM.run' <| Term.TermElabM.run' do
      let e ← Term.elabTerm stx[1] none
      Term.synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars e
      unless ← isSolidType (← inferType e) do
        throwErrorAt stx[1] "cad_proves: {e} is not a solid"
      if e.hasMVar || e.hasFVar then
        throwErrorAt stx[1] "cad_proves: {e} is not a closed term"
      return e
    unless mentions info.type solid do
      if solid.occurs info.type then
        throwError "cad_proves: the statement of {decl} mentions {solid} only in an equality \
          of that solid with itself"
      throwError "cad_proves: the statement of {decl} does not mention {solid}, so it is not \
        about that solid"
    modifyEnv (linkExt.addEntry · (decl, solid))
}

end CadView.Cad
