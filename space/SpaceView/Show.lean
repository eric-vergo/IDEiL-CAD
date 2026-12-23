/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView
import Proofs.Representable
import SpaceView.Between

/-!
# How `#cad` shows a set

`#cad` asks `SpaceView.showSet` about a term that is no solid. For a set of Euclidean space it looks
for a recipe with the tactic `represent` of leancad's proofs, which takes an instance of
`LeanKernel.Representable` and else goes by the form of the set, and then for an instance of
`SpaceView.Between`. For a set with neither it says what is missing.

What is found is a recipe and a proof. `#cad` states the theorem itself, checks it, and says whether
it is proved (`CadView.Cad.Shown`).

## Main definitions

* `SpaceView.showSet`: what `#cad` shows for a set.
* `SpaceView.missing`: why a set has no recipe, in words.

## Tags

CAD, set, recipe, instance search
-/

namespace SpaceView

open Lean Meta Elab Term LeanKernel

/-- The classes by which a recipe is read off an expression. -/
def readers : Array Name :=
  #[``Representable, ``Between, ``ToSurd, ``ToCoords, ``ToPoint, ``ToPoints]

/-- The term `e` with each field of an instance of `readers` replaced by what the instance holds:
`LeanKernel.ToSurd.surd (2 : ℝ)` becomes the number of the kernel. The rest stays as it is
written. -/
def readOff (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun e => do
    let some field := e.getAppFn.constName? | return .continue
    unless readers.contains field.getPrefix do return .continue
    let some info ← getProjectionFnInfo? field | return .continue
    let args := e.getAppArgs
    let some inst := args[info.numParams]? | return .continue
    let inst ← withTransparency .instances (whnf inst)
    unless inst.isAppOf info.ctorName do return .continue
    let some value := inst.getAppArgs[info.numParams + info.i]? | return .continue
    return .visit (mkAppN value args[info.numParams + 1:]).headBeta)

/-- The recipe `e`, a field of an instance, written out: no instance of `readers` is left in it. An
error when an instance does not unfold. -/
def written (e : Expr) : TermElabM Expr := do
  let left (e : Expr) := e.getUsedConstants.any fun n => readers.contains n.getPrefix
  let e ← readOff (← instantiateMVars e)
  let e ← if left e then withTransparency .instances (reduce e) else pure e
  if left e then
    throwError "#cad: the recipe of this set does not unfold{indentExpr e}\nAn instance that is a \
      definition needs the attribute instance_reducible."
  return e

/-- The instance of `LeanKernel.Representable` for the set `A` that the tactic `represent` finds, if
it does. -/
def represented? (A : Expr) : TermElabM (Option Expr) := do
  let saved ← saveState
  try
    let goal ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``Representable #[A])
    let rest ← Term.withoutErrToSorry <| Tactic.run goal.mvarId! <| Tactic.withoutRecover do
      Tactic.evalTactic (← `(tactic| represent))
    let found ← instantiateMVars goal
    unless rest.isEmpty && !found.hasExprMVar && !found.hasSyntheticSorry do
      throwError "goals are left"
    return some found
  catch ex =>
    if ex.isInterrupt then throw ex
    saved.restore
    return none

/-- True if instance search finds a member of the class `cls` for `e`. -/
def has (cls : Name) (e : Expr) : MetaM Bool := do
  return (← synthInstance? (← mkAppM cls #[e])).isSome

/-- Why the set `A` has no recipe: the smallest part of it that has none, and what is missing there,
in words. -/
partial def missing (A : Expr) : TermElabM MessageData := do
  let A := A.consumeMData
  let number (what : String) (x : Expr) : MetaM (Option MessageData) := do
    if ← has ``ToSurd x then return none
    return some m!"the kernel has no number for its {what}, {x} (its numbers are made of rational \
      numbers by +, -, ·, / and square roots)"
  let point (what : String) (p : Expr) : MetaM (Option MessageData) := do
    if ← has ``ToPoint p then return none
    return some m!"the kernel has no point for its {what}, {p}"
  let args := A.getAppArgs
  let first (l : List (MetaM (Option MessageData))) (otherwise : MessageData) :
      MetaM MessageData := do
    for x in l do if let some m ← x then return m!"{A}: {m}"
    return m!"{A}: {otherwise}"
  match A.getAppFn.constName?, args.size with
  | some ``Metric.closedBall, 4 =>
    first [point "centre" args[2]!, number "radius" args[3]!]
      m!"its radius is not above zero, so it is a point or empty"
  | some ``solidCylinder, 6 =>
    first [point "first end" args[3]!, point "second end" args[4]!, number "radius" args[5]!]
      m!"its two ends are one point, or its radius is not above zero"
  | some ``solidTorus, 7 =>
    first [point "centre" args[3]!, point "axis" args[4]!, number "radius" args[5]!,
        number "tube radius" args[6]!]
      m!"its axis is zero, or one of its two radii is not above zero"
  | some ``Max.max, 4 | some ``Union.union, 4 =>
    for part in [args[2]!, args[3]!] do
      if (← represented? part).isNone then return ← missing part
    return m!"{A}: no recipe is found for the union, though each part has one"
  | some ``Min.min, 4 | some ``Inter.inter, 4 =>
    return m!"{A}: an intersection as it stands can have a part with no volume, such as the face \
      that two boxes share, which no recipe has. Its regularized form can be shown: \
      closure (interior (A ∩ B))"
  | some ``SDiff.sdiff, 4 =>
    return m!"{A}: a difference as it stands is not closed where the second set cuts into the \
      first, and the solid of a recipe is closed. Its regularized form can be shown: closure \
      (interior (A \\ B))"
  | some ``Metric.ball, _ => return m!"{A}: it is open, and the solid of a recipe is closed"
  | some ``Metric.sphere, _ => return m!"{A}: it has no volume, and the solid of a recipe has"
  | some ``closure, 3 =>
    let inner := args[2]!.consumeMData
    if inner.isAppOfArity ``interior 3 then
      let two := inner.appArg!.consumeMData
      if two.getAppNumArgs == 4 then
        for part in [two.getAppArgs[2]!, two.getAppArgs[3]!] do
          if (← represented? part).isNone then return ← missing part
    return m!"{A}: no recipe is known for a set of this form"
  | _, _ =>
    if A.getAppFn.isConstOf ``DFunLike.coe then
      return m!"{A}: a hull is shown when it is the convex hull of finitely many points of the \
        kernel, written {"{p, q, …}"}, that do not lie in one plane"
    return m!"{A}: no recipe is known for a set of this form"

/-- What `#cad` shows for a set of Euclidean space (`LeanKernel.Space`): the solid of a recipe
that is the set, else the two solids that it lies between. -/
@[cad_shows]
def showSet : CadView.Cad.Shower := fun A => do
  let ty ← whnfR (← inferType A)
  unless ty.isAppOfArity ``Set 1 do return none
  unless ← isDefEq ty.appArg! (mkConst ``LeanKernel.Space) do return none
  if let some inst ← represented? A then
    let recipe ← written (← mkAppOptM ``Representable.recipe #[A, inst])
    return some (.is recipe (← mkAppOptM ``Representable.represents #[A, inst]))
  if let some inst ← synthInstance? (← mkAppM ``Between #[A]) then
    let lo ← written (← mkAppOptM ``Between.lower #[A, inst])
    let hi ← written (← mkAppOptM ``Between.upper #[A, inst])
    return some (.between lo hi (← mkAppOptM ``Between.sandwiches #[A, inst]))
  throwError "#cad: this set is not shown. {← missing A}.\nWhat is missing is an instance of \
    LeanKernel.Representable (a recipe whose solid is the set, with the proof) or of \
    SpaceView.Between (two recipes with the set between their solids, with the proof)."

end SpaceView
