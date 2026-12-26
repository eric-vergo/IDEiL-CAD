/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean.Meta
import LeanKernel

/-!
# What a term may use beside a split or a copy that is exact

leancad marks a recipe that a split or a pattern of copies made no more exact than what decided it:
the boundary that told on which side of a tool a body lies, the angle by which a copy is turned.
That mark is a note in the recipe. A term can lose it: it can take the notes off, build a new solid
from the numbers of the marked one, or choose between two solids by it. Then the recipe says that it
is exact, and Lean's kernel confirms that it is the value of the term, though an approximate
decision or a rounded number stands behind it.

So the scan of `#cad` trusts these marks (`CadView.Cad.ownMark`) only in a term whose own code names
nothing but the functions of `allowed`. The own code is the term itself and every definition outside
leancad and Lean's own library that it reaches. The list says what is allowed and not what is
forbidden: a function that nobody has judged makes the label weaker.

## Main definitions

* `CadView.Cad.allowed`: the functions.
* `CadView.Cad.turnsExact`: whether every pattern round an axis in a term turns by exact angles
  only.

## Implementation notes

A function may stand on the list in three cases.

* It makes numbers, places, names or solids from numbers, and takes no solid and no body.
* It takes solids or bodies and gives solids or bodies, in which every note with a mark of what it
  was given stays: it puts parts together, moves them, adds notes, or leaves whole bodies out by
  their names.
* It hands a result on without looking at it (`Bind.bind` of `Except`, a coercion).

A function that gives a number, a truth value, a text, a surface or a list of bodies from a solid or
a body has no place here, nor has one that takes a value of these types apart: a `match` names the
`casesOn` of the type, and that is not on the list.

`Bodies.body`, which gives one body as a solid, keeps every note and is left out all the same. By it
a body that was decided approximately could be the tool of another split. That tool can miss an
exact body, which then stays whole and exact, though the tool may have a wrong shape. Without it no
solid with a mark comes from allowed functions.

The angles of copies round an axis are judged from the call. The number of copies has to be written
as a numeral and the angle left out, so that the copies share a whole turn, and leancad itself has
to say that each of these turns is exact. Such calls are the only place where `Pattern.around` is
trusted.

## Tags

CAD, exact arithmetic, label
-/

open Lean

namespace CadView.Cad

/-- What hands values on, makes numerals, texts and lists, and computes with numbers, in Lean's own
library. -/
def allowedInLean : List Name := [
  ``Bind.bind, ``Pure.pure, ``Monad.toBind, ``Monad.toApplicative, ``Applicative.toPure,
  ``Except.instMonad, ``Except.ok, ``Except.bind, ``Except.pure,
  ``OfNat.ofNat, ``instOfNatNat, ``instOfNat, ``Rat.instOfNat, ``Rat.instNatCast, ``Rat.instIntCast,
  ``OfScientific.ofScientific, ``Rat.instOfScientific, ``Nat.cast,
  ``NatCast.natCast, ``Int.cast, ``IntCast.intCast, ``Nat, ``Int, ``Rat, ``String,
  ``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``Neg.neg, ``instHAdd, ``instHSub, ``instHMul,
  ``instHDiv, ``Rat.instAdd, ``Rat.instSub, ``Rat.instMul, ``Rat.instDiv, ``Rat.instNeg,
  ``instAddNat, ``instSubNat, ``instMulNat, ``Int.instNegInt, ``Int.instAdd, ``Int.instSub,
  ``Int.instMul,
  ``List.nil, ``List.cons, ``Prod.mk, ``Option.none, ``Option.some, ``Bool.true, ``Bool.false,
  ``Name.anonymous, ``Name.str, ``Name.num, ``Name.mkSimple, ``Name.mkStr, ``Name.mkStr1,
  ``Name.mkStr2, ``Name.mkStr3, ``Name.mkStr4,
  ``Union.union, ``Inter.inter, ``SDiff.sdiff]

open LeanKernel in
/-- leancad's functions that make numbers, places, frames, axes and names from numbers and names. -/
def allowedNumbers : List Name := [
  ``Surd.ofRat, ``Surd.instOfNat, ``Surd.instCoeRat, ``Surd.instAdd, ``Surd.instSub, ``Surd.instMul,
  ``Surd.instDiv, ``Surd.instNeg, ``instOfScientificSurd, ``vec, ``V3.mk,
  ``FaceFrame.mk, ``Axis.mk, ``Axis.x, ``Axis.y, ``Axis.z, ``featureName]

open LeanKernel in
/-- leancad's functions that make a solid from numbers. -/
def allowedShapes : List Name := [
  ``Solid.block, ``Solid.ball, ``Solid.cylinder, ``Solid.frustum, ``Solid.ring,
  ``Solid.halfSpace]

open LeanKernel in
/-- leancad's functions that make solids or bodies from solids or bodies and keep their notes. -/
def allowedOperations : List Name := [
  ``Solid.union, ``Solid.inter, ``Solid.diff, ``Solid.instUnion, ``Solid.instInter,
  ``Solid.instSDiff, ``Solid.moved, ``Solid.tagged,
  ``feature, ``suppressed, ``instNamedSolid, ``instNamedBodies,
  ``Body.of, ``Bodies.mk, ``Solid.bodies, ``Res.whole, ``instCoeResSolidBodies,
  ``Bodies.splitAs, ``Bodies.split, ``Solid.split, ``Bodies.splitEach, ``Solid.splitEach,
  ``Bodies.keep, ``Bodies.without, ``Bodies.withBody, ``Solid.withBody,
  ``instCoeSolidCutter, ``Cutter.mk, ``Cutter.plane, ``Cutter.revolved, ``Cutter.extruded,
  ``Solid.Leg.to, ``Solid.Leg.arc,
  ``Pattern.along, ``Pattern.mirror, ``Pattern.sixWays,
  ``Solid.cutCopies, ``Solid.joinCopies, ``Solid.copied, ``Solid.mirrored, ``Solid.copiedApart,
  ``Solid.mirroredApart, ``Bodies.copied, ``Bodies.mirrored,
  ``Solid.cutAlong, ``Solid.joinAlong, ``Solid.copiedAlong, ``Solid.apartAlong,
  ``Bodies.copiedAlong,
  ``Solid.cutSixWays, ``Solid.repeated, ``Solid.repeatedAlong, ``Solid.repeatedSixWays]

open LeanKernel in
/-- leancad's functions with copies round an axis, allowed where `turnsExact` holds. -/
def allowedTurns : List Name := [
  ``Solid.cutAround, ``Solid.joinAround, ``Solid.copiedAround, ``Solid.apartAround,
  ``Bodies.copiedAround, ``Solid.repeatedAround]

/-- The functions of leancad and of Lean's own library that a term may name beside a split or a
copy without losing the trust in their marks (see the module docstring). -/
def allowed : Std.HashSet Name :=
  .ofList (allowedInLean ++ allowedNumbers ++ allowedShapes ++ allowedOperations ++ allowedTurns)

/-- True if `n` copies that share a whole turn are all turned by angles that leancad marks exact. -/
def turnExact (n : Nat) : Bool :=
  n ≤ 360 && match (LeanKernel.Pattern.around .z n).copies with
    | .ok l => l.all (·.mark == .exact)
    | .error _ => false

/-- True if `e` is a whole call of a function of `allowedTurns`, of the type `type`, with a numeral
for the number of copies, for which `turnExact` holds, and without an angle of its own. -/
def turnCall (type : Expr) (args : Array Expr) : Bool := Id.run do
  let mut t := type
  let mut exact := false
  for a in args do
    let .forallE n d b _ := t | return false
    if n == `count then
      exact := a.nat?.any turnExact
    if n == `angle then
      let some given := d.getOptParamDefault? | return false
      return exact && given == a
    t := b.instantiate1 a
  return false

/-- True if each use of a function of `allowedTurns` in `e` is a call as `turnCall` wants it, and
`e` takes no field out of a structure by its place, which would name no function. -/
partial def turnsExact (env : Environment) (e : Expr) : Bool :=
  (go e).run' {}
where
  /-- The search, which looks at each part once. -/
  go (e : Expr) : StateM (Std.HashSet Expr) Bool := do
    if (← get).contains e then return true
    modify (·.insert e)
    match e with
    | .const c _ => return !allowedTurns.contains c
    | .app .. =>
      let f := e.getAppFn
      let args := e.getAppArgs
      let own ← match f with
        | .const c _ =>
          if allowedTurns.contains c then
            pure ((env.find? c).any fun ci => turnCall ci.type args)
          else pure true
        | _ => go f
      if !own then return false
      args.allM go
    | .lam _ t b _ | .forallE _ t b _ => return (← go t) && (← go b)
    | .letE _ t v b _ => return (← go t) && (← go v) && (← go b)
    | .mdata _ b => go b
    | .proj .. => return false
    | _ => return true

/-- True if a term may be trusted with the marks of its recipe: its own code `code` names `own` of
the constants of leancad and of Lean's own library, all of them `allowed`, and turns copies by exact
angles only (`turnsExact`). -/
def allowedOnly (env : Environment) (own : Array Name) (code : Array Expr) : Bool :=
  own.all allowed.contains && code.all (turnsExact env)

end CadView.Cad
