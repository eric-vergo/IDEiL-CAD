/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView.Cad.Weaker

/-!
# Controls for the list of functions that need a weaker label

The scan of `#cad` follows a term into leancad's definitions. It sees floating point there by
itself, and the functions of `CadView.Cad.weakerList`. This file looks for the functions of leancad
that a list would have to name and does not: it walks everything that leancad's public functions
with a solid, an angle or a number as result can run, where the scan finds nothing, and reports each
function there that gives numbers and

* takes an end or the middle of an enclosure, or rounds a number (`KernelFunctions.signs`), or
* is given a boundary or a part of one (`KernelFunctions.boundaries`).

Such a function needs an entry in `CadView/Cad/Weaker.lean`, or a reason in
`KernelFunctions.reasons` why the label "exact" stays true. A reason whose function the walk does
not report has to go. No `#cad` command runs, and no recipe is evaluated.

The walk leaves out what the scan leaves out: the constants that `CadView.Cad.ownMark` names below a
function, each with its reason there. So a wrapper such as `Body.of`, which puts a boundary beside a
solid that does not depend on it, does not lead to all that makes a boundary. For that each of these
constants has to be on the list itself, so that a file that names it gets the weaker label
(`KernelFunctions.unlisted`).

The walk goes by names and types. It does not show that a reason is true, and it does not see a
function that approximates by rational arithmetic without one of the signs.

## Tags

CAD, exact arithmetic, label, test
-/

open Lean Meta LeanKernel CadView.Cad

namespace KernelFunctions

/-- The types that hold an enclosure: a function that gives one says itself that it is no exact
number. -/
def enclosures : List Name := [``Iv, ``Fix, ``Short, ``Linear, ``Box]

/-- A boundary and its parts. -/
def boundaries : List Name := [``Brep, ``Face, ``Edge, ``Coedge]

/-- The functions that take one number out of an enclosure or round a number, by their contract, and
the marks of a result that is not exact. A function that uses one is reported. -/
def signs : List Name := [``Iv.lo, ``Iv.hi, ``Iv.mid, ``Iv.size, ``Iv.down, ``Iv.up, ``Iv.sqrtLo,
  ``Iv.sqrtHi, ``Fix.lo, ``Fix.hi, ``V3.mid, ``LeanKernel.up, ``simplest, ``amid,
  ``LeanKernel.between, ``Alg.rat, ``Rat.floor, ``Rat.ceil, ``Nat.sqrt, ``Flat.isqrt,
  ``Exactness.rounded, ``Exactness.approximate]

/-- The results that the walk starts from. -/
def results : List Name := [``Solid, ``Loft, ``Loft.Built, ``Angle, ``Surd, ``Flat, ``Rat, ``P3,
  ``Solid.P2, ``Surf]

/-- The functions that stay off the list, by the reason why. -/
def reasons : List (String × List Name) := [
  ("The numbers bound the solid from outside, for its box. The surfaces come from the exact ones.",
    [``Solid.ball, ``Solid.cornered, ``Solid.placed, ``Solid.quadric, ``Solid.ring,
      ``Solid.slidEgg, ``Solid.spinSides, ``Solid.swung]),
  ("The lower bound on a sine gives only into how many parts a wedge is cut.", [``Solid.turn]),
  ("The simplest fraction is taken only where the polynomial is zero at it.",
    [``Solid.Leg.exactly]),
  ("The whole number is an index, a count of steps, or a root that is checked by its square.",
    [``Alg.narrow, ``Arc.wayAt, ``Flat.ratio?, ``Loft.Outline.byHand, ``Loft.onFrom, ``Loft.turnsIn,
      ``Loft.within?]),
  ("By its contract the number is a bound, or one direction or place among those that serve.",
    [``Brep.between', ``Extent.Sweep.aside, ``Extent.Sweep.exact, ``Loft.Outline.hit,
      ``Loft.mostOf, ``Patch.wide, ``Surf.pinch, ``Surf.pinched, ``Surf.turnedPinch,
      ``Swing.least, ``eighthTan, ``Solid.Corner.beyond, ``Solid.Spur.behind]),
  ("The enclosures order numbers and choose a place between two of them, and the recipe is made of
    the surfaces that were there. Where two enclosures meet there is no new recipe.",
    [mkPrivateNameCore `LeanKernel.Fewer `LeanKernel.Solid.amid,
      mkPrivateNameCore `LeanKernel.Fewer `LeanKernel.Solid.strips]),
  ("It gives the amounts that are tried for the words of a refusal.", [``Solid.twoDigits]),
  ("The ends make another enclosure.",
    [``Linear.instArith, ``Loft.lifts, ``Loft.Built.meeting]),
  ("It reads a boundary that is given. `Brep.make`, which makes one, is on the list.",
    [``Brep.shown, ``Brep.sided, ``Face.heightCubed, ``Face.knotsAlong, ``Face.setOut, ``Solid.Corner.names,
      ``Solid.beside, ``Solid.chained.go])]

/-- Whether `e` names one of `l`. -/
def names (l : Name → Bool) (e : Expr) : Bool :=
  (e.find? fun e => e.isConst && l e.constName!).isSome

/-- The types of the arguments of a function of type `t`. -/
def arguments : Expr → List Expr
  | .forallE _ a b _ => a :: arguments b
  | _ => []

/-- The types among `l` that hold a rational number, with `Rat` itself: the inductive types with
such a field, and the abbreviations for such a type. -/
def numeric (env : Environment) (l : Array (Name × ConstantInfo)) : NameSet := Id.run do
  let mut found : NameSet := .insert {} ``Rat
  repeat
    let was := found
    for (n, ci) in l do
      let parts := match ci with
        | .inductInfo i => i.ctors.flatMap fun c => (env.find? c).elim [] (arguments ·.type)
        | .defnInfo d => if d.type.isSort then [d.value] else []
        | _ => []
      if parts.any (names found.contains) then found := found.insert n
    if found.size == was.size then break
  return found

/-- The functions that need an entry or a reason, each with what it uses or is given, and with the
public function from which the walk came to it. -/
def reported : MetaM (Array (Name × List Name × Name)) := do
  let env ← getEnv
  let ours (n : Name) := (moduleOf? env n).any isKernel
  let function (n : Name) (ci : ConstantInfo) := ci matches .defnInfo _ | .opaqueInfo _ &&
    !(privateToUserName n).isInternalDetail && !env.isProjectionFn n
  let all := env.constants.fold (init := #[]) fun l n ci => if ours n then l.push (n, ci) else l
  let types := numeric env (all.filter fun (n, _) => !enclosures.contains n)
  let starts := all.filter fun (n, ci) => function n ci && !isPrivateName n &&
    names results.contains ci.type.getForallBody
  let mut seen : NameSet := {}
  let mut found := #[]
  for (start, _) in starts.qsort (·.1.lt ·.1) do
    if seen.contains start then continue
    -- Where the scan finds nothing, it finds nothing in all that `start` reaches.
    unless (← scan env (mkConst start)).hits.isEmpty do continue
    let mut work := [start]
    seen := seen.insert start
    repeat
      let n :: rest := work | break
      work := rest
      let some ci := env.find? n | continue
      let used := runs env n
      if function n ci && !signs.contains n && names types.contains ci.type.getForallBody then
        let why := used.toList.filter signs.contains ++
          boundaries.filter fun b => (arguments ci.type).any (names (· == b))
        unless why.isEmpty do found := found.push (n, why, start)
      for k in used do
        if ours k && !leftOut n k && !seen.contains k then
          seen := seen.insert k
          work := k :: work
  return found

/-- The constants that `l` leaves out below a function of leancad and that the scan does not find on
their own: what they do is then in no list. -/
def unlisted (l : List (Name × List Name)) : MetaM (List Name) :=
  l.flatMap (·.2) |>.eraseDups.filterM fun n => do
    return (← scan (← getEnv) (mkConst n)).hits.isEmpty

end KernelFunctions

open KernelFunctions

set_option maxHeartbeats 0 in
run_meta do
  let found ← reported
  let excused := reasons.flatMap (·.2)
  for (n, why, start) in found do
    unless excused.contains n do
      logError m!"{privateToUserName n}: in no list, but it uses or is given {why} \
        (reached from {start})"
  for n in excused do
    unless found.any (·.1 == n) do logError m!"{n}: has a reason and does not need one"
  for n in ← unlisted ownMark do logError m!"{n}: left out by the scan, but in no list"
  unless (← unlisted [(``Body.of, [``Brep.make, ``Solid.turn])]) == [``Solid.turn] do
    logError "a function in no list is left out and not found"
  unless (← Core.getMessageLog).hasErrors do logInfo "CAD kernel function controls passed"
