/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean
import LeanKernel
import CadView.Cad.Link

/-!
# Where leancad's own word is not enough

Some functions of leancad give a result that its report calls exact, although it is not:

* a function that rounds its input: `LeanKernel.degrees` turns an angle whose cosine and sine are
  not square roots into a nearby rational rotation, `LeanKernel.acosDeg` gives an angle to about
  thirty places, `LeanKernel.sinCos` gives a sine and a cosine from a series cut at forty places,
  and `LeanKernel.floatRat` turns a floating-point number into a rational;
* an operation that reads the boundary of the solid it is given (chamfers, rounds, drafts, shells,
  offsets, the edits of single faces, and the functions built on them): it takes that boundary as
  exact even when leancad found it in floating point, and the solid it makes is then reported exact;
* a function that is given a boundary, or a part of one, and computes the solid it makes from it in
  floating point (`LeanKernel.Solid.filletedOnce`, `LeanKernel.Solid.slab` and others), and
  `LeanKernel.Brep.make`, which builds the boundary that such a function is given.

The rule for the list: it holds the functions whose result stands for an exact quantity that they
only approximate, without saying so in their result (an angle in degrees, a sine, a number in
floating point), and the operations whose result leancad calls exact although it rests on such a
quantity or on a boundary found in floating point. A function whose name and contract say that it
gives a bound or an approximation as a rational (`LeanKernel.Iv.sqrtLo`, `LeanKernel.Iv.sqrtHi`,
`LeanKernel.Iv.pi`, `LeanKernel.Iv.piTo` and the other ends of enclosures, `LeanKernel.Alg.rat`,
`LeanKernel.simplest`, `LeanKernel.amid`) is not on it: the solid made from that rational is the
solid that the term describes, and its values are exact for it.

`CadView.Cad.weakerList` names each such function with its reason. `CadView.Cad.scan` looks through
a term and, transitively, through the definitions it uses, down into leancad's own, for any of them,
and for anything that computes in floating point (a constant whose type mentions `Float`, in the
user's code as in leancad's). The `#cad` command gives the label "exact, not proved" only when the
scan saw everything that the term reaches and found none. An entry is taken off the list when
leancad closes its gap.

leancad says itself whether `LeanKernel.degrees` rounds a given angle
(`LeanKernel.degreesExactness`). Where a call of `degrees` is visible with a closed argument, in the
term or in a definition outside leancad that the term reaches (`CadView.Cad.degreesArgs`), the
`#cad` command asks leancad about that angle. A call whose angle leancad marks exact is not counted
(`CadView.Cad.clearDegrees`); every other use of `degrees` is, as its entry says. The compiled code
of `degrees` and `degreesExactness` runs functions of leancad and of Lean's own library, and a
`@[csimp]` lemma can put other code in the place of any of them. So no angle is asked about while a
`@[csimp]` lemma outside leancad and Lean's own library, whose proof rests on an axiom other than
the three standard ones (`sorry` among them), replaces a function of leancad or of Lean's own
library (`CadView.Cad.unprovedReplacements`): every use of `degrees` then counts.

The scan follows the values of definitions and opaque constants, the bodies of `partial`
definitions, the functions that `implemented_by` names and the functions that a `@[csimp]` lemma
puts in the place of a function in compiled code. Such a lemma, declared outside leancad and Lean's
own library, that rests on an axiom other than the three standard ones (`sorry` among them) makes
the label approximate too (`CadView.Cad.unprovedHits`): the code that runs need not compute the
value of the term. It does not look inside a function of
the list, whose entry already says why, nor into Lean's own library (`Init`, `Std`, `Lean`,
`Lake`), which cannot use leancad: a function of that library counts as floating point when its
type mentions `Float`, and is not looked into otherwise. Theorems are not looked into, as they do
not run, and neither is code that `extern` names. The scan stops at a budget of constants; a scan
that stopped sees less than the term reaches, and then the label is the weaker one.

## Main definitions

* `CadView.Cad.Weaker`, `CadView.Cad.weakerList`: the functions and their reasons.
* `CadView.Cad.Scan`, `CadView.Cad.scan`: what a term reaches.
* `CadView.Cad.degreesArgs`, `CadView.Cad.clearDegrees`: the visible calls of `LeanKernel.degrees`.
* `CadView.Cad.unprovedReplacements`: the `@[csimp]` lemmas that make the code of leancad other
  than its definitions.
* `CadView.Cad.uncoveredReaders`: the functions of leancad that make a solid from a boundary or in
  floating point and that no entry of the list covers.

## Tags

CAD, exactness, rounding, boundary
-/

namespace CadView.Cad

open Lean

/-- A function of leancad whose use makes `#cad` give a weaker label than leancad's own word. -/
structure Weaker where
  /-- The function. -/
  name : Name
  /-- Why its use weakens the label, as the end of a sentence that starts with its name. -/
  why : String
  deriving Inhabited

/-- The reason of a function that rounds its input. -/
def roundsWhy (what : String) : String :=
  s!"{what}, and leancad reports what is made from it as exact"

/-- The reason of an operation that reads the boundary of the solid it is given. -/
def readsWhy (what : String) : String :=
  s!"{what} from the boundary that leancad found for the solid it is given, and leancad reports \
    the result as exact even when that boundary is approximate"

/-- The reason of a function that is given a boundary, or a part of one, and computes from it in
floating point. -/
def givenWhy (what : String) : String :=
  s!"{what} from a boundary that it is given, in floating point, and leancad reports the result \
    as exact"

/-- The functions of leancad whose use makes the label approximate, each with its reason (see the
module docstring). An entry is taken off when leancad closes its gap. -/
def weakerList : Array Weaker := #[
  ⟨``LeanKernel.degrees, roundsWhy "rounds an angle whose cosine and sine are not square roots to \
    a nearby rational rotation"⟩,
  ⟨``LeanKernel.acosDeg, roundsWhy "gives an angle to about thirty places"⟩,
  ⟨``LeanKernel.sinCos, roundsWhy "gives a sine and a cosine from a series cut at forty places"⟩,
  ⟨``LeanKernel.floatRat, roundsWhy "turns a floating-point number into a rational, which keeps \
    the rounding of floating point"⟩,
  ⟨``LeanKernel.Brep.make, "builds the boundary of a solid, in floating point where exact \
    arithmetic does not reach, and leancad reports what is made from that boundary as exact even \
    when the boundary is approximate"⟩,
  ⟨``LeanKernel.Solid.bevelled, readsWhy "chamfers edges"⟩,
  ⟨``LeanKernel.Solid.bevelledEach, readsWhy "chamfers edges"⟩,
  ⟨``LeanKernel.Solid.bevelledTo, readsWhy "chamfers edges"⟩,
  ⟨``LeanKernel.Solid.blended, readsWhy "blends edges"⟩,
  ⟨``LeanKernel.Solid.filleted, readsWhy "rounds edges"⟩,
  ⟨``LeanKernel.Solid.eased, readsWhy "rounds edges"⟩,
  ⟨``LeanKernel.Solid.rounded, readsWhy "rounds edges"⟩,
  ⟨``LeanKernel.Solid.opened, readsWhy "rounds the convex edges by an offset"⟩,
  ⟨``LeanKernel.Solid.filled, readsWhy "rounds the concave edges by an offset"⟩,
  ⟨``LeanKernel.Solid.drafted, readsWhy "drafts faces"⟩,
  ⟨``LeanKernel.Solid.edited, readsWhy "replaces or deletes single faces"⟩,
  ⟨``LeanKernel.Solid.shell, readsWhy "hollows a solid out"⟩,
  ⟨``LeanKernel.Solid.hollowed, readsWhy "hollows a solid out"⟩,
  ⟨``LeanKernel.Solid.wrapped, readsWhy "wraps a solid in a skin"⟩,
  ⟨``LeanKernel.Solid.sharply, readsWhy "offsets the faces of a solid"⟩,
  ⟨``LeanKernel.Solid.grown, readsWhy "grows a solid by an offset"⟩,
  ⟨``LeanKernel.Solid.grownRod, readsWhy "grows a cylinder by an offset"⟩,
  ⟨``LeanKernel.Solid.shrunk, readsWhy "shrinks a solid by an offset"⟩,
  ⟨``LeanKernel.Solid.Sheet.thickened, readsWhy "thickens a sheet"⟩,
  ⟨``LeanKernel.Solid.boxed, readsWhy "bounds a solid by a box"⟩,
  ⟨``LeanKernel.Solid.unite, readsWhy "decides which solids become one"⟩,
  ⟨``LeanKernel.Solid.filletedOnce, givenWhy "rounds edges"⟩,
  ⟨``LeanKernel.Solid.near, givenWhy "makes the region near the faces of a solid"⟩,
  ⟨``LeanKernel.Solid.slab, givenWhy "sweeps a face along its normals"⟩,
  ⟨``LeanKernel.Solid.slab.turned, givenWhy "sweeps a face of revolution along its normals"⟩,
  ⟨``LeanKernel.Solid.slab.limit, givenWhy "cuts a swept face to between two of its sections"⟩,
  ⟨``LeanKernel.Solid.flatLoop, givenWhy "makes the solid over a loop of edges"⟩,
  ⟨``LeanKernel.Solid.Corner.apply, givenWhy "cuts or fills along an edge"⟩,
  ⟨``LeanKernel.Solid.Corner.run, givenWhy "cuts or fills around the end of an edge"⟩,
  ⟨``LeanKernel.Solid.Corner.between, givenWhy "carries a cross-section along an edge"⟩
]

/-- True if `c` is the name of an entry of `weakerList`. -/
def listed (c : Name) : Bool :=
  weakerList.any (·.name == c)

/-- True if the constant `c` of `env` is a floating-point number type (`Float`, `Float32`) or
its type mentions one: a function that computes in floating point, or a floating-point value. -/
def floatingPoint (env : Environment) (c : Name) : Bool :=
  let isFloat (e : Expr) : Bool := e.isConstOf ``Float || e.isConstOf ``Float32
  c == ``Float || c == ``Float32 ||
    (env.find? c).any fun ci => (ci.type.find? isFloat).isSome

/-- The reason of a constant that computes in floating point (`floatingPoint`), with the constant
`c` as its name. -/
def floatWeaker (c : Name) : Weaker :=
  ⟨c, "works in floating point, which rounds, and leancad reports what is made from it as exact"⟩

/-- The module that holds the constant `c` in `env`, or `none` for a constant of the module that
is being elaborated. -/
def moduleOf? (env : Environment) (c : Name) : Option Name := do
  let i ← env.getModuleIdxFor? c
  env.header.moduleNames[i.toNat]?

/-- True if `m` is a module of Lean's own library, which cannot use leancad. -/
def isLeanLibrary (m : Name) : Bool :=
  [`Init, `Std, `Lean, `Lake].contains m.getRoot

/-- True if `m` is a module of leancad's kernel. -/
def isKernel (m : Name) : Bool :=
  m.getRoot == `LeanKernel

/-- The `@[csimp]` lemmas of the environment that are declared outside leancad and Lean's own
library, put other code in the place of a function of leancad or of Lean's own library in compiled
code, and rest on an axiom other than `standardAxioms` (`sorry` among them), sorted by name.
With such a lemma the compiled code of that function need not compute its value, so neither the
mark that leancad computes for an angle (`LeanKernel.degreesExactness`) nor the cosine and sine
that `LeanKernel.degrees` gives need be leancad's. A lemma of this kind cannot be added in another
way: Lean refuses `implemented_by` and `extern` on a constant of an imported module. -/
def unprovedReplacements {m : Type → Type} [Monad m] [MonadEnv m] : m (Array Name) := do
  let env ← getEnv
  let trusted (c : Name) : Bool := (moduleOf? env c).any fun n => isKernel n || isLeanLibrary n
  let mut out := #[]
  for (c, entry) in (Compiler.CSimp.ext.getState env).map.toList do
    unless trusted c do continue
    if trusted entry.thmName then continue
    if (← collectAxioms entry.thmName).any (!standardAxioms.contains ·) then
      out := out.push entry.thmName
  return out.qsort (·.toString < ·.toString)

/-- The constants that running `c` can run: those of its value (a definition or an opaque
constant), the function that its `implemented_by` names, the function that the compiler puts in
its place through a `@[csimp]` lemma (`Compiler.CSimp.ext`; such a lemma may rest on `sorry` or an
axiom, so the code that runs need not be equal to the value), and the body of a `partial`
definition (`c._unsafe_rec`). Theorems, axioms, inductive types and constructors give none.
The value is read through `clear` (`clearDegrees`), which takes out calls known not to round. -/
def runs (env : Environment) (c : Name) (clear : Expr → Expr := id) : Array Name :=
  let own := match env.find? c with
    | some (.defnInfo d) => (clear d.value).getUsedConstants
    | some (.opaqueInfo d) => (clear d.value).getUsedConstants
    | _ => #[]
  let impl := (Compiler.getImplementedBy? env c).toArray
  let csimp := (((Compiler.CSimp.ext.getState env).map.find? c).map (·.toDeclName)).toArray
  let body := if env.contains (c ++ `_unsafe_rec) then #[c ++ `_unsafe_rec] else #[]
  own ++ impl ++ csimp ++ body

/-- A constant outside leancad and Lean's own library that a term reaches: its name, its type and
its value (for a definition or an opaque constant), which the value of the term depends on. -/
structure Dep where
  /-- The constant. -/
  name : Name
  /-- Its type. -/
  type : Expr
  /-- Its value, for a definition or an opaque constant. -/
  value? : Option Expr
  deriving BEq

/-- What a term reaches (see the module docstring). -/
structure Scan where
  /-- Each function of `weakerList` that the term reaches, and the first constant that works in
  floating point (`floatWeaker`), each with the constant of the term through which it does. -/
  hits : Array (Weaker × Name) := #[]
  /-- The constants outside leancad and Lean's own library that the term reaches, in the order of
  the scan: what its value depends on besides leancad and Lean. -/
  deps : Array Dep := #[]
  /-- False when the scan stopped at its budget before it saw everything that the term reaches. -/
  complete : Bool := true
  /-- Each constant that the term reaches and that a `@[csimp]` lemma declared outside leancad and
  Lean's own library replaces in compiled code: the constant, the lemma, and the constant of the
  term through which the term reaches it. -/
  replaced : Array (Name × Name × Name) := #[]
  deriving Inhabited

/-- The most constants that `scan` looks at for one term. -/
def scanBudget : Nat := 200000

/-- What the term `e` reaches in `env` (see the module docstring), looking at no more than
`budget` constants. The term and the values it reaches are read through `clear`, which takes out
the calls of `LeanKernel.degrees` that leancad marks exact (`clearDegrees`). -/
def scan (env : Environment) (e : Expr) (budget : Nat := scanBudget) (clear : Expr → Expr := id) :
    Scan := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut todo : Array (Name × Name) := (clear e).getUsedConstants.reverse.map fun c => (c, c)
  let mut out : Scan := {}
  let mut floated := false
  while h : 0 < todo.size do
    let (c, origin) := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains c then continue
    if seen.size ≥ budget then return { out with complete := false }
    seen := seen.insert c
    if let some w := weakerList.find? (·.name == c) then
      -- its entry says why; what it runs is not looked at
      out := { out with hits := out.hits.push (w, origin) }
      continue
    if floatingPoint env c && !floated then
      out := { out with hits := out.hits.push (floatWeaker c, origin) }
      floated := true
    if let some entry := (Compiler.CSimp.ext.getState env).map.find? c then
      unless (moduleOf? env entry.thmName).any fun n => isKernel n || isLeanLibrary n do
        out := { out with replaced := out.replaced.push (c, entry.thmName, origin) }
    let m? := moduleOf? env c
    if m?.any isLeanLibrary then continue
    unless m?.any isKernel do
      if let some ci := env.find? c then
        let value? := match ci with
          | .defnInfo d => some d.value
          | .opaqueInfo d => some d.value
          | _ => none
        out := { out with deps := out.deps.push { name := c, type := ci.type, value? } }
    for k in (runs env c clear).reverse do
      unless seen.contains k do todo := todo.push (k, origin)
  return out

/-- The entries of `s.replaced` whose `@[csimp]` lemma rests on an axiom other than
`standardAxioms` (`sorry` among them), each as a function that weakens the label (the lemma, with
its reason) and the constant of the term through which the term reaches it. With such a lemma the
code that runs need not compute the value of the constant it replaces. -/
def unprovedHits {m : Type → Type} [Monad m] [MonadEnv m] (s : Scan) :
    m (Array (Weaker × Name)) := do
  let env ← getEnv
  let mut out := #[]
  for (c, thm, origin) in s.replaced do
    unless (← collectAxioms thm).any (!standardAxioms.contains ·) do continue
    let target := (((Compiler.CSimp.ext.getState env).map.find? c).map (·.toDeclName)).getD c
    out := out.push (⟨thm, s!"puts {target} in the place of {c} in compiled code and rests on an \
      axiom other than propext, Classical.choice and Quot.sound, so the code that runs need not \
      compute the value of the term"⟩, origin)
  return out

/-- True if `a` is a closed term with no universe parameters: one that can be evaluated alone. -/
def closedTerm (a : Expr) : Bool :=
  !a.hasLooseBVars && !a.hasFVar && !a.hasMVar && !a.hasLevelParam

/-- The arguments of the calls `LeanKernel.degrees a` in `e` whose argument `a` is closed
(`closedTerm`), each once, added to `acc`. -/
partial def degreesArgs (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  (go e |>.run {} |>.run acc).2
where
  /-- The search, with the subterms already seen. -/
  go (e : Expr) : StateT (Std.HashSet Expr) (StateM (Array Expr)) Unit := do
    if (← get).contains e then return
    modify (·.insert e)
    if e.isAppOfArity ``LeanKernel.degrees 1 && closedTerm e.appArg! then
      unless (← getThe (Array Expr)).contains e.appArg! do modifyThe (Array Expr) (·.push e.appArg!)
    match e with
    | .app f a => go f; go a
    | .lam _ t b _ | .forallE _ t b _ => go t; go b
    | .letE _ t v b _ => go t; go v; go b
    | .mdata _ b | .proj _ _ b => go b
    | _ => return

/-- `e` with each call `LeanKernel.degrees a` whose argument is one of `exact` replaced by `a`:
the calls whose angle leancad marks exact (`LeanKernel.degreesExactness`), which `scan` then does
not count. -/
def clearDegrees (exact : Array Expr) (e : Expr) : Expr :=
  if exact.isEmpty then e else
  e.replace fun t =>
    if t.isAppOfArity ``LeanKernel.degrees 1 && exact.contains t.appArg! then some t.appArg!
    else none

/-- The types of the parameters of the function type `t`. -/
def paramTypes : Expr → List Expr
  | .forallE _ d b _ => d :: paramTypes b
  | _ => []

/-- True if the type `t` mentions a boundary or a part of one: `LeanKernel.Brep`,
`LeanKernel.Face`, `LeanKernel.Edge`, `LeanKernel.Coedge` or `LeanKernel.Solid.Corner`. -/
def mentionsBoundary (t : Expr) : Bool :=
  (t.find? fun e => [``LeanKernel.Brep, ``LeanKernel.Face, ``LeanKernel.Edge, ``LeanKernel.Coedge,
    ``LeanKernel.Solid.Corner].any e.isConstOf).isSome

/-- The functions of leancad in `env` that return something made of solids, reach no entry of
`weakerList`, and either work in floating point (`floatingPoint`, at any depth) or are given a
boundary or a part of one (`mentionsBoundary` of a parameter): the operations that the list does
not cover. The functions that only build a boundary, measure one or draw one return no solid and
are not counted. The answer is empty when the list is complete for the kernel in `env`; a
function that rounds its input in exact arithmetic, as `LeanKernel.sinCos` does, is not found
this way. -/
def uncoveredReaders (env : Environment) : Array Name := Id.run do
  let mut out := #[]
  for (c, ci) in env.constants.toList do
    unless (moduleOf? env c).any isKernel do continue
    if c.isInternal then continue
    let returnsSolid := (ci.type.getForallBody.find? (·.isConstOf ``LeanKernel.Solid)).isSome
    unless returnsSolid do continue
    let hits := (scan env (mkConst c)).hits
    if hits.any (listed ·.1.name) then continue
    if !hits.isEmpty || (paramTypes ci.type).any mentionsBoundary then out := out.push c
  return out.qsort (·.toString < ·.toString)

end CadView.Cad
