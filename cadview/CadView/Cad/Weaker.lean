/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Lean
import LeanKernel

/-!
# Where leancad's own word is not enough

Some functions of leancad give a result that its report calls exact, although it is not:

* a function that rounds its input: `LeanKernel.degrees` turns an angle whose cosine and sine are
  not square roots into a nearby rational rotation, and `LeanKernel.acosDeg` gives an angle to
  about thirty places;
* an operation that reads the boundary of the solid it is given (chamfers, rounds, drafts, shells,
  offsets, the edits of single faces, and the functions built on them): it takes that boundary as
  exact even when leancad found it in floating point, and the solid it makes is then reported exact.

`CadView.Cad.weakerList` names each such function with its reason. `CadView.Cad.scan` looks through
a term and, transitively, through the definitions it uses, down into leancad's own, for any of them.
The `#cad` command gives the label "exact, not proved" only when the scan saw everything that the
term reaches and found none. An entry is taken off the list when leancad closes its gap.

The scan follows the values of definitions, the bodies of `partial` definitions and the functions
that `implemented_by` names. It does not look into Lean's own library (`Init`, `Std`, `Lean`,
`Lake`), which cannot use leancad, nor into theorems, which do not run. It stops at a budget of
constants; a scan that stopped sees less than the term reaches, and then the label is the weaker
one.

## Main definitions

* `CadView.Cad.Weaker`, `CadView.Cad.weakerList`: the functions and their reasons.
* `CadView.Cad.Scan`, `CadView.Cad.scan`: what a term reaches.
* `CadView.Cad.uncoveredReaders`: the functions of leancad that read a boundary and that no entry
  of the list covers.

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

/-- The functions of leancad whose use makes the label approximate, each with its reason (see the
module docstring). An entry is taken off when leancad closes its gap. -/
def weakerList : Array Weaker := #[
  ⟨``LeanKernel.degrees, roundsWhy "rounds an angle whose cosine and sine are not square roots to \
    a nearby rational rotation"⟩,
  ⟨``LeanKernel.acosDeg, roundsWhy "gives an angle to about thirty places"⟩,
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
  ⟨``LeanKernel.Solid.unite, readsWhy "decides which solids become one"⟩
]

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

/-- The constants that running `c` can run: those of its value (a definition or an opaque
constant), the function that its `implemented_by` names, and the body of a `partial` definition
(`c._unsafe_rec`). Theorems, axioms, inductive types and constructors give none. -/
def runs (env : Environment) (c : Name) : Array Name :=
  let own := match env.find? c with
    | some (.defnInfo d) => d.value.getUsedConstants
    | some (.opaqueInfo d) => d.value.getUsedConstants
    | _ => #[]
  let impl := (Compiler.getImplementedBy? env c).toArray
  let body := if env.contains (c ++ `_unsafe_rec) then #[c ++ `_unsafe_rec] else #[]
  own ++ impl ++ body

/-- What a term reaches (see the module docstring). -/
structure Scan where
  /-- Each function of `weakerList` that the term reaches, with the constant of the term through
  which it does. -/
  hits : Array (Weaker × Name) := #[]
  /-- The definitions outside leancad and Lean's own library that the term reaches, with their
  values: what its value depends on besides leancad. -/
  deps : Array (Name × Expr) := #[]
  /-- False when the scan stopped at its budget before it saw everything that the term reaches. -/
  complete : Bool := true
  deriving Inhabited

/-- The most constants that `scan` looks at for one term. -/
def scanBudget : Nat := 200000

/-- What the term `e` reaches in `env` (see the module docstring), looking at no more than
`budget` constants. -/
def scan (env : Environment) (e : Expr) (budget : Nat := scanBudget) : Scan := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut todo : Array (Name × Name) := e.getUsedConstants.reverse.map fun c => (c, c)
  let mut out : Scan := {}
  while h : 0 < todo.size do
    let (c, origin) := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains c then continue
    if seen.size ≥ budget then return { out with complete := false }
    seen := seen.insert c
    if let some w := weakerList.find? (·.name == c) then
      out := { out with hits := out.hits.push (w, origin) }
    let m? := moduleOf? env c
    if m?.any isLeanLibrary then continue
    unless m?.any isKernel do
      if let some (.defnInfo d) := env.find? c then
        out := { out with deps := out.deps.push (c, d.value) }
    for k in (runs env c).reverse do
      unless seen.contains k do todo := todo.push (k, origin)
  return out

/-- The functions of leancad in `env` that build the boundary of a solid (`LeanKernel.Brep.make`),
that return something made of solids, and that reach no entry of `weakerList`: the operations that
the list does not cover. Measuring (`LeanKernel.Solid.report`) and the functions that only build a
boundary or a picture return no solid and are not counted. The answer is empty when the list is
complete for the kernel in `env`. -/
def uncoveredReaders (env : Environment) : Array Name := Id.run do
  let mut out := #[]
  for (c, ci) in env.constants.toList do
    unless (moduleOf? env c).any isKernel do continue
    if c.isInternal then continue
    let returnsSolid := (ci.type.getForallBody.find? (·.isConstOf ``LeanKernel.Solid)).isSome
    unless returnsSolid do continue
    let hits := (scan env (mkConst c)).hits
    if !hits.isEmpty then continue
    if (scanReaches env c ``LeanKernel.Brep.make) then out := out.push c
  return out.qsort (·.toString < ·.toString)
where
  /-- True if running `c` can run `target`. -/
  scanReaches (env : Environment) (c target : Name) : Bool := Id.run do
    let mut seen : Std.HashSet Name := {}
    let mut todo := #[c]
    while h : 0 < todo.size do
      let x := todo[todo.size - 1]
      todo := todo.pop
      if x == target then return true
      if seen.contains x then continue
      seen := seen.insert x
      if (moduleOf? env x).any isLeanLibrary then continue
      for k in runs env x do
        unless seen.contains k do todo := todo.push k
    return false

end CadView.Cad
