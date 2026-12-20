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
(`LeanKernel.degreesExactness`). Where a call of `degrees` is written in the term itself with a
closed angle that reaches nothing outside leancad and Lean's own library (`CadView.Cad.degreesArgs`,
`CadView.Cad.angleAskable`), the `#cad` command asks leancad about that angle, and a call whose
angle leancad marks exact is not counted (`CadView.Cad.clearDegrees`). Every other use of
`degrees` is, as its entry says: a call inside a definition, or an angle that uses one, is run by
code compiled before, which need not compute the definition's value. The mark, and the cosine and
sine of the call, come from code compiled for the `#cad` command, in which a `@[csimp]` lemma in
force can put other code in the place of a constant that it names. So no angle is asked about while
such a lemma, declared outside leancad and Lean's own library and whatever its proof, replaces
`LeanKernel.degreesExactness` or a constant that the code compiled for the command names
(`CadView.Cad.angleBlockers`); a lemma that acts only on a definition compiled before changes no
call written in the term, and the scan judges it.

The scan follows the values of definitions and opaque constants, the bodies of `partial`
definitions, the functions that `implemented_by` names, the code that the compiler puts in place
of a function (`@[macro_inline]`, matchers), and the functions that a `@[csimp]` lemma puts in
the place of a function in compiled code (`CadView.Cad.Replacement`). A `@[csimp]` lemma acts on
the code compiled while it is in force, and that code keeps it: leancad and Lean's own library were
compiled without the lemmas of the user's file, the term of `#cad` is compiled with the lemmas in
force, and a definition outside them may have been compiled while a lemma that is no longer in
force was. So the scan looks, for a constant named by the term, at the `@[csimp]` lemma in force,
and for a constant named by a definition outside leancad and Lean's own library also at every
theorem of the form `@f = @g` declared outside them (`CadView.Cad.csimpForms`). Each such lemma
that rests on an axiom other than the three standard ones (`sorry` among them) makes the label
approximate (`CadView.Cad.unprovedHits`): the code that runs need not compute the value of the
term; the function that each puts in place is scanned. A definition outside leancad and Lean's own
library with `implemented_by` or `extern` makes the label approximate too
(`CadView.Cad.compiledOther?`): its compiled code is other code than its value. Lean refuses both
attributes on an imported constant, so leancad's own functions keep the code they were compiled
with. The scan does not look inside a function of the list, whose entry already says why, nor
into Lean's own library (`Init`, `Std`, `Lean`, `Lake`), which cannot use leancad: a function of
that library counts as floating point when its type mentions `Float`, and is not looked into
otherwise. Theorems are not looked into, as they do not run. The scan stops at a budget of
constants; a scan that stopped sees less than the term reaches, and then the label is the weaker
one.

## Main definitions

* `CadView.Cad.Weaker`, `CadView.Cad.weakerList`: the functions and their reasons.
* `CadView.Cad.Scan`, `CadView.Cad.scan`: what a term reaches.
* `CadView.Cad.Replacement`, `CadView.Cad.csimpForms`: the code that compiled code runs in the
  place of a constant.
* `CadView.Cad.degreesArgs`, `CadView.Cad.clearDegrees`, `CadView.Cad.angleBlockers`: the calls of
  `LeanKernel.degrees` that leancad is asked about.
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

/-- True if the constant `c` of `env` belongs to leancad's kernel or to Lean's own library, whose
code was compiled when they were built. -/
def trustedConst (env : Environment) (c : Name) : Bool :=
  (moduleOf? env c).any fun n => isKernel n || isLeanLibrary n

/-- The constants `(f, g)` when the type `t` has the form of a `@[csimp]` lemma: `@f = @g`, with
the same universe parameters on both sides. -/
def csimpForm? (t : Expr) : Option (Name × Name) :=
  match t.eq? with
  | some (_, .const f us, .const g vs) =>
    if us == vs && us.all (·.isParam) then some (f, g) else none
  | _ => none

/-- The constants of the form of a `@[csimp]` lemma (`csimpForm?`) declared outside leancad and
Lean's own library, by the constant that each would replace: for each such constant, each lemma
with the constant that it puts in its place. -/
abbrev CsimpForms := Std.HashMap Name (Array (Name × Name))

/-- `m` with the constant `ci` added when its type has the form of a `@[csimp]` lemma. -/
def CsimpForms.add (m : CsimpForms) (ci : ConstantInfo) : CsimpForms :=
  match csimpForm? ci.type with
  | some (f, g) => m.insert f ((m.getD f #[]).push (ci.name, g))
  | none => m

/-- The lemmas of the form of a `@[csimp]` lemma in the modules imported outside leancad and Lean's
own library, with the names of the modules imported when they were collected. -/
initialize importedForms : IO.Ref (Array Name × CsimpForms) ← IO.mkRef (#[], {})

/-- The constants of the environment of the form of a `@[csimp]` lemma that are declared outside
leancad and Lean's own library (`CsimpForms`): those of the module being elaborated, and those of
the imported modules, which are collected once for each set of imports (`importedForms`). Such a
lemma, whether its attribute is in force now or not, may have been in force when a definition was
compiled. -/
def csimpForms : CoreM CsimpForms := do
  let env ← getEnv
  let names := env.header.moduleNames
  let (known, cached) ← importedForms.get
  let imported ← if known == names then pure cached else do
    let mut m : CsimpForms := {}
    for h : i in [0:names.size] do
      if isKernel names[i] || isLeanLibrary names[i] then continue
      for ci in (env.header.moduleData[i]?.map (·.constants)).getD #[] do
        m := m.add ci
    importedForms.set (names, m)
    pure m
  return env.constants.foldStage2 (fun m _ ci => m.add ci) imported

/-- The `@[csimp]` lemmas in force in `env` that are declared outside leancad and Lean's own
library, each as the constant it replaces, the constant it puts in its place and its name, sorted
by name. -/
def foreignCsimp (env : Environment) : Array (Name × Name × Name) :=
  let all := (Compiler.CSimp.ext.getState env).map.toList.filterMap fun (c, entry) =>
    if trustedConst env entry.thmName then none else some (c, entry.toDeclName, entry.thmName)
  all.toArray.qsort (·.2.2.toString < ·.2.2.toString)

/-- A constant that compiled code may run in the place of another: through a `@[csimp]` lemma in
force, or through a theorem of that form that may have been in force when the code was compiled. -/
structure Replacement where
  /-- The constant replaced. -/
  source : Name
  /-- The constant put in its place. -/
  target : Name
  /-- The lemma. -/
  thm : Name
  /-- The constant of the term through which the term reaches `source`. -/
  origin : Name
  /-- True for the `@[csimp]` lemma in force for `source`; false for a theorem of that form whose
  attribute is not in force now, which code compiled while it was keeps. -/
  inForce : Bool
  /-- True when the code compiled for the `#cad` command names `source`: the term, or code that the
  compiler puts in place in it. -/
  byTerm : Bool
  /-- True when a definition outside leancad and Lean's own library names `source`: its code was
  compiled before, perhaps while the lemma was in force. -/
  byDefinition : Bool
  deriving BEq, Inhabited

/-- True when code compiled outside leancad and Lean's own library names the constant that `r`
replaces: only such code can have been compiled with the lemma, as leancad and Lean's own library
were compiled without the lemmas of the user's file. -/
def Replacement.named (r : Replacement) : Bool :=
  r.byTerm || r.byDefinition

/-- `rs` with one entry for each constant replaced and lemma, named by the code that names it in
any of its copies. -/
def Replacement.merge (rs : Array Replacement) : Array Replacement :=
  rs.foldl (init := #[]) fun acc r =>
    match acc.findIdx? fun q => q.source == r.source && q.thm == r.thm with
    | some i => acc.modify i fun q =>
      { q with byTerm := q.byTerm || r.byTerm, byDefinition := q.byDefinition || r.byDefinition }
    | none => acc.push r

/-- The replacements of the constant `c` (reached through `origin`) that can act on code of the
kind `level` that names it: `0` for code of leancad or of Lean's own library, which no lemma of
the user's file changed; `1` for the term, compiled now; `2` for a definition outside leancad and
Lean's own library, compiled before. Each kind gets the `@[csimp]` lemma in force for `c` when it
is declared outside leancad and Lean's own library (for kind `0` only so that its axioms are
judged); kind `2` also gets every theorem of that form in `forms`, which may have been in force
when the definition was compiled. -/
def replacementsOf (env : Environment) (forms : CsimpForms) (c origin : Name) (level : Nat) :
    Array Replacement := Id.run do
  let mut out := #[]
  if let some entry := (Compiler.CSimp.ext.getState env).map.find? c then
    unless trustedConst env entry.thmName do
      out := out.push
        { source := c, target := entry.toDeclName, thm := entry.thmName, origin := origin
          inForce := true, byTerm := level == 1, byDefinition := level ≥ 2 }
  if level ≥ 2 then
    for (thm, target) in forms.getD c #[] do
      unless out.any (·.thm == thm) do
        out := out.push
          { source := c, target := target, thm := thm, origin := origin
            inForce := false, byTerm := false, byDefinition := true }
  return out

/-- True if the compiler puts the value of `c` in place of each use (`@[macro_inline]` or a
matcher), so that the constants of that value are named by the code that uses `c`. -/
def expandsInPlace (env : Environment) (c : Name) : Bool :=
  Compiler.hasMacroInlineAttribute env c || Meta.isMatcherCore env c

/-- The constants of the value of `c` (a definition or an opaque constant) in `env`. -/
def valueConsts (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.defnInfo d) => d.value.getUsedConstants
  | some (.opaqueInfo d) => d.value.getUsedConstants
  | _ => #[]

/-- The reason why the compiled code of `c`, a constant outside leancad and Lean's own library,
need not compute its value: the function that its `implemented_by` names, or its `extern`;
`none` when it has neither. -/
def compiledOther? (env : Environment) (c : Name) : Option Weaker :=
  if let some impl := Compiler.getImplementedBy? env c then
    some ⟨c, s!"is run as {impl} in compiled code (implemented_by), so the code that runs need not \
      compute its value"⟩
  else if isExtern env c then
    some ⟨c, "is run as external code in compiled code (extern), so the code that runs need not \
      compute its value"⟩
  else none

/-- The constants that running `c` can run: those of its value (a definition or an opaque
constant), the function that its `implemented_by` names, the function that the compiler puts in
its place through a `@[csimp]` lemma in force (`Compiler.CSimp.ext`), and the body of a `partial`
definition (`c._unsafe_rec`). Theorems, axioms, inductive types and constructors give none. -/
def runs (env : Environment) (c : Name) : Array Name :=
  let impl := (Compiler.getImplementedBy? env c).toArray
  let csimp := (((Compiler.CSimp.ext.getState env).map.find? c).map (·.toDeclName)).toArray
  let body := if env.contains (c ++ `_unsafe_rec) then #[c ++ `_unsafe_rec] else #[]
  valueConsts env c ++ impl ++ csimp ++ body

/-- A constant outside leancad and Lean's own library that a term reaches: its name, its type, its
value (for a definition or an opaque constant), which the value of the term depends on, and what
gives its compiled code instead of its value, which the result that runs depends on. -/
structure Dep where
  /-- The constant. -/
  name : Name
  /-- Its type. -/
  type : Expr
  /-- Its value, for a definition or an opaque constant. -/
  value? : Option Expr
  /-- The function that its `implemented_by` names. -/
  impl? : Option Name := none
  /-- True when it has `extern`. -/
  extern : Bool := false
  deriving BEq

/-- What a term reaches (see the module docstring). -/
structure Scan where
  /-- Each function of `weakerList` that the term reaches, the first constant that works in
  floating point (`floatWeaker`), and each constant outside leancad and Lean's own library whose
  compiled code is other code (`compiledOther?`), each with the constant of the term through which
  it does. -/
  hits : Array (Weaker × Name) := #[]
  /-- The constants outside leancad and Lean's own library that the term reaches, in the order of
  the scan: what its value depends on besides leancad and Lean. -/
  deps : Array Dep := #[]
  /-- False when the scan stopped at its budget before it saw everything that the term reaches. -/
  complete : Bool := true
  /-- The replacements of the constants that the term reaches by lemmas declared outside leancad
  and Lean's own library (`replacementsOf`), one for each constant and lemma. -/
  replaced : Array Replacement := #[]
  deriving Inhabited

/-- The most constants that `scan` looks at for one term. -/
def scanBudget : Nat := 200000

/-- What the term `e` reaches in `env` (see the module docstring), looking at no more than
`budget` constants, with the lemmas of the form of a `@[csimp]` lemma `forms` (`csimpForms`).
The term, and not the values it reaches, is read through `clear`, which takes out the calls of
`LeanKernel.degrees` that leancad marks exact (`clearDegrees`). -/
def scan (env : Environment) (e : Expr) (budget : Nat := scanBudget) (clear : Expr → Expr := id)
    (forms : CsimpForms := {}) : Scan := Id.run do
  let mut seen : Std.HashSet Name := {}
  -- for each constant, one more than the highest kind of code (`replacementsOf`) looked at for it
  let mut looked : Std.HashMap Name Nat := {}
  let mut todo : Array (Name × Name × Nat) :=
    (clear e).getUsedConstants.reverse.map fun c => (c, c, 1)
  let mut out : Scan := {}
  let mut floated := false
  while h : 0 < todo.size do
    let (c, origin, level) := todo[todo.size - 1]
    todo := todo.pop
    if looked.getD c 0 ≤ level then
      looked := looked.insert c (level + 1)
      for r in replacementsOf env forms c origin level do
        out := { out with replaced := out.replaced.push r }
        if level > 0 then todo := todo.push (r.target, origin, level)
      if level > 0 && expandsInPlace env c then
        for k in (valueConsts env c).reverse do todo := todo.push (k, origin, level)
    if seen.contains c then continue
    if seen.size ≥ budget then
      return { out with complete := false, replaced := Replacement.merge out.replaced }
    seen := seen.insert c
    if let some w := weakerList.find? (·.name == c) then
      -- its entry says why; what it runs is not looked at
      out := { out with hits := out.hits.push (w, origin) }
      continue
    if floatingPoint env c && !floated then
      out := { out with hits := out.hits.push (floatWeaker c, origin) }
      floated := true
    let m? := moduleOf? env c
    if m?.any isLeanLibrary then continue
    let inner := if m?.any isKernel then 0 else 2
    unless m?.any isKernel do
      if let some ci := env.find? c then
        let value? := match ci with
          | .defnInfo d => some d.value
          | .opaqueInfo d => some d.value
          | _ => none
        let dep := { name := c, type := ci.type, value?, impl? := Compiler.getImplementedBy? env c
                     extern := isExtern env c }
        out := { out with deps := out.deps.push dep }
      if let some w := compiledOther? env c then
        out := { out with hits := out.hits.push (w, origin) }
    for k in (runs env c).reverse do
      if !seen.contains k || looked.getD k 0 ≤ inner then todo := todo.push (k, origin, inner)
  return { out with replaced := Replacement.merge out.replaced }

/-- The entries of `s.replaced` whose lemma rests on an axiom other than `standardAxioms` (`sorry`
among them), each as a function that weakens the label (the lemma, with its reason) and the
constant of the term through which the term reaches it. With such a lemma the code that runs need
not compute the value of the constant it replaces. -/
def unprovedHits {m : Type → Type} [Monad m] [MonadEnv m] (s : Scan) :
    m (Array (Weaker × Name)) := do
  let mut out := #[]
  for r in s.replaced do
    unless (← collectAxioms r.thm).any (!standardAxioms.contains ·) do continue
    let how := if r.inForce then s!"puts {r.target} in the place of {r.source} in compiled code"
      else s!"can put {r.target} in the place of {r.source} in code compiled while it was a \
        @[csimp] lemma in force"
    out := out.push (⟨r.thm, s!"{how} and rests on an axiom other than propext, \
      Classical.choice and Quot.sound, so the code that runs need not compute the value of the \
      term"⟩, r.origin)
  return out

/-- The names `ns`, each once, sorted. -/
def sortedNames (ns : Array Name) : Array Name :=
  (ns.qsort (·.toString < ·.toString)).toList.eraseDups.toArray

/-- The lemmas that keep `#cad` from asking leancad about the angles of a term whose scan is `s`:
each lemma of `s.replaced` that replaces a constant named by the code compiled for the command
(`Replacement.byTerm`), which runs the calls of `LeanKernel.degrees` in the term, and each
`@[csimp]` lemma in force that is declared outside leancad and Lean's own library and replaces
`LeanKernel.degreesExactness`, whatever their proofs; sorted by name. A lemma that acts only on a
definition compiled before changes no call written in the term; the scan judges it. -/
def angleBlockers (env : Environment) (s : Scan) : Array Name :=
  let named := (s.replaced.filter (·.byTerm)).map (·.thm)
  let mark := ((foreignCsimp env).filter (·.1 == ``LeanKernel.degreesExactness)).map (·.2.2)
  sortedNames (named ++ mark)

/-- True if leancad may be asked about an angle whose scan is `s`: the scan is complete and found
no hit, no constant outside leancad and Lean's own library and no replacement in code compiled
outside them, so the code compiled for the angle computes its value. -/
def angleAskable (s : Scan) : Bool :=
  s.complete && s.hits.isEmpty && s.deps.isEmpty && !s.replaced.any (·.named)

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
