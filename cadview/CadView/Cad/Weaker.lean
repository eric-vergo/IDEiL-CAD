/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/
import Lean
import LeanKernel
import CadView.Cad.Allowed
import CadView.Cad.Link

/-!
# Where leancad's own word is not enough

These functions can introduce approximations. The command keeps a conservative label for each:

* a function that rounds its input: `LeanKernel.degrees` turns an angle whose cosine and sine are
  not square roots into a nearby rational rotation, `LeanKernel.acosDeg` gives an angle to about
  thirty places, `LeanKernel.sinCos` gives a sine and a cosine from a series cut at forty places,
  and `LeanKernel.floatRat` turns a floating-point number into a rational;
* an operation that reads the boundary of the solid it is given (chamfers, rounds, drafts, shells,
  offsets, the edits of single faces, and the functions built on them), even where the recipe
  records a mark for the operation;
* a function that is given a boundary, or a part of one, and computes the solid it makes from it in
  floating point (`LeanKernel.Solid.filletedOnce`, `LeanKernel.Solid.slab` and others), and
  `LeanKernel.Brep.make`, which builds the boundary that such a function is given.

The rule for the list: it holds the functions whose result stands for an exact quantity that they
only approximate, without saying so in their result (an angle in degrees, a sine, a number in
floating point), and operations that can depend on such a quantity or on a boundary
found in floating point. A function whose name and contract say that it
gives a bound or an approximation as a rational (`LeanKernel.Iv.sqrtLo`, `LeanKernel.Iv.sqrtHi`,
`LeanKernel.Iv.pi`, `LeanKernel.Iv.piTo` and the other ends of enclosures, `LeanKernel.Alg.rat`,
`LeanKernel.simplest`, `LeanKernel.amid`) is not on it: the solid made from that rational is the
solid that the term describes, and its values are exact for it.

A part of several bodies keeps the boundary of each body beside its solid. A solid does not depend
on it, so making a body counts nothing (`CadView.Cad.ownMark`), and what reads the boundary of a
body counts (`CadView.Cad.bodiesList`).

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
argument Lean checks and whose two marks are exact is not counted
(`CadView.Cad.keptParts`). Every other use of
`degrees` is, as its entry says: a call inside a definition, or an angle that uses one, is run by
code compiled before, which need not compute the definition's value. The mark, and the cosine and
sine of the call, come from code compiled for the `#cad` command, in which a `@[csimp]` lemma in
force can put other code in the place of a constant that it names. So no angle is asked about while
such a lemma, declared outside leancad and Lean's own library and whatever its proof, replaces
`LeanKernel.degreesExactness` or a constant that the code compiled for the command names
(`CadView.Cad.angleBlockers`); a lemma that acts only on a definition compiled before changes no
call written in the term, and the scan judges it.

The scan reads terms, not compiled code. It follows the values of definitions and opaque constants,
and beside them what it can see of the code that runs in their place: the bodies of `partial`
definitions, the functions that `implemented_by` names, the code that the compiler puts in place of
a function (`@[macro_inline]`, matchers), and the functions that a `@[csimp]` lemma puts in the
place of a function in compiled code (`CadView.Cad.Replacement`). A `@[csimp]` lemma acts on the
code compiled while it is in force, and that code keeps it: leancad and Lean's own library were
compiled without the lemmas of the user's file, the term of `#cad` is compiled with the lemmas in
force, and a definition outside them may have been compiled while a lemma that is no longer in
force was. So the scan looks, for a constant named by the term, at the `@[csimp]` lemma in force,
and for a constant named by a definition outside leancad and Lean's own library also at every
theorem of the form `@f = @g` declared outside them (`CadView.Cad.csimpForms`). The compiler relies
on each such lemma as compiled code relies on a proof, so the lemma is one of the proofs whose
axioms decide whether the term is evaluated at all (`CadView.Cad.Scan.proofSites`); one that
rests on an axiom other than the three standard ones also has a warning
(`CadView.Cad.unprovedHits`), and the function that each puts in place is scanned. A definition
outside leancad and Lean's own library with `implemented_by`, `extern` or `export`, or a constant
there that an initialization gives its compiled value when its module is imported (`@[init]`,
`initialize`), makes the label approximate too (`CadView.Cad.compiledOther?`): its compiled code
is other code than its value. A declaration with `export` runs whatever code the process holds
under the symbol that the attribute names; so does a constant of any module under whose symbol a
declaration outside leancad and Lean's own library is exported (`CadView.Cad.exportedOver`), a
constant under whose own symbol a process can hold code of a module that the file need not import
(`CadView.Cad.heldUnder?`: a constant compiled under a symbol that begins with the prefix of a
package of the app's programs or of the libraries that they load, whatever its own package, as a
symbol does not show where the name of its package ends, or one without a package whose name
carries the first component of a part of Lean's toolchain outside its library, such as `Lake`;
the package is read as the compiler reads it for the symbol, from Lean's table of the modules of
constants), and a constant whose name a scan of the same process saw compiled under a symbol of
other code
(`CadView.Cad.otherCodeNames`), as Lean's interpreter keeps the code that it found under a symbol
for a name until the process ends. A copy of leancad other than the one that this package was
built with, whose declarations or the code that runs in their place differ
(`CadView.Cad.kernelDiffers?`), makes every label approximate: only that leancad is trusted, and a
process that loads its library holds its code under the same symbols.
One pair is excepted: the constructor index `T.ctorIdx` that Lean
generates for an inductive type of the file with several constructors, run as `T.ctorIdx._impl`,
which reads the tag of the value's object (`getObjTagNat`), and whose tag is the index. The pair
is recognized by its content, rebuilt as Lean's generator builds it (`CadView.Cad.ctorIdxKind`),
not by its name, and only when its `implemented_by` was set once in the file; an index of an
imported module keeps the weaker label, since a module keeps only the last value of that
attribute. So does a `partial` definition outside them
(`CadView.Cad.partialDef`): Lean's logic gives it an arbitrary value of its type, and its compiled
code runs its body, which need not compute that value; so does any other constant there beside
which a declaration `Compiler.mkUnsafeRecName c` exists that Lean did not make from its body
(`CadView.Cad.ownTwin`), as the compiler runs that declaration in its place; and so does an
`opaque` constant there, to which Lean's logic gives its type and no value while its compiled code
runs the value it was declared with, unless its type is a type of types
(`CadView.Cad.typeOfTypes`) or fixes its value (`CadView.Cad.fixesValue`). A definition by
structural or well-founded recursion, whose value is its body and whose compiled code is that body
through the twin that Lean makes, keeps its label. The term of the recursor that is its value is
never compiled, so no `@[csimp]` lemma acts on what only that term names (`CadView.Cad.uncompiled`):
Mathlib has such lemmas for the recursors of Lean's own types (`List.rec`), which put unsafe code
without a proof in their place, and a function on lists that Lean compiles from its body does not
run them. A definition whose body names a recursor does run that code, and `#cad` does not evaluate
it. Lean refuses
`implemented_by` and `extern` on an imported constant, so leancad's own functions keep the code
they were compiled with. A lemma on a function of Lean's own library acts where the code being
compiled names that function; behind an operator or a literal on rationals the compiler takes in
the library's own compiled code from the instance, which such a lemma leaves as it is. The scan
does not look inside a function of the list, whose entry already says why, nor into the
definitions of Lean's own library, which cannot use leancad and is trusted to compute their
values: a function of that library counts as floating point when its type mentions `Float`, and
one that code outside leancad and that library names makes the label approximate when its value
rests on an opaque constant of the library (`CadView.Cad.opaqueCode`, `CadView.Cad.opaqueBelow`),
to which Lean's logic gives no value that compiled code computes: one that compiled code runs as
other code, such as the word size of the platform under `USize.size`, the hash of a string, the
references of `ST`; a `partial` definition, whose compiled code runs its body
(`CadView.Cad.partialDef`), as the loop of `while` does; or one compiled from the value it was
declared with (`Lean.opaqueId`). An opaque type of types, which no code runs
(`CadView.Cad.typeOfTypes`), and one whose type fixes its value (`CadView.Cad.fixesValue`) are not
counted, outside leancad and Lean's own library as in it. leancad's own use of Lean's library is
part of leancad's word. Theorems are not looked into, as they do not run.
The other names that Lean's compiler gives to the code it makes for a definition (a closed term
`d._closed_N`, a copy with fewer parameters `d._redArg`, a specialisation `f._at_.d.spec_N`, …)
are not followed by the scan: compiled code is found by such a name also for a definition that the
term does not name, so `#cad` evaluates no term while the environment holds a declaration under one
(`CadView.Cad.compilerNamedDecls`).
Nor are the proofs, the types and the functions that make types inside the term and inside the
value of each constant outside leancad and Lean's own library (`CadView.Cad.keptParts`): compiled
code erases them, so a constant named only there runs no code, and it is neither followed nor
judged. The same term with another proof, or with another type written in it, gets the same label.
The values of leancad's own constants are read whole.
The scan stops at a budget of constants; a scan that stopped sees less than the term reaches, and
then the label is the weaker one, and the `#cad` command evaluates nothing, since the scan has not
seen every proof that the code relies on.

Compiled code also relies on proofs without checking them (an index within an array, a case that
cannot happen). The scan keeps each constant outside leancad and Lean's own library that it meets,
and each axiom other than the three standard ones, with the parts of the term that reach it
(`CadView.Cad.Scan.proofSites`); `CadView.Cad.unprovedProofs` gives those that rest on `sorry` or
another such axiom, through one search of their axioms that looks at each constant once
(`CadView.Cad.axiomsOf`), and the `#cad` command evaluates no term that has one.

leancad trusts a box that it is given: `LeanKernel.Solid.prim sides (some box)` and
`LeanKernel.Solid.mapped` take a box from their caller, and leancad measures the part by that box
without checking that it holds the part. A box that misses its part gives a wrong volume, and the
bounds that leancad computes for the recipe go by the same box. So a term that gives a part a box by
hand gets the weaker label (`CadView.Cad.handBoxUses`, `CadView.Cad.Scan.byHand`): where the term
itself, or the value of a constant outside leancad and Lean's own library that it reaches, uses
`LeanKernel.Solid.prim` with a box not written `none`, `LeanKernel.Solid.mapped`, or another
function of leancad that takes a box from its caller (`CadView.Cad.takesBox`), outside the proofs
and types that compiled code erases. This is decided from each such value's own terms, not by an
entry of the list: every constructor of leancad reaches `prim`, with a box that leancad computes.
The definitions that Lean makes for a `match` are not looked into
(`CadView.Cad.madeForMatch`): they only hand on what the value they take apart holds.

leancad also takes the numbers of a surface that it is given. It refuses one whose numbers are not
those of its kind (`LeanKernel.Surf.proper`), but that check is not complete for every kind: a slope
round an ellipse whose semi-axes are not perpendicular to each other passes it, and a part of one
that holds points can be measured as 0. And some kinds leancad measures by a rule that does not hold
for every part of such a surface: of a cone on both sides of its apex it takes the area of one side
from that of the other. So a term that gives the recipe a surface of such a kind by hand gets the
weaker label (`CadView.Cad.Scan.surfaces`): where the term itself, or the value of a constant
outside leancad and Lean's own library that it reaches, names the constructor of such a kind
(`CadView.Cad.surfaceKinds`) or a function of leancad that gives one to its caller
(`CadView.Cad.makesSurface`), outside the proofs and types that compiled code erases. The solids
that leancad's own constructors make keep the label.

leancad and Lean's own library are the modules that this package was built with, listed when it is
built (`CadView.Cad.isKernel`, `CadView.Cad.isLeanLibrary`), not every module under their first
components: a module of a project named `LeanKernel.X` or `Lean.X` is looked into like any other.
A constant belongs to them only when one of those modules declares it (`CadView.Cad.moduleOf?`):
Lean's table of the modules of constants also gives a module to each name of that module's compiled
code, and a constant of the file, or one that another module declares under such a name
(`CadView.Cad.displacedConsts`), is not trusted.
What the scan finds depends only on the set of constants that the term names, not on the order in
which it meets them (`CadView.Cad.scan`), and what it keeps between commands, the theorems of the
imported modules of the form of a `@[csimp]` lemma and the owners of the imported constants,
belongs to one import of those modules (`CadView.Cad.ImportRef`, `CadView.Cad.importedOwnersExt`):
a module rebuilt and imported again in the same process is read again.
The names that a scan saw compiled under a symbol of other code are kept for the whole process
(`CadView.Cad.otherCodeNames`).

## Main definitions

* `CadView.Cad.Weaker`, `CadView.Cad.weakerList`: the functions and their reasons.
* `CadView.Cad.ownMark`: what reads a boundary or rounds and marks its result itself, with the
  reasons.
* `CadView.Cad.Scan`, `CadView.Cad.scan`: what a term reaches.
* `CadView.Cad.Replacement`, `CadView.Cad.csimpForms`: the code that compiled code runs in the
  place of a constant.
* `CadView.Cad.compiledOther?`, `CadView.Cad.opaqueCode`, `CadView.Cad.opaqueBelow`: compiled code
  that is other code than the value it stands for.
* `CadView.Cad.foreignExports`, `CadView.Cad.exportedOver`, `CadView.Cad.heldUnder?`,
  `CadView.Cad.otherCodeNames`: code found under a symbol that an `export` attribute names, or
  that a process holds for a module that the file need not import.
* `CadView.Cad.kernelDiffers?`: a copy of leancad other than the one this package was built with.
* `CadView.Cad.degreesArgs`, `CadView.Cad.angleBlockers`: the calls of
  `LeanKernel.degrees` that leancad is asked about.
* `CadView.Cad.uncoveredReaders`: the functions of leancad that make a solid from a boundary or in
  floating point and that no entry of the list covers.
* `CadView.Cad.erased`, `CadView.Cad.keptParts`: what compiled code keeps of a term.
* `CadView.Cad.takesBox`, `CadView.Cad.handBoxUses`, `CadView.Cad.madeForMatch`: the boxes that
  a term gives by hand.
* `CadView.Cad.surfaceKinds`, `CadView.Cad.makesSurface`, `CadView.Cad.givesSurface`: the surfaces
  that a term gives by hand.
* `CadView.Cad.partialDef`, `CadView.Cad.compiledOther?`: definitions whose compiled code is other
  code than their value.
* `CadView.Cad.unprovedProofs`, `CadView.Cad.axiomsOf`: the constants that a term reaches that rest
  on `sorry` or another axiom.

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
  s!"{what}, so the command keeps the weaker label even if the recipe is marked exact"

/-- The reason of an operation that reads the boundary of the solid it is given. -/
def readsWhy (what : String) : String :=
  s!"{what} from the boundary that leancad found for the solid it is given, so the command keeps \
    the weaker label even if the recipe is marked exact"

/-- The reason of a function that is given a boundary, or a part of one, and computes from it in
floating point. -/
def givenWhy (what : String) : String :=
  s!"{what} from a boundary that it is given, in floating point, so the command keeps the \
    weaker label even if the recipe is marked exact"

/-- The operations of `weakerList` that read the boundary of the solid that they are given. The
recipe that they make has a mark no more exact than that boundary (`LeanKernel.Solid.withMark`). -/
def readersList : Array Weaker := #[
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
  ⟨``LeanKernel.Bodies.cutByEach, readsWhy "decides which bodies the tools go through"⟩,
  ⟨``LeanKernel.Bodies.drilled, readsWhy "decides which bodies the holes go through"⟩,
  ⟨``LeanKernel.Bodies.drilledOn, readsWhy "places holes on a face"⟩,
  ⟨``LeanKernel.Bodies.repeated, readsWhy "decides which bodies the repeated holes go through"⟩
]

/-- The functions of `weakerList` that round, that make a solid from a boundary that they are given,
or that decide or answer by a boundary, or give numbers of it. Nothing in the recipe says so,
but for a gear, which has a rounded mark too. The name of a function that this copy of leancad does
not have changes nothing. -/
def unmarkedList : Array Weaker := #[
  ⟨``LeanKernel.degrees, roundsWhy "rounds an angle whose cosine and sine are not square roots to \
    a nearby rational rotation"⟩,
  ⟨``LeanKernel.acosDeg, roundsWhy "gives an angle to about thirty places"⟩,
  ⟨``LeanKernel.sinCos, roundsWhy "gives a sine and a cosine from a series cut at forty places"⟩,
  ⟨``LeanKernel.floatRat, roundsWhy "turns a floating-point number into a rational, which keeps \
    the rounding of floating point"⟩,
  ⟨``LeanKernel.Gear.spur, roundsWhy "makes the flanks of its teeth of arcs that follow the \
    involute within a tolerance"⟩,
  ⟨``LeanKernel.Gear.cut, roundsWhy "rounds a number to about twenty places"⟩,
  ⟨``LeanKernel.Gear.root, roundsWhy "gives a square root to about eighteen places"⟩,
  ⟨``LeanKernel.Gear.quarterTurn, roundsWhy "gives a quarter of a turn to about thirty places"⟩,
  ⟨``LeanKernel.Brep.make, "builds the boundary of a solid, in floating point where exact \
    arithmetic does not reach, and leancad reports what is made from that boundary as exact even \
    when the boundary is approximate"⟩,
  ⟨``LeanKernel.meetings, readsWhy "tells which solids overlap"⟩,
  ⟨``LeanKernel.overlapsOf, readsWhy "tells which solids overlap"⟩,
  ⟨``LeanKernel.Bodies.meetings, readsWhy "tells which bodies overlap"⟩,
  ⟨``LeanKernel.Bodies.overlaps, readsWhy "tells which bodies overlap"⟩,
  ⟨``LeanKernel.Bodies.faceFrameTold, readsWhy "takes the frame of a face"⟩,
  ⟨``LeanKernel.Bodies.setback, readsWhy "sets faces back"⟩,
  ⟨`LeanKernel.Gear.spur, roundsWhy "makes teeth whose flanks follow the involute within a \
    tolerance"⟩,
  ⟨``LeanKernel.Solid.filletedOnce, givenWhy "rounds edges"⟩,
  ⟨``LeanKernel.Solid.near, givenWhy "makes the region near the faces of a solid"⟩,
  ⟨``LeanKernel.Solid.slab, givenWhy "sweeps a face along its normals"⟩,
  ⟨``LeanKernel.Solid.slab.turned, givenWhy "sweeps a face of revolution along its normals"⟩,
  ⟨``LeanKernel.Solid.slab.limit, givenWhy "cuts a swept face to between two of its sections"⟩,
  ⟨``LeanKernel.Solid.flatLoop, givenWhy "makes the solid over a loop of edges"⟩,
  ⟨``LeanKernel.Solid.Corner.piece, givenWhy "makes what is cut or filled along an edge"⟩,
  ⟨``LeanKernel.Solid.Corner.lens, givenWhy "makes what is cut or filled along an edge"⟩,
  ⟨``LeanKernel.Solid.Corner.put, givenWhy "cuts or fills along an edge"⟩,
  ⟨``LeanKernel.Solid.Corner.run, givenWhy "cuts or fills around the end of an edge"⟩,
  ⟨``LeanKernel.Solid.Corner.between, givenWhy "carries a cross-section along an edge"⟩
]

/-- What reads the boundary that a body keeps (`LeanKernel.Body`), or which decides by it. The value
that `LeanKernel.Body.of` gives such a body is not looked into (`ownMark`), so whatever takes the
boundary out of one is listed here. -/
def bodiesList : Array Weaker :=
  #[``LeanKernel.Body.boundary, ``LeanKernel.Body.measures, ``LeanKernel.Body.rec,
      ``LeanKernel.Body.recOn, ``LeanKernel.Body.casesOn].map
    (⟨·, givenWhy "takes what a body keeps beside its solid"⟩)

/-- The functions of leancad whose use makes the label approximate, each with its reason (see the
module docstring). An entry is taken off when leancad closes its gap. -/
def weakerList : Array Weaker := unmarkedList ++ readersList ++ bodiesList

/-- Functions of leancad that read a boundary or round and need no entry in `weakerList`, each with
the constants that the scan leaves out below it. Each entry has a reason why no solid of its result
depends on what these constants compute without a mark that says so:

* `LeanKernel.Body.of name s` puts the boundary of `s` beside `s`, to be worked out when it is asked
  for. The solid of the body is `s`. What takes the boundary out again is in `bodiesList`.
* The operations with copies (`LeanKernel.Solid.cutCopies`, `LeanKernel.Solid.joinCopies`,
  `LeanKernel.Solid.copied`, `LeanKernel.Solid.mirrored`, `LeanKernel.Bodies.copied`) take the
  places of the copies from `LeanKernel.Pattern.copies`, which turns by angles in degrees. Each
  place has the mark of its angle (`LeanKernel.Angle.ofDegrees`), and `LeanKernel.Copy.place` gives
  that mark to the solid that it places. Only these operations are excepted: a file that takes the
  places itself, and with them their numbers without the mark, keeps the weaker label.
* `LeanKernel.Solid.repeated` takes the places of its copies in the same way. Each shape that it
  repeats has the marks of the notes around the place where the recipe cuts it away
  (`LeanKernel.Solid.takenBy`). How a copy lies to the solid (`LeanKernel.Body.lies`), and whether
  anything is left (`LeanKernel.Body.isEmpty`), only decide whether it refuses. The same function
  for bodies (`LeanKernel.Bodies.repeated`) is in `readersList`: it leaves out the bodies that a
  copy does not meet.
* `LeanKernel.Bodies.apart` looks at the boundary of what two bodies have in common, to refuse
  bodies that overlap. It changes no solid, and marks both bodies as no more exact than that
  boundary, or than the two bodies where their boxes tell it (`LeanKernel.Body.boxMark`).
* `LeanKernel.Bodies.split` decides for each body whether the tool goes through it, by boxes where
  they tell and else by the boundaries of its two halves. It marks what it makes of a body as no
  more exact than the boundaries that it read for that, and no more exact than the tool where boxes
  tell it and the two are not far apart (`LeanKernel.Body.cutMark`, `LeanKernel.Body.boxMark`).
* `LeanKernel.Bodies.splitEach` decides by `split` alone. It gives a body another name, and hands on
  beside it what the body keeps, without looking at it.

`LeanKernel.Bodies.keep` and `LeanKernel.Bodies.without` choose whole bodies by their names and need
no entry.

What takes a frame or an axis from a boundary (`LeanKernel.Solid.faceFrame`,
`LeanKernel.Solid.faceAxis`, `LeanKernel.Solid.edgeAxis`, `LeanKernel.Solid.edgeFrame`,
`LeanKernel.Solid.drilledOn`) has no entry: nothing in the recipe says how exact its numbers are.

A function that decides something by a boundary belongs here only when it lowers the mark of each
solid that it gives by the exactness of that boundary, and one that rounds only when it marks each
solid that it gives so. The table is right for the copy of leancad
that this package was built with; with any other one the label is approximate (`kernelDiffers?`).

A mark is a note in the recipe, and a file can lose it. So every entry but the first counts only in
a term whose own code names nothing but the functions of `allowed` (`CadView.Cad.Allowed`); in any
other term the scan follows what the entry leaves out, and finds a reason there. -/
def ownMark : List (Name × List Name) :=
  [(``LeanKernel.Body.of, [``LeanKernel.Brep.make, ``LeanKernel.Brep.measure]),
    (``LeanKernel.Solid.cutCopies, [``LeanKernel.Pattern.copiesBut]),
    (``LeanKernel.Solid.joinCopies, [``LeanKernel.Pattern.copiesBut]),
    (``LeanKernel.Solid.copied, [``LeanKernel.Pattern.copiesBut]),
    (``LeanKernel.Solid.mirrored, [``LeanKernel.Pattern.copies]),
    (``LeanKernel.Bodies.copied, [``LeanKernel.Pattern.copiesBut]),
    (``LeanKernel.Solid.repeated, [``LeanKernel.Pattern.copiesBut, ``LeanKernel.Body.lies,
      ``LeanKernel.Body.isEmpty]),
    (``LeanKernel.Bodies.apart, [``LeanKernel.Body.isEmpty, ``LeanKernel.Body.boundary,
      ``LeanKernel.Body.boxMark]),
    (``LeanKernel.Bodies.split, [``LeanKernel.Body.box?, ``LeanKernel.Body.cut,
      ``LeanKernel.Body.cutMark, ``LeanKernel.Body.boundMark]),
    (``LeanKernel.Bodies.splitEach, [``LeanKernel.Body.boundary, ``LeanKernel.Body.measures])]

/-- True if a term can lose the mark for which the function `f` stands in `ownMark`, so that the
scan trusts it only beside functions of `allowed`. `LeanKernel.Body.of` gives none: its solid does
not depend on what is left out. -/
def losesMark (f : Name) : Bool := f != ``LeanKernel.Body.of

/-- True if the scan does not follow the constant `c` that the value of `f` names (`ownMark`). -/
def leftOut (f c : Name) : Bool :=
  (ownMark.lookup f).any (·.contains c)

/-- True if `c` is the name of an entry of `weakerList`. -/
def listed (c : Name) : Bool :=
  weakerList.any (·.name == c)

/-- True if the constant `c` of `env` is a floating-point number type (`Float`, `Float32`) or
its type mentions one: a function that computes in floating point, or a floating-point value. -/
def floatingPoint (env : Environment) (c : Name) : Bool :=
  let isFloat (e : Expr) : Bool := e.isConstOf ``Float || e.isConstOf ``Float32
  c == ``Float || c == ``Float32 ||
    (env.find? c).any fun ci => (ci.type.find? isFloat).isSome

/-- Why a constant that computes in floating point (`floatingPoint`) weakens the label. -/
def floatWhy : String :=
  "works in floating point, which rounds, and leancad reports what is made from it as exact"

/-- True if the hit `w` of a scan can put a rounded number or surface into a recipe without a mark.
The operations that mark the recipe that they make are not among them, and neither is a definition
whose compiled code can be other code than its value: Lean's kernel compares the recipe with the
term by their values. -/
def Weaker.unmarked (w : Weaker) : Bool :=
  w.why == floatWhy || unmarkedList.any (·.name == w.name)

/-- The reason of a constant that computes in floating point (`floatingPoint`), with the constant
`c` as its name. -/
def floatWeaker (c : Name) : Weaker :=
  ⟨c, floatWhy⟩

open Elab Term in
/-- `imported_modules% r₁ … rₙ`: the names of the modules imported where it is elaborated whose
first component is one of `r₁`, …, `rₙ`, as one string with a name on each line. -/
local elab "imported_modules% " roots:ident* : term => do
  let roots := roots.map (·.getId)
  let names := (← getEnv).header.moduleNames.filter fun m => roots.contains m.getRoot
  return toExpr ("\n".intercalate (names.map (·.toString (escape := false))).toList)

/-- The set of the modules named in `text`, a name on each line. -/
def moduleSet (text : String) : Std.HashSet Name :=
  (text.splitOn "\n").foldl (init := {}) fun s m => if m.isEmpty then s else s.insert m.toName

/-- The modules of Lean's own library (`Init`, `Std`, `Lean`, `Lake`) that this module was built
with: the code of Lean that this package trusts. A module of a project that takes one of these
first components is not among them. -/
def leanLibraryModules : Std.HashSet Name :=
  moduleSet (imported_modules% Init Std Lean Lake)

/-- The modules of leancad's kernel that this module was built with: the code of leancad that this
package trusts. A module of a project that takes the first component `LeanKernel` is not among
them. -/
def kernelModules : Std.HashSet Name :=
  moduleSet (imported_modules% LeanKernel)

/-- True if `m` is a module of Lean's own library that this package was built with
(`leanLibraryModules`), which cannot use leancad. -/
def isLeanLibrary (m : Name) : Bool :=
  leanLibraryModules.contains m

/-- True if `m` is a module of leancad's kernel that this package was built with
(`kernelModules`). -/
def isKernel (m : Name) : Bool :=
  kernelModules.contains m

/-- A digest of the declarations of the module `m` in `env`: the name and the type of each of its
constants, the value of each definition and opaque constant, and what compiled code runs in a
constant's place (`implemented_by`, `@[extern]`, `@[export]`, `@[init]`, `@[csimp]`), in the
module's order. `none` when `env` does not import `m`. -/
def moduleDigest (env : Environment) (m : Name) : Option UInt64 := do
  let i ← env.getModuleIdx? m
  let data ← env.header.moduleData[i.toNat]?
  return data.constants.foldl (init := hash m) fun h ci =>
    let h := mixHash (mixHash h (hash ci.name)) ci.type.hash
    let h := mixHash h (hash (Compiler.getImplementedBy? env ci.name,
      getExportNameFor? env ci.name, isExtern env ci.name, getInitFnNameFor? env ci.name,
      Compiler.hasCSimpAttribute env ci.name))
    match ci with
    | .defnInfo d => mixHash h d.value.hash
    | .opaqueInfo d => mixHash h d.value.hash
    | _ => h

open Elab Term in
/-- `kernel_digests%`: the digest (`moduleDigest`) of each module of leancad's kernel
(`kernelModules`) where it is elaborated, sorted by the module's name. -/
local elab "kernel_digests%" : term => do
  let env ← getEnv
  let ms := kernelModules.toArray.qsort (·.toString < ·.toString)
  return toExpr (ms.filterMap fun m => (moduleDigest env m).map (m, ·))

/-- The digest (`moduleDigest`) of each module of leancad's kernel that this package was built with
(`kernelModules`), sorted by the module's name: the declarations whose compiled code the programs
that link this package hold. -/
def builtKernelDigests : Array (Name × UInt64) := kernel_digests%

/-- The first module of leancad's kernel, by name, whose declarations in `env`, or the code that
runs in their place, differ from those that this package was built with (`builtKernelDigests`), or
that `env` does not import: a project can bring its own copy of leancad. Only the leancad that this
package was built with is trusted, and a process that loads leancad's library as a plugin holds its
compiled code under the same symbols (those of the package `leancad`), where Lean's interpreter runs
it for the constants of the copy, which need not compute their values. `none` when every module is
the one it was built with. -/
def kernelDiffers? (env : Environment) : Option Name :=
  builtKernelDigests.findSome? fun (m, d) => if moduleDigest env m == some d then none else some m

/-- For each constant that a module of `env` outside leancad and Lean's own library (`isKernel`,
`isLeanLibrary`) declares under a name to which Lean's table of the modules of constants
(`Environment.getModuleIdxFor?`) gives a module of leancad or of Lean's own library, the module
that declares it. Lean fills that table at import with the constants of each module and also with
the names of each module's compiled code that are not constants (a closed term, a boxed wrapper,
a specialisation), and the first module that has a name keeps it; so a module that does not import
the module whose compiled code has such a name can declare a constant under it. -/
def displacedConsts (env : Environment) : Std.HashMap Name Name := Id.run do
  let names := env.header.moduleNames
  let mut out := {}
  for h : i in [0:names.size] do
    if isKernel names[i] || isLeanLibrary names[i] then continue
    for c in (env.header.moduleData[i]?.map (·.constNames)).getD #[] do
      let some j := env.getModuleIdxFor? c | continue
      if j.toNat == i then continue
      if (names[j.toNat]?).any fun m => isKernel m || isLeanLibrary m then
        out := out.insert c names[i]
  return out

/-- What `moduleOf?` reads of one import of modules. -/
structure ImportedOwners where
  /-- The constants of the imported modules. -/
  imported : Std.HashMap Name ConstantInfo
  /-- The constants of the import that a module outside leancad and Lean's own library declares
  under a name that Lean's table gives to a module of those (`displacedConsts`), computed when
  first read. -/
  displaced : Thunk (Std.HashMap Name Name)

/-- What `moduleOf?` reads of the import of an environment (`ImportedOwners`): made from the
environment when its modules are imported, so that each import has its own and a module rebuilt
and imported again in the same process is read again; `none` in an environment whose modules were
imported before the extension was registered. No module's data holds anything of it. -/
initialize importedOwnersExt : PersistentEnvExtension Unit Unit (Option ImportedOwners) ←
  registerPersistentEnvExtension {
    mkInitial := pure none
    addImportedFn := fun _ => do
      let env := (← read).env
      return some
        { imported := env.constants.map₁, displaced := Thunk.mk fun _ => displacedConsts env }
    addEntryFn := fun s _ => s
    exportEntriesFn := fun _ => #[]
  }

/-- The module that declares the constant `c` of `env`, or `none` when no imported module declares
it (a constant of the module being elaborated, or a name that is no constant). Lean's table of the
modules of constants (`Environment.getModuleIdxFor?`) also gives a module to each name of an
imported module's compiled code that is not a constant, and the file, or another module, can
declare a constant under such a name: a constant of the file is then given `none`, and one that a
module outside leancad and Lean's own library declares is given that module (`displacedConsts`),
never one of leancad or of Lean's own library. Read from the import (`importedOwnersExt`), or, in
an environment that has none, computed from `env` at each call. -/
def moduleOf? (env : Environment) (c : Name) : Option Name := do
  let i ← env.getModuleIdxFor? c
  let m ← env.header.moduleNames[i.toNat]?
  let (imported, displaced) := match importedOwnersExt.getState env with
    | some o => (o.imported.contains c, fun (_ : Unit) => o.displaced.get)
    | none => (env.constants.map₁.contains c, fun (_ : Unit) => displacedConsts env)
  guard imported
  if isKernel m || isLeanLibrary m then (displaced ())[c]?.getD m else m

/-- True if the constant `c` of `env` is declared by a module of leancad's kernel or of Lean's own
library (`moduleOf?`), whose code was compiled when they were built: never a constant of the
module being elaborated, nor one that another module declares under a name of the compiled code of
those modules. -/
def trustedConst (env : Environment) (c : Name) : Bool :=
  (moduleOf? env c).any fun n => isKernel n || isLeanLibrary n

/-- The first components of the modules of Mathlib and of the packages that it needs. -/
def mathlibRoots : Array Name :=
  #[`Mathlib, `Batteries, `Aesop, `Qq, `ProofWidgets, `Plausible, `ImportGraph,
    `LeanSearchClient, `Cli]

/-- True if the constant `c` of `env` is declared by an imported module for which `p` holds: the
module's own data holds `c`, since Lean's table of the modules of constants also gives a module the
names of its compiled code. -/
def declaredWhere (env : Environment) (p : Name → Bool) (c : Name) : Bool := Id.run do
  let some i := env.getModuleIdxFor? c | return false
  let some m := env.header.moduleNames[i.toNat]? | return false
  unless p m do return false
  return (env.header.moduleData[i.toNat]?).any (·.constNames.contains c)

/-- True if the constant `c` of `env` is declared by a module of Mathlib or of a package that it
needs, going by the first component of the module's name (`mathlibRoots`), which a module of a
project can take too. -/
def mathlibConst (env : Environment) (c : Name) : Bool :=
  declaredWhere env (mathlibRoots.contains ·.getRoot) c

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

/-- A reference of the process that belongs to one import: the state, in an environment, of an
extension made by `registerImportRef`; `none` only in an environment made before the extension
was registered. -/
abbrev ImportRef (α : Type) := Option (IO.Ref α)

/-- An environment extension whose state is a new reference that holds `a` in each environment
that an import makes (Lean runs the extension's initial action once for every import, also when
one process imports again), shared by every environment that grows from that import and dropped
with it. What it holds is computed from that import, and no other import reads it. -/
def registerImportRef {α : Type} (a : α) (name : Name := by exact decl_name%) :
    IO (EnvExtension (ImportRef α)) :=
  registerEnvExtension (some <$> IO.mkRef a) (name := name)

/-- The constants of the form of a `@[csimp]` lemma (`csimpForm?`) in the modules that `env`
imports, except those of leancad and of Lean's own library (`isKernel`, `isLeanLibrary`). -/
def importedForms (env : Environment) : CsimpForms := Id.run do
  let names := env.header.moduleNames
  let mut m : CsimpForms := {}
  for h : i in [0:names.size] do
    if isKernel names[i] || isLeanLibrary names[i] then continue
    for ci in (env.header.moduleData[i]?.map (·.constants)).getD #[] do
      m := m.add ci
  return m

/-- The constants of the form of a `@[csimp]` lemma in the imported modules (`importedForms`), for
one import (`registerImportRef`): collected at the first `#cad` command that needs them. -/
initialize importedFormsRef : EnvExtension (ImportRef (Option CsimpForms)) ← registerImportRef none

/-- The constants of the environment of the form of a `@[csimp]` lemma that are declared outside
leancad and Lean's own library (`CsimpForms`): those of the module being elaborated, and those of
the imported modules (`importedForms`), which are collected once for each import
(`importedFormsRef`), so that a module rebuilt and imported again in the same process is read
again. Such a lemma, whether its attribute is in force now or not, may have been in force when a
definition was compiled. -/
def csimpForms : CoreM CsimpForms := do
  let env ← getEnv
  let imported ← match importedFormsRef.getState env with
    | some ref => do
      if let some m ← ref.get then pure m
      else
        let m := importedForms env
        ref.set (some m)
        pure m
    | none => pure (importedForms env)
  return env.constants.foldStage2 (fun m _ ci => m.add ci) imported

/-- The `@[csimp]` lemmas in force in `env` that are declared outside leancad and Lean's own
library, each as the constant it replaces, the constant it puts in its place and its name, sorted
by name. -/
def foreignCsimp (env : Environment) : Array (Name × Name × Name) :=
  let all := (Compiler.CSimp.ext.getState env).map.toList.filterMap fun (c, entry) =>
    if trustedConst env entry.thmName then none else some (c, entry.toDeclName, entry.thmName)
  all.toArray.qsort (·.2.2.toString < ·.2.2.toString)

/-- The names `ns`, each once, sorted by their text. -/
def sortedNames (ns : Array Name) : Array Name :=
  let keyed := (ns.map fun n => (n.toString, n)).qsort (·.1 < ·.1)
  keyed.foldl (init := #[]) fun acc (_, n) => if acc.back? == some n then acc else acc.push n

/-- A constant that compiled code may run in the place of another: through a `@[csimp]` lemma in
force, or through a theorem of that form that may have been in force when the code was compiled. -/
structure Replacement where
  /-- The constant replaced. -/
  source : Name
  /-- The constant put in its place. -/
  target : Name
  /-- The lemma. -/
  thm : Name
  /-- The constants of the term through which the term reaches `source`, sorted
  (`sortedNames`). -/
  origins : Array Name := #[]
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

/-- The kind of code (`replacementsOf`) of a constant that only the value of a definition by
recursion names, a value that Lean does not compile. Lean gives such a definition a term of the
recursor (`List.brecOn`, `WellFounded.fix`) as its value and compiles the body that the user wrote,
through the twin that Lean makes from it (`ownTwin`): the code generator reads the twin in the place
of the definition (`Lean.Compiler.LCNF.getDeclInfo?`). The value of a `casesOn` or a sparse
`casesOn` is not compiled either (`Lean.Compiler.LCNF.shouldGenerateCode`). -/
def uncompiled : Nat := 3

/-- The replacements of the constant `c` that can act on code of the kind `level` that names it:
`0` for code of leancad or of Lean's own library, which no lemma of the user's file changed; `1`
for the term, compiled now; `2` for a definition outside leancad and Lean's own library, compiled
before. Each kind gets the `@[csimp]` lemma in force for `c` when it is declared outside leancad
and Lean's own library; for kind `0` only so that its axioms are judged, and not one of Mathlib,
which has such lemmas for the recursors of Lean's own types: no code of kind `0` runs by it. Kind
`2` also gets every theorem of that form in `forms`, which may have been in force when the
definition was compiled. Kind `3` (`uncompiled`) gets none: the compiler puts lemmas to use only in
what it compiles. The origins are left empty (`scan` fills them). -/
def replacementsOf (env : Environment) (forms : CsimpForms) (c : Name) (level : Nat) :
    Array Replacement := Id.run do
  if level == uncompiled then return #[]
  let mut out := #[]
  if let some entry := (Compiler.CSimp.ext.getState env).map.find? c then
    unless trustedConst env entry.thmName || (level == 0 && mathlibConst env entry.thmName) do
      out := out.push
        { source := c, target := entry.toDeclName, thm := entry.thmName
          inForce := true, byTerm := level == 1, byDefinition := level ≥ 2 }
  if level ≥ 2 then
    for (thm, target) in forms.getD c #[] do
      unless out.any (·.thm == thm) do
        out := out.push
          { source := c, target := target, thm := thm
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

/-- The name `n` as the user wrote it: a private name without the prefix that Lean gives it, and a
name that a macro made without its macro scopes. -/
def userName (n : Name) : Name :=
  ((privateToUserName? n).getD n).eraseMacroScopes

/-- True if the type `t`, under its parameters, is a universe or `NonemptyType`: a constant of such
a type stands for a type, which compiled code erases, so no code runs it. -/
def typeOfTypes (t : Expr) : Bool :=
  let b := t.getForallBody
  b.isSort || b.getAppFn.isConstOf ``NonemptyType

/-- True if the type `t`, under its parameters, is `{x // x = v}`: its own proof fixes the value of
the first part of a constant of that type to `v` in Lean's logic. -/
def fixesValue (t : Expr) : Bool :=
  match t.getForallBody.app2? ``Subtype with
  | some (_, .lam _ _ b _) =>
    match b.eq? with
    | some (_, .bvar 0, v) => !v.hasLooseBVar 0
    | _ => false
  | _ => false

/-- True if the constant `c` of `env` is a `partial` definition: an opaque constant whose value is
an inhabitant of its type and whose compiled code is its body, the unsafe definition beside it that
the compiler names `Compiler.mkUnsafeRecName c` (`c._unsafe_rec`, after the macro scopes of a name
that has them). Lean's logic does not give it the value that its body computes, nor any other: it
is opaque. -/
def partialDef (env : Environment) (c : Name) : Bool :=
  (env.find? c matches some (.opaqueInfo _)) && env.contains (Compiler.mkUnsafeRecName c)

/-- True if the definition `c` of `env` is compiled through a twin that Lean made from its own body:
a definition by structural or well-founded recursion or by `partial_fixpoint` (each with the
equation information that Lean keeps for it), whose twin `Compiler.mkUnsafeRecName c` is the
definition with the safety `partial` that Lean adds for its compiled code, the same body with each
recursive call made a call of the twin. A twin of any other kind is a declaration of the file or of
a module, which the compiler runs in the place of `c` all the same (`compiledOther?`). -/
def ownTwin (env : Environment) (c : Name) : Bool :=
  (env.find? c matches some (.defnInfo _)) &&
    (match env.find? (Compiler.mkUnsafeRecName c) with
      | some (.defnInfo d) => d.safety == .partial
      | _ => false) &&
    ((Elab.Structural.eqnInfoExt.find? env c).isSome || (Elab.WF.eqnInfoExt.find? env c).isSome ||
      (Elab.PartialFixpoint.eqnInfoExt.find? env c).isSome)

/-- The constructor index that Lean generates for an inductive type, with the compiled code that it
gives the index (`generatedCtorIdx?`). -/
structure CtorIdxCode where
  /-- The universe parameters of both, those of the type. -/
  levelParams : List Name
  /-- The type of both: the parameters and indices of the type, then a value of it, to `Nat`. -/
  type : Expr
  /-- The value of the index `T.ctorIdx`: the value taken apart (`T.casesOn`), with the index of
  each constructor as its alternative. -/
  value : Expr
  /-- The value of its compiled code `T.ctorIdx._impl`: the tag of the value's object
  (`getObjTagNat`). -/
  impl : Expr

open Meta in
/-- The constructor index `T.ctorIdx` and its compiled code `T.ctorIdx._impl` that Lean generates
for the inductive type `ind` of the environment, built the way the generator of the pinned toolchain
builds them (`Lean.mkCtorIdx` and the function beside it that makes `_impl`, in
`Lean.Meta.Constructions.CtorIdx`), step for step, so that the declarations can be compared with
them term for term. Lean makes the compiled code only for a type that is not `unsafe`, eliminates
into `Type`, has more than one constructor and is none of the types with a representation of their
own in the runtime (`Lean.Compiler.LCNF.isRuntimeBuiltinType`): for those the tag of a value's
object is the index of its constructor. `none` for every other type, and when the construction
fails. -/
def generatedCtorIdx? (ind : Name) : MetaM (Option CtorIdxCode) := do
  let some (.inductInfo info) := (← getEnv).find? ind | return none
  if info.isUnsafe || info.numCtors ≤ 1 || Compiler.LCNF.isRuntimeBuiltinType ind then
    return none
  try
    if ← isPropFormerType info.type then return none
    let casesOnName := mkCasesOnName ind
    let some casesOnInfo := (← getEnv).find? casesOnName | return none
    unless casesOnInfo.levelParams.length > info.levelParams.length do return none
    let us := info.levelParams.map mkLevelParam
    forallBoundedTelescope info.type (info.numParams + info.numIndices) fun xs _ =>
      withImplicitBinderInfos xs do
        let params : Array Expr := xs[:info.numParams]
        let indices : Array Expr := xs[info.numParams:]
        let indType := mkAppN (mkConst ind us) xs
        let natType := mkConst ``Nat
        let type ← mkForallFVars xs (← mkArrow indType natType)
        let value ← withLocalDeclD `x indType fun x => do
          let motive ← mkLambdaFVars (indices.push x) natType
          let mut v := mkConst casesOnName (Level.one :: us)
          v := mkAppN v params
          v := mkApp v motive
          v := mkAppN v indices
          v := mkApp v x
          for c in info.ctors do
            let cInfo ← getConstInfoCtor c
            let cType ← instantiateForall cInfo.type params
            let alt ← forallBoundedTelescope cType cInfo.numFields fun ys _ =>
              mkLambdaFVars ys (mkRawNatLit cInfo.cidx)
            v := mkApp v alt
          mkLambdaFVars (xs.push x) v
        let impl ← forallTelescope type fun args _ => do
          let discr := args[args.size - 1]!
          let discrType ← inferType discr
          mkLambdaFVars args
            (mkApp2 (mkConst ``getObjTagNat [← getLevel discrType]) discrType discr)
        return some { levelParams := info.levelParams, type, value, impl }
  catch _ => return none

/-- The number of times that the module being elaborated set the `implemented_by` of its
declaration `c`: Lean keeps, for that module, each declaration whose attribute was set, once for
each time, while an imported module keeps only the last value of each. -/
def implementedBySets (env : Environment) (c : Name) : Nat :=
  ((Compiler.implementedByAttr.ext.getState env).1.filter (· == c)).length

/-- What `#cad` knows of a constant named `T.ctorIdx` and the compiled code that its
`implemented_by` names (`ctorIdxKind`). -/
inductive CtorIdxKind where
  /-- Not the constructor index and compiled code that Lean generates for `T`. -/
  | other
  /-- The constructor index and compiled code that Lean generates for `T`, declared in the module
  being elaborated, which set the `implemented_by` of the index once. -/
  | own
  /-- The content that Lean generates for `T`, but declared in an imported module, which keeps only
  the last value of the `implemented_by` of the index, or with that attribute set more than once
  in the module being elaborated: code compiled while it named other code ran that code. -/
  | unverified
  deriving BEq, Inhabited

/-- What `#cad` knows of the constant `c` (`CtorIdxKind`). The pair is recognized by its content,
not by its names alone or by who declared it: `c` is named `T.ctorIdx` for an inductive type `T`
of the environment, its `implemented_by` names `T.ctorIdx._impl`, and `c` (safe) and that
definition (`unsafe`) are, in their universe parameters, types and values, exactly what the
generator makes for `T` (`generatedCtorIdx?`). The two values decide; the compares of safety,
universe parameters and types are a second guard. The code that Lean compiles from that value of
`T.ctorIdx._impl` reads the tag of the value's object, which for such a type is the index of its
constructor, the value of `c` in Lean's logic; so a pair with that content is right whoever
declared it. The recognition looks at the content and at the `implemented_by` of `c`, and at
nothing else: every other attribute of either declaration that gives it other compiled code (an
`export`, an `extern`, an `implemented_by` on the code, a twin) is judged as for any constant
(`compiledOther?`) and weakens the label by itself. It is `own` when, besides, `c` is declared in
the module being elaborated and that module set its `implemented_by` once (`implementedBySets`):
every code compiled there that calls `c` ran that definition or the value of `c`. An attribute set
more than once, or one of an imported module, which keeps only its last value, leaves open what
code compiled in between ran (`unverified`). -/
def ctorIdxKind (c : Name) : MetaM CtorIdxKind := do
  let .str ind "ctorIdx" := c | return .other
  let env ← getEnv
  let impl := Name.mkStr c "_impl"
  unless Compiler.getImplementedBy? env c == some impl do return .other
  let (some (.defnInfo d), some (.defnInfo i)) := (env.find? c, env.find? impl) | return .other
  let some g ← generatedCtorIdx? ind | return .other
  unless d.safety == .safe && i.safety == .unsafe && d.levelParams == g.levelParams &&
      i.levelParams == g.levelParams && d.type == g.type && i.type == g.type &&
      d.value == g.value && i.value == g.impl do
    return .other
  if (env.getModuleIdxFor? c).isNone && implementedBySets env c == 1 then return .own
  return .unverified

/-- True if `c` is `T.ctorIdx._impl` with the content that Lean generates for the compiled code
of the constructor index `T.ctorIdx` (`ctorIdxKind` of the index is not `other`). Its value reads
the tag of an object with `getObjTagNat`, an opaque constant of Lean's own library that is
accepted there and only there: the scan does not follow that value, while it follows everything
else that running `c` can run (`runs`). `c` is unsafe, so code reaches it only through an
`implemented_by` that names it, and each such attribute weakens the label except the one of an
index that is `own` (`compiledOther?`). -/
def generatedCtorIdxCode (c : Name) : MetaM Bool := do
  let .str idx "_impl" := c | return false
  return (← ctorIdxKind idx) != .other

/-- The first components of the modules of Lean's toolchain outside the library that `#cad` reads
as Lean's own (`Init`, `Std`, `Lean`): Lake and the programs beside it. A process that runs Lean
holds the compiled code of some of them without importing them: Lake gives the worker of a file of
a Lake project Lake's own library as a plugin, and that library holds Lake's code and the exporter
of declarations (`LeanExport`); the app's engine library links that library, and the app's
programs link the exporter. -/
def toolchainRoots : Array Name := #[`Lake, `LakeMain, `LeanExport, `LeanIR, `LeanChecker, `Leanc]

/-- The packages whose compiled code the app's programs hold, each under symbols that begin with the
package's prefix (`mkPackageSymbolPrefix`: `lp_`, the package's name mangled, and `_`): the app's
own (`ideil`), the libraries that it links (`leantex`, `pilean`), this library (`cadview`) and
leancad (`leancad`). A module of a project in a package of that name, or of a copy of such a package
that a project requires, is compiled under the same symbols, and a module of a package whose name
begins with one of these and `_` or a character that is written as `_x`, `_u` or `_U` can be
compiled under one of them (`appPackageOf?`). leancad's kernel itself is trusted, and a copy of it
other than the one this package was built with is found by its declarations and the code that runs
in their place (`kernelDiffers?`). A test reads the symbols of the app's programs and of the
libraries they load, and fails on a symbol of a package that begins with none of these prefixes and
on a name that a file can declare and that this rule does not cover. -/
def appPackages : Array PkgId := #["ideil", "leantex", "pilean", "cadview", "leancad"]

/-- True if the mangled name of a constant can begin as `rest` does (`Name.mangle`). The first
component of a name begins with a letter, with a digit (`00` among them, which Lean puts before a
component that would be read otherwise), or with an `_` that stands for the character `_` (written
`__`) or for one that is no letter or digit (`_x`, `_u` or `_U` and its code). -/
def beginsName (rest : String) : Bool :=
  match rest.toList with
  | '_' :: c :: _ => ['_', 'x', 'u', 'U'].contains c
  | _ => true

/-- The package of the app's programs (`appPackages`) under whose symbols the symbol `stem` can be:
it begins with the prefix of the package (`mkPackageSymbolPrefix`), and what follows can be a
constant's name (`beginsName`). The result is `none` when there is no such package. A symbol does
not show where the name of its package ends: Lean writes it as `lp_`, the package's name mangled
(every `_` doubled, a character other than a letter or a digit written as `_x`, `_u` or `_U` and its
code), `_`, and the constant's name mangled, and a first component of the name that begins with `_`
adds one more. So `_foo` in the package `cadview` and `foo` in the package `cadview_` have the same
symbol, `lp_cadview___foo`. A symbol that a constant of any package shares with a constant of a
package `p` of the list begins with the prefix of `p`, as every symbol of `p` does; so the question
is decided by the symbol's text, whatever package the constant is compiled in. A package whose
symbols can be symbols of `p` (`cadview_`, `cadview-tools`) gets the answer `p`. The symbols of
`leancad_proofs` begin with `lp_leancad__proofs_`, and no name begins with `_p` when it is mangled,
so no symbol of `leancad` is one of them, and they get the answer `none`. -/
def appPackageOf? (stem : String) : Option PkgId :=
  appPackages.find? fun p =>
    let begin_ := mkPackageSymbolPrefix (some p)
    stem.startsWith begin_ && beginsName (stem.drop begin_.length).toString

/-- The first components that the name `n` carries: its own, that of the name the user wrote
(`userName`), that of the module of a private name, and, for a name with macro scopes, those of
the name without them and of the modules that the scopes name. -/
def nameRoots (n : Name) : Array Name :=
  let priv := match n.components with
    | .str .anonymous "_private" :: m :: _ => #[m]
    | _ => #[]
  let scopes := if n.hasMacroScopes then
      let v := extractMacroScopes n
      #[v.name.getRoot, v.ctx.getRoot, v.imported.getRoot]
    else #[]
  #[n.getRoot, (userName n).getRoot] ++ priv ++ scopes

/-- What compiled code can find under the symbol `stem` (`getSymbolStem`) of a constant named `n`,
as a phrase, when that is code of a module that the file need not import. For a symbol of a package
(`lp_`): the code of a package of the app's programs whose prefix it begins with
(`appPackageOf?`). For a symbol without a package (`l_`, with which no symbol of a package
begins): the code of a module of Lean's toolchain outside its library whose first component `n`
carries (`toolchainRoots`, `nameRoots`); Lean's mangling of a name without a package has an
inverse (`Name.demangle`), so only a constant of that very name has that symbol. Lean's interpreter
looks for the code of a constant by its symbol in the whole process, whichever module declared the
constant, and runs the code that it finds there in the constant's place. `none` when no such code
exists. -/
def codeUnder? (stem : String) (n : Name) : Option String :=
  if stem.startsWith "lp_" then
    (appPackageOf? stem).map fun p =>
      s!"the code of the package {p}, which the app's programs link and whose symbols begin with \
        {mkPackageSymbolPrefix (some p)}"
  else
    (nameRoots n).findSome? fun r =>
      if toolchainRoots.contains r then
        some s!"the code of {r}, a part of Lean's toolchain that the file need not import"
      else none

/-- The reason why compiled code can run other code under the symbol of the constant `c` of
`env` (`codeUnder?`), or `none`. The symbol is the one Lean gives `c` (`getSymbolStem`), with
the package of the module that Lean's table of the modules of constants
(`Environment.getModuleIdxFor?`) gives `c`, else that of the module being elaborated. The table
can give a constant of the file, or of another module, the module whose compiled code has a name of
the same form (`moduleOf?`); the symbol follows the table, so this does too. -/
def heldUnder? (env : Environment) (c : Name) : Option Weaker :=
  let stem := getSymbolStem env c
  (codeUnder? stem c).map fun what =>
    ⟨c, s!"is compiled under the symbol {stem}, under which a process can hold \
      {what}, so compiled code can run that code in its place, which need not compute its value"⟩

/-- The reason why the compiled code of `c`, a constant outside leancad and Lean's own library,
need not compute its value: its `export` (compiled code runs whatever code the process holds under
the symbol that it names, such as a function of Lean's own library), the function that its
`implemented_by` names, its `extern`, the body of a `partial` definition (`partialDef`), the
initialization that gives it its compiled value when its module is imported (`@[init]`,
`initialize`, `builtin_initialize`), a twin `Compiler.mkUnsafeRecName c` that Lean did not make
from its body (`ownTwin`), whose value the compiler runs in the place of `c`, that it is an
opaque constant, to which Lean's logic gives its type and no value, while compiled code runs the
value it was declared with, or, when it has none of these, other code that a process can hold under
the symbol of `c` itself (`heldUnder?`). Two kinds of opaque constant are not counted as opaque,
each for its reason: one whose type is a type of types (`typeOfTypes`), as no code runs it, and one
whose type fixes the value it stands for (`fixesValue`), as Lean's logic then gives it that value.
For a constructor
index that Lean generates (`index`, `ctorIdxKind`), its `implemented_by`, Lean's own code that
computes its value, is not counted when the index is `own`, and has a reason of its own when it is
`unverified`; its other attributes, and those of its compiled code, are counted as for any
constant. `none` when it has none of them. -/
def compiledOther? (env : Environment) (c : Name) (index : CtorIdxKind := .other) :
    Option Weaker :=
  if index == .unverified then
    some ⟨c, "is the constructor index that Lean generates for its type, but its \
      implemented_by was set more than once in the file, or it is declared in an imported \
      module, which keeps only the last value of that attribute, so code compiled while the \
      attribute named other code need not compute its value"⟩
  else if let some s := getExportNameFor? env c then
    some ⟨c, s!"is exported under the symbol {s.toString (escape := false)} (export), and \
      compiled code runs whatever code the process holds under that symbol, so the code that runs \
      need not compute its value"⟩
  else if let some impl := (Compiler.getImplementedBy? env c).filter fun _ => index != .own then
    some ⟨c, s!"is run as {userName impl} in compiled code (implemented_by), so the code that runs \
      need not compute its value"⟩
  else if isExtern env c then
    some ⟨c, "is run as external code in compiled code (extern), so the code that runs need not \
      compute its value"⟩
  else if partialDef env c then
    some ⟨c, "is a partial definition, whose compiled code runs its body, and that body is not \
      its value in Lean's logic, so the code that runs need not compute its value"⟩
  else if (getInitFnNameFor? env c).isSome then
    some ⟨c, "is given its compiled value by an initialization when its module is imported (init, \
      initialize), so the code that runs need not compute its value"⟩
  else if env.contains (Compiler.mkUnsafeRecName c) && !ownTwin env c then
    some ⟨c, s!"is compiled from {userName (Compiler.mkUnsafeRecName c)}, a declaration that the \
      compiler runs in its place and that is not its value in Lean's logic, so the code that runs \
      need not compute its value"⟩
  else match env.find? c with
    | some (.opaqueInfo d) =>
      if typeOfTypes d.type || fixesValue d.type then heldUnder? env c
      else some ⟨c, "is an opaque constant, to which Lean's logic gives its type and no value, \
        while compiled code runs the value it was declared with, so the code that runs need not \
        compute a value that the term has in Lean's logic"⟩
    | _ => heldUnder? env c

/-- The beginnings of the components that Lean's compiler gives to the names of the code that it
makes for a definition `d`, each name made by adding components to `d` or to the name of
another function: a closed term taken out of the code (`d._closed_N`), a function lifted out of
it (`d._lam_N`, `d._elam_N`), a copy with fewer parameters (`d._redArg`), a wrapper that takes
its arguments boxed (`d._boxed`, `d._boxed_const_N`), a specialisation of a function `f` for
the code of `d` (`f._at_.d.spec_N`), and a join point (`_jp`); and those of the forms that the
compiler of earlier versions of Lean gave (`_lambda`, `_elambda`, `_cstage`, `_spec`,
`_rarg`). No declaration of Lean's own library or of leancad has such a component. -/
def compilerParts : Array String :=
  #["_closed", "_lam", "_elam", "_redArg", "_boxed", "_at_", "_jp", "_cstage", "_spec", "_rarg"]

/-- True if a component of the name `n` (also one of its private prefix or its macro scopes) begins
as one of `compilerParts`: a name of the form that Lean's compiler gives to the code that it makes
for a definition. -/
def compilerNamed (n : Name) : Bool :=
  n.components.any fun
    | .str _ s => compilerParts.any fun p => s.startsWith p
    | _ => false

/-- The declarations of the modules that `env` imports, except those of leancad and of Lean's own
library (`isKernel`, `isLeanLibrary`), whose names are `compilerNamed`, sorted by name. -/
def importedCompilerNamed (env : Environment) : Array Name := Id.run do
  let names := env.header.moduleNames
  let mut out := #[]
  for h : i in [0:names.size] do
    if isKernel names[i] || isLeanLibrary names[i] then continue
    for c in (env.header.moduleData[i]?.map (·.constNames)).getD #[] do
      if compilerNamed c then out := out.push c
  return sortedNames out

/-- The declarations of the imported modules whose names are `compilerNamed`
(`importedCompilerNamed`), for one import (`registerImportRef`): collected at the first `#cad`
command that needs them. -/
initialize importedCompilerNamedRef : EnvExtension (ImportRef (Option (Array Name))) ←
  registerImportRef none

/-- The declarations of the environment outside leancad and Lean's own library whose names are of
the form that Lean's compiler gives to the code that it makes for a definition (`compilerNamed`):
those of the imported modules, sorted by name (`importedCompilerNamed`, collected once for each
import, `importedCompilerNamedRef`), then those of the module being elaborated, sorted by name.
Compiled code is kept by name, and the code of a declaration under such a name stands where the
compiler looks for the code that it made, for a definition that the term need not name; so `#cad`
evaluates no term while the environment holds one. -/
def compilerNamedDecls : CoreM (Array Name) := do
  let env ← getEnv
  let imported ← match importedCompilerNamedRef.getState env with
    | some ref => do
      if let some m ← ref.get then pure m
      else
        let m := importedCompilerNamed env
        ref.set (some m)
        pure m
    | none => pure (importedCompilerNamed env)
  let here := env.constants.foldStage2 (fun acc c _ => if compilerNamed c then acc.push c else acc)
    #[]
  return imported ++ sortedNames here

/-- The symbols that the `export` attributes of the declarations of the modules that `env` imports
name, except those of leancad and of Lean's own library (`isKernel`, `isLeanLibrary`), each with
its declaration, sorted by symbol. -/
def importedExports (env : Environment) : Array (String × Name) := Id.run do
  let names := env.header.moduleNames
  let mut out := #[]
  for h : i in [0:names.size] do
    if isKernel names[i] || isLeanLibrary names[i] then continue
    for (c, s) in exportAttr.ext.getModuleEntries env i do
      out := out.push (s.toString (escape := false), c)
  return out.qsort fun a b => a.1 < b.1

/-- The symbols of `export` attributes of the imported modules (`importedExports`), for one import
(`registerImportRef`): collected at the first `#cad` command that needs them. -/
initialize importedExportsRef : EnvExtension (ImportRef (Option (Array (String × Name)))) ←
  registerImportRef none

/-- The symbols that the `export` attributes of the declarations of the environment outside leancad
and Lean's own library name, each with its declaration: those of the imported modules
(`importedExports`, collected once for each import, `importedExportsRef`), then those of the module
being elaborated, sorted by symbol. Compiled code finds the code of a constant by its symbol, so a
declaration exported under the symbol of another constant can stand where that constant's code is
looked for (`exportedOver`). -/
def foreignExports : CoreM (Array (String × Name)) := do
  let env ← getEnv
  let imported ← match importedExportsRef.getState env with
    | some ref => do
      if let some m ← ref.get then pure m
      else
        let m := importedExports env
        ref.set (some m)
        pure m
    | none => pure (importedExports env)
  let here := (exportAttr.ext.getState env).2.foldl
    (fun acc c s => acc.push (s.toString (escape := false), c)) #[]
  return imported ++ here.qsort fun a b => a.1 < b.1

/-- The names of the constants outside leancad and Lean's own library that a scan of this process
saw compiled under a symbol of other code: exported (`getExportNameFor?`), under a symbol that
another declaration is exported under (`exportedOver`), or under a symbol under which the process
can hold code of a module that the file need not import (`heldUnder?`). Lean's interpreter keeps,
for the whole process, the code that it found for a constant under its symbol, by the constant's
name, and runs that code for every later constant of the same name, also once the attribute is gone
or the constant is compiled under another symbol (after an edit of the file, in another document of
the same process, of another package). An `initialize` runs once in a process, also when the
process imports again, so the set lasts as long as the process; it is never emptied. -/
initialize otherCodeNames : IO.Ref NameSet ← IO.mkRef {}

/-- The declaration among `exports` (`foreignExports`), other than `c` itself, that is exported
under a symbol of the code of the constant `c`: the symbol that Lean gives that code
(`getSymbolStem`), the one of its boxed form (`mkMangledBoxedName`) or the one of its
initialization. Compiled code that looks for the code of `c` by its symbol can find that
declaration's code instead. The check uses the supplied export table only. It cannot identify
all generated helpers or code from libraries that a process retains. -/
def exportedOver (env : Environment) (exports : Std.HashMap String Name) (c : Name) :
    Option Name :=
  let stem := getSymbolStem env c
  #[stem, mkMangledBoxedName stem, "_init_" ++ stem].findSome? fun s =>
    (exports[s]?).filter (· != c)

/-- The constants that running `c` can run: those of its value (a definition or an opaque
constant), given as `value`, the function that its `implemented_by` names, the function that the
compiler puts in its place through a `@[csimp]` lemma in force (`Compiler.CSimp.ext`), unless `c` is
named only by a value that is not compiled (`compiled` is false), and the body of a `partial`
definition or any other twin that the compiler runs in the place of `c`
(`Compiler.mkUnsafeRecName c`). When `c` is itself such a twin, it is also the constant whose twin
it is: the code generator calls that one for each call of the twin, so what replaces it runs too. In
a `mutual` block the twins name only each other. Theorems, axioms, inductive types and constructors
give none. -/
def runs (env : Environment) (c : Name) (value : Array Name := valueConsts env c)
    (compiled : Bool := true) : Array Name :=
  let impl := (Compiler.getImplementedBy? env c).toArray
  let csimp := if compiled then
      (((Compiler.CSimp.ext.getState env).map.find? c).map (·.toDeclName)).toArray
    else #[]
  let twin := Compiler.mkUnsafeRecName c
  let body := if env.contains twin then #[twin] else #[]
  value ++ impl ++ csimp ++ body ++ (Compiler.isUnsafeRecName? c).toArray

/-- The types of the parameters of the function type `t`. -/
def paramTypes : Expr → List Expr
  | .forallE _ d b _ => d :: paramTypes b
  | _ => []

/-- True if `c` is a function of leancad that takes a box from its caller and makes a solid with it:
a constant of leancad's kernel (`isKernel`), not a theorem, with a parameter whose type mentions
`LeanKernel.Box` and a result whose type mentions `LeanKernel.Solid`. At the pinned leancad these
are `LeanKernel.Solid.prim` and `LeanKernel.Solid.mapped` (with the helpers of `mapped`). leancad
trusts such a box: it measures the part by it and does not check that it holds the part. -/
def takesBox (env : Environment) (c : Name) : Bool :=
  (moduleOf? env c).any isKernel &&
    match env.find? c with
    | none | some (.thmInfo _) => false
    | some ci =>
      let mentions (n : Name) (t : Expr) : Bool := (t.find? (·.isConstOf n)).isSome
      (paramTypes ci.type).any (mentions ``LeanKernel.Box) &&
        mentions ``LeanKernel.Solid ci.type.getForallBody

/-- True if `c` is a definition that Lean makes to take a value apart: the matcher of a `match`
(`Lean.Meta.isMatcherCore`), a `casesOn` or a sparse `casesOn` (`Lean.isCasesOnLike`), each
known by the tag that Lean gives it when it makes it, not by its name. Such a definition hands the
alternatives it is given the values it takes apart, their fields, those values rebuilt from their
own fields, or, for a family indexed by a solid, the index that the type of a constructor fixes,
which is the solid taken apart unless a proof is false (a term that rests on a false proof is
judged by its axioms, not here). So it gives no part a box that those values did not hold: its
value names `LeanKernel.Solid.prim` where a pattern names a constructor in a field or names the
whole value, but a new box can come only through an alternative, which is code of the definition
that uses the match and is looked into there. -/
def madeForMatch (env : Environment) (c : Name) : Bool :=
  Meta.isMatcherCore env c || isCasesOnLike env c

/-- A kind of surface of leancad, with what `#cad` knows of a surface of that kind that a term gives
by hand (`surfaceKinds`). -/
structure SurfaceKind where
  /-- The constructor of `LeanKernel.Surf`. -/
  name : Name
  /-- What leancad takes for granted of such a surface, as the end of a sentence that starts with
  "leancad"; `none` for a kind whose surfaces keep the label when a term gives them by hand. -/
  why? : Option String := none
  /-- True when a function of leancad that puts the numbers it is given into a surface of this kind,
  and gives the solid, is taken to give the surface by hand too. -/
  carried : Bool := false

/-- The kinds of surface of leancad, in the order of the constructors of `LeanKernel.Surf`. A term
that gives a surface by hand keeps the label only for a kind without a reason here. Two questions
decide: does leancad check all the numbers of such a surface, and does it measure every part of
one right, however the solid cuts it?

The first is answered from `LeanKernel.Surf.proper` at the pinned leancad, read constructor by
constructor beside what the constructor's own text asks for:

* `plane` to `plate` and `saddle`: it checks everything that the text asks for, for an `egg` that
  the semi-axes are perpendicular to each other, and for a `husk` and a `plate` also which one is
  the longer and how far the offset reaches;
* `eave` and `bead`: the text asks for axes that are perpendicular to each other, the longer
  semi-axis first, and for a `bead` a radius that ends before the normals of the ellipse meet; it
  checks only that the semi-axes span a plane and that the third axis is not zero;
* `spun` and `lathe`: a conic passes when a point of it off the axis has a gradient, and nearly any
  cubic does, so the curve that is turned can still be a pair of lines, one with a cusp, or one that
  crosses the axis.

The second is answered from leancad's measures beside volumes and areas from numerical integration:

* `plane` to `torus` were measured right wherever the two were compared;
* `quad`: each of the two sheets of a hyperboloid is measured by itself, but two caps of one
  ellipsoid beside other material are not. leancad's own `quadric` makes the same surface from the
  same numbers, so a reason here would not keep such a value from the label;
* `tube`, `trough` and `wall` were too, but the two were not compared for every way to cut one
  whose axes are not perpendicular, which a surface given by hand can have, and so can those of
  `Solid.parabolic`, `Solid.extrudePath` and `Solid.cubicWall`;
* `horn`: the two parts of a cone on both sides of its apex are not measured apart;
* `egg`: a whole ellipsoid and one half of it, cut through its centre, were measured right, and two
  caps of one were refused; the two were not compared for every way to cut one;
* `husk`, `plate` and `saddle`: the two were not compared for every way to cut one either. leancad
  can also count separate patches of a saddle as one (`CadView.Cad.Inexact.saddle`).

leancad's own constructors make a `horn` and a `saddle` only in functions of `weakerList`. A reason
is taken off when both questions are answered with yes. -/
def surfaceKinds : Array SurfaceKind := #[
  { name := ``LeanKernel.Surf.plane },
  { name := ``LeanKernel.Surf.sphere },
  { name := ``LeanKernel.Surf.cyl },
  { name := ``LeanKernel.Surf.cone },
  { name := ``LeanKernel.Surf.torus },
  { name := ``LeanKernel.Surf.quad },
  { name := ``LeanKernel.Surf.tube,
    why? := "is not known to measure an elliptic cylinder right however it is cut" },
  { name := ``LeanKernel.Surf.trough,
    why? := "is not known to measure a parabolic cylinder right however it is cut" },
  { name := ``LeanKernel.Surf.wall,
    why? := "is not known to measure a cubic cylinder right however it is cut" },
  { name := ``LeanKernel.Surf.horn,
    why? := "measures a face of an oblique cone without checking that it lies on one side of the \
      apex" },
  { name := ``LeanKernel.Surf.egg, carried := true,
    why? := "is not known to measure an ellipsoid right however it is cut" },
  { name := ``LeanKernel.Surf.husk, carried := true,
    why? := "is not known to measure a parallel of an ellipse right however it is cut" },
  { name := ``LeanKernel.Surf.plate, carried := true,
    why? := "is not known to measure a parallel of an elliptic plate right however it is cut" },
  { name := ``LeanKernel.Surf.eave, carried := true,
    why? := "does not check the axes of a slope round an ellipse" },
  { name := ``LeanKernel.Surf.bead, carried := true,
    why? := "does not check the axes and the radius of a round along an ellipse" },
  { name := ``LeanKernel.Surf.spun, carried := true,
    why? := "does not check that the numbers of a turned conic describe a smooth surface on one \
      side of its axis" },
  { name := ``LeanKernel.Surf.lathe, carried := true,
    why? := "does not check that the numbers of a turned cubic describe a smooth surface on one \
      side of its axis" },
  { name := ``LeanKernel.Surf.saddle,
    why? := "is not known to measure a saddle right however it is cut" }
]

-- Every constructor of `LeanKernel.Surf` has its entry, in the same order: this module does not
-- build with a leancad that has another kind of surface.
run_cmd do
  let some (.inductInfo surf) := (← getEnv).find? ``LeanKernel.Surf
    | throwError "LeanKernel.Surf is no inductive type"
  unless surf.ctors.toArray == surfaceKinds.map (·.name) do
    throwError "surfaceKinds must list the constructors of LeanKernel.Surf in their order, \
      {surf.ctors}. A new kind has a reason unless leancad checks all its numbers and measures \
      every part of such a surface right."

/-- What leancad takes for granted of a surface given by hand whose constructor is `c`
(`SurfaceKind.why?`); `none` for a kind that keeps the label, and for any other constant. -/
def handSurface? (c : Name) : Option String :=
  (surfaceKinds.find? (·.name == c)).bind (·.why?)

/-- True if `c` is a function of leancad through which a term gives a surface by hand without naming
its constructor: a constant of leancad's kernel (`isKernel`), not one of `weakerList`, which has
its own reason, that either

* gives its caller a surface (`LeanKernel.Surf` in its result, which is no comparison of two) and
  names the constructor of a kind with a reason (`handSurface?`), itself or through other functions
  of leancad, as `LeanKernel.Surf.placed` and `LeanKernel.Surf.turned` do; or
* gives a solid and names itself the constructor of a kind that is marked for it
  (`SurfaceKind.carried`), as `LeanKernel.Solid.slidEgg` does, which puts the semi-axes that it is
  given into an ellipsoid.

leancad's other functions that give a solid reach such a surface only with numbers that leancad
computed or that the solid they are given already had. -/
def makesSurface (env : Environment) (c : Name) : Bool := Id.run do
  let kernel (k : Name) : Bool := (moduleOf? env k).any isKernel
  let some ci := env.find? c | return false
  if !kernel c || listed c || ci matches .thmInfo _ then return false
  let result := ci.type.getForallBody
  let mentions (n : Name) : Bool := (result.find? (·.isConstOf n)).isSome
  let own := runs env c
  if mentions ``LeanKernel.Solid then
    return own.any fun k => surfaceKinds.any fun s => s.name == k && s.carried
  if !mentions ``LeanKernel.Surf || mentions ``Decidable || mentions ``DecidableEq then return false
  let mut seen : Std.HashSet Name := {}
  let mut todo := own
  while h : 0 < todo.size do
    let k := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains k then continue
    seen := seen.insert k
    if (handSurface? k).isSome then return true
    if kernel k && !madeForMatch env k then todo := todo ++ runs env k
  return false

/-- True if a term that names the constant `c` outside the parts that compiled code erases gives the
recipe a surface by hand for which it loses the label: `c` is the constructor of a kind with a
reason (`handSurface?`) or a function of leancad that gives such a surface (`makesSurface`). -/
def givesSurface (env : Environment) (c : Name) : Bool :=
  (handSurface? c).isSome || makesSurface env c

/-- True if `a` is the box `none`, written as such. -/
def noBox (a : Expr) : Bool :=
  a.consumeMData.isAppOfArity ``Option.none 1

/-- True if `a` is a closed term with no universe parameters: one that can be evaluated alone. -/
def closedTerm (a : Expr) : Bool :=
  !a.hasLooseBVars && !a.hasFVar && !a.hasMVar && !a.hasLevelParam

/-- True if compiled code erases `e`: a proof, or a type or a function that makes types (a type
former, `Lean.Meta.isTypeFormer`). Lean's compiler erases both, so they build no part and run no
code. `false` when Lean cannot tell, so that the part is looked into. -/
def erased (e : Expr) : MetaM Bool := do
  try
    if ← Meta.isProof e then return true
    Meta.isTypeFormer e
  catch _ => return false

/-- What compiled code keeps of a term (`keptParts`). -/
structure Kept where
  /-- The constants that the term names outside the parts that compiled code erases, sorted by
  name. -/
  consts : Array Name := #[]
  /-- The functions of leancad that take a box from their caller (`takesBox`) through which the
  term gives a part of a recipe a box by hand, sorted by name. -/
  byHand : Array Name := #[]
  /-- The closed angles (`closedTerm`) of the calls of `LeanKernel.degrees` in the term, each once,
  in the order in which they were met. -/
  angles : Array Expr := #[]
  deriving Inhabited

/-- The state of `keptParts`: the parts already looked at, the constants found, and the functions
through which a box is given by hand. -/
structure KeptState where
  /-- The parts already looked at. -/
  seen : Std.HashSet Expr := {}
  /-- The constants found. -/
  consts : Std.HashSet Name := {}
  /-- The functions of leancad through which a box is given by hand. -/
  byHand : Std.HashSet Name := {}
  /-- The closed angles of the calls of `LeanKernel.degrees`. -/
  angles : Array Expr := #[]

/-- What compiled code keeps of `e` (`Kept`): the constants of its parts, except the parts that
compiled code erases (`erased`: proofs, types and functions that make types), each part looked at
once, with the binders of `e` opened as local variables so that each part is judged in its own
context. A call `LeanKernel.degrees a` whose angle `a` is one of `exact` (an angle that leancad
marks exact, `anglesOf`) counts as `a`; the closed angles of the other calls are kept
(`Kept.angles`).

A box is given by hand at every use of a function of leancad that takes a box from its caller
(`takesBox`) outside the erased parts, except `LeanKernel.Solid.prim` applied to the box written
`none`: a use that does not apply `LeanKernel.Solid.prim` to its box (the function passed on, or
applied to one argument) counts, and so does a box given through a name, a `let` or any other
term. A `prim` with a box inside a proof or a type, which builds no part, does not count. The
answer depends only on `e` and `exact`, not on the order of its parts. -/
partial def keptParts (e : Expr) (exact : Array Expr := #[]) : MetaM Kept := do
  let env ← getEnv
  let ((), s) ← (go env e).run {}
  return { consts := sortedNames s.consts.toArray, byHand := sortedNames s.byHand.toArray,
           angles := s.angles }
where
  /-- The search, with what was found. -/
  go (env : Environment) (e : Expr) : StateRefT KeptState MetaM Unit := do
    if (← get).seen.contains e then return
    modify fun s => { s with seen := s.seen.insert e }
    if e.isLit then return
    if ← erased e then return
    match e with
    | .const c _ =>
      modify fun s => { s with
        consts := s.consts.insert c
        byHand := if takesBox env c then s.byHand.insert c else s.byHand }
    | .app .. =>
      let f := e.getAppFn
      let args := e.getAppArgs
      if f.isConstOf ``LeanKernel.degrees && args.size == 1 && exact.contains args[0]! then
        go env args[0]!
      else if f.isConstOf ``LeanKernel.degrees && args.size == 1 then
        if closedTerm args[0]! then
          modify fun s => if s.angles.contains args[0]! then s else
            { s with angles := s.angles.push args[0]! }
        go env f
        go env args[0]!
      else if f.isConstOf ``LeanKernel.Solid.prim && args.size == 2 && noBox args[1]! then
        modify fun s => { s with consts := s.consts.insert ``LeanKernel.Solid.prim }
        go env args[0]!
        go env args[1]!
      else
        go env f
        for a in args do go env a
    | .lam .. => Meta.lambdaTelescope e fun _ b => go env b
    | .letE n t v b _ =>
      go env v
      Meta.withLetDecl n t v fun x => go env (b.instantiate1 x)
    | .proj s i b =>
      -- (a field of a body after its solid, without the name of its function)
      if s == ``LeanKernel.Body && i ≥ 2 then
        modify fun s => { s with consts := s.consts.insert ``LeanKernel.Body.boundary }
      go env b
    | .mdata _ b => go env b
    | _ => return

/-- The functions of leancad that take a box from their caller (`takesBox`) through which `e`
gives a part of a recipe a box by hand, outside the parts that compiled code erases, sorted by name
(`keptParts`). -/
def handBoxUses (e : Expr) : MetaM (Array Name) :=
  return (← keptParts e).byHand

/-- True if the constant `c` of `env` is run as other code than a value that Lean's logic can
unfold: a constant that an initialization gives its compiled value when its module is imported
(`getInitFnNameFor?`), and every opaque constant. An opaque constant with `implemented_by` or
`extern` runs other code; a `partial` definition (`partialDef`) runs its body; any other runs the
value it was given, which Lean's logic does not give it (`Lean.opaqueId`). Two kinds of opaque
constant without such code are not counted, each for its reason: one whose type is a type of
types (`typeOfTypes`), as no code runs it, and one whose type fixes the value it stands for
(`fixesValue`), as Lean's logic then gives it that value. -/
def opaqueCode (env : Environment) (c : Name) : Bool :=
  (getInitFnNameFor? env c).isSome ||
    match env.find? c with
    | some (.opaqueInfo d) =>
      partialDef env c || (Compiler.getImplementedBy? env c).isSome || isExtern env c ||
        !(typeOfTypes d.type || fixesValue d.type)
    | _ => false

/-- The functions of Lean's own library whose value is `default` of their type whatever message
they are given (`panicCore` and the functions that call it): of their arguments, only the first
two, the type and its `Inhabited` instance, are part of the value. -/
def messageOnly : Array Name := #[``panicCore, ``panic, ``panicWithPos, ``panicWithPosWithDecl]

/-- The constants of `e`, each once, except those that occur only in the message of a call of a
function of `messageOnly`, which is not part of the value. -/
partial def constsNoMessage (e : Expr) : Array Name :=
  (go e |>.run {} |>.run {}).2.toArray
where
  /-- The search, with the subterms already seen. -/
  go (e : Expr) : StateT (Std.HashSet Expr) (StateM (Std.HashSet Name)) Unit := do
    if (← get).contains e then return
    modify (·.insert e)
    match e with
    | .const n _ => modifyThe (Std.HashSet Name) (·.insert n)
    | .app .. =>
      let f := e.getAppFn
      go f
      let args := e.getAppArgs
      for a in if f.constName?.any messageOnly.contains then args.extract 0 2 else args do go a
    | .lam _ t b _ | .forallE _ t b _ => go t; go b
    | .letE _ t v b _ => go t; go v; go b
    | .mdata _ b | .proj _ _ b => go b
    | _ => return

/-- The reason of a part that a function of leancad (`takesBox`) is given a box for by hand in the
term itself. -/
def byHandWhy : String :=
  "gives a part of the recipe a box by hand, and leancad measures that part by its box without \
    checking that the box holds it"

/-- The reason of a definition whose value gives a part a box by hand through the functions `fs` of
leancad (`handBoxUses`). -/
def byHandDefWhy (fs : Array Name) : String :=
  s!"gives a part of the recipe a box by hand ({", ".intercalate (fs.map (·.toString)).toList}), \
    and leancad measures that part by its box without checking that the box holds it"

/-- What leancad takes for granted of a surface that the constant `f` gives (`givesSurface`), as the
end of a sentence that starts with "leancad". -/
def surfaceGranted (f : Name) : String :=
  (handSurface? f).getD s!"is not known to measure right every surface that {f} can make"

/-- The reason of a surface given by hand in the term itself through the constant `f`
(`givesSurface`). -/
def surfaceWhy (f : Name) : String :=
  s!"gives the recipe a surface by hand, and leancad {surfaceGranted f}"

/-- The reason of a definition whose value gives a surface by hand through the constants `fs`
(`givesSurface`). -/
def surfaceDefWhy (fs : Array Name) : String :=
  s!"gives the recipe a surface by hand ({", ".intercalate (fs.map (·.toString)).toList}), and \
    leancad {", and ".intercalate (fs.map surfaceGranted).toList}"

/-- The opaque constant of Lean's own library (`opaqueCode`), the first by name, that the value of
the constant `c` of Lean's own library rests on, through the values of definitions and opaque
constants of that library (`constsNoMessage`), or `c` itself; `none` when it rests on none. The
state holds the answers already found. -/
partial def opaqueBelow (env : Environment) (c : Name) :
    StateM (Std.HashMap Name (Option Name)) (Option Name) := do
  if let some r := (← get)[c]? then return r
  modify (·.insert c none)
  let r ← if !(moduleOf? env c).any isLeanLibrary then pure none
    else if opaqueCode env c then pure (some c)
    else do
      let value? := match env.find? c with
        | some (.defnInfo d) => some d.value
        | some (.opaqueInfo d) => some d.value
        | _ => none
      let mut best : Option Name := none
      for k in (value?.map constsNoMessage).getD #[] do
        if let some s ← opaqueBelow env k then
          if best.all fun b => s.toString < b.toString then best := some s
      pure best
  modify (·.insert c r)
  return r

/-- The reason of the constant `c` of Lean's own library, named by code outside that library,
whose value rests on the constant `s` (`opaqueBelow`) of `env`: for a `partial` definition
(`partialDef`), that its compiled code runs its body, which is not its value; for a constant with
`extern` or `implemented_by`, or one that an initialization sets, that compiled code runs it as
other code; for any other opaque constant, that compiled code runs the value it was given, which
Lean's logic does not give it. -/
def opaqueWeaker (env : Environment) (c s : Name) : Weaker :=
  let s' := userName s
  let what (kind : String) := if c == s then s!"is {kind} of Lean's own library"
    else s!"is a function of Lean's own library whose value rests on {s'}, {kind}"
  if partialDef env s then
    ⟨c, s!"{what "a partial definition"}, whose compiled code runs its body, which is not a value \
      that Lean's logic gives it, so the code that runs need not compute the value of the term"⟩
  else if (getInitFnNameFor? env s).isSome || (Compiler.getImplementedBy? env s).isSome ||
      isExtern env s then
    ⟨c, s!"{what "an opaque constant"} that compiled code runs as other code than a value that \
      Lean's logic gives it (extern, implemented_by, an initialization), so the code that runs \
      need not compute the value of the term"⟩
  else
    ⟨c, s!"{what "an opaque constant"} to which Lean's logic gives no value, while compiled code \
      runs the value it was declared with, so the code that runs need not compute the value of the \
      term"⟩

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
  /-- The initialization that gives it its compiled value when its module is imported
  (`getInitFnNameFor?`). -/
  init? : Option Name := none
  /-- True when it is a constructor index that Lean generates (`ctorIdxKind` is `own`), whose
  `implemented_by` does not weaken the label: code compiled while that attribute named other code
  gives it false. -/
  ownIndex : Bool := false
  /-- The symbol that its `export` names (`getExportNameFor?`). -/
  export? : Option Name := none
  /-- The symbol under which Lean compiles it (`getSymbolStem`), which names its package: the code
  that a process holds under that symbol (`heldUnder?`) depends on it. -/
  symbol : String := ""
  deriving BEq

/-- What a term reaches (see the module docstring). It depends only on the term, not on the order of
its parts: on the set of its constants, and on where it gives a part a box by hand (`scan`). -/
structure Scan where
  /-- Each function of `weakerList` that the term reaches, each constant outside leancad and
  Lean's own library whose compiled code is other code (`compiledOther?`), each constant of Lean's
  own library that code outside leancad and that library names and whose value rests on an opaque
  constant run as other code (`opaqueBelow`, `opaqueWeaker`), each place that gives a part a box
  by hand (`byHand`) or the recipe a surface by hand (`surfaces`), each with every constant of the
  term through which the term reaches it (`sortHits`), and, for each constant of the term through
  which the term reaches constants that work in floating point, the first of those by name
  (`floatWeaker`); a constant of leancad through which the term itself gives a box or a surface by
  hand is its own constant of the term. -/
  hits : Array (Weaker × Name) := #[]
  /-- The constants outside leancad and Lean's own library that the term reaches outside proofs and
  types (`keptParts`), sorted by name: what its value depends on besides leancad and Lean. -/
  deps : Array Dep := #[]
  /-- False when the scan stopped at its budget before it saw everything that the term reaches. -/
  complete : Bool := true
  /-- The replacements of the constants that the term reaches by lemmas declared outside leancad
  and Lean's own library (`replacementsOf`), one for each constant and lemma, with the kinds of
  code that name the constant in any part of the term, sorted by the constant and the lemma. -/
  replaced : Array Replacement := #[]
  /-- The places where the term gives a part of the recipe a box by hand, sorted by name: the
  functions of leancad that take a box from their caller (`takesBox`) used in the term itself
  (`handBoxUses`), and the constants outside leancad and Lean's own library that the term reaches
  whose values use one. Each is also a hit. -/
  byHand : Array Name := #[]
  /-- The places where the term gives the recipe a surface by hand for which it loses the label,
  sorted by name: the constants of leancad that give one (`givesSurface`) named in the term itself,
  and the constants outside leancad and Lean's own library that the term reaches whose values name
  one. Each is also a hit. -/
  surfaces : Array Name := #[]
  /-- The constants that the term reaches whose axioms are judged (`unprovedProofs`), sorted by
  name, each with every constant of the term through which the term reaches it: each axiom other
  than `standardAxioms` (`sorryAx` among them), each constant outside leancad and Lean's own
  library (a theorem, a definition, a proof that Lean put in a definition of its own), and the lemma
  of each replacement in code compiled outside them (`replaced`, `Replacement.named`), on whose
  equation the compiler relies as on a proof. -/
  proofSites : Array (Name × Array Name) := #[]
  /-- The constants that the term reaches, each with the declaration outside leancad and Lean's own
  library that is exported under a symbol of its code (`exportedOver`), sorted by name. Each is
  also a hit. -/
  exportedUnder : Array (Name × Name) := #[]
  /-- The hits whose reason is that compiled code need not compute the value of a constant in Lean's
  logic: all of them but the functions of `weakerList` and the boxes and surfaces given by hand.
  While there is one, a theorem about the term need not speak of the solid that is computed. -/
  otherCode : Array Weaker := #[]
  deriving Inhabited

/-- The most constants that `scan` looks at for one term. -/
def scanBudget : Nat := 200000

/-- What compiled code keeps of the value of the constant `c` (a definition or an opaque constant)
of the environment (`keptParts`): nothing for any other constant. -/
def keptValue (c : Name) : MetaM Kept := do
  match (← getEnv).find? c with
  | some (.defnInfo d) => keptParts d.value
  | some (.opaqueInfo d) => keptParts d.value
  | _ => return {}

/-- One step of `scan` from the constant `c`, named by code of the kind `level`
(`replacementsOf`): the replacements of `c` for that kind, and the constants that the step leads
to, each with the kind of code that names it. The constants that a replacement puts in the place
of `c`, and those of a value that the compiler puts in the place of `c` (`expandsInPlace`), are
named by code of the same kind, except in code of leancad or of Lean's own library (kind `0`),
which no lemma of the user's file changed. Unless `c` is a function of `weakerList` (its entry
says why) or of Lean's own library (which cannot use leancad), the constants that running `c`
can run (`runs`) are named by the code of `c`: of kind `0` for a constant of leancad, `2` for
any other. Where `c` is a definition by recursion that Lean compiles through its own twin
(`ownTwin`), the twin is of kind `2` and the constants of the value of `c` are of kind `3`
(`uncompiled`): they are looked at for everything but the lemmas that act on compiled code. The same
holds for the value of a `casesOn` or a sparse `casesOn` (`Lean.isCasesOnLike`, a tag that Lean sets
and no attribute gives), which names the recursor of its type: the compiler makes a branch of each
use and no code of the value. What a constant of kind `3` names is of kind `3` too. The constants of
the value of `c` are `value?` when it is given (`keptValue`, for a constant outside leancad and
Lean's own library), else all those of the value (`valueConsts`). -/
def scanStep (env : Environment) (forms : CsimpForms) (c : Name) (level : Nat)
    (value? : Option (Array Name) := none) : Array Replacement × Array (Name × Nat) := Id.run do
  let value := fun (_ : Unit) => match value? with
    | some v => v
    | none => valueConsts env c
  let rs := replacementsOf env forms c level
  let mut next := #[]
  if level > 0 then
    next := next ++ rs.map fun r => (r.target, level)
    if expandsInPlace env c then next := next ++ (value ()).map fun k => (k, level)
  if listed c then return (rs, next)
  let m? := moduleOf? env c
  if m?.any isLeanLibrary then return (rs, next)
  let compiled := level != uncompiled
  let inner := if m?.any isKernel then 0 else if compiled then 2 else uncompiled
  if inner == 2 && (ownTwin env c || isCasesOnLike env c) then
    return (rs, next ++ (value ()).map (fun k => (k, uncompiled)) ++
      (runs env c #[]).map fun k => (k, inner))
  return (rs, next ++ (runs env c (value ()) compiled).map fun k => (k, inner))

/-- The place of the function `w` among the reasons of a warning: a function of `weakerList` at
its place in the list, then the others (lemmas, compiled code that is other code), then floating
point. -/
def hitRank (w : Weaker) : Nat :=
  match weakerList.findIdx? (·.name == w.name) with
  | some i => i
  | none => if w.why == floatWhy then weakerList.size + 1 else weakerList.size

/-- `hs` sorted by the place of each function (`hitRank`), then by its name, then by the constant
of the term, each pair once. -/
def sortHits (hs : Array (Weaker × Name)) : Array (Weaker × Name) :=
  let keyed := (hs.map fun h => ((hitRank h.1, h.1.name.toString, h.2.toString), h)).qsort
    fun a b => a.1.1 < b.1.1 || (a.1.1 == b.1.1 && (a.1.2.1 < b.1.2.1 ||
      (a.1.2.1 == b.1.2.1 && a.1.2.2 < b.1.2.2)))
  let pairs := keyed.foldl (init := (#[] : Array ((Nat × String × String) × Weaker × Name)))
    fun acc x => if acc.back?.any (·.1 == x.1) then acc else acc.push x
  pairs.map (·.2)

/-- What the term `e` reaches in `env` (see the module docstring), looking at no more than
`budget` constants, with the lemmas of the form of a `@[csimp]` lemma `forms` (`csimpForms`).
In the term, a call `LeanKernel.degrees a` whose angle `a` is one of `exact` (an angle that
leancad marks exact, `anglesOf`) counts as `a`.

The term, and the value of each constant outside leancad and Lean's own library that it reaches,
are read as compiled code keeps them (`keptParts`, `keptValue`): their proofs, types and
functions that make types, which compiled code erases, are not read, so a constant named only
there is neither reached nor judged. The values of the constants of leancad are read whole.

The scan walks a graph whose nodes are a constant together with the kind of code that names it
(`scanStep`), from the constants of the term, named by the code compiled for the command; every
node is looked at, so a constant met first through a definition is looked at again where the
term names it. The result depends only on the set of the constants of the term, not on their
order or on the order in which the scan meets them: a complete scan holds what the whole graph
holds, and the graph is walked in rounds, each in the order of the names, so that a scan that
stops at its budget stops at the same place for every order.

A box given by hand is decided from each value's own terms (`keptParts`): of the term itself, and
of each constant outside leancad and Lean's own library that the scan reaches, except the
definitions that Lean makes to take a value apart (`madeForMatch`). leancad's own calls of
`LeanKernel.Solid.prim` and `LeanKernel.Solid.mapped` pass a box that leancad computed or that the
part already had, so a solid made of leancad's constructors keeps its label. A surface given by
hand (`givesSurface`) is decided from the same values, by the constants that each keeps.

What `ownMark` leaves out for a mark is left out only while `marks` holds. Where the term's own code
names something that is not `allowed`, the scan starts again without it. -/
partial def scan (env : Environment) (e : Expr) (budget : Nat := scanBudget)
    (exact : Array Expr := #[]) (forms : CsimpForms := {}) (marks : Bool := true) :
    MetaM Scan := do
  let term ← keptParts e exact
  let roots := term.consts
  let before (a b : Name × Nat) : Bool := a.1.quickLt b.1 || (a.1 == b.1 && a.2 < b.2)
  let mut ids : Std.HashMap (Name × Nat) Nat := {}
  let mut nodes : Array (Name × Nat) := #[]
  for r in roots do
    ids := ids.insert (r, 1) nodes.size
    nodes := nodes.push (r, 1)
  -- for each node, the nodes that it leads to and its replacements, once it was looked at
  let mut next : Array (Array Nat) := nodes.map fun _ => #[]
  let mut found : Array (Array Replacement) := nodes.map fun _ => #[]
  let mut seen : Std.HashSet Name := {}
  -- what compiled code keeps of the value of each constant outside leancad and Lean's own library
  let mut kept : Std.HashMap Name Kept := {}
  let mut complete := true
  -- whether something was left out for a mark that the term can lose
  let mut trusted := false
  let mut frontier : Array Nat := Array.range nodes.size
  while complete && !frontier.isEmpty do
    let mut fresh : Array Nat := #[]
    for i in frontier do
      let (c, level) := nodes[i]!
      unless seen.contains c do
        if seen.size ≥ budget then
          complete := false
          break
        seen := seen.insert c
      let value? ← if trustedConst env c then pure none
        else if ← generatedCtorIdxCode c then pure (some #[])
        else match kept[c]? with
        | some k => pure (some k.consts)
        | none => do
          let k ← keptValue c
          kept := kept.insert c k
          pure (some k.consts)
      let (rs, ks) := scanStep env forms c level value?
      found := found.set! i rs
      -- (`leftOut` is about leancad's own `f`: a constant of that name elsewhere is not trusted)
      for k in ks do
        if trustedConst env c && leftOut c k.1 then
          if losesMark c then trusted := true
          if marks || !losesMark c then continue
        let j := ids.getD k nodes.size
        if j == nodes.size then
          ids := ids.insert k j
          nodes := nodes.push k
          next := next.push #[]
          found := found.push #[]
          fresh := fresh.push j
        next := next.modify i (·.push j)
    frontier := fresh.qsort fun a b => before nodes[a]! nodes[b]!
  if trusted && marks then
    let own := kept.fold (fun l _ k => l ++ k.consts) term.consts
    let code := kept.fold (fun l c _ => l ++ ((env.find? c).bind (·.value? true)).toArray) #[e]
    unless allowedOnly env (own.filter (trustedConst env)) code do
      return ← scan env e budget exact forms false
  -- the constants of the term that reach each node, as a set of indices of `roots`
  let mut reach : Array Nat := nodes.map fun _ => 0
  let mut work : Array Nat := #[]
  for r in [0:roots.size] do
    reach := reach.set! r (1 <<< r)
    work := work.push r
  while h : 0 < work.size do
    let i := work[work.size - 1]
    work := work.pop
    for j in next[i]! do
      let m := reach[j]! ||| reach[i]!
      if m != reach[j]! then
        reach := reach.set! j m
        work := work.push j
  let originsOf (m : Nat) : Array Name := Id.run do
    let mut out := #[]
    for r in [0:roots.size] do
      if m.testBit r then out := out.push roots[r]!
    return out
  let mut reachOf : Std.HashMap Name Nat := {}
  for i in [0:nodes.size] do
    let c := nodes[i]!.1
    reachOf := reachOf.insert c (reachOf.getD c 0 ||| reach[i]!)
  -- a box given by hand in the term itself, at the function of leancad that takes it, and a
  -- surface, at its constructor or at the function of leancad that makes it
  let termHand := term.byHand
  let termSurfaces := term.consts.filter (givesSurface env)
  let mut hits : Array (Weaker × Name) := termHand.map (fun f => (⟨f, byHandWhy⟩, f)) ++
    termSurfaces.map fun f => (⟨f, surfaceWhy f⟩, f)
  let mut otherCode : Array Weaker := #[]
  let mut byHand : Array Name := termHand
  let mut surfaces : Array Name := termSurfaces
  let mut deps : Array Dep := #[]
  let mut floats : Array Name := #[]
  let mut proofSites : Array (Name × Array Name) := #[]
  -- the declarations exported under a symbol, and the names that a scan of this process saw
  -- compiled under a symbol of other code before
  let exports ← foreignExports
  let table := exports.foldl (fun m (s, d) => m.insert s d) ({} : Std.HashMap String Name)
  let earlier ← otherCodeNames.get
  let mut nowOther : Array Name := #[]
  for c in sortedNames seen.toArray do
    let origins := originsOf (reachOf.getD c 0)
    if let some w := weakerList.find? (·.name == c) then
      -- its entry says why; what it runs is not looked at
      hits := hits ++ origins.map (w, ·)
      continue
    if floatingPoint env c then floats := floats.push c
    -- an axiom other than the three standard ones, wherever it is declared (`sorryAx` and the
    -- axioms of proofs by compiled code are declared in Lean's own library)
    let isAxiom := env.find? c matches some (.axiomInfo _)
    if isAxiom && !standardAxioms.contains c then proofSites := proofSites.push (c, origins)
    let m? := moduleOf? env c
    if m?.any fun m => isLeanLibrary m || isKernel m then continue
    unless isAxiom do proofSites := proofSites.push (c, origins)
    let index ← ctorIdxKind c
    if let some ci := env.find? c then
      let value? := match ci with
        | .defnInfo d => some d.value
        | .opaqueInfo d => some d.value
        | _ => none
      deps := deps.push { name := c, type := ci.type, value?,
                          impl? := Compiler.getImplementedBy? env c, extern := isExtern env c,
                          init? := getInitFnNameFor? env c, ownIndex := index == .own,
                          export? := getExportNameFor? env c, symbol := getSymbolStem env c }
      if value?.isSome && !madeForMatch env c then
        let k ← match kept[c]? with
          | some k => pure k
          | none => keptValue c
        let given := k.consts.filter (givesSurface env)
        let mut whys : Array String := #[]
        unless k.byHand.isEmpty do
          whys := whys.push (byHandDefWhy k.byHand)
          byHand := byHand.push c
        unless given.isEmpty do
          whys := whys.push (surfaceDefWhy given)
          surfaces := surfaces.push c
        unless whys.isEmpty do
          hits := hits ++ origins.map (⟨c, "; it ".intercalate whys.toList⟩, ·)
    if let some w := compiledOther? env c index then
      hits := hits ++ origins.map (w, ·)
      otherCode := otherCode.push w
    if (getExportNameFor? env c).isSome || (exportedOver env table c).isSome ||
        (heldUnder? env c).isSome then
      nowOther := nowOther.push c
    else if earlier.contains c then
      let w : Weaker := ⟨c, "was reached by a #cad command of this process while a \
        declaration of that name was compiled under a symbol of other code (export, or code that \
        the process can hold under that symbol), and Lean's interpreter keeps the code that it \
        found under a symbol for the name until the process ends, so the code that runs need not \
        compute its value"⟩
      hits := hits ++ origins.map (w, ·)
      otherCode := otherCode.push w
  unless nowOther.isEmpty do
    otherCodeNames.modify fun s => nowOther.foldl NameSet.insert s
  -- a declaration outside leancad and Lean's own library exported under a symbol of the code of a
  -- constant that the term reaches, whichever module declares that constant
  let mut exportedUnder : Array (Name × Name) := #[]
  unless exports.isEmpty do
    for c in sortedNames seen.toArray do
      if let some d := exportedOver env table c then
        exportedUnder := exportedUnder.push (c, d)
        let w : Weaker := ⟨c, s!"is compiled under the symbol {getSymbolStem env c}, under which \
          {userName d} is exported (export), so compiled code can run the code of {userName d} in \
          its place, which need not compute its value"⟩
        hits := hits ++ (originsOf (reachOf.getD c 0)).map (w, ·)
        otherCode := otherCode.push w
  -- floating point: one constant is enough at each constant of the term
  let mut floated := 0
  for f in floats do
    let m := reachOf.getD f 0
    hits := hits ++ (originsOf (m ^^^ (m &&& floated))).map (floatWeaker f, ·)
    otherCode := otherCode.push (floatWeaker f)
    floated := floated ||| m
  -- the constants of Lean's own library that code outside leancad and that library names, each
  -- with the constants of the term that reach it there, and the opaque constants they rest on
  let mut libraryNamed : Std.HashMap Name Nat := {}
  for i in [0:nodes.size] do
    let (c, level) := nodes[i]!
    if level > 0 && (moduleOf? env c).any isLeanLibrary then
      libraryNamed := libraryNamed.insert c (libraryNamed.getD c 0 ||| reach[i]!)
  let mut below : Std.HashMap Name (Option Name) := {}
  for c in sortedNames (libraryNamed.toArray.map (·.1)) do
    if floatingPoint env c then continue
    let (s?, known) := (opaqueBelow env c).run below
    below := known
    if let some s := s? then
      hits := hits ++ (originsOf (libraryNamed.getD c 0)).map (opaqueWeaker env c s, ·)
      otherCode := otherCode.push (opaqueWeaker env c s)
  -- one replacement for each constant and lemma, with every kind of code and part of the term
  let mut keys : Std.HashMap (Name × Name) Nat := {}
  let mut merged : Array (Replacement × Nat) := #[]
  for i in [0:nodes.size] do
    for r in found[i]! do
      match keys[(r.source, r.thm)]? with
      | some j =>
        merged := merged.modify j fun (q, m) =>
          let byDefinition := q.byDefinition || r.byDefinition
          ({ q with byTerm := q.byTerm || r.byTerm, byDefinition }, m ||| reach[i]!)
      | none =>
        keys := keys.insert (r.source, r.thm) merged.size
        merged := merged.push (r, reach[i]!)
  let replaced := (merged.map fun (r, m) => { r with origins := originsOf m }).qsort fun a b =>
    a.source.toString < b.source.toString ||
      (a.source == b.source && a.thm.toString < b.thm.toString)
  -- the lemma of each replacement in code compiled outside leancad and Lean's own library: the
  -- compiler relies on its equation as on a proof
  for r in replaced.filter (·.named) do
    match proofSites.findIdx? (·.1 == r.thm) with
    | some j => proofSites := proofSites.modify j fun (c, os) =>
        (c, sortedNames (os ++ r.origins.filter (!os.contains ·)))
    | none => proofSites := proofSites.push (r.thm, r.origins)
  proofSites := proofSites.qsort fun a b => a.1.toString < b.1.toString
  -- a copy of leancad other than the one that this package was built with, whose compiled code a
  -- process can hold under the same symbols
  if let some m := kernelDiffers? env then
    let w : Weaker := ⟨m, "is a module of leancad that differs here from the one that this \
      library was built with, in its declarations or in the code that runs in their place; #cad \
      trusts only the leancad that it was built with, and a process can hold that one's compiled \
      code under the same symbols, so the code that runs need not compute the values of this one"⟩
    hits := hits.push (w, m)
    otherCode := otherCode.push w
  return { hits := sortHits hits, deps, complete, replaced, byHand := sortedNames byHand,
           surfaces := sortedNames surfaces, proofSites, exportedUnder, otherCode }

/-- The entries of `s.replaced` whose lemma rests on an axiom other than `standardAxioms` (`sorry`
among them), each as a function that weakens the label (the lemma, with its reason), with each
constant of the term through which the term reaches it. With such a lemma the code that runs need
not compute the value of the constant it replaces. -/
def unprovedHits {m : Type → Type} [Monad m] [MonadEnv m] (s : Scan) :
    m (Array (Weaker × Name)) := do
  let mut out := #[]
  for r in s.replaced do
    unless (← collectAxioms r.thm).any (!standardAxioms.contains ·) do continue
    let (target, source) := (userName r.target, userName r.source)
    let how := if r.inForce then s!"puts {target} in the place of {source} in compiled code"
      else s!"can put {target} in the place of {source} in code compiled while it was a \
        @[csimp] lemma in force"
    let w : Weaker := ⟨r.thm, s!"{how} and rests on an axiom other than propext, \
      Classical.choice and Quot.sound, so the code that runs need not compute the value of the \
      term"⟩
    out := out ++ r.origins.map (w, ·)
  return out

/-- The non-standard axioms among `axs`: those other than `standardAxioms`. -/
def nonstandard (axs : Array Name) : Array Name :=
  axs.filter (!standardAxioms.contains ·)

/-- The state of `axiomsOf`, shared by the searches of one command: the axioms of each constant
whose search is complete, and the constants whose search is under way, each with its depth. -/
structure AxiomSearch where
  /-- The axioms of each constant whose search is complete, sorted by name. -/
  done : Std.HashMap Name (Array Name) := {}
  /-- The constants whose search is under way, each with its depth in the search. -/
  pending : Std.HashMap Name Nat := {}

/-- The axioms that the constant `c` rests on, sorted by name, as `collectAxioms` gives them: for
a constant of an imported module, `collectAxioms` itself, which reads the table that Lean wrote
with the module; for any other, those of the constants that its type and value (as the kernel
`kenv` holds them), or an inductive type's constructors, name, and `c` itself for an axiom. The
state keeps every complete answer, so that the searches of one command look at each constant once.
The second component is the least depth of a constant under way that the search met (a cycle, as
between an inductive type and its constructors), or `none`; the answer for `c` is kept only when
every such cycle closes at `c` (`depth` is the depth of `c`), and a kept answer is complete. -/
partial def axiomsOf {m : Type → Type} [Monad m] [MonadEnv m] (kenv : Kernel.Environment)
    (c : Name) (depth : Nat := 0) : StateT AxiomSearch m (Array Name × Option Nat) := do
  if let some axs := (← get).done[c]? then return (axs, none)
  if let some d := (← get).pending[c]? then return (#[], some d)
  if ((← getEnv).getModuleIdxFor? c).isSome then
    let axs ← collectAxioms c
    modify fun s => { s with done := s.done.insert c axs }
    return (axs, none)
  modify fun s => { s with pending := s.pending.insert c depth }
  let (own, names) : Array Name × Array Name := match kenv.find? c with
    | some (.axiomInfo v) => (#[c], v.type.getUsedConstants)
    | some (.defnInfo v) => (#[], v.type.getUsedConstants ++ v.value.getUsedConstants)
    | some (.thmInfo v) => (#[], v.type.getUsedConstants ++ v.value.getUsedConstants)
    | some (.opaqueInfo v) => (#[], v.type.getUsedConstants ++ v.value.getUsedConstants)
    | some (.ctorInfo v) => (#[], v.type.getUsedConstants)
    | some (.recInfo v) => (#[], v.type.getUsedConstants)
    | some (.inductInfo v) => (#[], v.type.getUsedConstants ++ v.ctors.toArray)
    | _ => (#[], #[])
  let mut axs : NameSet := own.foldl NameSet.insert {}
  let mut low : Option Nat := none
  for k in names do
    let (a, l) ← axiomsOf kenv k (depth + 1)
    axs := a.foldl NameSet.insert axs
    if let some l := l then
      if l < depth then low := some (min l (low.getD l))
  let r := axs.toArray.qsort Name.lt
  modify fun s => { s with pending := s.pending.erase c }
  if low.isNone then modify fun s => { s with done := s.done.insert c r }
  return (r, low)

/-- The constants of `s.proofSites` that rest on an axiom other than `standardAxioms` (`sorry`
among them), each with those axioms (an axiom as its own) and with every constant of the term
through which the term reaches it. Compiled code erases proofs and relies on what they say: an index
proved to be in bounds is read without a check, and a case proved impossible has no code. So with
a false proof the code that runs need not compute the value of the term, and it can crash. The
axioms come from one search (`axiomsOf`) shared by all the constants, so that each constant that
they reach is looked at once: an imported one through the table that Lean wrote with its module,
each of the file's own once, however many sites reach it. -/
def unprovedProofs {m : Type → Type} [Monad m] [MonadEnv m] (s : Scan) :
    m (Array (Name × Array Name × Array Name)) := do
  let env ← getEnv
  let kenv := (env.setExporting false).checked.get
  let mut search : AxiomSearch := {}
  let mut out := #[]
  for (c, origins) in s.proofSites do
    let axs ← if env.find? c matches some (.axiomInfo _) then pure #[c] else do
      let ((axs, _), next) ← (axiomsOf kenv c).run search
      search := next
      pure axs
    let bad := nonstandard axs
    unless bad.isEmpty do out := out.push (c, bad, origins)
  return out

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

/-- True if the scan permits a candidate for this angle. The scan must finish without
a hit, an outside dependency or a named replacement. An exact result also needs the
kernel check of this argument and exact marks from both calculations. -/
def angleAskable (s : Scan) : Bool :=
  s.complete && s.hits.isEmpty && s.deps.isEmpty && !s.replaced.any (·.named)

/-- The closed angles (`closedTerm`) of the calls `LeanKernel.degrees a` in `e` outside the parts
that compiled code erases (`keptParts`), each once: a call inside a proof or a type runs no code. -/
def degreesArgs (e : Expr) : MetaM (Array Expr) :=
  return (← keptParts e).angles

/-- True if the type `t` mentions a boundary or a part of one: `LeanKernel.Brep`,
`LeanKernel.Face`, `LeanKernel.Edge`, `LeanKernel.Coedge` or `LeanKernel.Solid.Corner`. -/
def mentionsBoundary (t : Expr) : Bool :=
  (t.find? fun e => [``LeanKernel.Brep, ``LeanKernel.Face, ``LeanKernel.Edge, ``LeanKernel.Coedge,
    ``LeanKernel.Solid.Corner].any e.isConstOf).isSome

/-- The functions of leancad in `env` that return something made of solids or bodies, reach no entry
of `weakerList`, and either work in floating point (`floatingPoint`, at any depth) or are given a
boundary or a part of one (`mentionsBoundary` of a parameter): the operations that the list does
not cover. The functions that only build a boundary, measure one or draw one return no solid and
are not counted, and neither are a theorem and a constructor, which run no code. The answer is empty
when the list is complete for the kernel in `env`; a function that rounds its input in exact
arithmetic, as `LeanKernel.sinCos` does, is not found this way. -/
def uncoveredReaders (env : Environment) : MetaM (Array Name) := do
  let mut out := #[]
  for (c, ci) in env.constants.toList do
    unless (moduleOf? env c).any isKernel do continue
    if c.isInternal || ci matches .thmInfo _ | .ctorInfo _ then continue
    let returnsSolid := (ci.type.getForallBody.find? fun e =>
      [``LeanKernel.Solid, ``LeanKernel.Body, ``LeanKernel.Bodies].any e.isConstOf).isSome
    unless returnsSolid do continue
    let s ← scan env (mkConst c (ci.levelParams.map mkLevelParam))
    -- a function that takes a box or the numbers of a surface from its caller is judged by what it
    -- is given, not here
    let hits := s.hits.filter fun h => !(s.byHand ++ s.surfaces).contains h.1.name
    if hits.any (listed ·.1.name) then continue
    if !hits.isEmpty || (paramTypes ci.type).any mentionsBoundary then out := out.push c
  return out.qsort (·.toString < ·.toString)

end CadView.Cad
