/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanKernel

/-!
# leancad's mark on a boundary, and the signs of floating point that explain it

leancad computes the boundary of a solid (`LeanKernel.Brep.make`) in exact arithmetic where it can,
and in floating point where it cannot, and marks the boundary with how it was found
(`LeanKernel.Brep.exactness`, which its report repeats as `LeanKernel.Report.exactness`): `exact`
where exact arithmetic alone decided it, `approximate` where floating point decided any part of it.
That mark is leancad's word on the values measured from the boundary, and `CadView.Cad.kernelWord`
is the one place that reads it.

The mark does not say where floating point came in. To put a warning at the part of the term that
made the values approximate, this module reads the boundary for the signs of floating point that it
can see, each with the surfaces involved:

* An edge on a curve that leancad traced (`LeanKernel.Curve.traced`).
* An edge whose ends are known only approximately (`LeanKernel.Edge.tips`).
* A pair of surfaces of the recipe whose crossing is no curve that leancad represents exactly.
  Where such a pair meets, leancad runs its tracer, and what it keeps was decided in floating point
  even when no traced edge remains.
* A vertex that lies on fewer than three surfaces of the recipe, where leancad may have placed a
  vertex that it cannot write exactly at a rational point near it.

These signs explain the mark; they never make a value exact. Two are certain signs of
floating point (a traced edge, ends known approximately): a boundary that shows one is taken as
approximate even if its mark says exact, so that no label is stronger than what the boundary shows.
Two further rules withhold an exact label for a possible crossing around a torus tube, even when
no edge remains, and for a saddle meeting a circular cylinder. The circular calculation cannot
distinguish disconnected patches. These rules do not assert that the kernel used floating point.

## Main definitions

* `CadView.Cad.Inexact`: one sign of floating point in a boundary, with the surfaces involved.
* `CadView.Cad.boundaryInexact`: the signs of one boundary.
* `CadView.Cad.KernelWord`, `CadView.Cad.kernelWord`: leancad's word on a boundary.

## Tags

CAD, exact arithmetic, boundary representation, floating point
-/

namespace CadView.Cad

open LeanKernel

/-- One sign of floating point in a boundary that leancad built, with the surfaces involved. -/
inductive Inexact where
  /-- An edge lies on a curve that leancad traced in floating point where `a` and `b` meet. -/
  | traced (a b : Surf)
  /-- An edge on the surfaces `on` has ends that are known only approximately. -/
  | tips (on : List Surf)
  /-- The crossing of the surfaces `a` and `b` is no curve that leancad represents exactly, so
  leancad decides with its tracer, in floating point, whether and where they meet. -/
  | tracer (a b : Surf)
  /-- An edge on the surfaces `on` ends at a point that lies on no third surface of the recipe,
  where leancad may have placed a vertex that it cannot write exactly at a rational point near
  it. -/
  | vertex (on : List Surf)
  /-- A possible intersection that requires the parameterization around a ring torus. -/
  | tube (a b : Surf)
  /-- The circular branch of a saddle can count disjoint patches as one. -/
  | saddle (a b : Surf)
  deriving Inhabited

namespace Inexact

/-- The surfaces that the reason `r` is about. -/
def surfs : Inexact → List Surf
  | traced a b | tracer a b | tube a b | saddle a b => [a, b]
  | tips on | vertex on => on

/-- The surfaces `l` in words, joined by "and". -/
def surfsWords (l : List Surf) : String :=
  " and ".intercalate (l.map Surf.told)

/-- The reason `r` in words, as the end of a sentence that starts "The values are approximate:". -/
def words : Inexact → String
  | traced a b => s!"leancad traced the curve where {surfsWords [a, b]} meet in floating point"
  | tips on => s!"an edge on {surfsWords on} has ends that leancad knows only approximately"
  | tracer a b =>
    s!"leancad writes no exact curve for the crossing of {surfsWords [a, b]}, so its tracer \
      decides in floating point whether and where they meet"
  | tube a b =>
    s!"the exact label does not cover a crossing around a torus tube ({surfsWords [a, b]})"
  | saddle a b =>
    s!"a circular cut of a saddle can count separate patches as one ({surfsWords [a, b]})"
  | vertex on =>
    s!"an edge on {surfsWords on} ends at a point on fewer than three surfaces of the solid, \
      where leancad may have put a vertex that it cannot write exactly at a nearby rational point"

end Inexact

/-- True if the crossing of `a` and `b` belongs to the exact label’s classes of lines,
circles or ellipses (`LeanKernel.crossings`), or in the crossing of a circular cylinder and a
quadric, or of a cone and a sphere (`LeanKernel.Surf.crossed`). The tube parameterization and the tracer
are considered separately. -/
def meetExactly (a b : Surf) : Bool :=
  match crossings a b with
  | .ok (some _) => true
  | _ => (Surf.crossed a b).toOption.isSome || (Surf.crossed b a).toOption.isSome

/-- The surfaces of `b` that the edge `e` lies on. -/
def edgeSurfs (b : Brep) (e : Edge) : List Surf :=
  e.uses.filterMap fun u => b.surfs[u.surf]?

/-- The number of surfaces of `surfs` on which the point `p` lies exactly. -/
def onCount (surfs : List Surf) (p : P3) : Nat :=
  (surfs.filter fun s => s.side p == 0).length

/-- Every sign of floating point that the boundary `b` shows (see the module docstring), at most
one for each pair of surfaces and each edge. -/
def boundaryInexact (b : Brep) : Array Inexact := Id.run do
  let mut out : Array Inexact := #[]
  for e in b.edges do
    if let .traced g := e.curve then
      out := out.push (.traced g.a g.b)
    else if e.tips.isSome then
      out := out.push (.tips (edgeSurfs b e))
    else if let some (x, y) := e.ends then
      if [x, y].any fun at_ => onCount b.surfs (e.curve.point at_) < 3 then
        out := out.push (.vertex (edgeSurfs b e))
  for (x, y) in Brep.pairs b.surfs do
    if (x, y) matches (.saddle .., .cyl ..) | (.cyl .., .saddle ..) then
      out := out.push (.saddle x y)
    unless meetExactly x y do
      if (Surf.tubed x y).toOption.isSome || (Surf.tubed y x).toOption.isSome then
        out := out.push (.tube x y)
      else
        out := out.push (.tracer x y)
  return out

/-- True if this reason by itself excludes an exact label, even on an exact boundary. -/
def Inexact.certain : Inexact → Bool
  | .traced .. | .tips .. | .tube .. | .saddle .. => true
  | .tracer .. | .vertex .. => false

/-- leancad's word on a boundary: whether the values measured from it are exact. -/
structure KernelWord where
  /-- leancad's mark on the boundary (`LeanKernel.Brep.exactness`). -/
  mark : Exactness
  /-- The signs of floating point that the boundary shows (`boundaryInexact`), which say where
  floating point came in when the values are not exact. -/
  inexact : Array Inexact
  /-- True when leancad marks the boundary exact and no reason independently excludes the
  exact label (`Inexact.certain`). -/
  exact : Bool
  deriving Inhabited

/-- leancad's word on the values measured from the boundary `b` (see the module docstring): its
mark, and the signs of floating point that the boundary shows. This is the one place that decides
it. -/
def kernelWord (b : Brep) : KernelWord :=
  let inexact := boundaryInexact b
  { mark := b.exactness, inexact,
    exact := b.exactness == .exact && !inexact.any Inexact.certain }

end CadView.Cad
