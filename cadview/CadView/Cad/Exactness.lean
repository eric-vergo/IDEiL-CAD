/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import LeanKernel

/-!
# What leancad's boundary says about exactness

leancad computes the boundary of a solid (`LeanKernel.Brep.make`) in exact arithmetic where it can,
and traces in floating point where it cannot. Its report (`LeanKernel.Solid.report`) does not say
which happened. This module reads the boundary and finds every sign of floating point that it can
see. The test is conservative: a boundary passes only when every check below has a positive answer,
and anything it cannot tell counts against exactness.

* An edge on a curve that leancad traced (`LeanKernel.Curve.traced`).
* An edge whose ends are known only approximately (`LeanKernel.Edge.tips`).
* A pair of surfaces of the recipe whose crossing is no curve that leancad represents exactly.
  Where such a pair meets, leancad runs its tracer, and what it keeps was decided in floating point
  even when no traced edge remains. The pair counts whether or not the two surfaces meet, and
  whether or not the tracer ran for it.
* A vertex that lies on fewer than three surfaces of the recipe. Where leancad cannot write the
  point at which a third surface cuts a curve, it places the vertex at a rational point near it,
  which lies on the curve and off the third surface. A vertex that is exact but lies on two
  surfaces only (where leancad splits a closed curve) cannot be told apart from such a point, and
  counts too.

`CadView.Cad.kernelWord` is the one place that turns these checks into leancad's word on a report.
When leancad marks its reports itself, its mark replaces this test there.

## Main definitions

* `CadView.Cad.Inexact`: one reason why a boundary is not exact, with the surfaces involved.
* `CadView.Cad.boundaryInexact`: the reasons for one boundary.
* `CadView.Cad.KernelWord`, `CadView.Cad.kernelWord`: leancad's word on a boundary.

## Tags

CAD, exact arithmetic, boundary representation, floating point
-/

namespace CadView.Cad

open LeanKernel

/-- One reason why a boundary that leancad built is not exact, with the surfaces involved. -/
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
  deriving Inhabited

namespace Inexact

/-- The surfaces that the reason `r` is about. -/
def surfs : Inexact → List Surf
  | traced a b | tracer a b => [a, b]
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
  | vertex on =>
    s!"an edge on {surfsWords on} ends at a point on fewer than three surfaces of the solid, \
      where leancad may have put a vertex that it cannot write exactly at a nearby rational point"

end Inexact

/-- True if leancad represents every curve in which `a` and `b` meet exactly: they meet in lines,
circles or ellipses (`LeanKernel.crossings`), or in the crossing of a circular cylinder and a
quadric, or of a cone and a sphere (`LeanKernel.Surf.crossed`). For any other pair leancad's
boundary uses its tracer (`LeanKernel.curvesOf`). -/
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

/-- Every reason why the boundary `b` is not exact (see the module docstring), at most one for
each pair of surfaces and each edge. The boundary is exact by this test only when the result is
empty. -/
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
    unless meetExactly x y do
      out := out.push (.tracer x y)
  return out

/-- leancad's word on a boundary: whether the values measured from it are exact. -/
structure KernelWord where
  /-- The reasons why the values are not exact. -/
  inexact : Array Inexact
  /-- True when every check of the test ran and found nothing. Only then are the values exact. -/
  exact : Bool
  deriving Inhabited

/-- leancad's word on the values measured from the boundary `b` (see the module docstring). This is
the one place that decides it from the boundary: when leancad marks its reports, its mark replaces
this test here. -/
def kernelWord (b : Brep) : KernelWord :=
  let inexact := boundaryInexact b
  { inexact, exact := inexact.isEmpty }

end CadView.Cad
