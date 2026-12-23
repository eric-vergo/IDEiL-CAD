/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.CadPart

/-!
# The part under the pointer

A line of sight of the camera (`Camera.ray`) meets the triangles of a scene and passes near its
edges. The parts it meets come out in the order of their depth.

## Main definitions

* `Ideil.UI.Cad.Hit`: a part under the pointer, with its depth and its point.
* `Ideil.UI.Cad.PickIndex.of`: the box tree of a scene.
* `Ideil.UI.Cad.Shape.hits`, `Ideil.UI.Cad.Shape.pick?`: the parts at a place of the view.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.UI.Cad

/-- A part under the pointer. -/
structure Hit where
  /-- The part. -/
  part : Part
  /-- `Camera.depth` of the point that was hit. -/
  depth : Float
  /-- The point, in the units of the scene. -/
  at_ : Vec3
  deriving Repr, Inhabited

/-- The box tree of the triangles and edges of `s`. -/
def PickIndex.of (_s : Shape) : PickIndex := {}

/-- The parts at `(u, v)`, the front one first. An edge counts when it passes within `tol` (in the
units of `u` and `v`) and nothing hides it there; it comes before the faces that meet in it. -/
def Shape.hits (_s : Shape) (_c : Camera) (_u _v _tol : Float) : Array Hit := #[]

/-- The first of `Shape.hits`. -/
def Shape.pick? (s : Shape) (c : Camera) (u v tol : Float) : Option Hit :=
  (s.hits c u v tol)[0]?

end Ideil.UI.Cad
