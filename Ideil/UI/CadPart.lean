/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.CadCamera

/-!
# The parts of a scene as a CAD view keeps them

A face or an edge of the scene shown is a `Part`: its place in the scene, which means nothing in
another scene. `Shape` is what the view keeps of a scene. The shell makes it in the task that
decodes the scene (`App.Cad.shapeOf`), and every index in it was checked there.

## Main definitions

* `Ideil.UI.Cad.FacePart`, `Ideil.UI.Cad.EdgePart`, `Ideil.UI.Cad.Part`: the parts.
* `Ideil.UI.Cad.PickIndex`: the box tree that finds the part under the pointer.
* `Ideil.UI.Cad.Shape`: the geometry, the parts and the message of a scene.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.UI.Cad

/-- A face of a scene: its names and its run of `Shape.tris`. -/
structure FacePart where
  /-- The names that the recipe gives its parts, visible-safe. -/
  tags : Array String := #[]
  /-- The kind of its surface, such as `plane`. -/
  surface : String := ""
  /-- Its first triangle, counted in triangles. -/
  firstTri : Nat := 0
  /-- The number of its triangles; `0` when the mesh gives it none. -/
  triCount : Nat := 0
  deriving Repr, BEq, Inhabited

/-- An edge of a scene, at the same place as its points in `Shape.edges`. -/
structure EdgePart where
  /-- The places in `Shape.faces` of the faces that meet in it (one or two as a rule, none
  when the scene does not say). -/
  faces : Array Nat := #[]
  /-- Its place among the edges between the same faces. -/
  nth : Nat := 0
  /-- True when that place comes from exact numbers. -/
  steady : Bool := false
  /-- Its first segment in the mesh of the 3D pass (`Pass3D.Mesh.segs`). -/
  firstSeg : Nat := 0
  /-- The number of its segments. -/
  segCount : Nat := 0
  deriving Repr, BEq, Inhabited

/-- A part of one scene, by its place there. It means nothing in another scene. -/
inductive Part where
  /-- The face at this place of `Shape.faces`. -/
  | face (i : Nat)
  /-- The edge at this place of `Shape.edgeParts`. -/
  | edge (i : Nat)
  deriving Repr, BEq, Inhabited

/-- A box tree over the triangles and segments of a scene, for picking. Only `CadPick.lean`
reads its fields. -/
structure PickIndex where
  /-- Six numbers a node: its box. -/
  boxes : FloatArray := .empty
  /-- Two words a node: its children, or a leaf's run of `order`. -/
  nodes : Array UInt32 := #[]
  /-- The triangles, then the segments, in the order of the leaves. -/
  order : Array UInt32 := #[]
  deriving Inhabited

/-- What a CAD view keeps of a scene of the CAD worker: its box, its triangles, the points of its
edges, the deviation it states, and its message (the worker's words). No label of a part is kept:
everything the view shows is approximate. The shell makes it from the decoded scene
(`App.Cad.shapeOf`), whose decoder checked each count and index. -/
structure Shape where
  /-- The content hash from the verified scene answer. -/
  sceneHash : String := ""
  /-- The total number of points in its edges. -/
  points : Nat := 0
  /-- A box that holds every point. -/
  box : Box := {}
  /-- The vertex table of the triangles: six numbers a vertex, its position, then its normal. -/
  verts : FloatArray := .empty
  /-- The triangles of every face, three indices into `verts` each, counter-clockwise seen from
  outside the solid. -/
  tris : Array UInt32 := #[]
  /-- The deviation that the scene states (`CadView.Scene.deviation`); `0` when it states none. -/
  deviation : Float := 0
  /-- The polylines of the edges in the scene's order, three coordinates per point. -/
  edges : Array FloatArray := #[]
  /-- The scene's message. -/
  message : String := ""
  /-- The faces of the scene, in its order; their triangles lie one after the other in `tris`. -/
  faces : Array FacePart := #[]
  /-- The edges of the scene, each at the place of its points in `edges`. -/
  edgeParts : Array EdgePart := #[]
  /-- The box tree for picking (`PickIndex.of`). -/
  index : PickIndex := {}
  deriving Inhabited

/-- True when `s` has a triangle to draw. -/
def Shape.hasTriangles (s : Shape) : Bool := s.tris.size ≥ 3

/-- The bytes that the 3D pass holds for the mesh of `s` (`IdeilGui.Pass3D.Mesh.byteSize`): 24 a
vertex, 12 a triangle, 12 a point of an edge and 4 a segment. -/
def Shape.meshBytes (s : Shape) : Nat :=
  let (pts, segs) := s.edges.foldl (fun (p, g) e =>
    let n := e.size / 3
    (p + n, g + (n - 1))) (0, 0)
  24 * (s.verts.size / 6) + 12 * (s.tris.size / 3) + 12 * pts + 4 * segs

end Ideil.UI.Cad
