/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/

/-!
# The scene a viewport draws

A scene is the geometry of one solid as the CAD worker computes it for the viewport: a table of
vertices, faces made of triangles over that table, each with the names the recipe gives it and the
kind of its surface, edges drawn as polylines, each with the faces that meet in it, the label of
each face and edge, the bounding box of it all, and a message. It is plain data, numbers and
identifiers, with nothing to evaluate, so that a process that never links the CAD kernel can draw
it.

A part of several bodies is one scene too: `Scene.bodies` says which vertices, faces and edges are
whose, each body with its name and its color. A writer can leave out the geometry of a body that the
reader has (`BodyState.kept`); `CadView.Scene.merge` puts it back.

A scene is a picture of a solid. As a whole it is always approximate (`CadView.Scene.label`),
whatever the labels of its faces and edges say. The format has no way to say that something is
proved.

A scene carries one deviation (`CadView.Scene.deviation`): when it is positive, the writer claims
that every triangle and every polyline lies within that distance of the part it draws, and every
point of a part drawn lies within that distance of its triangles or its polyline. The claim is
about floating-point output and is approximate too: nothing checks it.

The flat arrays keep the geometry unboxed and in the order of the file: `Scene.vertices` holds six
numbers per vertex (position x, y, z, then normal x, y, z), `Scene.Face.triangles` three vertex
indices per triangle, and `Scene.Edge.points` three numbers per point.

The binary form is written by `CadView.Scene.encode` and read by `CadView.Scene.decode`; the byte
layout is in `docs/design/cad-scene-format.md`.

## Main definitions

* `CadView.Scene.Label`: approximate, or exact and not proved.
* `CadView.Scene.Box`: a box.
* `CadView.Scene.Face`, `CadView.Scene.Edge`.
* `CadView.Scene.Body`, `CadView.Scene.BodyState`: a body of a part of several, and what the scene
  has of it.
* `CadView.Scene`: the scene.
* `CadView.Scene.tightBox`: the smallest box around a scene's points.
* `CadView.Scene.bound?`: the deviation of a scene, when it states one.

## Tags

CAD, scene, mesh, polyline, viewport
-/

namespace CadView

namespace Scene

/-- The label of a face or an edge of a scene. A scene never says "proved": the strongest label of
any of its parts is `exact`, and the scene as a whole is always `approximate`. -/
inductive Label where
  /-- The part's geometry comes from floating-point or traced computation. -/
  | approximate
  /-- The kernel computed the surface or curve that the part stands for exactly, and nothing
  proves it. The triangles or points that draw the part are still approximations of it. -/
  | exact
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The byte of a label in the file: `0` for `approximate`, `1` for `exact`. -/
def Label.toByte : Label → UInt8
  | .approximate => 0
  | .exact => 1

/-- The label whose byte in the file is `b`, or `none` when `b` names no label. -/
def Label.ofByte? (b : UInt8) : Option Label :=
  if b == 0 then some .approximate else if b == 1 then some .exact else none

/-- A point or a direction in space. -/
structure Vec3 where
  /-- The first coordinate. -/
  x : Float
  /-- The second coordinate. -/
  y : Float
  /-- The third coordinate. -/
  z : Float
  deriving Repr, Inhabited

/-- An axis-aligned box from `lo` to `hi`, both ends included on each axis. -/
structure Box where
  /-- The smallest coordinate on each axis. -/
  lo : Vec3 := ⟨0, 0, 0⟩
  /-- The largest coordinate on each axis. -/
  hi : Vec3 := ⟨0, 0, 0⟩
  deriving Repr, Inhabited

/-- Whether the point `(x, y, z)` lies in `b`, ends included. It is false when a coordinate is
not a number. -/
def Box.contains (b : Box) (x y z : Float) : Bool :=
  b.lo.x ≤ x && x ≤ b.hi.x && b.lo.y ≤ y && y ≤ b.hi.y && b.lo.z ≤ z && z ≤ b.hi.z

/-- A face of the solid, drawn as triangles over the scene's vertex table. -/
structure Face where
  /-- The identifier of the face, unique among the faces of its scene. -/
  id : UInt32
  /-- The names that the recipe gives the parts whose surface the face lies on, in the kernel's
  order (`LeanKernel.Brep.faceTags`); the user's own text. -/
  tags : Array String := #[]
  /-- The kind of its surface in the kernel's word (`LeanKernel.Surf.kind`), such as `plane`; empty
  when the writer does not say. -/
  surface : String := ""
  /-- The label of the face. -/
  label : Label := .approximate
  /-- Three indices into the scene's vertex table for each triangle, counter-clockwise seen from
  outside the solid. -/
  triangles : Array UInt32 := #[]
  deriving Inhabited

/-- An edge of the solid, drawn as a polyline. -/
structure Edge where
  /-- The identifier of the edge, unique among the edges of its scene. -/
  id : UInt32
  /-- The places in `Scene.faces` of the faces that meet in it, in increasing order: one for the
  seam of a face with itself, two as a rule, none when the writer does not say. -/
  faces : Array UInt32 := #[]
  /-- Its place among the edges between the same faces, from 0 (`LeanKernel.EdgeTags.nth`). -/
  nth : UInt32 := 0
  /-- True when that place comes from exact numbers; false when it does not, as for the edges
  between two faces that meet along a traced curve. -/
  steady : Bool := false
  /-- The label of the edge. -/
  label : Label := .approximate
  /-- The points of the polyline, three coordinates each, in order along the edge; a closed edge
  repeats its first point at the end. -/
  points : FloatArray := .empty
  deriving Inhabited

/-- What a scene has of a body. -/
inductive BodyState where
  /-- Its geometry. -/
  | drawn
  /-- No geometry: the reader said that it has that of this recipe. -/
  | kept
  /-- No geometry yet: a later scene has it. -/
  | pending
  /-- No geometry, for the reason in the body's message. -/
  | failed
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The byte of a state in the file. -/
def BodyState.toByte : BodyState → UInt8
  | .drawn => 0
  | .kept => 1
  | .pending => 2
  | .failed => 3

/-- The state whose byte in the file is `b`, or `none` when `b` names no state. -/
def BodyState.ofByte? (b : UInt8) : Option BodyState :=
  #[BodyState.drawn, .kept, .pending, .failed][b.toNat]?

/-- A body of a part of several bodies. Its vertices, faces and edges are runs of those of the
scene: they come after those of the bodies before it. -/
structure Body where
  /-- Its name, which no other body of the scene has; the user's own text. -/
  name : String
  /-- The color that the file gives it, `0xRRGGBB`, `none` when it gives none. -/
  color : Option UInt32 := none
  /-- What tells its recipe from others: two words made from the recipe's bytes. -/
  key : UInt64 × UInt64 := (0, 0)
  /-- What the scene has of it. -/
  state : BodyState := .drawn
  /-- The resolution of its geometry (`CadView.Cad.View.deviationOf`), `0` without any. -/
  divisions : UInt32 := 0
  /-- The deviation of its geometry, as `Scene.deviation`. -/
  deviation : Float := 0
  /-- What the writer says of it, such as why it is not drawn. -/
  message : String := ""
  /-- The number of its vertices. -/
  vertices : Nat := 0
  /-- The number of its faces. -/
  faces : Nat := 0
  /-- The number of its edges. -/
  edges : Nat := 0
  deriving Inhabited

end Scene

/-- The geometry of one solid, or of a part of several bodies, for the viewport (see the module
docstring). -/
structure Scene where
  /-- A box that holds every vertex position and every edge point. -/
  box : Scene.Box := {}
  /-- The largest distance, in the units of the scene's coordinates, between what the scene draws
  and the solid's parts, both ways, as the writer claims it. When it is positive: every point of a
  triangle of a face lies within it of that face, every point of a polyline of an edge within it of
  that edge, and every point of a face that has triangles, or of an edge, within it of the face's
  triangles or of the edge's polyline. `0` states no bound: a scene with no part drawn, or with a
  part drawn without a bound, such as a traced edge. Never negative and never a negative zero. -/
  deviation : Float := 0
  /-- The vertex table: six numbers per vertex, the position x, y, z, then the normal x, y, z. -/
  vertices : FloatArray := .empty
  /-- The faces, in the order of the kernel's faces (`LeanKernel.Brep.faces`). -/
  faces : Array Scene.Face := #[]
  /-- The edges, in the order of the kernel's edges (`LeanKernel.Brep.edges`). -/
  edges : Array Scene.Edge := #[]
  /-- The bodies of a part of several bodies, in its order; none for a single solid. -/
  bodies : Array Scene.Body := #[]
  /-- A message for the person who looks at the scene, such as why parts of the solid are not in
  it; empty when there is none. -/
  message : String := ""
  deriving Inhabited

namespace Scene

/-- The label of a scene as a whole: always `approximate`, since a scene is a picture of a solid. -/
def label (_ : Scene) : Label := .approximate

/-- The deviation of `s` when it states one (`Scene.deviation` positive), and `none` when it
does not. -/
def bound? (s : Scene) : Option Float :=
  if s.deviation > 0 then some s.deviation else none

/-- The number of vertices of `s`. -/
def vertexCount (s : Scene) : Nat := s.vertices.size / 6

/-- The number of triangles of `f`. -/
def Face.triangleCount (f : Face) : Nat := f.triangles.size / 3

/-- The number of points of `e`. -/
def Edge.pointCount (e : Edge) : Nat := e.points.size / 3

/-- The smallest box that holds every vertex position and every edge point of `s`, or the box of
the single point `(0, 0, 0)` when `s` has none. A point with a coordinate that is not a number is
left out. -/
def tightBox (s : Scene) : Box := Id.run do
  let mut acc : Option Box := none
  for i in [0:s.vertexCount] do
    acc := grow acc (s.vertices.get! (6 * i)) (s.vertices.get! (6 * i + 1))
      (s.vertices.get! (6 * i + 2))
  for e in s.edges do
    for i in [0:e.pointCount] do
      acc := grow acc (e.points.get! (3 * i)) (e.points.get! (3 * i + 1))
        (e.points.get! (3 * i + 2))
  return acc.getD {}
where
  /-- The box `acc` grown to hold the point `(x, y, z)`. -/
  grow (acc : Option Box) (x y z : Float) : Option Box :=
    if x.isNaN || y.isNaN || z.isNaN then acc
    else match acc with
      | none => some ⟨⟨x, y, z⟩, ⟨x, y, z⟩⟩
      | some b =>
        some ⟨⟨min b.lo.x x, min b.lo.y y, min b.lo.z z⟩,
          ⟨max b.hi.x x, max b.hi.y y, max b.hi.z z⟩⟩

end Scene

end CadView
