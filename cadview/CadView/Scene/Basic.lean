/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/

/-!
# The scene a viewport draws

A scene is the geometry of one solid as the CAD worker computes it for the viewport: a table of
vertices, faces made of triangles over that table, edges drawn as polylines, the label of each face
and edge, an optional lasting tag and an optional source range for each, the bounding box of it all,
and a message. It is plain data, numbers and identifiers, with nothing to evaluate, so that a
process that never links the CAD kernel can draw it.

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
* `CadView.Scene.Box`, `CadView.Scene.SourceRange`.
* `CadView.Scene.Face`, `CadView.Scene.Edge`.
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

/-- A range of the source file that made a face or an edge: the byte offsets `start` and `stop`
(not included) in the file's UTF-8 text, counted from the start of the file. The scene does not
hold the file, so whether the range lies inside it is for the reader of the scene to check against
the text it has. -/
structure SourceRange where
  /-- The offset of the first byte. -/
  start : UInt32
  /-- The offset one past the last byte. -/
  stop : UInt32
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A face of the solid, drawn as triangles over the scene's vertex table. -/
structure Face where
  /-- The identifier of the face, unique among the faces of its scene. -/
  id : UInt32
  /-- A name of the face that lasts across edits of the source; empty when there is none. -/
  tag : String := ""
  /-- The label of the face. -/
  label : Label := .approximate
  /-- The source that made the face, when it is known. -/
  source : Option SourceRange := none
  /-- Three indices into the scene's vertex table for each triangle, counter-clockwise seen from
  outside the solid. -/
  triangles : Array UInt32 := #[]
  deriving Inhabited

/-- An edge of the solid, drawn as a polyline. -/
structure Edge where
  /-- The identifier of the edge, unique among the edges of its scene. -/
  id : UInt32
  /-- A name of the edge that lasts across edits of the source; empty when there is none. -/
  tag : String := ""
  /-- The label of the edge. -/
  label : Label := .approximate
  /-- The source that made the edge, when it is known. -/
  source : Option SourceRange := none
  /-- The points of the polyline, three coordinates each, in order along the edge; a closed edge
  repeats its first point at the end. -/
  points : FloatArray := .empty
  deriving Inhabited

end Scene

/-- The geometry of one solid for the viewport (see the module docstring). -/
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
  /-- The faces. -/
  faces : Array Scene.Face := #[]
  /-- The edges. -/
  edges : Array Scene.Edge := #[]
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
