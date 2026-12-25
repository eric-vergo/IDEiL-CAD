/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.CadPick

/-!
# The bodies of a CAD view

A part of several bodies is one scene in which each body has a run of the faces, the edges, the
triangles and the segments (`Ideil.UI.Cad.BodyPart`). The user can hide bodies. A hidden body keeps
its places in the scene, so that a part means the same as before, but it is not in the mesh of the
3D pass (`Shape.drawn`), not in the picture of the CPU, and the pointer goes through it
(`Shape.hits`). Which bodies are hidden belongs to the view (`Pane.hidden`), by name; the colors are
text of the document (`Ideil.UI.CadBodyColor`).

## Main definitions

* `Ideil.UI.Cad.Shape.hiding`: a scene with other bodies hidden.
* `Ideil.UI.Cad.Shape.drawn`, `drawnFace?`, `drawnEdge?`: what the 3D pass draws, and where a part
  is in it.
* `Ideil.UI.Cad.BodyRow`, `Ideil.UI.Cad.Shape.bodyRows`: the bodies for a list or a tree.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.UI.Cad

/-- The most characters of a body's name that the view shows. -/
def bodyNameMax : Nat := 60

/-- The name `n` as the view shows it, cut in its middle when it is long: the end of a name says
which piece of a split it is. -/
def shownName (n : String) : String :=
  let cs := n.toList
  if cs.length ≤ bodyNameMax then n else
  let half := bodyNameMax / 2
  String.ofList (cs.take (half - 1)) ++ "…" ++ String.ofList (cs.drop (cs.length - half))

/-- How many bodies of `s` are still to come. -/
def Shape.coming (s : Shape) : Nat := (s.bodies.filter (·.state == .coming)).size

/-- The names of the bodies of `s` that are hidden. -/
def Shape.hiddenNames (s : Shape) : Array String :=
  (s.bodies.filter (!·.visible)).map (·.name)

/-- `s` with the bodies named in `names` hidden and the others shown. Its box holds the bodies that
are shown, or stays as it is when that is none. -/
def Shape.hiding (s : Shape) (names : Array String) : Shape := Id.run do
  if s.hiddenNames.isEmpty && !s.bodies.any (names.contains ·.name) then return s
  let mut (tri, seg) := (0, 0)
  let mut bodies := Array.mkEmpty s.bodies.size
  let mut box? : Option Box := none
  for b in s.bodies do
    let visible := !names.contains b.name
    bodies := bodies.push { b with visible, drawTri := tri, drawSeg := seg }
    if visible then
      (tri, seg) := (tri + b.triCount, seg + b.segCount)
      if let some x := b.box? then box? := some ((box?.map (Pick.join · x)).getD x)
  return { s with bodies, box := box?.getD s.box }

/-- The triangles and the polylines of the bodies shown, as the 3D pass draws them. -/
def Shape.drawn (s : Shape) : Array UInt32 × Array FloatArray := Id.run do
  if s.bodies.all (·.visible) then return (s.tris, s.edges)
  let mut tris := #[]
  for b in s.bodies do
    if b.visible then
      tris := tris ++ s.tris.extract (3 * b.firstTri) (3 * (b.firstTri + b.triCount))
  let mut edges := #[]
  for h : i in [0:s.edges.size] do
    if s.edgeShown i then edges := edges.push s.edges[i]
  return (tris, edges)

/-- The first triangle of the face `i` in the mesh of the 3D pass and how many it has; `none` for a
face that is not there or not shown. -/
def Shape.drawnFace? (s : Shape) (i : Nat) : Option (Nat × Nat) := do
  let f ← s.faces[i]?
  match s.bodies[f.body]? with
  | none => return (f.firstTri, f.triCount)
  | some b => if b.visible then some (f.firstTri - b.firstTri + b.drawTri, f.triCount) else none

/-- The first segment of the edge `i` in the mesh of the 3D pass and how many it has. An edge of no
body comes after those of all bodies. -/
def Shape.drawnEdge? (s : Shape) (i : Nat) : Option (Nat × Nat) := do
  let e ← s.edgeParts[i]?
  match s.bodies[e.body]? with
  | none =>
    let hidden := s.bodies.foldl (fun n b => if b.visible then n else n + b.segCount) 0
    return (e.firstSeg - hidden, e.segCount)
  | some b => if b.visible then some (e.firstSeg - b.firstSeg + b.drawSeg, e.segCount) else none

/-- A body as a list or a tree shows it. -/
structure BodyRow where
  /-- Its name: what a command about it takes. -/
  name : String
  /-- The name as it is shown. -/
  title : String
  /-- Its color, `0xRRGGBB`. -/
  color : UInt32
  /-- True when the file gives it that color, false for a default one. -/
  own : Bool
  /-- False while it is hidden. -/
  visible : Bool
  /-- What the view has of it. -/
  state : BodyShown
  /-- What the CAD worker says of it. -/
  message : String
  /-- True while a part of it is selected. -/
  selected : Bool := false
  deriving Repr, BEq, Inhabited

/-- What a row says of its body beside the name. -/
def BodyRow.note (r : BodyRow) : String :=
  let state := match r.state with
    | .drawn => []
    | .coming => ["being drawn"]
    | .failed => ["not drawn"]
  ", ".intercalate <| (if r.visible then [] else ["hidden"]) ++ state ++
    (if r.message.isEmpty then [] else [r.message])

/-- The bodies of `s` in their order; none for a single solid. `parts` are the parts selected. -/
def Shape.bodyRows (s : Shape) (parts : Array Part := #[]) : Array BodyRow :=
  let chosen := parts.filterMap s.bodyOf?
  s.bodies.mapIdx fun i b =>
    { name := b.name, title := b.shown, color := b.color, own := b.ownColor?.isSome,
      visible := b.visible, state := b.state, message := b.message, selected := chosen.contains i }

end Ideil.UI.Cad
