/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import CadView.Cad.Mesh
import Ideil.UI.App.Cad

/-!
# A part with its source, its scene and its links

A block with holes, written as a user writes it (`Model.text`), with the scene that the tessellator
makes of it (`Model.shape`) and the links that say which piece of the text made each face
(`Model.links`). The kinds of the faces and the faces of the edges are worked out from the triangles
here, apart from the code that the application uses for them.
-/

namespace LeanTests.Support.CadModel

open LeanKernel Solid
open Ideil.UI Ideil.UI.Cad

/-- The faces of `s` that have a corner at `p`. -/
private def facesAt (s : Shape) (p : Vec3) : Array Nat :=
  let size := V.norm (V.sub s.box.hi s.box.lo)
  let at_ (q : Vec3) : Bool := V.norm (V.sub p q) ≤ 1e-7 * size
  (Array.range s.faces.size).filter fun i =>
    let f := s.faces[i]!
    (Array.range f.triCount).any fun k =>
      let (a, b, c) := Pick.corners s (f.firstTri + k)
      at_ a || at_ b || at_ c

/-- `s` with the kind of each face, told by its triangles when it has any, and the faces of each
edge: those with a corner at each of three points of it. -/
def withParts (s : Shape) : Shape := Id.run do
  let faces := s.faces.map fun f =>
    if f.triCount == 0 then f else
    { f with surface := if V.norm (s.faceMiddle f).2 > 0.99 then "plane" else "cylinder" }
  let mut edgeParts := #[]
  for i in [0:s.edgeParts.size] do
    let e := s.edges[i]!
    let n := e.size / 3
    let own := #[0, n / 3, n - 1].foldl (fun fs k =>
        fs.filter (facesAt s (Pick.point e k)).contains)
      (Array.range s.faces.size)
    let nth := (edgeParts.filter fun (o : EdgePart) => o.faces == own).size
    edgeParts := edgeParts.push { s.edgeParts[i]! with faces := own, nth, steady := true }
  return { s with faces, edgeParts }

/-- The scene of `solid` as the application keeps it, or why the kernel refuses it. -/
def sceneShape (solid : LeanKernel.Solid) (deviation : Float := 0.02) : Except String Shape := do
  let b ← (LeanKernel.Brep.make solid).mapError (·.why)
  return App.Cad.shapeOf (CadView.Cad.Mesh.sceneOf b deviation) "h"

/-- The scene of `solid` with its parts, or why the kernel refuses it. -/
def shapeOfSolid (solid : LeanKernel.Solid) (deviation : Float := 0.02) (hash : String := "h") :
    Except String Shape := do
  let b ← (LeanKernel.Brep.make solid).mapError (·.why)
  return withParts (App.Cad.shapeOf (CadView.Cad.Mesh.sceneOf b deviation) hash)

/-- A hole through the plate. -/
structure Hole where
  /-- Its place along the plate. -/
  x : Nat
  /-- Its place across the plate, in halves. -/
  y : Nat := 2
  /-- The name that the recipe gives it, if any. -/
  name : String := ""
  deriving Inhabited

/-- A plate of `length` by 2 by 1/2 with holes of radius 1/4. -/
structure Model where
  /-- Its length. -/
  length : Nat := 4
  /-- Its holes, in the order of the source. -/
  holes : Array Hole := #[{ x := 1 }, { x := 3 }]
  deriving Inhabited

namespace Model

/-- The solid. -/
def solid (m : Model) : LeanKernel.Solid :=
  cuts (block (vec 0 0 0) (vec (m.length : Rat) 2 (1 / 2)))
    (m.holes.toList.map fun h =>
      let y : Rat := h.y / 2
      cylinder (vec (h.x : Rat) y (-1)) (vec (h.x : Rat) y 1) (1 / 4))

/-- The lines before the block. -/
private def lead : List String :=
    ["import LeanKernel", "open LeanKernel Solid", "", "def plate : Solid :="]

/-- The text that makes the block. -/
def blockText (m : Model) : String := s!"(block (vec 0 0 0) (vec {m.length} 2 (1 / 2)))"

/-- The text that makes a hole. -/
def holeText (h : Hole) : String :=
  let t := s!"cylinder (vec {h.x} ({h.y} / 2) (-1)) (vec {h.x} ({h.y} / 2) 1) (1 / 4)"
  if h.name.isEmpty then t else s!"({t}).tagged \"{h.name}\""

/-- The source of the part. -/
def text (m : Model) : String :=
  "\n".intercalate <| lead ++ [s!"  cuts {m.blockText} ["] ++
    (m.holes.toList.map fun h => s!"    {holeText h},") ++ ["  ]", "", "#cad plate", ""]

/-- The line of the hole `i`, from 0. -/
def holeLine (_ : Model) (i : Nat) : Nat := lead.length + 1 + i

/-- The line of the block, from 0. -/
def blockLine (_ : Model) : Nat := lead.length

/-- The scene. -/
def shape (m : Model) : Except String Shape := do
  let s ← shapeOfSolid m.solid 0.02 s!"hash of {m.text.hash}"
  -- a name goes to the faces that its hole made
  let faces := s.faces.map fun f =>
    if f.surface != "cylinder" then f else
    let x := (s.faceMiddle f).1.x
    match m.holes.find? fun h => (h.x.toFloat - x).abs < 0.1 with
    | some h => if h.name.isEmpty then f else { f with tags := #[h.name] }
    | none => f
  return { s with faces }

/-- Which piece of the text made each face: the whole recipe, the block, then each hole, under keys
that count the pieces. -/
def links (m : Model) (s : Shape) : Links :=
  let last := m.holeLine m.holes.size
  let whole : LinkPart :=
    { key := "plate/0", range? := some ((m.blockLine, 2), (last, 3)) }
  let block : LinkPart :=
    { key := "plate/1", range? := some ((m.blockLine, 7), (m.blockLine, 7 + m.blockText.length)),
      parent? := some 0 }
  let holes := m.holes.mapIdx fun i h =>
    ({ key := s!"plate/{i + 2}", parent? := some 0,
       range? := some ((m.holeLine i, 4), (m.holeLine i, 4 + (holeText h).length)) } : LinkPart)
  { sceneHash := s.sceneHash, parts := #[whole, block] ++ holes, made := s.faces.map fun _ => 1,
    faces := s.faces.map fun f =>
      if f.surface != "cylinder" then #[1, 0] else
      let x := (s.faceMiddle f).1.x
      match m.holes.findIdx? fun h => (h.x.toFloat - x).abs < 0.1 with
      | some i => #[i + 2, 0]
      | none => #[0] }

end Model

/-- The faces of `s` for which `p` holds of the kind, the centre and the mean direction. -/
def facesWhere (s : Shape) (p : String → Vec3 → Vec3 → Bool) : Array Nat :=
  (Array.range s.faces.size).filter fun i =>
    let f := s.faces[i]!
    let (c, n) := s.faceMiddle f
    p f.surface c n

/-- The wall of the hole at `x`. -/
def bore (s : Shape) (x : Nat) : Array Nat :=
  facesWhere s fun k c _ => k == "cylinder" && (c.x - x.toFloat).abs < 0.1

/-- The plane face that looks along `d`. -/
def planeTo (s : Shape) (d : Vec3) : Array Nat :=
  facesWhere s fun k _ n => k == "plane" && V.dot n d > 0.99

end LeanTests.Support.CadModel
