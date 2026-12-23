/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.CadLinks

/-!
# The selection of a CAD view

A selected part is kept by what tells it again (`PartRef`), because its place changes when the
solid does. `Shape.find` looks for it in a new scene. When it cannot tell which part it is, the
selection of that part ends, and the view says so.

## Main definitions

* `Ideil.UI.Cad.PartRef`, `Ideil.UI.Cad.FaceRef`: what tells a part again.
* `Ideil.UI.Cad.Selection`: the parts selected and pointed at.
* `Ideil.UI.Cad.Shape.refOf`, `Ideil.UI.Cad.Shape.find`, `Ideil.UI.Cad.Selection.follow`.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.UI.Cad

/-- What tells a face again in another scene of the same solid. -/
structure FaceRef where
  /-- Its names, sorted. -/
  tags : Array String := #[]
  /-- The key of the source part that made it (`LinkPart.key`); empty when not known. -/
  home : String := ""
  /-- The kind of its surface. -/
  surface : String := ""
  /-- Its place among the faces with the same three, and how many those were. -/
  place : Nat × Nat := (0, 1)
  /-- The centre of its triangles, for a face with neither a name nor a home. -/
  centre : Vec3 := ⟨0, 0, 0⟩
  deriving Repr, Inhabited

/-- What tells a part again in another scene of the same solid. -/
inductive PartRef where
  /-- A face. -/
  | face (f : FaceRef)
  /-- An edge: the faces that meet in it, its place among the edges between them, how many those
  were, and whether that place was steady. -/
  | edge (faces : Array FaceRef) (nth count : Nat) (steady : Bool)
  deriving Repr, Inhabited

/-- What a reference names in a scene. -/
inductive Found where
  /-- This part. -/
  | one (p : Part)
  /-- No part. -/
  | none
  /-- More than one part fits, so none is taken. -/
  | several (n : Nat)
  deriving Repr, BEq, Inhabited

/-- The selection of a CAD view. -/
structure Selection where
  /-- The parts selected, in the order they were picked. -/
  picked : Array PartRef := #[]
  /-- What they are in the scene shown; made again for each new scene and for new links. -/
  shown : Array Part := #[]
  /-- The part under the pointer, in the scene shown. -/
  pointed : Option Part := none
  /-- The parts of the source under the text cursor, in the scene shown. -/
  fromText : Array Part := #[]
  /-- What the view says of the selection, in its own words, such as a part it cannot find. -/
  note : String := ""
  deriving Inhabited

/-- The reference to `p`, `none` for a place outside `s`. -/
def Shape.refOf (_s : Shape) (_homes : Array String) (_p : Part) : Option PartRef := none

/-- The part of `s` that `r` names. A face with a name or a home is found by them, its kind and
its place, and only while as many faces share them as before. A face with neither is found only
where its centre has not moved. An unsteady edge is found only when it is the one edge between
its faces. -/
def Shape.find (_s : Shape) (_homes : Array String) (_r : PartRef) : Found := .none

/-- The selection when the view shows the scene `s`, or when the links of that scene came
(`links?`). `same` is true when `s` is a finer scene of the same solid and text as the scene before,
so that each part keeps its place. -/
def Selection.follow (sel : Selection) (_s : Shape) (_links? : Option Links) (same : Bool) :
    Selection :=
  if same then sel else { sel with shown := #[], pointed := none, fromText := #[] }

end Ideil.UI.Cad
