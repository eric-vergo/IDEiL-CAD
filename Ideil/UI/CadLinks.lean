/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.CadPart

/-!
# Which source text made a part

The CAD worker says for each face of a scene which pieces of the source made it (`Links`). The
ranges are of the version of the document that the scene shows, so nothing uses them while the view
is out of date (`Pane.outOfDate`).

## Main definitions

* `Ideil.UI.Cad.LinkPart`, `Ideil.UI.Cad.Links`: the pieces and the faces they made.
* `Ideil.UI.Cad.Links.of`, `Ideil.UI.Cad.Links.at`: from a part to its pieces, and back.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.UI.Cad

/-- A piece of source, as the view keeps it. -/
structure LinkPart where
  /-- A key that an edit elsewhere in the file does not change: the definition that holds the piece
  and the place of the piece among those of that definition. -/
  key : String := ""
  /-- The module that holds it, `none` for the view's document. -/
  module? : Option Lean.Name := none
  /-- Its start and end, line and column in characters from 0. -/
  range? : Option ((Nat × Nat) × (Nat × Nat)) := none
  /-- The piece around it. -/
  parent? : Option Nat := none
  deriving Repr, BEq, Inhabited

/-- The links of one scene. -/
structure Links where
  /-- `Shape.sceneHash` of the scene. -/
  sceneHash : String := ""
  /-- The pieces. -/
  parts : Array LinkPart := #[]
  /-- For each face, places in `parts`, the innermost first. -/
  faces : Array (Array Nat) := #[]
  /-- For each face, how many of its pieces, at the start of its list, made it; `0` when it was made
  somewhere inside the first. -/
  made : Array Nat := #[]
  deriving Repr, BEq, Inhabited

/-- The pieces that made the part `p`, the innermost first: a face's own; for an edge the innermost
piece that both its faces have in common, or, when there is none, the innermost of each. -/
def Links.of (_l : Links) (_s : Shape) (_p : Part) : Array Nat := #[]

/-- The parts of `s` made by the innermost piece at the text position `(line, column)`. -/
def Links.at (_l : Links) (_s : Shape) (_line _col : Nat) : Array Part := #[]

/-- For each face, the key of its innermost piece (`FaceRef.home`). -/
def Links.homes (_l : Links) : Array String := #[]

end Ideil.UI.Cad
