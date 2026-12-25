/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/

/-!
# What a click on a part can write

A click in the picture means an edge or a face at a place of the scene. The document says which one
is meant by a *pick*: a term with names of faces, such as `.edge "base.top" "base.right"`. leancad
alone knows whether a pick tells an edge from all others, so the CAD worker gives for each edge and
face of a solid the pick to write, tried against the solid, or the sentence that says why there is
none (`Ideil.Engine.FeatureAnswer`).

The places are those of the scene: of a part of several bodies the edges of the first body come
first, then those of the second.

## Main definitions

* `Ideil.Core.Cad.PickText`: a pick, or why there is none.
* `Ideil.Core.Cad.EdgeWay`, `Ideil.Core.Cad.FaceWay`: what is known of an edge and of a face.
* `Ideil.Core.Cad.PartPicks`: all of a part.

## References

* `docs/design/form.md`: the form that takes the clicks.
-/

namespace Ideil.Core.Cad

/-- A pick as the source writes it, or why none means the part. -/
structure PickText where
  /-- The term, empty when there is none. -/
  text : String := ""
  /-- Why there is none, in a sentence; empty with a term. -/
  why : String := ""
  deriving Repr, BEq, Inhabited

/-- A pick that takes several edges at once. -/
structure GroupPick where
  /-- The term, empty when there is none. -/
  text : String := ""
  /-- The places of the edges that it takes. -/
  edges : Array Nat := #[]
  deriving Repr, BEq, Inhabited

/-- A direction that a part of the solid gives. -/
structure Heading where
  /-- Three whole numbers as they are written, up to a common factor; none when the part is not flat
  or straight, or its direction has no such numbers. -/
  numbers : Array String := #[]
  /-- For a flat face the number `direction · point`, the same for each of its points; empty for an
  edge. -/
  level : String := ""
  deriving Repr, BEq, Inhabited

/-- An edge of the solid. -/
structure EdgeWay where
  /-- The pick for it alone. -/
  pick : PickText := {}
  /-- For an edge that cannot be told from others: the pick for all of them. -/
  group : GroupPick := {}
  /-- The places of the edges that run on smoothly from it, itself not among them. A round or a
  chamfer of the edge goes along them too. -/
  chain : Array Nat := #[]
  /-- Its direction. -/
  heading : Heading := {}
  /-- For an edge that runs straight out from the tip of a cone, between faces that all run to that
  tip: the first edge from the same tip. A ball of one size cannot roll along it, and a round whose
  radius grows from the tip can be made. -/
  tip? : Option Nat := none
  deriving Repr, BEq, Inhabited

/-- A face of the solid. -/
structure FaceWay where
  /-- The pick for it. -/
  pick : PickText := {}
  /-- The picks for its edges, one for each of its names: a face that lies in one plane
  with others and is one face with them has the edges of each. -/
  around : Array GroupPick := #[]
  /-- Its direction, out of the solid. -/
  heading : Heading := {}
  deriving Repr, BEq, Inhabited

/-- What a click on each edge and face of a solid can write. -/
structure PartPicks where
  /-- The edges, in the order of the scene. -/
  edges : Array EdgeWay := #[]
  /-- The faces, in the order of the scene. -/
  faces : Array FaceWay := #[]
  deriving Repr, BEq, Inhabited

/-- True when each place in `x` is one of its edges. -/
def PartPicks.closed (x : PartPicks) : Bool :=
  let ok (l : Array Nat) : Bool := l.all (· < x.edges.size)
  x.edges.all (fun e => ok e.chain && ok e.group.edges && e.tip?.all (· < x.edges.size)) &&
    x.faces.all fun f => f.around.all (ok ·.edges)

end Ideil.Core.Cad
