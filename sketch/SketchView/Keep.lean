/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import SketchNumeric

/-!
# The choices that keep a sketch as it is drawn

A dimension can leave two positions for a point, and the exact solver refuses to guess
(`Sketch.Refusal.Kind.ambiguous`). The drawing already stands at one of them. This module looks for
the choices that hold in the drawing and that the solver can go on with, so that an editor can write
them into the source, where they stay when a number changes.

## Main definitions

* `SketchView.keep`: those choices.
-/

namespace SketchView

open Sketch

/-- The word of a choice in the source, and its points in the order of the statement. -/
def choiceWords : Choice → String × Array Nat
  | .left p a b => ("left", #[p, a, b])
  | .right p a b => ("right", #[p, a, b])
  | .ahead p a b => ("ahead", #[p, a, b])
  | .behind p a b => ("behind", #[p, a, b])
  | .east p a => ("east", #[p, a])
  | .west p a => ("west", #[p, a])
  | .north p a => ("north", #[p, a])
  | .south p a => ("south", #[p, a])

/-- The choices about the point `p` and the points `refs` that hold in a drawing with room to spare,
the ones about two points first. `at_` gives the places, and `least` is the least distance that
counts. -/
def holding (at_ : Nat → Option (Float × Float)) (least : Float) (p : Nat) (refs : List Nat) :
    List Choice :=
  let sides := refs.flatMap fun a => (do
    let (x, y) ← at_ p
    let (u, v) ← at_ a
    let across := if x - u > least then [Choice.east p a]
      else if u - x > least then [.west p a] else []
    let up := if y - v > least then [Choice.north p a]
      else if v - y > least then [.south p a] else []
    return across ++ up : Option (List Choice)).getD []
  let turns := refs.flatMap fun a => (refs.filter (a < ·)).filterMap fun b => do
    let (x, y) ← at_ p
    let (u, v) ← at_ a
    let (s, t) ← at_ b
    let (dx, dy) := (s - u, t - v)
    let far := (dx * dx + dy * dy).sqrt
    guard (far > least)
    let off := (dx * (y - v) - dy * (x - u)) / far
    if off > least then return .left p a b
    if off < -least then return .right p a b
    none
  sides ++ turns

/-- The most choices that `keep` tries for one point. -/
def maxTries : Nat := 200

/-- The choices, `fuel` of them at most, that hold in the drawing and with which the solver gets
past each point of `s` that has several positions. Empty when there is no such point, or when the
choices found do not lead to a sketch that is solved. -/
def keep (s : Sketch) (at_ : Nat → Option (Float × Float)) (least : Float) (fuel : Nat := 16) :
    List Choice :=
  go fuel s []
where
  /-- The search from the sketch `t`, which has the choices `found` already. -/
  go : Nat → Sketch → List Choice → List Choice
    | 0, _, _ => []
    | fuel + 1, t, found =>
      match t.solve with
      | .ok _ => found.reverse
      | .error r =>
        if r.kind != .ambiguous then [] else
        let points := (List.range t.entities.length).filter t.isPoint
        let asked := points.filter fun p => [" has ", " and "].any fun w =>
          r.message.startsWith (t.nameOf p ++ w)
        let tries := asked.flatMap fun p => holding at_ least p (points.filter (· != p))
        let next := (tries.take maxTries).find? fun c =>
          match ({ t with choices := t.choices ++ [c] } : Sketch).solve with
          | .ok _ => true
          | .error q => q.kind == .ambiguous && q.message != r.message
        match next with
        | some c => go fuel { t with choices := t.choices ++ [c] } (c :: found)
        | none => []

end SketchView
