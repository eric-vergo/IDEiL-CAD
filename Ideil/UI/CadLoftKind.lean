/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
/-!
# The kinds of a loft

The choices for a loft that have a command each, and what the CAD worker says of the choices for the
loft shown. This module imports nothing, so that the list of commands can import it.

## Main definitions

* `Ideil.UI.Cad.LoftKind`: a choice with a command.
* `Ideil.UI.Cad.LoftData`: the choices for the loft of a solid, and the call that they rewrite.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.UI.Cad

/-- A choice for a loft that has a command. -/
inductive LoftKind where
  /-- A smooth skin through all outlines. -/
  | smooth
  /-- A straight skin from each outline to the next. -/
  | straight
  /-- Corners matched with the least twist. -/
  | leastTwist
  /-- Points matched by their direction from the centre. -/
  | byDirection
  /-- Places matched as a list says. -/
  | byHand
  /-- Corners matched in their order. -/
  | inOrder
  /-- Corners matched from a numbered one on. -/
  | starting
  /-- The skin leaves the lowest outline as it comes. -/
  | lowerFree
  /-- The skin leaves the lowest outline at a right angle. -/
  | lowerSquare
  /-- The skin leaves the highest outline as it comes. -/
  | upperFree
  /-- The skin leaves the highest outline at a right angle. -/
  | upperSquare
  deriving Repr, BEq, Inhabited

namespace LoftKind

/-- Every kind. -/
def all : Array LoftKind :=
  #[.smooth, .straight, .leastTwist, .byDirection, .byHand, .inOrder, .starting, .lowerFree,
    .lowerSquare, .upperFree, .upperSquare]

/-- The name of the choice in the CAD worker's answer (`LoftChoice.id`). -/
def id : LoftKind → String
  | .smooth => "skin.smooth"
  | .straight => "skin.straight"
  | .leastTwist => "matching.leastTwist"
  | .byDirection => "matching.byDirection"
  | .byHand => "matching.byHand"
  | .inOrder => "matching.inOrder"
  | .starting => "matching.starting"
  | .lowerFree => "below.free"
  | .lowerSquare => "below.square"
  | .upperFree => "above.free"
  | .upperSquare => "above.square"

/-- The name of the choice, as the commands, the menu and the ring show it. -/
def word : LoftKind → String
  | .smooth => "Smooth Skin"
  | .straight => "Straight Skin"
  | .leastTwist => "Match: Least Twist"
  | .byDirection => "Match: By Direction"
  | .byHand => "Match: By Hand"
  | .inOrder => "Match: In Order"
  | .starting => "Match: Numbered Corners"
  | .lowerFree => "Lower End: Free"
  | .lowerSquare => "Lower End: Square"
  | .upperFree => "Upper End: Free"
  | .upperSquare => "Upper End: Square"

end LoftKind

/-- One choice for the loft shown. -/
structure LoftChoice where
  /-- Its name: the parameter of the call and the key of the value (`skin.straight`). -/
  id : String
  /-- Its title. -/
  title : String
  /-- True for a choice that is in force. -/
  now : Bool := false
  /-- Why it cannot be made. -/
  why? : Option String := none
  /-- The new text of the arguments of the call. -/
  newText : String := ""
  deriving Repr, BEq, Inhabited

/-- The choices for the loft of a solid. A place is a line and a column, both from 0. -/
structure LoftData where
  /-- The version of the view's text. -/
  version : Nat
  /-- The solid. -/
  decl : Lean.Name
  /-- The start of the call that makes the loft. -/
  call : Nat × Nat
  /-- The start and the end of the call's arguments. -/
  range : (Nat × Nat) × (Nat × Nat)
  /-- The choices. -/
  choices : Array LoftChoice := #[]
  deriving Repr, BEq, Inhabited

namespace LoftData

/-- The choice `k` of the loft. -/
def choice? (d : LoftData) (k : LoftKind) : Option LoftChoice := d.choices.find? (·.id == k.id)

/-- True if `k` is in force. -/
def has (d : LoftData) (k : LoftKind) : Bool := (d.choice? k).any (·.now)

/-- The one of `a` and `b` that is not in force; `a` when neither is. -/
def other (d : LoftData) (a b : LoftKind) : LoftKind := if d.has a then b else a

end LoftData

end Ideil.UI.Cad
