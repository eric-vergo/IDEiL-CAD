/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.Commands

/-!
# Rings of commands

A ring shows eight commands round the pointer while a button is held, and a stroke towards one runs
it. The state of a ring is pure data (`Open`), driven by the times and places of the events.

## Main definitions

* `Ideil.UI.Ring.Look`: the lengths and times.
* `Ideil.UI.Ring.Which`, `Ideil.UI.Ring.Slot`: a ring and its places.
* `Ideil.UI.Ring.Open`: a press that may open, or has opened, a ring.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.UI.Ring

/-- The look of the rings: lengths in points, times in milliseconds, opacities in percent. -/
structure Look where
  /-- From the centre to the middle of a button. -/
  ringRadius : Nat := 92
  /-- The diameter of a button. -/
  buttonSize : Nat := 36
  /-- A stroke counts from this length on. -/
  deadZone : Nat := 14
  /-- Draw the track under the buttons. -/
  track : Bool := true
  /-- The size of the name in the hub. -/
  labelSize : Nat := 12
  /-- The size of an icon. -/
  iconSize : Nat := 18
  /-- The opacity of the ring. -/
  opacityPct : Nat := 100
  /-- The opacity of the shade behind it. -/
  backdropPct : Nat := 0
  /-- The width of a button's border. -/
  border : Nat := 1
  /-- The blur of the shadow. -/
  shadowBlur : Nat := 8
  /-- From the press until the ring shows. -/
  delayMs : Nat := 160
  /-- From then until it is fully there. -/
  appearMs : Nat := 90
  deriving Repr, BEq, Inhabited

/-- Which ring. -/
inductive Which where
  /-- The user's ring of Ctrl+Shift+left (0), middle (1) or right (2). -/
  | user (i : Fin 3)
  /-- The ring of the right button held down, for what is under the pointer. -/
  | context
  deriving Repr, BEq, Inhabited

/-- One place of a ring; the places run clockwise from north. -/
structure Slot where
  /-- The command. -/
  command : Command
  /-- The name of its icon (`Ideil/UI/RingIcons.lean`). -/
  icon : String
  deriving Repr, BEq, Inhabited

/-- A press that may open, or has opened, a ring. -/
structure Open where
  /-- Which. -/
  which : Which
  /-- Its places; `none` is an empty one. -/
  slots : Vector (Option Slot) 8
  /-- Where the press was, in window points. -/
  press : Int × Int
  /-- When, on the clock of `Mouse.timeMs`. -/
  pressMs : Nat
  /-- The drawn centre, once the ring shows (moved inward near an edge of the view). -/
  centre? : Option (Int × Int) := none
  /-- The place marked. -/
  marked? : Option (Fin 8) := none
  /-- True once the pointer was outside the dead zone. -/
  left : Bool := false
  deriving Inhabited

end Ideil.UI.Ring
