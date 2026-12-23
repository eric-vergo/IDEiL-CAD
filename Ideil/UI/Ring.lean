/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.Commands

/-!
# Rings of commands over a CAD view

A ring is a radial menu: eight round buttons around a point, and a stroke towards one of them runs
its command. This module is the pure part: the look and its bounds, which button a stroke marks,
where a ring is drawn, and what a release does. `Ideil.UI.RunRing` gives it the events of the
window, `Ideil.UI.PxRing` draws it, and `Ideil.UI.RingIcons` has the icons.

## The rules of the gesture

* The ring shows `Look.delayMs` after the press. A stroke before that already counts.
* The eight sectors are 45 degrees wide and centred on north, north-east, … north-west
  (`sector`, exact in whole numbers).
* A stroke counts from the press until the ring shows, and from the drawn centre after that
  (`Open.aim`). Near an edge of the view the ring is drawn moved inward (`place`), so the two points
  can differ.
* Nothing is marked while the pointer is less than `Look.deadZone` from the press, or from the point
  that strokes count from (`Open.markAt`). So a pointer that comes back cancels, and a press that
  lies under a button of its own ring does not run it.
* A release runs the marked command. With none marked, the ring of the right button opens the
  ordinary menu, unless the pointer was away from the press before; every other release does nothing
  (`Open.release`).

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
  /-- The name that the hub shows. -/
  name : String := command.title
  /-- Why the command can do nothing now: the place is dim, and choosing it says why. -/
  why? : Option String := none
  /-- True when what the command sets is in force. -/
  now : Bool := false
  deriving Repr, BEq, Inhabited

/-- A press that may open, or has opened, a ring. -/
structure Open where
  /-- Which. -/
  which : Which
  /-- Its name, which the hub shows while nothing is marked. -/
  title : String := ""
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
  /-- Where the pointer was last. -/
  at_ : Int × Int := press
  /-- When the ring showed. -/
  shownMs : Nat := 0
  /-- True for a ring that a command opened: no button is held, the arrow keys mark and Enter
  runs. -/
  byKey : Bool := false
  deriving Inhabited

/-! ## The look within bounds -/

/-- The margin between a drawn ring and the edge of the view, in points. -/
def margin : Nat := 4

/-- The width of the track outside the buttons, on each side, in points. -/
def trackPad : Nat := 4

/-- The bounds of a value of the look, by the name of its field: the smallest and the largest value
that a setting can give. -/
def Look.bounds : Array (String × Nat × Nat) :=
  #[("ringRadius", 60, 160), ("buttonSize", 24, 56), ("deadZone", 6, 40), ("track", 0, 1),
    ("labelSize", 10, 16), ("iconSize", 12, 28), ("opacityPct", 30, 100), ("backdropPct", 0, 80),
    ("border", 0, 3), ("shadowBlur", 0, 24), ("delayMs", 0, 1000), ("appearMs", 0, 500)]

/-- The look with the field `name` set to `v`, cut to its bounds; `none` for an unknown name. -/
def Look.set? (k : Look) (name : String) (v : Nat) : Option Look := do
  let (_, lo, hi) ← Look.bounds.find? (·.1 == name)
  let v := max lo (min hi v)
  match name with
  | "ringRadius" => some { k with ringRadius := v }
  | "buttonSize" => some { k with buttonSize := v }
  | "deadZone" => some { k with deadZone := v }
  | "track" => some { k with track := v != 0 }
  | "labelSize" => some { k with labelSize := v }
  | "iconSize" => some { k with iconSize := v }
  | "opacityPct" => some { k with opacityPct := v }
  | "backdropPct" => some { k with backdropPct := v }
  | "border" => some { k with border := v }
  | "shadowBlur" => some { k with shadowBlur := v }
  | "delayMs" => some { k with delayMs := v }
  | "appearMs" => some { k with appearMs := v }
  | _ => none

/-- The look with each value of `vs` set, and then fitted together: neighbouring buttons do not
overlap, and an icon stays inside its button. An unknown name changes nothing. -/
def Look.ofValues (vs : Array (String × Nat)) : Look :=
  let k := vs.foldl (init := ({} : Look)) fun k (n, v) => (k.set? n v).getD k
  -- neighbouring centres are 0.765 of the radius apart
  let b := min k.buttonSize (k.ringRadius * 3 / 4)
  { k with buttonSize := b, iconSize := min k.iconSize (b - min b 8) }

/-- From the centre to the outer edge of what is drawn, in points. -/
def Look.outer (k : Look) : Nat := k.ringRadius + (k.buttonSize + 1) / 2 + trackPad

/-- The room for a name in the hub, in points: between the buttons, less 6 points on each side
and the padding of the pill. -/
def Look.hubRoom (k : Look) : Nat :=
  let free := 2 * (k.ringRadius - min k.ringRadius (k.buttonSize / 2 + 6))
  max 10 (free - min free 16)

/-! ## Directions -/

/-- The square of the length of `(dx, dy)`. -/
def sq (dx dy : Int) : Int := dx * dx + dy * dy

/-- True if `(dx, dy)` is at least `d` long. -/
def far (d : Nat) (dx dy : Int) : Bool := sq dx dy ≥ (d * d : Nat)

/-- The place that lies in the direction `(dx, dy)` (window points: `dy` grows downwards), clockwise
from north. The sectors are 45 degrees wide and centred on the eight directions. A direction is in a
straight sector when its smaller part is less than `√2 - 1` of its larger one, that is, when
`(|dx| + |dy|)²` is less than twice the square of the larger part. No whole numbers but `(0, 0)` lie
on a border, since `√2` is irrational. `(0, 0)` gives north. -/
def sector (dx dy : Int) : Fin 8 :=
  let ax := dx.natAbs
  let ay := dy.natAbs
  let sum := (ax + ay) * (ax + ay)
  if sum ≤ 2 * (ay * ay) then (if dy ≤ 0 then 0 else 4)
  else if sum ≤ 2 * (ax * ax) then (if dx > 0 then 2 else 6)
  else if dx > 0 then (if dy < 0 then 1 else 3)
  else (if dy > 0 then 5 else 7)

/-- Where the middle of place `i` lies from the centre of a ring of radius `r` points, in hundredths
of a point. -/
def offset (r : Nat) (i : Fin 8) : Int × Int :=
  let a : Int := r * 100
  let d : Int := (r * 7071 + 50) / 100
  match i with
  | 0 => (0, -a) | 1 => (d, -d) | 2 => (a, 0) | 3 => (d, d)
  | 4 => (0, a) | 5 => (-d, d) | 6 => (-a, 0) | 7 => (-d, -d)

/-- Where the centre of a ring pressed at `(x, y)` is drawn in the view `(vx, vy, vw, vh)`: at the
press, moved inward so that the whole ring is inside with a margin. In a view too small for the
ring, along either axis, it is in the middle of that axis. -/
def place (k : Look) (view : Int × Int × Int × Int) (press : Int × Int) : Int × Int :=
  let (vx, vy, vw, vh) := view
  let need : Int := (k.outer + margin : Nat)
  let one (p v w : Int) : Int :=
    if w < 2 * need then v + w / 2 else max (v + need) (min (v + w - need) p)
  (one press.1 vx vw, one press.2 vy vh)

/-! ## A gesture -/

namespace Open

/-- The point that a stroke counts from: the press until the ring shows, then the drawn centre. -/
def aim (o : Open) : Int × Int := o.centre?.getD o.press

/-- The place that a pointer at `(x, y)` marks. Nothing is marked near the press or near the point
that strokes count from, and an empty place is never marked. -/
def markAt (k : Look) (o : Open) (x y : Int) : Option (Fin 8) :=
  let (ax, ay) := o.aim
  if !far k.deadZone (x - o.press.1) (y - o.press.2) || !far k.deadZone (x - ax) (y - ay) then none
  else
    let i := sector (x - ax) (y - ay)
    if o.slots[i].isSome then some i else none

/-- The gesture after the pointer moved through `trail` (oldest first) to `(x, y)`. -/
def move (k : Look) (o : Open) (trail : Array (Int × Int)) (x y : Int) : Open :=
  let out (p : Int × Int) : Bool := far k.deadZone (p.1 - o.press.1) (p.2 - o.press.2)
  { o with at_ := (x, y), left := o.left || trail.any out || out (x, y),
           marked? := o.markAt k x y }

/-- When the ring shows. -/
def dueMs (k : Look) (o : Open) : Nat := o.pressMs + k.delayMs

/-- The gesture with the ring shown at the time `now` in the view `view`. The mark follows from the
drawn centre. -/
def show_ (k : Look) (o : Open) (view : Int × Int × Int × Int) (now : Nat) : Open :=
  if o.centre?.isSome then o else
  let o := { o with centre? := some (place k view o.press), shownMs := now }
  { o with marked? := o.markAt k o.at_.1 o.at_.2 }

/-- The opacity of the shown ring at the time `now`, in percent: it appears over `Look.appearMs`,
fast at first. -/
def appearPct (k : Look) (o : Open) (now : Nat) : Nat :=
  if o.centre?.isNone then 0 else
  let t := now - min now o.shownMs
  if t ≥ k.appearMs then 100 else
  let r := k.appearMs - t
  100 - 100 * (r * r * r) / (k.appearMs * k.appearMs * k.appearMs)

/-- What the end of a gesture does. -/
inductive Outcome where
  /-- Run the command. -/
  | run (s : Slot)
  /-- Open the ordinary menu at the press. -/
  | menu
  /-- Nothing. -/
  | nothing
  deriving Repr, BEq, Inhabited

/-- The marked place, when it holds a command. -/
def slot? (o : Open) : Option Slot := o.marked?.bind fun i => o.slots[i]

/-- What the release of the button does. The caller moves the gesture to the place of the release
first (`move`). -/
def release (o : Open) : Outcome :=
  match o.slot? with
  | some s => .run s
  | none => if o.which == .context && !o.left then .menu else .nothing

/-! ### Arrow keys -/

/-- The place next to `i`, one step clockwise or back. -/
def next (i : Fin 8) (clockwise : Bool) : Fin 8 := if clockwise then i + 1 else i + 7

/-- The place that an arrow key towards `to` (0, 2, 4 or 6) marks: the place there when none is
marked or the opposite one is, and otherwise one step towards it on the shorter way. Empty places
are stepped over; with nothing on the way, the mark stays. -/
def arrow (o : Open) (to : Fin 8) : Open :=
  let from_ (i : Fin 8) (clockwise : Bool) : Option (Fin 8) := Id.run do
    let mut j := i
    for _ in [0:8] do
      if o.slots[j].isSome then return some j
      if j == to then return none
      j := next j clockwise
    return none
  let found := match o.marked? with
    | none =>
      -- an empty place there: the nearest one beside it
      ([to, to + 1, to + 7] : List (Fin 8)).find? fun j => o.slots[j].isSome
    | some i =>
      let d := to - i
      if d == 0 then some i
      else if d == 4 then if o.slots[to].isSome then some to else none
      else if d.val < 4 then from_ (next i true) true
      else from_ (next i false) false
  match found with
  | some j => { o with marked? := some j }
  | none => o

end Open

end Ideil.UI.Ring
