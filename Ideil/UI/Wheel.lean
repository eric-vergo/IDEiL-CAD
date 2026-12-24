/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.Term.Input

/-!
# The wheel: one path from a scroll event to a scroll distance

Each surface that scrolls turns a wheel event into rows with `WheelState.take`. Thus a notch scrolls
the same distance everywhere, and nothing is lost. These surfaces are the editor in both axes and
both groups, and the infoview. Also the lists and build output of the panel, the Explorer tree and
the terminal. Also Welcome, the popups, the pickers, the tab strip, the key reference and the list
of the theme editor.

**Distance**, as the scrollable element of VS Code calculates it:

* A mouse notch is 50 points (`notchU`).
* A precise (trackpad) delta scrolls 1.25 points for each point (`trackpadPct`).
* Option (Alt) multiplies by 5 (also in the terminal).
* Only the predominant axis of the event scrolls. The C layer delivers both axes of one OS event.
  `IdeilGui.Mouse.decode` keeps the larger, and records the other as `Mouse.cross`.

Smooth scroll is off by default, as in the editor of VS Code.

**Rows.** Until the surfaces scroll by points, the distance is applied in whole rows of the row
height of the surface (`lineU`). The remainder is carried to the next event of the same surface and
axis (`advance`). Thus N notches move N × 50 points to inside one row, for any row height.

A small event in the direction of the movement that will move nothing rounds to one row away from
zero. VS Code says: "otherwise low speed scrolling will never scroll". The overshoot is carried as a
negative remainder, so a slow stream still moves exactly its distance.
`IdeilProofs.UI.Wheel.advance_total` proves the arithmetic of the remainder: rows × row height +
remainder = the remainder before + the distance of the event.

**Notch or precise.** The mouse word of a scroll event carries only the delta (a precise delta
times 0.1). It does not carry the precise and phase flags of the event (the native view gives the
phase to the frame trace only). IDEiL infers the kind from the shape of the deltas, with a port of
the `MouseWheelClassifier` of VS Code (`accept`, `isPhysical`):

* It keeps the last five events, each with a score. Both axes give a trackpad. A delta that is not
  an integer is more probably a trackpad. A multiple of the previous delta is more probably a wheel.
* The scores are averaged with weights ½, ¼, and so on.
* A score of at most ½ is a physical wheel.

A delta of unknown size (`Mouse.amount` 0: an SGR report of a terminal, a scripted `wheel` step) is
one notch.

Units: distances are in wheel units of 1/600 point (`unitsPerPt`). A notch, three terminal rows,
four terminal columns and the tenth of a point of a trackpad at 1.25 are all whole numbers of them.
Thus nothing drifts. Event sizes are in hundredths of a scroll step (`Mouse.amount`: a notch is
100, and a precise delta of p points is 10 × p).

## Main definitions

* `unitsPerPt`, `notchU`, `trackpadPct`, `preciseU`, `fastFactor`, `cellRowU`, `cellColU`: the
  constants. Also the row heights of the pixel surfaces (`pickRowPt` and others).
* `Surface`: the surfaces that scroll, the key of the carried remainder.
* `Item`, `scoreOf`, `weighted`, `isPhysical`: the classifier.
* `distanceU`, `advance`: the distance of an event, and its rows with the remainder.
* `WheelState`, `WheelState.accept`, `WheelState.take`: the state that the reducer keeps.

## References

The constants and the classifier are ported (the logic, not the text) from Code-OSS:
`src/vs/base/browser/ui/scrollbar/scrollableElement.ts` (`MouseWheelClassifier`,
`SCROLL_WHEEL_SENSITIVITY`, `_onMouseWheel`) and `src/vs/base/browser/mouseEvent.ts`, commit
`ba311972`. Copyright (c) 2015 - present Microsoft Corporation, MIT license (`docs/THIRD-PARTY.md`,
"VS Code layout and scrolling logic (ported)"). The decision: `docs/design/scrolling.md`.
-/

namespace Ideil.UI

open Ideil.Term

namespace Wheel

/-- The wheel units in a point: 600. Thus a notch, a third and a quarter of it, and the tenth of a
point of a trackpad at `trackpadPct` are whole numbers. -/
def unitsPerPt : Nat := 600

/-- One mouse notch: 50 points (the `SCROLL_WHEEL_SENSITIVITY` of VS Code), in wheel units. -/
def notchU : Nat := 50 * unitsPerPt

/-- The points scrolled for each point of a precise (trackpad) delta, in percent: 125, the apparent
speed of VS Code.

The figure is inferred, not measured. Chromium reports the pixels of a trackpad. The scrollable
element of VS Code divides them by 40 (`deltaY / 40`), and scrolls 50 pixels for each unit, so 1.25
pixels for each pixel. No trackpad was measured against VS Code (its harness posts only notches). -/
def trackpadPct : Nat := 125

/-- The wheel units for each hundredth of a scroll step of a precise delta. The native view
multiplies a precise delta of p points by 0.1, so p points arrive as 10 × p hundredths of a step.
Each is a tenth of a point times `trackpadPct`. -/
def preciseU : Nat := unitsPerPt * trackpadPct / 1000

/-- Option (Alt) multiplies the distance (the `fastScrollSensitivity` of VS Code). -/
def fastFactor : Nat := 5

/-- A terminal cell row (no point size): three rows for each notch. -/
def cellRowU : Nat := notchU / 3

/-- A terminal cell column: four columns for each notch (the horizontal wheel). -/
def cellColU : Nat := notchU / 4

/-- The row height of the pixel quick pick in points (`PxPick.rowH`). The module of the wheel is
below the painters, and a test keeps the two equal. -/
def pickRowPt : Nat := 22

/-- The row height of the pixel context menu in points (`PxMenu.rowH`). -/
def menuRowPt : Nat := 24

/-- The row height of the pixel key reference in points (`PxHelp.rowH`). -/
def helpRowPt : Nat := 22

/-- The list row height of the pixel theme editor in points (`PxThemeEd.rowH`). -/
def themeRowPt : Nat := 22

/-- The item row height of the pixel Welcome page in points (`PxWelcome.rowH`). -/
def welcomeRowPt : Nat := 24

/-- The memory of the classifier (VS Code keeps five events). -/
def ringSize : Nat := 5

/-- A surface that scrolls: the key of the carried remainder. An event on another surface, or on the
other axis, starts from zero. -/
inductive Surface
  /-- The editor of group `g`, vertically. -/
  | editor (g : Nat)
  /-- The editor of group `g`, sideways (the horizontal wheel, Shift-wheel). -/
  | editorCols (g : Nat)
  /-- The infoview. -/
  | infoview
  /-- The output of the build panel. -/
  | panelBuild
  /-- A panel list (Problems, References, Search results, Audit, Sorries). -/
  | panelList
  /-- The Explorer tree. -/
  | tree
  /-- The OUTLINE section. -/
  | outline
  /-- The scrollback of the terminal (or the keys that it sends in the alternate screen). -/
  | terminal
  /-- The rows of the scratchpad. -/
  | scratch
  /-- The Welcome page. -/
  | welcome
  /-- The quick pick and the other pickers. -/
  | pick
  /-- The completion popup. -/
  | completion
  /-- The hover box. -/
  | hover
  /-- A context menu taller than its box. -/
  | menu
  /-- The key reference. -/
  | help
  /-- The slot list of the theme editor. -/
  | themeList
  /-- The color picker of the theme editor (a spinner: steps of value, not rows). -/
  | picker
  /-- An image tab (zoom steps). -/
  | image
  /-- The tab strip (points). -/
  | tabStrip
  /-- The Library page. -/
  | library
  /-- The body of a dialog that is taller than its box (`PxDialog.scrollMax`). -/
  | dialog
  /-- The fields of the form of an operation (points). -/
  | form
deriving BEq, Repr, Inhabited

/-! ### The classifier -/

/-- One event as the classifier remembers it: the sizes of both axes (hundredths of a step), and its
score in quarters. A score of 0 is a physical wheel, … 4 is a trackpad. -/
structure Item where
  /-- The horizontal size. -/
  x : Nat
  /-- The vertical size. -/
  y : Nat
  /-- The score in quarters, 0 … 4. -/
  score : Nat := 0
deriving BEq, Repr, Inhabited

/-- True if a size is an integer number of steps (the `_isAlmostInt` of VS Code: inside 0.01). -/
def whole (a : Nat) : Bool := a % 100 == 0

/-- The `_computeScore` of VS Code, in quarters:

* both axes → 4 (a trackpad);
* otherwise 2, plus 1 for a size that is not an integer. Less 2 when both axes are multiples of the
  axes of the previous event (each at least one step).
* clamped to 0 … 4.

There is one deviation: the multiple rule counts only between two events of whole steps (the deltas
of a wheel are whole). VS Code only picks smooth or immediate scroll by the verdict. Here it picks
the distance (a step is 50 points or 10). A trackpad delta can be a multiple of 10 points after a
small one (3.0 steps after 0.1). With the rule as written, such a delta will count as a wheel. So
will a small one after it (0.9 after 1.0). It will move five times too far. -/
def scoreOf (it : Item) (prev? : Option Item) : Nat :=
  if it.x > 0 && it.y > 0 then 4 else
  let s := 2 + (if whole it.x && whole it.y then 0 else 1)
  match prev? with
  | none => s
  | some p =>
    if !(whole p.x && whole p.y && whole it.x && whole it.y) then s else
    let mnx := max (min it.x p.x) 100
    let mny := max (min it.y p.y) 100
    if (max it.x p.x) % mnx == 0 && (max it.y p.y) % mny == 0 then s - min s 2 else s

/-- The weighted score in sixteenths. The newest event (the head of the list) weighs ½, the next ¼,
and so on. The oldest has the weight that is left (the `isPhysicalMouseWheel` loop of VS Code). `k`
is the index of the newest event. -/
def weighted : List Item → Nat → Nat
  | [], _ => 0
  | [i], k => i.score * (16 / 2 ^ k)
  | i :: rest, k => i.score * (16 / 2 ^ (k + 1)) + weighted rest (k + 1)

/-- True if the events come from a physical wheel: the weighted score is at most ½ (8 sixteenths × 4
quarters = 32). With no events yet, it is false, as in VS Code. -/
def isPhysical (ring : List Item) : Bool :=
  !ring.isEmpty && weighted ring 0 ≤ 32

/-! ### Distance and rows -/

/-- The distance of one event of `amount` hundredths of a step (0 is one notch), in wheel units. A
notch is `notchU` for each step, and a precise delta is 1.25 points for each point (`preciseU`).
`fast` (Option) multiplies by 5. -/
def distanceU (amount : Nat) (physical fast : Bool) : Nat :=
  let d := if amount == 0 then notchU else
    if physical then amount * notchU / 100 else amount * preciseU
  if fast then d * fastFactor else d

/-- The rows by which a signed distance `d` moves a surface whose rows are `lineU` high, and the new
remainder. This starts from the remainder `acc` carried so far.

* The rows are the whole rows of `acc + d`, toward zero.
* When that is none, but the total goes in the direction of `d`, the result is one row (rounded away
  from zero). Then the overshoot is carried. -/
def advance (acc d : Int) (lineU : Nat) : Int × Int :=
  let l : Int := max lineU 1
  let t := acc + d
  let n := t.tdiv l
  let n := if n == 0 && t * d > 0 then (if d > 0 then 1 else -1) else n
  (n, t - n * l)

end Wheel

/-- What the reducer keeps of the wheel: the last events and verdict of the classifier. Also the
remainder carried for the surface and axis that took the last event. -/
structure WheelState where
  /-- The last events, newest first (at most `Wheel.ringSize`). -/
  ring : List Wheel.Item := []
  /-- True if the last event came from a physical wheel (`Wheel.isPhysical` after it). -/
  physical : Bool := true
  /-- The remainder in wheel units (signed: + is down or right). -/
  acc : Int := 0
  /-- The surface to which the remainder belongs. -/
  at? : Option Wheel.Surface := none
deriving Repr, Inhabited

namespace WheelState

/-- True if `m` is a wheel event. -/
def isWheel (m : Mouse) : Bool :=
  m.kind == .wheelUp || m.kind == .wheelDown || m.kind == .wheelLeft || m.kind == .wheelRight

/-- The classifier takes one OS event (`m`, its predominant axis, with `Mouse.cross` the other
axis). It is called one time for each event, before any surface takes it (`State.update`). Other
events do not change the state. -/
def accept (w : WheelState) (m : Mouse) : WheelState :=
  if !isWheel m then w else
  let a := if m.amount == 0 then 100 else m.amount
  let vertical := m.kind == .wheelUp || m.kind == .wheelDown
  let it : Wheel.Item := if vertical then { x := m.cross, y := a } else { x := a, y := m.cross }
  let it := { it with score := Wheel.scoreOf it w.ring.head? }
  let ring := (it :: w.ring).take Wheel.ringSize
  { w with ring, physical := Wheel.isPhysical ring }

/-- The signed distance of the event in wheel units (+ is down or right). `fast` lets Option
multiply it. -/
def distance (w : WheelState) (m : Mouse) (fast : Bool := true) : Int :=
  -- an eased notch's frame (`Mouse.easedPt`): its points as they are
  let d : Int := if m.easedPt > 0 then m.easedPt * Wheel.unitsPerPt else
    Wheel.distanceU m.amount (m.amount == 0 || w.physical) (fast && m.mods.alt)
  if m.kind == .wheelUp || m.kind == .wheelLeft then -d else d

/-- Surface `sf`, whose rows are `lineU` wheel units high, takes wheel event `m`. The value is the
rows to move (signed: + is down or right), and the state with the new remainder. Use `fast := false`
for a surface where Option keeps its own meaning. -/
def take (w : WheelState) (sf : Wheel.Surface) (m : Mouse) (lineU : Nat) (fast : Bool := true) :
    Int × WheelState :=
  let acc := if w.at? == some sf then w.acc else 0
  let (n, rem) := Wheel.advance acc (w.distance m fast) lineU
  (n, { w with acc := rem, at? := some sf })

end WheelState

end Ideil.UI
