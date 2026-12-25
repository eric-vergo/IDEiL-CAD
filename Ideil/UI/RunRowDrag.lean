/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.RunFeatureOps

/-!
# A feature dragged to another place

In the CAD layout a feature can be taken by the header of its row and let go above or below another
one. While the button is held, a thick line shows where the feature lands, and the message line says
it. When the button goes up, the CAD worker moves the definition in the text
(`Ideil.Core.Cad.FeatureEdit.move`), or refuses, with the reason in the row: nothing can stand above
what it uses. Escape, or letting go where no line is, leaves the part as it was.

## Main definitions

* `Ideil.UI.State.rowDragMouse`: the pointer while a row is held (`State.rowDrag?`).
* `Ideil.UI.State.rowDragKey`: Escape.
-/

namespace Ideil.UI

open Ideil.Core Ideil.Term
open Ideil.Core.Cad (Feature FeatureEdit)

namespace State

/-- The place where the row `d` lands under the pointer: above a feature that stands before it,
below one that stands after it. `none` over the row itself, and over a row without a feature. -/
private def rowLands? (s : State) (d : RowDrag) (m : Mouse) : Option (String × Bool) := do
  if s.cur.uid != d.uid then none
  let l := layout s
  if (← l.hit m.col m.row) != .text then none
  let r := s.textRowOf m
  let (i, _) ← s.rowPartAt? (r - min r l.text.y)
  let rows := s.cur.fold.rows
  let own ← rows.findIdx? (·.key == d.key)
  let to ← rows[i]?
  let fs ← (← s.cadPane? s.cur.doc.path).parts.list?
  if i == own || !fs.features.any (·.name == to.key) then none
  return (to.key, own < i)

/-- True when the pointer has moved far enough from the press of `d` to be no click. -/
private def leaves (d : RowDrag) (m : Mouse) : Bool :=
  let (x, y) := m.pt.getD (m.col, m.row)
  let far (a b : Nat) : Nat := max a b - min a b
  far x d.start.1 + far y d.start.2 > if m.pt.isSome then 4 else 0

/-- `s` with the row of `d` open or closed as it was before the press, and selected. -/
private def rowTaken (s : State) (d : RowDrag) : State :=
  match s.cur.fold.rows.findIdx? (·.key == d.key) with
  | some i => (s.clickRow i 2 d.start).selectRow i
  | none => s

/-- The mouse while the left button holds the row of a feature. -/
def rowDragMouse (s : State) (m : Mouse) : Option (State × Array Cmd) := do
  let d ← s.rowDrag?
  let ended := { s with rowDrag? := none }
  match m.kind, m.button with
  | .drag, .left =>
    if s.cur.uid != d.uid || !(d.moved || leaves d m) then return (s, #[])
    -- (a row that is dragged neither opens nor closes)
    let s := if d.moved then s else s.rowTaken d
    let over? := s.rowLands? d m
    let say := match over? with
      | some (to, below) => s!"{d.key} goes {if below then "below" else "above"} {to}"
      | none => ""
    return ({ s with rowDrag? := some { d with over?, moved := true } }.withMessage say,
      #[.redraw])
  | .release, _ =>
    let some (to, below) := d.over? | return (ended, #[.redraw])
    let ended := ended.withMessage ""
    let src := s.cur.doc.path
    match s.cadFeaturesNow? src with
    | none => return ended.say "The text of the part is being read. Drag the row once more."
    | some fs =>
      let decl? (n : String) : Option String :=
        (fs.features.find? (·.name == n)).map (·.decl.toString)
      if let some n := [d.key, to].find? fun n => (fs.features.filter (·.name == n)).size > 1 then
        return ended.say s!"There are several features called {n}: move it in the text"
      let some a := decl? d.key | return (ended, #[.redraw])
      let some b := decl? to | return (ended, #[.redraw])
      return ended.writeFeature src (FeatureEdit.move a b below)
  -- the pointer moves with no button down: the end of the drag was missed
  | .drag, .none => return (if d.moved then ended.withMessage "" else ended, #[.redraw])
  | _, _ => none

/-- Escape while a row is held leaves it where it is. -/
def rowDragKey (s : State) (k : Key) : Option (State × Array Cmd) := do
  let d ← s.rowDrag?
  if k != .esc || d.over?.isNone then none
  return ({ s with rowDrag? := none }.withMessage "", #[.redraw])

end State

end Ideil.UI
