/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.RunCad

/-!
# The pointer over the picture of a CAD view

The layers of a CAD view (`Ideil.UI.Cad.Layer`) get each mouse event with the place of the pointer
in the view (`Cad.At`).

## Main definitions

* `Ideil.UI.Cad.At`: the place of the pointer.
* `Ideil.UI.State.cadAt?`: that place for a mouse event, `Ideil.UI.State.cadOver`: whether it is
  over the picture.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.UI

open Ideil.Term

/-- The pointer over the picture of a CAD view. -/
structure Cad.At where
  /-- The view's document. -/
  src : System.FilePath
  /-- Window points from the left. -/
  x : Float
  /-- Window points from the top. -/
  y : Float
  /-- The place in the view, in halves of its side (`Cad.Camera.project`). -/
  u : Float
  /-- See `u`. -/
  v : Float
  /-- One window point in the units of `u` and `v`. -/
  pt : Float
  deriving Repr, Inhabited

namespace State

/-- True when the active tab is a CAD view that takes the pointer and the keys: no dialog, overlay
or mode is over it. -/
def cadTakesInput (s : State) : Bool :=
  s.cur.kind.isCad && s.mode == .normal && s.overlay.isNone && s.dialog?.isNone

/-- The window point of the mouse event `m`: its own, else the middle of its cell. -/
def mousePt? (l : Layout) (m : Mouse) : Option (Nat × Nat) :=
  match m.pt with
  | some p => some p
  | none => l.px.map fun px =>
    let (x, y) := px.cellPt px.tiles m.col m.row
    (x + px.geom.cellW / 200, y + px.geom.cellH / 200)

/-- True when the window point `(x, y)` is over the picture of the active tab's CAD view. -/
def cadOver (s : State) (l : Layout) (x y : Nat) : Bool :=
  (RunCad.picturePt? l (RunCad.deviceRows s.cur.cad)).any (·.contains x y)

/-- The place of the window point `(x, y)` in the active tab's CAD view, also outside its picture;
`none` when the tab has no picture. -/
def cadAt? (s : State) (l : Layout) (x y : Nat) : Option Cad.At := do
  let src ← s.cur.kind.cadSrc?
  let g ← RunCad.geom? l s.cur.cad
  if !(g.side > 0) then none
  let (x, y) := (Float.ofNat x, Float.ofNat y)
  let (u, v) := g.toView x y
  return { src, x, y, u, v, pt := 2 * g.zoom / g.side }

end State

end Ideil.UI
