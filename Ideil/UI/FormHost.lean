/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.Form.Geo
import Ideil.UI.RunCad

/-!
# Where a form stands

The one place that says where the open form is. The form stands at the left edge of the picture of
the CAD view of its document, in either editor group. Painting, the pointer, the caret and the keys
ask `State.formPlace?`.

## References

* `docs/design/form.md`: the form.
-/

namespace Ideil.UI

namespace State

/-- The space between the edge of the picture and the form, in points. -/
def formMargin : Nat := 8

/-- True when the active tab of the focused group of `s` is the CAD view of `src`. -/
private def showsCad (s : State) (src : System.FilePath) : Bool := s.cur.kind == .cad src

/-- True while the open form is on screen: its CAD view is the active tab of an editor group, and no
page is over the window. -/
def formShown (s : State) : Bool :=
  match s.form? with
  | none => false
  | some f => s.mode != .help && (s.showsCad f.src || s.otherCur?.any (·.kind == .cad f.src))

/-- Where the open form stands in the layout `l` of `s`; `none` when it is not on screen, and
without pixel chrome. -/
def formPlace? (s : State) (l : Layout := layout s) : Option Form.Place := do
  let f ← s.form?
  if !s.formShown then none
  let (t, l) := if s.showsCad f.src then (s, l) else (s.swapped, layout s.inactiveLook)
  let r ← RunCad.picturePt? l (RunCad.deviceRows t.cur.cad)
  let w := min PxForm.width (r.w - min r.w (2 * formMargin))
  let h := min (PxForm.height s f w) (r.h - min r.h (2 * formMargin))
  return { x := r.x + formMargin, y := r.y + formMargin, w, h, clip := r }

/-- True while the open form takes the keys. -/
def formHasKeys (s : State) : Bool :=
  s.form?.any (·.focused) && s.overlay.isNone && s.dialog?.isNone && s.mode == .normal &&
    s.formShown && s.isGui

end State

namespace PxForm

open Ideil.UI.VM

/-- The open form in its place. -/
structure Frame where
  /-- The form. -/
  form : Form
  /-- Its place. -/
  place : Form.Place
  /-- Its layout. -/
  sheet : Sheet
  /-- The lower edge of the window. -/
  bottom : Nat
  /-- Its targets in window points. -/
  hits : Hits Target
deriving Inhabited

/-- The frame of the open form, `none` when it is not on screen. -/
def frame? (s : State) (l : Layout := layout s) : Option Frame := do
  let f ← s.form?
  let place ← s.formPlace? l
  let px ← l.px
  let bottom := px.status.y + px.status.h
  let sh := sheet s f place.w
  return { form := f, place, sheet := sh, bottom, hits := hits f sh place bottom }

end PxForm

end Ideil.UI
