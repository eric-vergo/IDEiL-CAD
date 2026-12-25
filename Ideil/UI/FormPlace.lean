/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.Form.Geo
import Ideil.UI.FormEdit
import Ideil.UI.FormHost
import Ideil.UI.PxRows
import Ideil.UI.RunCad

/-!
# Where a form stands

The one place that says where the open form is, in the host that `State.formHost?` names: a block
below a row of its document, which scrolls with the rows, or the left edge of the picture of the CAD
view. Painting, the pointer and the caret ask `State.formPlace?`.

## References

* `docs/design/form.md`: the form.
-/

namespace Ideil.UI

namespace State

/-- The space between the edge of the picture and the form, in points. -/
def formMargin : Nat := 8

/-- Where the open form stands in the layout `l` of `s`; `none` when it is not on screen, and
without pixel chrome. -/
def formPlace? (s : State) (l : Layout := layout s) : Option Form.Place := do
  let f ← s.form?
  let at_ (other : Bool) : State × Layout :=
    if other then (s.swapped, layout s.inactiveLook) else (s, l)
  match ← s.formHost? with
  | .row other =>
    let (t, l) := at_ other
    let b ← PxRows.blockPlace? t l
    return { x := b.x, y := b.y, w := b.w, h := b.h, clip := b.clip }
  | .picture other =>
    let (t, l) := at_ other
    let r ← RunCad.picturePt? l t.cur.cad
    let w := min PxForm.width (r.w - min r.w (2 * formMargin))
    let h := min (PxForm.height s f w) (r.h - min r.h (2 * formMargin))
    return { x := r.x + formMargin, y := r.y + formMargin, w, h, clip := r }

/-- The active tab of `t` with the room below a row that the form `f` wants in the layout `l`. The
row stays the one that has the form; at first it is that of the definition edited. For a new feature
it is the row behind which the feature is written: that of the feature named in the form
(`FormEdit.afterId`), else that of the last feature. For another form it is the selected row, else
the last. -/
private def formRoom (t : State) (l : Layout) (f : Form) : State := Id.run do
  let some c := l.px.bind (PxRows.column? t l) | return t
  let rows := t.cur.fold.rows
  if rows.isEmpty then return t
  -- (a row has the name that the text writes, which can be the end of the whole one)
  let own? := f.target?.bind fun d => rows.findIdx? fun r =>
    !r.key.isEmpty && (r.key == d || d.endsWith s!".{r.key}")
  let new? := if !f.spec.fields.any (·.id == FormEdit.afterId) then none else
    let after := f.values.text FormEdit.afterId
    let names := (((t.allDocs.find? (·.kind == .cad f.src)).bind (·.cad.parts.list?)).map
      (·.features.map (·.name))).getD #[]
    (Array.range rows.size).findRev? fun i =>
      let key := rows[i]!.key
      if after.isEmpty then names.contains key else
        !key.isEmpty && (key == after || after.endsWith s!".{key}")
  let i := ((((t.blockRow?.orElse fun _ => own?).orElse fun _ => new?).orElse
    fun _ => t.selectedRow?).getD (rows.size - 1))
  let w := c.w - min c.w 12
  let new := t.setRowBlock (some (i, PxForm.height t f w + 2 * PxRows.gap))
  -- the same room: the scroll stays the user's
  if new.cur.fold.rows.map (·.blockRows) == rows.map (·.blockRows) then t else new

/-- `s` with room for its form below a row when rows hold it, and with no such room in any other
tab. -/
def formBlock (s : State) : State := Id.run do
  let mut s := s
  let mut keep? := none
  match s.formHost?, s.form? with
  | some (.row false), some f =>
    s := s.formRoom (layout s) f
    keep? := some s.cur.uid
  | some (.row true), some f =>
    s := (s.swapped.formRoom (layout s.inactiveLook) f).swapped
    keep? := s.otherCur?.map (·.uid)
  | _, _ => pure ()
  if s.allDocs.any fun d => some d.uid != keep? && d.fold.rows.any (·.blockRows > 0) then
    let clear (d : EditorDoc) : EditorDoc :=
      if some d.uid == keep? then d else
        { d with fold := ({ d.fold with
            rows := d.fold.rows.map ({ · with blockRows := 0 }) } : Folding).remap }
    s := { s with docs := s.docs.map clear,
                  other? := s.other?.map fun g => { g with docs := g.docs.map clear } }
  return s

/-- `s` with the row that has the form on screen, when a row has it. -/
def formInView (s : State) : State :=
  let go (t : State) : State := (t.blockRow?.map t.revealRow).getD t
  match s.formHost? with
  | some (.row false) => go s
  | some (.row true) => (go s.swapped).swapped
  | _ => s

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
