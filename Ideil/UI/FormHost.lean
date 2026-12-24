/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.Form.Basic
import Ideil.UI.State

/-!
# What holds a form

When a tab of its document is on screen as rows, the open form is a block below one of the rows.
Otherwise it stands over the picture of the CAD view. `Ideil/UI/FormPlace.lean` has its place in
points.

## References

* `docs/design/form.md`: the form.
-/

namespace Ideil.UI

/-- What holds the open form, and the editor group of it: `other` is true for the group without the
focus. -/
inductive FormHost where
  /-- A row of the document. -/
  | row (other : Bool)
  /-- The picture of the CAD view. -/
  | picture (other : Bool)
deriving BEq, Repr

namespace State

/-- What holds the open form; `none` when it is not on screen. It can be scrolled out of sight in the
rows. -/
def formHost? (s : State) : Option FormHost := do
  let f ← s.form?
  if s.mode == .help then none
  let rows (s : State) : Bool := s.cur.kind == .text && s.cur.doc.path == f.src && s.asRows
  if rows s then return .row false
  if s.isSplit && rows s.swapped then return .row true
  if s.cur.kind == .cad f.src then return .picture false
  if s.otherCur?.any (·.kind == .cad f.src) then return .picture true
  none

/-- True while the open form has a place in the window. -/
def formShown (s : State) : Bool := s.formHost?.isSome

/-- True while the open form takes the keys. -/
def formHasKeys (s : State) : Bool :=
  s.form?.any (·.focused) && s.overlay.isNone && s.dialog?.isNone && s.mode == .normal &&
    s.formShown && s.isGui

end State

end Ideil.UI
