/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.RunCad

/-!
# What is drawn for a CAD view

The picture of a CAD view shows the last scene of its document, or that of the preview of the open
form (`Cad.Trial`). `State.cadDrawn` gives the pane that is drawn. Clicks and the selection
stay with the scene of the document.

## References

* `docs/design/form.md`: the form and its preview.
* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.UI

namespace RunCadPreview

/-- What the picture is, while it shows a preview. -/
def labelText : String :=
  "Preview: what OK would write. Approximate: triangles and edges drawn by the GPU in floating \
  point"

/-- `labelText` for the CAD layout, whose rows are short. The whole text is its tooltip. -/
def shortLabel : String := "Approximate preview of what OK would write"

/-- How many bodies the preview `r` has, and how many of them are drawn while others come. -/
def bodiesText (r : Cad.Tried) : String :=
  let (n, coming) := (r.scene.scene.bodies.size, r.scene.scene.coming)
  if coming == 0 then s!"{n} bodies" else s!"{n - coming} of {n} bodies"

/-- The status row of a CAD view while it shows the preview `r`. -/
def statusText (r : Cad.Tried) : String :=
  if r.same then "The solid stays the same. Nothing is written yet." else
  let has (m : Cad.Mark) : Bool := r.marks.any (·.2 == m)
  if has .inside then
    "Yellow is the inside, the rest the outside. Swap sides changes the two about. Nothing is \
      written yet." else
  let what := match has .added, has .cut with
    | true, true => "Green is added and purple is cut away. "
    | true, false => "Green is added. "
    | false, true => "Purple is cut away. "
    | false, false => ""
  let n := r.scene.scene.bodies.size
  let bodies := if n > 1 then s!"{bodiesText r}, each in its color. " else ""
  s!"{what}{bodies}Nothing is written yet."

/-- The CAD view `p` with the scene of the preview `r` in the place of its own. -/
def drawn (p : Cad.Pane) (r : Cad.Tried) : Cad.Pane :=
  { p with scene := some r.scene, pick := some r.scene.decl, version := r.scene.version
           solids := #[{ decl := r.scene.decl }], sketch := {}, sel := {}, links := none
           picture := none, overlay := {}, dueAt := none, srcGone := false, failed := #[] }

/-- What the info rows of the view `p`, `w` columns wide, hold while it shows the preview `r`, with
the kinds of `RunCad.infoLines`. -/
def infoLines (p : Cad.Pane) (r : Cad.Tried) (w : Nat) : Array (String × Nat) :=
  let missing := RunCad.missingText (drawn p r)
  RunCad.wrapLines p (#[(if p.inLayout then shortLabel else labelText, 0)] ++
    (if missing.isEmpty then #[] else #[(missing, 4)]) ++ #[(statusText r, 1)] ++
    if RunCad.deviceRows p == 0 then #[] else #[(p.controller.text, 3)]) w

end RunCadPreview

namespace State

/-- The preview that the picture of the CAD view `p` shows, when it shows one. -/
def trialShown? (s : State) (p : Cad.Pane) : Option Cad.Tried := do
  let t ← s.trial?
  if t.src != p.src then none
  t.shown?

/-- What is drawn for the CAD view `p`: `p`, or `p` with the scene of the preview in the place of
its own. Only the drawing reads it. -/
def cadDrawn (s : State) (p : Cad.Pane) : Cad.Pane :=
  match s.trialShown? p with
  | none => p
  | some r => RunCadPreview.drawn p r

end State

end Ideil.UI
