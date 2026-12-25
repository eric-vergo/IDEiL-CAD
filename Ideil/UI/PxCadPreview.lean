/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.CadDiff
import Ideil.UI.CadDrawn
import Ideil.UI.PxCadSelect

/-!
# What lies over the picture of a preview

While the picture of a CAD view shows a preview (`State.trialShown?`), a label in its lower left
corner says so, with the colours of what is added and of what is cut away. The parts of the
document's solid that are picked are drawn as lines, also where the preview has them no more: a
picked face by its edges.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.UI

open Ideil.Term

namespace PxCadPreview

/-- The size of the text of the label. -/
def textSize : Nat := 12

/-- The words of the label for the preview `r`, each with the mark whose colour stands before it. -/
def words (r : Cad.Tried) : Array (Option Cad.Mark × String) :=
  if r.same then #[(none, "Preview: the solid stays the same")] else
  let has (m : Cad.Mark) : Bool := r.marks.any (·.2 == m)
  #[(none, "Preview, not written")] ++
    (if has .added then #[(some .added, "added")] else #[]) ++
    (if has .cut then #[(some .cut, "cut away")] else #[]) ++
    (if has .inside then #[(some .inside, "inside"), (none, "the rest is outside")] else #[]) ++
    (if r.scene.scene.bodies.size > 1 then
      #[(none, s!"{r.scene.scene.bodies.size} bodies")] else #[])

/-- The label of the preview `r` in the lower left corner of the picture. -/
def label (s : State) (l : Layout) (r : Cad.Tried) : Array ChromeOp := Id.run do
  let some b := RunCad.picturePt? l s.cur.cad | return #[]
  let th := s.theme
  let (pad, box) := (8, 10)
  let ws := words r
  let width (t : String) : Nat := s.uiMetrics.widthPt textSize 400 t
  let w := ws.foldl (fun n (m, t) => n + width t + pad + (if m.isSome then box + 6 else 0)) pad
  let h := s.uiMetrics.lineBox textSize + 8
  if w + 16 > b.w || h + 16 > b.h then return #[]
  let (x, y) := (b.x + 8, b.y + b.h - h - 8)
  let bg := ThemePalette.solidBg th (th.bgOr .hover th.editor.bg)
  let mut out := #[ChromeOp.rect x y w h bg 4,
    .stroke x y w h (th.fgOr .hoverBorder th.dim.fg) 1 4]
  let mut at_ := x + pad
  for (m, t) in ws do
    if let some m := m then
      out := out.push (.rect at_ (y + (h - box) / 2) box box m.color 2)
      at_ := at_ + box + 6
    out := out.push (.text at_ (y + 4) t textSize (th.fgOr .hover th.editor.fg))
    at_ := at_ + width t + pad
  return out

/-- The lines `lines` of the scene `sc`, each in the colour of its mark, over the picture. -/
private def drawn (p : Cad.Pane) (g : Cad.Pane.Geom) (sc : Cad.SceneData)
    (lines : Array (FloatArray × Cad.Mark)) (width : Nat) : Array ChromeOp :=
  let only := { sc with scene := { sc.scene with edges := lines.map (·.1) } }
  let runs := { p with picture := none, overlay := .of only (.ofCamera p.camera) }.segments g
  (runs.zip lines).flatMap fun (run, _, m) =>
    run.filterMap fun (x0, y0, x1, y1) =>
      if x0 == x1 && y0 == y1 then none else some (.line x0 y0 x1 y1 m.color width)

/-- The outlines of the faces that the preview `r` cuts, also where the part hides them: the wall
of a hole lies inside the part. -/
def cuts (p : Cad.Pane) (g : Cad.Pane.Geom) (r : Cad.Tried) : Array ChromeOp :=
  let lines := r.marks.flatMap fun
    | (.face i, .cut) =>
      if !r.scene.scene.faceShown i then #[] else
      ((r.scene.scene.faces[i]?).map fun f =>
        (r.scene.scene.outline f p.camera.dir).map (·, Cad.Mark.cut)).getD #[]
    | _ => #[]
  drawn p g r.scene lines 1

/-- The parts picked in the scene of the document, as lines over the picture. -/
def picks (p : Cad.Pane) (g : Cad.Pane.Geom) : Array ChromeOp := Id.run do
  let some sc := p.shownScene? | return #[]
  let marks := p.sel.marks
  if marks.isEmpty then return #[]
  let parts := sc.scene.edgeParts
  let mut lines : Array (FloatArray × Cad.Mark) := #[]
  for h : i in [0:sc.scene.edges.size] do
    let own := marks.find? fun (q, _) => match q with
      | .edge e => e == i
      | .face f => (parts[i]?).any (·.faces.contains f)
    if let some (_, m) := own then lines := lines.push (sc.scene.edges[i], m)
  return drawn p g sc lines 2

/-- What a preview puts over the picture of the active tab's CAD view, drawn in `g`. -/
def ops (s : State) (l : Layout) (g : Cad.Pane.Geom) : Array ChromeOp :=
  match s.trialShown? s.cur.cad with
  | none => #[]
  | some r => cuts s.cur.cad g r ++ picks s.cur.cad g ++ label s l r

end PxCadPreview

end Ideil.UI
