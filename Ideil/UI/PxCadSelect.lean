/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.CadWords
import Ideil.UI.View

/-!
# The selection of a CAD view in pixels

Over the picture of the CPU, the marked faces (`Cad.Selection.fill`) and the marked edges; the 3D pass
draws its own marks (`PxCad.GpuView.marks`). Over both, the name of the part under the pointer beside
it.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.UI

open Ideil.Term

namespace PxCadSelect

/-- The opacity of a marked face over the picture, out of 255: its shades show through a little. -/
def faceAlpha : Nat := 215

/-- The width of a marked edge, in points. -/
def edgeWidth : Nat := 3

/-- The size of the text beside the pointer. -/
def tipSize : Nat := 12

/-- `x` in hundredths of a point. -/
private def hund (x : Float) : Int := Cad.roundInt (x * 100)

/-- The marked faces: a rule for each run of the grid over the view's square. -/
def faces (p : Cad.Pane) (g : Cad.Pane.Geom) : Array ChromeOp :=
  let f := p.sel.fill
  if f.cells == 0 || p.gpuWanted then #[] else
  let k := g.side / Float.ofNat f.cells
  f.runs.map fun (strong, y, x0, x1) =>
    let (l, r) := (hund (g.sx + Float.ofNat x0 * k), hund (g.sx + Float.ofNat x1 * k))
    let (t, b) := (hund (g.sy + Float.ofNat y * k), hund (g.sy + Float.ofNat (y + 1) * k))
    let c := (if strong then Cad.Mark.selected else .pointed).color
    .rule l t (r - l).toNat (b - t).toNat c faceAlpha

/-- The marked edges, where the picture shows them. -/
def edges (p : Cad.Pane) (g : Cad.Pane.Geom) : Array ChromeOp :=
  if p.gpuWanted then #[] else
  let marks := p.sel.marks.filter (·.1 matches .edge _)
  if marks.isEmpty then #[] else
  let runs := p.segments g
  marks.flatMap fun (q, m) => match q with
    | .edge e => (runs.getD e #[]).map fun (x0, y0, x1, y1) =>
        .line x0 y0 x1 y1 m.color edgeWidth
    | .face _ => #[]

/-- The name of the part under the pointer, beside it and inside the picture. -/
def tip (s : State) (l : Layout) : Array ChromeOp := Id.run do
  let p := s.cur.cad
  if p.sel.hold.isSome || s.drawingOther then return #[]
  let some q := p.sel.pointed | return #[]
  let some (x, y) := p.sel.pointer? | return #[]
  let some sc := p.shownScene? | return #[]
  let some r := RunCad.picturePt? l (RunCad.deviceRows p) | return #[]
  let th := s.theme
  let pad := 6
  let room := r.w - min r.w (2 * pad)
  let t := s.uiMetrics.ellipsize tipSize 400 (sc.scene.partName q) room
  let w := s.uiMetrics.widthPt tipSize 400 t + 2 * pad
  let h := s.uiMetrics.lineBox tipSize + 4
  if w > r.w || h + 20 > r.h then return #[]
  let x := min (x + 14) (r.x + r.w - w)
  let y := if y + 18 + h ≤ r.y + r.h then y + 18 else y - min y (h + 8)
  let bg := ThemePalette.solidBg th (th.bgOr .hover th.editor.bg)
  return #[.rect x y w h bg 3, .stroke x y w h (th.fgOr .hoverBorder th.dim.fg) 1 3,
    .text (x + pad) (y + 2) t tipSize (th.fgOr .hover th.editor.fg)]

/-- What the layer draws over the picture of the active tab's CAD view, in window points. -/
def ops (s : State) (l : Layout) : Array ChromeOp :=
  let p := s.cur.cad
  match RunCad.geom? l p with
  | none => #[]
  | some g => faces p g ++ edges p g ++ tip s l

end PxCadSelect

end Ideil.UI
