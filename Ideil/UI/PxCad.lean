/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.PxCadSelect
import Ideil.UI.PxForm
import Ideil.UI.PxRing
import Ideil.UI.PxSketch
import Ideil.UI.Ribbon
import Ideil.UI.View

/-!
# The edges of a CAD view in pixels

A CAD view (`Ideil.UI.RunCad`) draws leancad's picture of a solid as a texture (`View.cadImages`)
and the solid's edges over it as lines (`ChromeOp.line`), one run of segments for each edge, in the
order of the scene. The lines and the picture are placed by the same square in points
(`Cad.Pane.geom`), so that an edge lies on the pixels that show it. Without a picture, the lines are
the edges alone, in the camera's plane. While what is shown is of an older version of the document
than the view's, the lines are dim. When the GUI's 3D pass draws the scene, it draws the edges with
the triangles, and no line is drawn here (`Cad.Pane.gpuWanted`).

`gpuViews` gives the views that the 3D pass is to draw in a frame: the active CAD view of each
editor group whose scene has triangles, with its square in points.

`overlay` is the one function that makes the lines of a view. Over them come the selection
(`PxCadSelect.ops`), the sketch (`PxSketch.ops`) and the open ring (`PxRing.ops`).

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.UI.PxCad

open Ideil.Term

/-- The opacity of the lines of the edges, out of 255. -/
def lineAlpha : Nat := 220

/-- The opacity of the lines while what is shown is out of date. -/
def staleAlpha : Nat := 90

/-- The lines of the edges of the view `p` drawn in `g`, in the colour `c`: for each edge, a run of
segments (`Cad.Pane.segments`); none while the 3D pass is to draw the scene. -/
def overlay (p : Cad.Pane) (g : Cad.Pane.Geom) (c : Color) : Array ChromeOp :=
  if p.gpuWanted then #[] else
  let a := if p.outOfDate then staleAlpha else lineAlpha
  (p.segments g).flatMap fun run =>
    run.map fun (x0, y0, x1, y1) => ChromeOp.line x0 y0 x1 y1 c 1 a

/-- The lines, the selection and the sketch of the CAD view of the state `s` (its active tab), empty
for another tab kind, under the key reference, and without pixel chrome. -/
def groupOps (s : State) (l : Layout) : Array ChromeOp :=
  if !RunCad.drawsPixels s l then #[] else
  match RunCad.geom? l s.cur.cad with
  | some g => overlay s.cur.cad g s.theme.editor.fg ++ PxCadSelect.ops s l ++ PxSketch.ops s l
  | none => #[]

/-- How to begin a part (`RunCad.beginLines`), in the middle of the picture of the CAD layout: the
first line in the ink of the text, the others dimmer. -/
def beginOps (s : State) (l : Layout) : Array ChromeOp := Id.run do
  if !s.cadLayout.on || !RunCad.drawsPixels s l then return #[]
  let lines := RunCad.beginLines s.cur.cad
  let some r := RunCad.picturePt? l s.cur.cad | return #[]
  if lines.isEmpty || r.h < 24 * lines.size then return #[]
  let y := r.y + (r.h - 24 * lines.size) / 2
  let mut out := #[ChromeOp.clip r.x r.y r.w r.h]
  for h : i in [0:lines.size] do
    let w := s.uiMetrics.widthPt 13 400 lines[i]
    out := out.push (.text (r.x + (r.w - min r.w w) / 2) (y + 24 * i) lines[i] 13
      s.theme.editor.fg 400 (if i == 0 then 255 else 170))
  return out.push .unclip

/-- The rows under the picture of the CAD layout, of both editor groups: `cad.note`. -/
def noteTargets (s : State) (l : Layout := layout s) : Array (String × PxRect) :=
  let group (s : State) (l : Layout) : Array (String × PxRect) :=
    if !s.cur.kind.isCad || !s.cur.cad.inLayout then #[] else
    match RunCad.picturePt? l s.cur.cad, l.px with
    | some r, some px =>
      let h := RunCad.infoRows s.cur.cad * px.geom.cellH / 100
      #[("cad.note", ⟨r.x, r.y + r.h, r.w, h⟩)]
    | _, _ => #[]
  group s l ++
    (if l.splitBorder.isEmpty then #[] else let s2 := s.inactiveLook; group s2 (layout s2))

/-- The tooltip of `cad.note` (`RunCad.noteTip`). -/
def noteTip? (s : State) : Option String := do
  RunCad.noteTip (← Ribbon.picture? s)

/-- What the CAD views of both editor groups draw in pixels, and the open ring over them. -/
def ops (s : State) (l : Layout := layout s) : Array ChromeOp :=
  let group (s : State) (l : Layout) := groupOps s l ++ beginOps s l
  group s l ++
    (if l.splitBorder.isEmpty then #[] else let s2 := s.inactiveLook; group s2 (layout s2)) ++
    (if s.ring.isSome then PxRing.ops s l else #[])

/-- The masks of the icons over the CAD views of both editor groups, for the shell: one
`FormulaDraw` without ops, nothing without a sketch or a form. -/
def formulaMasks (s : State) (l : Layout := layout s) : Array FormulaDraw :=
  let group (s : State) (l : Layout) : Array MaskSpec :=
    if !RunCad.drawsPixels s l then #[] else PxSketch.masks s l
  let ms := group s l ++
    (if l.splitBorder.isEmpty then #[] else let s2 := s.inactiveLook; group s2 (layout s2)) ++
    PxForm.masks s
  if ms.isEmpty then #[] else #[{ x := 0, y := 0, w := 0, h := 0, masks := ms }]

/-- A CAD view that the GUI's 3D pass is to draw in a frame. -/
structure GpuView where
  /-- The view's document. -/
  src : System.FilePath
  /-- The identity of the view's tab (`EditorDoc.uid`, not 0). -/
  uid : Nat
  /-- The scene to draw (it has triangles). -/
  scene : Cad.SceneData
  /-- The view's camera. -/
  camera : Cad.Camera
  /-- The left edge of the view's square, in window points. -/
  x : Nat
  /-- Its top edge. -/
  y : Nat
  /-- Its side. -/
  side : Nat
  /-- True when the scene is of an older text of the document than its tab holds
  (`Cad.Pane.outOfDate`). -/
  stale : Bool
  /-- The colour the view clears to (the editor's background). -/
  clear : Color
  /-- The colour of the edges (the editor's text). -/
  edge : Color
  /-- The marked parts of the scene, each with its mark. -/
  marks : Array (Cad.Part × Cad.Mark) := #[]

/-- The CAD view of the state `s` (its active tab) when the 3D pass is to draw it: a scene with
triangles that the pass did not refuse, a tab with its identity, and a square in points; `none`
for another tab kind, under the key reference, and without pixel chrome. -/
def gpuGroup (s : State) (l : Layout) : Option GpuView := do
  if !RunCad.drawsPixels s l then none
  let src ← s.cur.kind.cadSrc?
  let p := s.cur.cad
  if s.cur.uid == 0 || !p.gpuWanted then none
  let scene ← p.meshScene?
  let g ← RunCad.geom? l p
  let (x, y, side) := RunCad.squarePt g
  if side == 0 then none
  return { src, uid := s.cur.uid, scene, camera := p.camera, x, y, side, stale := p.outOfDate,
           clear := s.theme.editor.bg, edge := s.theme.editor.fg,
           marks := p.sel.marks }

/-- The CAD views of both editor groups that the 3D pass is to draw in the frame of `s`. The work
is constant for each view: nothing here reads the scene's triangles. -/
def gpuViews (s : State) (l : Layout := layout s) : Array GpuView :=
  (gpuGroup s l).toArray ++
    (if l.splitBorder.isEmpty then #[] else
      let s2 := s.inactiveLook; (gpuGroup s2 (layout s2)).toArray)

end Ideil.UI.PxCad
