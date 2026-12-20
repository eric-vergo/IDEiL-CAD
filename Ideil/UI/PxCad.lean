/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.View

/-!
# The edges of a CAD view in pixels

A CAD view (`Ideil.UI.RunCad`) draws leancad's picture of a solid as a texture (`View.cadImages`)
and the solid's edges over it as lines (`ChromeOp.line`), one run of segments for each edge, in the
order of the scene. The lines and the picture are placed by the same square in points
(`Cad.Pane.geom`), so that an edge lies on the pixels that show it. Without a picture, the lines are
the edges alone, in the camera's plane. While what is shown is of an older version of the document
than the view's, the lines are dim.

`overlay` is the one function that makes the lines of a view: a filter of the edges (by their tag
or their source) goes there.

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
segments (`Cad.Pane.segments`). -/
def overlay (p : Cad.Pane) (g : Cad.Pane.Geom) (c : Color) : Array ChromeOp :=
  let a := if p.outOfDate then staleAlpha else lineAlpha
  (p.segments g).flatMap fun run =>
    run.map fun (x0, y0, x1, y1) => ChromeOp.line x0 y0 x1 y1 c 1 a

/-- The lines of the CAD view of the state `s` (its active tab), empty for another tab kind, under
an overlay or the key reference, and without pixel chrome. -/
def groupOps (s : State) (l : Layout) : Array ChromeOp :=
  if !s.isGui || l.tooSmall || s.overlay.isSome || s.mode != .normal || !s.cur.kind.isCad then #[]
  else
  match RunCad.geom? l s.cur.cad with
  | some g => overlay s.cur.cad g s.theme.editor.fg
  | none => #[]

/-- The lines of the CAD views of both editor groups. -/
def ops (s : State) (l : Layout := layout s) : Array ChromeOp :=
  groupOps s l ++
    (if l.splitBorder.isEmpty then #[] else let s2 := s.inactiveLook; groupOps s2 (layout s2))

end Ideil.UI.PxCad
