/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.SketchBar
import Ideil.UI.View

/-!
# A sketch in pixels

The entities of the sketch shown (`Cad.SketchPane`), in the plane of the camera: green for what is
fixed, blue for what is free, red for a conflict, the same in every theme and always solid. What is
selected or pointed at has an orange band under it. A number stands at the entities that it is
about, the row of tools (`SketchBar`) stands at the top, and the constraints are listed at the left
edge. While a sketch waits to be read again it is
drawn lighter.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.UI

open Ideil.Term

namespace PxSketch

/-- The window points of the curve `c`, cut to the view's square, as lines of the thickness
`thick`. -/
def lines (g : Cad.Pane.Geom) (c : Array (Float × Float)) (color : Color) (thick alpha : Nat) :
    Array ChromeOp := Id.run do
  let whole (x : Float) : Nat := (Cad.roundInt x).toNat
  let mut out := #[]
  for k in [1:c.size] do
    let ((x0, y0), (x1, y1)) := (c[k - 1]!, c[k]!)
    if let some (a, b, u, v) := Cad.Pane.clip g x0 y0 x1 y1 then
      out := out.push (.line (whole a) (whole b) (whole u) (whole v) color thick alpha)
  return out

/-- A disc `size` points across at the window point `p`, when it is in the view's square. -/
def disc (g : Cad.Pane.Geom) (p : Float × Float) (size : Nat) (color : Color) (alpha : Nat) :
    Array ChromeOp :=
  let r := size.toFloat / 2
  if p.1 - r < g.sx || p.2 - r < g.sy || p.1 + r > g.sx + g.side || p.2 + r > g.sy + g.side then #[]
  else #[.rect (Cad.roundInt (p.1 - r)).toNat (Cad.roundInt (p.2 - r)).toNat size size color
    (size / 2) alpha]

/-- Where the number of the constraint `c` stands, in the sketch's plane: between its points, or at
the end of the curves it is about. -/
def numberAt? (d : Cad.SketchData) (c : Cad.SketchConstraint) : Option (Float × Float) := do
  let ps := c.entities.filterMap fun i =>
    let curve := d.curve i
    if curve.isEmpty then none else
    if (d.entities[i]?).any fun e => e.kind == .circle || e.kind == .arc then curve[curve.size / 3]?
    else
      let n := curve.size.toFloat
      let (x, y) := curve.foldl (fun (x, y) p => (x + p.1, y + p.2)) ((0, 0) : Float × Float)
      some (x / n, y / n)
  guard !ps.isEmpty
  let n := ps.size.toFloat
  let (x, y) := ps.foldl (fun (x, y) p => (x + p.1, y + p.2)) ((0, 0) : Float × Float)
  return (x / n, y / n)

/-- What the layer draws over the picture of the active tab's CAD view, in window points. -/
def ops (s : State) (l : Layout) : Array ChromeOp := Id.run do
  let p := s.cur.cad
  if !p.picksSketch then return #[]
  let some d := p.sketch.data? | return #[]
  let some g := RunCad.geom? l p | return #[]
  let some r := RunCad.picturePt? l (RunCad.deviceRows p) | return #[]
  let c := p.camera
  -- a drag keeps the sketch current; another edit makes it old
  let alpha := if p.outOfDate && p.sketch.drag?.isNone then 90 else 255
  let fg := s.theme.editor.fg
  let marked (i : Nat) : Option Color :=
    if p.sketch.picked.contains i then some Cad.Mark.selected.color else
    if p.sketch.pointed.contains i then some Cad.Mark.pointed.color else none
  let curves := (Array.range d.entities.size).map fun i =>
    (d.curve i (c.half * 4)).map (Cad.screenOf c g)
  let mut bands := #[]
  let mut strokes := #[]
  let mut discs := #[]
  for (e, i) in d.entities.zipIdx do
    let curve := curves[i]!
    if e.kind == .point then
      if let some q := curve[0]? then
        if let some m := marked i then bands := bands ++ disc g q 14 m alpha
        discs := discs ++ disc g q 8 e.state.color alpha
    else
      if let some m := marked i then bands := bands ++ lines g curve m 6 (min alpha 160)
      strokes := strokes ++ lines g curve e.state.color (if e.kind == .line then 1 else 2) alpha
  -- the numbers
  let source := (p.text.splitOn "\n").toArray
  let mut texts := #[]
  for k in d.constraints do
    let some t := k.number? source | continue
    let some at_ := numberAt? d k | continue
    let (x, y) := Cad.screenOf c g at_
    if x > g.sx && y > g.sy && x + 60 < g.sx + g.side && y + 18 < g.sy + g.side then
      texts := texts.push (.text (Cad.roundInt (x + 6)).toNat (Cad.roundInt (y + 2)).toNat
        (Screen.safeText t) 12 k.state.color 600 alpha)
  -- what a tool is drawing
  let mut draft := #[]
  let placed := p.sketch.draft ++ p.sketch.pointer?.toArray
  if p.sketch.tool != .select then
    if p.sketch.tool == .draw .circle || p.sketch.tool == .draw .arc then
      if let (some a, some b) := (placed[0]?, placed[1]?) then
        let rad := ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2).sqrt
        let round := (Array.range 65).map fun k =>
          let t := 6.283185307179586 * k.toFloat / 64
          Cad.screenOf c g (a.1 + rad * t.cos, a.2 + rad * t.sin)
        draft := draft ++ lines g round fg 1 160
    else
      if p.sketch.tool != .draw .point then
        draft := draft ++ lines g (placed.map (Cad.screenOf c g)) fg 1 200
    for q in p.sketch.draft do draft := draft ++ disc g (Cad.screenOf c g q) 8 fg 255
  -- the list of the constraints
  let mut list := #[]
  if let some (x, y, w, n) := Cad.rowsAt (r.x, r.y, r.w, r.h) d.constraints.size then
    for (k, t, state) in d.rows do
      if k ≥ n then break
      let y := y + k * Cad.rowHeight
      let more := d.constraints.size - n
      let t := if k + 1 == n && more > 0 then s!"… and {more + 1} more" else t
      let t := if t.length ≤ 34 then t else (t.take 33).copy ++ "…"
      let lit := (d.constraints[k]!).entities
      if !lit.isEmpty && (lit == p.sketch.pointed || lit == p.sketch.picked) then
        list := list.push (.rect x y w Cad.rowHeight Cad.Mark.pointed.color 3 60)
      list := (list.push (.rect (x + 4) (y + 6) 7 7 state.color 3 alpha)).push
        (.text (x + 16) (y + 2) (Screen.safeText t) 12 fg 400 alpha)
  return bands ++ strokes ++ discs ++ texts ++ draft ++ list ++ SketchBar.ops s r d p.sketch

/-- The masks of the icons that `ops` draws. -/
def masks (s : State) (l : Layout) : Array MaskSpec :=
  let p := s.cur.cad
  if !p.picksSketch then #[] else
  match p.sketch.data?, RunCad.picturePt? l (RunCad.deviceRows p) with
  | some d, some r => SketchBar.masks s r d p.sketch
  | _, _ => #[]

end PxSketch

end Ideil.UI
