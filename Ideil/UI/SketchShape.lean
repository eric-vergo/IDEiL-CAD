/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import Ideil.UI.CadPane
import Ideil.UI.SketchEdit

/-!
# A sketch on the screen: its curves, what is under the pointer, and its words

A sketch lies in the plane `z = 0`. The view draws it through its camera, so it can be seen from any
side; the places that a gesture writes come from the line of sight through the pointer.

## Main definitions

* `Ideil.UI.Cad.SketchData.curve`: the polyline of an entity in window points.
* `Ideil.UI.Cad.SketchData.polygon`, `Ideil.UI.Cad.spansAt`: the regions of its profile, to fill.
* `Ideil.UI.Cad.onPlane?`: the place of the sketch's plane under a place of the view.
* `Ideil.UI.Cad.SketchData.under?`: the entity under the pointer.
* `Ideil.UI.Cad.Pane.sketchText`: the status of a view that shows a sketch.

## References

* `docs/design/cad-view.md`: the CAD view.
-/

namespace Ideil.UI.Cad

/-- The place of the plane `z = 0` that the camera `c` sees at the place `(u, v)` of the view.
`none` when the plane is seen from its edge. -/
def onPlane? (c : Camera) (u v : Float) : Option (Float × Float) := do
  let r := c.ray u v
  guard (r.dir.z.abs > 0.05)
  let t := -r.origin.z / r.dir.z
  let (x, y) := (r.origin.x + t * r.dir.x, r.origin.y + t * r.dir.y)
  guard (x.isFinite && y.isFinite)
  return (x, y)

/-- The window point of the place `(x, y)` of the sketch's plane. -/
def screenOf (c : Camera) (g : Pane.Geom) (p : Float × Float) : Float × Float :=
  let (u, v) := c.project ⟨p.1, p.2, 0⟩
  g.ofView u v

/-- The points of the entity `i` in the sketch's plane, joined by straight lines on the screen: one
for a point, two for a segment and a line (a line goes `reach` past its points), and enough for a
circle or an arc to look round. Empty when the sketch has no finite numbers for it. -/
def SketchData.curve (d : SketchData) (i : Nat) (reach : Float := 0) : Array (Float × Float) :=
  (do
    let e ← d.entities[i]?
    match e.kind with
    | .point => return #[← d.at? i]
    | .segment => return #[← d.at? (← e.points[0]?), ← d.at? (← e.points[1]?)]
    | .line =>
      let a ← d.at? (← e.points[0]?)
      let b ← d.at? (← e.points[1]?)
      let n := ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2).sqrt
      guard (n > 0)
      let (x, y) := ((b.1 - a.1) / n * reach, (b.2 - a.2) / n * reach)
      return #[(a.1 - x, a.2 - y), (b.1 + x, b.2 + y)]
    | .circle | .arc =>
      let c ← d.at? (← e.points[0]?)
      let r ← d.radius? i
      let full := 6.283185307179586
      let (start, turn) ← if e.kind == .circle then pure (0, full) else do
        let a ← d.at? (← e.points[1]?)
        let b ← d.at? (← e.points[2]?)
        let s := Float.atan2 (a.2 - c.2) (a.1 - c.1)
        let t := Float.atan2 (b.2 - c.2) (b.1 - c.1) - s
        let t := if e.ccw then (if t ≤ 0 then t + full else t)
          else (if t ≥ 0 then t - full else t)
        pure (s, t)
      let n := max 8 (turn.abs / full * 96).ceil.toUInt64.toNat
      return (Array.range (n + 1)).map fun k =>
        let a := start + turn * k.toFloat / n.toFloat
        (c.1 + r * a.cos, c.2 + r * a.sin) : Option _).getD #[]

/-- The outline `loop` of `SketchData.outlines` as a polygon in the sketch's plane. -/
def SketchData.polygon (d : SketchData) (loop : Array (Nat × Bool)) : Array (Float × Float) :=
  loop.flatMap fun (i, forwards) =>
    let c := d.curve i
    (if forwards then c else c.reverse).pop

/-- The parts of the horizontal line at the height `y` that are in an odd number of the closed
polygons `ps`, each as its left and its right end. -/
def spansAt (ps : Array (Array (Float × Float))) (y : Float) : Array (Float × Float) := Id.run do
  let mut xs : Array Float := #[]
  for p in ps do
    for k in [0:p.size] do
      let (a, b) := (p[k]!, p[(k + 1) % p.size]!)
      if (a.2 ≤ y) != (b.2 ≤ y) then
        xs := xs.push (a.1 + (y - a.2) / (b.2 - a.2) * (b.1 - a.1))
  xs := xs.qsort (· < ·)
  return (Array.range (xs.size / 2)).map fun k => (xs[2 * k]!, xs[2 * k + 1]!)

/-- The distance from `p` to the segment from `a` to `b`, all in window points. -/
private def distanceTo (p a b : Float × Float) : Float :=
  let (dx, dy) := (b.1 - a.1, b.2 - a.2)
  let n := dx * dx + dy * dy
  let t := if n > 0 then ((p.1 - a.1) * dx + (p.2 - a.2) * dy) / n else 0
  let t := min 1 (max 0 t)
  ((a.1 + t * dx - p.1) ^ 2 + (a.2 + t * dy - p.2) ^ 2).sqrt

/-- How near the pointer must be to a point, in window points. -/
def pointReach : Float := 9

/-- How near the pointer must be to a curve, in window points. -/
def curveReach : Float := 6

/-- The entity of `d` at the window point `at_`: the nearest point within `pointReach`, else the
nearest curve within `curveReach`. -/
def SketchData.under? (d : SketchData) (c : Camera) (g : Pane.Geom) (at_ : Float × Float)
    (pointsOnly : Bool := false) : Option Nat := Id.run do
  let mut best : Option (Nat × Float) := none
  for (e, i) in d.entities.zipIdx do
    if e.kind != .point then continue
    let some p := d.at? i | continue
    let q := screenOf c g p
    let far := ((q.1 - at_.1) ^ 2 + (q.2 - at_.2) ^ 2).sqrt
    if far ≤ pointReach && best.all (far < ·.2) then best := some (i, far)
  if best.isSome || pointsOnly then return best.map (·.1)
  for (e, i) in d.entities.zipIdx do
    if e.kind == .point then continue
    let line := (d.curve i (c.half * 4)).map (screenOf c g)
    for k in [1:line.size] do
      let far := distanceTo at_ line[k - 1]! line[k]!
      if far ≤ curveReach && best.all (far < ·.2) then best := some (i, far)
  return best.map (·.1)

/-- The box of the finite points and circles of `d`, a unit square about the origin when it has
none. -/
def SketchData.box (d : SketchData) : Box := Id.run do
  let mut lo := (1e300, 1e300)
  let mut hi := (-1e300, -1e300)
  for i in [0:d.entities.size] do
    if d.entities[i]!.kind == .line then continue
    for (x, y) in d.curve i do
      lo := (min lo.1 x, min lo.2 y)
      hi := (max hi.1 x, max hi.2 y)
  if lo.1 > hi.1 then return { lo := ⟨-1, -1, 0⟩, hi := ⟨1, 1, 0⟩ }
  if hi.1 - lo.1 + (hi.2 - lo.2) == 0 then
    return { lo := ⟨lo.1 - 1, lo.2 - 1, 0⟩, hi := ⟨hi.1 + 1, hi.2 + 1, 0⟩ }
  return { lo := ⟨lo.1, lo.2, 0⟩, hi := ⟨hi.1, hi.2, 0⟩ }

/-- The box of what the view `p` shows: the scene of a solid, or a sketch. -/
def Pane.viewBox? (p : Pane) : Option Box :=
  if p.picksSketch then p.sketch.data?.map (·.box) else p.shownScene?.map (·.scene.box)

/-! ## Words -/

/-- The entity `i` with its state in words: `segment "lower": free`. A long name is cut. -/
def SketchData.said (d : SketchData) (i : Nat) : String :=
  match d.entities[i]? with
  | some e =>
    let name := if e.name.length ≤ 40 then e.name else (e.name.take 39).copy ++ "…"
    s!"{e.kind.word.toLower} \"{name}\": {e.state.word}"
  | none => ""

/-- What is left free, in words. -/
def SketchData.freedomText (d : SketchData) : String :=
  if d.freedom == 0 then "nothing left free" else
  s!"{d.freedom} {if d.freedom == 1 then "degree" else "degrees"} of freedom left"

/-- The state of the whole sketch in words. -/
def SketchData.summary (d : SketchData) : String :=
  let clash := d.constraints.foldl (fun n c => if c.state == .conflict then n + 1 else n) 0
  if clash > 0 then s!"{clash} {if clash == 1 then "constraint" else "constraints"} in conflict"
  else if d.refusal.isEmpty then "the sketch is solved"
  else d.freedomText

/-- What a tool waits for, in words. -/
def SketchPane.toolText (p : SketchPane) : String :=
  match p.tool with
  | .select => ""
  | .draw .point => "Draw a point: click its place. "
  | .draw .line => "Draw a line: click two places on it. "
  | .draw .segment =>
    if p.draft.isEmpty then "Draw a segment: click its first point. " else "Click its other point. "
  | .run =>
    if p.draft.isEmpty then "Draw segments: click the first point. "
    else "Click the next point; the first point or Enter ends the run. "
  | .draw .circle =>
    if p.draft.isEmpty then "Draw a circle: click its centre. " else "Click a place on the circle. "
  | .draw .arc =>
    match p.draft.size with
    | 0 => "Draw an arc: click its centre. "
    | 1 => "Click its start. "
    | _ => "Click its end (counter-clockwise from the start). "

/-- The status of the view `p` while it shows a sketch: the last gesture's words, the tool, what is
pointed at or selected, and the state of the sketch. `none` when it shows none. -/
def Pane.sketchText? (p : Pane) : Option String := do
  guard p.picksSketch
  let d ← p.sketch.data?
  let k := p.sketch
  -- the pointer mostly rests on what it has just selected
  let other := !k.pointed.all k.picked.contains
  let part := if other then k.pointed else k.picked
  let parts := "; ".intercalate ((part.toList.take 3).map d.said)
  let note := if k.note.isEmpty then "" else s!"{k.note}. "
  let parts := if parts.isEmpty then "" else s!"{parts}. "
  let fits := if k.picked.isEmpty || other || k.drag?.isSome then #[] else
    d.fitting k.picked
  let fits := if fits.isEmpty then "" else
    s!"Constraints that fit: {", ".intercalate (fits.toList.map (·.word))}. "
  let old := if k.drag?.isSome then "Approximate while a point is dragged. " else ""
  return s!"{old}{note}{k.toolText}{parts}{fits}Sketch: {d.summary}."

/-- The label of a sketch. The picture is approximate also when the solver's numbers are not. -/
def sketchLabel : String :=
  "Approximate: the sketch drawn from floating-point numbers; the source is the sketch itself"

/-- The number of a constraint as the source writes it, when it is on one line of `lines`. -/
def SketchConstraint.number? (c : SketchConstraint) (lines : Array String) : Option String := do
  let ((l, a), (l', b)) ← c.dimension?
  guard (l == l' && a < b)
  return String.ofList (((← lines[l]?).toList.take b).drop a)

/-- The constraint whose number the selection `picked` means: the one about exactly these entities,
else the only one with a number that is about one of them. -/
def SketchData.numbered? (d : SketchData) (picked : Array Nat) : Option Nat :=
  let ks := (Array.range d.constraints.size).filter fun k =>
    (d.constraints[k]!.dimension?).isSome
  let same (k : Nat) : Bool :=
    let es := d.constraints[k]!.entities
    es.size == picked.size && es.all picked.contains
  match ks.find? same with
  | some k => some k
  | none =>
    match ks.filter fun k => d.constraints[k]!.entities.any picked.contains with
    | #[k] => some k
    | _ => none

/-- The rows of the constraint list: the place of the constraint, its text, and its state. -/
def SketchData.rows (d : SketchData) : Array (Nat × String × SketchState) :=
  d.constraints.zipIdx.map fun (c, k) =>
    (k, c.text ++ (if c.state == .conflict then " (in conflict)"
      else if c.repeats then " (repeats the others)" else ""), c.state)

/-- The height of a row of the constraint list, in window points. -/
def rowHeight : Nat := 18

/-- How far the row of tools (`Ideil.UI.SketchBar`) stands under the picture's top edge. -/
def barTop : Nat := 6

/-- The room at the picture's top edge for the row of tools. -/
def barRoom : Nat := 36

/-- Where the constraint list stands in the picture's rectangle `(x, y, w, h)`, under the row of
tools: its corner, its width and the number of rows that fit. None in a picture too narrow for it.
-/
def rowsAt (r : Nat × Nat × Nat × Nat) (n : Nat) : Option (Nat × Nat × Nat × Nat) :=
  let (x, y, w, h) := r
  if w < 420 || n == 0 then none else
  let fits := min n ((h - min h (barRoom + 16)) / rowHeight)
  if fits == 0 then none else some (x + 8, y + barRoom + 8, 240, fits)

/-- The constraint whose row is at the window point `(px, py)`. -/
def SketchData.rowUnder? (d : SketchData) (r : Nat × Nat × Nat × Nat) (px py : Float) :
    Option Nat := do
  let (x, y, w, n) ← rowsAt r d.constraints.size
  guard (px ≥ x.toFloat && px < (x + w).toFloat && py ≥ y.toFloat)
  let k := ((py - y.toFloat) / rowHeight.toFloat).floor.toUInt64.toNat
  guard (k < n)
  return k

end Ideil.UI.Cad
